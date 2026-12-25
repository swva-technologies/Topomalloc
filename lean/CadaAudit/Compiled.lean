-- SPDX-License-Identifier: MIT
import Lean
import Cada

/-!
# Audit of what the cores compile to

Elaborating this file fails unless every function in a `Cada.Core` module is
compiled to machine-word arithmetic, loads and stores of the caller's words, and
calls to other such functions. It reads the form Lean's compiler turns into C.

That form names every allocation, every closure, every boxed value and every
change of a reference count, and none of them is allowed. So a core allocates
nothing, and never keeps a second reference to the memory it changes in place.
Anything this file does not recognise is refused. So is a compiled constant: Lean
computes one in a module initialiser, which never runs in a linked core, so the
core would read 0.

Lean also emits a `_boxed` twin of each function, for calls through a closure. No
core makes one, so the linker drops the twins, and they are not read here. The
same goes for the splitters Lean makes for proofs about a `match`. Neither can be
exported, and a core function that calls one is refused.
-/

namespace CadaAudit

open Cada
open Lean Elab Command IR

/-- Why an expression may not be in a core, if it may not. -/
def refusedExpr? (allowed : Name → Bool) : IR.Expr → Option String
  | .fap f _ => if allowed f then none else some s!"calls {f}"
  | .lit (.num _) => none
  | .lit (.str _) => some "holds a string"
  | .ctor .. | .reuse .. => some "builds an object"
  | .reset .. | .isShared _ => some "asks for a reference count"
  | .proj .. | .uproj .. | .sproj .. => some "reads a field of an object"
  | .pap .. => some "builds a closure"
  | .ap .. => some "calls a closure"
  | .box .. | .unbox _ => some "boxes a value"

/-- Everything a function's body may not contain but does. -/
partial def refusedIn (allowed : Name → Bool) : FnBody → List String
  | .vdecl _ _ e b => (refusedExpr? allowed e).toList ++ refusedIn allowed b
  | .jdecl _ _ v b => refusedIn allowed v ++ refusedIn allowed b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => refusedIn allowed b
  | .ret _ | .jmp .. | .unreachable => []
  | .inc .. | .dec .. | .del .. => ["changes a reference count"]
  | .set .. | .setTag .. | .uset .. | .sset .. => ["writes to an object"]

/-- The compiled functions of a module. -/
def compiledDecls (env : Environment) (idx : ModuleIdx) : Array Decl :=
  let ir := declMapExt.getModuleIREntries env idx
  if ir.isEmpty then declMapExt.getModuleEntries env idx else ir

/-- The one name Lean gives a function's boxed twin. -/
def isBoxedTwin : Name → Bool
  | .str _ "_boxed" => true
  | _ => false

/-- The name Lean gives what it makes to prove things about a `match`. -/
def isSplitter : Name → Bool
  | .str f "_redArg" => isSplitter f
  | .str (.str _ m) "splitter" => m.startsWith "match_"
  | _ => false

/-- The machine-word operations a core may use. Conversions to and from unbounded
numbers are left out, because a large one is an object. A product is C's `*`, and a
quotient C's `/` after a test for zero. -/
def wordOperations : List Name :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div,
   ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight,
   ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe]

/-- Builds a list cell. -/
def plantedCell (x : UInt64) : List UInt64 := [x]

/-- Keeps a second reference to the memory it changes. -/
def plantedShare (m : Core.Mem) (h : 0 < m.size) : Core.Mem × Core.Mem := (m, m.set 0 1 h)

/-- Reads the memory other than by a load. -/
def plantedPeek (m : Core.Mem) : Array UInt64 := m.words.push 0

/-- Counts without bound. -/
def plantedCount (x : UInt64) : Nat := x.toNat

-- The audit refuses each planted function, so it can refuse.
run_cmd do
  let env ← getEnv
  let mut refused : Nat := 0
  for f in [``plantedCell, ``plantedShare, ``plantedPeek, ``plantedCount] do
    let some (.fdecl (body := b) ..) := findEnvDecl env f
      | throwError m!"{f} was not compiled"
    if (refusedIn wordOperations.contains b).isEmpty then
      throwError m!"the audit accepts {f}"
    refused := refused + 1
  logInfo m!"compiled-core audit: {refused} planted functions refused"

run_cmd do
  let env ← getEnv
  let mut decls : Array Decl := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if (`Cada.Core).isPrefixOf env.header.moduleNames[i] then
      let (unread, read) := (compiledDecls env i).partition fun d =>
        isBoxedTwin d.name || isSplitter d.name
      decls := decls ++ read
      for d in unread do
        if isExport env d.name then throwError m!"{d.name} is exported but not read"
  let core : NameSet := decls.foldl (fun s d => s.insert d.name) {}
  let allowed := fun f : Name => core.contains f || wordOperations.contains f
  let mut violations : Array String := #[]
  let mut bodies : Nat := 0
  for d in decls do
    match d with
    | .fdecl (xs := xs) (body := b) .. =>
      bodies := bodies + 1
      if xs.isEmpty then
        violations := violations.push s!"{d.name} is a constant, set only by Lean's initialiser"
      for why in refusedIn allowed b do
        violations := violations.push s!"{d.name} {why}"
    | .extern (f := f) .. =>
      -- The three trusted or checked primitives, and no other.
      unless [``Cada.Core.Mem.get, ``Cada.Core.Mem.set, ``Cada.Core.guess].contains f do
        violations := violations.push s!"{f} is an unknown primitive"
  if bodies = 0 then
    violations := violations.push "no compiled core found: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"compiled-core audit: {bodies} functions, no allocation and no reference count"

end CadaAudit
