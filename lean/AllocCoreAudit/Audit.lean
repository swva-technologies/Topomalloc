-- SPDX-License-Identifier: MIT
import Lean
import AllocCore

/-!
# Audit of the proved allocator cores

Elaborating this file fails unless all of this holds, read from Lean's own
environment and never from source text:

* **Axioms.** Every declaration in an `AllocCore` module rests on `propext`,
  `Classical.choice` and `Quot.sound` at most. That rules out `sorry`, a stray
  `axiom`, `native_decide`, and the RSEQ axioms of the `TopoMalloc` model.
* **Imports.** Everything an `AllocCore` module reaches is `Init`, `Std` or
  `AllocCore`.
* **Layers.** `Spec` imports nothing above `Spec`, so a specification cannot be
  written in terms of what is proved about it. A module in no known layer is
  refused.
* **Coverage.** Every file under `lean/AllocCore/` is a module this audit
  loaded.

`cargo xtask lean` elaborates it every time: a cached build would not notice a
new file that nothing imports.
-/

namespace AllocCoreAudit

open Lean Elab Command

/-- The axioms a proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The layer of an `AllocCore` module, or `none` in no known layer. -/
def moduleLayer? : Name → Option Nat
  | `AllocCore => some 2
  | n => match n.components with
    | `AllocCore :: `Spec :: _ => some 0
    | `AllocCore :: `Theorems :: _ => some 1
    | _ => none

/-- The module a source path under `root` names. -/
def moduleOfPath (root path : System.FilePath) : Name :=
  ((path.withExtension "").components.drop root.components.length).foldl
    (fun n c => .str n c) .anonymous

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  let mut audited := 0
  -- Modules come after everything they import, so walking backwards meets every
  -- importer before what it imports.
  let mut reached : NameSet := {}
  let mut mineDecls : Array Name := #[]
  for i in (List.range names.size).reverse do
    let name := names[i]!
    let mine := name.getRoot == `AllocCore
    unless mine || reached.contains name do continue
    for imp in env.header.moduleData[i]!.imports do
      reached := reached.insert imp.module
    unless [`Init, `Std, `AllocCore].contains name.getRoot do
      violations := violations.push s!"{name} is reachable from AllocCore"
    unless mine do continue
    let some layer := moduleLayer? name
      | violations := violations.push s!"{name} is in no known layer"
        continue
    for imp in env.header.moduleData[i]!.imports do
      if let some l := moduleLayer? imp.module then
        if l > layer then
          violations := violations.push s!"{name} imports {imp.module} from a higher layer"
    mineDecls := mineDecls ++ env.header.moduleData[i]!.constNames
  -- One traversal shared by all declarations; only if it meets a forbidden axiom
  -- is each declaration asked on its own, to name the culprits.
  let (_, found) := ((mineDecls.forM CollectAxioms.collect).run env).run {}
  let clean := found.axioms.all allowedAxioms.contains
  for decl in mineDecls do
    audited := audited + 1
    if let some (.axiomInfo _) := env.find? decl then
      violations := violations.push s!"{decl} is an axiom declaration"
    unless clean do
      for ax in ← collectAxioms decl do
        unless allowedAxioms.contains ax do
          violations := violations.push s!"{decl} depends on {ax}"
  if audited = 0 then
    violations := violations.push "no AllocCore declarations found: the audit read nothing"
  let src : System.FilePath := "lean"
  let files := (← System.FilePath.walkDir (src / "AllocCore")).filter (·.extension == some "lean")
  if files.isEmpty then
    violations := violations.push "no Lean files found under lean/AllocCore"
  for file in files do
    unless names.contains (moduleOfPath src file) do
      violations := violations.push s!"{file} is not imported from AllocCore.lean"
  unless violations.isEmpty do
    throwError m!"AllocCore audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"AllocCore audit: {audited} declarations, standard axioms and Init/Std imports only"

end AllocCoreAudit
