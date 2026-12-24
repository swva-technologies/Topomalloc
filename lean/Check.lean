-- SPDX-License-Identifier: MIT
/-
`lake exe check`: evaluates the generated size-class table against the Lean
predicates. The theorems about the table take these as hypotheses, because the
table is too large for the kernel to reduce. A table that breaks one makes this
exit non-zero.
-/
import TopoMalloc

open TopoMalloc
open TopoMalloc.Generated

/-- The generated table passes the Lean §9.3/§9.5 predicate, its emitted lookup is sound
(`coversAllB`) and minimal (`minimalLookupB`) for every small request, it satisfies the §9.4
per-range spacing policy (`spacingOkB`), and the derived size-regime constants are consistent
with the rows (`maxAlignOkB` = widest alignment; `hugeThresholdOkB` = well-formed medium/large
boundary). These discharge — by evaluation on the generated tuned table — the hypotheses the
§33.4 `size_class_table_covers_all_small_requests` and `generated_table_spacing` theorems
consume (the kernel cannot `decide` the 2048-granule lookup / the spacing products). -/
def tableGate : Bool :=
  tableOk pageSize quantum smallMax sizeClasses && coversAllB && spacingOkB
    && minimalLookupB && lookupMatchesModelB && maxAlignOkB && hugeThresholdOkB

def main : IO UInt32 := do
  if tableGate then
    IO.println s!"lake check: size-class table OK ({sizeClasses.length} classes, small_max={smallMax}, huge_threshold={hugeThreshold}, max_align={maxAlign})"
    return 0
  else
    IO.eprintln "lake check: size-class table FAILED well-formedness (§9.3/§9.5)"
    return 1
