-- SPDX-License-Identifier: MIT
/-
The size-class table and its proofs. This is what remains of the Linux
allocator's model; the proved cores for Odo are the separate library `Cada`,
which does not import it.
-/
import CadaTable.Range
import CadaTable.SizeClass
import CadaTable.Generated.SizeClasses
import CadaTable.Theorems.SizeClass
