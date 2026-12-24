-- SPDX-License-Identifier: MIT
/-
The size-class table and its proofs. This is what remains of the Linux
allocator's model; the proved cores for Odo are the separate library `AllocCore`,
which does not import it.
-/
import TopoMalloc.Range
import TopoMalloc.SizeClass
import TopoMalloc.Generated.SizeClasses
import TopoMalloc.Theorems.SizeClass
