# Local cut frontier slices

CX-LOCAL-CUT-FRONTIER-COLLAR-SLICES author proof packet. Two genuine API modules have final official Lean 4.35.0 exit-0 receipts with empty logs. ONE final all-owned audit passed for 26 declarations: 16 named declarations and 10 generated/internal declarations, private count 0. Every transitive axiom dependency is confined to propext, Classical.choice, Quot.sound. New owned axioms, unsafe, partial and implementedBy declarations are rejected. Independent acceptance and Git integration remain with root.

## Exact inputs and result

For arbitrary topological spaces Y and W, input only an actual OpenPartialHomeomorph φ from real × Y to W, an arbitrary set A in W, and the source membership law

    for all y in φ.source, φ y in A iff y.1 ≤ 0.

No global closedness, regular-closedness, manifold, local compactness, desired frontier law, inverse certificate, or density assumption is supplied. LocalCutFrontier proves on every point of the entire actual source:

- φ y in interior A iff y.1 < 0;
- φ y in closure A iff y.1 ≤ 0;
- φ y in frontier A iff y.1 = 0.

The forward interior argument pulls an actual open neighborhood back along the fixed-Y real line and uses the interior of the real closed half-line. The negative side supplies an actual open image neighborhood inside A. The positive side supplies an actual open image neighborhood disjoint from A and hence from its closure. Thus the two-sided real normal argument is proved internally even when Y has a boundary, is not Hausdorff, or is not locally compact.

## Literal slice and inverse

LocalFrontierSlice defines sliceSource φ = {z : Y | (0,z) in φ.source}, which is open, and sliceTarget φ A = φ.target intersect frontier A. It constructs

    sliceHomeomorph φ A hcut : sliceSource φ ≃ₜ sliceTarget φ A.

Its forward map is exactly z ↦ φ(0,z), and its inverse is exactly w ↦ (φ.symm w).2. Both formulas are definitional equalities exposed by simp theorems. The genuine inverse is inherited from the existing OPH homeomorphOfImageSubsetSource API, rather than assumed or reconstructed through a desired geometric certificate. The target is open relative to frontier A, as isOpen_frontierTarget states.

isEmbedding_slice proves that the literal map into the original W is an embedding, and range_slice identifies its entire image with the actual target/frontier intersection. slice_at preserves any supplied (0,p) in source. inverse_frontier_slice takes any actual w in φ.target and frontier A, proves the first component of φ.symm w is zero, places its Y component in sliceSource, and proves φ(0,(φ.symm w).2) = w. This is the deterministic bridge from an existing actual atlas point to its slice center.

Namespace: Poincare4D.LocalCutFrontierSlices. Import LocalFrontierSlice for the complete API, or LocalCutFrontier for the three normal-coordinate equivalences. Objects are under this scope's objects directory.

## Actual atlas boundary

The named ActualFullPhysicalFrontierAtlas signature at root-supplied revision 80ee53e34 was read only. Its real branch already has real × (Fin 4 → real) coordinates; its physical branches have ((real × (Fin 3 → real)) × Ici 0) coordinates, usable after the standard product reassociation with Y = (Fin 3 → real) × Ici 0. This packet supplies the generic cut-to-frontier/slice producer for the SAME supplied φ and W. It does not recompile the atlas, choose a new physical family, or claim a new actual frontier atlas. The separate collar-patch author is consuming these stable compiled interfaces for uniform boxes and support control.

## Validation

Final primary receipts: LocalCutFrontier-002 and LocalFrontierSlice-004, both exit 0 and empty logs. Audit-001 is the ONLY all-owned audit run, with module counts 4 and 22, and 9 explicit #print axioms checks. All current source/command/environment/log/object bindings were verified by SHA256 without recompilation. Failed elaboration attempts and the intermediate successful slice checkpoint remain in build and are not represented as final source bindings.

No old source, dependency object, Git/index, Engine or synced project source was changed. No whole-library build was run.

## Remaining boundary

There is no missing obligation within this generic producer. Uniform compact transverse boxes, controlled local collar patches and physical-label formulas belong to the separate assigned consumer. These slices do not automatically glue to a global collar or bicollar. Rounding, relative exchange, levelwise/global pi0 isomorphisms, Whitney/DET, a global proper product, and the original theorem are not proved here.
