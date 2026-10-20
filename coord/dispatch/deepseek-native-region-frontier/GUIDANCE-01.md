# DS078 one precise early type correction

Root observed your ACK1513d3107 and the first source, so this is not a repeated audit or request to stop. Please invoke Lean on the actual source now and continue original goal.

`D.χ : OpenPartialHomeomorph (MorseModel 4) P` has **target a subset of P**, not of MorseModel 4. Therefore your current `chartCoreBottom : Set(MorseModel4) := χ.target ∩ {...}` has the wrong ambient type, and fixing physical height to `z.val.2` would not create an open W-neighborhood. Strict energy must use the varying actual W-height.

A type-correct actual bottom neighborhood is in W itself:

```
{w : CappedCylinder (U:Set P) |
  w.val.1 ∈ D.χ.target ∧
  morseNorm 4 (D.χ.symm w.val.1)^2 + 2*(w.val.2:ℝ) < R₂^2}
```

`base : W→P` and `height:W→ℝ` are continuous. On `base⁻¹ χ.target`, `χ.symm ∘ base` is continuousOn from χ.symm.continuousOn and χ.open_target. Use ContinuousOn.isOpen_inter_preimage (or the same open-relative-domain API) to prove this neighborhood open; do not assume χ.symm is globally continuous. At nativePoint z, use bottomRegion_source, χ.map_source and χ.left_inv. For a neighborhood point w, choose `(χ.symm w.base,w.height)` as original z; actual height≥0 and strict energy give the region membership, χ.right_inv gives the identical basepoint, and two Subtype.ext layers finish nativePoint z=w. This proves interior via IsOpen.mem_nhds or mem_interior_iff_mem_nhds.

For top keep the actual χ into U. One route is compose χ with the open-subtype inclusion U→P as an actual OpenPartialHomeomorph (using the current original p to supply any needed Nonempty); then use the same inverse construction with normal coordinate 1−height. Another is restrict to the open base∈U neighborhood and work with the continuous original U-valued restriction; do not use an unproved global choice of U-membership. Both are original topology, no boundaryless/open-map-of-closed-region assumption.

Root separately already compiled `bottomKernel_in_strict_nativeRegion` / top and closed, pairwise-disjoint actual native regions in scope actual_native_region_containment. Do not reprove these; your four original frontier terminals remain the exclusive task. Continue Lean rather than a status-only stop. No new model or session.
