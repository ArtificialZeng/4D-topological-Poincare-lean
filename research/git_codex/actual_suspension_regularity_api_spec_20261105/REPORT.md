# Suspension final regularity: exact reusable API

Use the existing `Poincare4D.NativeFlow.exists_product_end_trace`; no new geometric tangent-lift/kernel-surjectivity leaf is needed for this SAME smooth normalized field. It internally produces the end-base vector field and its exact pushforward from physical height tangency. This is a source-grounded API/design handoff, not a compiled proof. Root owns the actual final-regularity proof; no Lean/compiler/Git/network/model/source/parent/cache/shared edit was made here.

The exact theorem is at [NativeEndFlow.lean:18](/Users/zeng/Lean4D-worktrees/codex-desk/research/terminal_codex_wave_20261018/proper_joint_handles/resume-004/NativeEndFlow.lean:18). Given a genuine product-end PartialDiffeomorph e, smooth ambient V, smooth height with height(e(q))=q.second, a face tau entirely in e.source, and dheight(V)=0 on that face, it returns a smooth base field w and

`∀p, mfderiv productModel J e (p,tau) (w p,0)=V(e(p,tau))`.

The lift is an OUTPUT. Internally it uses invertibility of the real partial-diffeomorphism derivative and injectivity of the interval inclusion derivative; the normal component zero is proved, including endpoint tau=0/1. It is a reverse lift for this actual global smooth field, not a claim of a separately assumed pointwise range=kernel theorem. Its current first provider is already in Root's environment: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/parametric_compactification/resume-007/objects/NativeEndFlow.olean`. The existing parametric_compactification/resume-007 SOURCE_FREEZE/verification records the same source SHA `1ee45896843adfa6feab2d3475f4a002158002d5f42608fbfdce44fd87945135` and a successful NativeEndFlow run to this exact object path; the primary H and C source bytes match.

Physical charts are already written in [NativeEndHorizontalSeed.lean:42](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_end_horizontal_seed/NativeEndHorizontalSeed.lean:42) for bottom and [line86](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_end_horizontal_seed/NativeEndHorizontalSeed.lean:86) for top. Bottom uses `(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U) ⟨bottom U p⟩).symm`, proves every `(x,0)` belongs to its source, and proves e(x,0)=bottom U x and the actual height coordinate formula. Top uses the product of the real open-U inclusion with interval identity, composed with the capped-open inverse; every point of U×I is in its source, e(x,1)=top U x, and height(e(q))=q.second. Keep the real top base U. The source explicitly installs the existing IsManifold instance on U at lines102–103 when needed; do not replace U by P or assume a desired lift.

Public smoothness facts are [BoundaryTangentRightInverse.lean:20/24/28](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_boundary_preserving_level_flow/BoundaryTangentRightInverse.lean:20): `ActualBoundaryPreservingLevelFlow.bottom_smooth`, `top_smooth`, and `physical_height_smooth`. The current first providers of these modules and NativeEndHorizontalSeed/ProductEndHorizontalSeed are already in Root's environment. Explicit imports are allowed without adding paths: `GeneralComparisonSuspension`, `NativeEndFlow`, `NativeEndHorizontalSeed`, `BoundaryTangentRightInverse`.

For the actual retained S set `V1 x := S.normalized.V (x,1)`. Its smoothness is `S.normalized.smooth.comp (contMDiff_id.prodMk contMDiff_const)`. Use `S.normalized.tangent_ends (x,1)` directly for physical tangency. Do not switch to the cutoff suspension field S.Z: the available normalized spatial field already has the required uncut rate and tangency. At g(x)=alpha, hOne makes H(x,1)=0, so `(x,1)` belongs to the actual normalized strip by S.positive and `1∈Icc 0 1`; `S.normalized.rate` gives the final-slice derivative on V1 equal to -1. Remove the spatial constant by `mfderiv_sub`, `mfderiv_const`, `sub_zero`, using hg.mdifferentiableAt. Their exact source is [SpecificFunctions.lean:1000](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean:1000), [195](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean:195). A simpler optional existing constant-shift helper is `NativeComparisonTransport.spatial_rate_of_shift` at NativeEndFamilyFields.lean:31; hOne alone is enough for the direct mfderiv_sub calculation.

For each end, apply exists_product_end_trace to this V1 and the actual e/tau chart. The face chain-rule calculation already appears at [ProductEndHorizontalSeed.lean:100–108](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_end_horizontal_seed/ProductEndHorizontalSeed.lean:100): `mfderiv_comp` with `mdifferentiableAt_id.prodMk mdifferentiableAt_const`, then `mfderiv_prod_left`, evaluates the derivative of g(e(x,tau)) on w(p) as dg(de(w(p),0)). Substitute the returned pushforward and `hend`; this is dg(V1)=-1. A critical restriction would have zero mfderiv, contradicting -1. Native noncriticality is the same contradiction directly on V1. `DifferentialGeometry.Topology.Morse.IsCriticalPointAt` is exactly mfderiv=0 at [Defs.lean:37](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Defs.lean:37), so no additional critical-chain axiom is needed.

Do NOT use `bottom_tangent_rightInverse`/`top_tangent_rightInverse` as reverse implications: their types require restriction noncriticality and produce tangent right inverses in the opposite direction. Likewise the normalizedFamily noncritical-of-isolated-band producer uses separate original isolation hypotheses; it is not the generic SAME-S reverse theorem. The relevant source search found the existing reverse geometric trace above, rather than a packaged generic SAME-S final all-three regularity theorem.

For the original consumer, [NormalizedRegularFamily.lean:32](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_joint_global_regular_family/NormalizedRegularFamily.lean:32) gives exactly `normalizedFamily A (x,1)=g x-c-A.b/4`. With alpha=c+A.b/4, a `ring` identity supplies hOne. This uses the SAME A and S; no new field/suspension is selected. If the final conclusion is wanted for named original f0/f1, rewrite the literal restrictions by their actual original bottom/top equations; do not input their regularity.

The bounded contract below is DESIGN ONLY (not compiled by this helper). Its only additional H/g relation is the actual final normalization identity, not a success/lift/regularity premise. All three regularity conclusions are outputs.

```lean
def designFinalThreeStratumRegularity : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P) × ℝ → ℝ) (eps : ℝ)
    (S : GeneralComparisonSuspension U H eps)
    (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (alpha : ℝ) (hOne : ∀x,H (x,1)=g x-alpha),
    (∀x,g x=alpha → ¬IsCriticalPointAt nativeModel g x) ∧
    (∀p : P,g (bottom (U:Set P) p)=alpha →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : P => g (bottom (U:Set P) q)) p) ∧
    (∀p : U,g (top (U:Set P) p)=alpha →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : U => g (top (U:Set P) q)) p)
```

SPEC.json records exact source SHA/line/namespace/current-first-provider pointers and the proof DAG. It makes no new source-to-object rebuild claim. All output writes are confined to this REPORT and SPEC.json; the helper is released for Root's immediate proof work.
