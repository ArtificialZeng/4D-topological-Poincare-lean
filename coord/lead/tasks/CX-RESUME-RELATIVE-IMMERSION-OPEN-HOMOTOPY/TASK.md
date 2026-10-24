# CX-RESUME-RELATIVE-IMMERSION-OPEN-HOMOTOPY

Owner Codex3, codex-3/agent/codex-3. Finish bounded route report in previous specification scope first. New exclusive proof scope research/git_codex/actual_relative_immersion_open_homotopy/.

## Actual consumer
Original C3 whole-disk immersion via relative smooth approximation, preserving the actual retained native torus-intersection germ and the torus-complement constraint on a compact remainder. This generic theorem does NOT supply original C3 global source extension, original full-boundary compatibility, or choose a replacement attaching condition. Those geometric inputs remain explicitly pending. It also serves the Whitney filling preparation machinery. No core Freedman conclusion is assumed.

## Exact raw target, freeze before proof
Use two compact containers: S for the smoothing-support/interior region and K⊆S for the required final immersion. Existing finite immersion does not require U⊆K; this separation is essential for compact foldback, whose outer constant region is not immersed. Retain arbitrary finite compact A_i and open O_i through the SAME homotopy. Use existing IPlane/JFour and unitInterval, no surrogate notions. The old S-only target had not been frozen; this precise pre-freeze revision was independently identified and ACKed by Codex3.

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (δ : ℂ → X), Continuous δ →
  ∀ (S K N U : Set ℂ), IsCompact S → IsCompact K → IsCompact N → IsOpen U →
    K ⊆ S → N ⊆ U → U ⊆ S →
    (∀ z, z ∉ N → ContMDiffAt IPlane JFour ∞ δ z) →
    (∀ z ∈ K, z ∉ U → Function.Injective (mfderiv IPlane JFour δ z)) →
    (∀ z ∈ S, JFour.IsInteriorPoint (δ z)) →
    ∀ (ι : Type) [Fintype ι] (A : ι → Set ℂ) (O : ι → Set X),
    (∀ i, IsCompact (A i)) → (∀ i, IsOpen (O i)) →
    (∀ i, Set.MapsTo δ (A i) (O i)) →
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ K, Function.Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z ∈ S, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
        (∀ z, z ∉ C → d =ᶠ[𝓝 z] δ) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) X,
          (∀ z, H (0,z) = δ z ∧ H (1,z) = d z) ∧
          (∀ t z, z ∉ U → H (t,z) = δ z) ∧
          ∀ i t z, z ∈ A i → H (t,z) ∈ O i
```

No A_i ⊆ S or U assumption may be added. All-time controls must concern the SAME H, not a separate homotopy. Empty family must be supported. Protected open germs come from C⊆U and the explicit endpoint germ clause; all-time fixed outside U is literal.

## Actual known machinery (do not redo Sard/local analysis)
- codex-2/manifold_relative_completion: `FiniteConstraintReplacements` has `smooth_patch_with_constraints` and `immerse_patch_with_constraints`; each constructs actual chartPath but currently drops its `hfuturePath` before returning.
- codex-desk/finite_chart_range_control: `chartPath_preserves_finite_constraints` / `finiteChartPreservationTarget` already proves all-time arbitrary compact/open preservation.
- completion `FiniteManifoldSmoothing`, `FiniteManifoldImmersion`, `ManifoldRelativeFinal` currently retain future chart.source maps. Add finite-index sum with original external constraints and keep corresponding path clauses through the SAME concatenation. Reuse existing chart patches and coordinate perturbations.
- Math source: existing relative manifold smooth approximation / generic immersion proofs and their reference provenance; this strengthens the exported control, not an unproved mathematical bridge to Freedman.

Independently inspect exact local conclusions and use new modules in your own scope, importing old suppliers read-only. No edits to previous completion definitions/targets, no hidden success assumptions, no replacement weaker H, no new axioms. If any actual obstruction exists report it rather than silently alter the target.

## Validation and Git
Pinned official435, Target001 freeze before proof, raw actual target consumer, all owned/private/generated std3, safe transitive closure and real supplier-use checks. Only final gate once after module; no unchanged supplier full rebuilds. Separate proof/handoff SHA and final receipts. No new models, no other worktree edits, no public push. Author compiled candidates available immediately. Honest original C3 extension/full-boundary inputs and full Poincare incompletion recorded.

Revision evidence: Codex3 actual source inspection of finiteImmersionTarget_holds (`_hUS` unused), finite_family_immersion and choose_chart_patches, actual ACK2026-10-24. Existing completion theorem is not overwritten; new two-container proof must consume its genuine machinery.
