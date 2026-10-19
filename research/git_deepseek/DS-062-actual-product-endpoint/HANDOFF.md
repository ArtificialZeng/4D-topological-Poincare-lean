# DS062 — Actual Product Endpoint handoff

Status: COMPLETE (conditional endpoint). Source and receipt ready for host commit.

## Source

`research/git_deepseek/DS-062-actual-product-endpoint/ActualProductEndpoint.lean`

- SHA-256: `efadffb4bd129564f5e6db4ca9b39ba58352ffc28e0205f7212d3063f9e551f5`
- This is a byte-for-byte copy of the supplied `TARGET.lean.txt`; no elaboration,
  import, statement, or proof adjustment was needed.
- Namespace: `DS062ActualProductEndpoint`
- Imports: `ActualPunctureSmoothing`,
  `Poincare4D.Freedman.Proper.ActualBareProductConsumer`

## Exact theorem

Fully qualified name:
`DS062ActualProductEndpoint.poincare_of_actual_bare_proper_product`

Statement as compiled (verbatim from the source, inside `namespace
DS062ActualProductEndpoint`):

```lean
theorem poincare_of_actual_bare_proper_product
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (product : ∀ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
        (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) →
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ U →
      IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      CappedEndEquivalences U →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) =
        range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) →
      Disjoint (range (bottom (U : Set ({p}ᶜ : Set M)))) (range (top (U : Set ({p}ᶜ : Set M)))) →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) \
        (range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) = ∅) →
      (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) = 5) →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)) :
      Nonempty (M ≃ₜ Sphere4) := by
  -- Supply the newly proved smoothing to the original consumer.
  -- The actual product theorem remains an explicit input.
  exact poincare_of_actual_smoothing_and_bare_proper_product h p
    (LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing h p) product
```

The theorem retains the exact original literal bare proper-product hypothesis
(the same capped `U`/`W` binder) and the explicit `M : Type` from the smoothing
theorem. Compatible smoothing is derived from the newly proved
`LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing`; it is not
an input.

## Build

Command (run once; no repair required):

```sh
python3 research/git_deepseek/DS-062-actual-product-endpoint/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-062-actual-product-endpoint/ActualProductEndpoint.lean \
  ActualProductEndpoint
```

- Exit code: `0`
- Wall time: `8.491220916` s
- Warnings/errors: none
- Output object: `objects/ActualProductEndpoint.olean`
- Compiler: Lean 4.35.0 (`-DautoImplicit=false`, prepared read-only `LEAN_PATH`)

Terminal axiom check from the build output:

```text
'DS062ActualProductEndpoint.poincare_of_actual_bare_proper_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Only the standard three axioms are used; no `sorry`/`admit`, no new axioms.

## Receipt

- `evidence/1792418343564562000-ActualProductEndpoint.json`
- `evidence/1792418343564562000-ActualProductEndpoint.log`
- `objects/ActualProductEndpoint.olean`

## Remaining assumption / scope

The `product` argument remains an explicit input: the bare unmarked proper-product
statement, specialized to the literal capped construction over the original
puncture topology. This file is therefore a conditional final endpoint. It is
not a proof of the product theorem and not a proof of the original Poincaré
conjecture. No enumeration or prefix lemmas were recreated.

Working tree scope only: no commits performed; host to commit source plus receipt.
