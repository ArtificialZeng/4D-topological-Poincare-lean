# DS-056 COMPLETE — the same original top-cell holes as a genuine chart family

**Scope**: `research/git_deepseek/DS-056-original-topcell-hole-family/OriginalTopcellHoleFamily.lean`,
namespace `DS056OriginalTopcellHoleFamily`, with the packet's `environment.json`/`compile.py` and own
objects.  Imports `DerivedHandlePair` and `Poincare4D.BasicTopology`; the selected finite top faces `T`,
the original cell charts `c`, every prescribed radius `ρ` and the original outer chart `χ` are the
given ones, unchanged.

## Actual compiler result

```
python3 …/DS-056-original-topcell-hole-family/compile.py …/OriginalTopcellHoleFamily.lean OriginalTopcellHoleFamily
→ exit_code 0, source SHA256 341429967c269136a8e76bfa86a6aecc96a82da80ab0262b9f3a217c023a6426
```
No errors, no warnings.

## Delivered

```lean
def holeChart {M} [TopologicalSpace M] (ρ : ℝ) (hρ : 0 < ρ)
    (c : OpenPartialHomeomorph Euclidean4 Euclidean4) (χ : OpenPartialHomeomorph Euclidean4 M) :
    OpenPartialHomeomorph Euclidean4 M :=
  (Homeomorph.smulOfNeZero ρ hρ.ne').toOpenPartialHomeomorph.trans (c.trans χ)

theorem holeChart_apply  : holeChart ρ hρ c χ x = χ (c (ρ • x))
theorem holeChart_source : (holeChart ρ hρ c χ).source = {x | c (ρ • x) ∈ χ.source}
theorem smul_image_closedBall : (fun x => ρ • x) '' closedBall 0 r = closedBall 0 (ρ * r)
theorem holeChart_image : holeChart ρ hρ c χ '' closedBall 0 r = χ '' (c '' closedBall 0 (ρ * r))

theorem exists_original_topcell_hole_family
    {M} [TopologicalSpace M] [T2Space M]
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (T : Set (Finset Euclidean4)) (hTR : T ⊆ R.faces) (hcard : ∀ s ∈ T, s.card = 5)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (hχ : ∀ s : T, (derivedNeighborhoodCell R s.val).space ⊆ χ.source)
    (c : T → OpenPartialHomeomorph Euclidean4 Euclidean4) (hsrc : ∀ s, (c s).source = univ)
    (hcell : ∀ s, c s '' closedBall 0 1 = (derivedNeighborhoodCell R s.val).space)
    (ρ : T → ℝ) (hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    ∃ d : T → OpenPartialHomeomorph Euclidean4 M,
      (∀ s x, d s x = χ (c s (ρ s • x))) ∧
      (∀ s, closedBall 0 2 ⊆ (d s).source) ∧                      -- proved, not assumed
      (∀ s, d s '' closedBall 0 1 = χ '' (c s '' closedBall 0 (ρ s))) ∧
      (∀ s, d s '' closedBall 0 2 = χ '' (c s '' closedBall 0 (2*ρ s))) ∧
      (∀ s, d s '' closedBall 0 2 ⊆ χ '' (derivedNeighborhoodCell R s.val).space) ∧
      (∀ s, IsCompact (d s '' closedBall 0 2)) ∧
      Pairwise (fun s t => Disjoint (d s '' closedBall 0 2) (d t '' closedBall 0 2)) ∧
      LocallyFinite (fun s => d s '' closedBall 0 2) ∧
      (⋃ s, d s '' closedBall 0 1) = χ '' (⋃ s : T, c s '' closedBall 0 (ρ s))
```

## Axiom audit (`#print axioms`, same run)

Terminal and all five public helpers: `[propext, Classical.choice, Quot.sound]` — no
sorry/admit/sorryAx, no custom axioms, no assumed carrier local finiteness or pairwise separation.

## Proof method

* `d s` is the literal composition of `Homeomorph.smulOfNeZero (ρ s)`, the given `c s` and `χ`; its
  coercion is `x ↦ χ (c s (ρ s • x))` and its source is exactly `{x | c s (ρ s • x) ∈ χ.source}`.
* **Radius-two source is proved**: for `‖x‖ ≤ 2`, `‖ρ s • x‖ = ρ s * ‖x‖ ≤ ρ s * 2 < 1`, so
  `ρ s • x` is in the unit ball, whose `c s`-image is the actual derived cell, contained in `χ.source`
  by `hχ`.
* The scalar homeomorphism sends closed balls of radius 1 and 2 to those of radius `ρ s` and `2 * ρ s`
  (`smul_image_closedBall`, proved from `norm_smul` and the inverse direction), giving both hole-image
  identities.
* Double-carrier containment in `χ '' cell` uses `2 * ρ s < 1` and the unit-cell identity.
* Compactness: `ProperSpace.isCompact_closedBall` restricted to the proven source containment, via
  `IsCompact.image_of_continuousOn` and `(d s).continuousOn`.
* Pairwise disjointness: distinct five-element faces of the actual complex contain neither one another
  (`Finset.eq_of_subset_of_card_le` with `hcard`), so
  `disjoint_derivedNeighborhoodCell_space` gives disjoint **whole original cells**; injectivity of `χ`
  on its own source (`OpenPartialHomeomorph.injOn`) transfers that through the chart without assuming
  global injectivity.
* Local finiteness: `locallyFinite_of_finite` with `Finite T` derived from `T ⊆ R.faces` and
  `[Finite R.faces]`.
* The hole union is `Set.image_iUnion` plus the radius-one identity, so the exact original hole union
  is retained.

## Consumer and boundaries

Supplies exactly the three facts — source containment, pairwise-disjoint doubled carriers and locally
finite doubled carriers — that `OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`
consumes, for the **same** finite top-cell batch and its exact hole union (`c`/`χ`/`ρ` preserved).
One finite batch only: no cross-chart control between successive spatial charts, no new
smoothing/S2/Poincaré claim.  DS025–027 shell isotopy, `OriginalPunctureWholeHoles` and
`exists_topcell_round_chart` were not redone or wrapped.

## Attribution

`disjoint_derivedNeighborhoodCell_space`, `derivedNeighborhoodCell`, `cell`: the pinned Codex/Mathlib
Edwards–Kirby modules, imported unchanged.  `Homeomorph.smulOfNeZero`, `smul_closedBall`,
`OpenPartialHomeomorph.trans_source`/`coe_trans`/`injOn`, `locallyFinite_of_finite`: Mathlib.
