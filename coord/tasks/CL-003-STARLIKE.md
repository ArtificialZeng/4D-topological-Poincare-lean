# CL-003-STARLIKE — Freedman §7, Lemma 7.1 and Theorem 7.2 (pp. 417–419), compact constant-ε form

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003** (Bing criterion, MERGED) and **CL-003-NULL** (countable-null + Lemma 7.1 ⇒ shrinkable, MERGED). This is "CL-003 batch 2b" of the plan in `coord/tasks/CL-003.md`.
- Dependencies: `CL-003`, `CL-003-NULL` (imports `BingShrinking`, `NullShrinking`). Canonical imports: `Poincare4D.SingularFiltration` (`LargeFiberValues`), `Poincare4D.FiniteShrinking` (`NearHomeomorphism`) through them. Everything else is Mathlib.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-STARLIKE/`, `coord/tasks/CL-003-STARLIKE.md` (+ `coord/handoffs/CL-003-STARLIKE-*.md`).
- Source: Freedman 1982 §7, printed pp. 417–419. Definitions (p. 417): open cone `C(Z) = Z × [0,∞)/Z × 0` over a compact metric `Z`; "star-like" set `{(z,t) | 0 ≤ t ≤ q(z)}` with `q` upper semicontinuous; "star-like"-equivalent subset `T` (a neighbourhood of `T` homeomorphic to an open subset of `C(Z)` carrying `T` onto a star-like set); Theorem 7.2. Lemma 7.1 and its proof for star-like-equivalent elements (pp. 418–419): metric on `C(Z)` with properties (1)–(3), nested star-like neighbourhoods `V_j` with continuous radius functions chosen by upper semicontinuity so that each element lies in some `V_j ∖ V_{j−2}`, balls `B_j` of radius `j/n`, the piecewise linear radial homeomorphism `g` "fixed off `V_n ⊆ B_n` and carrying each `V_j ∪ B_j` onto `B_j`", the Claim (points of `B_j ∖ V_j` move less than `1/n`), and the three-case diameter estimate.

## Exact Lean targets (namespace `Poincare4D.BingShrinking`)

Files: `MetricCone.lean` (the cone `Cone Z` as the quotient of `Z × ℝ` collapsing heights `≤ 0`, quotient topology, compatible metric `|s⁺−t⁺| + min s⁺ t⁺ · min (dist z z') 1`, radial maps), `StarLike.lean` (`closedStar`, `openStar`, `starLike := closedStar`, neighbourhood base with continuous radius `exists_continuous_radius`), `RadialPL.lean` (piecewise linear reparametrisations with degenerate pieces, `PLData`, inverse, joint continuity), `StarLikeChart.lean` (`StarLikeChart`, normalisation, saturation, `extendHomeomorph`), `StarLikeLevels.lean` (breakpoints of `g`, Claim, pair estimate), `StarLikeShrinking.lean` (nested levels, main theorems).

```lean
/-- Freedman p. 417: "star-like"-equivalent subset. -/
structure StarLikeChart {X : Type*} [TopologicalSpace X] (T : Set X) where
  Z : Type
  [metricZ : MetricSpace Z]
  [compactZ : CompactSpace Z]
  k : PartialHomeomorph X (Cone Z)
  isOpen_source : IsOpen k.source
  isOpen_target : IsOpen k.target
  q : Z → ℝ
  usc_q : UpperSemicontinuous q
  nonneg_q : ∀ z, 0 ≤ q z
  subset_source : T ⊆ k.source
  image_eq : k '' T = starLike q

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] {π : X → Y} (hπ : Continuous π)

/-- Lemma 7.1 (pp. 418–419), compact form. -/
theorem fibreLocallyShrinkable_of_starLikeChart
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite) (y₀ : Y)
    (c₀ : StarLikeChart (π ⁻¹' {y₀})) : FibreLocallyShrinkable π y₀

variable [CompactSpace Y]

/-- Theorem 7.2 (p. 417), compact constant-ε form. -/
theorem shrinkable_of_countableNull_of_starLike
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y}))) : Shrinkable π

theorem nearHomeomorphism_of_countableNull_of_starLike (hsurj : Function.Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y}))) : NearHomeomorphism π
```

`FibreLocallyShrinkable`, `Shrinkable`, `LargeFiberValues`, `NearHomeomorphism` are the definitions of CL-003 / CL-003-NULL / the canonical library (unchanged).

## Faithfulness notes

- The cone is presented as `Z × ℝ / (Z × (−∞,0])`, homeomorphic to Freedman's `Z × [0,∞)/Z × 0`; its topology is the quotient topology and the metric is proved compatible (`Cone.isOpen_iff_forall_ball`, compactness of `Z` used at the cone point). Properties (1)–(3) of p. 418 hold for this metric (`dist_mk_same_dir`, the explicit formula).
- "Star-like" uses Freedman's upper semicontinuous radius; the chart is a `PartialHomeomorph` with open source/target (this Mathlib's `PartialHomeomorph` does not carry openness).
- Freedman's "assume the maximum radius is `< 1`" is the radial rescaling `StarLikeChart.exists_normalized`; "`k(T)` has a neighbourhood base of star-like sets with continuous radius" is `exists_continuous_radius` (partition of unity between the usc `q` and the exit radius).
- Freedman's `g` is realised with a fixed number of pieces whose breakpoints are cut off at `r n` (degenerate pieces allowed), so that `g` is fixed off `V_n`; the three-case estimate is replaced by the equivalent pointwise bound `pl_pair_estimate` (`|φ t' − φ t| ≤ |t' − t| + 2/n`) plus `φ t ≤ t + 1/n`, giving `d(g w, g w') ≤ d(w, w') + 3/n` (hence `n > 6/δ`).
- Only the compact, constant-ε version is proved (as in CL-003 / CL-003-NULL); the majorant form is `CL-003-MAJORANT`. Nothing about Theorem 7.4, §8 or Theorem 1.1 is claimed.

## Nonvacuity and consumers

- A one-point fibre is trivially locally shrinkable (`fibreLocallyShrinkable_of_subsingleton`); `shrinkable_id`. A flat 2-cell or point in a 4-manifold is star-like-equivalent via a chart to `Cone(S³) ≅ ℝ⁴` — this identification is the first item of CL-004 (§8) and is not part of this task.
- Consumers: CL-004 (§8 Edwards): Step 2 (Theorem 7.2 for null flat 2-cells, p. 428), the type-II elements of Theorem 8.3 (pp. 430–431); the countable-null sphere shrinking of the canonical library in the same `LargeFiberValues` shape.

## Completion criteria

`tools/lean_check.py --task CL-003-STARLIKE` on the eight files in dependency order (`BingShrinking`, `NullShrinking`, `MetricCone`, `StarLike`, `RadialPL`, `StarLikeChart`, `StarLikeLevels`, `StarLikeShrinking`), all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of the exact statements and of the chart definition against p. 417; handoff with page references.
