import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostRelativeExcision4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePrepared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 01 — parabola-lens relative collar excision in the exact piece shape

`P1APreparedStage3Output_piece.excision` has the type

`P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
  (stage3WhitneyObstacle P S.F')`.

Its `B k` is the image of the closed outer half of the collar annulus. It is not the parabola box
`Φ_col k '' boostParabBox r₀` that the Boost lane uses. This module turns the compiled Boost charts
(`BKKPR15_16Stage4_BoostRelativeExcision4D`) into constructors for exactly this field.

1. `swarmW01AnnulusToParab`: the homeomorphism `boostAnnulusOpen δ ≃ₜ boostParabOpen r₀ δ` through the
   common cube `a4CubeOpen (1 + δ)`. It sends the collar box `boostAnnulusBox` onto `boostParabBox r₀`,
   and the annulus obstacle `boostAnnulusObstacle (4 / r₀)` onto the Hopf-linked parabola sheets
   `range parabSheetF ∪ range parabSheetG`.
2. `swarmW01_handleToEuc4_closedHalf`: in handle coordinates, `outerCollarClosedHalf` is exactly
   `boostAnnulusBox`.
3. `swarmW01Excision_of_annulusChartsSetEq` (core, set form), `swarmW01Excision_of_annulusCollarCharts`
   and `swarmW01Excision_of_parabCollarCharts` (pointwise forms): excision
   for `B k = c k '' outerCollarClosedHalf`. Only the set form is compatible with a `C¹` collar:
   Boost's obstacle has a crease and its square/disc chart has corners, so a collar that agrees with
   these charts pointwise is not smooth there. The annulus versions take charts `Ψ k` in annulus
   coordinates. The parabola version takes parabola-lens charts `Φ k` (A4 / Boost style) and uses
   `Ψ k := Φ k ∘ swarmW01AnnulusToParab`.
4. `swarmW01PieceExcision_of_annulusChartsSetEq`, `swarmW01PieceExcision_of_annulusCollarCharts` and
   `swarmW01PieceExcision_of_parabCollarCharts`: the same, specialised to a
   `S : Stage3CleanDualOutput` and the obstacle `stage3WhitneyObstacle P S.F'`. Each returns the
   literal type of the `excision` field.
5. Model geometry used by the producers:
   - the annulus obstacle lies in `{‖u‖ ≥ 3/4}`, so the inner seam `{‖u‖ = 1/2}` misses it;
   - the only sheet crossings are the two corners `u = (±3/4, 0)`, `v = 0`, both inside the closed
     half;
   - the parabola corners `(0, ±1, 0, 0)` lie in `boostParabBox r₀`;
   - radius hierarchy: with `ρ_col := 4 r₀`, every point at distance `≥ ρ_col` from
     `parabLensBdry4D` (for example pipe tubes at offset `r_pipe ≥ ρ_col`) misses
     `boostParabOpen r₀ δ`. Through any chart that is injective on a common domain, the images are
     disjoint.

No result here constructs a global Whitney family. The chart hypotheses of item 4 are obligations of
the Stage 3 producer (Module 02).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ModelCharts

/-- The collar-annulus coordinates and the parabola-lens coordinates, identified through the common
cube model `a4CubeOpen (1 + δ)`. -/
def swarmW01AnnulusToParab {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hδ' : δ ≤ 1 / 4) :
    boostAnnulusOpen δ ≃ₜ boostParabOpen r₀ δ :=
  (boostAnnulusToCube (hδ'.trans (by norm_num))).trans (boostParabToCube hr₀ hr₀' hδ').symm

lemma swarmW01AnnulusToParab_cube {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hδ' : δ ≤ 1 / 4)
    (x : boostAnnulusOpen δ) :
    boostParabToCube hr₀ hr₀' hδ' (swarmW01AnnulusToParab hr₀ hr₀' hδ' x) =
      boostAnnulusToCube (hδ'.trans (by norm_num)) x := by
  unfold swarmW01AnnulusToParab
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- The collar box corresponds exactly to the parabola box. -/
theorem swarmW01AnnulusToParab_mem_box_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostAnnulusOpen δ) :
    x.1 ∈ boostAnnulusBox ↔ (swarmW01AnnulusToParab hr₀ hr₀' hδ' x).1 ∈ boostParabBox r₀ := by
  rw [boostAnnulusToCube_mem_box_iff (hδ'.trans (by norm_num)),
    boostParabToCube_mem_box_iff hr₀ hr₀' hδ', swarmW01AnnulusToParab_cube]

/-- The annulus obstacle of slope `4 / r₀` corresponds exactly to the two Hopf-linked parabola
sheets. -/
theorem swarmW01AnnulusToParab_mem_sheets_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostAnnulusOpen δ) :
    x.1 ∈ boostAnnulusObstacle (4 / r₀) ↔
      (swarmW01AnnulusToParab hr₀ hr₀' hδ' x).1 ∈
        Set.range parabSheetF ∪ Set.range parabSheetG := by
  rw [boostAnnulusToCube_mem_obstacle_iff (hδ'.trans (by norm_num)),
    boostParabToCube_mem_sheets_iff hr₀ hr₀' hδ', swarmW01AnnulusToParab_cube]

/-- In handle coordinates the closed outer half of the collar annulus is exactly
`boostAnnulusBox`. -/
theorem swarmW01_handleToEuc4_closedHalf :
    (fun p : outerCollarAnnulus => handleToEuc4 p.1) '' outerCollarClosedHalf = boostAnnulusBox := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 1 / 2 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2)))).1‖ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2)))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2)))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hp, norm_le_one_of_closedD2 p.1.1, norm_le_one_of_closedD2 p.1.2⟩
  · rintro ⟨h1, h2, h3⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h2⟩
    let v : ClosedD2 := ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h3⟩
    have hp : (1 / 4 : ℝ) ≤ ‖((u, v) : StandardHandle).1.1‖ := by
      change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖
      linarith
    refine ⟨⟨(u, v), hp⟩, h1, ?_⟩
    change euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) = x
    exact euc2ProdToEuc4_euc4ToEuc2Prod x

/-- The annulus obstacle lies in `{‖u‖ ≥ 3/4}`. -/
theorem swarmW01_annulusObstacle_outer {lam : ℝ} {x : Euc4}
    (hx : x ∈ boostAnnulusObstacle lam) : (3 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖ := by
  rcases hx with ⟨_, h⟩ | ⟨_, h⟩
  · have := le_max_left 0 (lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖))
    linarith
  · have := le_max_left 0 (-lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖))
    linarith

/-- The inner part `{‖u‖ < 3/4}` of the collar coordinates, in particular the inner seam
`{‖u‖ = 1/2}`, misses the annulus obstacle. -/
theorem swarmW01_annulusObstacle_inner_free {lam : ℝ} {x : Euc4}
    (hx : ‖(euc4ToEuc2Prod x).1‖ < 3 / 4) : x ∉ boostAnnulusObstacle lam := fun h =>
  absurd (swarmW01_annulusObstacle_outer h) (not_le.mpr hx)

/-- The two annulus sheets cross only at the corners `u = (±3/4, 0)`, `v = 0`. -/
theorem swarmW01_annulusSheets_cross_iff {lam : ℝ} (hlam : 0 < lam) (x : Euc4) :
    (((euc4ToEuc2Prod x).2 0 = 0 ∧
        4 * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) =
          max 0 (lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖))) ∧
      ((euc4ToEuc2Prod x).2 1 = 0 ∧
        4 * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) =
          max 0 (-lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖)))) ↔
      ((euc4ToEuc2Prod x).2 = 0 ∧ ‖(euc4ToEuc2Prod x).1‖ = 3 / 4 ∧ (euc4ToEuc2Prod x).1 1 = 0) := by
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  constructor
  · rintro ⟨⟨hv0, h0⟩, ⟨hv1, h1⟩⟩
    have hv : v = 0 := by
      ext i; fin_cases i
      · exact hv0
      · exact hv1
    have hmax : max 0 (lam * (u 1 / ‖u‖)) = max 0 (-lam * (u 1 / ‖u‖)) := h0.symm.trans h1
    have hs : u 1 / ‖u‖ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hA : max 0 (lam * (u 1 / ‖u‖)) = 0 :=
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos hlam.le hneg.le)
        have hB : 0 < max 0 (-lam * (u 1 / ‖u‖)) :=
          lt_max_of_lt_right (by nlinarith)
        linarith
      · have hA : 0 < max 0 (lam * (u 1 / ‖u‖)) := lt_max_of_lt_right (mul_pos hlam hpos)
        have hB : max 0 (-lam * (u 1 / ‖u‖)) = 0 :=
          max_eq_left (by nlinarith)
        linarith
    have hnorm : ‖u‖ = 3 / 4 := by
      rw [hs, mul_zero, max_self] at h0
      linarith
    have hu1 : u 1 = 0 := by
      rcases div_eq_zero_iff.mp hs with h | h
      · exact h
      · rw [hnorm] at h; norm_num at h
    exact ⟨hv, hnorm, hu1⟩
  · rintro ⟨hv, hnorm, hu1⟩
    have hv0 : v 0 = 0 := by rw [hv]; rfl
    have hv1 : v 1 = 0 := by rw [hv]; rfl
    refine ⟨⟨hv0, ?_⟩, ⟨hv1, ?_⟩⟩ <;> rw [hu1, hnorm] <;> norm_num

/-- The two sheet crossings lie in the closed half of the collar (the model form of
`whitneyPair_in_collar`). -/
theorem swarmW01_annulusCorner_mem_box {x : Euc4}
    (hx : (euc4ToEuc2Prod x).2 = 0 ∧ ‖(euc4ToEuc2Prod x).1‖ = 3 / 4) : x ∈ boostAnnulusBox := by
  refine ⟨by rw [hx.2]; norm_num, by rw [hx.2]; norm_num, by rw [hx.1, norm_zero]; norm_num⟩

end ModelCharts

section ParabolaModelGeometry

lemma swarmW01_parabRadius_corner (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    boostParabRadius (WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0]) = 1 := by
  unfold boostParabRadius
  change σ ^ 2 + |(0 : ℝ)| = 1
  rcases hσ with rfl | rfl <;> norm_num

/-- Both parabola corners `(0, ±1, 0, 0)` lie in the closed parabola box. -/
theorem swarmW01_parabCorner_mem_box {r₀ : ℝ} (hr₀ : 0 < r₀) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0] : Euc4) ∈ boostParabBox r₀ := by
  have hR := swarmW01_parabRadius_corner σ hσ
  refine ⟨by rw [hR]; norm_num, ?_, ?_, ?_⟩
  · change |(0 : ℝ)| ≤ r₀
    rw [abs_zero]; exact hr₀.le
  · rw [hR]; norm_num; positivity
  · change |(0 : ℝ)| ≤ r₀
    rw [abs_zero]; exact hr₀.le

/-- The corners are the double points of the parabola sheets. -/
theorem swarmW01_parabCorner_eq_sheets (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    parabSheetF (WithLp.toLp 2 ![σ, 0]) = WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0] ∧
      parabSheetG (WithLp.toLp 2 ![0, σ]) = WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0] := by
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · unfold parabSheetF
    congr 1
    ext i; fin_cases i <;> simp [hsq]
  · unfold parabSheetG
    congr 1
    ext i; fin_cases i <;> simp [hsq]

/-- Radius hierarchy, model form. With `ρ_col := 4 r₀`, every point whose distance from the
Whitney circle `parabLensBdry4D` is at least `ρ_col` misses the open collar `boostParabOpen r₀ δ`. -/
theorem swarmW01_not_mem_parabOpen_of_far {r₀ δ ρ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hρ : 4 * r₀ ≤ ρ) {x : Euc4}
    (hx : ρ ≤ Metric.infDist x parabLensBdry4D) : x ∉ boostParabOpen r₀ δ := by
  intro hmem
  have hth := boostParabOpen_subset_thickening hr₀ hr₀' hδ hδ' hmem
  rw [Metric.mem_thickening_iff_infDist_lt
    (⟨WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0], by
      refine ⟨rfl, rfl, ?_, Or.inl ?_⟩
      · change |(1 : ℝ)| ≤ 1; norm_num
      · change (0 : ℝ) = 1 ^ 2 - 1; norm_num⟩)] at hth
  linarith

/-- Radius hierarchy, set form: a set kept at distance `≥ ρ` from the Whitney circle, with
`4 r₀ ≤ ρ`, is disjoint from the open collar. This applies to pipe tubes with offset
`r_pipe ≥ ρ_col = 4 r₀` and to corner-chart pieces at scale `σ > r_pipe`. -/
theorem swarmW01_disjoint_parabOpen_of_far {r₀ δ ρ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hρ : 4 * r₀ ≤ ρ) {Z : Set Euc4}
    (hZ : ∀ z ∈ Z, ρ ≤ Metric.infDist z parabLensBdry4D) :
    Disjoint Z (boostParabOpen r₀ δ) :=
  Set.disjoint_left.mpr fun z hz =>
    swarmW01_not_mem_parabOpen_of_far hr₀ hr₀' hδ hδ' hρ (hZ z hz)

/-- Radius hierarchy, manifold form: through a chart injective on a domain containing both sets, a
far set and the collar have disjoint images. -/
theorem swarmW01_disjoint_image_parabOpen_of_far {M : Type} {Φ : Euc4 → M} {D : Set Euc4}
    (hΦ : Set.InjOn Φ D) {r₀ δ ρ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hρ : 4 * r₀ ≤ ρ) {Z : Set Euc4} (hZD : Z ⊆ D)
    (hOD : boostParabOpen r₀ δ ⊆ D)
    (hZ : ∀ z ∈ Z, ρ ≤ Metric.infDist z parabLensBdry4D) :
    Disjoint (Φ '' Z) (Φ '' boostParabOpen r₀ δ) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← hΦ.image_inter hZD hOD,
    (swarmW01_disjoint_parabOpen_of_far hr₀ hr₀' hδ hδ' hρ hZ).inter_eq, Set.image_empty]

end ParabolaModelGeometry

section CollarExcision

variable {M : Type} [MetricSpace M] {κ : Type} {r : M → HalfLine} {η_fill : ControlRadius}
  {A : Set M}

/-- **Excision for `B k = c k '' outerCollarClosedHalf` from annulus-coordinate charts (set form).**
`Ψ k` is a topological open embedding on `boostAnnulusOpen (δ k)`. It carries the annulus obstacle
onto `A`, and the collar half onto the same SET as `Ψ k '' boostAnnulusBox`. Only the image is
compared, so the collar may be a smooth parametrisation while `Ψ k` is merely a homeomorphism. This is
the form compatible with `P1APreparedStage3Output_piece.collarExt_smooth`: the PL obstacle
`boostAnnulusObstacle` has a crease at the corners, so no `C¹` chart can carry it onto smooth sheets. -/
def swarmW01Excision_of_annulusChartsSetEq
    (c : κ → outerCollarAnnulus → M) (Ψ : κ → Euc4 → M) (δ lam : κ → ℝ)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => Ψ k x.1))
    (hB : ∀ k, c k '' outerCollarClosedHalf = Ψ k '' boostAnnulusBox)
    (U_lf : LocallyFinite (fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Ψ k '' boostAnnulusOpen (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostAnnulusOpen (δ k) →
      (Ψ k x ∈ A ↔ x ∈ boostAnnulusObstacle (lam k))) :
    P1ARelativeCollarExcision (fun k => c k '' outerCollarClosedHalf) r η_fill A := by
  let U : κ → Set M := fun k => Ψ k '' boostAnnulusOpen (δ k)
  have hRangeEq : ∀ k, Set.range (fun x : boostAnnulusOpen (δ k) => Ψ k x.1) = U k := fun k => by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hU_open : ∀ k, IsOpen (U k) := fun k => by
    rw [← hRangeEq k]; exact (hOpenEmb k).isOpen_range
  let eΨ : ∀ k, boostAnnulusOpen (δ k) ≃ₜ U k := fun k =>
    (hOpenEmb k).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hRangeEq k))
  have heΨ_val : ∀ k (x : boostAnnulusOpen (δ k)), (eΨ k x).1 = Ψ k x.1 := fun _ _ => rfl
  let e : ∀ k, U k ≃ₜ a4CubeOpen (1 + δ k) := fun k =>
    (eΨ k).symm.trans (boostAnnulusToCube (hδ' k))
  have hy : ∀ k (y : U k), y.1 = Ψ k ((eΨ k).symm y).1 := fun k y => by
    have := congrArg Subtype.val ((eΨ k).apply_symm_apply y)
    rw [heΨ_val] at this
    exact this.symm
  refine p1aRelativeCollarExcision_of_flatTransverseCharts_Boost U hU_open U_lf U_pw
    (fun k => by
      rw [hB k]
      exact Set.image_mono (boostAnnulusBox_subset_open (hδ k)))
    small lam hlam δ hδ e ?_ ?_
  · intro k y
    have heq : e k y = boostAnnulusToCube (hδ' k) ((eΨ k).symm y) := rfl
    rw [heq, ← boostAnnulusToCube_mem_box_iff (hδ' k) ((eΨ k).symm y), hB k, hy k y]
    constructor
    · rintro ⟨x', hx'B, hEq⟩
      have hx'O : x' ∈ boostAnnulusOpen (δ k) := boostAnnulusBox_subset_open (hδ k) hx'B
      have hsub : (⟨x', hx'O⟩ : boostAnnulusOpen (δ k)) = (eΨ k).symm y :=
        (hOpenEmb k).injective hEq
      exact (congrArg Subtype.val hsub) ▸ hx'B
    · intro hxB
      exact ⟨((eΨ k).symm y).1, hxB, rfl⟩
  · intro k y
    have heq : e k y = boostAnnulusToCube (hδ' k) ((eΨ k).symm y) := rfl
    rw [heq, ← boostAnnulusToCube_mem_obstacle_iff (hδ' k) ((eΨ k).symm y), hy k y]
    exact hA k _ ((eΨ k).symm y).2

omit [MetricSpace M] in
/-- The collar half is the image of `boostAnnulusBox` when the collar agrees with `Ψ ∘ handleToEuc4`
on the closed half. -/
theorem swarmW01_collarHalf_eq_of_pointwise (c : outerCollarAnnulus → M) (Ψ : Euc4 → M)
    (hc : ∀ (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf → c p = Ψ (handleToEuc4 p.1)) :
    c '' outerCollarClosedHalf = Ψ '' boostAnnulusBox := by
  rw [← swarmW01_handleToEuc4_closedHalf, Set.image_image]
  exact Set.image_congr fun p hp => hc p hp

/-- **Excision for `B k = c k '' outerCollarClosedHalf` from annulus-coordinate charts (pointwise
form).** The collar agrees with `Ψ k ∘ handleToEuc4` on its closed half. This forces the collar to be
only topological near the corners; see `swarmW01Excision_of_annulusChartsSetEq`. -/
def swarmW01Excision_of_annulusCollarCharts
    (c : κ → outerCollarAnnulus → M) (Ψ : κ → Euc4 → M) (δ lam : κ → ℝ)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => Ψ k x.1))
    (hc : ∀ k (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf → c k p = Ψ k (handleToEuc4 p.1))
    (U_lf : LocallyFinite (fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Ψ k '' boostAnnulusOpen (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostAnnulusOpen (δ k) →
      (Ψ k x ∈ A ↔ x ∈ boostAnnulusObstacle (lam k))) :
    P1ARelativeCollarExcision (fun k => c k '' outerCollarClosedHalf) r η_fill A :=
  swarmW01Excision_of_annulusChartsSetEq c Ψ δ lam hδ hδ' hlam hOpenEmb
    (fun k => swarmW01_collarHalf_eq_of_pointwise (c k) (Ψ k) (hc k)) U_lf U_pw small hA

/-- **Excision for `B k = c k '' outerCollarClosedHalf` from parabola-lens collar charts.**
`Φ k` is a topological open embedding on `boostParabOpen (r₀ k) (δ k)` that carries the Hopf-linked
sheets `parabSheetF ∪ parabSheetG` onto `A`. The collar agrees on its closed half with
`Φ k ∘ swarmW01AnnulusToParab`. `swarmW01AnnulusToParab` is only a homeomorphism (square/disc
corners, `max 0` crease), so such a collar is not `C¹` near the corners. -/
def swarmW01Excision_of_parabCollarCharts
    (c : κ → outerCollarAnnulus → M) (Φ : κ → Euc4 → M) (r₀ δ : κ → ℝ)
    (hr₀ : ∀ k, 0 < r₀ k) (hr₀' : ∀ k, r₀ k ≤ 1 / 4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1 / 4)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostParabOpen (r₀ k) (δ k) => Φ k x.1))
    (hc : ∀ k (p : outerCollarAnnulus) (hp : p ∈ outerCollarClosedHalf),
      c k p = Φ k (swarmW01AnnulusToParab (hr₀ k) (hr₀' k) (hδ' k)
        ⟨handleToEuc4 p.1, boostAnnulusBox_subset_open (hδ k)
          (swarmW01_handleToEuc4_closedHalf ▸ Set.mem_image_of_mem _ hp)⟩).1)
    (U_lf : LocallyFinite (fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Φ k '' boostParabOpen (r₀ k) (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostParabOpen (r₀ k) (δ k) →
      (Φ k x ∈ A ↔ x ∈ Set.range parabSheetF ∪ Set.range parabSheetG)) :
    P1ARelativeCollarExcision (fun k => c k '' outerCollarClosedHalf) r η_fill A := by
  classical
  let h : ∀ k, boostAnnulusOpen (δ k) ≃ₜ boostParabOpen (r₀ k) (δ k) := fun k =>
    swarmW01AnnulusToParab (hr₀ k) (hr₀' k) (hδ' k)
  let Ψ : κ → Euc4 → M := fun k x =>
    if hx : x ∈ boostAnnulusOpen (δ k) then Φ k (h k ⟨x, hx⟩).1 else Φ k x
  have hΨ : ∀ k (x : boostAnnulusOpen (δ k)), Ψ k x.1 = Φ k (h k x).1 := fun k x => by
    simp only [Ψ, dite_eq_left x.2]
  have hΨfun : ∀ k, (fun x : boostAnnulusOpen (δ k) => Ψ k x.1) =
      (fun y : boostParabOpen (r₀ k) (δ k) => Φ k y.1) ∘ h k := fun k => by
    funext x; exact hΨ k x
  have hImg : ∀ k, Ψ k '' boostAnnulusOpen (δ k) = Φ k '' boostParabOpen (r₀ k) (δ k) := fun k => by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(h k ⟨x, hx⟩).1, (h k ⟨x, hx⟩).2, (hΨ k ⟨x, hx⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨((h k).symm ⟨z, hz⟩).1, ((h k).symm ⟨z, hz⟩).2, ?_⟩
      rw [hΨ k ((h k).symm ⟨z, hz⟩), Homeomorph.apply_symm_apply]
  refine swarmW01Excision_of_annulusCollarCharts c Ψ δ (fun k => 4 / r₀ k) hδ
    (fun k => (hδ' k).trans (by norm_num))
    (fun k => by rw [le_div_iff₀ (hr₀ k)]; linarith [hr₀' k])
    (fun k => by rw [hΨfun k]; exact (hOpenEmb k).comp (h k).isOpenEmbedding)
    (fun k p hp => by
      rw [hc k p hp]
      exact (hΨ k _).symm)
    (by simpa only [hImg] using U_lf)
    (by simpa only [hImg] using U_pw)
    (fun k => by rw [hImg k]; exact small k) ?_
  intro k x hx
  rw [hΨ k ⟨x, hx⟩, hA k _ (h k ⟨x, hx⟩).2]
  exact (swarmW01AnnulusToParab_mem_sheets_iff (hr₀ k) (hr₀' k) (hδ' k) ⟨x, hx⟩).symm

end CollarExcision

section PieceField

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- **The literal `excision` field of `P1APreparedStage3Output_piece`**, from parabola-lens collar
charts of the Stage 3 output `S`: for every Whitney index `k`, `Φ k` is an open embedding on
`boostParabOpen (r₀ k) (δ k)`, it carries `parabSheetF ∪ parabSheetG` exactly onto
`stage3WhitneyObstacle P S.F'`, and the collar of `S` agrees on its closed half with
`Φ k ∘ swarmW01AnnulusToParab`. -/
def swarmW01PieceExcision_of_parabCollarCharts (S : Stage3CleanDualOutput P δ_3)
    (Φ : S.κ → Euc4 → M) (r₀ δ : S.κ → ℝ)
    (hr₀ : ∀ k, 0 < r₀ k) (hr₀' : ∀ k, r₀ k ≤ 1 / 4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1 / 4)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostParabOpen (r₀ k) (δ k) => Φ k x.1))
    (hc : ∀ k (p : outerCollarAnnulus) (hp : p ∈ outerCollarClosedHalf),
      (S.outerCollar k).collarMap p = Φ k (swarmW01AnnulusToParab (hr₀ k) (hr₀' k) (hδ' k)
        ⟨handleToEuc4 p.1, boostAnnulusBox_subset_open (hδ k)
          (swarmW01_handleToEuc4_closedHalf ▸ Set.mem_image_of_mem _ hp)⟩).1)
    (U_lf : LocallyFinite (fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Φ k '' boostParabOpen (r₀ k) (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostParabOpen (r₀ k) (δ k) →
      (Φ k x ∈ stage3WhitneyObstacle P S.F' ↔
        x ∈ Set.range parabSheetF ∪ Set.range parabSheetG)) :
    P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r
      η_fill (stage3WhitneyObstacle P S.F') :=
  swarmW01Excision_of_parabCollarCharts (fun k => (S.outerCollar k).collarMap) Φ r₀ δ
    hr₀ hr₀' hδ hδ' hOpenEmb hc U_lf U_pw small hA

/-- The same field from annulus-coordinate charts. -/
def swarmW01PieceExcision_of_annulusCollarCharts (S : Stage3CleanDualOutput P δ_3)
    (Ψ : S.κ → Euc4 → M) (δ lam : S.κ → ℝ)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => Ψ k x.1))
    (hc : ∀ k (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf →
      (S.outerCollar k).collarMap p = Ψ k (handleToEuc4 p.1))
    (U_lf : LocallyFinite (fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Ψ k '' boostAnnulusOpen (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostAnnulusOpen (δ k) →
      (Ψ k x ∈ stage3WhitneyObstacle P S.F' ↔ x ∈ boostAnnulusObstacle (lam k))) :
    P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r
      η_fill (stage3WhitneyObstacle P S.F') :=
  swarmW01Excision_of_annulusCollarCharts (fun k => (S.outerCollar k).collarMap) Ψ δ lam
    hδ hδ' hlam hOpenEmb hc U_lf U_pw small hA

/-- The `excision` field from annulus-coordinate charts in set form, the version compatible with a
smooth collar (`collarExt_smooth`): only `collarMap '' outerCollarClosedHalf = Ψ k '' boostAnnulusBox`
is required. -/
def swarmW01PieceExcision_of_annulusChartsSetEq (S : Stage3CleanDualOutput P δ_3)
    (Ψ : S.κ → Euc4 → M) (δ lam : S.κ → ℝ)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenEmb : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => Ψ k x.1))
    (hB : ∀ k, (S.outerCollar k).collarMap '' outerCollarClosedHalf = Ψ k '' boostAnnulusBox)
    (U_lf : LocallyFinite (fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Ψ k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Ψ k '' boostAnnulusOpen (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostAnnulusOpen (δ k) →
      (Ψ k x ∈ stage3WhitneyObstacle P S.F' ↔ x ∈ boostAnnulusObstacle (lam k))) :
    P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r
      η_fill (stage3WhitneyObstacle P S.F') :=
  swarmW01Excision_of_annulusChartsSetEq (fun k => (S.outerCollar k).collarMap) Ψ δ lam
    hδ hδ' hlam hOpenEmb hB U_lf U_pw small hA

end PieceField

#print axioms swarmW01AnnulusToParab_mem_box_iff
#print axioms swarmW01AnnulusToParab_mem_sheets_iff
#print axioms swarmW01_handleToEuc4_closedHalf
#print axioms swarmW01_annulusObstacle_inner_free
#print axioms swarmW01_annulusSheets_cross_iff
#print axioms swarmW01_annulusCorner_mem_box
#print axioms swarmW01_parabCorner_mem_box
#print axioms swarmW01_parabCorner_eq_sheets
#print axioms swarmW01_not_mem_parabOpen_of_far
#print axioms swarmW01_disjoint_parabOpen_of_far
#print axioms swarmW01_disjoint_image_parabOpen_of_far
#print axioms swarmW01Excision_of_annulusChartsSetEq
#print axioms swarmW01_collarHalf_eq_of_pointwise
#print axioms swarmW01PieceExcision_of_annulusChartsSetEq
#print axioms swarmW01Excision_of_annulusCollarCharts
#print axioms swarmW01Excision_of_parabCollarCharts
#print axioms swarmW01PieceExcision_of_parabCollarCharts
#print axioms swarmW01PieceExcision_of_annulusCollarCharts

end Poincare4DModern.Core
