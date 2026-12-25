import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_59C_AllRound1CoresFreeSweep4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Rational angular pinching of the literal model torus, preserving
both complete essential circles and their normal fibers. A sufficiently
strong pinch sends the model punctured torus into any open neighborhood
of the two retained circles of a freely punctured sweep. This changes
the parametrization and puncture rim, not the ambient cap family. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private rotByUnit_norm rotByUnit_left_inv rotByUnit_contDiff
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D
open private torusThickInv_unit_and_v
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D

def cdxUltra25_pinchDen (t : ℝ) (u : Euc2) : ℝ :=
  (1-u 0)+t^2*(1+u 0)

def cdxUltra25_pinchCircle (t : ℝ) (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![((u 0-1)+t^2*(1+u 0))/cdxUltra25_pinchDen t u,
    2*t*u 1/cdxUltra25_pinchDen t u]

private theorem pinch_unit_coords (u : Euc2) (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu,Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs,sq_abs] using h.symm

private theorem pinch_coord_bound (u : Euc2) (hu : ‖u‖ = 1) : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  have h := PiLp.norm_apply_le u (0:Fin 2)
  rw [Real.norm_eq_abs,hu] at h
  exact abs_le.mp h

theorem cdxUltra25_pinchDen_pos (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1) :
    0 < cdxUltra25_pinchDen t u := by
  obtain ⟨h₁,h₂⟩ := pinch_coord_bound u hu
  unfold cdxUltra25_pinchDen
  by_cases h : u 0 = 1
  · rw [h]; positivity
  · have ha : 0 < 1-u 0 := sub_pos.mpr (lt_of_le_of_ne h₂ h)
    have hb : 0 ≤ t^2*(1+u 0) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith

theorem cdxUltra25_pinchCircle_unit (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1) :
    ‖cdxUltra25_pinchCircle t u‖ = 1 := by
  have hd := (cdxUltra25_pinchDen_pos t ht u hu).ne'
  have hsq := pinch_unit_coords u hu
  suffices h : ‖cdxUltra25_pinchCircle t u‖ ^ 2 = 1 by
    nlinarith [norm_nonneg (cdxUltra25_pinchCircle t u)]
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,cdxUltra25_pinchCircle,WithLp.ofLp_toLp,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hd]
  unfold cdxUltra25_pinchDen
  nlinarith [congrArg (fun z : ℝ => 4*t^2*z) hsq]

theorem cdxUltra25_pinchCircle_inverse (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1) :
    cdxUltra25_pinchCircle t⁻¹ (cdxUltra25_pinchCircle t u) = u := by
  have hd := (cdxUltra25_pinchDen_pos t ht u hu).ne'
  have ht' := ht.ne'
  have hD : cdxUltra25_pinchDen t⁻¹ (cdxUltra25_pinchCircle t u) =
      4 / cdxUltra25_pinchDen t u := by
    unfold cdxUltra25_pinchDen cdxUltra25_pinchCircle
    change 1 - ((u 0-1)+t^2*(1+u 0))/(1-u 0+t^2*(1+u 0)) +
      t⁻¹^2*(1+((u 0-1)+t^2*(1+u 0))/(1-u 0+t^2*(1+u 0))) =
      4/(1-u 0+t^2*(1+u 0))
    change 1-u 0+t^2*(1+u 0) ≠ 0 at hd
    field_simp [hd,ht']
    ring
  ext i; fin_cases i
  · change ((cdxUltra25_pinchCircle t u 0 - 1)+t⁻¹^2*(1+cdxUltra25_pinchCircle t u 0)) /
      cdxUltra25_pinchDen t⁻¹ (cdxUltra25_pinchCircle t u) = u 0
    rw [hD]
    change ((((u 0-1)+t^2*(1+u 0))/cdxUltra25_pinchDen t u - 1)+t⁻¹^2*
      (1+((u 0-1)+t^2*(1+u 0))/cdxUltra25_pinchDen t u)) /
      (4 / cdxUltra25_pinchDen t u) = u 0
    field_simp [hd,ht']
    unfold cdxUltra25_pinchDen
    ring
  · change (2*t⁻¹*(cdxUltra25_pinchCircle t u 1)) /
      cdxUltra25_pinchDen t⁻¹ (cdxUltra25_pinchCircle t u) = u 1
    rw [hD]
    change (2*t⁻¹*(2*t*u 1/cdxUltra25_pinchDen t u)) /
      (4 / cdxUltra25_pinchDen t u) = u 1
    field_simp [hd,ht']
    ring

theorem cdxUltra25_pinchCircle_smoothAt (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1) :
    ContDiffAt ℝ ∞ (cdxUltra25_pinchCircle t) u := by
  have h0 : ContDiffAt ℝ ∞ (fun w : Euc2 => w 0) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : Euc2 => w 1) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.contDiffAt
  have hD : ContDiffAt ℝ ∞ (cdxUltra25_pinchDen t) u :=
    (contDiffAt_const.sub h0).add ((contDiffAt_const (c:=t^2)).mul (contDiffAt_const.add h0))
  apply PiLp.contDiff_toLp.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · exact ((h0.sub contDiffAt_const).add
      ((contDiffAt_const (c:=t^2)).mul (contDiffAt_const.add h0))).div hD
      (cdxUltra25_pinchDen_pos t ht u hu).ne'
  · exact ((contDiffAt_const (c:=2*t)).mul h1).div hD (cdxUltra25_pinchDen_pos t ht u hu).ne'

private theorem pinchCircle_anti (t : ℝ) (_ht : 0 < t) :
    cdxUltra25_pinchCircle t torusAntiE0 = torusAntiE0 := by
  ext i; fin_cases i <;> norm_num [cdxUltra25_pinchCircle,cdxUltra25_pinchDen,torusAntiE0]

private theorem pinch_diff_base_sq (u : Euc2) (hu : ‖u‖ = 1) :
    ‖u-torusBaseE0‖^2 = 2*(1-u 0) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,torusBaseE0,PiLp.sub_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [pinch_unit_coords u hu]

private theorem pinch_diff_anti_sq (u : Euc2) (hu : ‖u‖ = 1) :
    ‖u-torusAntiE0‖^2 = 2*(1+u 0) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,torusAntiE0,PiLp.sub_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith [pinch_unit_coords u hu]

/-- Explicit uniform estimate on the complement of the small base arc.
No pointwise or generic perturbation premise. -/
theorem cdxUltra25_pinchCircle_far_close (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1)
    (hFar : (1/32:ℝ) ≤ ‖u-torusBaseE0‖^2) :
    ‖cdxUltra25_pinchCircle t u-torusAntiE0‖ ≤ 32*t := by
  have hd := cdxUltra25_pinchDen_pos t ht u hu
  have hu' := pinch_coord_bound u hu
  rw [pinch_diff_base_sq u hu] at hFar
  have hDen : (1/64:ℝ) ≤ cdxUltra25_pinchDen t u := by
    unfold cdxUltra25_pinchDen
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+u 0 by linarith [hu'.1])]
  have hEq : ‖cdxUltra25_pinchCircle t u-torusAntiE0‖^2 =
      4*t^2*(1+u 0)/cdxUltra25_pinchDen t u := by
    rw [pinch_diff_anti_sq _ (cdxUltra25_pinchCircle_unit t ht u hu)]
    change 2*(1+((u 0-1)+t^2*(1+u 0))/cdxUltra25_pinchDen t u) =
      4*t^2*(1+u 0)/cdxUltra25_pinchDen t u
    field_simp [hd.ne']
    unfold cdxUltra25_pinchDen
    ring
  have hSq : ‖cdxUltra25_pinchCircle t u-torusAntiE0‖^2 ≤ (32*t)^2 := by
    rw [hEq,div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-u 0 by linarith [hu'.2]),
      mul_nonneg (sq_nonneg t) (show 0 ≤ cdxUltra25_pinchDen t u - 1/64 by linarith)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq

def cdxUltra25_pinchTo (p : BoundaryS1) (t : ℝ) (u : Euc2) : Euc2 :=
  cdxUltra25_rotByUnit (-(p:Euc2)) (cdxUltra25_pinchCircle t u)

theorem cdxUltra25_pinchTo_unit (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1) :
    ‖cdxUltra25_pinchTo p t u‖ = 1 := by
  rw [cdxUltra25_pinchTo,rotByUnit_norm _ _ (by rw [norm_neg]; exact norm_eq_one_of_boundaryS1 p)]
  exact cdxUltra25_pinchCircle_unit t ht u hu

private theorem pinchTo_anti (p : BoundaryS1) (t : ℝ) (ht : 0 < t) :
    cdxUltra25_pinchTo p t torusAntiE0 = p.1 := by
  rw [cdxUltra25_pinchTo,pinchCircle_anti t ht]
  ext i; fin_cases i <;> simp [cdxUltra25_rotByUnit,torusAntiE0]

private theorem pinchTo_far_close (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2) (hu : ‖u‖ = 1)
    (hFar : (1/32:ℝ) ≤ ‖u-torusBaseE0‖^2) :
    ‖cdxUltra25_pinchTo p t u - p.1‖ ≤ 32*t := by
  rw [← pinchTo_anti p t ht]
  simp only [cdxUltra25_pinchTo,pinchCircle_anti t ht]
  rw [show cdxUltra25_rotByUnit (-(p:Euc2)) (cdxUltra25_pinchCircle t u) -
      cdxUltra25_rotByUnit (-(p:Euc2)) torusAntiE0 =
      cdxUltra25_rotByUnit (-(p:Euc2)) (cdxUltra25_pinchCircle t u-torusAntiE0) by
    ext i; fin_cases i <;> simp [cdxUltra25_rotByUnit] <;> ring,
    rotByUnit_norm _ _ (by rw [norm_neg]; exact norm_eq_one_of_boundaryS1 p)]
  exact cdxUltra25_pinchCircle_far_close t ht u hu hFar

def cdxUltra25_pinchPair (p q : BoundaryS1) (t : ℝ) (ht : 0 < t) :
    BoundaryS1 × BoundaryS1 → BoundaryS1 × BoundaryS1 :=
  fun w => (⟨cdxUltra25_pinchTo p t w.1.1,mem_sphere_zero_iff_norm.mpr
      (cdxUltra25_pinchTo_unit p t ht w.1.1 (norm_eq_one_of_boundaryS1 w.1))⟩,
    ⟨cdxUltra25_pinchTo q t w.2.1,mem_sphere_zero_iff_norm.mpr
      (cdxUltra25_pinchTo_unit q t ht w.2.1 (norm_eq_one_of_boundaryS1 w.2))⟩)

/-- A literal standard model punctured torus fits inside ANY open
neighborhood of the two free meridian/longitude slices. -/
theorem cdxUltra25_pinchPair_standard_into_open
    (p q : BoundaryS1) {U : Set (BoundaryS1 × BoundaryS1)} (hU : IsOpen U)
    (hCross : (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ U) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      cdxUltra25_pinchPair p q t ht '' torusPunctured2D ⊆ U := by
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc2) 1)
  let X : Set (BoundaryS1 × BoundaryS1) := ({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})
  have hX : IsCompact X := (isCompact_singleton.prod isCompact_univ).union
    (isCompact_univ.prod isCompact_singleton)
  obtain ⟨δ,hδ,hδU⟩ := hX.exists_thickening_subset_open hU hCross
  let t := δ/64
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t,ht,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  apply hδU
  have hw' : (1/16:ℝ) ≤ ‖(w.1:Euc2)-torusBaseE0‖^2+‖(w.2:Euc2)-torusBaseE0‖^2 := hw
  have h : (1/32:ℝ) ≤ ‖(w.1:Euc2)-torusBaseE0‖^2 ∨
      (1/32:ℝ) ≤ ‖(w.2:Euc2)-torusBaseE0‖^2 := by
    by_contra! h
    linarith [h.1,h.2]
  let z := cdxUltra25_pinchPair p q t ht w
  rcases h with h|h
  · refine mem_thickening_iff.mpr ⟨(p,z.2),Or.inl ⟨rfl,mem_univ _⟩,?_⟩
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist z.1 p)]
    change ‖cdxUltra25_pinchTo p t w.1.1-p.1‖ < δ
    exact (pinchTo_far_close p t ht w.1.1 (norm_eq_one_of_boundaryS1 w.1) h).trans_lt (by dsimp [t]; linarith)
  · refine mem_thickening_iff.mpr ⟨(z.1,q),Or.inr ⟨mem_univ _,rfl⟩,?_⟩
    rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist z.2 q)]
    change ‖cdxUltra25_pinchTo q t w.2.1-q.1‖ < δ
    exact (pinchTo_far_close q t ht w.2.1 (norm_eq_one_of_boundaryS1 w.2) h).trans_lt (by dsimp [t]; linarith)

#print axioms cdxUltra25_pinchDen_pos
#print axioms cdxUltra25_pinchCircle_unit
#print axioms cdxUltra25_pinchCircle_inverse
#print axioms cdxUltra25_pinchCircle_smoothAt
#print axioms cdxUltra25_pinchCircle_far_close
#print axioms cdxUltra25_pinchTo_unit
#print axioms cdxUltra25_pinchPair_standard_into_open
end Poincare4DModern.Core
