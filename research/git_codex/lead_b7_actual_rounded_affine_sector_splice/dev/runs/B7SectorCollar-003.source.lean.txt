import B7SectorNormal

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContinuousMap
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts
open B7RimGerm (radialDepth rimPoint)
open B7FullRim (shift shift_model collar_shift eq_shift_of_collar)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable (P : Scale)

def targetRadius (δ r : ℝ) (q : Ambient) : ℝ := r + (normal P (forwardNormal δ q)).re

def lift (δ r : ℝ) (q : Ambient) : Ambient :=
  ((q.1.re : ℂ) + ((normal P (forwardNormal δ q)).im : ℂ) * Complex.I,
    (targetRadius P δ r q / ‖q.2‖) • q.2)

def tube (C' : SeamCollar B' s') (η : ℝ) : Set Ambient :=
  seamModel s'.delta C'.ε ∩ {q | ‖forwardNormal s'.delta q‖ < η}

def domain (C' : SeamCollar B' s') (η : ℝ) : Set (Stage S n) :=
  C'.Γ '' tube C' η

/-- Uniform choices ensuring that the annulus beyond the cutoff is in the same old crossing. -/
structure Fits (C' : SeamCollar B' s') (C : SeamCollar B s) (r η : ℝ) : Prop where
  b_lt : P.b < η
  source_lt : η < C'.ε
  depth_lt : P.lam * η < C.ε
  radius_pos : P.lam * η < r
  radius_lt : r + P.lam * η < s.delta

variable {P} {δ r η : ℝ}

theorem forwardNormal_represent (q : Ambient) :
    forwardNormal δ q = rotateNormal (radialDepth δ q) := rfl

theorem forwardNormal_norm (q : Ambient) :
    ‖forwardNormal δ q‖ = ‖radialDepth δ q‖ := by
  rw [forwardNormal_represent, rotateNormal, norm_mul, norm_neg]
  rw [Circle.norm_coe, mul_one]

theorem rad_re (q : Ambient) : (radialDepth δ q).re = ‖q.2‖ - δ := by simp [radialDepth]
theorem rad_im (q : Ambient) : (radialDepth δ q).im = q.1.im := by simp [radialDepth]

theorem lift_phase (q : Ambient) : (lift P δ r q).1.re = q.1.re := by simp [lift]
theorem lift_depth (q : Ambient) :
    (lift P δ r q).1.im = (normal P (forwardNormal δ q)).im := by simp [lift]

theorem forwardNormal_shift (j : ℤ) (q : Ambient) :
    forwardNormal δ (shift j q) = forwardNormal δ q := by simp [forwardNormal, shift]

theorem lift_shift (j : ℤ) (q : Ambient) : lift P δ r (shift j q) = shift j (lift P δ r q) := by
  apply Prod.ext
  · apply Complex.ext
    · rw [lift_phase]
      simp [shift, lift_phase]
    · change (lift P δ r (shift j q)).1.im = ((lift P δ r q).1 + (j : ℂ)).im
      rw [lift_depth, forwardNormal_shift]
      simp [lift_depth]
  · change (targetRadius P δ r (shift j q) / ‖q.2‖) • q.2 =
      (targetRadius P δ r q / ‖q.2‖) • q.2
    rw [targetRadius, targetRadius, forwardNormal_shift]

theorem tube_shift (C' : SeamCollar B' s') (j : ℤ) {q : Ambient} (h : q ∈ tube C' η) :
    shift j q ∈ tube C' η :=
  ⟨(shift_model _ _).2 h.1, by simpa only [Set.mem_ofPred_eq, forwardNormal_shift] using h.2⟩

theorem lift_norm {q : Ambient} (h : 0 < ‖q.2‖) (hr : 0 < targetRadius P δ r q) :
    ‖(lift P δ r q).2‖ = targetRadius P δ r q := by
  change ‖(targetRadius P δ r q / ‖q.2‖) • q.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr h), div_mul_cancel₀ _ h.ne']

theorem lift_undo_scale {q : Ambient} (h : 0 < ‖q.2‖) (hr : 0 < targetRadius P δ r q) :
    (‖q.2‖ / targetRadius P δ r q) • (lift P δ r q).2 = q.2 := by
  change (‖q.2‖ / targetRadius P δ r q) • ((targetRadius P δ r q / ‖q.2‖) • q.2) = _
  rw [smul_smul, show ‖q.2‖ / targetRadius P δ r q * (targetRadius P δ r q / ‖q.2‖) = 1 by
    field_simp, one_smul]

theorem tube_source_pos (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η) : 0 < ‖q.2‖ := by
  have hb : |‖q.2‖ - s'.delta| < η := by
    have h := Complex.abs_re_le_norm (radialDepth s'.delta q)
    rw [rad_re, ← forwardNormal_norm] at h
    exact lt_of_le_of_lt h hq.2
  linarith [(abs_lt.mp hb).1, F.source_lt, C'.ε_lt]

theorem fits_output (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η) :
    0 < targetRadius P s'.delta r q ∧
      |(lift P s'.delta r q).1.im| < C.ε ∧ ‖(lift P s'.delta r q).2‖ < s.delta := by
  have hη : 0 < η := P.a_pos.trans (P.a_lt_b.trans F.b_lt)
  have hR := R_strictMono P (norm_nonneg _) hη.le hq.2
  rw [R_far P F.b_lt.le] at hR
  let v := normal P (forwardNormal s'.delta q)
  have hn : ‖v‖ < P.lam * η := by simpa only [v, norm_normal] using hR
  have hre := abs_lt.mp ((Complex.abs_re_le_norm v).trans_lt hn)
  have him := (Complex.abs_im_le_norm v).trans_lt hn
  have hpos : 0 < targetRadius P s'.delta r q := by
    change 0 < r + v.re
    linarith [hre.1,F.radius_pos]
  refine ⟨hpos, ?_, ?_⟩
  · rw [lift_depth]
    exact him.trans F.depth_lt
  · rw [lift_norm (tube_source_pos C' C F hq) hpos]
    change r + v.re < s.delta
    linarith [hre.2,F.radius_lt]

theorem lift_mem (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η) :
    lift P s'.delta r q ∈ seamModel s.delta C.ε := by
  obtain ⟨_,hσ,hρ⟩ := fits_output C' C F hq
  exact ⟨hσ,hρ.trans (lt_add_of_pos_right _ C.ε_pos),Or.inr hρ.le⟩

theorem lift_near (C' : SeamCollar B' s') {q : Ambient} (hq : q ∈ seamModel s'.delta C'.ε)
    (ha : ‖forwardNormal s'.delta q‖ ≤ P.a) :
    lift P s'.delta r q = B7FullRim.out s'.delta r P.c q := by
  have h := normal_near P (forwardNormal_mem_sector C' hq) ha
  simp only [lift, targetRadius, h, B7FullRim.out, B7FullRim.radius, B7FullRim.roundedNormal]

theorem lift_far {q : Ambient} (hb : P.b ≤ ‖forwardNormal δ q‖) :
    lift P δ r q =
      ((q.1.re : ℂ) + ((P.lam * q.1.im : ℝ) : ℂ) * Complex.I,
        ((r + P.lam * (‖q.2‖ - δ)) / ‖q.2‖) • q.2) := by
  simp [lift, targetRadius, normal_far P δ q hb, Complex.mul_re, Complex.mul_im, rad_re, rad_im]

theorem lift_injOn (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    InjOn (lift P s'.delta r) (tube C' η) := by
  intro q hq p hp he
  have hqn := tube_source_pos C' C F hq
  have hpn := tube_source_pos C' C F hp
  have hqr := (fits_output C' C F hq).1
  have hpr := (fits_output C' C F hp).1
  have htr := congrArg (fun x : Ambient => ‖x.2‖) he
  rw [lift_norm hqn hqr,lift_norm hpn hpr] at htr
  have hd := congrArg (fun x : Ambient => x.1.im) he
  rw [lift_depth,lift_depth] at hd
  have hsv : forwardNormal s'.delta q = forwardNormal s'.delta p := by
    apply normal_injOn P (forwardNormal_mem_sector C' hq.1) (forwardNormal_mem_sector C' hp.1)
    apply Complex.ext (add_left_cancel htr) hd
  rw [forwardNormal_represent,forwardNormal_represent,rotateNormal,rotateNormal] at hsv
  have hz : radialDepth s'.delta q = radialDepth s'.delta p := by
    apply neg_injective
    exact mul_right_cancel₀ (by simp) hsv
  have hns : ‖q.2‖ = ‖p.2‖ := by
    have h := congrArg Complex.re hz
    rw [rad_re,rad_re] at h
    linarith
  have him := congrArg Complex.im hz
  rw [rad_im,rad_im] at him
  have hphase := congrArg (fun x : Ambient => x.1.re) he
  rw [lift_phase,lift_phase] at hphase
  apply Prod.ext (Complex.ext hphase him)
  rw [← lift_undo_scale hqn hqr, ← lift_undo_scale hpn hpr, hns,htr,he]

theorem overlap (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η)
    {q p : Ambient} (hq : q ∈ tube C' η) (hp : p ∈ tube C' η) (h : C'.Γ q = C'.Γ p) :
    C.Γ (lift P s'.delta r q) = C.Γ (lift P s'.delta r p) := by
  obtain ⟨j,rfl⟩ := eq_shift_of_collar C' hq.1 hp.1 h
  rw [lift_shift, collar_shift C (lift_mem C' C F hq)]

theorem overlap_reverse (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η)
    {q p : Ambient} (hq : q ∈ tube C' η) (hp : p ∈ tube C' η)
    (h : C.Γ (lift P s'.delta r q) = C.Γ (lift P s'.delta r p)) : C'.Γ q = C'.Γ p := by
  obtain ⟨j,hj⟩ := eq_shift_of_collar C (lift_mem C' C F hq) (lift_mem C' C F hp) h
  rw [← lift_shift] at hj
  rw [lift_injOn C' C F hp (tube_shift C' j hq) hj, collar_shift C' hq.1]

end Poincare4D.B7SectorSplice
