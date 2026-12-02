import B7FullRimTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open SmoothStageLead SSRimCharts B7RimGerm
open SSLeafCrossing (crossingSrc crossingSrc_model)

def shift (k : ℤ) (q : Ambient) : Ambient := (q.1 + (k : ℂ), q.2)

theorem shift_model {δ ε : ℝ} (k : ℤ) (q : Ambient) :
    shift k q ∈ seamModel δ ε ↔ q ∈ seamModel δ ε := by
  simp [shift, seamModel]

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

/-- The period-one axiom of the actual collar gives every integral phase shift. -/
theorem collar_shift {T : LevelTree} {k : ℕ} {D : StageBase T k} {t : SeamIndex T k}
    (C : SeamCollar D t) {q : Ambient} (hq : q ∈ seamModel t.delta C.ε) (j : ℤ) :
    C.Γ (shift j q) = C.Γ q := by
  induction j using Int.induction_on with
  | zero => simp [shift]
  | succ i ih =>
    have he : shift ((i : ℤ)+1) q = ((shift (i : ℤ) q).1 + 1, q.2) := by
      simp [shift, add_assoc]
    rw [he]
    exact (C.periodic _ ((shift_model (i : ℤ) q).mpr hq)).trans ih
  | pred i ih =>
    have he : ((shift (-(i : ℤ)-1) q).1 + 1,(shift (-(i : ℤ)-1) q).2) = shift (-(i : ℤ)) q := by
      simp [shift, sub_eq_add_neg, add_assoc]
    have hp := C.periodic (shift (-(i : ℤ)-1) q) ((shift_model _ q).mpr hq)
    rw [he] at hp
    exact hp.symm.trans ih

theorem eq_shift_of_collar {T : LevelTree} {k : ℕ} {D : StageBase T k} {t : SeamIndex T k}
    (C : SeamCollar D t) {q p : Ambient} (hq : q ∈ seamModel t.delta C.ε)
    (hp : p ∈ seamModel t.delta C.ε) (h : C.Γ q = C.Γ p) :
    ∃ j : ℤ, p = shift j q := by
  obtain ⟨hn,hd,j,hj⟩ := C.inj q hq p hp h
  refine ⟨j,Prod.ext ?_ hn⟩
  apply Complex.ext
  · simpa [shift] using hj
  · simpa [shift] using hd

theorem out_phase (δ r c : ℝ) (q : Ambient) : (out δ r c q).1.re = q.1.re := by
  simp [out]

theorem out_depth (δ r c : ℝ) (q : Ambient) : (out δ r c q).1.im = (roundedNormal δ c q).im := by
  simp [out]

theorem out_shift (δ r c : ℝ) (j : ℤ) (q : Ambient) :
    out δ r c (shift j q) = shift j (out δ r c q) := by
  have hn : roundedNormal δ c (shift j q) = roundedNormal δ c q := by
    simp [roundedNormal, forwardNormal, shift]
  apply Prod.ext
  · change (((shift j q).1.re : ℝ) : ℂ) + ((roundedNormal δ c (shift j q)).im : ℂ) * Complex.I =
      (q.1.re : ℂ) + ((roundedNormal δ c q).im : ℂ) * Complex.I + (j : ℂ)
    rw [hn]
    simp [shift]
    ring
  · change (radius δ r c (shift j q) / ‖q.2‖) • q.2 = (radius δ r c q / ‖q.2‖) • q.2
    rw [radius, radius, hn]

theorem admissible_shift (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (j : ℤ) {q : Ambient} (hq : q ∈ admissible C' C r c) : shift j q ∈ admissible C' C r c := by
  have hn : roundedNormal s'.delta c (shift j q) = roundedNormal s'.delta c q := by
    simp [roundedNormal, forwardNormal, shift]
  refine ⟨(shift_model _ _).mpr hq.1,hq.2.1,?_,?_,?_⟩
  · simpa [radius, hn] using hq.2.2.1
  · rw [out_shift]
    simpa [shift] using hq.2.2.2.1
  · rw [out_shift]
    exact hq.2.2.2.2

theorem admissible_norm_pos (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    {q : Ambient} (hq : q ∈ admissible C' C r c) : 0 < ‖q.2‖ :=
  lt_trans (sub_pos.mpr C'.ε_lt) hq.2.1

theorem out_norm {δ r c : ℝ} {q : Ambient} (h : 0 < ‖q.2‖) (hr : 0 < radius δ r c q) :
    ‖(out δ r c q).2‖ = radius δ r c q := by
  change ‖(radius δ r c q / ‖q.2‖) • q.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr h), div_mul_cancel₀ _ h.ne']

theorem out_recovers_normal {δ r c : ℝ} {q : Ambient} (h : 0 < ‖q.2‖)
    (hr : 0 < radius δ r c q) :
    (‖q.2‖ / radius δ r c q) • (out δ r c q).2 = q.2 := by
  change (‖q.2‖ / radius δ r c q) • ((radius δ r c q / ‖q.2‖) • q.2) = q.2
  rw [smul_smul, show ‖q.2‖ / radius δ r c q * (radius δ r c q / ‖q.2‖) = 1 by
    field_simp, one_smul]

theorem out_in_model (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) {q : Ambient}
    (hq : q ∈ admissible C' C r c) : out s'.delta r c q ∈ seamModel s.delta C.ε := by
  refine ⟨hq.2.2.2.1,?_,Or.inr hq.2.2.2.2.le⟩
  linarith [hq.2.2.2.2,C.ε_pos]

private theorem polar_eq_smul (r θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    polar r (argNear θ z) = (r / ‖z‖) • z := by
  have h := congrArg (fun w : ℂ => (r / ‖z‖) • w) (polar_reconstruct θ z)
  refine Eq.trans ?_ h
  rw [Complex.real_smul]
  unfold polar
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private theorem phase_read (C' : SeamCollar B' s') (τ θ : ℝ) {q : Ambient} (hq : q ∈ rimSrc C' τ θ) :
    (rimChart C' τ θ (C'.Γ q)).val 1 = q.1.re := by
  rw [rimChart_apply_val C' τ θ hq]
  rfl

private theorem angle_read (C' : SeamCollar B' s') (τ θ : ℝ) {q : Ambient} (hq : q ∈ rimSrc C' τ θ) :
    (rimChart C' τ θ (C'.Γ q)).val 3 = argNear θ q.2 := by
  rw [rimChart_apply_val C' τ θ hq]
  rfl

private theorem radius_read (C' : SeamCollar B' s') (τ θ r c : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C' τ θ) :
    targetRadius r c (rimChart C' τ θ (C'.Γ q)).val = radius s'.delta r c q := by
  rw [targetRadius, roundedNormal_read C' τ θ hq]
  rfl

/-- A literal window reads the same branch-free representative, including phase. -/
theorem forward_eq_out (C' : SeamCollar B' s') (τ θ r c : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C' τ θ) :
    forward r c (rimChart C' τ θ (C'.Γ q)).val = out s'.delta r c q := by
  unfold forward
  rw [phase_read C' τ θ hq, roundedNormal_read C' τ θ hq, radius_read C' τ θ r c hq,
    angle_read C' τ θ hq, polar_eq_smul _ _ (rimSrc_normal_ne_zero C' hq)]
  rfl

theorem admissible_of_window (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ rimSrc C' τ θ) (hx : C'.Γ q ∈ sourceDomain C' C τ θ r c) :
    q ∈ admissible C' C r c := by
  have hc := hx.2.2
  change forward r c (rimChart C' τ θ (C'.Γ q)).val ∈ crossingSrc C τ at hc
  rw [forward_eq_out C' τ θ r c hq] at hc
  have hr := hx.2.1.1
  change 0 < targetRadius r c (rimChart C' τ θ (C'.Γ q)).val at hr
  rw [radius_read C' τ θ r c hq] at hr
  exact ⟨hq.1.1,hq.2.1,hr,hc.1,hc.2.1⟩

/-- The representative may be read in any allowed phase and slit window. -/
theorem window_of_admissible (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ admissible C' C r c) (hphase : q ∈ phaseWindow τ)
    (hslit : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane) :
    C'.Γ q ∈ sourceDomain C' C τ θ r c := by
  have hsrc : q ∈ rimSrc C' τ θ := ⟨⟨hq.1,hphase⟩,hq.2.1,hslit⟩
  have h0 : C'.Γ q ∈ (rimChart C' τ θ).source := by
    rw [rimChart_source]
    exact ⟨q,hsrc,rfl⟩
  refine ⟨h0,⟨⟨?_,?_⟩,?_⟩⟩
  · change 0 < targetRadius r c (rimChart C' τ θ (C'.Γ q)).val
    rw [radius_read C' τ θ r c hsrc]
    exact hq.2.2.1
  · change |(rimChart C' τ θ (C'.Γ q)).val 3 - θ| < Real.pi
    rw [angle_read C' τ θ hsrc, show argNear θ q.2 - θ =
      Complex.arg (q.2 * (Circle.exp (-θ) : ℂ)) by simp [argNear]]
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.mp hslit).1⟩
  · change forward r c (rimChart C' τ θ (C'.Γ q)).val ∈ crossingSrc C τ
    rw [forward_eq_out C' τ θ r c hsrc]
    exact ⟨hq.2.2.2.1,hq.2.2.2.2,by
      change |(out s'.delta r c q).1.re - τ| < 1 / 4
      rw [out_phase]
      exact hphase⟩

theorem fullDomain_eq_image (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) :
    fullDomain C' C r c = C'.Γ '' admissible C' C r c := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨τ,θ⟩,hwin⟩ := mem_iUnion.mp hx
    have hs := hwin.1
    rw [rimChart_source] at hs
    obtain ⟨q,hq,rfl⟩ := hs
    exact ⟨q,admissible_of_window C' C τ θ r c hq hwin,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    have hn := norm_pos_iff.mp (admissible_norm_pos C' C r c hq)
    exact mem_iUnion.mpr ⟨(q.1.re,q.2.arg),window_of_admissible
      C' C q.1.re q.2.arg r c hq (by simp [phaseWindow]) (SSLeafFields.rotate_mem_slitPlane hn)⟩

end Poincare4D.B7FullRim
