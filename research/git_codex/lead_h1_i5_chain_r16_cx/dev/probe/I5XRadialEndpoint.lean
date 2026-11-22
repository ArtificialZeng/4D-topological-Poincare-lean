import I5CPi1Disk

/-! Radial endpoint of the paired proof of `DiskAttachment.puncturedRetract`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5C.DiskAttachment

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] {M : Set Z} (A : DiskAttachment E Z M)

/-- Explicit radial strong deformation retraction of `U₁ := {f 0}ᶜ` onto `M`. -/
theorem puncturedRetract_radial :
    ∃ H : C(unitInterval × ({A.f 0}ᶜ : Set Z), ({A.f 0}ᶜ : Set Z)),
      (∀ z, H (0, z) = z) ∧
      (∀ z, (H (1, z)).val ∈ M) ∧
      (∀ t z, z.val ∈ M → H (t, z) = z) ∧
      (∀ (x : E) (hx : x ∈ closedBall (0 : E) 1) (hx₀ : x ≠ 0),
        (H (1, ⟨A.f x, fun he => hx₀ (A.hinj hx (mem_closedBall_self zero_le_one) he)⟩)).val =
          A.f (‖x‖⁻¹ • x)) := by
  classical
  let U₁ : Set Z := {A.f 0}ᶜ
  let A₁ : Set U₁ := Subtype.val ⁻¹' M
  let A₂ : Set U₁ := Subtype.val ⁻¹' (A.f '' closedBall (0 : E) 1)
  have hA₁ : IsClosed A₁ := A.hM.preimage continuous_subtype_val
  have hA₂ : IsClosed A₂ :=
    (((isCompact_closedBall (0 : E) 1).image A.hf).isClosed).preimage continuous_subtype_val
  have hcov : A₁ ∪ A₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, A₁, A₂]
    have h : z.val ∈ M ∪ A.f '' closedBall (0 : E) 1 := A.hcover.symm ▸ mem_univ z.val
    exact h
  let rad (t : unitInterval) (x : E) : E := ((1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹) • x
  have hrad_norm : ∀ (t : unitInterval) (x : E), 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ‖rad t x‖ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) := by
    intro t x hx0 hx1
    have hcoeff : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹ := by
      have ht0 := t.property.1; have ht1 := t.property.2
      have : 0 ≤ (t : ℝ) * ‖x‖⁻¹ := mul_nonneg ht0 (inv_nonneg.mpr hx0.le)
      linarith
    rw [show rad t x = ((1 - (t : ℝ)) + (t : ℝ) * ‖x‖⁻¹) • x from rfl,
      norm_smul, Real.norm_of_nonneg hcoeff, add_mul, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hx0), mul_one]
  have hrad_mem : ∀ (t : unitInterval) (x : E), 0 < ‖x‖ → ‖x‖ ≤ 1 →
      rad t x ∈ closedBall (0 : E) 1 ∧ rad t x ≠ 0 := by
    intro t x hx0 hx1
    have hn := hrad_norm t x hx0 hx1
    have ht0 := t.property.1; have ht1 := t.property.2
    refine ⟨mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith), fun h0 => ?_⟩
    rw [h0, norm_zero] at hn
    nlinarith
  have hraw_val : ∀ (t : unitInterval) (z : U₁) (hz : z ∈ A₂),
      A.f (rad t (A.closedBallHomeo.symm ⟨z.val, hz⟩).val) ∈ U₁ := by
    intro t z hz h0
    let x := (A.closedBallHomeo.symm ⟨z.val, hz⟩).val
    have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz⟩).property
    have hx0 : 0 < ‖x‖ := by
      refine norm_pos_iff.mpr fun hx => z.property ?_
      change z.val = A.f 0
      rw [← A.closedBallHomeo_symm_apply ⟨z.val, hz⟩]
      exact congrArg A.f hx
    have hrm := hrad_mem t x hx0 (mem_closedBall_zero_iff.mp hx_cb)
    exact hrm.2 (A.hinj hrm.1 (mem_closedBall_self zero_le_one) h0)
  let Hfun : unitInterval × U₁ → U₁ := fun p =>
    if hz : p.2 ∈ A₂ then
      ⟨A.f (rad p.1 (A.closedBallHomeo.symm ⟨p.2.val, hz⟩).val), hraw_val p.1 p.2 hz⟩
    else p.2
  have hH_on_A₁ : ∀ p : unitInterval × U₁, p.2 ∈ A₁ → Hfun p = p.2 := by
    intro ⟨t, z⟩ hz₁
    dsimp [Hfun]
    split_ifs with hz₂
    · apply Subtype.ext
      let x := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val
      have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).property
      have hx_norm : ‖x‖ = 1 := by
        apply le_antisymm (mem_closedBall_zero_iff.mp hx_cb)
        by_contra hlt; push Not at hlt
        exact disjoint_left.mp A.hdisj ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
          (by rw [A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩]; exact hz₁)
      have hrad1 : rad t x = x := by
        simp only [rad, hx_norm, inv_one, mul_one, sub_add_cancel, one_smul]
      change A.f (rad t x) = z.val
      rw [hrad1]
      exact A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩
    · rfl
  have hcont₁ : ContinuousOn Hfun (univ ×ˢ A₁) :=
    continuous_snd.continuousOn.congr fun p hp => hH_on_A₁ p hp.2
  have hcont₂ : ContinuousOn Hfun (univ ×ˢ A₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ↥(univ ×ˢ A₂) → U₁ := fun q =>
      ⟨A.f (rad q.val.1 (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val),
        hraw_val q.val.1 q.val.2 q.property.2⟩
    have hg : Continuous g := by
      have hval : Continuous (Subtype.val : ↥((univ : Set unitInterval) ×ˢ A₂) → unitInterval × U₁) :=
        continuous_subtype_val
      have hx : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) =>
          (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val) :=
        continuous_subtype_val.comp (A.closedBallHomeo.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp hval)).subtype_mk _))
      have ht : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) => (q.val.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp hval)
      have hnorm_ne : ∀ q : ↥((univ : Set unitInterval) ×ˢ A₂),
          ‖(A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val‖ ≠ 0 := fun q h0 => by
        have hx0 : (A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val = 0 := norm_eq_zero.mp h0
        apply q.val.2.property
        change q.val.2.val = A.f 0
        rw [← A.closedBallHomeo_symm_apply ⟨q.val.2.val, q.property.2⟩]
        exact congrArg A.f hx0
      have hcoeff : Continuous (fun q : ↥((univ : Set unitInterval) ×ˢ A₂) =>
          (1 - (q.val.1 : ℝ)) + (q.val.1 : ℝ) * ‖(A.closedBallHomeo.symm ⟨q.val.2.val, q.property.2⟩).val‖⁻¹) :=
        (continuous_const.sub ht).add (ht.mul ((continuous_norm.comp hx).inv₀ hnorm_ne))
      exact (A.hf.comp (hcoeff.smul hx)).subtype_mk _
    exact hg.congr fun q => by dsimp [g, Hfun]; rw [dite_eq_left q.property.2]
  have hH_cont : Continuous Hfun := by
    have hu := hcont₁.union_of_isClosed hcont₂ (isClosed_univ.prod hA₁) (isClosed_univ.prod hA₂)
    rw [← prod_union, hcov, univ_prod_univ, continuousOn_univ] at hu
    exact hu
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, fun t z hz => hH_on_A₁ (t, z) hz, ?_⟩
  · intro z
    dsimp [Hfun]
    split_ifs with hz₂
    · apply Subtype.ext
      change A.f (rad 0 (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val) = z.val
      have hrad0 : rad 0 (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val =
          (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val := by
        simp [rad]
      rw [hrad0]
      exact A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩
    · rfl
  · intro z
    dsimp [Hfun]
    split_ifs with hz₂
    · let x := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).val
      have hx_cb : x ∈ closedBall (0 : E) 1 := (A.closedBallHomeo.symm ⟨z.val, hz₂⟩).property
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun hx => z.property
        (by change z.val = A.f 0; rw [← A.closedBallHomeo_symm_apply ⟨z.val, hz₂⟩]; exact congrArg A.f hx)
      apply A.hbdry
      refine ⟨rad 1 x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
      rw [hrad_norm 1 x hx0 (mem_closedBall_zero_iff.mp hx_cb)]; simp
    · exact (A.hcover.symm ▸ mem_univ z.val).resolve_right hz₂

  · intro x hx hx₀
    have hxm : (⟨A.f x, fun he => hx₀ (A.hinj hx (mem_closedBall_self zero_le_one) he)⟩ : U₁) ∈ A₂ :=
      mem_image_of_mem A.f hx
    change (Hfun (1, _)).val = _
    simp only [Hfun, dif_pos hxm]
    have heq : (A.closedBallHomeo.symm ⟨A.f x, hxm⟩).val = x :=
      A.hinj (A.closedBallHomeo.symm _).property hx (A.closedBallHomeo_symm_apply _)
    simp [heq, rad]

end Poincare4D.H1.Handle.I5C.DiskAttachment
