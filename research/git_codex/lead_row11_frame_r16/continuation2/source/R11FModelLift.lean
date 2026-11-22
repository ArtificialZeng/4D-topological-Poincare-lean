import R11FActiveModel

noncomputable section

namespace Poincare4D.R11F

open Set Topology
open scoped unitInterval
open ReferenceWhitneyIsotopy

private def levelTime (t : unitInterval) (z : ℝ) : unitInterval :=
  ⟨t.val * max 0 (1 - |z|), by
    have h : max 0 (1-|z|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg z])
    constructor
    · exact mul_nonneg t.property.1 (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_left h t.property.1).trans_eq (mul_one _)
        |>.trans t.property.2⟩

private theorem levelTime_continuous : Continuous (fun tz : unitInterval × ℝ => levelTime tz.1 tz.2) :=
  (show Continuous (fun tz : unitInterval × ℝ => tz.1.val * max 0 (1 - |tz.2|)) by
    fun_prop).subtype_mk _

private theorem levelTime_zero (z : ℝ) : levelTime 0 z = 0 := by
  apply Subtype.ext
  change (0:ℝ) * _ = 0
  simp

private theorem levelTime_base (t : unitInterval) : levelTime t 0 = t := by
  apply Subtype.ext
  change t.val * max 0 (1 - |(0:ℝ)|) = t.val
  simp

private theorem levelTime_off (t : unitInterval) {z : ℝ} (hz : z ∉ Icc (-1 : ℝ) 1) :
    levelTime t z = 0 := by
  have h : 1 ≤ |z| := by
    by_contra! hn
    exact hz ⟨(abs_lt.mp hn).1.le,(abs_lt.mp hn).2.le⟩
  apply Subtype.ext
  change t.val * max 0 (1 - |z|) = 0
  rw [max_eq_left (by linarith),mul_zero]

private def lift (M : ActiveMarkedModel) (t : unitInterval) :
    (Standard × ℝ) ≃ₜ Standard × ℝ where
  toFun x := (M.move.motion (levelTime t x.2) x.1,x.2)
  invFun x := ((M.move.motion (levelTime t x.2)).symm x.1,x.2)
  left_inv := fun x => Prod.ext ((M.move.motion (levelTime t x.2)).symm_apply_apply _) rfl
  right_inv := fun x => Prod.ext ((M.move.motion (levelTime t x.2)).apply_symm_apply _) rfl
  continuous_toFun := by
    have ht : Continuous (fun x : Standard × ℝ => levelTime t x.2) :=
      levelTime_continuous.comp (continuous_const.prodMk
      (continuous_snd : Continuous (Prod.snd : Standard × ℝ → ℝ)))
    exact (M.move.joint.comp (ht.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := by
    have ht : Continuous (fun x : Standard × ℝ => levelTime t x.2) :=
      levelTime_continuous.comp (continuous_const.prodMk
      (continuous_snd : Continuous (Prod.snd : Standard × ℝ → ℝ)))
    exact (M.move.joint_inv.comp (ht.prodMk continuous_fst)).prodMk continuous_snd

/-- A five-dimensional local model of the Whitney phase with a fixed
comparison A carrier, an actual returned product, and compact ambient support. -/
structure ActiveAmbientModel where
  marked : ActiveMarkedModel
  motion : unitInterval → (Standard × ℝ) ≃ₜ Standard × ℝ
  continuous_motion : Continuous (fun tx : unitInterval × (Standard × ℝ) => motion tx.1 tx.2)
  continuous_inverse : Continuous (fun tx : unitInterval × (Standard × ℝ) => (motion tx.1).symm tx.2)
  support : Set (Standard × ℝ)
  compact : IsCompact support
  initial : ∀ x, motion 0 x = x
  fixed_outside : ∀ t x, x ∉ support → motion t x = x
  preserves_clock : ∀ t x, (motion t x).2 = x.2
  same_return_action : ∀ t x, motion t (marked.returnedProduct x,0) =
    (marked.move.motion t (marked.returnedProduct x),0)
  same_level : ∀ t x, motion t (x,0) = (marked.move.motion t x,0)
  offB : (motion 1) '' (modelD ×ˢ ({0} : Set ℝ)) ∩ (modelA ×ˢ ({0} : Set ℝ)) = ∅

theorem activeAmbientModel_nonempty : Nonempty ActiveAmbientModel := by
  obtain ⟨M⟩ := activeMarkedModel_nonempty
  let s : Set (Standard × ℝ) := M.move.support ×ˢ Icc (-1) 1
  have ht := levelTime_continuous.comp (continuous_fst.prodMk
    (continuous_snd.comp continuous_snd : Continuous
      (fun x : unitInterval × (Standard × ℝ) => x.2.2)))
  refine ⟨⟨M,lift M,?_,?_,s,M.move.compact.prod isCompact_Icc,?_,?_,fun _ _ => rfl,?_,?_,?_⟩⟩
  · exact (M.move.joint.comp (ht.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  · exact (M.move.joint_inv.comp (ht.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  · intro x
    apply Prod.ext
    · change M.move.motion (levelTime 0 x.2) x.1 = x.1
      rw [levelTime_zero,M.move.initial]
    · rfl
  · intro t x hx
    apply Prod.ext
    · change M.move.motion (levelTime t x.2) x.1 = x.1
      by_cases h : x.1 ∈ M.move.support
      · have hz : x.2 ∉ Icc (-1 : ℝ) 1 := fun hz => hx ⟨h,hz⟩
        rw [levelTime_off t hz,M.move.initial]
      · exact M.move.fixed _ _ h
    · rfl
  · intro t x
    change (M.move.motion (levelTime t 0) (M.returnedProduct x),0) = _
    rw [levelTime_base]
  · intro t x
    change (M.move.motion (levelTime t 0) x,0) = _
    rw [levelTime_base]
  · apply eq_empty_iff_forall_notMem.2
    rintro _ ⟨⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩,hy⟩
    have hz0 : z = 0 := hz
    subst z
    have ha : M.move.motion 1 x ∈ modelA := by
      have h : M.move.motion (levelTime 1 0) x ∈ modelA := hy.1
      rwa [levelTime_base] at h
    have hh : M.move.motion 1 x ∈ M.move.motion 1 '' modelD ∩ modelA := ⟨⟨x,hx,rfl⟩,ha⟩
    rw [M.removes_both.1] at hh
    exact hh

end Poincare4D.R11F
