import Submission.P4D.Port436
import Submission.P4D.ThreeHandleTwoStageExtension
import Submission.P4D.RegularFamilyTimePasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofThreeHandleGeometry LashofThreeHandleInitialPatch
open LashofHandleContract (RegularFamily Cube)
open scoped ContinuousMap

namespace LashofThreeHandleNormalizedExtension

private theorem initial_time_cancel {ε : unitInterval} (hε : (0 : ℝ) < ε)
    (t : unitInterval) (ht : (t : ℝ) ≤ ε) :
    ε * LashofRegularTimePasting.leftTime (ε : ℝ) t = t := by
  apply Subtype.ext
  change (ε : ℝ) * (LashofRegularTimePasting.leftTime (ε : ℝ) t : ℝ) = (t : ℝ)
  rw [LashofRegularTimePasting.leftTime_coe_of_le hε t ht]
  field_simp

private theorem remaining_time_cancel {ε : unitInterval} (hε : (ε : ℝ) < 1)
    (t : unitInterval) (ht : (ε : ℝ) ≤ t) :
    LashofThreeHandleStages.remainingTime ε
      (LashofRegularTimePasting.rightTime (ε : ℝ) t) = t := by
  apply Subtype.ext
  rw [LashofThreeHandleStages.remainingTime_coe,
    LashofRegularTimePasting.rightTime_coe_of_ge hε t ht]
  have hne : (1 - (ε : ℝ)) ≠ 0 := (sub_pos.mpr hε).ne'
  field_simp
  ring

/-- The actual normalized sample extension at every ORIGINAL time. Both stages
and the cut are constructed from the original data; the genuine regular-family
concatenation supplies total regularity, including at the joining face. -/
theorem exists_normalized_sample_handle_extension
    {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Space) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Space) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Space))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩) :
    ∃ N : TopologicalSpace.Opens Space, attaching ⊆ N ∧
      ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
        ∃ H : RegularFamily (Cube k × unitInterval) M₁ Q,
          (∀ p (x : M₁), H.eval ((p,0),x) = f.eval (p,x)) ∧
          (∀ p t (x : N),
            H.eval ((p,t),⟨x.val,hNM x.property⟩) =
              τ ⟨h ((p,t),⟨x.val,hNW x.property⟩),
                hland (p,t) ⟨x.val,hNW x.property⟩⟩) := by
  obtain ⟨ε,hε,hεone,N,hCN,hNM,hNW,F,G,hFzero,hjoin,hF,hG⟩ :=
    LashofThreeHandleStages.exists_two_stage_handle_extension
      k W hW hclW f τ hτ h hinj hland hzero hfactor
  refine ⟨N,hCN,hNM,hNW,?_⟩
  by_cases he : ε = 1
  · refine ⟨F,hFzero,?_⟩
    intro p t x
    simpa only [he,one_mul] using hF p t x
  · have hεlt : (ε : ℝ) < 1 := lt_of_le_of_ne hεone
      (fun heq => he (Subtype.ext heq))
    let hj : ∀ p x, F.eval ((p,1),x) = G.eval ((p,0),x) :=
      fun p x => (hjoin p x).symm
    refine ⟨F.concatAt G (ε : ℝ) hε hεlt hj,?_,?_⟩
    · intro p x
      rw [RegularFamily.concatAt_zero,hFzero]
    · intro p t x
      by_cases ht : (t : ℝ) ≤ ε
      · rw [RegularFamily.concatAt_eval_of_le F G (ε : ℝ) hε hεlt hj p t _ ht,
          hF p (LashofRegularTimePasting.leftTime (ε : ℝ) t) x,
          initial_time_cancel hε t ht]
      · rw [RegularFamily.concatAt_eval_of_ge F G (ε : ℝ) hε hεlt hj p t _ (le_of_not_ge ht),
          hG p (LashofRegularTimePasting.rightTime (ε : ℝ) t) x,
          remaining_time_cancel hεlt t (le_of_not_ge ht)]

end LashofThreeHandleNormalizedExtension
