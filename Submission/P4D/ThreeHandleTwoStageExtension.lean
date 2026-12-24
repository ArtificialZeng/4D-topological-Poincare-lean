import Submission.P4D.Port436
import Submission.P4D.ThreeHandleInitialPatch
import Submission.P4D.ThreeHandleSeamGoodPosition
import Submission.P4D.ParameterBaseChange
import Submission.P4D.CubeExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofThreeHandleGeometry LashofThreeHandleInitialPatch
open LashofHandleContract (RegularFamily Cube)
open scoped ContinuousMap

namespace LashofThreeHandleStages

/-- The actual remaining-time map, with values in the SAME unit interval. -/
def remainingTime (ε : unitInterval) : C(unitInterval,unitInterval) := by
  have hc : Continuous (fun t : unitInterval =>
      unitInterval.symm ε * unitInterval.symm t) :=
    (continuous_const.mul
      (continuous_subtype_val.comp unitInterval.continuous_symm)).subtype_mk _
  exact ⟨fun t => unitInterval.symm (unitInterval.symm ε * unitInterval.symm t),
    unitInterval.continuous_symm.comp hc⟩

@[simp] theorem remainingTime_zero (ε : unitInterval) : remainingTime ε 0 = ε := by
  simp [remainingTime]

@[simp] theorem remainingTime_one (ε : unitInterval) : remainingTime ε 1 = 1 := by
  simp [remainingTime]

theorem remainingTime_coe (ε t : unitInterval) :
    (remainingTime ε t : ℝ) = (ε : ℝ) + (1 - (ε : ℝ)) * (t : ℝ) := by
  change 1 - ((1 - (ε : ℝ)) * (1 - (t : ℝ))) = _
  ring

private def totalFamily {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : P → X ≃ₜ X)
    (hc : Continuous (fun z : P × X => A z.1 z.2))
    (hi : Continuous (fun z : P × X => (A z.1).symm z.2)) :
    (P × X) ≃ₜ (P × X) where
  toFun z := (z.1,A z.1 z.2)
  invFun z := (z.1,(A z.1).symm z.2)
  left_inv z := Prod.ext rfl ((A z.1).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((A z.1).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk hc
  continuous_invFun := continuous_fst.prodMk hi

/-- Two actual regular stages from the EXACT original sample-patch data.
The full-time ambient family/support and the initial patch are constructed,
not premises. The common original attaching germ belongs to the same F/G. -/
theorem exists_two_stage_handle_extension {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Space) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Space) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q) (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Space))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩) :
    ∃ ε : unitInterval, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧
      ∃ N : TopologicalSpace.Opens Space, attaching ⊆ N ∧
        ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
          ∃ F G : RegularFamily (Cube k × unitInterval) M₁ Q,
            (∀ p (x : M₁), F.eval ((p,0),x) = f.eval (p,x)) ∧
            (∀ p (x : M₁), G.eval ((p,0),x) = F.eval ((p,1),x)) ∧
            (∀ p t (x : N), F.eval ((p,t),⟨x.val,hNM x.property⟩) =
              τ ⟨h ((p,ε*t),⟨x.val,hNW x.property⟩),
                hland (p,ε*t) ⟨x.val,hNW x.property⟩⟩) ∧
            (∀ p t (x : N), G.eval ((p,t),⟨x.val,hNM x.property⟩) =
              τ ⟨h ((p,remainingTime ε t),⟨x.val,hNW x.property⟩),
                hland (p,remainingTime ε t) ⟨x.val,hNW x.property⟩⟩) := by
  have h4 : Module.finrank ℝ Space = 4 := finrank_space
  have hCW : attaching ⊆ W := fun _ hx => hclW (subset_closure (attaching_subset_D₂ hx))
  obtain ⟨D,hD,R,hR,hRi,_hRzero,hRfix,NK,hCNK,hNKW,hRagr⟩ :=
    (LashofCubeExtension.ExtensionProperty.prod_unitInterval h4
      (LashofCubeExtension.cubical_extension h4 k))
      collar W hW h hinj hland hzero attaching isCompact_attaching hCW
  obtain ⟨ε,hε,hεone,NP,hCNP,hNPM,hNPW,hNPhigh,F,H,_hHparameter,hnew,
      hnewH,hFzero,hFend,hFagr,hHagr,hseam⟩ :=
    LashofThreeHandleInitialPatch.exists_initial_collar_patch k W hW hclW f τ hτ
      h hinj hland hzero hfactor D hD
  let a : C(Cube k × unitInterval,Cube k × unitInterval) :=
    ⟨fun u => (u.1,remainingTime ε u.2),
      continuous_fst.prodMk ((remainingTime ε).continuous.comp continuous_snd)⟩
  let K : ((Cube k × unitInterval) × collar) ≃ₜ
      ((Cube k × unitInterval) × collar) :=
    totalFamily (fun u => R (a u))
      (hR.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd))
      (hRi.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd))
  have hpK : ∀ z, (K z).1 = z.1 := fun _ => rfl
  have hKfix (u : Cube k × unitInterval) (x : collar) (hx : x ∉ D) :
      (K (u,x)).2 = x := hRfix (a u) x hx
  let F1 := F.atTime 1
  have hF1factor (p : Cube k) (x : innerAnnulus) :
      F1.eval (p,⟨x.val,x.property.2⟩) = τ (hnew.eval (p,x)) := hFend p x
  obtain ⟨G,hGzero,hGlocal⟩ :=
    LashofThreeHandleSeamGoodPosition.exists_extension_of_seam_avoidance
      F1 hnew τ hτ hF1factor H hnewH K hpK D hD hKfix hseam
  let N := NP ⊓ NK
  have hCN : attaching ⊆ N := fun _ hx => ⟨hCNP hx,hCNK hx⟩
  have hNM : N ≤ M₁ := fun _ hx => hNPM hx.1
  have hNW : N ≤ W := fun _ hx => hNPW hx.1
  have hNA : N ≤ innerAnnulus := by
    intro x hx
    refine ⟨?_,hNM hx⟩
    have hb := hNPhigh ⟨x,hx.1⟩
    linarith
  have hnewR (p : Cube k) (x : N) :
      hnew.eval (p,⟨x.val,hNA x.property⟩) = R (p,ε) ⟨x.val,hW (hNW x.property)⟩ := by
    rw [hnewH p ⟨x.val,hNA x.property⟩]
    apply Subtype.ext
    calc
      (H (p,⟨x.val,hW (hNW x.property)⟩)).2.val =
          h ((p,ε),⟨x.val,hNW x.property⟩) :=
        congrArg Subtype.val (hHagr p ⟨x.val,x.property.1⟩)
      _ = (R (p,ε) ⟨x.val,hW (hNW x.property)⟩).val :=
        (hRagr (p,ε) ⟨x.val,x.property.2⟩).symm
  refine ⟨ε,hε,hεone,N,hCN,hNM,hNW,F,G,hFzero,hGzero,?_,?_⟩
  · intro p t x
    exact hFagr p t ⟨x.val,x.property.1⟩
  · intro p t x
    rw [hGlocal (p,t) ⟨x.val,hNA x.property⟩,
      LashofGoodPosition.adjustment_apply]
    change τ (R (p,remainingTime ε t)
      ((R (p,remainingTime ε 0)).symm (hnew.eval (p,⟨x.val,hNA x.property⟩)))) = _
    rw [remainingTime_zero,hnewR p x,(R (p,ε)).symm_apply_apply]
    exact congrArg τ (Subtype.ext (hRagr (p,remainingTime ε t) ⟨x.val,x.property.2⟩))

end LashofThreeHandleStages
