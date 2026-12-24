import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A compactly supported smooth chart correction interpolating an actual
smooth germ tangent to the identity. The support may be arbitrarily small;
this is the nonlinear part of a local product straightening at the dual
hit, and preserves the exterior exactly. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private theorem v3_small_remainder_diffeo (w : Euc4 → Euc4)
    (hw : ContDiff ℝ ∞ w)
    (hD : ∀ x, ‖fderiv ℝ w x‖≤1/2) :
    Bijective (fun x => x+w x) ∧
      (∀ x, Bijective (fderiv ℝ (fun z => z+w z) x)) := by
  have hLip (x y : Euc4) : ‖w x-w y‖≤(1/2:ℝ)*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=w) (s:=Set.univ) (C:=1/2)
      (fun x _ => hw.differentiable (by simp) x) (fun x _ => hD x)
      convex_univ (mem_univ y) (mem_univ x)
  have hInj : Injective (fun x => x+w x) := by
    intro x y heq
    have hsub : x-y=w y-w x :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
    have h := hLip y x
    rw [← hsub,norm_sub_rev y x] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have hSurj : Surjective (fun x => x+w x) := by
    intro y
    let T : Euc4→Euc4 := fun z => y-w z
    have hT : ContractingWith (⟨1/2,by norm_num⟩:NNReal) T := by
      refine ⟨show (1/2:ℝ)<1 by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (y-w x) (y-w z)≤(1/2:ℝ)*dist x z
      rw [dist_eq_norm,dist_eq_norm,show (y-w x)-(y-w z)=w z-w x by abel]
      exact (hLip z x).trans (by rw [norm_sub_rev])
    obtain ⟨z,hz,-,-⟩ := hT.exists_fixedPoint 0 (by simp)
    have h : y-w z=z := hz
    refine ⟨z,?_⟩
    have he := congrArg (fun u : Euc4 => u+w z) h
    simpa only [sub_add_cancel] using he.symm
  refine ⟨⟨hInj,hSurj⟩,fun x => ?_⟩
  have hDeriv : fderiv ℝ (fun z => z+w z) x =
      ContinuousLinearMap.id ℝ Euc4 + fderiv ℝ w x :=
    ((hasFDerivAt_id x).add (hw.differentiable (by simp) x).hasFDerivAt).fderiv
  have hI : Injective (fderiv ℝ (fun z => z+w z) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hDeriv,add_apply,ContinuousLinearMap.id_apply] at hv
    have hn : ‖v‖=‖fderiv ℝ w x v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hv]
      rw [norm_neg]
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) v).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg v))
    rw [← hn] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hI⟩

set_option maxHeartbeats 500000 in
/-- The genuine germ of a nonlinear smooth chart tangent to the identity
extends to a globally regular bijective map by a correction supported in
an arbitrarily small ball. Unlike a point-translation bump, this realizes
the whole specified germ exactly on a neighborhood. -/
theorem exists_v3_compactly_supported_germ_extension
    (f : Euc4 → Euc4) (hf : ContDiff ℝ ∞ f) (hf0 : f 0=0)
    (hfD : fderiv ℝ f 0=ContinuousLinearMap.id ℝ Euc4)
    {R : ℝ} (hR : 0<R) :
    ∃ d : ℝ, 0<d ∧ d<R ∧ ∃ g : Euc4→Euc4,
      ContDiff ℝ ∞ g ∧ Bijective g ∧
      (∀ z, Bijective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedBall (0:Euc4) (d/6), g z=f z) ∧
      (∀ z ∉ ball (0:Euc4) d, g z=z) := by
  let β₀ := boxBump4D (0:Euc4) 1
  have hβ₀ : ContDiff ℝ ∞ β₀ := contDiff_boxBump4D _ _
  have hDβ₀ : Continuous (fderiv ℝ β₀) := hβ₀.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Euc4) 1).exists_bound_of_continuousOn
    hDβ₀.continuousOn
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Euc4) 1).exists_bound_of_continuousOn
    hβ₀.continuous.continuousOn
  let C := max 1 (max A B)
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  have hβVal (z : Euc4) : |β₀ z|≤C := by
    by_cases hz : z∈closedBall (0:Euc4) 1
    · rw [← Real.norm_eq_abs]
      exact (hA z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [show β₀ z=0 from boxBump4D_eq_zero_of_not_mem_ball (by norm_num) (fun h => hz (ball_subset_closedBall h)),abs_zero]
      exact hC.le
  have hβDer (z : Euc4) : ‖fderiv ℝ β₀ z‖≤C := by
    by_cases hz : z∈closedBall (0:Euc4) 1
    · exact (hB z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have he : β₀ =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz)
          fun y hy => boxBump4D_eq_zero_of_not_mem_ball (by norm_num)
            (fun h => hy (ball_subset_closedBall h))
      rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
      exact hC.le
  let h : Euc4→Euc4 := fun z => f z-z
  have hcd : ContDiff ℝ ∞ h := hf.sub contDiff_id
  have hh0 : h 0=0 := by simp [h,hf0]
  have hhD0 : fderiv ℝ h 0=0 := by
    rw [show fderiv ℝ h 0=fderiv ℝ f 0-ContinuousLinearMap.id ℝ Euc4 from
      ((hf.differentiable (by simp) 0).hasFDerivAt.sub (hasFDerivAt_id 0)).fderiv,hfD,sub_self]
  let ε := (1:ℝ)/(4*C)
  have hε : 0<ε := by positivity
  have hNear : {z : Euc4 | ‖fderiv ℝ h z‖<ε}∈𝓝 (0:Euc4) := by
    apply (isOpen_lt (hcd.continuous_fderiv (by simp)).norm continuous_const).mem_nhds
    change ‖fderiv ℝ h 0‖<ε
    rw [hhD0,norm_zero]
    exact hε
  obtain ⟨b,hb,hbb⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min (R/2) (b/2)
  have hd : 0<d := lt_min (half_pos hR) (half_pos hb)
  have hdR : d<R := (min_le_left _ _).trans_lt (by linarith)
  have hdb : d<b := (min_le_right _ _).trans_lt (by linarith)
  have hDsmall (z : Euc4) (hz : z∈closedBall (0:Euc4) d) : ‖fderiv ℝ h z‖≤ε := by
    apply le_of_lt
    apply hbb
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hdb
  have hsmall (z : Euc4) (hz : z∈closedBall (0:Euc4) d) : ‖h z‖≤ε*d := by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=h) (s:=closedBall (0:Euc4) d) (C:=ε)
      (fun x _ => hcd.differentiable (by simp) x) hDsmall
      (convex_closedBall _ _) (mem_closedBall_self hd.le) hz
    rw [hh0,sub_zero,sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hε.le)
  let L : Euc4→L[ℝ] Euc4 := d⁻¹ • ContinuousLinearMap.id ℝ Euc4
  let β : Euc4→ℝ := β₀ ∘ L
  have hβ : ContDiff ℝ ∞ β := hβ₀.comp L.contDiff
  have hβD (z : Euc4) : ‖fderiv ℝ β z‖≤C*d⁻¹ := by
    have hD : fderiv ℝ β z=(fderiv ℝ β₀ (L z)).comp L :=
      (((hβ₀.differentiable (by simp) (L z)).hasFDerivAt).comp z L.hasFDerivAt).fderiv
    rw [hD]
    have hL : ‖L‖≤d⁻¹ := by
      change ‖d⁻¹ • ContinuousLinearMap.id ℝ Euc4‖≤d⁻¹
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
      have hid : ‖ContinuousLinearMap.id ℝ Euc4‖≤1 := ContinuousLinearMap.norm_id_le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hid (inv_nonneg.mpr hd.le)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hβDer _) hL (norm_nonneg _) hC.le)
  have hβZero (z : Euc4) (hz : z∉ball (0:Euc4) d) : β z=0 := by
    apply boxBump4D_eq_zero_of_not_mem_ball (by norm_num)
    intro hz'
    have hscale : ‖L z‖=d⁻¹*‖z‖ := by
      change ‖d⁻¹ • z‖=_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    rw [mem_ball_zero_iff,hscale,inv_mul_eq_div,div_lt_iff₀ hd,one_mul] at hz'
    exact hz (mem_ball_zero_iff.mpr hz')
  let w : Euc4→Euc4 := fun z => β z • h z
  have hw : ContDiff ℝ ∞ w := hβ.smul hcd
  have hwD (z : Euc4) : ‖fderiv ℝ w z‖≤1/2 := by
    by_cases hz : z∈closedBall (0:Euc4) d
    · have he : fderiv ℝ w z=(fderiv ℝ β z).smulRight (h z)+β z • fderiv ℝ h z :=
        ((hβ.differentiable (by simp) z).hasFDerivAt.smul
          (hcd.differentiable (by simp) z).hasFDerivAt).fderiv.trans (add_comm _ _)
      rw [he]
      have h₁ : ‖(fderiv ℝ β z).smulRight (h z)‖≤(C*d⁻¹)*(ε*d) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hβD z) (hsmall z hz) (norm_nonneg _) (by positivity)
      have h₂ : ‖β z • fderiv ℝ h z‖≤C*ε := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hβVal _) (hDsmall z hz) (norm_nonneg _) hC.le
      have hcalc : (C*d⁻¹)*(ε*d)+C*ε=1/2 := by
        dsimp only [ε]
        field_simp [hd.ne',hC.ne']
        <;> ring
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq hcalc))
    · have he : w =ᶠ[𝓝 z] (fun _ => (0:Euc4)) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun y hy => by
          change β y • h y=0
          rw [hβZero y (fun hb => hy (ball_subset_closedBall hb)),zero_smul]
      rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
      norm_num
  let g : Euc4→Euc4 := fun z => z+w z
  have hgb := v3_small_remainder_diffeo w hw hwD
  refine ⟨d,hd,hdR,g,contDiff_id.add hw,hgb.1,hgb.2,?_,?_⟩
  · intro z hz
    have hcoord : ∀ i : Fin 4, |L z i-(0:Euc4) i|≤1/6 := by
      intro i
      have hnorm : ‖L z‖≤1/6 := by
        change ‖d⁻¹ • z‖≤_
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div,div_le_iff₀ hd]
        linarith [mem_closedBall_zero_iff.mp hz]
      exact (by simpa using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (L z) i) :
        |L z i-(0:Euc4) i|≤‖L z‖).trans hnorm
    have hβ1 : β z=1 := boxBump4D_eq_one_on_core (by norm_num) hcoord
    change z+β z • (f z-z)=f z
    rw [hβ1,one_smul]
    abel
  · intro z hz
    change z+β z • h z=z
    rw [hβZero _ hz,zero_smul,add_zero]

#print axioms exists_v3_compactly_supported_germ_extension
end Poincare4DModern.Core
