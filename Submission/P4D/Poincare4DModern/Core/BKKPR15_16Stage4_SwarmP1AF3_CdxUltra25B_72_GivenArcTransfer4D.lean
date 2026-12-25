import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_71_ActualStage1RadialEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A regular guide through the actual attaching collar admits a
flat-fibre slide to a specified landing region, rather than only
some point beyond the end of the fixed cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem cdxUltra25B_continuous_zeroLoc : Continuous zeroLocPush :=
  euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)

private theorem cdxUltra25B_continuous_zeroSheet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b) :
    Continuous D.zeroSheetPush :=
  D.disc.contMDiff_extMap.continuous.comp cdxUltra25B_continuous_zeroLoc

/-- A specified embedded regular guide, with a protected continuation
into an actual destination set. The slide removes exactly its initial
intersection and transports it to that same destination. -/
theorem cdxUltra25B_pushDown_core_along_given_arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (A V Z N Dest : Set M) (hAclosed : IsClosed A) (hVo : IsOpen V)
    (hVN : V ⊆ N) (hVZ : Disjoint V Z)
    (u₀ : Euc2) (hu₀ : ‖u₀‖ < 1) (hHit : D.zeroSheetPush u₀ ∈ A)
    (hCrossFin : {u : Euc2 | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}.Finite)
    (γ : ℝ → Euc2) (hγcd : ContDiff ℝ ∞ γ) (hγinj : Injective γ)
    (hγimm : ∀ t : ℝ, deriv γ t ≠ 0) (hγ₀ : γ 0 = u₀)
    (hγClosed : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ClosedD2)
    (hArcUnique : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ ClosedD2,
      D.zeroSheetPush (γ t) = D.zeroSheetPush u → u = γ t)
    (hArcRoom : ∀ t ∈ Icc (0:ℝ) 1, D.zeroSheetPush (γ t) ∈ V)
    (hArcNoCross : ∀ t ∈ Ioc (0:ℝ) 1, D.zeroSheetPush (γ t) ∉ A)
    (δ_ex : ℝ) (hδ_ex : 0 < δ_ex)
    (hγoutside : ∀ t ∈ Ioc (1:ℝ) (1+δ_ex),
      1 < ‖γ t‖ ∧ D.zeroSheetPush (γ t) ∈ Dest) :
    ∃ (Φ : SmoothDiffeo4D M) (u_exit : Euc2),
      1 < ‖u_exit‖ ∧ D.zeroSheetPush u_exit ∈ Dest ∧ D.zeroSheetPush u_exit ∈ V ∧
      D.zeroSheetPush u_exit ∉ range D.disc.core ∧
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z, Φ x = x) ∧ MapsTo Φ N N ∧
      Φ (D.zeroSheetPush u₀) = D.zeroSheetPush u_exit ∧
      (Φ '' A) ∩ range D.disc.core = (A ∩ range D.disc.core) \ {D.zeroSheetPush u₀} := by
  classical
  let Cross : Set Euc2 := {u | u ∈ ClosedD2 ∧ D.zeroSheetPush u ∈ A}
  let L : Set Euc2 := γ '' Icc (0:ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image hγcd.continuous
  have hLD : L ⊆ ClosedD2 := by
    rintro _ ⟨t,ht,rfl⟩
    exact hγClosed t ht
  have hNoSelf : ∀ u ∈ L, ∀ v ∈ ClosedD2, D.zeroSheetPush u = D.zeroSheetPush v → v = u := by
    rintro _ ⟨t,ht,rfl⟩ v hv he
    exact hArcUnique t ht v hv he
  have hLV : MapsTo D.zeroSheetPush L V := by
    rintro _ ⟨t,ht,rfl⟩
    exact hArcRoom t ht
  obtain ⟨W,inv,hWo,hFWo,hinv,hleft,hright,hLW,hFWV,hTargetPreimage,hTarget⟩ :=
    D.exists_zeroSheet_openChart L hLc hLD hNoSelf V hVo hLV
  let E : Set Euc2 := D.zeroSheetPush ⁻¹' A
  have hEc : IsClosed E := hAclosed.preimage (cdxUltra25B_continuous_zeroSheet D)
  let O : Set Euc2 := OpenD2 \ (Cross \ {u₀})
  have hOo : IsOpen O := isOpen_ball.sdiff (hCrossFin.subset sdiff_subset).isClosed
  have hu₀O : u₀ ∈ O := ⟨mem_ball_zero_iff.mpr hu₀,fun h => h.2 (mem_singleton _)⟩
  have hOE : O ∩ E ⊆ {u₀} := by
    rintro u ⟨hu,he⟩
    by_contra hne
    exact hu.2 ⟨⟨ball_subset_closedBall hu.1,he⟩,hne⟩
  have hEdel : E \ {u₀} = E ∩ Oᶜ := by
    ext u
    constructor
    · rintro ⟨he,hne⟩
      exact ⟨he,fun ho => hne (hOE ⟨ho,he⟩)⟩
    · rintro ⟨he,ho⟩
      refine ⟨he,?_⟩
      intro h
      exact ho ((mem_singleton_iff.mp h).symm ▸ hu₀O)
  let Uarc := (E \ {u₀})ᶜ
  have hUarco : IsOpen Uarc := by
    have hc : IsClosed (E \ {u₀}) := by rw [hEdel]; exact hEc.inter hOo.isClosed_compl
    exact hc.isOpen_compl
  have hLU : L ⊆ Uarc := by
    intro u hu h
    obtain ⟨t,ht,rfl⟩ := hu
    by_cases ht0 : t = 0
    · exact h.2 (by rw [ht0,hγ₀]; exact mem_singleton _)
    · exact hArcNoCross t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩ h.1
  -- Extend the chosen regular arc a little beyond the boundary while
  -- staying in the genuine chart and avoiding all other axis crossings.
  let J : Set ℝ := {t | zeroLocPush (γ t) ∈ W ∧ γ t ∈ Uarc}
  have hJo : IsOpen J := (hWo.preimage (cdxUltra25B_continuous_zeroLoc.comp hγcd.continuous)).inter
    (hUarco.preimage hγcd.continuous)
  have hγ1L : γ 1 ∈ L := ⟨1,by simp,rfl⟩
  have hJ1 : (1 : ℝ) ∈ J := ⟨hLW _ hγ1L,hLU hγ1L⟩
  obtain ⟨e,he,heJ⟩ := Metric.isOpen_iff.mp hJo 1 hJ1
  let δ := min (e / 2) (δ_ex / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδe : δ < e := (min_le_left _ _).trans_lt (by linarith)
  have hδex : δ ≤ δ_ex := (min_le_right _ _).trans (by linarith)
  let τ := 1 + δ
  have hτ0 : 0 < τ := by dsimp [τ]; linarith
  have hτ1 : 1 < τ := by dsimp [τ]; linarith
  have hJlong : ∀ t ∈ Icc (0 : ℝ) τ, t ∈ J := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have htL : γ t ∈ L := ⟨t,⟨ht.1,ht1⟩,rfl⟩
      exact ⟨hLW _ htL,hLU htL⟩
    · apply heJ
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht1)))]
      dsimp [τ] at ht
      linarith [ht.2]
  let γ' : ℝ → Euc2 := fun t => γ (τ * t)
  have hγ'cd : ContDiff ℝ ∞ γ' := hγcd.comp (contDiff_const.mul contDiff_id)
  have hγ'inj : Function.Injective γ' := fun x y h => mul_left_cancel₀ hτ0.ne' (hγinj h)
  have hγ'imm : ∀ t : ℝ, deriv γ' t ≠ 0 := by
    intro t
    have hlin : HasDerivAt (fun t : ℝ => τ * t) τ t := by simpa using (hasDerivAt_id t).const_mul τ
    have h := ((hγcd.differentiable (by simp) (τ * t)).hasDerivAt).scomp t hlin
    have hd : deriv γ' t = τ • deriv γ (τ * t) := by simpa [γ',Function.comp_def] using h.deriv
    rw [hd]
    exact smul_ne_zero hτ0.ne' (hγimm _)
  have hγ'₀ : γ' 0 = u₀ := by simpa [γ'] using hγ₀
  have hγ'₁ : γ' 1 = γ τ := by simp [γ']
  have hγ'J : ∀ t ∈ Icc (0 : ℝ) 1, τ * t ∈ J := fun t ht =>
    hJlong _ ⟨mul_nonneg hτ0.le ht.1, by nlinarith [mul_le_mul_of_nonneg_left ht.2 hτ0.le]⟩
  let Qa := zeroLocPush '' (γ' '' Icc (0 : ℝ) 1)
  have hQac : IsCompact Qa := (isCompact_Icc.image hγ'cd.continuous).image cdxUltra25B_continuous_zeroLoc
  have hQaW : Qa ⊆ W := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact (hγ'J t ht).1
  obtain ⟨s,hs0,hsW⟩ := hQac.exists_thickening_subset_open hWo hQaW
  let r_out := s / 2
  let r_in := s / 4
  have hrin : 0 < r_in := by dsimp [r_in]; positivity
  have hrio : r_in < r_out := by dsimp [r_in,r_out]; linarith
  have hγ'W : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out →
      euc2ProdToEuc4 (γ' t,w) ∈ W := by
    intro t ht w hw
    refine hsW (Metric.mem_thickening_iff.mpr ⟨zeroLocPush (γ' t),⟨γ' t,⟨t,ht,rfl⟩,rfl⟩,?_⟩)
    rw [dist_eq_norm,zeroLocPush]
    have h := norm_euc2ProdToEuc4_sub_le (γ' t) w (γ' t) 0
    simp only [sub_self,norm_zero,sub_zero,zero_add] at h
    dsimp [r_out] at hw
    linarith
  have hγ'U : γ' '' Icc (0 : ℝ) 1 ⊆ Uarc := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hγ'J t ht).2
  let F := D.disc.extMap
  let T := range D.disc.core
  let Lsup := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ Uarc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  let Qaxis := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
  have hLsupV : Lsup ⊆ V := (image_mono (by exact fun _ hz => (by exact hz.1))).trans hFWV
  have hTQ : T ∩ Lsup ⊆ Qaxis := fun x hx =>
    hTarget ⟨hx.1,(image_mono (by exact fun _ hz => (by exact hz.1))) hx.2⟩
  have hAone : A ∩ Lsup ∩ Qaxis ⊆ {D.zeroSheetPush (γ' 0)} := by
    rintro y ⟨⟨hyA,⟨z,hz,rfl⟩⟩,⟨w,hw,heq⟩⟩
    have hwz : w = z := by
      calc
        w = inv (D.disc.extMap w) := (hleft w hw.1).symm
        _ = inv (D.disc.extMap z) := congrArg inv heq
        _ = z := hleft z hz.1
    have hz0 : (euc4ToEuc2Prod z).2 = 0 := hwz ▸ hw.2
    let u := (euc4ToEuc2Prod z).1
    have hzu : zeroLocPush u = z := by
      unfold zeroLocPush u
      rw [← hz0,euc2ProdToEuc4_euc4ToEuc2Prod]
    have huE : u ∈ E := by change D.zeroSheetPush u ∈ A; unfold SmoothCap4D.zeroSheetPush; rw [hzu]; exact hyA
    have hueq : u = u₀ := by
      by_contra hne
      exact hz.2.1 ⟨huE,hne⟩
    rw [mem_singleton_iff,← hzu,hueq,hγ'₀]
    rfl
  have hExitNorm : 1 < ‖γ' 1‖ := by
    rw [hγ'₁]
    exact (hγoutside τ ⟨hτ1,by dsimp [τ]; linarith⟩).1
  have hDest : D.zeroSheetPush (γ' 1) ∈ Dest := by
    rw [hγ'₁]
    exact (hγoutside τ ⟨hτ1,by dsimp [τ]; linarith⟩).2
  have hExitW : zeroLocPush (γ' 1) ∈ W := (hγ'J 1 (by simp)).1
  have hExitT : D.zeroSheetPush (γ' 1) ∉ T := by
    intro h
    have hFmem : D.zeroSheetPush (γ' 1) ∈ F '' W := ⟨_,hExitW,rfl⟩
    exact (not_le_of_gt hExitNorm) (by
      obtain ⟨u,hu⟩ := h
      have huW : zeroLocPush u.1 ∈ W := hTargetPreimage u (hu.symm ▸ hFmem)
      have hEq : zeroLocPush u.1 = zeroLocPush (γ' 1) := by
        rw [← hleft _ huW,← hleft _ hExitW]
        exact congrArg inv ((D.zeroSheetPush_eq_core u).trans hu)
      have hbase := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
      simp only [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4] at hbase
      rw [← hbase]
      exact mem_closedBall_zero_iff.mp u.2)
  have hpT : D.zeroSheetPush (γ' 0) ∈ T := by
    rw [hγ'₀]
    exact ⟨⟨u₀,mem_closedBall_zero_iff.mpr hu₀.le⟩,
      (D.zeroSheetPush_eq_core ⟨u₀,mem_closedBall_zero_iff.mpr hu₀.le⟩).symm⟩
  obtain ⟨Φ,hΦout,hΦZ,hΦN,hΦp,_,hΦint⟩ := exists_singleCrossing_pushDown_of_flatArc
    hWo hFWo D.disc.contMDiff_extMap.contMDiffOn hinv hleft hright hγ'cd hγ'inj hγ'imm
    hrin hrio hγ'W hUarco hγ'U A T Z N
    ⟨by rw [hγ'₀]; exact hHit,hpT⟩ hTQ hAone hExitT (hVZ.mono_left hLsupV) (hLsupV.trans hVN)
  refine ⟨Φ,γ' 1,hExitNorm,hDest,hFWV ⟨_,hExitW,rfl⟩,hExitT,
    fun x hx => hΦout x (fun h => hx (hLsupV h)),hΦZ,hΦN,?_,?_⟩
  · simpa only [hγ'₀,SmoothCap4D.zeroSheetPush,zeroLocPush] using hΦp
  · simpa only [hγ'₀,SmoothCap4D.zeroSheetPush,zeroLocPush] using hΦint


#print axioms cdxUltra25B_pushDown_core_along_given_arc
end Poincare4DModern.Core
