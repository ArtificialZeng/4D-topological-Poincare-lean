import NativeWhitneyCapSphereTransportLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapSphereTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedModel)
open ActualOriginalFixedSphereMixedTriples (exactRadiusSphereTarget_holds)
open ActualCompressionHemisphereRank
  (original_capCoord_derivative_injective original_capCoord_smooth)

theorem nativeWhitneyCapSphereTransportTarget_holds :
    nativeWhitneyCapSphereTransportTarget := by
  intro R hR q
  obtain ⟨hq,hRange⟩ := exactRadiusSphereTarget_holds R hR
  let a := R * (Real.sqrt 3 / 2)
  let M : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ha : a ≠ 0 := mul_ne_zero hR.ne' (div_ne_zero hs (by norm_num))
  have hqComp : q = M ∘ CompressionSphere.capCoord := by
    funext p
    change R • CompressionSphere.sxy p = a • ((2 / Real.sqrt 3 : ℝ) • CompressionSphere.sxy p)
    rw [smul_smul,show a * (2 / Real.sqrt 3) = R by dsimp only [a]; field_simp]
  have hM : ContMDiff IPlane IPlane ∞ M := M.contDiff.contMDiff
  have hMD (z : ℂ) : mfderiv IPlane IPlane M z = M := by
    rw [mfderiv_eq_fderiv]
    exact M.fderiv
  have hReg (p) (hp : q p ∈ ball (0 : ℂ) R) :
      Surjective (mfderiv SphereModel IPlane q p) := by
    change R • CompressionSphere.sxy p ∈ ball (0 : ℂ) R at hp
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le] at hp
    have hxy : ‖CompressionSphere.sxy p‖ < 1 := by
      by_contra hn
      have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hR.le
      linarith
    have hh : CompressionSphere.sh p ≠ 0 := by
      intro he
      have hn := CompressionSphere.norm_sxy_sq p
      rw [he] at hn
      nlinarith [norm_nonneg (CompressionSphere.sxy p)]
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      mfderiv SphereModel IPlane CompressionSphere.capCoord p
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex]
      simp
    have hNative : Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (original_capCoord_derivative_injective p hh)
    rw [hqComp,mfderiv_comp p (hM.mdifferentiableAt (by simp))
      (original_capCoord_smooth.mdifferentiableAt (by simp)),hMD]
    intro z
    change ℂ at z
    obtain ⟨v,hv⟩ := hNative (a⁻¹ • z)
    refine ⟨v,?_⟩
    change a • B v = z
    rw [hv,smul_smul,mul_inv_cancel₀ ha,one_smul]
  refine ⟨hq,hRange,hReg,?_⟩
  intro X _ _ _ d g K hd hg hPlane hAvoid p hp heq
  change d p.1 = g (q p.2) at heq
  have hqClosed : q p.2 ∈ closedBall (0 : ℂ) R := hRange ▸ mem_range_self p.2
  have hqOpen : q p.2 ∈ ball (0 : ℂ) R := by
    apply mem_ball.mpr
    refine lt_of_le_of_ne (mem_closedBall.mp hqClosed) ?_
    intro he
    exact hAvoid p.1 hp.1 ⟨q p.2,mem_sphere.mpr he,heq.symm⟩
  have hs := hPlane (p.1,q p.2) ⟨hp.1,hqClosed⟩ heq
  have hdPlane := mfderiv_comp (p.1,q p.2) (hd.mdifferentiableAt (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (p.1,q p.2))
  have hgPlane := mfderiv_comp (p.1,q p.2) (hg.mdifferentiableAt (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (p.1,q p.2))
  rw [hdPlane,hgPlane,mfderiv_fst,mfderiv_snd] at hs
  have hfst := mfderiv_comp p (hd.mdifferentiableAt (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst p)
  have hsnd := mfderiv_comp p ((hg.comp hq).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd p)
  have hcomp := mfderiv_comp p.2 (hg.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd,hcomp]
  intro z
  obtain ⟨⟨u,w⟩,huw⟩ := hs z
  obtain ⟨v,hv⟩ := hReg p.2 hqOpen w
  refine ⟨(u,v),?_⟩
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d p.1
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g (q p.2)
  let E : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv SphereModel IPlane q p.2
  change E v = w at hv
  change A u - B (E v) = z
  rw [hv]
  exact huw

end Poincare4D.ActualNativeWhitneyCapSphereTransport
#print axioms Poincare4D.ActualNativeWhitneyCapSphereTransport.nativeWhitneyCapSphereTransportTarget_holds
