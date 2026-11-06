import NativeWhitneyUpperCornerTransitionLiteral
import NativeWhitneyOriginalCornerColumnCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperCornerTransition
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale)
open ActualNativeWhitneySmoothInwardGerm (nativeStripInwardField nativeStripNormalRead)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerBeta)
open ActualNativeWhitneyOriginalCornerColumn (nativeWhitneyOriginalCornerColumnTarget_holds)
open ActualFramingCoordinateNaturality (normalized_imag_eq_det_div first_column_ne_zero)
open MixedCornerFrame (quarterTurn frameMap frameInvMap frameMap_frameInvMap frameInvMap_frameMap)

private theorem corner_inverse_right {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞)
    (p : X) (hp : p ∈ c.source) (w : E2 × E2) :
    mfderiv JFour CornerModel c p (mfderiv CornerModel JFour c.symm (c p) w) = w := by
  have ht := c.map_source hp
  have hGerm : c ∘ c.symm =ᶠ[𝓝 (c p)] id := by
    filter_upwards [c.open_target.mem_nhds ht] with z hz
    exact c.right_inv hz
  have hComp := mfderiv_comp_apply_of_eq (c p) (c.mdifferentiableAt (by simp) hp)
    (c.symm.mdifferentiableAt (by simp) ht) (c.left_inv hp) w
  change mfderiv CornerModel CornerModel (c ∘ c.symm) (c p) w =
    mfderiv JFour CornerModel c p (mfderiv CornerModel JFour c.symm (c p) w) at hComp
  rw [hGerm.mfderiv_eq,mfderiv_id] at hComp
  exact hComp.symm

private theorem disk_corner_second_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (g : ℂ → X) (y : ℂ)
    (hg : ContMDiff IPlane JFour ∞ g) (hs : g y ∈ c.source)
    (hGerm : (fun z => (c (g z)).2) =ᶠ[𝓝 y] fun _ => (0 : E2)) (w : ℂ) :
    (mfderiv JFour CornerModel c (g y) (mfderiv IPlane JFour g y w)).2 = 0 := by
  let P := ContinuousLinearMap.snd ℝ E2 E2
  have hC := c.mdifferentiableAt (by simp) hs
  have hG := hg.mdifferentiableAt (by simp) (x:=y)
  have hP : MDifferentiableAt CornerModel 𝓘(ℝ,E2) (P : E2 × E2 → E2) (c (g y)) :=
    ((P.contMDiff : ContMDiff CornerModel 𝓘(ℝ,E2) ∞ P).contMDiffAt).mdifferentiableAt (by simp)
  have hPD : mfderiv CornerModel 𝓘(ℝ,E2) P (c (g y)) = P :=
    (show HasMFDerivAt CornerModel 𝓘(ℝ,E2) P (c (g y)) P from
      P.hasFDerivAt.hasMFDerivAt).mfderiv
  have hZ : mfderiv IPlane 𝓘(ℝ,E2) (fun z => (c (g z)).2) y = 0 := by
    rw [hGerm.mfderiv_eq (I:=IPlane) (I':=𝓘(ℝ,E2)),mfderiv_const,ContinuousLinearMap.comp_zero]
  have hCG := mfderiv_comp_apply y hC hG w
  have hPCG := mfderiv_comp_apply y hP (hC.comp y hG) w
  change mfderiv IPlane 𝓘(ℝ,E2) (fun z => (c (g z)).2) y w =
    mfderiv CornerModel 𝓘(ℝ,E2) P (c (g y))
      (mfderiv IPlane CornerModel (c ∘ g) y w) at hPCG
  rw [hPD,hCG] at hPCG
  exact hPCG.symm.trans (DFunLike.congr_fun hZ w)

private theorem upper_strip_jet {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (H : Plane → X) (s : ℝ)
    (hH : ContMDiffAt planeModel JFour ∞ H (0,s)) (hΦ : H (0,s) ∈ Φ.target) :
    nativeStripInwardField Φ H true s =
      (mfderiv JFour TubeModel Φ.symm (H (0,s))
        (mfderiv planeModel JFour H (0,s) (1,-1))).2 := by
  let L : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL0 : L (s,0) = (0,s) := by ext <;> simp [L]
  have hL1 : L (0,1) = (1,-1) := by ext <;> simp [L]
  have hLS : ContMDiffAt planeModel planeModel ∞ L (s,0) := L.contMDiff.contMDiffAt
  have hLD : mfderiv planeModel planeModel L (s,0) = L :=
    (show HasMFDerivAt planeModel planeModel L (s,0) L from
      L.hasFDerivAt.hasMFDerivAt).mfderiv
  have hHS : ContMDiffAt planeModel JFour ∞ (H ∘ L) (s,0) := hH.comp_of_eq hLS hL0
  have hBase : (H ∘ L) (s,0) = H (0,s) := congrArg H hL0
  have hΦS := Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hΦ)
  have hRead : ContMDiffAt planeModel TubeModel ∞ (Φ.symm ∘ (H ∘ L)) (s,0) :=
    hΦS.comp_of_eq hHS hBase
  have hA := mfderiv_comp_apply_of_eq (s,0) (hH.mdifferentiableAt (by simp))
    (hLS.mdifferentiableAt (by simp)) hL0 (0,1)
  have hB := mfderiv_comp_apply_of_eq (s,0) (hΦS.mdifferentiableAt (by simp))
    (hHS.mdifferentiableAt (by simp)) hBase (0,1)
  have hP := mfderiv_comp_apply (s,0) (mdifferentiableAt_snd (I:=IPlane) (I':=IPlane))
    (hRead.mdifferentiableAt (by simp)) (0,1)
  change mfderiv planeModel IPlane (nativeStripNormalRead Φ H true) (s,0) (0,1) =
    mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) ((Φ.symm ∘ (H ∘ L)) (s,0))
      (mfderiv planeModel TubeModel (Φ.symm ∘ (H ∘ L)) (s,0) (0,1)) at hP
  rw [mfderiv_eq_fderiv,mfderiv_snd,hB,hA,hLD] at hP
  change nativeStripInwardField Φ H true s =
    (mfderiv JFour TubeModel Φ.symm (H (0,s))
      (mfderiv planeModel JFour H (0,s) (L (0,1)))).2 at hP
  exact hP.trans (congrArg (fun w : Plane =>
    (mfderiv JFour TubeModel Φ.symm (H (0,s)) (mfderiv planeModel JFour H (0,s) w)).2) hL1)

theorem nativeWhitneyUpperCornerTransitionTarget_holds :
    nativeWhitneyUpperCornerTransitionTarget := by
  intro X _ _ _ _ S g R Γ Δ rev C Φ W s H y p a hs hy hOverlap hRank N Q j T v
  obtain ⟨_,hg,_,_,hTarget,hKer⟩ := hOverlap
  have hP : p = g y := (C.edges s hs).2
  let B := ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius
  have h0 : (0 : ℝ) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hB : (0,s) ∈ B := ⟨h0,hs⟩
  have hpS : p ∈ C.chart.source := (C.read (0,s) hB).1
  have hGY : g y ∈ C.chart.source := hP ▸ hpS
  let D := mfderiv IPlane JFour g y
  let P := mfderiv JFour CornerModel C.chart p
  have hInv (w : E2 × E2) : P (Q w) = w := corner_inverse_right C.chart p hpS w
  obtain ⟨J,hJ⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    C.chart (by simp) hpS
  have hPInj : Injective P := by
    change Injective (mfderiv JFour CornerModel C.chart p)
    rw [←hJ]
    exact J.injective
  have hGerm : (fun z => (C.chart (g z)).2) =ᶠ[𝓝 y] fun _ => (0 : E2) := by
    filter_upwards [isOpen_ball.mem_nhds hy, hg.continuous.continuousAt.preimage_mem_nhds
      (C.chart.open_source.mem_nhds hGY)] with z hz hSrc
    exact (C.axes (g z) hSrc).2.mp ⟨z,ball_subset_closedBall hz,rfl⟩
  have hSecond (w : ℂ) : (P (D w)).2 = 0 := by
    change (mfderiv JFour CornerModel C.chart p (D w)).2 = 0
    rw [hP]
    exact disk_corner_second_zero C.chart g y hg hGY hGerm w
  have hReadKernel (w : TangentSpace JFour p) : N w = 0 ↔ w ∈ D.range := by
    change (mfderiv JFour TubeModel Φ.symm p w).2 = 0 ↔ w ∈ D.range
    rw [hP]
    exact hKer w
  have hDim : Module.finrank ℝ ℂ = Module.finrank ℝ E2 :=
    Complex.orthonormalBasisOneI.repr.toLinearEquiv.finrank_eq
  let K : ℂ →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 E2).comp (P.comp D)
  have hKInj : Injective K := by
    intro u w he
    exact hRank (hPInj (Prod.ext he ((hSecond u).trans (hSecond w).symm)))
  have hKSurj : Surjective K :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f:=K.toLinearMap)).mp hKInj
  have hHoriz (w : E2) : N (Q (w,0)) = 0 := by
    obtain ⟨u,hu⟩ := hKSurj w
    apply (hReadKernel _).mpr
    exact ⟨u,hPInj ((Prod.ext hu (hSecond u)).trans (hInv (w,0)).symm)⟩
  have hTInj : Injective T := by
    intro u w he
    have hZero : T (u-w) = 0 := by rw [map_sub,he,sub_self]
    have hN : N (Q (0,u-w)) = 0 := hZero
    obtain ⟨z,hz⟩ := (hReadKernel _).mp hN
    have hh := congrArg (fun b => (P b).2) hz
    have heq : (0 : E2) = u-w :=
      (hSecond (show ℂ from z)).symm.trans (hh.trans (congrArg Prod.snd (hInv (0,u-w))))
    exact sub_eq_zero.mp heq.symm
  have hTSurj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim.symm (f:=T.toLinearMap)).mp hTInj
  have hTB : Bijective T := ⟨hTInj,hTSurj⟩
  have hCols := (nativeWhitneyOriginalCornerColumnTarget_holds X S g R Γ Δ rev C).2 (0,s) hB
  have hV : v = Q (0,quarterTurn a) :=
    hPInj (hCols.1.trans (hInv (0,quarterTurn a)).symm)
  have hRead : N v = T (quarterTurn a) := by
    exact congrArg N hV
  let b := fderiv ℝ (originalPairCornerBeta g Δ rev C.chart) s (1 : ℝ)
  have hDisk : mfderiv planeModel JFour H (0,s) (1,-1) = Q (-b,a) := by
    apply hPInj
    exact (hCols.2.1 (1,-1)).trans (by simpa [b,a] using (hInv (-b,a)).symm)
  have hSplit : ((-b,a) : E2 × E2) = (-b,0) + (0,a) := by ext <;> simp
  have hJet : nativeStripInwardField Φ H true s = T a := by
    have hHAt : ContMDiffAt planeModel JFour ∞ H (0,s) :=
      C.smooth.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hB)
    have hTP : p ∈ Φ.target := hP.symm ▸ hTarget
    rw [upper_strip_jet Φ H s hHAt hTP,hDisk]
    let M : (E2 × E2) →L[ℝ] ℂ := N.comp Q
    change M (-b,a) = M (0,a)
    calc
      M (-b,a) = M ((-b,0) + (0,a)) := congrArg M hSplit
      _ = M (-b,0) + M (0,a) := M.map_add (-b,0) (0,a)
      _ = M (0,a) := by rw [show M (-b,0) = 0 from hHoriz (-b),zero_add]
  have ha : a ≠ 0 := (C.axis_rank 0 h0).1
  let F : Plane ≃L[ℝ] E2 :=
    (LinearEquiv.ofLinearMap (frameMap a) (frameInvMap a)
      (LinearMap.ext (frameMap_frameInvMap a ha))
      (LinearMap.ext (frameInvMap_frameMap a ha))).toContinuousLinearEquiv
  let G : E2 ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hTInj) (LinearMap.range_eq_top.mpr hTSurj)
  let A := Complex.equivRealProdCLM.trans (F.trans G)
  have hA1 : A 1 = T a := by
    change T (frameMap a ((1 : ℂ).re,(1 : ℂ).im)) = T a
    simp [frameMap]
  have hAI : A Complex.I = T (quarterTurn a) := by
    change T (frameMap a (Complex.I.re,Complex.I.im)) = T (quarterTurn a)
    simp [frameMap]
  refine ⟨hTB,hJet,hRead,A,hA1,hAI,?_⟩
  intro t ν _ht hScale hν
  have hνC : ν = ((seamScale rev t : ℝ) : ℂ)⁻¹ * A 1 := by
    rw [hν,hJet,←hA1,Complex.real_smul,Complex.ofReal_inv]
  have hS : ((seamScale rev t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hScale.ne'
  have hA := first_column_ne_zero A
  have hν0 : ν ≠ 0 := by rw [hνC]; exact mul_ne_zero (inv_ne_zero hS) hA
  have hRatio : N v / ν = ((seamScale rev t : ℝ) : ℂ) * (A Complex.I / A 1) := by
    rw [hRead,←hAI,hνC]
    field_simp [hS,hA]
  have hIm : (N v / ν).im =
      seamScale rev t * (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) / Complex.normSq (A 1)) := by
    rw [hRatio,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      normalized_imag_eq_det_div]
  have hNorm : 0 < Complex.normSq (A 1) := Complex.normSq_pos.mpr hA
  refine ⟨hν0,hIm,?_,?_⟩
  · rw [hIm,mul_pos_iff_of_pos_left hScale,div_pos_iff_of_pos_right hNorm]
  · let q := LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) / Complex.normSq (A 1)
    have hMul : seamScale rev t * q < 0 ↔ q < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hScale :
        seamScale rev t * q < seamScale rev t * 0 ↔ q < 0)
    rw [hIm,hMul,div_lt_iff₀ hNorm,zero_mul]

end Poincare4D.ActualNativeWhitneyUpperCornerTransition
#print axioms Poincare4D.ActualNativeWhitneyUpperCornerTransition.nativeWhitneyUpperCornerTransitionTarget_holds
