import NativeWhitneyLowerCornerTransitionLiteral
import NativeWhitneyOriginalCornerColumnCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerCornerTransition
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalCornerColumn (nativeWhitneyOriginalCornerColumnTarget_holds)
open ActualFramingCoordinateNaturality (normalized_imag_eq_det_div first_column_ne_zero)
open MixedCornerFrame (quarterTurn frameMap frameInvMap frameMap_frameInvMap frameInvMap_frameMap)

private theorem corner_sphere_first_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (S : CellBoundary 3 → X)
    (z : CellBoundary 3) (hS : ContMDiff SphereModel JFour ∞ S) (hs : S z ∈ c.source)
    (hGerm : (fun x => (c (S x)).1) =ᶠ[𝓝 z] fun _ => (0 : E2)) (w : E2) :
    (mfderiv JFour CornerModel c (S z) (mfderiv SphereModel JFour S z w)).1 = 0 := by
  let π := ContinuousLinearMap.fst ℝ E2 E2
  have hC := c.mdifferentiableAt (by simp) hs
  have hS' := hS.mdifferentiableAt (by simp) (x := z)
  have hπ : MDifferentiableAt CornerModel 𝓘(ℝ,E2) (π : E2 × E2 → E2) (c (S z)) :=
    ((π.contMDiff : ContMDiff CornerModel 𝓘(ℝ,E2) ∞ π).contMDiffAt).mdifferentiableAt (by simp)
  have hπD : mfderiv CornerModel 𝓘(ℝ,E2) π (c (S z)) = π :=
    (show HasMFDerivAt CornerModel 𝓘(ℝ,E2) π (c (S z)) π from π.hasFDerivAt.hasMFDerivAt).mfderiv
  have hZero : mfderiv SphereModel 𝓘(ℝ,E2) (fun x => (c (S x)).1) z = 0 := by
    rw [hGerm.mfderiv_eq (I := SphereModel) (I' := 𝓘(ℝ,E2)),mfderiv_const,ContinuousLinearMap.comp_zero]
  have hCS := mfderiv_comp_apply z hC hS' w
  have hπCS := mfderiv_comp_apply z hπ (hC.comp z hS') w
  change mfderiv SphereModel 𝓘(ℝ,E2) (fun x => (c (S x)).1) z w =
    mfderiv CornerModel 𝓘(ℝ,E2) π (c (S z)) (mfderiv SphereModel CornerModel (c ∘ S) z w) at hπCS
  rw [hπD,hCS] at hπCS
  exact hπCS.symm.trans (DFunLike.congr_fun hZero w)

theorem nativeWhitneyLowerCornerTransitionTarget_holds : nativeWhitneyLowerCornerTransitionTarget := by
  intro X _ _ _ _ S g R Γ Δ rev G e Φ W U ρ l u t hS hSR heSrc hΓ hUnit ht γ hChart
    s hs H p L C Q B N j T a V ε v m
  obtain ⟨hρ,_,hSource,_,_,hγSmooth,_,hγReg,hData⟩ := hChart
  obtain ⟨hγW,hΦS,hRead,hdS,hOverlap⟩ := hData t ht
  have hTime : seamTime rev s = t := by cases rev <;> simp [s,seamTime]
  have hpS : p = S (Γ t) := by
    have he := (G.edges s hs).1
    change H (s,0) = S (Γ (seamTime rev s)) at he
    rw [hTime] at he
    exact he
  have hpΦ : p = Φ (γ t,0) := hpS.trans hΦS.symm
  let U₀ := ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius
  have h0 : (0 : ℝ) ∈ ball 0 G.radius := mem_ball_self G.radius_pos
  have hU₀ : (s,0) ∈ U₀ := ⟨hs,h0⟩
  have hpC : p ∈ G.chart.source := (G.read (s,0) hU₀).1
  have hΦSrc : (γ t,0) ∈ Φ.source := by rw [hSource]; exact ⟨hγW,mem_ball_self hρ⟩
  have hpT : p ∈ Φ.target := hpΦ.symm ▸ Φ.map_source hΦSrc
  have hCInj : Injective C :=
    ((G.chart.isLocalDiffeomorphAt JFour CornerModel ∞ hpC).isInvertible_mfderiv (by simp)).injective
  have hBInj : Injective B :=
    ((Φ.symm.isLocalDiffeomorphAt JFour TubeModel ∞ hpT).isInvertible_mfderiv (by simp)).injective
  have hCQ (w : E2 × E2) : C (Q w) = w := by
    have hpCT := G.chart.map_source hpC
    have hInv : G.chart ∘ G.chart.symm =ᶠ[𝓝 (G.chart p)] id := by
      filter_upwards [G.chart.open_target.mem_nhds hpCT] with q hq
      exact G.chart.right_inv hq
    have h := mfderiv_comp_apply_of_eq (G.chart p) (G.chart.mdifferentiableAt (by simp) hpC)
      (G.chart.symm.mdifferentiableAt (by simp) hpCT) (G.chart.left_inv hpC) w
    change mfderiv CornerModel CornerModel (G.chart ∘ G.chart.symm) (G.chart p) w = C (Q w) at h
    rw [hInv.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  let DS := mfderiv SphereModel JFour S (Γ t)
  have hCS : S (Γ t) ∈ G.chart.source := hpS ▸ hpC
  have hCGerm : (fun x : CellBoundary 3 => (G.chart (S x)).1) =ᶠ[𝓝 (Γ t)] fun _ => (0 : E2) := by
    filter_upwards [hS.continuous.continuousAt.preimage_mem_nhds (G.chart.open_source.mem_nhds hCS)]
      with x hx
    exact (G.axes (S x) hx).1.mp ⟨x,rfl⟩
  have hFirst (w : E2) : (C (DS w)).1 = 0 := by
    change (mfderiv JFour CornerModel G.chart p (DS w)).1 = 0
    rw [hpS]
    exact corner_sphere_first_zero G.chart S (Γ t) hS hCS hCGerm w
  let F : E2 →L[ℝ] E2 := (ContinuousLinearMap.snd ℝ E2 E2).comp (C.comp DS)
  have hFInj : Injective F := by
    intro x y he
    apply hSR (Γ t)
    apply hCInj
    exact Prod.ext ((hFirst x).trans (hFirst y).symm) he
  have hFSurj : Surjective F := LinearMap.injective_iff_surjective.mp hFInj
  have hCorner (w : TangentSpace JFour p) : (C w).1 = 0 ↔ w ∈ L := by
    constructor
    · intro hw
      obtain ⟨x,hx⟩ := hFSurj (C w).2
      exact ⟨x,hCInj (Prod.ext ((hFirst x).trans hw.symm) hx)⟩
    · rintro ⟨x,rfl⟩
      exact hFirst x
  have heΓ : Γ t ∈ e.source := by
    rw [heSrc]
    simp only [mem_compl_iff,mem_singleton_iff]
    exact fun h => (ne_of_gt (hUnit ht).1) (hΓ h)
  have heT : γ t ∈ e.target := e.map_source heΓ
  have heIso : (mfderiv IPlane SphereModel e.symm (γ t)).IsInvertible :=
    (e.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ heT).isInvertible_mfderiv (by simp)
  have hD : mfderiv IPlane JFour (S ∘ e.symm) (γ t) =
      DS.comp (mfderiv IPlane SphereModel e.symm (γ t)) := by
    have h := mfderiv_comp (γ t) (hS.mdifferentiableAt (by simp)) (e.symm.mdifferentiableAt (by simp) heT)
    rw [show e.symm (γ t) = Γ t from e.left_inv heΓ] at h
    exact h
  have hRange : (mfderiv IPlane JFour (S ∘ e.symm) (γ t)).range = L := by
    rw [hD]
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨mfderiv IPlane SphereModel e.symm (γ t) x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := heIso.surjective x
      exact ⟨y,congrArg DS hy⟩
  have hTube (w : TangentSpace JFour p) : (B w).2 = 0 ↔ w ∈ L := by
    change (mfderiv JFour TubeModel Φ.symm p w).2 = 0 ↔ w ∈ L
    rw [hpS.trans hdS.symm,← hRange]
    exact hOverlap.2.2.2.2.2 w
  have hVert (w : E2) : Q (0,w) ∈ L := (hCorner _).mp (congrArg Prod.fst (hCQ (0,w)))
  have hTInj : Injective T := by
    intro x y hxy
    have hFirstEq : (B (Q (0,x))).1 = (B (Q (0,y))).1 := hxy
    have hSecondEq := ((hTube _).mpr (hVert x)).trans ((hTube _).mpr (hVert y)).symm
    have hQEq := hBInj (Prod.ext hFirstEq hSecondEq)
    exact congrArg Prod.snd ((hCQ (0,x)).symm.trans ((congrArg C hQEq).trans (hCQ (0,y))))
  have hDim : Module.finrank ℝ E2 = Module.finrank ℝ ℂ :=
    Complex.orthonormalBasisOneI.repr.toLinearEquiv.finrank_eq.symm
  have hTSurj : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f := T.toLinearMap)).mp hTInj
  have hCols := (nativeWhitneyOriginalCornerColumnTarget_holds X S g R Γ Δ rev G).2 (s,0) hU₀
  have hV : v = Q (0,quarterTurn a) := hCInj (hCols.1.trans (hCQ (0,quarterTurn a)).symm)
  have hCornerRead : N v = T (quarterTurn a) := congrArg N hV
  let D := mfderiv planeModel JFour H (s,0)
  have hDLong : D (1,0) = Q (0,a) := by
    have hCol := hCols.2.1 (1,0)
    simp only [zero_smul,one_smul] at hCol
    change C (D (1,0)) = (0,a) at hCol
    exact hCInj (hCol.trans (hCQ (0,a)).symm)
  let xAxis : ℝ → Plane := fun x => (x,0)
  let read : ℝ → ℂ × ℂ := Φ.symm ∘ (H ∘ xAxis)
  have hHAt : ContMDiffAt planeModel JFour ∞ H (s,0) :=
    G.smooth.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hU₀)
  have hxD : HasDerivAt xAxis ((1,0) : Plane) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hxM : MDifferentiableAt 𝓘(ℝ,ℝ) planeModel xAxis s := hxD.differentiableAt.mdifferentiableAt
  have hxJet : mfderiv 𝓘(ℝ,ℝ) planeModel xAxis s (1 : ℝ) = (1,0) := by
    rw [mfderiv_eq_fderiv,hxD.hasFDerivAt.fderiv]
    change (1 : ℝ) • ((1,0) : Plane) = (1,0)
    exact one_smul ℝ _
  have hHAxisM := (hHAt.mdifferentiableAt (by simp)).comp s hxM
  have hHAxisJet : mfderiv 𝓘(ℝ,ℝ) JFour (H ∘ xAxis) s 1 = D (1,0) := by
    exact (mfderiv_comp_apply s (hHAt.mdifferentiableAt (by simp)) hxM (1 : ℝ)).trans (congrArg D hxJet)
  have hΦInvD := Φ.symm.mdifferentiableAt (by simp) hpT
  have hReadM : MDifferentiableAt 𝓘(ℝ,ℝ) TubeModel read s := hΦInvD.comp s hHAxisM
  have hReadJet : mfderiv 𝓘(ℝ,ℝ) TubeModel read s 1 = B (Q (0,a)) := by
    exact (mfderiv_comp_apply s hΦInvD hHAxisM (1 : ℝ)).trans
      (congrArg B (hHAxisJet.trans hDLong))
  have hTimeC : Continuous (seamTime rev) := by
    cases rev
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hTimeIn : seamTime rev s ∈ Ioo l u := by rwa [hTime]
  have hTimeNear := hTimeC.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hTimeIn)
  have hFirstGerm : (fun x => (read x).1) =ᶠ[𝓝 s] γ ∘ seamTime rev := by
    filter_upwards [isOpen_ball.mem_nhds hs,hTimeNear] with x hx hxM
    have he : read x = (γ (seamTime rev x),0) := by
      change Φ.symm (H (x,0)) = (γ (seamTime rev x),0)
      have hAxis : H (x,0) = S (Γ (seamTime rev x)) := (G.edges x hx).1
      exact (congrArg Φ.symm hAxis).trans (hData _ hxM).2.2.1
    exact congrArg Prod.fst he
  have hSeamD : HasDerivAt (seamTime rev) ε s := by
    cases rev
    · change HasDerivAt (id : ℝ → ℝ) 1 s
      exact hasDerivAt_id s
    · change HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) s
      have h : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1 : ℝ) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      simpa only [zero_sub] using h
  have hγD := (hγSmooth.contDiffAt (isOpen_Ioo.mem_nhds hTimeIn)).differentiableAt (by simp)
  have hγSeam := hγD.hasFDerivAt.comp_hasDerivAt s hSeamD
  have hΓVelocity : fderiv ℝ (γ ∘ seamTime rev) s (1 : ℝ) = ε • V := by
    rw [hγSeam.hasFDerivAt.fderiv]
    change (1 : ℝ) • ((fderiv ℝ γ (seamTime rev s)) ε) = ε • V
    rw [one_smul,hTime]
    simpa only [smul_eq_mul,mul_one,V] using (fderiv ℝ γ t).map_smul ε (1 : ℝ)
  have hReadFst := mfderiv_comp_apply s (mdifferentiableAt_fst (I := IPlane) (I' := IPlane)) hReadM (1 : ℝ)
  change mfderiv 𝓘(ℝ,ℝ) IPlane (fun x => (read x).1) s 1 =
    mfderiv TubeModel IPlane (Prod.fst : ℂ × ℂ → ℂ) (read s) (mfderiv 𝓘(ℝ,ℝ) TubeModel read s 1) at hReadFst
  rw [hFirstGerm.mfderiv_eq,mfderiv_eq_fderiv,mfderiv_fst,hReadJet] at hReadFst
  have hLong : T a = ε • V := hReadFst.symm.trans hΓVelocity
  have hMiddleRead : B m = (Complex.I * V,0) := by
    have hInv : Φ.symm ∘ Φ =ᶠ[𝓝 (γ t,0)] id := by
      filter_upwards [Φ.open_source.mem_nhds hΦSrc] with q hq
      exact Φ.left_inv hq
    have h := mfderiv_comp_apply_of_eq (γ t,0) hΦInvD (Φ.mdifferentiableAt (by simp) hΦSrc)
      hpΦ.symm (Complex.I * V,0)
    change mfderiv TubeModel TubeModel (Φ.symm ∘ Φ) (γ t,0) (Complex.I * V,0) = B m at h
    rw [hInv.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  have ha : a ≠ 0 := (G.axis_rank s hs).1
  let E : Plane ≃L[ℝ] E2 :=
    (LinearEquiv.ofLinearMap (frameMap a) (frameInvMap a)
      (LinearMap.ext (frameMap_frameInvMap a ha))
      (LinearMap.ext (frameInvMap_frameMap a ha))).toContinuousLinearEquiv
  let J : E2 ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hTInj) (LinearMap.range_eq_top.mpr hTSurj)
  let A := Complex.equivRealProdCLM.trans (E.trans J)
  have hA1 : A 1 = T a := by
    change T (frameMap a ((1 : ℂ).re,(1 : ℂ).im)) = T a
    simp [frameMap]
  have hAI : A Complex.I = T (quarterTurn a) := by
    change T (frameMap a (Complex.I.re,Complex.I.im)) = T (quarterTurn a)
    simp [frameMap]
  have hε : ε ≠ 0 := by cases rev <;> simp [ε]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hVne : V ≠ 0 := hγReg t ht
  have hRatio : N v / V = (ε : ℂ) * (A Complex.I / A 1) := by
    rw [hCornerRead,← hAI,hA1,hLong,Complex.real_smul]
    field_simp [hεC,hVne]
  have hIm : (N v / V).im =
      ε * (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) / Complex.normSq (A 1)) := by
    rw [hRatio,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      normalized_imag_eq_det_div]
  have hNorm := Complex.normSq_pos.mpr (first_column_ne_zero A)
  refine ⟨hpS,hpΦ,hpC,hpT,hCorner,hTube,hVert,⟨hTInj,hTSurj⟩,hLong,hCornerRead,hMiddleRead,
    A,hA1,hAI,hIm,?_,?_⟩
  · rw [hIm,← mul_div_assoc,div_pos_iff_of_pos_right hNorm]
  · rw [hIm,← mul_div_assoc,div_lt_iff₀ hNorm,zero_mul]

end Poincare4D.ActualNativeWhitneyLowerCornerTransition
#print axioms Poincare4D.ActualNativeWhitneyLowerCornerTransition.nativeWhitneyLowerCornerTransitionTarget_holds
