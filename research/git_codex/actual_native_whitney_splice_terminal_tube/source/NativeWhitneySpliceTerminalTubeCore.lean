import NativeWhitneySpliceTerminalTubeTarget
import NativeWhitneySpliceTerminalExtensionCore
import NativeWhitneyTwistCoordinateTubeCore
import NativeWhitneyTwistEmbeddedFrontierTubeCore
import NativeWhitneyTwistFrontierCollarCore
import ExteriorIsolation
import Mathlib.Topology.TietzeExtension

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySpliceTerminalTube
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage isCompact_lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneySmoothSpliceTransport (correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame prescribedDiskCoordinate)
open ActualNativeWhitneyTwistCoordinateTube (nativeWhitneyTwistCoordinateTubeTarget_holds)
open ActualNativeWhitneyTwistEmbeddedFrontierTube (nativeWhitneyTwistEmbeddedFrontierTubeTarget_holds)
open ActualNativeWhitneyTwistFrontierCollar (nativeWhitneyTwistFrontierCollarTarget_holds)
open ActualNativeWhitneySpliceTerminalExtension (nativeWhitneySpliceTerminalExtensionFromPairTarget_holds)
open ActualIntegerFramingObstruction (diskTrivialization diskForward_continuous diskInclusion)
open ActualSmoothNormalTrivialization (basisCoordinate)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualOriginalDiskIsolation (compact_complexLens)

/-- Extend just the actual complex coefficient of the supplied frame. -/
private theorem ambient_frame
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    {D : ProtectedOriginalSignedBoundaryData S g R E i j}
    (C : CorrectedOriginalWhitneyData D)
    (w : ∀ z : complexLens, DiskNormalQuotient (correctedSpliceDisk C) z)
    (F : WhitneyContinuousNormalFrame C.coordinates w) :
    ∃ (O : Set ℂ) (H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)),
      complexLens ⊆ O ∧ H.source = O ×ˢ univ ∧
      (∀ z : ℂ, H (z,0) = (z,0)) ∧
      ∀ (z : complexLens) (a : ℂ), H ((z : ℂ),a) = ((z : ℂ),F.complexChange z a) := by
  let c := prescribedDiskCoordinate C.coordinates w
  have hOne : Continuous (fun z : complexLens => (z,(1 : ℂ))) :=
    continuous_id.prodMk continuous_const
  have hw : Continuous (fun z : complexLens =>
      (⟨z,w z⟩ : NormalTotal (correctedSpliceDisk C) complexLens)) :=
    (F.inverse_continuous.comp hOne).congr (fun z => by
      change (⟨z,F.fiber z 1⟩ : NormalTotal (correctedSpliceDisk C) complexLens) = ⟨z,w z⟩
      rw [F.first_exact])
  have hc : Continuous c := ((diskForward_continuous C.coordinates).comp hw).snd
  have hne (z : complexLens) : c z ≠ 0 := by
    intro h
    have hM := (F.change_mul z 1).trans ((mul_one _).trans h)
    exact one_ne_zero ((F.complexChange z).injective (hM.trans (map_zero (F.complexChange z)).symm))
  let _ : TietzeExtension ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨a,ha⟩ := (⟨c,hc⟩ : C(complexLens,ℂ)).exists_restrict_eq compact_complexLens.isClosed
  have ha' (z : complexLens) : a z = c z := DFunLike.congr_fun ha z
  let O : Set ℂ := {z | a z ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun a.continuous continuous_const
  have hSO : complexLens ⊆ O := by
    intro z hz
    change a z ≠ 0
    rw [ha' ⟨z,hz⟩]
    exact hne ⟨z,hz⟩
  let H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := fun p => (p.1,a p.1 * p.2)
      invFun := fun p => (p.1,p.2 / a p.1)
      source := O ×ˢ univ
      target := O ×ˢ univ
      map_source' := fun _ hp => ⟨hp.1,mem_univ _⟩
      map_target' := fun _ hp => ⟨hp.1,mem_univ _⟩
      left_inv' := fun p hp => Prod.ext rfl (mul_div_cancel_left₀ p.2 hp.1)
      right_inv' := by
        intro p hp
        change (p.1,a p.1 * (p.2 / a p.1)) = p
        rw [mul_comm (a p.1),div_mul_cancel₀ _ hp.1]
      open_source := hO.prod isOpen_univ
      open_target := hO.prod isOpen_univ
      continuousOn_toFun :=
        (continuous_fst.prodMk ((a.continuous.comp continuous_fst).mul continuous_snd)).continuousOn
      continuousOn_invFun :=
        continuous_fst.continuousOn.prodMk
          (continuous_snd.continuousOn.div (a.continuous.comp continuous_fst).continuousOn
            (fun _ hp => hp.1)) }
  refine ⟨O,H,hSO,rfl,?_,?_⟩
  · intro z
    exact Prod.ext rfl (mul_zero (a z))
  · intro z u
    exact Prod.ext rfl ((congrArg (fun k : ℂ => k * u) (ha' z)).trans (F.change_mul z u).symm)

theorem nativeWhitneyContinuousFrameFrontierTubeTarget_holds :
    nativeWhitneyContinuousFrameFrontierTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C w F
  let d := correctedSpliceDisk C
  let J := planeCoordinates ⁻¹' frontier lens
  obtain ⟨T⟩ := nativeWhitneyTwistCoordinateTubeTarget_holds X ι S g R E i j D C
  obtain ⟨U,V,hU,hJU,_hUc,_hd,_hreg,_hUclosed,hUemb,_hOld,hV,hJV,_hVint,hVsep⟩ :=
    nativeWhitneyTwistFrontierCollarTarget_holds X ι S g R E i j D C
  obtain ⟨W₀,ρ₀,hW₀,hJW₀,_hW₀c,hW₀U,hρ₀,_hρ₀T,hNative,hProtect,hInject,hEmbed,_hSep⟩ :=
    nativeWhitneyTwistEmbeddedFrontierTubeTarget_holds X ι S g R E i j D C T U V
      hU hJU hUemb hV hJV hVsep
  obtain ⟨O,H,hLensO,hSource,hH0,hExact⟩ := ambient_frame C w F
  let B₀ := closure W₀ ×ˢ closedBall (0 : ℂ) ρ₀
  let Q₀ := W₀ ×ˢ ball (0 : ℂ) ρ₀
  have hQ₀ : IsOpen Q₀ := hW₀.prod isOpen_ball
  have hQ₀B₀ : Q₀ ⊆ B₀ := fun _ h => ⟨subset_closure h.1,ball_subset_closedBall h.2⟩
  have hJcompact : IsCompact J := compact_coordinate_preimage
    (isCompact_lens.of_isClosed_subset isClosed_frontier isCompact_lens.isClosed.frontier_subset)
  have hJlens : J ⊆ complexLens := fun _ hz => isCompact_lens.isClosed.frontier_subset hz
  let G := H.source ∩ H ⁻¹' Q₀
  have hG : IsOpen G := H.continuousOn.isOpen_inter_preimage H.open_source hQ₀
  have hJ0 : J ×ˢ ({0} : Set ℂ) ⊆ G := by
    rintro ⟨z,a⟩ hz
    have ha : a = 0 := mem_singleton_iff.mp hz.2
    subst a
    refine ⟨?_,?_⟩
    · rw [hSource]
      exact ⟨hLensO (hJlens hz.1),mem_univ _⟩
    · change H (z,0) ∈ Q₀
      rw [hH0]
      exact ⟨hJW₀ hz.1,mem_ball_self hρ₀⟩
  obtain ⟨L,M,hL,hM,hJL,h0M,hLM⟩ := generalized_tube_lemma hJcompact
    (isCompact_singleton : IsCompact ({0} : Set ℂ)) hG hJ0
  obtain ⟨W,hW,hJW,hWL,hWc⟩ := exists_open_between_and_isCompact_closure hJcompact hL hJL
  obtain ⟨r,hr,hrM⟩ := Metric.mem_nhds_iff.mp (hM.mem_nhds (h0M (mem_singleton 0)))
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let B := closure W ×ˢ closedBall (0 : ℂ) ρ
  let Q := W ×ˢ ball (0 : ℂ) ρ
  have hQ : IsOpen Q := hW.prod isOpen_ball
  have hQB : Q ⊆ B := fun _ h => ⟨subset_closure h.1,ball_subset_closedBall h.2⟩
  have hBG : B ⊆ G := fun _ h =>
    hLM ⟨hWL h.1,hrM (closedBall_subset_ball (half_lt_self hr) h.2)⟩
  have hBS : B ⊆ H.source := fun _ h => (hBG h).1
  have hHB (p : ℂ × ℂ) (hp : p ∈ B) : H p ∈ B₀ := hQ₀B₀ (hBG hp).2
  have hWU : closure W ⊆ U := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ B := ⟨hz,mem_closedBall_self hρ.le⟩
    have hh := hHB (z,0) hp
    rw [hH0] at hh
    exact hW₀U hh.1
  have hNB : MapsTo H B (T.room ×ˢ ball 0 T.radius) := fun p hp => hNative (hHB p hp)
  have hPV : (T.map ∘ H) '' B ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact hProtect ⟨H p,hHB p hp,rfl⟩
  have hPI : InjOn (T.map ∘ H) B := by
    intro p hp q hq heq
    exact H.injOn (hBS hp) (hBS hq) (hInject (hHB p hp) (hHB q hq) heq)
  let inclusion : Q → H.source := fun p => ⟨p.val,hBS (hQB p.property)⟩
  have hInc : IsOpenEmbedding inclusion :=
    IsOpenEmbedding.of_comp inclusion H.open_source.isOpenEmbedding_subtypeVal
      hQ.isOpenEmbedding_subtypeVal
  let liftH : Q → Q₀ := fun p => ⟨H p.val,(hBG (hQB p.property)).2⟩
  have hLiftH : IsOpenEmbedding liftH :=
    IsOpenEmbedding.of_comp liftH hQ₀.isOpenEmbedding_subtypeVal
      (H.isOpenEmbedding_restrict.comp hInc)
  have hPEmb : IsOpenEmbedding (fun p : Q => T.map (H p.val)) := hEmbed.comp hLiftH
  have hZero (z : ℂ) (hz : z ∈ closure W) : T.map (H (z,0)) = d z := by
    have h := hNB (show (z,(0 : ℂ)) ∈ B from ⟨hz,mem_closedBall_self hρ.le⟩)
    rw [hH0] at h ⊢
    exact T.zero z h.1
  have hVertical (z : complexLens) (a : ℂ) :
      Submodule.Quotient.mk (mfderiv IPlane JFour (fun u : ℂ => T.map (H ((z : ℂ),u))) 0 a) =
        F.fiber z a := by
    let A := (F.complexChange z : ℂ →L[ℝ] ℂ)
    let f : ℂ → ℂ × ℂ := fun u => (z,A u)
    have hf0 : f 0 = ((z : ℂ),0) := Prod.ext rfl A.map_zero
    have hConst : HasMFDerivAt IPlane IPlane (fun _ : ℂ => (z : ℂ)) 0 0 :=
      hasMFDerivAt_const (z : ℂ) 0
    have hA : HasMFDerivAt IPlane IPlane (fun u : ℂ => A u) 0 A := A.hasFDerivAt.hasMFDerivAt
    have hf : HasMFDerivAt IPlane (IPlane.prod IPlane) f 0
        ((0 : ℂ →L[ℝ] ℂ).prod A) := hConst.prodMk hA
    have hT : MDifferentiableAt (IPlane.prod IPlane) JFour T.map (f 0) := by
      rw [hf0]
      exact (T.smooth.contMDiffAt ((T.room_open.prod isOpen_ball).mem_nhds
        ⟨T.lens_in_room z.property,mem_ball_self T.radius_pos⟩)).mdifferentiableAt (by simp)
    have hMap : (fun u : ℂ => T.map (H ((z : ℂ),u))) = T.map ∘ f :=
      funext (fun u => congrArg T.map (hExact z u))
    have hj : mfderiv IPlane JFour (fun u : ℂ => T.map (H ((z : ℂ),u))) 0 a =
        mfderiv (IPlane.prod IPlane) JFour T.map (z,0) (0,A a) := by
      rw [hMap,(hT.hasMFDerivAt.comp 0 hf).mfderiv,hf0]
      rfl
    apply (basisCoordinate (C.coordinates.basis (diskInclusion C.coordinates z))).injective
    change (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk
      (mfderiv IPlane JFour (fun u : ℂ => T.map (H ((z : ℂ),u))) 0 a)⟩).2 =
      (diskTrivialization C.coordinates ⟨z,F.fiber z a⟩).2
    calc
      _ = (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk
          (mfderiv (IPlane.prod IPlane) JFour T.map (z,0) (0,A a))⟩).2 :=
        congrArg (fun v => (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk v⟩).2) hj
      _ = A a := T.vertical_read z (A a)
      _ = _ := (F.change_read z a).symm
  exact ⟨{
    T := T
    H := H
    U := U
    V := V
    W := W
    radius := ρ
    exterior_open := hU
    protected_open := hV
    base_open := hW
    frontier_in_base := hJW
    compact_base := hWc
    base_inside := hWU
    radius_pos := hρ
    compact_closed_product := hWc.prod (isCompact_closedBall 0 ρ)
    closed_product_source := hBS
    inside_native := hNB
    closed_product_protected := hPV
    closed_product_injective := hPI
    open_product_embedding := hPEmb
    exterior_disjoint := hVsep.mono_left hPV
    zero_exact := hZero
    frame_parameter := hExact
    vertical_exact := hVertical }⟩

theorem nativeWhitneySpliceTerminalTubeTarget_holds :
    nativeWhitneySpliceTerminalTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C v hTerminal
  obtain ⟨_,_,_,_,_,w,_,hw,hNonzero,_,hFrontier,F,_,_,_⟩ := hTerminal
  obtain ⟨P⟩ := nativeWhitneyContinuousFrameFrontierTubeTarget_holds X ι S g R E i j D C w F
  refine ⟨w,F,P,hw,hNonzero,hFrontier,?_⟩
  intro p
  let z := frontierBase p
  have hv := (P.vertical_exact z 1).trans (F.first_exact z)
  exact (congrArg (fun n : DiskNormalQuotient (correctedSpliceDisk C) z =>
    (⟨z,n⟩ : NormalTotal (correctedSpliceDisk C) complexLens)) hv).trans (hFrontier p)

theorem nativeWhitneySpliceTerminalTubeFromPairTarget_holds :
    nativeWhitneySpliceTerminalTubeFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨D,C,hZero,hOne,hBlend,v,hOriginal,hTransport,hTerminal⟩ :=
    nativeWhitneySpliceTerminalExtensionFromPairTarget_holds
      X ι oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  exact ⟨D,C,hZero,hOne,hBlend,v,hOriginal,hTransport,hTerminal,
    nativeWhitneySpliceTerminalTubeTarget_holds X ι S g R E i j D C v hTerminal⟩

end Poincare4D.ActualNativeWhitneySpliceTerminalTube
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneyContinuousFrameFrontierTubeTarget_holds
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneySpliceTerminalTubeTarget_holds
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalTube.nativeWhitneySpliceTerminalTubeFromPairTarget_holds
