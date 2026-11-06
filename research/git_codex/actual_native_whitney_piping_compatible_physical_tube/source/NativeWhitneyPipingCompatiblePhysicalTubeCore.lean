import NativeWhitneyPipingCompatiblePhysicalTubeLiteral
import PipingEndpointSignNormalizationCore
import PipingCompatibleAxisChartCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualNativeWhitneyPipingTransitionBlocks
  (PipingNormal pipingToArcCoordinates arcToPipingCoordinates)
open ActualPipingEndpointSignNormalization
open ActualPipingCompatibleAxisChart (pipingCompatibleAxisChartTarget_holds)

private theorem physicalEndpointAgreement
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞)
    (G U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
    (V : Set ArcParameters) (hV : V ⊆ G.source ∩ U.source)
    (hGT : G.target ⊆ T.source)
    (hG : EqOn G U V) (hGi : EqOn G.symm U.symm (U '' V))
    (hU : ∀ z, U z = T.symm (E (arcToPipingCoordinates z)))
    (hUi : ∀ z, U.symm z = pipingToArcCoordinates (E.symm (T z)))
    (hUs : U.source = {z | arcToPipingCoordinates z ∈ E.source ∧
      E (arcToPipingCoordinates z) ∈ T.target}) :
    MapsTo arcToPipingCoordinates V E.source ∧
    EqOn (G.trans T) (E ∘ arcToPipingCoordinates) V ∧
    EqOn (G.trans T).symm (pipingToArcCoordinates ∘ E.symm) ((G.trans T) '' V) := by
  have hE (z : ArcParameters) (hz : z ∈ V) :
      arcToPipingCoordinates z ∈ E.source ∧ E (arcToPipingCoordinates z) ∈ T.target := by
    have h := (hV hz).2
    rw [hUs] at h
    exact h
  refine ⟨fun z hz => (hE z hz).1, ?_, ?_⟩
  · intro z hz
    change T (G z) = E (arcToPipingCoordinates z)
    rw [hG hz, hU]
    exact T.right_inv (hE z hz).2
  · rintro x ⟨z,hz,rfl⟩
    change G.symm (T.symm (T (G z))) = pipingToArcCoordinates (E.symm (T (G z)))
    have hBack : T.symm (T (G z)) = G z := T.left_inv (hGT (G.map_source (hV hz).1))
    rw [hBack, hG hz, hGi ⟨z,hz,rfl⟩, hUi]

theorem nativeWhitneyPipingCompatiblePhysicalTubeTarget_holds :
    nativeWhitneyPipingCompatiblePhysicalTubeTarget := by
  intro X _ _ _ _ β g γ R Q T r hQ hTube ε₀ ε₁ E₀ E₁ hε₀ hε₁
    hE₀ hE₁ hAxis₀ hAxis₁
  dsimp only
  intro hCap₀ hCap₁ hDisk₀
  obtain ⟨flip,E₁',U₀,_U₁,U₁',δ₀,_δ₁,δ₁',a₀,_a₁,a₁',B₀,_B₁,B₁',
    hE₁'s,hE₁'t,hReflection,hInverseReflection,hCapSlice,_hAxis₁',hCap₁',hDisk,
    hTransition₀,_hTransition₁,hTransition₁',_hFlip,_hNormalSign,hDet⟩ :=
    nativePipingEndpointSignNormalizationTarget_holds X β g γ R Q T r hTube
      ε₀ ε₁ E₀ E₁ hε₀ hε₁ hE₀ hE₁ hAxis₀ hAxis₁ hCap₀ hCap₁ hDisk₀
  obtain ⟨hU₀,hUi₀,hUs₀,hδ₀,hδ₀ε,hRect₀,hUAxis₀,hSmooth₀,_hJoint₀,hBlock₀⟩ :=
    hTransition₀
  obtain ⟨hU₁',hUi₁',hUs₁',hδ₁',hδ₁'ε,hRect₁',hUAxis₁',hSmooth₁',_hJoint₁',hBlock₁'⟩ :=
    hTransition₁'
  obtain ⟨hr,_hTAxis,hTGerm,hTClosed,_hTEmbed,hTClear,hTInterior⟩ := hTube
  let W : Set ArcParameters := T.source ∩ T ⁻¹' Qᶜ
  have hW : IsOpen W :=
    T.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage T.open_source
      hQ.isClosed.isOpen_compl
  have hWAxis (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t,(0 : PipingNormal)) ∈ W := by
    let q : ClosedArcTubeDomain r := ⟨⟨t,ht⟩,⟨0,mem_closedBall_self hr.le⟩⟩
    exact ⟨hTClosed q,hTClear q⟩
  obtain ⟨G,ρ,η,hρ,hη,hηρ,hηδ₀,hηδ₁',hGTarget,hGAxis,hGClosed,_hGEmbed,
    hLow,hHigh,hG₀,hG₁',hGi₀,hGi₁'⟩ :=
    pipingCompatibleAxisChartTarget_holds U₀ U₁' δ₀ δ₁' a₀ a₁' B₀ B₁'
      hδ₀ hδ₁' hRect₀ hRect₁' hUAxis₀ hUAxis₁' hSmooth₀ hSmooth₁'
      hBlock₀ hBlock₁' hDet W hW hWAxis
  let F := G.trans T
  have hGT : G.target ⊆ T.source := fun _ hz => (hGTarget hz).1
  have hFS : F.source = G.source := by
    ext z
    change (z ∈ G.source ∧ G z ∈ T.source) ↔ z ∈ G.source
    exact ⟨And.left,fun hz => ⟨hz,hGT (G.map_source hz)⟩⟩
  have hFT : F.target ⊆ T.target ∩ Qᶜ := by
    intro x hx
    change x ∈ T.target ∧ T.symm x ∈ G.target at hx
    have hClear : T (T.symm x) ∈ Qᶜ := (hGTarget hx.2).2
    exact ⟨hx.1,T.right_inv hx.1 ▸ hClear⟩
  have hFGerm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun s : ℝ => F (s,0)) =ᶠ[𝓝 t] fun s => β (γ s) := by
    filter_upwards [hTGerm t ht] with s hs
    change T (G (s,0)) = β (γ s)
    rw [hGAxis]
    exact hs
  have hFAxis (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (t,0) = β (γ t) :=
    (hFGerm t ht).self_of_nhds
  have hFClosed (q : ClosedArcTubeDomain ρ) : (q.1.val,q.2.val) ∈ F.source := by
    rw [hFS]
    exact hGClosed q
  have hFEmbed : IsClosedEmbedding (fun q : ClosedArcTubeDomain ρ => F (q.1.val,q.2.val)) := by
    have hc : Continuous (fun q : ClosedArcTubeDomain ρ => F (q.1.val,q.2.val)) :=
      F.toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop) hFClosed
    apply hc.isClosedEmbedding
    intro a b hab
    have he := F.toPartialEquiv.injOn (hFClosed a) (hFClosed b) hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hFRead : nativeWholeArcTubeRead (β ∘ γ) Q F ρ := by
    refine ⟨hρ,hFAxis,hFGerm,hFClosed,hFEmbed,?_,?_⟩
    · intro q
      exact (hFT (F.map_source (hFClosed q))).2
    · intro z hz
      change JFour.IsInteriorPoint (T (G z))
      change z ∈ G.source ∧ G z ∈ T.source at hz
      exact hTInterior (G z) hz.2
  have hFiGerm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun s : ℝ => F.symm (β (γ s))) =ᶠ[𝓝 t] fun s => (s,0) := by
    let A : ℝ → ArcParameters := fun s => (s,0)
    have hA : Continuous A := continuous_id.prodMk continuous_const
    have hMem : A t ∈ F.source :=
      hFClosed (⟨⟨t,ht⟩,⟨0,mem_closedBall_self hρ.le⟩⟩ : ClosedArcTubeDomain ρ)
    filter_upwards [hFGerm t ht,(F.open_source.preimage hA).mem_nhds hMem] with s hs hsMem
    change A s ∈ F.source at hsMem
    exact (congrArg F.symm hs).symm.trans (F.left_inv hsMem)
  obtain ⟨hMap₀,hForward₀,hBackward₀⟩ :=
    physicalEndpointAgreement T G U₀ E₀ _ hLow hGT hG₀ hGi₀ hU₀ hUi₀ hUs₀
  obtain ⟨hMap₁,hForward₁,hBackward₁⟩ :=
    physicalEndpointAgreement T G U₁' E₁' _ hHigh hGT hG₁' hGi₁' hU₁' hUi₁' hUs₁'
  let low : Set ArcParameters := ball 0 η ×ˢ ball (0 : PipingNormal) η
  let high : Set ArcParameters := ball 1 η ×ˢ ball (0 : PipingNormal) η
  have hFLow : low ⊆ F.source := by
    rw [hFS]
    exact fun _ hz => (hLow hz).1
  have hFHigh : high ⊆ F.source := by
    rw [hFS]
    exact fun _ hz => (hHigh hz).1
  have hFCap₀ (z : ArcParameters) (hz : z ∈ low) :
      F z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 0 ∧ z.2 2 = 0 := by
    rw [hForward₀ hz]
    exact hCap₀.1 _ (hMap₀ hz)
  have hFCap₁ (z : ArcParameters) (hz : z ∈ high) :
      F z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 1 ∧ z.2 2 = 0 := by
    rw [hForward₁ hz]
    exact hCap₁'.1 _ (hMap₁ hz)
  have hFDisk (z : ArcParameters) (hz : z ∈ low) :
      F z ∈ β '' ActualWholeWhitneyBoundarySection.complexLens ↔ z.2 0 = 0 ∧ z.2 1 = 0 := by
    rw [hForward₀ hz]
    change E₀ (arcToPipingCoordinates z) ∈ β '' ActualWholeWhitneyBoundarySection.complexLens ↔ _
    rw [hDisk.1 _ (hMap₀ hz)]
    change (⟨z.2 0,z.2 1⟩ : ℂ) = 0 ↔ z.2 0 = 0 ∧ z.2 1 = 0
    exact ⟨fun h => ⟨congrArg Complex.re h,congrArg Complex.im h⟩,
      fun h => Complex.ext h.1 h.2⟩
  refine ⟨flip,E₁',G,F,ρ,η,hE₁'s,hE₁'t,hReflection,hInverseReflection,hCapSlice,
    hη,hηρ,hηδ₀.trans hδ₀ε,hηδ₁'.trans hδ₁'ε,rfl,hGTarget,hFS,hFT,hFRead,
    fun t ht => (hFiGerm t ht).self_of_nhds,hFiGerm,hFLow,hFHigh,hMap₀,hMap₁,
    hForward₀,hForward₁,hBackward₀,hBackward₁,hFCap₀,hFCap₁,hFDisk,?_,?_,?_⟩
  · rintro x ⟨z,hz,rfl⟩
    have hBack : F.symm (F z) = z := F.left_inv (hFLow hz)
    rw [hBack]
    exact hFCap₀ z hz
  · rintro x ⟨z,hz,rfl⟩
    have hBack : F.symm (F z) = z := F.left_inv (hFHigh hz)
    rw [hBack]
    exact hFCap₁ z hz
  · rintro x ⟨z,hz,rfl⟩
    have hBack : F.symm (F z) = z := F.left_inv (hFLow hz)
    rw [hBack]
    exact hFDisk z hz

end Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube

#print axioms Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube.nativeWhitneyPipingCompatiblePhysicalTubeTarget_holds
