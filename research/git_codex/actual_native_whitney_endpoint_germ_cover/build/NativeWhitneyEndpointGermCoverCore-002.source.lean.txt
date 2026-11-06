import NativeWhitneyEndpointGermCoverLiteral
import NativeWhitneyAnchoredArcAxesCore
import NativeWhitneyLensSeamCoordinatesCore
import NativeWhitneyOriginalCornerColumnCore
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyEndpointGermCover
open WholeWhitneyCollar (Plane lens lensDiam lensUpper planeModel)
open PrescribedLocalCornerPatch (openSquare)
open CollarFillingInsertion (lens_frontier_iff)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualOpenEdgeWhitney (VFour)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyOriginalPairCollarJets (originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch nativeEdgeStrip)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyOriginalCornerColumn
  (originalNativeCornerColumn nativeWhitneyOriginalCornerColumnTarget_holds)
open ActualNativeWhitneyAnchoredArcAxes (nativeWhitneyOriginalAnchoredArcAxesTarget_holds)

private theorem strip_coordinate_derivative (side : Bool) (p : Plane) :
    MDifferentiableAt planeModel planeModel (nativeStripCoords side) p ∧
      Bijective (mfderiv planeModel planeModel (nativeStripCoords side) p) := by
  let a : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : Plane →L[ℝ] Plane := if side then b.prod (a-b) else (a-b).prod b
  have hL : nativeStripCoords side = L := by
    funext q
    cases side <;> rfl
  rw [hL]
  have hD : mfderiv planeModel planeModel L p = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  have hSmooth : ContMDiff planeModel planeModel ∞ L := L.contDiff.contMDiff
  refine ⟨hSmooth.mdifferentiableAt (by simp),?_⟩
  rw [hD]
  constructor
  · intro q r h
    cases side
    · change (q.1-q.2,q.2) = (r.1-r.2,r.2) at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (by linarith) h₂
    · change (q.2,q.1-q.2) = (r.2,r.1-r.2) at h
      have h₁ := congrArg Prod.snd h
      have h₂ := congrArg Prod.fst h
      exact Prod.ext (by linarith) h₂
  · intro q
    cases side
    · refine ⟨(q.1+q.2,q.2),?_⟩
      change (q.1+q.2-q.2,q.2) = q
      exact Prod.ext (add_sub_cancel_right _ _) rfl
    · refine ⟨(q.2+q.1,q.1),?_⟩
      change (q.1,q.2+q.1-q.1) = q
      exact Prod.ext rfl (add_sub_cancel_right _ _)

private theorem selected_edge_source_surjective (side : Bool) (z : Plane)
    (hs : ContDiff ℝ ∞ (seamEdgeChart side)) (hi : Involutive (seamEdgeChart side)) :
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart side
    Surjective (mfderiv planeModel IPlane F z) := by
  intro F
  let G : ℂ → Plane := seamEdgeChart side ∘ planeCoordinates
  have hF : ContMDiff planeModel IPlane ∞ F :=
    (planeCoordinates.symm.contDiff.comp hs).contMDiff
  have hG : ContMDiff IPlane planeModel ∞ G :=
    (hs.comp planeCoordinates.contDiff).contMDiff
  have hGF (x : Plane) : G (F x) = x := by
    change seamEdgeChart side (planeCoordinates (planeCoordinates.symm (seamEdgeChart side x))) = x
    rw [planeCoordinates.apply_symm_apply]
    exact hi x
  have hFG : F ∘ G = id := by
    funext w
    change planeCoordinates.symm (seamEdgeChart side (seamEdgeChart side (planeCoordinates w))) = w
    rw [hi (planeCoordinates w),planeCoordinates.symm_apply_apply]
  have hD := mfderiv_comp (F z) (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
  rw [hFG,mfderiv_id,hGF z] at hD
  intro w
  exact ⟨mfderiv IPlane planeModel G (F z) w,
    congrArg (fun D : ℂ →L[ℝ] ℂ => D w) hD.symm⟩

private theorem endpoint_time_bounds (rev : Bool) {η t : ℝ}
    (hη : 0 < η) (hηmax : η ≤ 1/8) (ht : t ∈ originalPureEndpointBranch rev η) :
    seamTime rev t ∈ Ico (0 : ℝ) (8*η) ∧ 0 < seamScale rev t ∧
    (seamTime rev t < η ∨
      ((t ∈ Ioo (η/2) (1-η/2)) ∧
        if rev then t ∈ Ioo (originalPureRightStart η) (1-η/2)
        else t ∈ Ioo (η/2) (originalPureLeftEnd η))) := by
  have ht0 : 0 ≤ t := ht.1.1
  have ht1 : t ≤ 1 := ht.1.2
  cases rev
  · have hp := ht.2
    change t < 4*η-(η/2)/8 at hp
    change (0 ≤ t ∧ t < 8*η) ∧ 0 < 1-t ∧
      (t < η ∨ ((η/2 < t ∧ t < 1-η/2) ∧ (η/2 < t ∧ t < originalPureLeftEnd η)))
    unfold originalPureLeftEnd
    refine ⟨⟨ht0,by linarith [hη]⟩,by linarith,?_⟩
    by_cases hn : t < η
    · exact Or.inl hn
    · exact Or.inr ⟨⟨by linarith [le_of_not_gt hn],by linarith⟩,
        ⟨by linarith [le_of_not_gt hn],hp⟩⟩
  · have hp := ht.2
    change 1-4*η+(η/2)/8 < t at hp
    change (0 ≤ 1-t ∧ 1-t < 8*η) ∧ 0 < 1-(1-t) ∧
      (1-t < η ∨ ((η/2 < t ∧ t < 1-η/2) ∧ (originalPureRightStart η < t ∧ t < 1-η/2)))
    unfold originalPureRightStart
    refine ⟨⟨by linarith,by linarith [hη]⟩,by linarith,?_⟩
    by_cases hn : 1-t < η
    · exact Or.inl hn
    · exact Or.inr ⟨⟨by linarith,by linarith [le_of_not_gt hn]⟩,
        ⟨hp,by linarith [le_of_not_gt hn]⟩⟩

private theorem native_corner_axis_coordinate (rev side : Bool) (t : ℝ) :
    nativeStripCoords side (seamToStrip rev (t,0)) =
      (if side then (0,seamTime rev t) else (seamTime rev t,0)) := by
  rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.1 t]
  cases side <;> simp [nativeStripCoords]

private theorem endpoint_corner_open_germ
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (β : ℂ → X) (A P : Plane → X) (K : Set Plane) (side : Bool) (η δ : ℝ)
    (hη : 0 < η) (hηmax : η ≤ 1/8) (hRadius : 8*η ≤ G.radius) (hδ : 0 < δ)
    (hβ : ContMDiff IPlane JFour ∞ β)
    (hFront : frontier lens ⊆ interior K)
    (hβA : EqOn (β ∘ planeCoordinates.symm) A (interior K))
    (hCorner : EqOn A ((originalPairCornerMap S g Γ Δ rev G.chart) ∘ (seamCornerHomeo rev).symm)
      (nativeCornerPatch rev η))
    (hEdge : EqOn A (P ∘ seamEdgeChart side) (nativeEdgePatch side η δ))
    (hPure : EqOn P (nativeCornerEdgeRead (originalPairCornerMap S g Γ Δ rev G.chart) rev side)
      (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
        else edgeBand (η/2) (originalPureLeftEnd η) δ)) :
    EndpointCornerDiskGerm G β side η := by
  unfold EndpointCornerDiskGerm
  intro J F H M q
  obtain ⟨hSeam,_⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds
  obtain ⟨hSEdge,hIEdge,hAxisEdge⟩ := hSeam side
  let hsAll := nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev
  obtain ⟨hRoomOpen,_,_,hRoomRead,_⟩ := hsAll.2.2.2 side G.radius G.radius_small
  have hF : ContMDiff planeModel IPlane ∞ F :=
    (planeCoordinates.symm.contDiff.comp hSEdge).contMDiff
  have hQ (t : ℝ) : M (t,0) = q t := native_corner_axis_coordinate rev side t
  have hTimeQ : Continuous q := by
    have ht : Continuous (seamTime rev) := by
      cases rev
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    cases side
    · exact ht.prodMk continuous_const
    · exact continuous_const.prodMk ht
  have hQSquare (t : ℝ) (ht : t ∈ J) :
      q t ∈ ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius := by
    have hτ := (endpoint_time_bounds rev hη hηmax ht).1
    have htBall : seamTime rev t ∈ ball (0 : ℝ) G.radius := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hτ.1]
      exact hτ.2.trans_le hRadius
    have hZero := mem_ball_self (x:=(0 : ℝ)) G.radius_pos
    cases side
    · exact ⟨htBall,hZero⟩
    · exact ⟨hZero,htBall⟩
  have hRoomAt (t : ℝ) (ht : t ∈ J) : (t,0) ∈ seamRoom rev side G.radius := by
    refine ⟨(endpoint_time_bounds rev hη hηmax ht).2.1,?_⟩
    change M (t,0) ∈ _
    rw [hQ]
    exact hQSquare t ht
  have hOpenK : IsOpen (seamEdgeChart side ⁻¹' interior K) :=
    isOpen_interior.preimage hSEdge.continuous
  have hKAt (t : ℝ) (ht : t ∈ J) : (t,0) ∈ seamEdgeChart side ⁻¹' interior K := by
    change seamEdgeChart side (t,0) ∈ interior K
    apply hFront
    let a : unitInterval := ⟨t,ht.1⟩
    change seamEdgeChart side (t,0) ∈ frontier lens
    rw [hAxisEdge t]
    cases side
    · exact (lens_frontier_iff (lensDiam a)).mpr (Or.inl rfl)
    · exact (lens_frontier_iff (lensUpper a)).mpr (Or.inr rfl)
  have hGerm (t : ℝ) (ht : t ∈ J) : (β ∘ F) =ᶠ[𝓝 (t,0)] H ∘ M := by
    rcases (endpoint_time_bounds rev hη hηmax ht).2.2 with hNear | ⟨hBand,hPureTime⟩
    · have hτ := (endpoint_time_bounds rev hη hηmax ht).1
      have hSq : q t ∈ openSquare (η/2) := by
        cases side
        · change seamTime rev t ∈ Ioo (-2*(η/2)) (2*(η/2)) ∧
            (0 : ℝ) ∈ Ioo (-2*(η/2)) (2*(η/2))
          exact ⟨⟨by linarith [hτ.1],by linarith⟩,⟨by linarith,by linarith⟩⟩
        · change (0 : ℝ) ∈ Ioo (-2*(η/2)) (2*(η/2)) ∧
            seamTime rev t ∈ Ioo (-2*(η/2)) (2*(η/2))
          exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hτ.1],by linarith⟩⟩
      have hPoint := hRoomRead (t,0) (hRoomAt t ht)
      change (seamCornerHomeo rev).symm (seamEdgeChart side (t,0)) = M (t,0) at hPoint
      rw [hQ] at hPoint
      have hPatch : seamEdgeChart side (t,0) ∈ nativeCornerPatch rev η := by
        refine ⟨q t,hSq,?_⟩
        rw [←hPoint,Homeomorph.apply_symm_apply]
      have hPatchOpen : IsOpen (nativeCornerPatch rev η) :=
        (seamCornerHomeo rev).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
      have hOpen : IsOpen (seamEdgeChart side ⁻¹' nativeCornerPatch rev η) :=
        hPatchOpen.preimage hSEdge.continuous
      filter_upwards [hOpenK.mem_nhds (hKAt t ht),hOpen.mem_nhds hPatch,
        hRoomOpen.mem_nhds (hRoomAt t ht)] with w hwK hwP hwR
      exact (hβA hwK).trans ((hCorner hwP).trans (congrArg H (hRoomRead w hwR)))
    · have hEdgeOpen : IsOpen (nativeEdgeStrip η δ) := isOpen_Ioo.prod isOpen_Ioo
      have hzEdge : (t,0) ∈ nativeEdgeStrip η δ := ⟨hBand,neg_lt_zero.mpr hδ,hδ⟩
      have hPureOpen : IsOpen (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
          else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
        cases rev <;> exact isOpen_Ioo.prod isOpen_Ioo
      have hzPure : (t,0) ∈ (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
          else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
        cases rev <;> exact ⟨hPureTime,neg_lt_zero.mpr hδ,hδ⟩
      filter_upwards [hOpenK.mem_nhds (hKAt t ht),hEdgeOpen.mem_nhds hzEdge,
        hPureOpen.mem_nhds hzPure,hRoomOpen.mem_nhds (hRoomAt t ht)] with w hwK hwE hwP hwR
      have hA : A (seamEdgeChart side w) = P w :=
        (hEdge ⟨w,hwE,rfl⟩).trans (congrArg P (hIEdge w))
      exact (hβA hwK).trans (hA.trans ((hPure hwP).trans (congrArg H (hRoomRead w hwR))))
  have hBase (t : ℝ) (ht : t ∈ J) : β (F (t,0)) = H (q t) :=
    (hGerm t ht).eq_of_nhds.trans (congrArg H (hQ t))
  have hOld := nativeWhitneyOriginalCornerColumnTarget_holds X S g R Γ Δ rev G
  have hLift : ContinuousOn (fun t : ℝ => (⟨H (q t),originalNativeCornerColumn G (q t)⟩ :
      TangentBundle JFour X)) J := hOld.1.comp hTimeQ.continuousOn (fun {_} ht => hQSquare _ ht)
  refine ⟨hLift.congr ?_,?_⟩
  · intro t ht
    exact congrArg (fun x : X => (⟨x,originalNativeCornerColumn G (q t)⟩ : TangentBundle JFour X))
      (hBase t ht)
  · intro t ht z p B v
    have hτ := (endpoint_time_bounds rev hη hηmax ht).1
    have hScale := (endpoint_time_bounds rev hη hηmax ht).2.1
    have hp : p ∈ ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius := hQSquare t ht
    have hMp : M z = p := hQ t
    have hPhysical : (seamCornerHomeo rev).symm (seamEdgeChart side z) = p :=
      (hRoomRead z (hRoomAt t ht)).trans hMp
    have hτBall : seamTime rev t ∈ ball (0 : ℝ) G.radius := by
      cases side
      · exact hp.1
      · exact hp.2
    have hTime : seamTime rev (seamTime rev t) = t := by cases rev <;> simp [seamTime]
    have hAxis : H p = (if side then g (Δ t) else S (Γ t)) := by
      cases side
      · exact (G.edges _ hτBall).1.trans (congrArg (S ∘ Γ) hTime)
      · exact (G.edges _ hτBall).2.trans (congrArg (g ∘ Δ) hTime)
    obtain ⟨E,hESrc,_,hE,_⟩ := hsAll.1
    have hz : z ∈ E.source := by rw [hESrc]; exact hScale
    let E' := (E.isLocalDiffeomorphAt planeModel planeModel ∞ hz).mfderivToContinuousLinearEquiv
      (by simp)
    have hSeamD : MDifferentiableAt planeModel planeModel (seamToStrip rev) z := by
      rw [←hE]
      exact E.mdifferentiableAt (by simp) hz
    have hSeamBij : Bijective (mfderiv planeModel planeModel (seamToStrip rev) z) := by
      rw [←hE]
      exact E'.bijective
    obtain ⟨hStripD,hStripBij⟩ := strip_coordinate_derivative side (seamToStrip rev z)
    have hMD : MDifferentiableAt planeModel planeModel M z := hStripD.comp z hSeamD
    have hMBij : Bijective (mfderiv planeModel planeModel M z) := by
      change Bijective (mfderiv planeModel planeModel (nativeStripCoords side ∘ seamToStrip rev) z)
      rw [mfderiv_comp z hStripD hSeamD]
      exact hStripBij.comp hSeamBij
    have hFsurj : Surjective (mfderiv planeModel IPlane F z) :=
      selected_edge_source_surjective side z hSEdge hIEdge
    have hHAt := (G.smooth.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt
      (by simp)
    have hHAt' : MDifferentiableAt planeModel JFour H (M z) := by rw [hMp]; exact hHAt
    have hD : mfderiv planeModel JFour (β ∘ F) z =
        (mfderiv planeModel JFour H p).comp (mfderiv planeModel planeModel M z) := by
      have hSame : mfderiv planeModel JFour (β ∘ F) z = mfderiv planeModel JFour (H ∘ M) z :=
        (hGerm t ht).mfderiv_eq
      have hChain := mfderiv_comp z hHAt' hMD
      rw [hMp] at hChain
      exact hSame.trans hChain
    have hβD : mfderiv planeModel JFour (β ∘ F) z =
        (mfderiv IPlane JFour β (F z)).comp (mfderiv planeModel IPlane F z) :=
      mfderiv_comp z (hβ.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
    have hBComp : (mfderiv planeModel JFour (β ∘ F) z).range = B := by
      rw [hβD]
      apply SetLike.coe_injective
      change Set.range ((mfderiv IPlane JFour β (F z)).comp (mfderiv planeModel IPlane F z)) =
        Set.range (mfderiv IPlane JFour β (F z))
      exact hFsurj.range_comp _
    have hHComp : (mfderiv planeModel JFour (β ∘ F) z).range =
        (mfderiv planeModel JFour H p).range := by
      rw [hD]
      apply SetLike.coe_injective
      change Set.range ((mfderiv planeModel JFour H p).comp (mfderiv planeModel planeModel M z)) =
        Set.range (mfderiv planeModel JFour H p)
      exact hMBij.surjective.range_comp _
    have hRange : B = (mfderiv planeModel JFour H p).range := hBComp.symm.trans hHComp
    have hCol := (hOld.2 p hp).2.2
    refine ⟨hτ,hScale,hp,hMp,hPhysical,hGerm t ht,hBase t ht,hAxis,hMBij,hFsurj,hD,hRange,?_⟩
    intro hz
    have hMem : v ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hz
    have hMem' : v ∈ (mfderiv planeModel JFour H p).range := hRange ▸ hMem
    exact hCol ((Submodule.Quotient.mk_eq_zero _).mpr hMem')

theorem nativeWhitneySelectedEndpointGermCoverTarget_holds :
    nativeWhitneySelectedEndpointGermCoverTarget := by
  intro X _ _ _ _ S g R Γ Δ G₀ G₁ β A P K side η δ Φ sheet γ ν
    hη hηmax hRadius₀ hRadius₁ hδ hβ _hK hFront hβA H₀ H₁ hC₀ hC₁ hEdge hJet
  exact ⟨endpoint_corner_open_germ G₀ β A P K side η δ hη hηmax hRadius₀ hδ
    hβ hFront hβA hC₀ hEdge hJet.left_pure,
    endpoint_corner_open_germ G₁ β A P K side η δ hη hηmax hRadius₁ hδ
    hβ hFront hβA hC₁ hEdge hJet.right_pure⟩

/-- All four full pure endpoint germs are on the same original anchored clean disk. -/
theorem nativeWhitneyOriginalEndpointGermCoverTarget_holds :
    nativeWhitneyOriginalEndpointGermCoverTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,V,hOriginal⟩ :=
    nativeWhitneyOriginalAnchoredArcAxesTarget_holds X ι S g R E i j
      hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hGeometry⟩ := hOriginal
  obtain ⟨hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,
    hFilling⟩ := hBands
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ := hFilling
  obtain ⟨d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,hKW,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,
    hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere,hLeftS,hRightS,hLeftD,hRightD,hAxes₀,hAxes₁⟩ := hDouble
  obtain ⟨hEndS₀,hEndS₁⟩ := nativeWhitneySelectedEndpointGermCoverTarget_holds
    X S g R Γ Δ G₀ G₁ β H P K false η δ ΦS (range S) (eS ∘ Γ) νS
      hη hηsmall hη₀ hη₁ hδ hβS hK hKF hβH hC₀ hC₁ hHP hJetS
  obtain ⟨hEndD₀,hEndD₁⟩ := nativeWhitneySelectedEndpointGermCoverTarget_holds
    X S g R Γ Δ G₀ G₁ β H Q K true η δ ΦD (g '' closedBall (0 : ℂ) R) Δ νD
      hη hηsmall hη₀ hη₁ hδ hβS hK hKF hβH hC₀ hC₁ hHQ hJetD
  exact ⟨Γ,Δ,e,G₀,G₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hδ,hδη,hl,hu,hI,heSrc,heTgt,
    hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,
    d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,K,β,hK,hKF,hKW,hβValues,
    hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,
    hβRead,hPacket,J,hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere,
    hLeftS,hRightS,hLeftD,hRightD,hAxes₀,hAxes₁,hEndS₀,hEndS₁,hEndD₀,hEndD₁⟩


end Poincare4D.ActualNativeWhitneyEndpointGermCover
#print axioms Poincare4D.ActualNativeWhitneyEndpointGermCover.nativeWhitneySelectedEndpointGermCoverTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyEndpointGermCover.nativeWhitneyOriginalEndpointGermCoverTarget_holds
