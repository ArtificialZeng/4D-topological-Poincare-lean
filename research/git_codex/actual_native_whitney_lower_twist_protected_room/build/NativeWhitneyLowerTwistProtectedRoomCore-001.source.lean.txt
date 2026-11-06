import NativeWhitneyLowerTwistProtectedCollarCore
import NativeWhitneyLowerTwistIsolationCore
import NativeWhitneyLowerTwistChartCore
import NativeWhitneySelectedCollarCleanCore
import NativeWhitneySelectedEdgeGermCore
import NativeWhitneyEdgeNormalColumnsCore
import NativeWhitneyPureCornerDiskGermCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper nativeWhitneyOriginalPairEdgeJetTarget_holds)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneySelectedCollarClean (nativeWhitneySelectedCollarCleanTarget_holds)
open ActualNativeWhitneySelectedEdgeGerm (nativeWhitneySelectedEdgeGermTarget_holds)
open ActualNativeWhitneyEdgeNormalColumns (nativeWhitneyEdgeNormalColumnsTarget_holds)
open ActualOpenEdgeWhitney (VFour)
open WholeWhitneyCollar (Plane lens planeModel sourceCornerHomeoZero sourceCornerHomeoOne)
open ActualNativeWhitneyMiddleEdgeRooms (nativeWhitneyMiddleEdgeRoomsTarget_holds)
open ActualNativeWhitneyMiddleArcData (nativeWhitneyMiddleArcDataTarget_holds)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneyCompleteEdgeStrip
open ActualNativeWhitneyCollarPaste
open ActualNativeWhitneyOriginalPairCollar
  (originalPairSmallSquare_subset originalPairCornerMap
    originalPairEdgeBand_subset)

open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)
open ActualNativeWhitneyPureCornerDiskGerm (nativeWhitneySelectedPureCornerDiskGermTarget_holds)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyLowerTwistChart (nativeWhitneyLowerTwistChartTarget_holds)
open ActualNativeWhitneyLowerTwistIsolation (nativeWhitneyOriginalLowerTwistIsolationTarget_holds)

/-- The two exact native columns exclude the quarter turn from the entire
sheet line in the normal quotient of the chosen, protected clean disk. -/
private theorem clean_original_edge_classes
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (H H₀ H₁ P : Plane → X) (O : Set Plane)
    (side : Bool) (η δ ρ l u : ℝ) (W : Set ℂ) (U sheet : Set X)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (d : ℂ → X) (γ ν : ℝ → ℂ) (A : ℝ → X)
    (hβ : ContMDiff IPlane JFour ∞ β)
    (hO : IsOpen O) (hFront : frontier lens ⊆ O)
    (hβH : EqOn (β ∘ ActualCollarImmersionBridge.planeCoordinates.symm) H O)
    (hη : 0 < η) (hδ : 0 < δ)
    (hMiddle : Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u)
    (hHP : EqOn H (P ∘ seamEdgeChart side) (nativeEdgePatch side η δ))
    (hJet : OriginalPairEdgeJetRead Φ sheet side H₀ H₁ P γ ν η δ)
    (hChart : nativeMiddleArcChartProperty Φ W U sheet ρ l u d γ A)
    (hP : EdgeRegularOn P A (η/2) (1-η/2) δ)
    (hRank : ∀ t ∈ Ioo (originalJetLower η) (originalJetUpper η),
      Injective (mfderiv IPlane JFour d (γ t))) :
    CleanOriginalEdgeClasses β P side η Φ sheet d γ ν := by
  have hOuter : Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo (η/2) (1-η/2) := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower
      linarith
    · unfold originalJetUpper
      linarith
  intro t ht z F
  dsimp only
  let B : Submodule ℝ VFour := (mfderiv IPlane JFour β (F z)).range
  let D : Plane →L[ℝ] VFour := mfderiv planeModel JFour P z
  let L : Submodule ℝ VFour := (mfderiv IPlane JFour d (γ t)).range
  let N : VFour →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv JFour TubeModel Φ.symm (β (F z)))
  let v : VFour := mfderiv TubeModel JFour Φ (γ t,0) (0,Complex.I * ν t)
  obtain ⟨hGerm,hPoint,hTgt,hSheet,hRange,hRead,hJetβ⟩ :=
    nativeWhitneySelectedEdgeGermTarget_holds X β H H₀ H₁ P O side η δ Φ sheet γ ν
      hβ hO hFront hβH hη hδ hHP hJet t ht
  obtain ⟨hAxis,hIn,hInter,hDim,hNv,_hNonzero⟩ :=
    nativeWhitneyEdgeNormalColumnsTarget_holds X Φ W U sheet ρ l u d γ A P ν
      (η/2) (1-η/2) (originalJetLower η) (originalJetUpper η) δ hδ hOuter hMiddle hChart hP
      (fun p hp => (hJet.target_and_sheet p hp).1) hRank
      (fun t _ => hJet.normal_ne_zero t) hJet.axis_and_jet t ht
  have hDPoint : P z = d (γ t) :=
    (hP.axis t (hOuter ht)).trans (hChart.2.2.2.2.2.2.2.2 t (hMiddle ht)).2.2.2.1.symm
  have hBase : β (F z) = d (γ t) := hPoint.trans hDPoint
  have hN : N = (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (mfderiv JFour TubeModel Φ.symm (P z)) := by
    exact congrArg (fun x : X => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (mfderiv JFour TubeModel Φ.symm x) : X → VFour →L[ℝ] ℂ)
      (show β (F z) = P z from hPoint)
  rw [←hN] at hAxis hIn hNv
  have hKer : N.ker = L := by
    ext w
    change (mfderiv JFour TubeModel Φ.symm (β (F z)) w).2 = 0 ↔ w ∈ L
    rw [hBase]
    exact ((hChart.2.2.2.2.2.2.2.2 t (hMiddle ht)).2.2.2.2).2.2.2.2.2 w
  have hBD : B = D.range := hRange
  have hInter' : B ⊓ L = ℝ ∙ (D (1,0)) := by rw [hBD]; exact hInter
  have hDim' : Module.finrank ℝ (L.map B.mkQ) = 1 := by rw [hBD]; exact hDim
  refine ⟨hGerm,hPoint,hBase,hTgt,hSheet,hRange,hRead,hJetβ,hKer,hAxis,hIn,hInter',hDim',hNv,?_⟩
  change B.mkQ v ∉ L.map B.mkQ
  intro hv
  obtain ⟨w,hw,hwv⟩ := Submodule.mem_map.mp hv
  have hwN : N w = 0 := by
    change w ∈ N.ker
    rwa [hKer]
  have hSubZero : B.mkQ (v-w) = 0 := by rw [map_sub,hwv,sub_self]
  have hSub : v-w ∈ D.range := by
    rw [←hBD]
    exact (Submodule.Quotient.mk_eq_zero B).mp hSubZero
  obtain ⟨q,hq⟩ := hSub
  have hDq : N (D q) = q.2 • ν t := by
    let A' : Plane →L[ℝ] ℂ := N.comp D
    change A' q = q.2 • ν t
    have hA : A' (1,0) = 0 := hAxis
    have hB : A' (0,1) = ν t := hIn
    have hqCoord : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hqCoord]
    simp only [map_add,map_smul,hA,hB,smul_zero,zero_add]
  have hNq := congrArg N hq
  change N (D q) = N (v-w) at hNq
  rw [map_sub,hwN,sub_zero] at hNq
  have hEq : Complex.I * ν t = (q.2 : ℂ) * ν t := by
    simpa only [Complex.real_smul] using hNv.symm.trans (hNq.symm.trans hDq)
  have hIm := congrArg Complex.im (mul_right_cancel₀ (hJet.normal_ne_zero t) hEq)
  exact one_ne_zero (by simpa only [Complex.I_im,Complex.ofReal_im] using hIm)

/-- The protected anchored collar supplies the same clean disk and its native
lower twist chart, retaining the original tubes and their whole-sheet separation. -/
theorem nativeWhitneyProtectedAnchoredPairDiskTarget_holds :
    nativeWhitneyProtectedAnchoredPairDiskTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,V,hOriginal⟩ :=
    nativeWhitneyProtectedAnchoredPairCollarTarget_holds X ι S g R E i j
      hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,hGeometry⟩ :=
    hOriginal
  obtain ⟨hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,hWholeSheet⟩ :=
    hBands
  let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
  let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ :=
    nativeWhitneySelectedCollarCleanTarget_holds X ι S g R E i j Γ Δ e G₀.chart G₁.chart η H V
      hΓ0 hΓ1 hΔ0 hΔ1 he hNull hHalves hη hηsmall hVOpen hVFront hVCompact
      hHS hHR hHClosed hHEmbed hHRead hC₀ hC₁
  obtain ⟨d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,hKW,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,hJEnds,hJI,hJFix⟩ :=
    hDouble
  have hMiddle : Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower
      linarith
    · unfold originalJetUpper
      linarith
  have hSphere (t : ℝ) (ht : t ∈ Ioo (originalJetLower η) (originalJetUpper η)) :
      Injective (mfderiv IPlane JFour (S ∘ eS.symm) (eS (Γ t))) ∧
      (mfderiv IPlane JFour (S ∘ eS.symm) (eS (Γ t))).range =
        (mfderiv SphereModel JFour S (Γ t)).range := by
    have hz : Γ t ∈ eS.source := by
      rw [heSrc]
      intro heq
      have ht0 : t = 0 := hΓinj (mem_singleton_iff.mp heq)
      exact (ne_of_gt (hI (hMiddle ht)).1) ht0
    have htgt : eS (Γ t) ∈ eS.symm.source := by
      change eS (Γ t) ∈ eS.target
      rw [heTgt]
      exact mem_univ _
    have hLeft : eS.symm (eS (Γ t)) = Γ t := eS.left_inv hz
    let E' := (eS.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ htgt).mfderivToContinuousLinearEquiv
      (by simp)
    have hD := mfderiv_comp (eS (Γ t)) (hS.mdifferentiableAt (by simp))
      (eS.symm.mdifferentiableAt (by simp) htgt)
    rw [hLeft] at hD
    constructor
    · rw [hD]
      exact (hSR _).comp E'.injective
    · rw [hD]
      apply SetLike.coe_injective
      change Set.range ((mfderiv SphereModel JFour S (Γ t)).comp
        (mfderiv IPlane SphereModel eS.symm (eS (Γ t)))) =
        Set.range (mfderiv SphereModel JFour S (Γ t))
      exact E'.surjective.range_comp _
  have hDisk (t : ℝ) (ht : t ∈ Ioo (originalJetLower η) (originalJetUpper η)) :
      Injective (mfderiv IPlane JFour g (Δ t)) :=
    hGR _ (ball_subset_closedBall (hΔinside t (Ioo_subset_Icc_self (hI (hMiddle ht)))))
  have hClassesS := clean_original_edge_classes β H H₀ H₁ P (interior K) false η δ ρS l u
    WS US (range S) ΦS (S ∘ eS.symm) (eS ∘ Γ) νS (S ∘ Γ) hβS isOpen_interior hKF hβH
    hη hδ hMiddle hHP hJetS hSChart hP (fun t ht => (hSphere t ht).1)
  have hClassesD := clean_original_edge_classes β H H₀ H₁ Q (interior K) true η δ ρD l u
    WD UD (g '' closedBall (0 : ℂ) R) ΦD g Δ νD (g ∘ Δ) hβS isOpen_interior hKF hβH
    hη hδ hMiddle hHQ hJetD hDChart hQ hDisk
  obtain ⟨hLeftS,hRightS⟩ := nativeWhitneySelectedPureCornerDiskGermTarget_holds X S g R Γ Δ
    G₀ G₁ β P false η δ ΦS (range S) (S ∘ eS.symm) (eS ∘ Γ) νS hS hG hSR hΔinside
    hη hηsmall hη₀ hη₁ hδ hJetS hClassesS
  obtain ⟨hLeftD,hRightD⟩ := nativeWhitneySelectedPureCornerDiskGermTarget_holds X S g R Γ Δ
    G₀ G₁ β Q true η δ ΦD (g '' closedBall (0 : ℂ) R) g Δ νD hS hG hSR hΔinside
    hη hηsmall hη₀ hη₁ hδ hJetD hClassesD
  have hTwist : protectedOriginalLowerTwistRoom S Γ eS β P K η δ ΦS νS
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) :=
    nativeWhitneyOriginalLowerTwistIsolationTarget_holds nativeWhitneyLowerTwistChartTarget_holds
      X S Γ eS β H H₀ H₁ P K η δ ΦS WS US ρS l u νS
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)
      hη hηsmall hδ hl hu hβS hKF hβH hHP hP hJetS hSChart hβClean hWholeSheet.1
  exact ⟨Γ,Δ,e,G₀,G₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hδ,hδη,hl,hu,hI,heSrc,heTgt,
    hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,hWholeSheet,χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,
    d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,K,β,hK,hKF,hKW,hβValues,
    hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,
    hβRead,hPacket,J,hJEnds,hJI,hJFix,hClassesS,hClassesD,(fun t ht => (hSphere t ht).2),
    hLeftS,hRightS,hLeftD,hRightD,hTwist⟩

end Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom.nativeWhitneyProtectedAnchoredPairDiskTarget_holds
