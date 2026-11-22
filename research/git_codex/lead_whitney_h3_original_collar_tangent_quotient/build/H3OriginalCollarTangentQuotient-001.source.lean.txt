import H3CollarEdgeQuotient
import H3NativeUpperEdge

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel lens diam upper Lens lensDiam lensUpper)
open Poincare4D.CollarFillingInsertion (lens_frontier_iff)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.ActualWhitneyCircle (ClosedDisk)

namespace Poincare4D.H3.OriginalNativeLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

/-- Both central edge derivatives for the same literal four-patch collar.
The witness includes its two selected physical strip maps and their full old
jet reads. The sphere derivatives are those of the original B-system maps. -/
def OriginalCollarTangentRead (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms)
    (H : Plane → T.N i 7) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) false Q.left.data.chart
  let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) true Q.right.data.chart
  ∃ (w : ℝ) (L A : Plane → T.N i 7) (νL νA : ℝ → ℂ),
    0 < w ∧ w ≤ Q.η/8 ∧
    EqOn H (L ∘ seamEdgeChart false) (nativeEdgePatch false Q.η w) ∧
    EqOn H (A ∘ seamEdgeChart true) (nativeEdgePatch true Q.η w) ∧
    OriginalPairEdgeJetRead Tubes.descending.chart (range (descSheet B k)) false H₀ H₁ L
      (descCurve C) νL Q.η w ∧
    OriginalPairEdgeJetRead Tubes.ascending.chart (sheetRead (B.a j) χa '' closedBall 0 Q.rooms.ra)
      true H₀ H₁ A (ascCurve C) νA Q.η w ∧
    PhysicalEdgeQuotientRead (B.d k) χd (descCurve C) νL Tubes.descending.chart H L false Q.η ∧
    PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) νA Tubes.ascending.chart H A true Q.η ∧
    ∀ t : ℝ, fderiv ℝ (ascCurve C) t 1 = -fderiv ℝ C.ascending.curve (1-t) 1

theorem original_pasted_collar_tangent_quotient (Q : CornerPair N₀ N₁)
    (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7) (hH : FourPatchCollar Q Tubes H) :
    OriginalCollarTangentRead Q Tubes H := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨w,L,A,νL,νA,V,hw,hwη,hU,hFront,hSmooth,hRank,h₀,h₁,hEL,hEA,jL,jA,hRead,hV⟩ := hH
  have hA : EqOn H (A ∘ seamEdgeChart true) (nativeEdgePatch true Q.η w) := hEA
  have hLo : nativeEdgePatch false Q.η w ⊆ fourPatchDomain Q.η w :=
    fun _ hz => Or.inr (Or.inl hz)
  have hUp : nativeEdgePatch true Q.η w ⊆ fourPatchDomain Q.η w :=
    fun _ hz => Or.inr (Or.inr hz)
  have hReadL (t : ℝ) (ht : t ∈ Ioo (Q.η/2) (1-Q.η/2)) :
      H (seamEdgeChart false (t,0)) = sheetRead (B.d k) χd (descCurve C t) := by
    have h : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1,Q.η_pos],by linarith [ht.2,Q.η_pos]⟩
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t]
    exact (hRead t h).1.trans (congrFun (descPath_read C) t)
  have hReadA (t : ℝ) (ht : t ∈ Ioo (Q.η/2) (1-Q.η/2)) :
      H (seamEdgeChart true (t,0)) = sheetRead (B.a j) χa (ascCurve C t) := by
    have h : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1,Q.η_pos],by linarith [ht.2,Q.η_pos]⟩
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t]
    exact (hRead t h).2
  have hDL := physical_edge_quotient_read Tubes.descending H _ _ L false Q.η_pos hw
    Tubes.lower_lt Tubes.upper_gt hU hLo hSmooth hRank hEL hReadL Tubes.d_read
    ((descSheet_range B k) ▸ jL)
  have hDA := physical_edge_quotient_read Tubes.ascending H _ _ A true Q.η_pos hw
    Tubes.lower_lt Tubes.upper_gt hU hUp hSmooth hRank hA hReadA (ascending_tube_disk_read Q Tubes) jA
  exact ⟨w,L,A,νL,νA,hw,hwη,hEL,hA,jL,jA,hDL,hDA,reverse_deriv (curve_smooth C.ascending)⟩

/-- The actual protected collar can feed the frame computation on the same
disk. The derivative comparison uses equality on an open set, not equality
of the boundary traces alone. -/
theorem original_protected_collar_edge_derivatives
    (H d : Plane → T.N i 7) {V : Set Plane} (hV : IsOpen V)
    (hFront : frontier lens ⊆ V) (hEq : EqOn d H V) (side : Bool) (t : unitInterval) :
    letI := (T.Nsmooth i 7).charts
    let z := seamEdgeChart side (t.val,0)
    d =ᶠ[𝓝 z] H ∧ mfderiv planeModel JFour d z = mfderiv planeModel JFour H z := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have hz : seamEdgeChart side (t.val,0) ∈ frontier lens := by
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 side).2.2 t.val]
    cases side
    · exact (lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
    · exact (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hh := hEq.eventuallyEq_of_mem (hV.mem_nhds (hFront hz))
  exact ⟨hh,hh.mfderiv_eq⟩

end Poincare4D.H3.OriginalNativeLens
