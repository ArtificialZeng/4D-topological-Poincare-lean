import H3NativeLensCornerPair

noncomputable section
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap originalPairSmallSquare_subset)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamCornerHomeo seamEdgeChart)
open Poincare4D.WholeWhitneyCollar (Plane)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge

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

private def oldMap {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G) :
    Plane → T.N i 7 :=
  letI := (T.Nsmooth i 7).charts
  fun p => N.model.chart ((p.1 : ℂ), (p.2 : ℂ))

private theorem oldMap_on_patch {rev : Bool} {G : ActualGerms C rev}
    {N : ActualCorner C rev G} {ra η : ℝ} (D : ActualNativeCorner N ra)
    (hη : letI := (T.Nsmooth i 7).charts; η ≤ D.data.radius) :
    letI := (T.Nsmooth i 7).charts
    EqOn (oldMap N ∘ (seamCornerHomeo rev).symm)
      (originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) rev D.data.chart ∘ (seamCornerHomeo rev).symm)
      (nativeCornerPatch rev η) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  rintro _ ⟨p, hp, rfl⟩
  have h := D.map_eq (originalPairSmallSquare_subset hη hp)
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply, oldMap] using h.symm

def LowerEdgeJet (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) false Q.left.data.chart
  let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) true Q.right.data.chart
  ∃ (r : ℝ) (strip : Plane → T.N i 7) (ν : ℝ → ℂ),
    0 < r ∧ EdgeRegularOn strip (descSheet B k ∘ descPath C) (Q.η/2) (1-Q.η/2) r ∧
    OriginalPairEdgeJetRead F.descending.chart (range (descSheet B k))
      false H₀ H₁ strip (descCurve C) ν Q.η r ∧
    ∀ w, 0 < w → w ≤ r → w ≤ Q.η/8 →
      EqOn (oldMap N₀ ∘ (seamCornerHomeo false).symm) (strip ∘ seamEdgeChart false)
        (nativeCornerPatch false Q.η ∩ nativeEdgePatch false Q.η w) ∧
      EqOn (oldMap N₁ ∘ (seamCornerHomeo true).symm) (strip ∘ seamEdgeChart false)
        (nativeCornerPatch true Q.η ∩ nativeEdgePatch false Q.η w)

/-- Derive the actual lower edge jet from the existing descending tube and
these two literal charts. The supplier constructs the strip and proves
pointwise equality on both open overlaps in seam coordinates. -/
theorem lower_edge_jet_from_original_tube (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms) :
    LowerEdgeJet Q F := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have hRead : nativeMiddleArcChartProperty F.descending.chart F.descending.base Q.rooms.U_d
      (range (descSheet B k)) F.descending.radius F.lower F.upper F.descending.extension.map
      (descCurve C) (descSheet B k ∘ descPath C) := by
    rw [descSheet_range, descPath_read]
    exact F.d_read
  obtain ⟨r,strip,ν,hr,hReg,hJet,hMatch⟩ :=
    nativeWhitneyOriginalPairEdgeJetTarget_holds (T.N i 7) Q.left.data Q.right.data
    false Q.η Q.η_pos Q.η_small Q.left_wide Q.right_wide
    F.descending.chart F.descending.base Q.rooms.U_d F.descending.radius F.lower F.upper
    F.descending.extension.map (descCurve C) hRead F.lower_lt F.upper_gt
  refine ⟨r,strip,ν,hr,hReg,hJet,?_⟩
  intro w hw hwr hwη
  obtain ⟨hLeft,hRight⟩ := hMatch w hw hwr hwη
  have hL : Q.η ≤ Q.left.data.radius := by linarith [Q.η_pos, Q.left_wide]
  have hR : Q.η ≤ Q.right.data.radius := by linarith [Q.η_pos, Q.right_wide]
  exact ⟨((oldMap_on_patch Q.left hL).mono inter_subset_left).trans hLeft,
    ((oldMap_on_patch Q.right hR).mono inter_subset_left).trans hRight⟩

/-- Whole-disk admission produces both official middle tubes with the cut
strictly inside their common interval, and the lower lens edge jet. -/
theorem original_native_lens_lower_edge (Q : CornerPair N₀ N₁)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) Q.rooms.rd)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra) :
    letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
    ∃ F : OriginalTubes Q.rooms,
      F.lower < Q.η/4 ∧ 1-Q.η/4 < F.upper ∧ LowerEdgeJet Q F := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨F, _, _, _, _⟩ := original_middle_tubes_literal N₀ N₁ Q.rooms Q.aligned Ad Aa
  exact ⟨F,F.lower_lt,F.upper_gt,lower_edge_jet_from_original_tube Q F⟩

end Poincare4D.H3.OriginalNativeLens
