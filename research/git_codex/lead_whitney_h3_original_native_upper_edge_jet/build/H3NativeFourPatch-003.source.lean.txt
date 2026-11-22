import H3NativeUpperEdge
import NativeWhitneyCollarPasteCore

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap originalPairSmallSquare_subset originalPairEdgeBand_subset)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn edgeBand)
open Poincare4D.ActualNativeWhitneyCollarPaste
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamCornerHomeo seamEdgeChart)
open Poincare4D.WholeWhitneyCollar (Plane planeModel lens diam upper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalNativeUpper

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

theorem original_boundary_edges (C : BPairCertificate B first second χd χa ud vd ua va) :
    let L := descSheet B k ∘ descPath C
    let A := sheetRead (B.a j) χa ∘ ascCurve C
    InjOn L (Icc 0 1) ∧ InjOn A (Icc 0 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      L s = A t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [descPath_read]
    intro s hs t ht h
    have h' := (desc_edge_read C ⟨s,hs⟩).symm.trans (h.trans (desc_edge_read C ⟨t,ht⟩))
    exact congrArg Subtype.val (C.descending.embedded.injective
      ((original_descending_embedding B k).injective h'))
  · intro s hs t ht h
    have h' := (asc_edge_read C ⟨s,hs⟩).symm.trans (h.trans (asc_edge_read C ⟨t,ht⟩))
    have e := congrArg Subtype.val (C.ascending.embedded.injective
      ((original_ascending_embedding B j).injective h'))
    change 1-s = 1-t at e
    linarith
  · intro s hs t ht
    let s' : unitInterval := ⟨s,hs⟩
    let t' : unitInterval := ⟨t,ht⟩
    have hd : (descSheet B k ∘ descPath C) s = physicalLoop C.pair (descHalf s') :=
      (native_lens_boundary_read C s').1.trans (C.circle.d_half s').symm
    have ha : (sheetRead (B.a j) χa ∘ ascCurve C) t =
        physicalLoop C.pair (ascHalf (unitInterval.symm t')) :=
      (native_lens_boundary_read C t').2.trans (C.circle.a_half (unitInterval.symm t')).symm
    rw [hd,ha,C.circle.once]
    change (descHalf s' = ascHalf (unitInterval.symm t') ∨
      (descHalf s' = 0 ∧ ascHalf (unitInterval.symm t') = 1) ∨
      (descHalf s' = 1 ∧ ascHalf (unitInterval.symm t') = 0)) ↔ _
    have hdval : (descHalf s').val = s/2 := rfl
    have haval : (ascHalf (unitInterval.symm t')).val = (1-t+1)/2 := rfl
    constructor
    · rintro (he | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩)
      · have hv := congrArg Subtype.val he
        rw [hdval,haval] at hv
        exact Or.inr ⟨by linarith [hs.2,ht.2], by linarith [hs.2,ht.2]⟩
      · have hv₀ : (descHalf s').val = 0 := congrArg Subtype.val h₀
        have hv₁ : (ascHalf (unitInterval.symm t')).val = 1 := congrArg Subtype.val h₁
        rw [hdval] at hv₀
        rw [haval] at hv₁
        exact Or.inl ⟨by linarith,by linarith⟩
      · have hv₀ : (descHalf s').val = 1 := congrArg Subtype.val h₀
        rw [hdval] at hv₀
        exfalso
        linarith [hs.2]
    · rintro (⟨h₀,h₁⟩ | ⟨h₀,h₁⟩)
      · exact Or.inr (Or.inl ⟨Subtype.ext (by rw [hdval,h₀]; norm_num),
          Subtype.ext (by rw [haval,h₁]; norm_num)⟩)
      · exact Or.inl (Subtype.ext (by rw [hdval,haval,h₀,h₁]; norm_num))

def fourPatchDomain (η w : ℝ) : Set Plane :=
  (nativeCornerPatch false η ∪ nativeCornerPatch true η) ∪
    (nativeEdgePatch false η w ∪ nativeEdgePatch true η w)

/-- Exact pasting of the supplied corner maps and the two completed strips on the
existing polynomial lens. The embedding witness is only a frontier collar. -/
def FourPatchCollar (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms)
    (H : Plane → T.N i 7) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) false Q.left.data.chart
  let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) true Q.right.data.chart
  ∃ (w : ℝ) (L A : Plane → T.N i 7) (νL νA : ℝ → ℂ) (V : Set Plane),
    0 < w ∧ w ≤ Q.η/8 ∧
    IsOpen (fourPatchDomain Q.η w) ∧ frontier lens ⊆ fourPatchDomain Q.η w ∧
    ContMDiffOn planeModel JFour ∞ H (fourPatchDomain Q.η w) ∧
    (∀ z ∈ fourPatchDomain Q.η w,
      Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
    EqOn H (originalRealSquare N₀ ∘ (seamCornerHomeo false).symm) (nativeCornerPatch false Q.η) ∧
    EqOn H (originalRealSquare N₁ ∘ (seamCornerHomeo true).symm) (nativeCornerPatch true Q.η) ∧
    EqOn H (L ∘ seamEdgeChart false) (nativeEdgePatch false Q.η w) ∧
    EqOn H (A ∘ upperLensChart.symm) (nativeEdgePatch true Q.η w) ∧
    OriginalPairEdgeJetRead F.descending.chart (range (descSheet B k)) false H₀ H₁ L
      (descCurve C) νL Q.η w ∧
    OriginalPairEdgeJetRead F.ascending.chart (sheetRead (B.a j) χa '' closedBall 0 Q.rooms.ra)
      true H₀ H₁ A (ascCurve C) νA Q.η w ∧
    (∀ t ∈ Icc (0:ℝ) 1, H (diam t) = (descSheet B k ∘ descPath C) t ∧
      H (upper t) = (sheetRead (B.a j) χa ∘ ascCurve C) t) ∧
    IsOpen V ∧ frontier lens ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ fourPatchDomain Q.η w ∧
    IsClosedEmbedding (fun z : closure V => H z.val) ∧ IsEmbedding (fun z : V => H z.val)

theorem four_patches_from_original_edge_jets (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms)
    (hLower : LowerEdgeJet Q F) (hUpper : UpperEdgeJet Q F) :
    ∃ H : Plane → T.N i 7, FourPatchCollar Q F H := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨rL,L,νL,hrL,hL,jL,eL⟩ := hLower
  obtain ⟨rA,A,νA,hrA,hA,jA,_,eA⟩ := hUpper
  let η := Q.η
  let w := min (min rL rA) (η/8)
  have hw : 0 < w := lt_min (lt_min hrL hrA) (div_pos Q.η_pos (by norm_num))
  have hwL : w ≤ rL := (min_le_left _ _).trans (min_le_left _ _)
  have hwA : w ≤ rA := (min_le_left _ _).trans (min_le_right _ _)
  have hwη : w ≤ η/8 := min_le_right _ _
  have hηs : η ≤ 1/8 := by linarith [Q.η_small]
  have hl : η ≤ Q.left.data.radius := by dsimp [η]; linarith [Q.η_pos,Q.left_wide]
  have ha : η ≤ Q.right.data.radius := by dsimp [η]; linarith [Q.η_pos,Q.right_wide]
  have hW₀ := (realSquare_on_patch Q.left hl).symm
  have hW₁ := (realSquare_on_patch Q.right ha).symm
  obtain ⟨eL₀,eL₁⟩ := eL w hw hwL hwη
  obtain ⟨eA₀,eA₁⟩ := eA w hw hwA hwη
  have hLsub : nativeEdgeStrip η w ⊆ edgeBand (η/2) (1-η/2) rL :=
    originalPairEdgeBand_subset le_rfl le_rfl hwL
  have hAsub : nativeEdgeStrip η w ⊆ edgeBand (η/2) (1-η/2) rA :=
    originalPairEdgeBand_subset le_rfl le_rfl hwA
  let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) false Q.left.data.chart
  let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) true Q.right.data.chart
  have hC (t : ℝ) (ht : t ∈ Ioo (-η) η) :
      H₀ (t,0) = (descSheet B k ∘ descPath C) t ∧
      H₀ (0,t) = (sheetRead (B.a j) χa ∘ ascCurve C) t ∧
      H₁ (t,0) = (descSheet B k ∘ descPath C) (1-t) ∧
      H₁ (0,t) = (sheetRead (B.a j) χa ∘ ascCurve C) (1-t) := by
    have hb : t ∈ ball (0 : ℝ) η := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ht
    have h₀ := Q.left.data.edges t (ball_subset_ball hl hb)
    have h₁ := Q.right.data.edges t (ball_subset_ball ha hb)
    exact ⟨h₀.1,h₀.2,h₁.1,h₁.2⟩
  obtain ⟨hIL,hIA,hCross⟩ := original_boundary_edges C
  obtain ⟨H,hO,hFront,hS,hRank,h₀,h₁,hEL,hEA,hRead,V,hV,hFV,hK,hVU,hCl,hEmb⟩ :=
    nativeWhitneyCollarPasteTarget_holds (T.N i 7) η w (descSheet B k ∘ descPath C)
      (sheetRead (B.a j) χa ∘ ascCurve C) H₀ H₁ L A
      Q.η_pos hηs hw hwη hIL hIA hCross
      (Q.left.data.smooth.mono (originalPairSmallSquare_subset hl))
      (Q.right.data.smooth.mono (originalPairSmallSquare_subset ha))
      (hL.smooth.mono hLsub) (hA.smooth.mono hAsub)
      (fun _ hz => Q.left.data.rank_interior (originalPairSmallSquare_subset hl hz))
      (fun _ hz => Q.right.data.rank_interior (originalPairSmallSquare_subset ha hz))
      (fun z hz => hL.regular z (hLsub hz)) (fun z hz => hA.regular z (hAsub hz))
      hC
      (fun t ht => ⟨hL.axis t ht,hA.axis t ht⟩)
      ((hW₀.mono inter_subset_left).trans eL₀) ((hW₀.mono inter_subset_left).trans eA₀)
      ((hW₁.mono inter_subset_left).trans eL₁) ((hW₁.mono inter_subset_left).trans eA₁)
  exact ⟨H,w,L,A,νL,νA,V,hw,hwη,hO,hFront,hS,hRank,h₀.trans hW₀,h₁.trans hW₁,hEL,hEA,
    jL.mono_width hwL,jA.mono_width hwA,hRead,hV,hFV,hK,hVU,hCl,hEmb⟩

end Poincare4D.H3.OriginalNativeUpper
