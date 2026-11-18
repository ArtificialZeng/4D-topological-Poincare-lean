import H3PastedContactGeometry
import H3NativeCollarFillingRead

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)
open Poincare4D.WholeWhitneyCollar (Plane planeModel Lens lens diam upper lensDiam lensUpper)
open Poincare4D.CollarFillingInsertion (frontier_lens_edges lens_frontier_iff)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap originalPairSmallSquare_subset)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart seamTime)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch nativeEdgeStrip)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.PrescribedLocalCornerPatch (openSquare)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeUpper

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

/-- The same constructor and the original puncture radius, with the
full untrimmed ascending trace still inside its open disk. -/
theorem original_corner_pair_with_upper_disk (N₀ : ActualCorner C false G₀)
    (N₁ : ActualCorner C true G₁) : ∃ Q : CornerPair N₀ N₁,
      ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra := by
  obtain ⟨rd, hrd, hRd⟩ := disk_radius (curve_smooth C.descending).continuous 0
  obtain ⟨ra, hra, hRa⟩ := disk_radius (ascCurve_smooth C).continuous 0
  obtain ⟨Q, _, hQ⟩ := original_native_corner_pair N₀ N₁ hrd hra hRd hRa
  exact ⟨Q, hQ.symm ▸ hRa⟩

/-- The compact excluded-image complement converts the literal ascending
corner disk read into the full selected ascending sphere read. -/
private theorem outside_compl_captures {X : Type} [TopologicalSpace X]
    (a : C(Sphere2,X)) (χ : NativeChart) (r : ℝ) {x : X}
    (hx : x ∈ (outsideDisk a χ r)ᶜ) :
    x ∈ range a ↔ x ∈ sheetRead a χ '' closedBall (0 : ℂ) r := by
  constructor
  · rintro ⟨u,rfl⟩
    have hU : u ∈ χ.e.symm '' ball (0 : ℂ) r := by
      by_contra hu
      exact hx ⟨u, hu, rfl⟩
    obtain ⟨v,hv,rfl⟩ := hU
    exact ⟨v,ball_subset_closedBall hv,rfl⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨χ.e.symm v,rfl⟩

private theorem ascending_value_avoids_outside {r : ℝ}
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) r)
    (t : unitInterval) :
    (sheetRead (B.a j) χa ∘ ascCurve C) t.val ∈ (outsideDisk (B.a j) χa r)ᶜ := by
  rintro ⟨u, hu, hEq⟩
  have hcoord : ascCurve C t.val ∈ ball (0 : ℂ) r :=
    hRa ⟨t.val, by simp [trim, t.property], rfl⟩
  exact hu ⟨ascCurve C t.val, hcoord, ((original_ascending_embedding B j).injective hEq).symm⟩

/-- The same whole-frontier collar lies in the full-range recognition room. -/
private theorem pasted_frontier_in_upper_room (H : Plane → T.N i 7) {r : ℝ}
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) r)
    (hRead : ∀ t ∈ Icc (0:ℝ) 1, H (diam t) = (descSheet B k ∘ descPath C) t ∧
      H (upper t) = (sheetRead (B.a j) χa ∘ ascCurve C) t) :
    MapsTo H (frontier lens) (outsideDisk (B.a j) χa r)ᶜ := by
  intro z hz
  obtain ⟨t,ht|ht⟩ := frontier_lens_edges hz
  · have hLower : z = diam t.val := ht
    by_cases h0 : t.val = 0
    · have he : diam t.val = upper t.val := by rw [h0]; norm_num [WholeWhitneyCollar.diam, upper]
      rw [hLower, he, (hRead t.val t.property).2]
      exact ascending_value_avoids_outside hRa t
    by_cases h1 : t.val = 1
    · have he : diam t.val = upper t.val := by rw [h1]; norm_num [WholeWhitneyCollar.diam, upper]
      rw [hLower, he, (hRead t.val t.property).2]
      exact ascending_value_avoids_outside hRa t
    rw [hLower, (hRead t.val t.property).1, (native_lens_boundary_read C t).1]
    rintro ⟨u,_,hu⟩
    exact C.pair.d_clean t (lt_of_le_of_ne t.property.1 (Ne.symm h0)) (lt_of_le_of_ne t.property.2 h1)
      j u hu.symm
  · have hUpper : z = upper t.val := ht
    rw [hUpper, (hRead t.val t.property).2]
    exact ascending_value_avoids_outside hRa t

/-- Complete two-sided geometric read on the actual four-patch domain, with
the compact ascending disk read at the corners and the true tube centrals. -/
theorem four_patch_disk_contact (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms)
    (H : Plane → T.N i 7) (hH : FourPatchCollar Q Tubes H) :
    ∃ w : ℝ, 0 < w ∧ w ≤ Q.η/8 ∧ IsOpen (fourPatchDomain Q.η w) ∧
      frontier lens ⊆ fourPatchDomain Q.η w ∧
      ∀ z ∈ fourPatchDomain Q.η w,
        LensSheetRead (range (B.d k)) (sheetRead (B.a j) χa '' closedBall (0 : ℂ) Q.rooms.ra) (H z) z := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨w,L,A,νL,νA,V,hw,hwη,hU,hFront,hSmooth,hRank,h₀,h₁,hEL,hEA,jL,jA,hRead,hV⟩ := hH
  refine ⟨w,hw,hwη,hU,hFront,?_⟩
  have hrL : Q.η ≤ Q.left.data.radius := by linarith [Q.η_pos,Q.left_wide]
  have hrR : Q.η ≤ Q.right.data.radius := by linarith [Q.η_pos,Q.right_wide]
  have hSub : sheetRead (B.a j) χa '' closedBall (0 : ℂ) Q.rooms.ra ⊆ sheetFamily B.a := by
    rintro _ ⟨u,_,rfl⟩
    exact mem_iUnion.mpr ⟨j,χa.e.symm u,rfl⟩
  have hStart {p : Plane} (hp : p ∈ nativeEdgeStrip Q.η w)
      (ht : p.1 < originalPureLeftEnd Q.η) (side : Bool) :
      p ∈ Poincare4D.ActualNativeWhitneyLensSeamCoordinates.seamRoom false side Q.left.data.radius :=
    shoulder_in_corner_room Q.η_pos Q.η_small hwη Q.left_wide false side hp (by
      change p.1 < 4*Q.η
      unfold originalPureLeftEnd at ht
      linarith [Q.η_pos])
  have hEnd {p : Plane} (hp : p ∈ nativeEdgeStrip Q.η w)
      (ht : originalPureRightStart Q.η < p.1) (side : Bool) :
      p ∈ Poincare4D.ActualNativeWhitneyLensSeamCoordinates.seamRoom true side Q.right.data.radius :=
    shoulder_in_corner_room Q.η_pos Q.η_small hwη Q.right_wide true side hp (by
      change 1-p.1 < 4*Q.η
      unfold originalPureRightStart at ht
      linarith [Q.η_pos])
  intro z hz
  rcases hz with ((hz|hz)|(hz|hz))
  · obtain ⟨q,hq,rfl⟩ := hz
    have hm := h₀ (show _ ∈ nativeCornerPatch false Q.η from ⟨q,hq,rfl⟩)
    have hb := originalPairSmallSquare_subset hrL hq
    have hN := native_corner_lens_sheet_read Q.left hb
    rw [Q.left.map_eq hb, descSheet_range B k] at hN
    dsimp [Function.comp_def] at hm
    rw [Homeomorph.symm_apply_apply] at hm
    rw [hm]
    exact hN
  · obtain ⟨q,hq,rfl⟩ := hz
    have hm := h₁ (show _ ∈ nativeCornerPatch true Q.η from ⟨q,hq,rfl⟩)
    have hb := originalPairSmallSquare_subset hrR hq
    have hN := native_corner_lens_sheet_read Q.right hb
    rw [Q.right.map_eq hb, descSheet_range B k] at hN
    dsimp [Function.comp_def] at hm
    rw [Homeomorph.symm_apply_apply] at hm
    rw [hm]
    exact hN
  · obtain ⟨p,hp,rfl⟩ := hz
    have hm := hEL (show _ ∈ nativeEdgePatch false Q.η w from ⟨p,hp,rfl⟩)
    change H (seamEdgeChart false p) = L p at hm
    rw [hm]
    rcases native_edge_contact_cover Q.η_pos hp with hpL|hpM|hpR
    · rw [jL.left_pure hpL]
      simpa only [descSheet_range B k] using native_shoulder_lens_sheet_read Q.left false (hStart hp hpL.1.2 false)
    · have ht := jL.target_and_sheet p hpM
      have hroom := Tubes.descending.target_in_room ht.1
      have hNo : L p ∉ sheetRead (B.a j) χa '' closedBall (0 : ℂ) Q.rooms.ra :=
        fun h => (Set.disjoint_left.mp Q.rooms.d_off hroom (hSub h))
      have hh := (lens_height_gt_edge_width Q.η_pos Q.η_small hwη hp).ne
      exact ⟨(descSheet_range B k) ▸ ht.2, iff_of_false hNo hh⟩
    · rw [jL.right_pure hpR]
      simpa only [descSheet_range B k] using native_shoulder_lens_sheet_read Q.right false (hEnd hp hpR.1.1 false)
  · obtain ⟨p,hp,rfl⟩ := hz
    have hm := hEA (show _ ∈ nativeEdgePatch true Q.η w from ⟨p,hp,rfl⟩)
    change H (seamEdgeChart true p) = A (upperLensChart.symm (seamEdgeChart true p)) at hm
    have hi : upperLensChart.symm (seamEdgeChart true p) = p := upperLensChart.symm_apply_apply p
    rw [hi] at hm
    rw [hm]
    rcases native_edge_contact_cover Q.η_pos hp with hpL|hpM|hpR
    · rw [jA.left_pure hpL]
      simpa only [descSheet_range B k] using native_shoulder_lens_sheet_read Q.left true (hStart hp hpL.1.2 true)
    · have ht := jA.target_and_sheet p hpM
      have hroom := Tubes.ascending.target_in_room ht.1
      have hNo : A p ∉ range (B.d k) :=
        fun h => (Set.disjoint_left.mp Q.rooms.a_off hroom (mem_iUnion.mpr ⟨k,h⟩))
      have hh := (sub_pos.mpr (lens_height_gt_edge_width Q.η_pos Q.η_small hwη hp)).ne'
      refine ⟨iff_of_false hNo hh, ht.2.trans ?_⟩
      change p.2 = 0 ↔ p.1*(1-p.1)-p.2 = p.1*(1-p.1)
      constructor <;> intro h <;> linarith
    · rw [jA.right_pure hpR]
      simpa only [descSheet_range B k] using native_shoulder_lens_sheet_read Q.right true (hEnd hp hpR.1.1 true)

/-- The same pasted H reads the two original entire sphere ranges on an
open embedded buffer of the whole original frontier. On the closed lens
its only selected-sheet contacts are the true frontier. The comparison
keeps the caller's same interiorized filling F'. -/
theorem original_h3_pasted_collar_selected_sheet_reads (Q : CornerPair N₀ N₁)
    (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7) (hH : FourPatchCollar Q Tubes H)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
    {χ : Lens ≃ₜ ClosedDisk} {D : C(ClosedDisk,T.N i 7)} {F F' : C(Lens,T.N i 7)}
    (hSeed : ChosenOriginalLensFilling C χ D F)
    {O : Set Plane} (hO : frontier lens ⊆ O) (hFixed : ∀ z : Lens, z.val ∈ O → F' z = F z) :
    letI := (T.Nsmooth i 7).charts
    ∃ W : Set Plane, IsOpen W ∧ frontier lens ⊆ W ∧
      IsEmbedding (fun z : W => H z.val) ∧ ContMDiffOn planeModel JFour ∞ H W ∧
      (∀ z ∈ W, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      (∀ z ∈ W, LensSheetRead (range (B.d k)) (range (B.a j)) (H z) z) ∧
      (∀ z ∈ W ∩ lens, H z ∈ range (B.d k) ∪ range (B.a j) ↔ z ∈ frontier lens) ∧
      EqOn (H ∘ Subtype.val) F' (Subtype.val ⁻¹' frontier lens) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  have hF' := four_patch_agrees_with_chosen_filling Q Tubes H hH hSeed hO hFixed
  obtain ⟨w',_,_,hU',hFront',hContact⟩ := four_patch_disk_contact Q Tubes H hH
  obtain ⟨w,_,_,_,_,V,_,_,hU,hFront,hSmooth,hRank,_,_,_,_,_,_,hRead,hV,hVF,_,hVU,_,hEmb⟩ := hH
  let G := (outsideDisk (B.a j) χa Q.rooms.ra)ᶜ
  let W := (V ∩ fourPatchDomain Q.η w') ∩ H ⁻¹' G
  have hVS : V ⊆ fourPatchDomain Q.η w := subset_closure.trans hVU
  have hWV : W ⊆ V := inter_subset_left.trans inter_subset_left
  have hRoom : IsOpen G := Q.rooms.a_room.outside_compact.isClosed.isOpen_compl
  have hOpen : IsOpen W :=
    ((hSmooth.mono (inter_subset_left.trans hVS)).continuousOn).isOpen_inter_preimage (hV.inter hU') hRoom
  have hWhole := pasted_frontier_in_upper_room H hRa hRead
  have hWFront : frontier lens ⊆ W := fun _ hz => ⟨⟨hVF hz,hFront' hz⟩,hWhole hz⟩
  have hReads (z : Plane) (hz : z ∈ W) :
      LensSheetRead (range (B.d k)) (range (B.a j)) (H z) z := by
    obtain ⟨hD,hA⟩ := hContact z hz.1.2
    exact ⟨hD, (outside_compl_captures _ _ _ hz.2).trans hA⟩
  refine ⟨W,hOpen,hWFront,hEmb.comp (IsEmbedding.inclusion hWV),
    hSmooth.mono (hWV.trans hVS), (fun z hz => hRank z ((hWV.trans hVS) hz)), hReads,?_,hF'⟩
  intro z hz
  have h := hReads z hz.1
  change (H z ∈ range (B.d k) ∨ H z ∈ range (B.a j)) ↔ z ∈ frontier lens
  rw [h.1,h.2]
  exact (lens_frontier_iff ⟨z,hz.2⟩).symm

end Poincare4D.H3.OriginalNativeLens
