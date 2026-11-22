import H2FStatementsR3
import H2FSanityR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle
open H1.Handle.H1F (anchoredOriginalRealization)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

/-- The same frozen legacy and R2.1 records, filled from the revised
witnesses. The established sphere/export constructors are unchanged. -/
def blueprintR3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) : BlueprintR21 O where
  raw :=
    { z := L.Z
      B := L.B
      X := L.X
      slabCount := 6
      slabs := F.diagram.slabs
      Bhandles := fun i => (F.B i).core.relative23
      Xhandles := fun i => (F.X i).core.relative23
      B_in := fun i => (h.d1 i).1.1
      X_closed_carving := fun i => (h.d1 i).1.2.1
      B_boundary_zero := fun i => c2_boundary_zero (h.c2 i)
      B_pi1_lower := fun i => (c2_face_pi1 (h.c2 i)).1
      B_pi1_upper := fun i => (c2_face_pi1 (h.c2 i)).2
      X_pi1_lower := fun i => (h.d2 i).1
      X_pi1_upper := fun i => (h.d2 i).2
      tailIndex := w.first
      tailIndex_strict := e1_first_strict h.e1Selection.1
      homology_basis := fun i => (F.basis i).basis.reindex (finCongr (h.rank i))
      deathSource := F.diagram.source
      deathTarget := F.diagram.target
      seven := F.diagram.seven }
  Bexport := fun i => (F.B i).core.exportR21 (h.a4 i).1
  Xexport := fun i => (F.X i).core.exportR21 (h.a4 i).2
  selectedIndex := w.select
  selected_strict := h.e1Selection.1.1
  index_eq := fun _ => rfl

def tailProvenanceR3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    ChunkTailProvenanceR21 (blueprintR3 F h) where
  low := w.low
  high := w.high
  low_lt := fun i => by
    have hcut := h.e1Selection.1.2.2.1 i
    have hbounds := h.e1Selection.1.2.2.2.1 i
    omega
  low_unbounded := h.e1Selection.1.2.2.2.2
  B_between := fun i => (h.e1Between i).1
  X_between := fun i => (h.e1Between i).2

theorem frame_morseProvenanceR3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    chunkMorseProvenanceTargetR21 (blueprintR3 F h) :=
  ⟨h.b4, ⟨tailProvenanceR3 F h⟩⟩

theorem frame_slabConventionR3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    slabConventionR21 (blueprintR3 F h) :=
  ⟨⟨S.collar, F.diagram.carved⟩⟩

theorem frame_inTailR3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    inTailTarget5R21 (blueprintR3 F h) := by
  refine ⟨tailProvenanceR3 F h, fun i => ⟨(h.e1Selection.1.2.2.2.1 i).1, ?_⟩⟩
  have hcut := h.e1Selection.1.2.2.1 i
  exact (hcut.1.trans hcut.2.1).le.trans (h.e1Selection.1.2.2.2.1 i).2

/-- Read the exact whole-chunk physical and side marks in the assembled
blueprint. Both sides of the equations are on the fixed input layout. -/
theorem frame_Z_orientation_R3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F)
    (i : ℕ) : ZFaceSideOrientationR3 w i ((blueprintR3 F h).raw.z i) :=
  h.zOrientation i

theorem frame_rawCover_R3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F)
    (x : W U) : ∃ i, x ∈ w.whole i :=
  raw_cover_of_consecutiveR2 h.e1Selection h.consecutive x

theorem frame_footprints0_R3 (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F) :
    E2FootprintAtR3 S.collar labels F.diagram.region 0 ((blueprintR3 F h).raw.slabs 0)
      (F.diagram.carved 0) :=
  h.e2.2.2.1 0

/-- The witnesses cannot choose a different layout, slabs or push. -/
def H2LeavesAtR3 (L : Layout w) (S : SlabLayout L) (push : ∀ i, SlabPushR2 S i)
    (labels : Diagram106Labels) : Prop :=
  ∃ (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F),
    C3TargetR2 (blueprintR3 F h)

theorem h2TargetAt_of_leaves_R3 (h : H2LeavesAtR3 L S push labels) :
    H2TargetR21At O := by
  obtain ⟨F,checked,hC3⟩ := h
  exact ⟨blueprintR3 F checked, hC3, frame_morseProvenanceR3 F checked⟩

/-- Fixed input families to be instantiated by the named corrected layout.
The existence in H2LeavesAtR3 supplies leaves on these fixed inputs only. -/
def H2LeavesR3 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O))
    (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i) : Prop :=
  ∀ O, H2LeavesAtR3 (layouts O) (slabs O) (pushes O) labels

theorem h2Target_of_leaves_R3 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O)) (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i)
    (h : H2LeavesR3 seed labels windows layouts slabs pushes) :
    H2TargetR21 (anchoredOriginalRealization seed) :=
  fun O => h2TargetAt_of_leaves_R3 (h O)

theorem h1_h2_of_leaves_R3 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O)) (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i)
    (h3 : i3GeometryW (anchoredOriginalRealization seed))
    (h4 : i4GeometryWR21 (anchoredOriginalRealization seed))
    (h5 : i5GeometryW (anchoredOriginalRealization seed))
    (h : H2LeavesR3 seed labels windows layouts slabs pushes) :
    ∃ O : AnchoredOutput seed, H2TargetR21At O := by
  obtain ⟨O⟩ := H1FC.h1Target_of_i3_i4_i5 seed h3 h4 h5
  exact ⟨O, h2Target_of_leaves_R3 seed labels windows layouts slabs pushes h O⟩

end Poincare4D.H2F
