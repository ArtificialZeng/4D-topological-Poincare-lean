import H2FStatementsR2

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
  {O : AnchoredOutput seed} {labels : Diagram106Labels}

/-- The same frozen legacy and R2.1 records, filled from the revised
witnesses. The established sphere/export constructors are unchanged. -/
def blueprintR2 (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F) : BlueprintR21 O where
  raw :=
    { z := F.layout.Z
      B := F.layout.B
      X := F.layout.X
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
      tailIndex := F.windows.first
      tailIndex_strict := e1_first_strict h.e1Selection.1
      homology_basis := fun i => (F.basis i).basis.reindex (finCongr (h.rank i))
      deathSource := F.diagram.source
      deathTarget := F.diagram.target
      seven := F.diagram.seven }
  Bexport := fun i => (F.B i).core.exportR21 (h.a4 i).1
  Xexport := fun i => (F.X i).core.exportR21 (h.a4 i).2
  selectedIndex := F.windows.select
  selected_strict := h.e1Selection.1.1
  index_eq := fun _ => rfl

def tailProvenanceR2 (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F) :
    ChunkTailProvenanceR21 (blueprintR2 F h) where
  low := F.windows.low
  high := F.windows.high
  low_lt := fun i => by
    have hcut := h.e1Selection.1.2.2.1 i
    have hbounds := h.e1Selection.1.2.2.2.1 i
    omega
  low_unbounded := h.e1Selection.1.2.2.2.2
  B_between := fun i => (h.e1Between i).1
  X_between := fun i => (h.e1Between i).2

theorem frame_morseProvenanceR2 (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F) :
    chunkMorseProvenanceTargetR21 (blueprintR2 F h) :=
  ⟨h.b4, ⟨tailProvenanceR2 F h⟩⟩

theorem frame_slabConventionR2 (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F) :
    slabConventionR21 (blueprintR2 F h) :=
  ⟨⟨F.carving.collar, F.diagram.carved⟩⟩

theorem frame_inTailR2 (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F) :
    inTailTarget5R21 (blueprintR2 F h) := by
  refine ⟨tailProvenanceR2 F h, fun i => ⟨(h.e1Selection.1.2.2.2.1 i).1, ?_⟩⟩
  have hcut := h.e1Selection.1.2.2.1 i
  exact (hcut.1.trans hcut.2.1).le.trans (h.e1Selection.1.2.2.2.1 i).2

/-- R2 H2 consumes the actual enlarged-pair statement. The established
literal-to-enlarged lemma remains a way for a worker to prove this leaf. -/
def H2LeavesAtR2 (O : AnchoredOutput seed) (labels : Diagram106Labels) : Prop :=
  ∃ (F : FrameDataR2 O labels) (h : VerifiedFrameR2 F),
    C3TargetR2 (blueprintR2 F h)

def H2LeavesR2 (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, H2LeavesAtR2 O labels

theorem h2TargetAt_of_leaves_R2 (h : H2LeavesAtR2 O labels) :
    H2TargetR21At O := by
  obtain ⟨F,checked,hC3⟩ := h
  exact ⟨blueprintR2 F checked, hC3, frame_morseProvenanceR2 F checked⟩

theorem h2Target_of_leaves_R2 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (h : H2LeavesR2 seed labels) :
    H2TargetR21 (anchoredOriginalRealization seed) :=
  fun O => h2TargetAt_of_leaves_R2 (h O)

theorem h1_h2_of_leaves_R2 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (h3 : i3GeometryW (anchoredOriginalRealization seed))
    (h4 : i4GeometryWR21 (anchoredOriginalRealization seed))
    (h5 : i5GeometryW (anchoredOriginalRealization seed))
    (h : H2LeavesR2 seed labels) :
    ∃ O : AnchoredOutput seed, H2TargetR21At O := by
  obtain ⟨O⟩ := H1FC.h1Target_of_i3_i4_i5 seed h3 h4 h5
  exact ⟨O, h2Target_of_leaves_R2 seed labels h O⟩

end Poincare4D.H2F
