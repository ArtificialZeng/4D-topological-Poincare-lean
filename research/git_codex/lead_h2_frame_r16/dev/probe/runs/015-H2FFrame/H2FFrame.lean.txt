import H2FExport
import H1FCMain
import B2S5LiteralAssembly

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle
open H1.Handle.H1F (anchoredOriginalRealization)
open B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- All choices refer to one actual H1 output. Downstream pieces can depend
on the genuine upstream choices, including the chosen Morse states. -/
structure FrameData (O : AnchoredOutput seed) where
  windows : Windows O
  layout : Layout windows
  carving : SlabLayout layout
  inclusions : SlabInclusions layout
  diagram : LegacySlabs carving
  Yrounded : ∀ i, RoundedInput (layout.Yplus i)
  Qrounded : ∀ i, RoundedInput (layout.Qplus i)
  Ystate : ∀ i, MorseState (Yrounded i).boundaryData
  Qstate : ∀ i, MorseState (Qrounded i).boundaryData
  Ynative : ∀ i, MorsePresentation (Ystate i)
  Qnative : ∀ i, MorsePresentation (Qstate i)
  basis : ∀ i, CarriedBasis windows i
  B : ∀ i, SlidBody (layout.Yplus i) (layout.B i) (Ynative i).core.canonical
  X : ∀ i, ReorderedBody (X := layout.X i) (B i) (Qnative i).core

/-- All open provenance and geometric checks on the same witnesses. E2 is
the actual `diagram` witness, whose type includes the three sevenfold diagrams. -/
structure FrameChecks {O : AnchoredOutput seed} (F : FrameData O) : Prop where
  e1Selection : E1Selection F.windows
  a1 : A1Target F.windows
  a2 : A2Target F.layout F.carving
  a3 : A3Target F.layout F.Yrounded F.Qrounded
  e2 : E2Incidence F.diagram
  b1 : B1Target F.layout F.inclusions
  b2Y : ∀ i, B2Target (F.Yrounded i) (F.Ystate i)
  b2Q : ∀ i, B2Target (F.Qrounded i) (F.Qstate i)
  b3aY : ∀ i, B3aTarget (F.Ynative i)
  b3aQ : ∀ i, B3aTarget (F.Qnative i)
  b3bY : ∀ i, B3bTarget (F.Ynative i)
  b3bQ : ∀ i, B3bTarget (F.Qnative i)
  c1 : C1Target F.windows F.basis
  c2 : ∀ i, C2Target (F.B i)
  rank : ∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three
  d1 : ∀ i, D1Target (F.layout.Z i) (F.X i)
  d2 : ∀ i, D2Target (F.X i)
  a4 : ∀ i, A4Target (F.B i).core (F.X i).core
  b4 : ∀ i, B4Target (F.B i).core (F.X i).core
  e1Between : ∀ i, E1Between F.windows i (F.B i).core (F.X i).core

/-- Named interface for the checks needed to assemble the raw blueprint. -/
def VerifiedFrame {O : AnchoredOutput seed} (F : FrameData O) : Prop := FrameChecks F

variable {O : AnchoredOutput seed}

theorem e1_first_strict {w : Windows O} (h : E1Selection w) : StrictMono w.first :=
  O.ends.selected.strict.comp h.1

/-- E3. Build the legacy blueprint and both R2.1 exports from the actual
geometric data, retaining the selected index and the carried basis. -/
def blueprint (F : FrameData O) (h : VerifiedFrame F) : BlueprintR21 O where
  raw :=
    { z := F.layout.Z
      B := F.layout.B
      X := F.layout.X
      slabCount := 6
      slabs := F.diagram.slabs
      Bhandles := fun i => (F.B i).core.relative23
      Xhandles := fun i => (F.X i).core.relative23
      B_in := fun i => (h.d1 i).1
      X_closed_carving := fun i => (h.d1 i).2.1
      B_boundary_zero := fun i => c2_boundary_zero (h.c2 i)
      B_pi1_lower := fun i => (c2_face_pi1 (h.c2 i)).1
      B_pi1_upper := fun i => (c2_face_pi1 (h.c2 i)).2
      X_pi1_lower := fun i => (h.d2 i).1
      X_pi1_upper := fun i => (h.d2 i).2
      tailIndex := F.windows.first
      tailIndex_strict := e1_first_strict h.e1Selection
      homology_basis := fun i => (F.basis i).basis.reindex (finCongr (h.rank i))
      deathSource := F.diagram.source
      deathTarget := F.diagram.target
      seven := F.diagram.seven }
  Bexport := fun i => (F.B i).core.exportR21 (h.a4 i).1
  Xexport := fun i => (F.X i).core.exportR21 (h.a4 i).2
  selectedIndex := F.windows.select
  selected_strict := h.e1Selection.1
  index_eq := fun _ => rfl

/-- E1. Exact provenance, indexed by the same selected H1 tails. -/
def tailProvenance (F : FrameData O) (h : VerifiedFrame F) :
    ChunkTailProvenanceR21 (blueprint F h) where
  low := F.windows.low
  high := F.windows.high
  low_lt := fun i => by
    have hn := (h.e1Selection.2.2.1 i).1
    have hm := (h.e1Selection.2.2.1 i).2.1
    have ⟨hl, hh⟩ := h.e1Selection.2.2.2.1 i
    omega
  low_unbounded := h.e1Selection.2.2.2.2
  B_between := fun i => (h.e1Between i).1
  X_between := fun i => (h.e1Between i).2

theorem frame_morseProvenance (F : FrameData O) (h : VerifiedFrame F) :
    chunkMorseProvenanceTargetR21 (blueprint F h) :=
  ⟨h.b4, ⟨tailProvenance F h⟩⟩

theorem frame_slabConvention (F : FrameData O) (h : VerifiedFrame F) :
    slabConventionR21 (blueprint F h) :=
  ⟨⟨F.carving.collar, F.diagram.carved⟩⟩

theorem frame_inTail (F : FrameData O) (h : VerifiedFrame F) :
    inTailTarget5R21 (blueprint F h) := by
  refine ⟨tailProvenance F h, fun i => ⟨(h.e1Selection.2.2.2.1 i).1, ?_⟩⟩
  exact le_trans (le_of_lt ((h.e1Selection.2.2.1 i).1.trans
    (h.e1Selection.2.2.1 i).2.1)) (h.e1Selection.2.2.2.1 i).2

/-- The named C3 alternatives on the constructed blueprint. The literal case
is already known to imply the frozen R2.1 enlarged-pair statement. -/
def C3Target (B : BlueprintR21 O) : Prop :=
  classToTailTargetR21 B ∨ C3Literal B

/-- All the named leaves at one H1 output, with jointly chosen witnesses. -/
def H2LeavesAt (O : AnchoredOutput seed) : Prop :=
  ∃ (F : FrameData O) (h : VerifiedFrame F), C3Target (blueprint F h)

/-- The R2.1 quantifier is over every output at the same anchored realization. -/
def H2Leaves (seed : OriginalRealization U) : Prop :=
  ∀ O : AnchoredOutput seed, H2LeavesAt O

theorem h2TargetAt_of_leaves (h : H2LeavesAt O) :
    H2TargetR21At O := by
  obtain ⟨F, checks, hc⟩ := h
  let B := blueprint F checks
  exact ⟨B, hc.elim id (classToTailTargetR21_of_literal B), frame_morseProvenance F checks⟩

/-- The frozen H2 result at the one realization chosen at the H1–H6 entry. -/
theorem h2Target_of_leaves (seed : OriginalRealization U) (h : H2Leaves seed) :
    H2TargetR21 (anchoredOriginalRealization seed) :=
  fun O => h2TargetAt_of_leaves (h O)

/-- Same-output consumer. The existential comes from the lead-accepted H1
assembly, and H2 receives that very inhabitant of H1Output. -/
theorem h1_h2_of_leaves (seed : OriginalRealization U)
    (h3 : i3GeometryW (anchoredOriginalRealization seed))
    (h4 : i4GeometryWR21 (anchoredOriginalRealization seed))
    (h5 : i5GeometryW (anchoredOriginalRealization seed))
    (h : H2Leaves seed) :
    ∃ O : AnchoredOutput seed, H2TargetR21At O := by
  obtain ⟨O⟩ := H1FC.h1Target_of_i3_i4_i5 seed h3 h4 h5
  exact ⟨O, h2Target_of_leaves seed h O⟩

/-- B2 reduction on the actual A3 germ. S4 and S5 are the accepted closed
leaves. The lead's repaired programme supplies a state for the B3 constructor. -/
theorem b2_exists_of_repaired_leaves {Z : RelTriad U} (A : RoundedInput Z)
    (h1 : B2S1R2 A.boundaryData) (h2 : B2S2 A.boundaryData)
    (h3 : B2S3R2 A.boundaryData) (h6 : B2S6R2 A.boundaryData)
    (h7 : B2S7R2 A.boundaryData) (h8 : B2S8R2 A.boundaryData)
    (hpi : Pi1Data Z) :
    ∃ S : MorseState A.boundaryData, B2Target A S :=
  b2R2_of_leaves A.boundaryData h1 h2 h3 literal_b2s4 b2s5_holds h6 h7 h8 A.admissible hpi

end Poincare4D.H2F
