import H2FStatementsR31
import H2FReadoutsR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle B2S
open CompactTriadInterface (triadModel)
open H1.Handle.H1F (anchoredOriginalRealization)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

section Chosen
variable {Z : RelTriad U} {A : RoundedInput Z} {MS : MorseState A.boundaryData}

theorem b3bTargetR31_holds (M : ChosenB3PresentationR31 MS) : B3bTargetR31 M :=
  ⟨M.opening_smooth,M.normalized,fun p hp => ⟨M.two_range p hp,M.two_centre p hp⟩,
    fun p hp => ⟨M.three_range p hp,M.three_centre p hp⟩⟩

theorem b3aTargetR31_iff (M : ChosenB3PresentationR31 MS) :
    B3aTargetR31 M ↔ NativeCutOnlyFootSupplyR31 M ∧ ChosenAfterMarksSupplyR31 M := by
  constructor
  · intro h
    constructor
    · intro p hp
      obtain ⟨E,_⟩ := h p hp
      exact nativeCutOnlyFoot_of_attached_R3 E
    · intro p hp
      obtain ⟨E,hE⟩ := h p hp
      exact hE ▸ sidedAfterMarks_of_attached_R3 E
  · rintro ⟨hf,hm⟩ p hp
    exact ⟨collaredAttachedCut_of_sidedAfter_R3 (M.cut p hp) (hf p hp) (hm p hp),rfl⟩

theorem positive_of_b2_R31 (h : B2Target A MS) (p : Crit MS) : B3PositiveR31 p := by
  simpa [B3PositiveR31] using h.1 p.val p.property

theorem no_critical_index_zero_R31 (h : B2Target A MS) (p : Crit MS) : Index MS p ≠ 0 := by
  rcases positive_of_b2_R31 h p with hp | hp <;> simp [hp]

/-- The initialization uses the named regular product and its marked faces. -/
def ChosenB3PresentationR31.initialProduct (M : ChosenB3PresentationR31 MS) :=
  M.core.canonical.triad.filtration.initialProduct

/-- The forgotten contract has exactly the original cuts and core on the
B2 domain. The B2 proof extends the cut family to the old signature. -/
def ChosenB3PresentationR31.toR3 (M : ChosenB3PresentationR31 MS) (h : B2Target A MS) :
    MorsePresentationR2 MS where
  cut p := M.cut p (positive_of_b2_R31 h p)
  core := M.core

theorem chosen_b3a_to_R3 (M : ChosenB3PresentationR31 MS) (h : B2Target A MS)
    (ha : B3aTargetR31 M) : B3aTargetR3 (M.toR3 h) := by
  intro p
  obtain ⟨E,_⟩ := ha p (positive_of_b2_R31 h p)
  exact ⟨E⟩

theorem chosen_b3b_to_R3 (M : ChosenB3PresentationR31 MS) (h : B2Target A MS) :
    B3bTargetR3 (M.toR3 h) := by
  refine ⟨⟨M.opening_smooth,M.normalized⟩,fun p => ⟨?_,?_⟩⟩
  · intro hp
    exact ⟨M.twoLabel p hp,M.two_range p hp,M.two_centre p hp⟩
  · intro hp
    exact ⟨M.threeLabel p hp,M.three_range p hp,M.three_centre p hp⟩

end Chosen

/-- Forget certificates while keeping the actual chosen cores, cuts and the
slid and reordered bodies definitionally fixed. -/
def FrameDataR31.toR3 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F) :
    FrameDataR3 L S push labels where
  faceMaps := F.faceMaps
  diagram := F.diagram
  Yrounded := F.Yrounded
  Qrounded := F.Qrounded
  Ystate := F.Ystate
  Qstate := F.Qstate
  Ynative i := (F.Ynative i).toR3 (h.b2Y i)
  Qnative i := (F.Qnative i).toR3 (h.b2Q i)
  basis := F.basis
  B := F.B
  X := F.X

private theorem checked_toR3 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F) :
    VerifiedFrameR3 (F.toR3 h) where
  labelsAdmissible := h.labelsAdmissible
  e1Selection := h.e1Selection
  consecutive := h.consecutive
  zOrientation := h.zOrientation
  a1 := h.a1
  a2 := h.a2
  a3 := h.a3
  e2 := h.e2
  b1 := h.b1
  b2Y := h.b2Y
  b2Q := h.b2Q
  b3aY i := chosen_b3a_to_R3 (F.Ynative i) (h.b2Y i) (h.b3aY i)
  b3aQ i := chosen_b3a_to_R3 (F.Qnative i) (h.b2Q i) (h.b3aQ i)
  b3bY i := chosen_b3b_to_R3 (F.Ynative i) (h.b2Y i)
  b3bQ i := chosen_b3b_to_R3 (F.Qnative i) (h.b2Q i)
  c1 := h.c1
  c2 := h.c2
  rank := h.rank
  d1 := h.d1
  d2 := h.d2
  a4 := h.a4
  b4 := h.b4
  e1Between := h.e1Between

def blueprintR31 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F) : BlueprintR21 O :=
  blueprintR3 (F.toR3 h) (checked_toR3 F h)

theorem frame_morseProvenanceR31 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F) :
    chunkMorseProvenanceTargetR21 (blueprintR31 F h) :=
  frame_morseProvenanceR3 (F.toR3 h) (checked_toR3 F h)

theorem frame_init_R31 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F) :
    ((blueprintR31 F h).raw.Bhandles 0).three = 0 :=
  frame_init_R3 (F.toR3 h) (checked_toR3 F h)

theorem frame_h3_hypotheses_R31 (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F)
    (hclass : C3TargetR2 (blueprintR31 F h)) (hmid : middleLevelRegularTarget (blueprintR31 F h)) :
    H3.Hypotheses (blueprintR31 F h) :=
  frame_h3_hypotheses_R3 (F.toR3 h) (checked_toR3 F h) hclass hmid

/-- The witnesses cannot choose a different layout, slabs or push. -/
def H2LeavesAtR31 (L : Layout w) (S : SlabLayout L) (push : ∀ i, SlabPushR2 S i)
    (labels : Diagram106Labels) : Prop :=
  ∃ (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F),
    C3TargetR2 (blueprintR31 F h)

theorem h2TargetAt_of_leaves_R31 (h : H2LeavesAtR31 L S push labels) :
    H2TargetR21At O := by
  obtain ⟨F,checked,hC3⟩ := h
  exact ⟨blueprintR31 F checked, hC3, frame_morseProvenanceR31 F checked⟩

/-- Fixed input families to be instantiated by the named corrected layout.
The existence in H2LeavesAtR31 supplies leaves on these fixed inputs only. -/
def H2LeavesR31 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O))
    (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i) : Prop :=
  ∀ O, H2LeavesAtR31 (layouts O) (slabs O) (pushes O) labels

theorem h2Target_of_leaves_R31 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O)) (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i)
    (h : H2LeavesR31 seed labels windows layouts slabs pushes) :
    H2TargetR21 (anchoredOriginalRealization seed) :=
  fun O => h2TargetAt_of_leaves_R31 (h O)

theorem h1_h2_of_leaves_R31 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O)) (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i)
    (h3 : i3GeometryW (anchoredOriginalRealization seed))
    (h4 : i4GeometryWR21 (anchoredOriginalRealization seed))
    (h5 : i5GeometryW (anchoredOriginalRealization seed))
    (h : H2LeavesR31 seed labels windows layouts slabs pushes) :
    ∃ O : AnchoredOutput seed, H2TargetR21At O := by
  obtain ⟨O⟩ := H1FC.h1Target_of_i3_i4_i5 seed h3 h4 h5
  exact ⟨O, h2Target_of_leaves_R31 seed labels windows layouts slabs pushes h O⟩

end Poincare4D.H2F
