import H345Init
import H345Pairs
import H345Motion
import H2FCompareR2
import H7SUpper
import I4CRepairR22
import I2CClosure
import H1NeatLevel

/-! The dependent middle contract. The H2 frame, joint export, H3 package,
H4 returns, and H5 motion are all read at one anchored realization. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345

open OriginalCountableMorseDecomposition ProperCobordism Section10Skeleton
open H1 H1.Handle H1.Handle.H1F H1.Handle.I4C H2F H2R5 H3 H7S
open DifferentialGeometry.Topology TopChainTerminal
universe u

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def CharacteristicCompareLeaf {R : OriginalRealization U} {O : H1Output R}
    {B : BlueprintR21 O} (J : JointDraft B)
    (checks : JointChecks J) : Prop := CompareTargetR2 (jointOfChecks J checks)

structure H1LeavesR22 (seed : OriginalRealization U) : Prop where
  i3 : i3GeometryW (anchoredOriginalRealization seed)
  i4 : i4GeometryWR22 (anchoredOriginalRealization seed)
  i5 : i5GeometryW (anchoredOriginalRealization seed)

theorem h1Target_of_namedLeavesR22 (seed : OriginalRealization U) (h : H1LeavesR22 seed) :
    H1Target (anchoredOriginalRealization seed) :=
  h1Target_of_leaves _
    (improveTargets_of_geometry_R22 _
      (H1I2.R16.i2GeometryW_holds _) h.i3 h.i4 h.i5
      (anchoredOriginalRealization_stagesMeetFrontier seed))
    (neatLevelTarget_holds U)

variable {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}

/-- The exact H2 R2 witness. Keeping the H2 witness explicit lets H3–H5
continue a suitable supplied frame without a universal claim about all frames. -/
structure H2Read (O : AnchoredOutput seed) (labels : Diagram106Labels) where
  frame : FrameDataR2 O labels
  checked : VerifiedFrameR2 frame
  c3 : C3TargetR2 (blueprintR2 frame checked)

def H2Read.blueprint (C : H2Read O labels) : BlueprintR21 O :=
  blueprintR2 C.frame C.checked

theorem H2Read.h2Target (C : H2Read O labels) : H2TargetR21At O :=
  h2TargetAt_of_leaves_R2 ⟨C.frame, C.checked, C.c3⟩

theorem H2Read.checkedJoint (C : H2Read O labels) (J : JointDraft C.blueprint)
    (h : JointGeometricChecks J) : JointChecks J :=
  ⟨h, initLeaf_of_h2_checks C.frame C.checked, pairsLeaf_of_support J h.support⟩

/-- The joint export retains the named H2 checks. H3 supplies its package
at that joint export. H4 retains Rows 8 and 10 at the chosen placements.
H5 supplies Row 11 motion and the full H6 port laws on those same charts. -/
structure H345Certificate (C : H2Read O labels) where
  joint : JointDraft C.blueprint
  jointChecks : JointGeometricChecks joint
  characteristicCompare : CharacteristicCompareLeaf joint (C.checkedJoint joint jointChecks)
  h3 : PackageR4 C.blueprint (jointOfChecks joint (C.checkedJoint joint jointChecks))
  h4 : H4ReadR4 h3.toR3
  h5 : H5ReadR4 h3.toR3 h4
  whole : LiveWholeMotionLeaf h5

def H345Leaves (C : H2Read O labels) : Prop := Nonempty (H345Certificate C)

def H345AfterH2 (O : AnchoredOutput seed) (labels : Diagram106Labels) : Prop :=
  H2LeavesAtR2 O labels → ∃ C : H2Read O labels, H345Leaves C

def H345LeafContract (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, H345AfterH2 O labels

variable {C : H2Read O labels}

theorem H345Certificate.h3Hypotheses (I : H345Certificate C) :
    Hypotheses C.blueprint :=
  ⟨C.c3, frame_morseProvenanceR2 C.frame C.checked, I.jointChecks.middle,
    frame_slabConventionR2 C.frame C.checked⟩

theorem H345Certificate.h3Target (I : H345Certificate C) :
    H3TargetAtR4 C.blueprint (jointOfChecks I.joint (C.checkedJoint I.joint I.jointChecks)) := ⟨I.h3⟩

theorem H345Certificate.h4Target (I : H345Certificate C) : H4LeafR4 I.h3.toR3 := ⟨I.h4⟩

theorem H345Certificate.h5Target (I : H345Certificate C) : H5LiveLeaf I.h4 := ⟨I.h5, I.whole⟩

def H345Certificate.anchored (I : H345Certificate C) : AnchoredH56 seed where
  ends := O.ends
  blueprint := C.blueprint.core
  middle := I.h3.toR3.T
  normalized := I.h3.toR3.N
  configuration := I.h3.toR3.C
  towers := I.h3.toR3.X
  requests := I.h3.toR3.J
  returned := I.h4.returns
  motion := I.h5.motion
  action := I.h5.toPortComplex I.whole (whitneyFormula_of_read I.h5)
  live := I.h5.toPortR4 I.whole (jointOfChecks I.joint (C.checkedJoint I.joint I.jointChecks)).cellular

/-- Choose the middle certificate before taking the port. It exposes the
whole-motion proof on the same action read by the anchored consumer. -/
theorem anchoredH56_of_leaves (seed : OriginalRealization U) (labels : Diagram106Labels)
    (h1 : H1LeavesR22 seed) (h2 : H2LeavesR2 seed labels) (h345 : H345LeafContract seed labels) :
    ∃ (O : AnchoredOutput seed) (C : H2Read O labels) (I : H345Certificate C)
      (A : AnchoredH56 seed), A = I.anchored ∧ Hypotheses C.blueprint ∧ LiveWholeMotionLeaf I.h5 := by
  obtain ⟨O⟩ := h1Target_of_namedLeavesR22 seed h1
  obtain ⟨C, ⟨I⟩⟩ := h345 O (h2 O)
  exact ⟨O, C, I, I.anchored, rfl, I.h3Hypotheses, I.whole⟩

/-- H67 chooses leaves on a compatible H345 certificate of the same H1 output.
This is a continuation of the existential middle witness, so it need not
succeed on every other middle certificate. -/
def H67AfterH345 (O : AnchoredOutput seed) (labels : Diagram106Labels) : Prop :=
  (∃ C : H2Read O labels, H345Leaves C) →
    ∃ (C : H2Read O labels) (I : H345Certificate C), H67Leaves I.anchored.source

def H67LeafContract (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, H67AfterH345 O labels

def OnOwnRealizations (leaf : ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, OriginalRealization U → Prop) : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    ∀ (hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    ∀ (U : Opens ({p}ᶜ : Set N)) (seed : OriginalRealization U), leaf seed

def OwnH1LeavesR22 : Prop := OnOwnRealizations H1LeavesR22

def OwnH2LeavesR2 (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H2LeavesR2 seed labels

def OwnH345Leaves (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H345LeafContract seed labels

def OwnH67Leaves (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H67LeafContract seed labels

theorem poincare_of_all_named_leaves (labels : Diagram106Labels)
    (h1 : OwnH1LeavesR22) (h2 : OwnH2LeavesR2 labels) (h345 : OwnH345Leaves labels)
    (h67 : OwnH67Leaves labels) : H9Target.{u} := by
  apply poincare_of_anchoredLeaves
  intro N _ _ _ hN p c hc U seed
  obtain ⟨O, C, I, _A, _heq, _h3Hypotheses, _motion⟩ := anchoredH56_of_leaves seed labels
    (h1 N hN p c hc U seed) (h2 N hN p c hc U seed) (h345 N hN p c hc U seed)
  obtain ⟨_C, J, hJ⟩ := h67 N hN p c hc U seed O ⟨C, ⟨I⟩⟩
  exact ⟨J.anchored, hJ⟩

end Poincare4D.H345
