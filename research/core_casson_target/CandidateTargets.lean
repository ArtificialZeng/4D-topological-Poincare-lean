import Poincare4D.InfiniteBranchingBoundary
import Poincare4D.FiniteCorrectedOuterMark

/-!
# Core targets, not completed theorems

These definitions expose two falsifiable geometric obligations on the existing
quotients. No field assumes a homeomorphism, a disk embedding, or a reembedding.
In particular, a definition of a `Prop` below is NOT a proof of that proposition.

The finite obligation tests the proposed framing against actual marked handle
cancellation. The infinite obligation keeps exactly the interior and the open
root attaching region. Its identification with Freedman's arbitrary Casson
handles still requires a zero-framing/model comparison theorem. Accordingly it
is deliberately named `candidate`, not asserted as Freedman's Theorem 1.1.

Reference: Freedman (1982), Theorem 1.1, p. 361; definition and footnote 8,
pp. 393–395. The normal disk in the open 2-handle is OPEN.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CoreCassonTarget

open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkPorts (outerRadius)

abbrev Tree := FiniteBranchingPlumbingTower.LevelTree

/-- The existing `LevelTree` permits terminal vertices. A genuine infinite
Casson tree has a successor at every vertex. This is combinatorial input only. -/
def NoTerminalVertices (T : Tree) : Prop :=
  ∀ n (v : Fin (T.width n)), 0 < T.kinkCount n v

def rootKinks (T : Tree) : ℕ :=
  T.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex T)

abbrev OpenAttachingRegion (T : Tree) :=
  sphere (0 : Plane) (outerRadius (rootKinks T)) × ball (0 : Plane) normalRadius

/-- The genuine existing root marking, restricted to the OPEN normal disk. -/
def rootOpenMark (T : Tree) :
    C(OpenAttachingRegion T, InfiniteBranchingPlumbingTower.Limit T) :=
  (InfiniteBranchingPlumbingTower.Boundary.rootMark T).comp
    ⟨fun a => ⟨FiniteBranchingPlumbingTower.rootVertex T,
      a.1, ⟨a.2.val, ball_subset_closedBall a.2.property⟩⟩,
      continuous_sigmaMk.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩

/-- Delete all physical boundary EXCEPT the open root attaching region.
Neither the entire raw limit nor its full interior is the required pair. -/
def retainedSet (T : Tree) : Set (InfiniteBranchingPlumbingTower.Limit T) :=
  (InfiniteBranchingPlumbingTower.Boundary.physicalBoundaryLimit T)ᶜ ∪
    range (rootOpenMark T)

abbrev CandidateCassonSpace (T : Tree) := retainedSet T

def attachingMap (T : Tree) : C(OpenAttachingRegion T, CandidateCassonSpace T) :=
  ⟨fun a => ⟨rootOpenMark T a, Or.inr (mem_range_self a)⟩,
    (rootOpenMark T).continuous.subtype_mk _⟩

abbrev StandardOpenHandle (T : Tree) :=
  closedBall (0 : Plane) (outerRadius (rootKinks T)) × ball (0 : Plane) normalRadius

def standardAttachingMap (T : Tree) : C(OpenAttachingRegion T, StandardOpenHandle T) :=
  ⟨fun a => (⟨a.1.val, sphere_subset_closedBall a.1.property⟩, a.2),
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩

/-- The full PAIR conclusion: the entire homeomorphism must take the entire
attaching region onto the standard attaching region. No interior-only or
unmarked conclusion is substituted for it. This proposition is unproved. -/
def CandidatePairStandard (T : Tree) : Prop :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    h '' range (attachingMap T) = range (standardAttachingMap T)

/-- Stronger, parameter-preserving version, useful for checking framings.
This is NOT asserted to follow merely from Theorem 1.1's setwise pair statement. -/
def CandidateMarkedStandard (T : Tree) : Prop :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    ∀ a, h (attachingMap T a) = standardAttachingMap T a

/-- A concrete universal target on the actual existing quotients. UNPROVED.
Before calling it `cassonHandle_standard`, prove that these attachment maps
are the zero-framed maps of the geometric Casson-handle construction. -/
def candidate_cassonHandle_standard : Prop :=
  ∀ T : Tree, NoTerminalVertices T → CandidatePairStandard T

/-- Actual compact parent with a zero-kink child attached at every generator.
This uses the existing quotient and its existing attaching maps, not a model
defined to be a ball and not an abstract handle-cancellation certificate. -/
abbrev FilledParent {n : ℕ} (sign : Fin n → Bool) :=
  FiniteKinkActualChildren.Next sign (fun _ => 0) (fun _ => Fin.elim0)

abbrev StandardCompactHandle (n : ℕ) :=
  closedBall (0 : Plane) (outerRadius n) × closedBall (0 : Plane) normalRadius

/-- The first missing geometric framing test. Filling all generators must
give an ACTUAL ball-pair homeomorphism, agreeing on every point of the proposed
corrected outer solid torus. A winding-number computation alone is not this
statement. This is a candidate obligation, with no proof claimed. -/
def CandidateFiniteCancellation {n : ℕ} (sign : Fin n → Bool) : Prop :=
  ∃ h : FilledParent sign ≃ₜ StandardCompactHandle n,
    ∀ a : FiniteKinkPorts.OuterTorus n,
      h (FiniteKinkActualChildren.parentInclusion sign (fun _ => 0)
        (fun _ => Fin.elim0) (FiniteCorrectedOuterMark.correctedMark sign a)) =
      (⟨a.1.val, sphere_subset_closedBall a.1.property⟩, a.2)

/-- A proved diagnostic of the EXISTING quotient, on the entire solid torus.
Expressed using the corrected child marking, its parent attaching map includes
the positive marking twist. Killing the central loop does not remove this
parameter discrepancy. This proves no claim that either marking is Kirby zero. -/
theorem raw_attachment_on_corrected_mark {n : ℕ} (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    FiniteKinkActualChildren.childInclusion parentSign count childSign k
        (FiniteCorrectedOuterMark.correctedMark (childSign k) a) =
      FiniteKinkActualChildren.parentInclusion parentSign count childSign
        (FiniteKinkActualChildren.attachMap parentSign count k
          (FiniteCorrectedOuterMark.markingTwist (childSign k) a)) :=
  FiniteKinkMarkedAttachment.coherence childSign
    (FiniteKinkActualChildren.attachMap parentSign count) k
    (FiniteCorrectedOuterMark.markingTwist (childSign k) a)

end Poincare4D.CoreCassonTarget
