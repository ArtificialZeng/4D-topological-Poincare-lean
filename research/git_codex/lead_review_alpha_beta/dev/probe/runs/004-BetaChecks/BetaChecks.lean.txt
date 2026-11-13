import ActualBetaCommonQuotientTarget
import Lean
set_option autoImplicit false
noncomputable section
open Set Function Topology Metric
open Poincare4D Poincare4D.ActualBetaDesign Poincare4D.PlacementContract
open Poincare4D.FiniteBranchingPlumbingTower
namespace IndependentBetaReview
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentation D)

-- A degenerate image replacement still satisfies every raw presentation field.
def fullDesign : BetaPresentation D :=
  {B with design := univ
          design_closed := isClosed_univ
          frontier_in_design := subset_univ _
          negative_in_design := subset_univ _
          disk_in_design := by intro n z; trivial
          collar_in_design := by intro x; trivial}
example : (fullDesign B).openDesign = univ := by ext x; rfl
example : (fullDesign B).support = ⋃ n : ℕ, range (B.disk n) := by
  haveI : IsEmpty (fullDesign B).Unexplored := ⟨by
    rintro ⟨x,hx⟩
    exact hx (show x ∈ (fullDesign B).openDesign from trivial)⟩
  have hempty : (⋃ x : (fullDesign B).Unexplored, (fullDesign B).bareGap x) = ∅ := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := mem_iUnion.mp hz
      exact isEmptyElim x
    · intro hz; exact hz.elim
  rw [BetaPresentation.support,hempty,empty_union]
  rfl

-- Separation forces the quotient to preserve all collar point labels.
theorem collar_injective (h : betaCollarSeparationTarget B) : Injective (fun x => B.q (B.collar x)) := by
  intro x y he
  apply B.collar_embedding.injective
  exact B.singleton_off_support (fun hs => Set.disjoint_left.mp h (mem_range_self x) hs) he
example (x : ThreadingContract.OpenCollar T B.cut) (n : ℕ) (z : Disk)
    (he : B.collar x = B.disk n z) : ¬ betaCollarSeparationTarget B := by
  intro h
  have hs : B.collar x ∈ B.support := by
    change B.collar x ∈ (⋃ y : B.Unexplored, B.bareGap y) ∪ ⋃ m : ℕ, range (B.disk m)
    exact Or.inr (mem_iUnion.mpr ⟨n,⟨z,he.symm⟩⟩)
  exact Set.disjoint_left.mp h (mem_range_self x) hs

-- Identification forces an injective design-collar map, an unrecorded necessary input.
theorem designCollar_injective {Phi Y : Type} [TopologicalSpace Phi] [TopologicalSpace Y]
    (f : C(Phi,Y)) (c : C(ThreadingContract.OpenCollar T B.cut,Phi))
    (h : actualBetaDesignIdentificationTarget B f c) : Injective c := by
  obtain ⟨g,hg,himage,hcollar,r,hr⟩ := h
  intro x y he
  apply B.collar_embedding.injective
  rw [← hcollar x,← hcollar y,he]

-- A quotient-space realization does not itself provide recognition of X.
#check BetaPresentation.quotient_q
#check BetaPresentation.q_eq_iff
#check BetaPresentation.compact_frontier_singleton
#check BetaPresentation.sphere_infty_singleton
#check actualBetaDesignIdentificationTarget
#check actualBetaToCommonQuotientTarget
#check CollarEndpoint.CommonQuotientInput
#print axioms collar_injective
#print axioms designCollar_injective
end IndependentBetaReview
