import ActualRelativeAllCellAttachment
import RegularSublevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.TwoCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open OrderedInteriorSlabs NativeCriticalAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {c₁ c₂ η₁ η₂ : ℝ}
variable (A₁ : JointRoundings F c₁ η₁) (A₂ : JointRoundings F c₂ η₂)
  (J₁ : A₁.cut.adjunction≃ₜSublevelSpace g (c₁+A₁.b/4))
  (R : RegularTransport U g (c₁+A₁.b/4) (c₂-A₂.b/4))

/-- Only a definitional original-cut cast, not a change of the lower set. -/
def secondLowerCast : SublevelSpace g (c₂-A₂.b/4)≃ₜA₂.cut.lowerSet :=
  Homeomorph.setCongr (by ext x; change g x≤c₂-A₂.b/4 ↔ g x≤c₂-A₂.cut.δ; rw [A₂.cut_eq])

/-- The previous actual original quotient, through its actual regular-gap
transport, realizes the second original lower sublevel. -/
def previousRealization : A₁.cut.adjunction≃ₜA₂.cut.lowerSet :=
  J₁.trans (R.map.trans (secondLowerCast A₂))

theorem previousRealization_point (z : A₁.cut.adjunction) :
    (previousRealization A₁ A₂ J₁ R z).val=R.ambient (J₁ z).val := R.point (J₁ z)

/-- The complete original second attaching map, transported through the
previous realization inverse; no attaching region or end cell is omitted. -/
def secondAttaching : A₂.cut.face→A₁.cut.adjunction :=
  (previousRealization A₁ A₂ J₁ R).symm ∘ A₂.cut.attaching

abbrev twoCommonModel := AdjunctionSpace A₂.cut.inclusion (secondAttaching A₁ A₂ J₁ R)
abbrev firstCopy := adjunctionLower (i:=A₂.cut.inclusion) (secondAttaching A₁ A₂ J₁ R)
abbrev secondCellCopy := adjunctionCell A₂.cut.inclusion (secondAttaching A₁ A₂ J₁ R)

def toSecondAdjunction : twoCommonModel A₁ A₂ J₁ R≃ₜA₂.cut.adjunction :=
  adjunctionHomeoOfLowerEquiv A₂.cut.inclusion A₂.cut.attaching
    (previousRealization A₁ A₂ J₁ R).symm

theorem toSecondAdjunction_first (z : A₁.cut.adjunction) :
    toSecondAdjunction A₁ A₂ J₁ R (firstCopy A₁ A₂ J₁ R z)=
      A₂.cut.lowerCopy (previousRealization A₁ A₂ J₁ R z) := rfl

theorem toSecondAdjunction_second_cell (q : A₂.cut.cells) :
    toSecondAdjunction A₁ A₂ J₁ R (secondCellCopy A₁ A₂ J₁ R q)=A₂.cut.cellCopy q := rfl

variable (J₂ : A₂.cut.adjunction≃ₜSublevelSpace g (c₂+A₂.b/4))

def twoCommonUpperHomeomorph :
    twoCommonModel A₁ A₂ J₁ R≃ₜSublevelSpace g (c₂+A₂.b/4) :=
  (toSecondAdjunction A₁ A₂ J₁ R).trans J₂

theorem twoCommonUpper_first (z : A₁.cut.adjunction) :
    twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ (firstCopy A₁ A₂ J₁ R z)=
      J₂ (A₂.cut.lowerCopy (previousRealization A₁ A₂ J₁ R z)) := rfl

theorem twoCommonUpper_second_cell (q : A₂.cut.cells) :
    twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ (secondCellCopy A₁ A₂ J₁ R q)=
      J₂ (A₂.cut.cellCopy q) := rfl

/-- Literal quotient seam with the full ORIGINAL second attaching map. -/
theorem twoCommon_seam (q : A₂.cut.face) :
    firstCopy A₁ A₂ J₁ R (secondAttaching A₁ A₂ J₁ R q)=
      secondCellCopy A₁ A₂ J₁ R (A₂.cut.inclusion q) :=
  (adjunction_coherence _ _ q).symm

theorem secondAttaching_original_point (q : A₂.cut.face) :
    (previousRealization A₁ A₂ J₁ R (secondAttaching A₁ A₂ J₁ R q)).val=
      A₂.cut.allCellMap q.val := by
  change ((previousRealization A₁ A₂ J₁ R) ((previousRealization A₁ A₂ J₁ R).symm
    (A₂.cut.attaching q))).val=_
  rw [Homeomorph.apply_symm_apply]
  rfl
end Poincare4D.TwoCommonCriticalAttachments
