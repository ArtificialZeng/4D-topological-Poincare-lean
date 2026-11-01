import UnitSourcePolarMain
import HalfPlaneRetraction
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourceComplementRetraction
open Set Function Filter Metric Topology
abbrev Plane := ℝ × ℝ
abbrev UnitDisk := closedBall (0 : ℂ) 1
def rectangle : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2
def patchInterior : Set Plane := {q | 0<q.1 ∧ q.1<1 ∧ 0≤q.2 ∧ q.2<2}
def unchanged (P : OpenPartialHomeomorph Plane ℂ) : Set ℂ :=
  UnitDisk \ P '' patchInterior
def UnitComplement (P : OpenPartialHomeomorph Plane ℂ) : Set UnitDisk :=
  {z | z.val∉P '' patchInterior}
/-- Whole-domain retraction, transported through an ACTUAL partial source chart.
The whole rectangle and exact disk-side predicate are current source producers. -/
def unitSourceComplementRetractionTarget : Prop :=
  ∀ P : OpenPartialHomeomorph Plane ℂ,
    rectangle⊆P.source →
    (∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2) →
    ∃ R : UnitDisk → UnitComplement P,
      Continuous R ∧ ∀ z : UnitComplement P,R z.val=z
/-- Extends any actual equality-room coordinate comparison by the real retraction.
No invertible-matrix extension is a successful premise. -/
def unitSourceComparisonExtensionTarget : Prop :=
  ∀ (P : OpenPartialHomeomorph Plane ℂ),rectangle⊆P.source →
    (∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2) →
    ∀ (Y : Type) [TopologicalSpace Y] (U0 : Set ℂ) (g : ℂ → Y),
    ContinuousOn g U0 → unchanged P⊆U0 →
    ∃ f : ℂ → Y,ContinuousOn f UnitDisk ∧ EqOn f g (unchanged P) ∧
      f '' UnitDisk⊆g '' unchanged P
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComparisonExtensionTarget
