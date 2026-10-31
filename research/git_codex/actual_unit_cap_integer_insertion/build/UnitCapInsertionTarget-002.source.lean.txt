import UnitSourcePolarMain
import UnitPolarTwistTarget
import IntegerNegativeStrip

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualIntegerFrequencyTwistPatch ActualIntegerGlobalInsertionSpec
open ActualUnitSourcePolarCoordinates ActualUnitPolarTwistPatch
abbrev Plane := ActualUnitSourcePolarCoordinates.Plane
abbrev Four := ActualUnitPolarTwistPatch.Four
abbrev planeModel := ActualUnitSourcePolarCoordinates.planeModel

def sourceUnscale (epsilon : ℝ) (q : Plane) : Plane :=
  (1/2+(q.1-1/2)/epsilon,q.2/epsilon)

/-- Actual global cap obtained by an open-image paste, with unchanged germs
outside a genuine COMPACT footprint. No old whole-annulus framing is claimed. -/
structure UnitCapIntegerInsertionData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ) where
  D : SourcePolarData theta0 a
  commonBound : ℝ
  common_pos : 0<commonBound
  common_quarter : commonBound≤1/4
  uniform_source_fit : ∀ epsilon : ℝ,0<epsilon → epsilon<commonBound →
    ∀ q∈ClosedBoundaryTwistPatch.rectangle,sourceScale epsilon q∈D.chart.source
  P : UnitPolarTwistData E m (min caller commonBound)
  sourceChart : PartialDiffeomorph planeModel IPlane Plane ℂ ∞
  source_formula : ∀ q,sourceChart q=unitSource theta0 P.epsilon q
  source_domain : sourceChart.source=sourceScale P.epsilon ⁻¹' D.chart.source
  source_target : sourceChart.target=D.chart.target
  inverse_formula : ∀ z,sourceChart.symm z=sourceUnscale P.epsilon (D.chart.symm z)
  eta : ℝ
  eta_pos : 0<eta
  V : Set Plane
  open_V : IsOpen V
  rectangle_in : ClosedBoundaryTwistPatch.rectangle⊆V
  support_in : ActualGlobalBoundaryTwistInsertion.sourceSupport eta⊆V
  V_source : V⊆sourceChart.source
  V_physical : V⊆P.V
  cut_fit : ∀ q∈V,centeredScale P.epsilon (multiCut eta m q)∈E.chart.source
  cut_values_U : ∀ q∈V,E.chart (centeredScale P.epsilon (multiCut eta m q))∈U
  baseline : ∀ q∈V,physicalBaseline E P.epsilon q=cap (sourceChart q)
  source_disk_iff : ∀ q∈V,sourceChart q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2
  source_boundary_iff : ∀ q∈V,sourceChart q∈sphere (0 : ℂ) 1 ↔ q.2=0
  capNew : ℂ → X
  paste_formula : ∀ z,capNew z=
    if z∈sourceChart '' V then
      E.chart (centeredScale P.epsilon (multiCut eta m (sourceChart.symm z)))
    else cap z
  smooth : ContMDiff IPlane JFour ∞ capNew
  immersion : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour capNew z)
  attaching_circle : ∀ z∈sphere (0 : ℂ) 1,capNew z=cap z
  rectangle_formula : ∀ q∈ClosedBoundaryTwistPatch.rectangle,
    capNew (unitSource theta0 P.epsilon q)=physicalPatch E P.epsilon m q
  footprint_compact : IsCompact (sourceChart '' ActualGlobalBoundaryTwistInsertion.sourceSupport eta)
  footprint_inside : sourceChart '' ActualGlobalBoundaryTwistInsertion.sourceSupport eta⊆sourceChart '' V
  outside_value : ∀ z,z∉sourceChart '' ActualGlobalBoundaryTwistInsertion.sourceSupport eta → capNew z=cap z
  outside_germ : ∀ z,z∉sourceChart '' ActualGlobalBoundaryTwistInsertion.sourceSupport eta → capNew=ᶠ[𝓝 z] cap
  changed_in_U : ∀ z,capNew z≠cap z → capNew z∈U
  plateau_germ : ∀ q∈V,-eta/2<q.2 →
    capNew=ᶠ[𝓝 (sourceChart q)] (fun z=>physicalPatch E P.epsilon m (sourceChart.symm z))

/-- Only the old global smooth cap and its actual unit-disk immersion, the
actual polar room, integer and positive caller bound. No fit/inverse/paste or
modified immersion success premise is accepted. -/
def unitCapIntegerInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ),0<caller →
    Nonempty (UnitCapIntegerInsertionData E m caller)
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget
