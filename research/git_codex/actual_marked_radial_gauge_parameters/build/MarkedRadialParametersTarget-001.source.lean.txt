import SameGMarkedGaugeGeometry
import RadialDirectionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedRadialGaugeParameters
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGMarkedRadialGauge
open ActualSameGNormalDiskRounding ActualParametricRadialShell

def clippedTime (t : ℝ) : ℝ := max 0 (min 1 t)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

def markedGaugeScale (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (base : MarkedGaugeBaseData Dov) (p : ℝ × ℂ) (u : Circle) : ℝ :=
  1+clippedTime p.1*base.bump p.2*
    (‖circleNormalBlock Dov (direction p.2) u.val‖-1)

/-- Actual scale and actual geometry are retained, not supplied as successful
inputs. Bounds include one, allowing compact radial interpolation. -/
structure MarkedRadialParameters
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  base : MarkedGaugeBaseData Dov
  lower : ℝ
  upper : ℝ
  lower_pos : 0<lower
  lower_le_one : lower≤1
  one_le_upper : 1≤upper
  ordered : lower≤upper
  joint_scale : Continuous (fun q : (ℝ × ℂ) × Circle => markedGaugeScale Dov base q.1 q.2)
  bounds : ∀ (p : ℝ × ℂ) (u : Circle),
    lower≤markedGaugeScale Dov base p u ∧ markedGaugeScale Dov base p u≤upper
  initial : ∀ (z : ℂ) (u : Circle),markedGaugeScale Dov base (0,z) u=1
  outside_support : ∀ (t : ℝ) (z : ℂ) (u : Circle),z∉tsupport base.bump →
    markedGaugeScale Dov base (t,z) u=1
  on_circle : ∀ (t : ℝ) (theta u : Circle),
    markedGaugeScale Dov base (t,theta.val) u=
      (1-clippedTime t)+clippedTime t*‖circleNormalBlock Dov theta u.val‖
  clipped_on_unit : ∀ t∈Icc (0:ℝ) 1,clippedTime t=t

def markedRadialParametersTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (MarkedRadialParameters Dov)

end Poincare4D.ActualMarkedRadialGaugeParameters
#print axioms Poincare4D.ActualMarkedRadialGaugeParameters.markedRadialParametersTarget
