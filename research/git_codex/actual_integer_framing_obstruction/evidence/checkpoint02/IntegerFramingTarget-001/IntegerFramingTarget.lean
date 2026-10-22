import SmoothCoordinatesConsumers
import BoundaryExtension
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerFramingObstruction
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open DifferentialGeometry.Topology

abbrev Punctured := {z : ℂ // z≠0}
abbrev Turns := AddCircle (1 : ℝ)

def circleParameter : Turns ≃ₜ Circle := AddCircle.homeomorphCircle (T:=1) one_ne_zero

def normalizedValue (z : Punctured) : ℂ := z.val / (‖z.val‖ : ℂ)

/-- A genuine REAL argument lift with its integral endpoint winding, not a nullity test. -/
structure IntegerLoopData (c : C(Circle,Punctured)) where
  argument : C(I,ℝ)
  value : ℤ
  lift_phase : ∀ t : I,Complex.exp ((argument t : ℂ)*Complex.I)=
    normalizedValue (c (circleParameter ((t : ℝ) : Turns)))
  basepoint_phase : Complex.exp ((argument 0 : ℂ)*Complex.I)=normalizedValue (c 1)
  endpoint : argument 1-argument 0=2*Real.pi*value
  constant_independent : ∀ a : ℝ,(argument 1+a)-(argument 0+a)=2*Real.pi*value
  lift_independent : ∀ f : C(I,ℝ),
    (∀ t : I,Complex.exp ((f t : ℂ)*Complex.I)=
      normalizedValue (c (circleParameter ((t : ℝ) : Turns)))) →
    f 1-f 0=argument 1-argument 0
  null_iff : c.Nullhomotopic ↔ value=0

/-- Raw invariant-mathematics checkpoint, with an actual punctured-complex loop as input. -/
def integerLoopTarget : Prop := ∀ c : C(Circle,Punctured),Nonempty (IntegerLoopData c)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Exact original objects, the internally produced global smooth coordinates, and literal sigma. -/
structure ActualIntegerFramingData (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (E : S ≃ₜ ClosedDisk) (sigma : ActualBoundarySection d S E) where
  coordinates : SmoothNormalCoordinateData d hd S
  diskCoordinates : Trivialization ℂ (π ℂ (NormalFiber d S))
  disk_baseSet : diskCoordinates.baseSet=univ
  disk_linear : diskCoordinates.IsLinear ℝ
  coordinate_restrict : ∀ (z : S) (q : DiskNormalQuotient d z),
    (diskCoordinates ⟨z,q⟩).2=
      (globalTrivialization coordinates ⟨⟨z,coordinates.room.contains z.property⟩,q⟩).2
  loop : C(Circle,Punctured)
  loop_value : ∀ u,(loop u).val=(diskCoordinates ⟨boundaryBase E u,sigma.value u⟩).2
  winding : IntegerLoopData loop
  extension_iff : HasNonzeroExtension sigma ↔ winding.value=0

/-- SAME raw smooth d and compact genuine source disk, with independently prescribed sigma.
The homeomorphism supplies contractibility internally; no coordinates or zero obstruction are inputs. -/
def actualIntegerFramingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
    (_himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ActualBoundarySection d S E),Nonempty (ActualIntegerFramingData d hd S E sigma)

end Poincare4D.ActualIntegerFramingObstruction
