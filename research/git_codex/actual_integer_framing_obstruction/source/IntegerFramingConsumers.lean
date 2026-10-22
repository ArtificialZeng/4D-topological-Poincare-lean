import ActualIntegerFraming

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerFramingObstruction
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
  (S : Set ℂ) (hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
  (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
  (hint : ∀ z∈S,JFour.IsInteriorPoint (d z)) (sigma : ActualBoundarySection d S E)

/-- Select the produced actual smooth frame and literal coordinate loop from ORIGINAL data. -/
def producedFramingData : ActualIntegerFramingData d hd S E sigma :=
  Classical.choice (actualIntegerFramingTarget_holds X d hd S hS E himm hint sigma)

/-- Explicit lifted-argument integer of the internally PRODUCED original-sigma coordinates. -/
def framingObstruction : ℤ :=
  integerWinding (producedFramingData d hd S hS E himm hint sigma).loop

theorem framingObstruction_endpoint :
    realArgument (producedFramingData d hd S hS E himm hint sigma).loop 1-
      realArgument (producedFramingData d hd S hS E himm hint sigma).loop 0=
      2*Real.pi*(framingObstruction d hd S hS E himm hint sigma : ℝ) :=
  realArgument_endpoint _

theorem framingObstruction_extension_iff :
    HasNonzeroExtension sigma ↔ framingObstruction d hd S hS E himm hint sigma=0 :=
  actual_extension_iff_integer_zero (producedFramingData d hd S hS E himm hint sigma)

/-- Exact ORIGINAL consumer: literal sigma coordinates in the actual smooth GLOBAL map,
a real argument endpoint winding, and genuine prescribed extension iff that integer is zero. -/
theorem exact_original_integer_framing_consumer :
    ∃ D : ActualIntegerFramingData d hd S E sigma,
      (∀ u : Circle,(D.loop u).val=
        (globalTrivialization D.coordinates
          ⟨⟨boundaryBase E u,D.coordinates.room.contains (boundaryBase E u).property⟩,sigma.value u⟩).2) ∧
      (realArgument D.loop 1-realArgument D.loop 0=
        2*Real.pi*(framingObstruction d hd S hS E himm hint sigma : ℝ)) ∧
      (HasNonzeroExtension sigma ↔ framingObstruction d hd S hS E himm hint sigma=0) := by
  let D:=producedFramingData d hd S hS E himm hint sigma
  refine ⟨D,?_,realArgument_endpoint D.loop,framingObstruction_extension_iff d hd S hS E himm hint sigma⟩
  intro u
  exact (D.loop_value u).trans (D.coordinate_restrict (boundaryBase E u) (sigma.value u))

/-- The actual extension is expanded, including its EXACT originally prescribed boundary values. -/
theorem exact_actual_extension_iff_integer_zero :
    (∃ tau : ∀ z : S,DiskNormalQuotient d z,
      Continuous (fun z : S=>(⟨z,tau z⟩ : NormalTotal d S)) ∧
      (∀ z : S,tau z≠0) ∧ ∀ u : Circle,tau (boundaryBase E u)=sigma.value u) ↔
      framingObstruction d hd S hS E himm hint sigma=0 :=
  framingObstruction_extension_iff d hd S hS E himm hint sigma

end Poincare4D.ActualIntegerFramingObstruction
