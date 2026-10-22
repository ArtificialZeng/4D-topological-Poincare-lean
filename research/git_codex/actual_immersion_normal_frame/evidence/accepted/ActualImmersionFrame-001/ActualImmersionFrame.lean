import ImmersionTube
import ChartDerivativeFrame
import ComplementaryPlaneExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual ambient straightening from native rank alone. CD's real complementary-plane
extension discharges the internal linear input; no complement or tube is a raw premise. -/
theorem immersion_chart_of_native_rank (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (x : ℂ) (himm : Injective (mfderiv IPlane JFour d x))
    (hint : JFour.IsInteriorPoint (d x)) : Nonempty (ImmersionChart d x) := by
  let e := nativeInteriorChart (d x)
  let A := fderiv ℝ (e ∘ d) x
  have hA : Injective A := chart_injective_derivative e d
    (mem_nativeInteriorChart_source (d x) hint) himm
  let E := ActualComplementaryPlane.productExtension
    (by simp [Ambient,Module.finrank_prod]) A hA
  exact immersion_chart_from_linear_extension d hd x hint E
    (ActualComplementaryPlane.productExtension_left _ A hA)

/-- Frozen original native target, including the actual continuous normal sections and
pointwise quotient basis of inverse-chart vertical derivatives. -/
theorem immersionNormalFrameTarget_holds : immersionNormalFrameTarget := by
  intro X _ _ _ _ d hd x himm hint
  obtain ⟨C⟩ := immersion_chart_of_native_rank d hd x himm hint
  exact immersion_frame_from_chart hd C

#print axioms immersionNormalFrameTarget_holds
end Poincare4D.ActualImmersionNormalFrame
