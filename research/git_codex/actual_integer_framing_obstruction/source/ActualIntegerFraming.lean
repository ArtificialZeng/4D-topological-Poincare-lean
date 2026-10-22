import PuncturedWinding
import SourceDiskCoordinates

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

/-- A frozen output integer is forced to be the genuine lifted endpoint winding. -/
theorem IntegerLoopData.value_eq_integerWinding {c : C(Circle,Punctured)} (W : IntegerLoopData c) :
    W.value=integerWinding c := by
  apply Int.cast_injective (α:=ℝ)
  apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
  calc
    2*Real.pi*(W.value : ℝ)=W.argument 1-W.argument 0 := W.endpoint.symm
    _=realArgument c 1-realArgument c 0 := (W.lift_independent (realArgument c) (realArgument_phase c)).symm
    _=2*Real.pi*(integerWinding c : ℝ) := realArgument_endpoint c

/-- The actual integer obstruction for the original prescribed section.
All coordinates, source restriction and the genuine argument lift are internally produced. -/
theorem actualIntegerFramingTarget_holds : actualIntegerFramingTarget := by
  intro X _ _ _ _ d hd S hS E himm hint sigma
  letI : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  letI : ContractibleSpace S := E.contractibleSpace
  obtain ⟨B⟩ := actualSmoothNormalCoordinatesTarget_holds X d hd S hS himm hint
  let e:=diskTrivialization B
  have he : e.baseSet=univ := rfl
  have hl : e.IsLinear ℝ := diskTrivialization_linear B
  letI := hl
  have hc : Continuous (fun u : Circle=>(e ⟨boundaryBase E u,sigma.value u⟩).2) :=
    (e.continuousOn.comp_continuous sigma.continuous_value
      (fun u=>e.mem_source.mpr (by rw [he];trivial))).snd
  let c : C(Circle,Punctured) :=
    ⟨fun u=>⟨(e ⟨boundaryBase E u,sigma.value u⟩).2,
      coordinate_nonzero e he _ _ (sigma.nonzero u)⟩,hc.subtype_mk _⟩
  have hext : HasNonzeroExtension sigma ↔ c.Nullhomotopic := by
    rw [boundaryExtensionObstructionTarget_holds d S E e he hl sigma]
    constructor
    · rintro ⟨c',hc',hnull⟩
      have heq : c'=c := by
        apply ContinuousMap.ext
        intro u
        apply Subtype.ext
        exact hc' u
      exact heq ▸ hnull
    · intro hnull
      exact ⟨c,fun _=>rfl,hnull⟩
  obtain ⟨W⟩ := integerLoopTarget_holds c
  exact ⟨{
    coordinates:=B
    diskCoordinates:=e
    disk_baseSet:=he
    disk_linear:=hl
    coordinate_restrict:=diskTrivialization_restrict B
    loop:=c
    loop_value:=fun _=>rfl
    winding:=W
    extension_iff:=hext.trans W.null_iff }⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

/-- Actual extension, retaining exact sigma values, detects zero of the explicit winding. -/
theorem actual_extension_iff_integer_zero (D : ActualIntegerFramingData d hd S E sigma) :
    HasNonzeroExtension sigma ↔ integerWinding D.loop=0 := by
  rw [←D.winding.value_eq_integerWinding]
  exact D.extension_iff

/-- Vanishing is independent of the internally chosen global real frame;
no claim is made that the signed integer survives orientation reversal. -/
theorem integer_zero_coordinate_independent
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    integerWinding D.loop=0 ↔ integerWinding D'.loop=0 :=
  (actual_extension_iff_integer_zero D).symm.trans (actual_extension_iff_integer_zero D')

end Poincare4D.ActualIntegerFramingObstruction
