import FramingNaturalityTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option trace.profiler true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

/-- Actual joint continuity on S×ℂ, using the SAME canonical quotient topology
and the two genuine original trivialization inverses. No GL-continuity
certificate is supplied as input. -/
theorem actualCoordinateTransition_continuous
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    Continuous (fun p : S × ℂ=>actualCoordinateTransition D D' p.1 p.2) := by
  letI := D.disk_linear
  letI := D'.disk_linear
  have hz (z : S) : z∈D.diskCoordinates.baseSet := by rw [D.disk_baseSet];trivial
  have hz' (z : S) : z∈D'.diskCoordinates.baseSet := by rw [D'.disk_baseSet];trivial
  have hinv : Continuous (fun p : S × ℂ=>
      (⟨p.1,D.diskCoordinates.symm p.1 p.2⟩ : NormalTotal d S)) :=
    D.diskCoordinates.continuousOn_symm.comp_continuous
    (continuous_id : Continuous (fun p : S × ℂ=>p))
    (fun p=>⟨hz p.1,mem_univ _⟩)
  have hcomp : Continuous (fun p : S × ℂ=>
      (D'.diskCoordinates ⟨p.1,D.diskCoordinates.symm p.1 p.2⟩).2) :=
    (D'.diskCoordinates.continuousOn.comp_continuous hinv
    (fun p=>D'.diskCoordinates.mem_source.mpr (hz' _))).snd
  apply hcomp.congr
  intro p
  change (D'.diskCoordinates ⟨p.1,D.diskCoordinates.symm p.1 p.2⟩).2=
    (D'.diskCoordinates.linearEquivAt ℝ p.1 (hz' _))
      ((D.diskCoordinates.linearEquivAt ℝ p.1 (hz _)).symm p.2)
  rw [D'.diskCoordinates.linearEquivAt_apply,D.diskCoordinates.linearEquivAt_symm_apply]

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.actualCoordinateTransition_continuous
