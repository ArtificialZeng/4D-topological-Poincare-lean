import CoordinateTransition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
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

theorem actualCoordinateTransition_original_boundary
    (D D' : ActualIntegerFramingData d hd S E sigma) (u : Circle) :
    actualCoordinateTransition D D' (boundaryBase E u) (D.loop u).val=(D'.loop u).val := by
  letI := D.disk_linear
  letI := D'.disk_linear
  have hz : boundaryBase E u∈D.diskCoordinates.baseSet := by rw [D.disk_baseSet];trivial
  have hz' : boundaryBase E u∈D'.diskCoordinates.baseSet := by rw [D'.disk_baseSet];trivial
  change (D'.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) hz')
      ((D.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) hz).symm (D.loop u).val)=_
  rw [D.loop_value,←D.diskCoordinates.linearEquivAt_apply (R:=ℝ) (boundaryBase E u) hz,
    LinearEquiv.symm_apply_apply,D'.diskCoordinates.linearEquivAt_apply]
  exact (D'.loop_value u).symm

/-- Literal scalar radial contraction stays inside the actual closed disk. -/
theorem radial_boundary_mem (t : I) (u : Circle) :
    (1-(t : ℝ)) • (u : ℂ) ∈ ClosedDisk := by
  change (1-(t : ℝ)) • (u : ℂ) ∈ closedBall (0 : ℂ) 1
  rw [mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  have hu : ‖(u : ℂ)‖=1 := mem_sphere_zero_iff_norm.mp u.property
  rw [hu,mul_one]
  linarith [t.property.1]

def closedBoundaryContraction : C(I × Circle,ClosedDisk) :=
  ⟨fun p=>⟨(1-(p.1 : ℝ)) • (p.2 : ℂ),radial_boundary_mem p.1 p.2⟩,
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩

/-- The actual disk contraction is transported through SAME source E. -/
def contractedBoundary (E : S ≃ₜ ClosedDisk) : C(I × Circle,S) :=
  ⟨fun p=>E.symm (closedBoundaryContraction p),
    E.symm.continuous.comp closedBoundaryContraction.continuous⟩

@[simp] theorem contractedBoundary_zero (E : S ≃ₜ ClosedDisk) (u : Circle) :
    contractedBoundary E (0,u)=boundaryBase E u := by
  simp [contractedBoundary,closedBoundaryContraction,boundaryBase]

@[simp] theorem contractedBoundary_one (E : S ≃ₜ ClosedDisk) (u : Circle) :
    contractedBoundary E (1,u)=diskCenter E := by
  simp [contractedBoundary,closedBoundaryContraction,diskCenter]

/-- The same originally prescribed sigma in the two coordinates is
homotoped through actual invertible fibre coordinate changes to the CONSTANT
center transition. No desired homotopy or signed formula is an input. -/
def actualCoordinateTransitionHomotopy
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    D'.loop.Homotopy (linearLoop (actualCoordinateTransition D D' (diskCenter E)) D.loop) where
  toFun p:=⟨actualCoordinateTransition D D' (contractedBoundary E p) (D.loop p.2).val,
    fun h=>(D.loop p.2).property
      ((actualCoordinateTransition D D' (contractedBoundary E p)).injective
        (h.trans (map_zero _).symm))⟩
  continuous_toFun:=((actualCoordinateTransition_continuous D D').comp
    ((contractedBoundary E).continuous.prodMk
      (continuous_subtype_val.comp (D.loop.continuous.comp continuous_snd)))).subtype_mk _
  map_zero_left:=by
    intro u
    apply Subtype.ext
    change actualCoordinateTransition D D' (contractedBoundary E (0,u)) (D.loop u).val=_
    rw [contractedBoundary_zero]
    exact actualCoordinateTransition_original_boundary D D' u
  map_one_left:=by
    intro u
    apply Subtype.ext
    change actualCoordinateTransition D D' (contractedBoundary E (1,u)) (D.loop u).val=_
    rw [contractedBoundary_one]
    rfl

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.actualCoordinateTransitionHomotopy
