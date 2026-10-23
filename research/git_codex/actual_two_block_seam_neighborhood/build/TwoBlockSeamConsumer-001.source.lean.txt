import TwoBlockSeamMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Metric Topology Function ContinuousMap unitInterval
open ActualCorrectedChildCollar ActualParentPortCollar GlobalSelfPlumbing

/-- Concrete noncentral normal parameter in a one-kink child; not an empty-family check. -/
def oneKinkParameter : FiniteKinkPorts.OuterTorus 1 :=
  (⟨(8:ℂ),by norm_num [mem_sphere_zero_iff_norm,FiniteKinkPorts.outerRadius]⟩,
    ⟨((1:ℝ)/16:ℂ),by norm_num [mem_closedBall_zero_iff,normalRadius]⟩)

theorem oneKink_parameter_noncentral : (oneKinkParameter.2:Plane)≠0 := by
  norm_num [oneKinkParameter]

theorem oneKink_seam_open_neighborhood :
    IsOpen (seamMap (fun _:Fin 1=>false) (fun _:Fin 1=>true) 0 '' strictMiddle 1) ∧
    childInclusion (fun _:Fin 1=>false) (fun _:Fin 1=>true) 0
      (FiniteCorrectedOuterMark.correctedMark (fun _:Fin 1=>true) oneKinkParameter) ∈
        seamMap (fun _:Fin 1=>false) (fun _:Fin 1=>true) 0 '' strictMiddle 1 := by
  refine ⟨isOpen_seamMap_strict_image _ _ _,original_seam_mem _ _ _ _ ?_⟩
  norm_num [oneKinkParameter,normalRadius]

theorem full_original_zero_seam {n m : ℕ} (sign : Fin n→Bool) (childSign : Fin m→Bool)
    (k : Fin n) (a : FiniteKinkPorts.OuterTorus m) :
    seamMap sign childSign k (a,positiveTime 0)=
      parentInclusion sign childSign k (CoreFramedTubeBridge.explicitAttachMap sign (fun _=>m) k a) := by
  have ht : positiveTime 0=negativeTime 0 := Subtype.ext (by norm_num [positiveTime,negativeTime])
  rw [ht,seamMap_negative,parentCollar_zero]

#print axioms oneKink_seam_open_neighborhood
#print axioms full_original_zero_seam
end Poincare4D.ActualTwoBlockSeamNeighborhood
