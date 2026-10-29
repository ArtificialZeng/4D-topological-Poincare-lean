import SupportedCrossOverlapScalingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedCrossOverlapScaling
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualOriginalAttachingCollar ActualNativeCellCollapse

lemma tube_normal_scale_joint_continuous : Continuous
    (fun q : I × (ℂ × ℂ) => tubeNormalScale q.1 q.2) := by
  unfold tubeNormalScale
  fun_prop

lemma tube_normal_scale_start (p : ℂ × ℂ) : tubeNormalScale 0 p = p := by
  simp [tubeNormalScale]

lemma tube_normal_scale_finish (p : ℂ × ℂ) : tubeNormalScale 1 p = (p.1,0) := by
  simp [tubeNormalScale]

lemma tube_normal_scale_zero (t : I) (z : ℂ) : tubeNormalScale t (z,0) = (z,0) := by
  simp [tubeNormalScale]

lemma tube_normal_scale_source (t : I) (p : ℂ × ℂ) : (tubeNormalScale t p).1 = p.1 := rfl

/-- Actual contraction of the normal INPUT preserves any product with the SAME
source base and SAME radius; apply to the NEW common Loc domain. -/
lemma tube_normal_scale_product (O : Set ℂ) (r : ℝ) (t : I) :
    MapsTo (tubeNormalScale t) (O ×ˢ ball (0:ℂ) r) (O ×ˢ ball (0:ℂ) r) := by
  intro p hp
  refine ⟨hp.1,mem_ball_zero_iff.mpr ?_⟩
  have hn : ‖(1-(t:ℝ)) • p.2‖ ≤ ‖p.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact mul_le_of_le_one_left (norm_nonneg p.2) (by linarith [t.property.1])
  exact hn.trans_lt (mem_ball_zero_iff.mp hp.2)

lemma normalScale_parameter_inclusion {eps eta eps' eta' : ℝ}
    (he : eps' ≤ eps) (hn : eta' ≤ eta) (t : I) (p : CollarParameters eps' eta') :
    normalScale t (parameterInclusion he hn p) =
      parameterInclusion he hn (normalScale t p) := rfl

lemma collarSource_normal_scale (c : ℂ) (r eps eta : ℝ) (t : I) (p : CollarParameters eps eta) :
    collarSource c r eps eta (normalScale t p) = tubeNormalScale t (collarSource c r eps eta p) := rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- currentCollarBundle changes only collar metadata. Its actual F/H/K/source
map is DEFINITIONALLY the original branch map at the SAME parameters. -/
lemma current_bundle_map_same (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (i : BranchIndex cap g S C) (eps eta : ℝ) (p : CollarParameters eps eta) :
    bundleMap (currentCollarBundle D B H Lold i) eps eta p =
      bundleMap (branchBundle D i (B i)) eps eta p := rfl

end Poincare4D.ActualSupportedCrossOverlapScaling
#print axioms Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_product
#print axioms Poincare4D.ActualSupportedCrossOverlapScaling.current_bundle_map_same
