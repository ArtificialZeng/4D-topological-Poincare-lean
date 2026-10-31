import NormalGermFootTarget
import AnnularJetAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalGermFootInputs
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualSameGNormalInverseComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

/-- Differentiate on the real open old tube, restrict to its zero axis,
then evaluate the derivative vector (0,1). No map value at w=1 is used. -/
theorem normalGerm_smooth
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U) :
    ContDiffOn ℝ ∞ (normalGerm Dov) (germAnnulus Dov) := by
  have hd := (actual_xi_smooth Dov).fderiv_of_isOpen
    (isOpen_thickening.prod isOpen_ball) (m := ∞) (by simp)
  have ha : ContDiffOn ℝ ∞
      (fun z : ℂ => fderiv ℝ Dov.coordinates (z,0)) (germAnnulus Dov) := by
    apply hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    intro z hz
    exact ⟨hz,mem_ball_self Dov.placed.placed.child.radius_pos⟩
  have he := (ha.clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℂ => ((0:ℂ),(1:ℂ)))
      (germAnnulus Dov))).snd
  change ContDiffOn ℝ ∞
    (fun z : ℂ => ((fderiv ℝ Dov.coordinates (z,0)) (0,1)).2) (germAnnulus Dov)
  exact he

/-- Every actual annular normal block is invertible, so its value on the
nonzero real vector 1 is nonzero on the whole existing annulus. -/
theorem normalGerm_ne_zero
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    {z : ℂ} (hz : z∈germAnnulus Dov) : normalGerm Dov z≠0 := by
  have hi := normal_invertible isOpen_thickening
    Dov.placed.placed.child.radius_pos (actual_xi_smooth Dov) Dov.zero hz
    (actual_xi_native_invertible Dov z hz)
  obtain ⟨E,hE⟩ := hi
  change normalBlock Dov.coordinates z 1≠0
  rw [←hE]
  intro h
  apply (one_ne_zero : (1:ℂ)≠0)
  apply E.injective
  simp at h

/-- Literal SAME-Dov boundary evaluation agrees with the original actual
comparison reading, with its prescribed frame and integer unchanged. -/
theorem normalGerm_circle
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    {M : MarkedBoundaryFrame cap c beta}
    (D : NormalizedMarkedComparison cap P G c beta M) (theta : Circle) :
    normalGerm Dov (theta:ℂ)=(D.reading theta).val :=
  actual_normal_reading Dov D theta

/-- The original finite family includes both complete CLOSED source feet. -/
theorem wholeSourceFeet_compact : IsCompact (wholeSourceFeet G) := by
  let : Fintype P.representatives := P.representatives_finite.fintype
  apply isCompact_iUnion
  intro i
  exact ((isCompact_closedBall (0:ℂ) G.delta).image
    (continuous_const.add continuous_id)).union
    ((isCompact_closedBall (0:ℂ) G.delta).image
      (continuous_const.add continuous_id))

/-- Interior is supplied by both original source_interior fields, without
shrinking G.delta or discarding a representative. -/
theorem wholeSourceFeet_interior : wholeSourceFeet G⊆interior disk := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  rcases hi with hi|hi
  · exact (G.source_interior i).1 hi
  · exact (G.source_interior i).2 hi

/-- A complete foot lies in the open unit disk, hence cannot hit its circle. -/
theorem wholeSourceFeet_disjoint_circle :
    Disjoint (wholeSourceFeet G) (sphere (0:ℂ) 1) := by
  apply Set.disjoint_left.mpr
  intro z hz hs
  have hi := wholeSourceFeet_interior hz
  change z∈interior (closedBall (0:ℂ) 1) at hi
  rw [interior_closedBall (0:ℂ) (by norm_num : (1:ℝ)≠0)] at hi
  have hl := mem_ball.mp hi
  have he := mem_sphere.mp hs
  exact (ne_of_lt hl) he

end Poincare4D.ActualOriginalNormalGermFootInputs
#print axioms Poincare4D.ActualOriginalNormalGermFootInputs.normalGerm_smooth
#print axioms Poincare4D.ActualOriginalNormalGermFootInputs.wholeSourceFeet_compact
