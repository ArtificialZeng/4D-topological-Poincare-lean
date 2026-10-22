import RelativeNormalTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- Exact smooth relative approximation on a genuine OPEN germ.
This constructs the function by smooth partition of unity, including exact
values at EVERY point of the specified closed set. -/
theorem smooth_relative_approximation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A U : Set ℂ) (hA : IsClosed A) (hU : IsOpen U) (hAU : A⊆U)
    (f g : ℂ→F) (hf : Continuous f)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,F) ∞ g U)
    (hfg : EqOn f g A) (ε : ℝ) (hε : 0<ε) :
    ∃ h : ℂ→F,ContMDiff IPlane 𝓘(ℝ,F) ∞ h ∧
      EqOn h g A ∧ ∀ z,dist (h z) (f z)<ε := by
  let t : ℂ→Set F := fun z => {v | (z∈A → v=g z) ∧ dist v (f z)<ε}
  have ht : ∀ z,Convex ℝ (t z) := by
    intro z
    by_cases hz : z∈A
    · convert (convex_singleton (g z)).inter (convex_ball (f z) ε) using 1
      ext v
      simp [t,hz,dist_comm]
    · have he : t z=ball (f z) ε := by
        ext v
        simp [t,hz,Metric.mem_ball]
      rw [he]
      exact convex_ball (f z) ε
  have hloc : ∀ z : ℂ,∃ W∈𝓝 z,∃ k : ℂ→F,
      ContMDiffOn IPlane 𝓘(ℝ,F) ∞ k W ∧ ∀ y∈W,k y∈t y := by
    intro z
    by_cases hz : z∈A
    · have hgz : ContinuousAt g z :=
        (hg.contMDiffAt (hU.mem_nhds (hAU hz))).continuousAt
      have he : dist (g z) (f z)<ε := by rw [hfg hz,dist_self];exact hε
      have hdist : ContinuousAt (fun y => dist (g y) (f y)) z := hgz.dist hf.continuousAt
      have hn : {y | dist (g y) (f y)<ε}∈𝓝 z :=
        hdist.preimage_mem_nhds (isOpen_Iio.mem_nhds he)
      refine ⟨U ∩ {y | dist (g y) (f y)<ε},
        inter_mem (hU.mem_nhds (hAU hz)) hn,g,hg.mono inter_subset_left,?_⟩
      intro y hy
      exact ⟨fun _ => rfl,hy.2⟩
    · have hdist : ContinuousAt (fun y => dist (f z) (f y)) z := continuousAt_const.dist hf.continuousAt
      have hn : {y | dist (f z) (f y)<ε}∈𝓝 z :=
        hdist.preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by simpa using hε))
      refine ⟨Aᶜ ∩ {y | dist (f z) (f y)<ε},
        inter_mem (hA.isOpen_compl.mem_nhds hz) hn,fun _ => f z,contMDiffOn_const,?_⟩
      intro y hy
      exact ⟨fun h => (hy.1 h).elim,hy.2⟩
  obtain ⟨h,hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local IPlane ht (n:=(⊤:ℕ∞)) hloc
  exact ⟨h,h.contMDiff,fun z hz=>(hh z).1 hz,fun z=>(hh z).2⟩

end Poincare4D.ActualRelativeNormalCoordinates
