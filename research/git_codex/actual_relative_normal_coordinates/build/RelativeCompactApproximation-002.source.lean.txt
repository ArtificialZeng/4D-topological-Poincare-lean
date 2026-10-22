import RelativeSmoothApproximation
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



/-- Relative smoothing needs only continuity ON the closed source, not a
pre-existing continuous extension outside the actual disk. -/
theorem smooth_relative_approximation_on_closed
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K A U : Set ℂ) (hK : IsClosed K) (hA : IsClosed A) (hU : IsOpen U)
    (hAK : A⊆K) (hAU : A⊆U) (f g : ℂ→Z) (hf : ContinuousOn f K)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,Z) ∞ g U) (hfg : EqOn f g A)
    (ε : ℝ) (hε : 0<ε) :
    ∃ h : ℂ→Z,ContMDiff IPlane 𝓘(ℝ,Z) ∞ h ∧ EqOn h g A ∧
      ∀ z∈K,dist (h z) (f z)<ε := by
  let t : ℂ→Set Z := fun z=>{v | (z∈A → v=g z) ∧ (z∈K → dist v (f z)<ε)}
  have ht : ∀ z,Convex ℝ (t z) := by
    intro z
    by_cases hk : z∈K
    · by_cases ha : z∈A
      · convert (convex_singleton (g z)).inter (convex_ball (f z) ε) using 1
        ext v
        simp [t,ha,hk,Metric.mem_ball]
      · have he : t z=ball (f z) ε := by ext v;simp [t,ha,hk,Metric.mem_ball]
        rw [he]
        exact convex_ball _ _
    · have ha : z∉A := fun hz=>hk (hAK hz)
      simpa [t,ha,hk] using (convex_univ : Convex ℝ (univ:Set Z))
  have hloc : ∀ z : ℂ,∃ W∈𝓝 z,∃ k : ℂ→Z,
      ContMDiffOn IPlane 𝓘(ℝ,Z) ∞ k W ∧ ∀ y∈W,k y∈t y := by
    intro z
    by_cases hk : z∈K
    · by_cases ha : z∈A
      · have hgz := (hg.contMDiffAt (hU.mem_nhds (hAU ha))).continuousAt
        have hdist : ContinuousWithinAt (fun y=>dist (g y) (f y)) K z :=
          hgz.continuousWithinAt.dist (hf z hk)
        have he : dist (g z) (f z)<ε := by rw [hfg ha,dist_self];exact hε
        have hn : {y | dist (g y) (f y)<ε}∈𝓝[K] z :=
          hdist (isOpen_Iio.mem_nhds he)
        obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
        refine ⟨U∩V,inter_mem (hU.mem_nhds (hAU ha)) hV,g,hg.mono inter_subset_left,?_⟩
        intro y hy
        exact ⟨fun _=>rfl,fun hyK=>hsub ⟨hy.2,hyK⟩⟩
      · have hdist : ContinuousWithinAt (fun y=>dist (f z) (f y)) K z :=
          continuousWithinAt_const.dist (hf z hk)
        have hn : {y | dist (f z) (f y)<ε}∈𝓝[K] z :=
          hdist (isOpen_Iio.mem_nhds (by simpa using hε))
        obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
        refine ⟨Aᶜ∩V,inter_mem (hA.isOpen_compl.mem_nhds ha) hV,fun _=>f z,contMDiffOn_const,?_⟩
        intro y hy
        exact ⟨fun hyA=>(hy.1 hyA).elim,fun hyK=>hsub ⟨hy.2,hyK⟩⟩
    · refine ⟨Kᶜ,hK.isOpen_compl.mem_nhds hk,fun _=>0,contMDiffOn_const,?_⟩
      intro y hy
      exact ⟨fun hyA=>(hy (hAK hyA)).elim,fun hyK=>(hy hyK).elim⟩
  obtain ⟨h,hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local IPlane ht (n:=(⊤:ℕ∞)) hloc
  exact ⟨h,h.contMDiff,fun z hz=>(hh z).1 hz,fun z hz=>(hh z).2 hz⟩

end Poincare4D.ActualRelativeNormalCoordinates
