import OriginalStationaryOpenGermTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData PrescribedLocalCornerPatch
open ActualOriginalStationarySourceChart ActualHalfDiskLensCoordinates
open ActualHalfDiskSmoothDomainExtension WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}

omit [T2Space X] in
/-- The actual selected source chart retains its full inverse-axis formula.
This strengthens the output of the previous compact source-chart construction. -/
theorem exists_original_source_open_axis (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
      (∀ t : ℝ, c.symm (t:ℂ) = γL ((t+1)/2)) ∧
      (∀ t : unitInterval, γL t ∈ c.source ∧ c (γL t) = ((2*(t:ℝ)-1:ℝ):ℂ)) := by
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γL := ribbon_source_smooth E.edges.F.P
  have hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t) :=
    ribbon_source_rank E.edges.F.P
  have hinj : InjOn γL (Icc (0:ℝ) 1) := by
    intro t ht u hu he
    have hv : A.arcs.pair.left ⟨t,ht⟩ = A.arcs.pair.left ⟨u,hu⟩ := by
      rw [A.arcs.left_agrees,A.arcs.left_agrees,← E.edges.F.left_arc,← E.edges.F.left_arc,he]
    exact congrArg Subtype.val (A.arcs.pair.left_injective hv)
  obtain ⟨D,haxis,hsource⟩ := exists_original_sphere_arc_chart γL hγ hr hinj
  let c := ((sphereModelChange (N:=CellBoundary 3)).symm.toPartialDiffeomorph.trans D.symm).trans
    stationaryClock.toPartialDiffeomorph
  refine ⟨c,?_,?_⟩
  · intro t
    change D ((t+1)/2,0) = γL ((t+1)/2)
    exact haxis ((t+1)/2)
  · intro t
    have hs : ((t:ℝ),0) ∈ D.source := hsource t t.property
    have ht : γL t ∈ D.target := (haxis t) ▸ D.map_source hs
    constructor
    · change (γL t ∈ Set.univ ∧ (sphereModelChange (N:=CellBoundary 3)).symm (γL t) ∈ D.target) ∧
        D.symm ((sphereModelChange (N:=CellBoundary 3)).symm (γL t)) ∈ Set.univ
      exact ⟨⟨mem_univ _,ht⟩,mem_univ _⟩
    · change stationaryClock (D.symm (γL t)) = _
      have hinv : D.symm (γL t) = ((t:ℝ),0) := by
        rw [← haxis t]
        exact D.left_inv hs
      exact (congrArg stationaryClock hinv).trans (stationaryClock_axis t)

end Poincare4D.ActualOriginalStationaryOpenGerm
