import ARCGlobalSeed
import ARCTargetCollar
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The given flow time is retained on the whole target axis germ. The first
coordinate has dimension four in the interior and three on either face. -/
theorem target_collar_on_supplied_axis {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) {R : Set (W U)} {ε : ℝ} (hε : 0 < ε)
    (C : HCLevelCollars N R ε) (ht : A.target ∈ R) :
    ∃ B : TargetCollar N A,
      (∀ s ∈ Ioo (-B.ε) (5*B.ε), (B.axis s).val = C.fflow (A.target,-s)) ∧
      (∀ w ∈ B.chart.source, w.val ∈ A.support ∧ (B.chart w).2 = N.c - N.ρ w.val) := by
  let q : St A := ⟨A.target,A.in_stratum ⟨1,A.path.target⟩⟩
  have hplacement : A.placement = .interior ∨ ∃ s : Side, A.placement = .half s := by
    cases hp : A.placement with
    | interior => exact Or.inl rfl
    | half s => exact Or.inr ⟨s,rfl⟩
    | mixed s => exact (A.not_mixed s hp).elim
  rcases hplacement with hp | ⟨s,hp⟩
  · obtain ⟨d,hd⟩ := native_interior_chart hp q
    exact target_collar_of_stratum_chart 4 (by decide) (by simp [Euclidean4,Disk])
      N A q rfl d hd hε C ht
  · have hc : ∃ d : NativeStratumChart A Euclidean4, q ∈ d.chart.source := by
      cases s with
      | bottom => exact native_bottom_chart hp q
      | top => exact native_top_chart hp q
    obtain ⟨d,hd⟩ := hc
    exact target_collar_of_stratum_chart 3 (by decide) (by simp [Euclidean4])
      N A q rfl d hd hε C ht

theorem target_collar_of_request {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) : Nonempty (TargetCollar N A) := by
  obtain ⟨R,_,hR,ε,hε,⟨C⟩⟩ := request_endpoint_collars N A
  obtain ⟨B,_,_⟩ := target_collar_on_supplied_axis N A hε C (hR (by simp))
  exact ⟨B⟩

/-- Both fields of the frozen SeedTarget are constructed from the request. -/
theorem seedTarget_holds : SeedTarget U := by
  intro X N A
  exact ⟨global_seed_of_request N A,target_collar_of_request N A⟩
end Poincare4D.H1.Handle.H1I2.ARCTransport
