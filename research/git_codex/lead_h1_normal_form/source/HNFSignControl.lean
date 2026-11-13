import HNFSignScalar
import HNFSignTubeFacts
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- HA0c sign control from the frozen site and adapted tube fields, with no added hypotheses. -/
theorem hnf_signControlTarget_holds : hnf_signControlTarget U := by
  intro X N j S O C T i
  let Z := HNFnormalDomain (S i).placement (S i).k
  let f := N.ρ ∘ T.tube i
  have hnm : ∀ s, (S i).placement ≠ .mixed s := (S i).placement_ne_mixed
  have hreg : HNFsignRegion (E := Disk (S i).k) Z = modelRegion (S i).placement (S i).k :=
    HNFsignRegion_model _ _ hnm
  obtain ⟨hcore,hatt⟩ := HNFcoreDom_nonMixed (S i).placement (S i).k hnm
  have hZ : (0 : Disk (5-(S i).k)) ∈ Z := HNFnormalDomain_zero _ _
  have hf : ContDiffOn ℝ ∞ f (HNFsignRegion (E := Disk (S i).k) Z) := by
    rw [hreg]
    exact HNFtube_scalar_smooth T i
  have hu : UniqueDiffOn ℝ (HNFsignRegion (E := Disk (S i).k) Z) := by
    rw [hreg]
    exact uniqueMDiffOn_iff_uniqueDiffOn.1
      (hnf_domainTarget_holds _ _ (S i).one_le (S i).le_two)
  have ht : ∀ θ : Disk (S i).k, ‖θ‖ = 1 →
      0 < fderivWithin ℝ f (HNFsignRegion (E := Disk (S i).k) Z) (θ,0) (θ,0) := by
    intro θ hθ
    rw [hreg]
    exact HNFtube_radial_positive T i θ hθ
  have hz : ∀ θ : Disk (S i).k, ‖θ‖ = 1 → ∀ z ∈ Z, ‖z‖ ≤ 40 → f (θ,z) = N.c := by
    intro θ hθ z hzZ hzn
    apply HNFadapted_level T i θ
    · rw [hatt]
      simpa using hθ
    · rw [← hreg]
      exact ⟨by rw [hθ]; norm_num,hzZ,hzn⟩
  have hn : ∀ x : Disk (S i).k, ‖x‖ < 1 → f (x,0) < N.c := by
    intro x hx
    have hxc : x ∈ coreDom (S i).placement (S i).k := by
      rw [hcore]
      simpa using hx.le
    change N.ρ (T.tube i (x,0)) < N.c
    rw [T.core i x hxc]
    exact HNFcore_negative (S i) hxc hx
  obtain ⟨a,ha,ha1,b,hb,hsign⟩ := HNFsign_scalar hZ N.c hf hu ht hz hn
  refine ⟨{
    a := a
    b := b
    a_pos := ha
    a_lt_one := ha1
    b_pos := hb
    sign := ?_ }⟩
  intro w hw hx hz
  have hw' : w ∈ HNFsignRegion (E := Disk (S i).k) Z := hreg.symm ▸ hw
  exact hsign w.1 w.2 hw'.2.1 hx hz

end Poincare4D.H1.Handle
