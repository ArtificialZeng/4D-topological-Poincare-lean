import BetaCompactCore
import DifferentialGeometry.Topology.Manifold.EuclideanCellCover
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped OnePoint
namespace Poincare4D.BetaSphereBridge
universe u v
/-- A countable obstacle in a topological four-manifold admits actual collared
flat cells with boundaries avoiding the whole obstacle. -/
theorem beta_flat_of_countable
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    {A : Set X} (hA : A.Countable) : HasFlatCellNeighborhoods A := by
  intro p _ U hU hpU
  obtain ⟨φ, hφ, hφ0⟩ :=
    DifferentialGeometry.Topology.exists_openEmbedding_euclidean_at (n := 4) p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hφ.continuous) 0
    (show φ 0 ∈ U by rwa [hφ0])
  let B : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖) '' (φ ⁻¹' A)
  have hB : B.Countable := (hA.preimage hφ.injective).image _
  obtain ⟨r, hr, hrB⟩ := (hB.dense_compl ℝ).inter_open_nonempty
    (Ioo (ε / 3) (ε / 2)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  have hr0 : 0 < r := by linarith [hr.1]
  let e := Homeomorph.smulOfNeZero r hr0.ne' (α := EuclideanSpace ℝ (Fin 4))
  refine ⟨φ ∘ e, hφ.comp e.isOpenEmbedding, ?_, ?_, ?_⟩
  · refine ⟨0, by simp, ?_⟩
    simpa [e] using hφ0
  · rintro y ⟨x, hx, rfl⟩
    apply hball
    rw [mem_ball_zero_iff]
    change ‖r • x‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have hx' := mem_closedBall_zero_iff.mp hx
    nlinarith [hr.2]
  · apply disjoint_left.mpr
    rintro y hy ⟨x, hx, rfl⟩
    apply hrB
    refine ⟨r • x, hy, ?_⟩
    change ‖r • x‖ = r
    rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp hx, mul_one]

/-- Finite large-fiber sets at every positive scale imply countably many
singular values, using the existing actual diameter filtration. -/
theorem beta_countable_of_finite_large
    {X : Type u} {Y : Type v} [MetricSpace X] (f : X → Y)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite) :
    (SingularValues f).Countable := by
  rw [singularValues_eq_iUnion_largeFiberValues]
  exact Set.countable_iUnion fun n => (hnull _ (by positivity)).countable


/-- Exact application to the frozen explicit beta sphere quotient. It produces
uniform sphere approximants, not whole-space majorant recognition. -/
theorem beta_control_uniform
    {T : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData T}
    (B : ActualBetaDesign.BetaPresentation D) (hc : ActualBetaDesign.betaSphereControlTarget B) :
    ∃ (s : OnePoint B.Interior ≃ₜ DiagramSphere)
      (t : B.SphereQuotient ≃ₜ DiagramSphere) (C : Set DiagramSphere),
      IsClosed C ∧ Disjoint C (SingularValues (ActualBetaDesign.betaSphereMap B s t)) ∧
      ActualBetaDesign.betaSphereMap B s t (s ∞) ∈ C ∧
      (∀ x : B.Interior, x.val ∈ range B.collar →
        ActualBetaDesign.betaSphereMap B s t (s ↑x) ∈ C) ∧
      UniformRelative (ActualBetaDesign.betaSphereMap B s t) C := by
  obtain ⟨s,t,hnull,hND,C,hC,hreg,hinf,hcol⟩ := hc
  refine ⟨s,t,C,hC,hreg,hinf,hcol,?_⟩
  apply sphereUniform_holds _ _ _ hND C hC hreg
  · intro y
    obtain ⟨z,rfl⟩ := t.surjective y
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective z
    exact ⟨s w,by simp [ActualBetaDesign.betaSphereMap,ActualBetaDesign.BetaPresentation.sphereQ]⟩
  · exact beta_flat_of_countable (beta_countable_of_finite_large _ hnull)
end Poincare4D.BetaSphereBridge
