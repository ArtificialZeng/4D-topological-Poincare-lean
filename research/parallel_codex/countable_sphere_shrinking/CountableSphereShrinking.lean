import Poincare4D.AlternatingShrinking
import Poincare4D.RelativeSphereShrinking
import DifferentialGeometry.Topology.Manifold.EuclideanCellCover
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The actual countable-null input in Freedman section 6 supplies the existing
sphere shrinking theorem's flat-cell premise. The missing geometric design,
gap quotient, and its actual beta map are not constructed by this file. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.CountableSphereShrinking
universe u v

/-- A countable obstacle in a topological four-manifold admits actual collared
flat cells with boundaries avoiding the whole obstacle. -/
theorem hasFlatCellNeighborhoods_of_countable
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
theorem countable_singularValues_of_finite_largeFiberValues
    {X : Type u} {Y : Type v} [MetricSpace X] (f : X → Y)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite) :
    (SingularValues f).Countable := by
  rw [singularValues_eq_iUnion_largeFiberValues]
  exact Set.countable_iUnion fun n => (hnull _ (by positivity)).countable

/-- The countable-null formulation used at Freedman section 6's beta map.
Nowhere density is retained as a separate, genuine hypothesis. -/
theorem nearHomeomorphism_of_finite_largeFiberValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite)
    (hND : IsNowhereDense (SingularValues f)) : NearHomeomorphism f :=
  nearHomeomorphism_of_flat_singularValues f hf hfsurj
    (hasFlatCellNeighborhoods_of_countable
      (countable_singularValues_of_finite_largeFiberValues f hnull)) hND

/-- The same input feeds the already proved relative theorem, preserving the
original map over a closed regular target set such as the protected collar. -/
theorem exists_homeomorph_fixing_closed_of_finite_largeFiberValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite)
    (hND : IsNowhereDense (SingularValues f))
    {C : Set DiagramSphere} (hC : IsClosed C)
    (hregular : Disjoint C (SingularValues f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : DiagramSphere ≃ₜ DiagramSphere,
      (∀ x, dist (f x) (e x) < ε) ∧ ∀ x, f x ∈ C → e x = f x :=
  exists_homeomorph_approximating_flat_singularValues_fixing_closed f hf hfsurj
    (hasFlatCellNeighborhoods_of_countable
      (countable_singularValues_of_finite_largeFiberValues f hnull)) hND hC hregular hε

end Poincare4D.CountableSphereShrinking
