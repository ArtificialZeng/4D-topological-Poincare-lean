import Poincare4D.PunctureLocalPrerequisites
import Mathlib.Topology.Compactness.Paracompact

/-! Countable locally finite covers by actual contractible precompact chart balls.
The basis-refinement theorem retains the basis members themselves. Thus no
arbitrary open refinement is mistaken for a contractible coordinate ball. -/

noncomputable section
set_option autoImplicit false

open Set Topology Metric Filter TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.PunctureNumerableCover

universe u

abbrev chartBall {n : ℕ} {X : Type u}
    (φ : EuclideanSpace ℝ (Fin n) → X) : Set X := φ '' ball 0 1

theorem chartBall_properties
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    (φ : EuclideanSpace ℝ (Fin n) → X) (hφ : IsOpenEmbedding φ) :
    IsOpen (chartBall φ) ∧ IsCompact (closure (chartBall φ)) ∧
      ContractibleSpace (chartBall φ) := by
  have hK : IsCompact (φ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image hφ.continuous
  have hsub : chartBall φ ⊆ φ '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hc : ContractibleSpace (chartBall φ) := by
    let : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact (hφ.isEmbedding.homeomorphImage (ball 0 1)).symm.contractibleSpace
  exact ⟨hφ.isOpenMap _ isOpen_ball, hK.closure_of_subset hsub, hc⟩

/-- The actual full-chart unit balls centered at `x` form a neighborhood basis. -/
theorem nhds_basis_chartBall
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    (𝓝 x).HasBasis
      (fun φ : EuclideanSpace ℝ (Fin n) → X => IsOpenEmbedding φ ∧ φ 0 = x)
      chartBall := by
  constructor
  intro U
  constructor
  · intro hU
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    obtain ⟨_, _, _, _, _, _, φ, hφ, hφx, hφW, _⟩ :=
      PunctureCWBridge.exists_precompact_contractible_chart_neighborhood (n := n) x hWo hxW
    exact ⟨φ, ⟨hφ, hφx⟩, (image_subset_range _ _).trans (hφW.trans hWU)⟩
  · rintro ⟨φ, ⟨hφ, hφx⟩, hφU⟩
    apply Filter.mem_of_superset ((hφ.isOpenMap _ isOpen_ball).mem_nhds ?_) hφU
    exact ⟨0, mem_ball_self zero_lt_one, hφx⟩

/-- A countable locally finite actual chart-ball cover. Compact closure and
contractibility are proved from the parametrizations, rather than assumed
for unspecified members of an arbitrary refinement. -/
theorem exists_countable_locallyFinite_chartBall_cover
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [SecondCountableTopology X] :
    ∃ (ι : Type u), Countable ι ∧
      ∃ φ : ι → EuclideanSpace ℝ (Fin n) → X,
        (∀ i, IsOpenEmbedding (φ i)) ∧
        (⋃ i, chartBall (φ i)) = univ ∧
        LocallyFinite (fun i => chartBall (φ i)) ∧
        LocallyFinite (fun i => closure (chartBall (φ i))) ∧
        ∀ i, IsOpen (chartBall (φ i)) ∧ IsCompact (closure (chartBall (φ i))) ∧
          ContractibleSpace (chartBall (φ i)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  let : SigmaCompactSpace X := inferInstance
  obtain ⟨ι, c, φ, hφ, hcover, hfinite⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis
      (nhds_basis_chartBall (n := n) (X := X))
  have hnonempty (i : ι) : (chartBall (φ i)).Nonempty :=
    ⟨c i, 0, mem_ball_self zero_lt_one, (hφ i).2⟩
  let : Encodable ι := hfinite.encodable hnonempty
  exact ⟨ι, inferInstance, φ, fun i => (hφ i).1, hcover, hfinite, hfinite.closure,
    fun i => chartBall_properties (φ i) (hφ i).1⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The exact original hypotheses produce this actual countable cover on every puncture. -/
theorem exists_puncture_chartBall_cover
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (ι : Type u), Countable ι ∧
      ∃ φ : ι → Euclidean4 → ({p}ᶜ : Set M),
        (∀ i, IsOpenEmbedding (φ i)) ∧
        (⋃ i, chartBall (φ i)) = univ ∧
        LocallyFinite (fun i => chartBall (φ i)) ∧
        LocallyFinite (fun i => closure (chartBall (φ i))) ∧
        ∀ i, IsOpen (chartBall (φ i)) ∧ IsCompact (closure (chartBall (φ i))) ∧
          ContractibleSpace (chartBall (φ i)) := by
  let := PunctureCWBridge.secondCountable_puncture h p
  let := PunctureCWBridge.punctureChartedSpace p
  exact exists_countable_locallyFinite_chartBall_cover (n := 4)

end Poincare4D.PunctureNumerableCover
