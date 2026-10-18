import Poincare4D.BasicTopology
import DifferentialGeometry.Topology.Manifold.EuclideanCellCover
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Geometry.Manifold.HasGroupoid

/-! Actual local and metrization prerequisites for the puncture CW/ANR route.
The complete CW-type and Whitehead bridge is not supplied as a hypothesis or
conclusion. All puncture statements use the original benchmark assumptions. -/

noncomputable section

open scoped ContinuousMap

set_option autoImplicit false

namespace Poincare4D.PunctureCWBridge

open Set Topology Metric Filter TopologicalSpace
open DifferentialGeometry.Topology

universe u

/-- Actual relatively compact contractible open chart neighborhoods, with
closure inside the prescribed open neighborhood. The parametrization is an
actual open embedding of the full Euclidean model, not a supplied CW chart. -/
theorem exists_precompact_contractible_chart_neighborhood
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (x : X) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧ IsCompact (closure V) ∧
      ContractibleSpace V ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → X,
        IsOpenEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ U ∧ V = φ '' ball 0 1 := by
  let Uo : Opens X := ⟨U, hU⟩
  obtain ⟨ψ, hψ, hψx⟩ := exists_openEmbedding_euclidean_at (n := n) (M := Uo) ⟨x, hx⟩
  let φ : EuclideanSpace ℝ (Fin n) → X := Subtype.val ∘ ψ
  have hφ : IsOpenEmbedding φ := hU.isOpenEmbedding_subtypeVal.comp hψ
  have hφx : φ 0 = x := congrArg Subtype.val hψx
  have hφU : range φ ⊆ U := by
    rintro y ⟨z, rfl⟩
    exact (ψ z).property
  have hK : IsCompact (φ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image hφ.continuous
  have hsub : φ '' ball 0 1 ⊆ φ '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hcl : closure (φ '' ball 0 1) ⊆ φ '' closedBall 0 1 := closure_minimal hsub hK.isClosed
  have hcontract : ContractibleSpace (φ '' ball 0 1) := by
    let : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact (hφ.isEmbedding.homeomorphImage (ball 0 1)).symm.contractibleSpace
  refine ⟨φ '' ball 0 1, hφ.isOpenMap _ isOpen_ball, ?_, ?_, hK.closure_of_subset hsub,
    hcontract, φ, hφ, hφx, hφU, rfl⟩
  · exact ⟨0, mem_ball_self zero_lt_one, hφx⟩
  · exact hcl.trans (image_subset_range _ _ |>.trans hφU)

/-- The open contractible neighborhoods above yield the actual SLC class;
this does not promote local contractibility to global contractibility. -/
theorem stronglyLocallyContractible_of_euclidean_atlas
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : StronglyLocallyContractibleSpace X := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hVo, hxV, hVW, _, hVc, _⟩ :=
    exists_precompact_contractible_chart_neighborhood (n := n) x hWo hxW
  exact ⟨V, hVo.mem_nhds hxV, hVc, subset_closure.trans (hVW.trans hWU)⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- Compactness and second countability are proved earlier from the exact
benchmark hypotheses; Urysohn metrization then applies to the original M. -/
theorem metrizableSpace_of_homotopyEquiv_sphere4 (h : M ≃ₕ Sphere4) : MetrizableSpace M := by
  let : CompactSpace M := Poincare4D.compactSpace_of_homotopyEquiv_sphere4 h
  let : SecondCountableTopology M := Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4 h
  infer_instance

theorem secondCountable_puncture (h : M ≃ₕ Sphere4) (p : M) :
    SecondCountableTopology ({p}ᶜ : Set M) := by
  let : SecondCountableTopology M := Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4 h
  infer_instance

theorem metrizable_puncture (h : M ≃ₕ Sphere4) (p : M) :
    MetrizableSpace ({p}ᶜ : Set M) := by
  let : MetrizableSpace M := metrizableSpace_of_homotopyEquiv_sphere4 h
  infer_instance

theorem separable_puncture (h : M ≃ₕ Sphere4) (p : M) :
    SeparableSpace ({p}ᶜ : Set M) := by
  let := secondCountable_puncture h p
  infer_instance

/-- The actual open-subset Euclidean atlas on the puncture. -/
@[instance_reducible]
def punctureChartedSpace (p : M) : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := by
  let U : Opens M := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩
  change ChartedSpace Euclidean4 U
  infer_instance

theorem locallyCompact_puncture (p : M) : LocallyCompactSpace ({p}ᶜ : Set M) := by
  let := punctureChartedSpace p
  exact ChartedSpace.locallyCompactSpace Euclidean4 _

theorem stronglyLocallyContractible_puncture (p : M) :
    StronglyLocallyContractibleSpace ({p}ᶜ : Set M) := by
  let := punctureChartedSpace p
  exact stronglyLocallyContractible_of_euclidean_atlas (n := 4)

/-- A basis of actual open contractible chart balls in the puncture, with
compact closure contained in the prescribed relative-open neighborhood. -/
theorem exists_puncture_contractible_open_neighborhood (p : M)
    (x : ({p}ᶜ : Set M)) {U : Set ({p}ᶜ : Set M)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set ({p}ᶜ : Set M), IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧
      IsCompact (closure V) ∧ ContractibleSpace V := by
  let := punctureChartedSpace p
  obtain ⟨V, hVo, hxV, hVU, hVc, hcontract, _⟩ :=
    exists_precompact_contractible_chart_neighborhood (n := 4) x hU hx
  exact ⟨V, hVo, hxV, hVU, hVc, hcontract⟩

end Poincare4D.PunctureCWBridge

#print axioms Poincare4D.PunctureCWBridge.exists_precompact_contractible_chart_neighborhood
#print axioms Poincare4D.PunctureCWBridge.stronglyLocallyContractible_of_euclidean_atlas
#print axioms Poincare4D.PunctureCWBridge.metrizableSpace_of_homotopyEquiv_sphere4
#print axioms Poincare4D.PunctureCWBridge.secondCountable_puncture
#print axioms Poincare4D.PunctureCWBridge.metrizable_puncture
#print axioms Poincare4D.PunctureCWBridge.separable_puncture
#print axioms Poincare4D.PunctureCWBridge.punctureChartedSpace
#print axioms Poincare4D.PunctureCWBridge.locallyCompact_puncture
#print axioms Poincare4D.PunctureCWBridge.stronglyLocallyContractible_puncture
#print axioms Poincare4D.PunctureCWBridge.exists_puncture_contractible_open_neighborhood
