import ContractibleEuclideanBundle
import SectionPreservingTrivialization
import Poincare4D.Freedman.Smoothing.ActualPunctureTangent
import Mathlib.Geometry.Manifold.Metrizable

/-! This reduces contractible-base microbundle triviality to the still necessary
ordinary-bundle representation of an actual open section neighbourhood. -/

namespace NumerableBundleReuse

open Bundle PunctureSmoothing Topology TopologicalSpace
open scoped Manifold ContinuousMap

/-- The ordinary-bundle part of the reduction is proved by the actual covering-homotopy
construction. The remaining geometric input is a fibre-preserving representation of the
open section neighbourhood by an ordinary bundle, not its triviality. -/
theorem microbundle_isTrivial_of_bundle_neighborhood
    {V B T : Type*} [TopologicalSpace V] [AddGroup V] [IsTopologicalAddGroup V]
    [TopologicalSpace B] [TopologicalSpace T]
    [ParacompactSpace B] [T2Space B] [ContractibleSpace B]
    (ξ : Microbundle V B T) (U : Set T) (hU : IsOpen U)
    (hs : ∀ b, ξ.sectionMap b ∈ U)
    (E : B → Type*) [TopologicalSpace (TotalSpace V E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle V E]
    (h : U ≃ₜ TotalSpace V E) (hp : ∀ u, (h u).proj = ξ.projection u.val) :
    ξ.IsTrivial := by
  obtain ⟨e, he⟩ := exists_product_of_contractible V E
  exact Microbundle.isTrivial_of_trivialBundleNeighborhood ξ U hU hs
    ⟨h.trans e, fun u ↦ (he (h u)).trans (hp u)⟩

/-- The same reduction applied to the literal puncture and its existing tangent microbundle.
The ordinary-bundle representation of the entire section neighbourhood is the explicit
remaining Kister-style input; no triviality or smoothing statement is assumed. -/
theorem actualPunctureTangent_isTrivial_of_bundle_neighborhood
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Poincare4D.Euclidean4 M]
    (hM : M ≃ₕ Poincare4D.Sphere4) (p : M)
    (U : Set (({p}ᶜ : Set M) × ({p}ᶜ : Set M))) (hU : IsOpen U)
    (hs : ∀ b, (b, b) ∈ U)
    (E : ({p}ᶜ : Set M) → Type*)
    [TopologicalSpace (TotalSpace Poincare4D.Euclidean4 E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle Poincare4D.Euclidean4 E]
    (h : U ≃ₜ TotalSpace Poincare4D.Euclidean4 E)
    (hp : ∀ u, (h u).proj = u.val.1) :
    (actualPunctureTangent p).IsTrivial := by
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 hM p
  let : SecondCountableTopology M :=
    Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4 hM
  let : ChartedSpace Poincare4D.Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Poincare4D.Euclidean4 ({p}ᶜ : Set M)
  let : MetrizableSpace ({p}ᶜ : Set M) :=
    Manifold.metrizableSpace (𝓘(ℝ, Poincare4D.Euclidean4)) ({p}ᶜ : Set M)
  exact microbundle_isTrivial_of_bundle_neighborhood (actualPunctureTangent p) U hU hs E h hp

end NumerableBundleReuse
