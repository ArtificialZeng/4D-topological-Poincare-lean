import ActualBottomTopForestConnectivity
import ActualFiniteComponentEndpoints
import OriginalProtectedNativeHalfhandleFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalFinitePi0Augmentation
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualPhysicalForestConnectivity ActualFiniteComponentEndpoints

/-- Convert the actual DS147 Sum-incidence injection into the original
Fin×Bool endpoint convention, preserving the selected points. -/
theorem reindexed_endpoint_injective {X : Type*} {D : Set X} {I : Type*} {N : ℕ}
    (r : Fin N ≃ I) (p q : I → D) (hinj : Injective (Sum.elim p q)) :
    Injective (FiniteDisjointRegularArcFamily.endpoint
      (fun i => (p (r i)).val) (fun i => (q (r i)).val)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c
  · have he : Sum.inl (r i) = Sum.inl (r j) := hinj (Subtype.ext h)
    exact Prod.ext (r.injective (Sum.inl.inj he)) rfl
  · have he : Sum.inl (r i) = Sum.inr (r j) := hinj (Subtype.ext h)
    cases he
  · have he : Sum.inr (r i) = Sum.inl (r j) := hinj (Subtype.ext h)
    cases he
  · have he : Sum.inr (r i) = Sum.inr (r j) := hinj (Subtype.ext h)
    exact Prod.ext (r.injective (Sum.inr.inj he)) rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)
  {X : Type} [TopologicalSpace X] (e : C(X,CappedCylinder (U:Set P)))
  {mid deep : ℕ} (hmd : mid ≤ deep)

/-- The exact quotient map equality means membership in the SAME actual deep-W
component, not an unproved realization relation. -/
theorem same_deepW_component (p q : physicalTrace R e deep)
    (h : physicalComponentToW R e deep (ConnectedComponents.mk p) =
      physicalComponentToW R e deep (ConnectedComponents.mk q)) :
    e q.val ∈ connectedComponentIn (retainedSet R deep) (e p.val) := by
  have hq : physicalToW R e deep q ∈ connectedComponent (physicalToW R e deep p) :=
    ConnectedComponents.coe_eq_coe'.mp h.symm
  change (physicalToW R e deep q).val ∈ connectedComponentIn (retainedSet R deep)
    (physicalToW R e deep p).val
  rw [connectedComponentIn_eq_image (physicalToW R e deep p).property]
  exact ⟨physicalToW R e deep q,hq,rfl⟩

/-- Distinct middle component images give the literal physical separation
required by the ORIGINAL halfhandle family. -/
theorem distinct_middle_component (p q : physicalTrace R e deep)
    (h : physicalComponentToMiddle R e hmd (ConnectedComponents.mk p) ≠
      physicalComponentToMiddle R e hmd (ConnectedComponents.mk q)) :
    q.val ∉ connectedComponentIn (physicalTrace R e mid) p.val := by
  intro hq
  change (physicalToMiddle R e hmd q).val ∈ connectedComponentIn
    (physicalTrace R e mid) (physicalToMiddle R e hmd p).val at hq
  rw [connectedComponentIn_eq_image (physicalToMiddle R e hmd p).property] at hq
  obtain ⟨z,hz,hzq⟩ := hq
  have hz' : z = physicalToMiddle R e hmd q := Subtype.ext hzq
  rw [hz'] at hz
  exact h (ConnectedComponents.coe_eq_coe'.mpr hz).symm

/-- Faithful finite enumeration of actual prescribed component endpoints.
It stores real deep points and the original endpoint injection, not paths or
a desired final component-control conclusion. -/
structure ForestEndpointSelection
    (E : Finset (ConnectedComponents (physicalTrace R e deep) ×
      ConnectedComponents (physicalTrace R e deep))) where
  count : ℕ
  index : Fin count ≃ ↑E
  p : Fin count → physicalTrace R e deep
  q : Fin count → physicalTrace R e deep
  endpoint_injective : Injective (FiniteDisjointRegularArcFamily.endpoint
    (fun i => (p i).val) (fun i => (q i).val))
  left : ∀ i, ConnectedComponents.mk (p i) = (index i).val.1
  right : ∀ i, ConnectedComponents.mk (q i) = (index i).val.2

/-- Actual bottom selection: DS147 is consumed with these actual forest
incidences; no infinite-components or endpoint hypothesis is added. -/
theorem exists_bottom_forest_endpoints :
    Nonempty (ForestEndpointSelection R (bottom (U:Set P))
      (bottomForestEdges R hmd)) := by
  classical
  let E := bottomForestEdges R hmd
  obtain ⟨p,q,hinj,hp,hq⟩ := original_bottom_two_endpoint_endpoints R deep
    (fun edge : ↑E => edge.val.1) (fun edge : ↑E => edge.val.2)
  let r : Fin (Fintype.card ↑E) ≃ ↑E := (Fintype.equivFin ↑E).symm
  exact ⟨{ count := Fintype.card ↑E
           index := r
           p := fun i => p (r i)
           q := fun i => q (r i)
           endpoint_injective := reindexed_endpoint_injective r p q hinj
           left := fun i => hp (r i)
           right := fun i => hq (r i) }⟩

/-- Actual top selection stays in U at every point. -/
theorem exists_top_forest_endpoints :
    Nonempty (ForestEndpointSelection R (top (U:Set P))
      (topForestEdges R hmd)) := by
  classical
  let E := topForestEdges R hmd
  obtain ⟨p,q,hinj,hp,hq⟩ := original_top_two_endpoint_endpoints R deep
    (fun edge : ↑E => edge.val.1) (fun edge : ↑E => edge.val.2)
  let r : Fin (Fintype.card ↑E) ≃ ↑E := (Fintype.equivFin ↑E).symm
  exact ⟨{ count := Fintype.card ↑E
           index := r
           p := fun i => p (r i)
           q := fun i => q (r i)
           endpoint_injective := reindexed_endpoint_injective r p q hinj
           left := fun i => hp (r i)
           right := fun i => hq (r i) }⟩

/-- All THREE original bottom endpoint prerequisites, internally derived. -/
theorem bottom_endpoint_prerequisites
    (S : ForestEndpointSelection R (bottom (U:Set P)) (bottomForestEdges R hmd)) :
    (∀ i, bottom (U:Set P) (S.p i).val ∈ retainedSet R deep) ∧
    (∀ i, bottom (U:Set P) (S.q i).val ∈ connectedComponentIn
      (retainedSet R deep) (bottom (U:Set P) (S.p i).val)) ∧
    (∀ i, (S.q i).val ∉ connectedComponentIn
      {z : P | bottom (U:Set P) z ∈ retainedSet R mid} (S.p i).val) := by
  refine ⟨fun i => (S.p i).property,?_,?_⟩
  · intro i
    apply same_deepW_component R (bottom (U:Set P))
    rw [S.left i,S.right i]
    exact (original_bottom_forest_edges_spec R hmd (S.index i)).2.1
  · intro i
    apply distinct_middle_component R (bottom (U:Set P)) hmd
    rw [S.left i,S.right i]
    exact (original_bottom_forest_edges_spec R hmd (S.index i)).2.2

/-- All THREE original U-valued top endpoint prerequisites, internally derived. -/
theorem top_endpoint_prerequisites
    (S : ForestEndpointSelection R (top (U:Set P)) (topForestEdges R hmd)) :
    (∀ i, top (U:Set P) (S.p i).val ∈ retainedSet R deep) ∧
    (∀ i, top (U:Set P) (S.q i).val ∈ connectedComponentIn
      (retainedSet R deep) (top (U:Set P) (S.p i).val)) ∧
    (∀ i, (S.q i).val ∉ connectedComponentIn
      {z : U | top (U:Set P) z ∈ retainedSet R mid} (S.p i).val) := by
  refine ⟨fun i => (S.p i).property,?_,?_⟩
  · intro i
    apply same_deepW_component R (top (U:Set P))
    rw [S.left i,S.right i]
    exact (original_top_forest_edges_spec R hmd (S.index i)).2.1
  · intro i
    apply distinct_middle_component R (top (U:Set P)) hmd
    rw [S.left i,S.right i]
    exact (original_top_forest_edges_spec R hmd (S.index i)).2.2

end Poincare4D.OriginalFinitePi0Augmentation
