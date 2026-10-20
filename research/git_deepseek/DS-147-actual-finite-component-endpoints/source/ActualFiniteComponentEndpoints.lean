import ActualPhysicalComponentInfinite
import Mathlib.Data.Fintype.EquivFin

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualFiniteComponentEndpoints

/-! ## Checkpoint 1: a reusable finite fibre selector

Given a map `pi : X → K`, a finite label type `L`, an assigned class map
`c : L → K`, and the sole hypothesis that every fibre of `pi` is infinite, we
construct an injective `L`-indexed family of actual points living in the
prescribed fibres.  No finiteness of `K`, nonemptiness of `X`, or chosen
representatives are assumed: the construction uses `Infinite.natEmbedding`
inside each fibre and globally distinct natural labels obtained from
`Fintype.equivFin L`. -/

section FiniteFibreSelector

variable {X K : Type*} {pi : X → K} {L : Type*} [Finite L] {c : L → K}

/-- An embedding of `ℕ` into the fibre of `pi` over `k`.  This is where the
infinitude of the concrete fibre is consumed. -/
private noncomputable def fibreEmbedding
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (k : K) :
    ℕ ↪ {x : X | pi x = k} :=
  letI : Infinite {x : X | pi x = k} := (h k).to_subtype
  Infinite.natEmbedding {x : X | pi x = k}

/-- The actual point with natural label `n` in the fibre over `k`. -/
private noncomputable def fibrePoint
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (k : K) (n : ℕ) : X :=
  (fibreEmbedding h k n).val

private theorem fibrePoint_mem
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (k : K) (n : ℕ) :
    pi (fibrePoint h k n) = k :=
  (fibreEmbedding h k n).property

/-- Within one fibre the natural embedding is injective. -/
private theorem fibrePoint_injective
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (k : K) :
    Injective (fibrePoint h k) := by
  intro n n' he
  exact (fibreEmbedding h k).injective (Subtype.ext he)

/-- Globally distinct natural labels for the finite type `L`, obtained from
`Fintype.equivFin L` followed by `Fin.val`. -/
private noncomputable def finiteLabel (l : L) : ℕ :=
  letI : Fintype L := Fintype.ofFinite L
  ((Fintype.equivFin L) l).val

private theorem finiteLabel_injective : Injective (finiteLabel (L := L)) := by
  intro l l' h
  unfold finiteLabel at h
  have hfin : @Fintype.equivFin L (Fintype.ofFinite L) l
      = @Fintype.equivFin L (Fintype.ofFinite L) l' := Fin.ext h
  exact (@Fintype.equivFin L (Fintype.ofFinite L)).injective hfin

/-- A finite `L`-indexed family of prescribed fibres can be realized by
pairwise distinct actual points whenever every fibre is infinite. -/
noncomputable def finiteFibreSelector
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (l : L) : X :=
  fibrePoint h (c l) (finiteLabel l)

/-- Each selected point lies in the fibre prescribed by its label. -/
theorem finiteFibreSelector_spec
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) (l : L) :
    pi (finiteFibreSelector (pi := pi) (c := c) h l) = c l := by
  unfold finiteFibreSelector
  exact fibrePoint_mem h (c l) (finiteLabel l)

/-- The finite fibre selector is injective: two selected points in the same
fibre have the same natural label, and the global labels `Fin.val` of
`Fintype.equivFin L` are distinct. -/
theorem finiteFibreSelector_injective
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) :
    Injective (finiteFibreSelector (pi := pi) (c := c) h) := by
  intro l l' he
  have hc : c l = c l' := by
    calc
      c l = pi (finiteFibreSelector (pi := pi) (c := c) h l) :=
        (finiteFibreSelector_spec (pi := pi) (c := c) h l).symm
      _ = pi (finiteFibreSelector (pi := pi) (c := c) h l') := by rw [he]
      _ = c l' := finiteFibreSelector_spec (pi := pi) (c := c) h l'
  have hn : finiteLabel l = finiteLabel l' := by
    refine fibrePoint_injective h (c l) ?_
    have he' : fibrePoint h (c l) (finiteLabel l)
        = fibrePoint h (c l') (finiteLabel l') := by
      simpa only [finiteFibreSelector] using he
    simpa only [← hc] using he'
  exact finiteLabel_injective hn

/-- Checkpoint 1, packaged form: the selector exists with its two defining
properties. -/
theorem exists_finite_fibre_selection
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) :
    ∃ e : L → X, Injective e ∧ ∀ l, pi (e l) = c l :=
  ⟨finiteFibreSelector (pi := pi) (c := c) h,
    finiteFibreSelector_injective (pi := pi) (c := c) h,
    finiteFibreSelector_spec (pi := pi) (c := c) h⟩

end FiniteFibreSelector

/-! ## Checkpoint 2: genuine actual physical retained endpoint suppliers

The only input about component infinitude is the original theorem
`original_bottom_connectedComponent_infinite` (respectively the top version)
from `ActualPhysicalComponentInfinite`.  No new `Infinite` premise is added:
for an arbitrary component `k` we take an actual point `x` with
`mk x = k` (via `ConnectedComponents.surjective_coe`), and
`ConnectedComponents.coe_eq_coe'` identifies the fibre over `k` with the
intrinsic `connectedComponent x`. -/

section ActualPhysicalEndpoints

open Poincare4D.ActualPhysicalRetainedComponentInfinite
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualOpenHalfhandleFootPairChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)

/-- Checkpoint 2, bottom end: every finite family of components of the actual
bottom physical retained trace has an injective family of actual points in the
prescribed components, and their ambient `P`-values remain injective. -/
theorem original_bottom_finite_component_endpoints
    {L : Type*} [Finite L]
    (c : L → ConnectedComponents ((bottom (U:Set P)) ⁻¹' retainedSet R m)) :
    ∃ e : L → ((bottom (U:Set P)) ⁻¹' retainedSet R m),
      Injective e ∧
      (∀ l, ConnectedComponents.mk (e l) = c l) ∧
      Injective (fun l => (e l).val) := by
  classical
  let X := (bottom (U:Set P)) ⁻¹' retainedSet R m
  have hinf : ∀ k : ConnectedComponents X,
      Set.Infinite {x : X | ConnectedComponents.mk x = k} := by
    intro k
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    have hx := original_bottom_connectedComponent_infinite R m x
    have hfib : {y : X | ConnectedComponents.mk y = ConnectedComponents.mk x}
        = connectedComponent x := by
      ext y
      exact ConnectedComponents.coe_eq_coe'
    rw [hfib]
    exact hx
  obtain ⟨e, he_inj, he_spec⟩ :=
    exists_finite_fibre_selection (X := X) (K := ConnectedComponents X)
      (pi := ConnectedComponents.mk) (L := L) (c := c) hinf
  refine ⟨e, he_inj, he_spec, ?_⟩
  exact Subtype.val_injective.comp he_inj

/-- Checkpoint 2, top end: every finite family of components of the actual top
physical retained trace has an injective family of actual points in the
prescribed components, and their ambient `U`-values remain injective. -/
theorem original_top_finite_component_endpoints
    {L : Type*} [Finite L]
    (c : L → ConnectedComponents ((top (U:Set P)) ⁻¹' retainedSet R m)) :
    ∃ e : L → ((top (U:Set P)) ⁻¹' retainedSet R m),
      Injective e ∧
      (∀ l, ConnectedComponents.mk (e l) = c l) ∧
      Injective (fun l => (e l).val) := by
  classical
  let X := (top (U:Set P)) ⁻¹' retainedSet R m
  have hinf : ∀ k : ConnectedComponents X,
      Set.Infinite {x : X | ConnectedComponents.mk x = k} := by
    intro k
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    have hx := original_top_connectedComponent_infinite R m x
    have hfib : {y : X | ConnectedComponents.mk y = ConnectedComponents.mk x}
        = connectedComponent x := by
      ext y
      exact ConnectedComponents.coe_eq_coe'
    rw [hfib]
    exact hx
  obtain ⟨e, he_inj, he_spec⟩ :=
    exists_finite_fibre_selection (X := X) (K := ConnectedComponents X)
      (pi := ConnectedComponents.mk) (L := L) (c := c) hinf
  refine ⟨e, he_inj, he_spec, ?_⟩
  exact Subtype.val_injective.comp he_inj

/-- Checkpoint 3, actual bottom two-endpoint interface.  The label type is
`I ⊕ I`, so `Sum.elim p q` is exactly a globally injective left/right endpoint
mapping, while `p i` and `q i` lie in their assigned components. -/
theorem original_bottom_two_endpoint_endpoints
    {I : Type*} [Finite I]
    (left right : I → ConnectedComponents ((bottom (U:Set P)) ⁻¹' retainedSet R m)) :
    ∃ p q : I → ((bottom (U:Set P)) ⁻¹' retainedSet R m),
      Injective (Sum.elim p q) ∧
      (∀ i, ConnectedComponents.mk (p i) = left i) ∧
      (∀ i, ConnectedComponents.mk (q i) = right i) := by
  obtain ⟨e, he_inj, he_spec, _⟩ :=
    original_bottom_finite_component_endpoints R m (c := Sum.elim left right)
  refine ⟨fun i => e (Sum.inl i), fun i => e (Sum.inr i), ?_, ?_, ?_⟩
  · have hsum : Sum.elim (fun i => e (Sum.inl i)) (fun i => e (Sum.inr i)) = e := by
      funext s
      cases s <;> rfl
    rw [hsum]
    exact he_inj
  · intro i
    exact he_spec (Sum.inl i)
  · intro i
    exact he_spec (Sum.inr i)

/-- Checkpoint 3, actual top two-endpoint interface.  The label type is
`I ⊕ I`, so `Sum.elim p q` is exactly a globally injective left/right endpoint
mapping, while `p i` and `q i` lie in their assigned components. -/
theorem original_top_two_endpoint_endpoints
    {I : Type*} [Finite I]
    (left right : I → ConnectedComponents ((top (U:Set P)) ⁻¹' retainedSet R m)) :
    ∃ p q : I → ((top (U:Set P)) ⁻¹' retainedSet R m),
      Injective (Sum.elim p q) ∧
      (∀ i, ConnectedComponents.mk (p i) = left i) ∧
      (∀ i, ConnectedComponents.mk (q i) = right i) := by
  obtain ⟨e, he_inj, he_spec, _⟩ :=
    original_top_finite_component_endpoints R m (c := Sum.elim left right)
  refine ⟨fun i => e (Sum.inl i), fun i => e (Sum.inr i), ?_, ?_, ?_⟩
  · have hsum : Sum.elim (fun i => e (Sum.inl i)) (fun i => e (Sum.inr i)) = e := by
      funext s
      cases s <;> rfl
    rw [hsum]
    exact he_inj
  · intro i
    exact he_spec (Sum.inl i)
  · intro i
    exact he_spec (Sum.inr i)

end ActualPhysicalEndpoints

/-! ## Checkpoint 3: the generic finite two-endpoint interface

This is the special case `L = I ⊕ I` of Checkpoint 1, with
`c = Sum.elim left right`.  It is the exact shape consumed by an original tube
family whose finite incidences are indexed by `I`, including repeated
incidences in the same physical component. -/

section TwoEndpointSelection

variable {X K : Type*} {pi : X → K} {I : Type*} [Finite I]
  {left right : I → K}

theorem exists_two_endpoint_selection
    (h : ∀ k : K, Set.Infinite {x : X | pi x = k}) :
    ∃ p q : I → X,
      Injective (Sum.elim p q) ∧
      (∀ i, pi (p i) = left i) ∧
      (∀ i, pi (q i) = right i) := by
  obtain ⟨e, he_inj, he_spec⟩ :=
    exists_finite_fibre_selection (X := X) (K := K) (pi := pi)
      (L := I ⊕ I) (c := Sum.elim left right) h
  refine ⟨fun i => e (Sum.inl i), fun i => e (Sum.inr i), ?_, ?_, ?_⟩
  · have hsum : Sum.elim (fun i => e (Sum.inl i)) (fun i => e (Sum.inr i)) = e := by
      funext s
      cases s <;> rfl
    rw [hsum]
    exact he_inj
  · intro i
    exact he_spec (Sum.inl i)
  · intro i
    exact he_spec (Sum.inr i)

end TwoEndpointSelection

end Poincare4D.ActualFiniteComponentEndpoints
