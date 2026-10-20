/-
DS115: actual instant-push component closure.

For a closed set `A`, a subset `B ⊆ A`, and a continuous self-map
`H : C(I × A, A)` which is the identity at time zero and sends every
strictly-positive-time value into `B`, the actual ambient `A`-component of
`x` is exactly the closure of the actual ambient `B`-component of the
endpoint `H(1,x)`.

No component equality, finite cover, collar, compactness certificate, or
geometric hypothesis is assumed.  The proof uses only the actual trajectory,
intrinsic connected components, and continuity at time zero.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
set_option autoImplicit false
open Set
open scoped ContinuousMap

namespace Poincare4D.InstantPushComponents
universe u

variable {X : Type u} [TopologicalSpace X]

/-- Every strictly-positive-time point of the trajectory of a point `z` in
the intrinsic `A`-component of `x` lies in the actual ambient `B`-component of
the endpoint `H(1,x)`.

The time-one image of the whole intrinsic component is preconnected and lies
in `B`, so it is contained in the `B`-component of its endpoint.  For a
positive time `s`, the trajectory on the actual interval `Icc s 1` is
preconnected, lies in `B`, and contains both `H(s,z)` and `H(1,z)`, so
`H(s,z)` lies in the same `B`-component as `H(1,z)`. -/
theorem positive_time_mem_B_component
    {A B : Set X} (H : C(unitInterval × A, A))
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    (x : X) (hx : x ∈ A) (z : A)
    (hz : z ∈ connectedComponent (⟨x, hx⟩ : A))
    (s : unitInterval) (hs : 0 < (s : ℝ)) :
    (H (s, z) : X) ∈ connectedComponentIn B (H (1, ⟨x, hx⟩) : X) := by
  classical
  let F : A → X := fun z => (H (1, z) : X)
  have hF : Continuous F :=
    continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hpre : IsPreconnected (F '' connectedComponent (⟨x, hx⟩ : A)) :=
    isPreconnected_connectedComponent.image F hF.continuousOn
  have hsubB : F '' connectedComponent (⟨x, hx⟩ : A) ⊆ B := by
    rintro _ ⟨w, _hw, rfl⟩
    exact hpos 1 (by norm_num) w
  have hy : F ⟨x, hx⟩ ∈ F '' connectedComponent (⟨x, hx⟩ : A) :=
    ⟨⟨x, hx⟩, mem_connectedComponent, rfl⟩
  have hcomp1 : F '' connectedComponent (⟨x, hx⟩ : A) ⊆
      connectedComponentIn B (H (1, ⟨x, hx⟩) : X) :=
    IsPreconnected.subset_connectedComponentIn hpre hy hsubB
  have hz1 : F z ∈ connectedComponentIn B (H (1, ⟨x, hx⟩) : X) :=
    hcomp1 ⟨z, hz, rfl⟩
  let γ : unitInterval → X := fun t => (H (t, z) : X)
  have hγ : Continuous γ :=
    continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hpreγ : IsPreconnected (γ '' Icc s (1 : unitInterval)) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have hsubγB : γ '' Icc s (1 : unitInterval) ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    exact hpos t (lt_of_lt_of_le hs ht.1) z
  have h1mem : γ 1 ∈ γ '' Icc s (1 : unitInterval) :=
    ⟨1, ⟨unitInterval.le_one s, le_rfl⟩, rfl⟩
  have hsubγcomp : γ '' Icc s (1 : unitInterval) ⊆
      connectedComponentIn B (H (1, z) : X) :=
    IsPreconnected.subset_connectedComponentIn hpreγ h1mem hsubγB
  have hsmem : (H (s, z) : X) ∈ connectedComponentIn B (H (1, z) : X) :=
    hsubγcomp ⟨s, ⟨le_rfl, unitInterval.le_one s⟩, rfl⟩
  have heq : connectedComponentIn B (H (1, z) : X) =
      connectedComponentIn B (H (1, ⟨x, hx⟩) : X) :=
    (connectedComponentIn_eq hz1).symm
  rwa [heq] at hsmem

/-- Actual instant-push component closure: for closed `A`, `B ⊆ A`, and a
continuous `H : C(I × A, A)` which fixes time zero and maps every positive
time into `B`, the ambient `A`-component of `x` is the closure of the ambient
`B`-component of `H(1,x)`. -/
theorem component_eq_closure_of_instant_push
    (A B : Set X) (hA : IsClosed A) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    (x : X) (hx : x ∈ A) :
    connectedComponentIn A x =
      closure (connectedComponentIn B (H (1, ⟨x, hx⟩) : X)) := by
  classical
  let x₀ : A := ⟨x, hx⟩
  let y : X := (H (1, x₀) : X)
  apply subset_antisymm
  · -- The `A`-component is contained in the closure of the `B`-component.
    intro z hz
    rw [connectedComponentIn_eq_image hx] at hz
    obtain ⟨zA, hzA, rfl⟩ := hz
    have hcont : ContinuousAt (fun t : unitInterval => (H (t, zA) : X)) 0 :=
      (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt
    have hzero : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
      rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from
        ⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩)]
      exact (show (0 : unitInterval) ≤ 0 from le_rfl)
    have hmem : (H (0, zA) : X) ∈
        closure ((fun t : unitInterval => (H (t, zA) : X)) '' Ioi 0) :=
      mem_closure_image hcont hzero
    have himage_sub :
        (fun t : unitInterval => (H (t, zA) : X)) '' Ioi (0 : unitInterval) ⊆
          connectedComponentIn B y := by
      rintro _ ⟨t, ht, rfl⟩
      exact positive_time_mem_B_component H hpos x hx zA hzA t ht
    have hz_cl : (H (0, zA) : X) ∈ closure (connectedComponentIn B y) :=
      closure_mono himage_sub hmem
    rwa [h0 zA] at hz_cl
  · -- The closure of the `B`-component remains in the closed `A`-component.
    have hclosed : IsClosed (connectedComponentIn A x) := by
      apply closure_subset_iff_isClosed.mp
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset A x) hA)
    apply closure_minimal ?_ hclosed
    have hpreB : IsPreconnected (connectedComponentIn B y) :=
      isPreconnected_connectedComponentIn
    have hyB : y ∈ connectedComponentIn B y :=
      mem_connectedComponentIn (hpos 1 (by norm_num) x₀)
    have hsubA : connectedComponentIn B y ⊆ A :=
      (connectedComponentIn_subset B y).trans hBA
    have hyA : y ∈ connectedComponentIn A x := by
      let γ₀ : unitInterval → X := fun t => (H (t, x₀) : X)
      have hγ₀ : Continuous γ₀ :=
        continuous_subtype_val.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))
      have hpre₀ : IsPreconnected (γ₀ '' (univ : Set unitInterval)) :=
        isPreconnected_univ.image γ₀ hγ₀.continuousOn
      have hxmem : x ∈ γ₀ '' (univ : Set unitInterval) := by
        refine ⟨0, trivial, ?_⟩
        show (H (0, x₀) : X) = x
        rw [h0 x₀]
      have hsub₀ : γ₀ '' (univ : Set unitInterval) ⊆
          connectedComponentIn A x := by
        apply IsPreconnected.subset_connectedComponentIn hpre₀ hxmem
        rintro _ ⟨t, _ht, rfl⟩
        exact (H (t, x₀)).2
      exact hsub₀ ⟨1, trivial, rfl⟩
    have hsubCy : connectedComponentIn B y ⊆ connectedComponentIn A y :=
      IsPreconnected.subset_connectedComponentIn hpreB hyB hsubA
    have heqA : connectedComponentIn A y = connectedComponentIn A x :=
      (connectedComponentIn_eq hyA).symm
    exact hsubCy.trans (le_of_eq heqA)

/-- Compactness of the actual `A`-component is equivalent to compactness of
the actual closure of the `B`-component of the pushed endpoint.  This is
derived by rewriting the proved component equality; no compactness
certificate for the open `B`-component itself is asserted. -/
theorem isCompact_component_iff_closure_component_of_instant_push
    (A B : Set X) (hA : IsClosed A) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    (x : X) (hx : x ∈ A) :
    IsCompact (connectedComponentIn A x) ↔
      IsCompact (closure (connectedComponentIn B (H (1, ⟨x, hx⟩) : X))) := by
  rw [component_eq_closure_of_instant_push A B hA hBA H h0 hpos x hx]

end Poincare4D.InstantPushComponents
