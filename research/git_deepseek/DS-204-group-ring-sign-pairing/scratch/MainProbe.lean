import GroupRingSignPairingTarget
import OppositeSignPairing

open Finset

namespace Poincare4D.GroupRingSignPairing

variable {I G : Type*} [Fintype I] [Group G]

lemma fiber_sum_zero
    (label : I → G) (sign : I → ℤ)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ))
    (g : G) :
    ∑ i in Finset.univ.filter (fun i => label i = g), sign i = 0 := by
  classical
  have hcoeff : (∑ i, Finsupp.single (label i) (sign i)) g = 0 := by
    rw [hzero]
    rfl
  rw [Finsupp.finsetSum_apply] at hcoeff
  rw [Finset.sum_filter]
  simpa [Finsupp.single_apply] using hcoeff

lemma fiber_subtype_sum_zero
    (label : I → G) (sign : I → ℤ)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ))
    (g : G) :
    ∑ i : {i // label i = g}, sign i = 0 := by
  classical
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun i => label i = g))
    (h := by intro x; simp) (f := sign)]
  exact fiber_sum_zero label sign hzero g

theorem exists_label_preserving_opposite_pairing
    (label : I → G) (sign : I → ℤ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ)) :
    ∃ σ : I ≃ I, Function.Involutive σ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, label (σ i) = label i) ∧
      ∀ i, sign (σ i) = -sign i := by
  classical
  have hfiber : ∀ g : G, ∃ τ : {i // label i = g} ≃ {i // label i = g},
      Function.Involutive τ ∧ (∀ i, τ i ≠ i) ∧
        (∀ i, sign (τ i) = -sign i) := by
    intro g
    exact Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing
      (fun i : {i // label i = g} => sign i)
      (fun i => hsign i)
      (fiber_subtype_sum_zero label sign hzero g)
  let τg : ∀ g : G, {i // label i = g} ≃ {i // label i = g} :=
    fun g => (hfiber g).choose
  have hτg_invol : ∀ g, Function.Involutive (τg g) :=
    fun g => ((hfiber g).choose_spec).1
  have hτg_ne : ∀ g, ∀ i, τg g i ≠ i :=
    fun g => ((hfiber g).choose_spec).2.1
  have hτg_sign : ∀ g, ∀ i, sign (τg g i) = -sign i :=
    fun g => ((hfiber g).choose_spec).2.2
  let e : (Σ g : G, {i // label i = g}) ≃ I :=
    Equiv.sigmaFiberEquiv label
  let τΣ : (Σ g : G, {i // label i = g}) ≃ (Σ g : G, {i // label i = g}) :=
    Equiv.sigmaCongrRight τg
  let σ : I ≃ I := e.symm.trans (τΣ.trans e)
  have hτΣ_apply : ∀ (g : G) (i : {i // label i = g}),
      τΣ ⟨g, i⟩ = ⟨g, τg g i⟩ := by
    intro g i
    exact Equiv.sigmaCongrRight_apply τg ⟨g, i⟩
  have hσ_apply : ∀ i : I, σ i = e (τΣ (e.symm i)) := by
    intro i
    rfl
  have hτΣ_invol : Function.Involutive τΣ := by
    intro p
    rcases p with ⟨g, j⟩
    rw [hτΣ_apply, hτΣ_apply, hτg_invol g j]
  have hτΣ_fixed : ∀ p, τΣ p = p → False := by
    intro p hp
    rcases p with ⟨g, j⟩
    have h3 : τg g j = j := by
      have := congrArg (fun p : Σ g : G, {i // label i = g} => p.2) hp
      simpa [hτΣ_apply] using this
    exact hτg_ne g j h3
  have hlabel_e : ∀ p : Σ g : G, {i // label i = g}, label (e p) = p.1 := by
    intro p
    rcases p with ⟨g, ⟨j, hj⟩⟩
    exact hj
  have hsign_e : ∀ p : Σ g : G, {i // label i = g}, sign (e p) = sign p.2 := by
    intro p
    rfl
  have hlabel_τΣ : ∀ p, (τΣ p).1 = p.1 := by
    intro p
    rcases p with ⟨g, j⟩
    rw [hτΣ_apply]
  have hsign_τΣ : ∀ p, sign ((τΣ p).2) = - sign p.2 := by
    intro p
    rcases p with ⟨g, j⟩
    rw [hτΣ_apply]
    exact hτg_sign g j
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i
    have h : τΣ (τΣ (e.symm i)) = e.symm i := hτΣ_invol (e.symm i)
    rw [hσ_apply, hσ_apply, Equiv.symm_apply_apply, h, Equiv.apply_symm_apply]
  · intro i hfix
    have h1 : τΣ (e.symm i) = e.symm i := by
      have h2 := congrArg e.symm hfix
      rwa [hσ_apply, Equiv.symm_apply_apply] at h2
    exact hτΣ_fixed (e.symm i) h1
  · intro i
    rw [hσ_apply]
    calc
      label (e (τΣ (e.symm i))) = (τΣ (e.symm i)).1 := hlabel_e _
      _ = (e.symm i).1 := hlabel_τΣ _
      _ = label i := rfl
  · intro i
    rw [hσ_apply]
    calc
      sign (e (τΣ (e.symm i))) = sign ((τΣ (e.symm i)).2) := hsign_e _
      _ = - sign ((e.symm i).2) := hsign_τΣ _
      _ = - sign i := rfl

end Poincare4D.GroupRingSignPairing
