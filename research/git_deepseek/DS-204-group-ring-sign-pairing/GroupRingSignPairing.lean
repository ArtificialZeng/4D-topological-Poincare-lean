import GroupRingSignPairingTarget
import OppositeSignPairing

/-!
# Label-preserving opposite-sign pairing

DeepSeek supplied the coefficientwise proof design and sigma-fiber assembly
in `scratch/MainProbe.lean`. Codex repaired the Lean 4.35 syntax, classical
finite-subtype elaboration and dependent sigma fixed-point transport. The
original draft is preserved byte-for-byte in `provenance/`.

The only finite type is the signed index set. In particular the group of labels
may be infinite. Coefficient evaluation derives every fiber's zero signed sum;
DS097 then supplies its opposite-sign pairing. Sigma-fiber transport assembles
the pairings without introducing a finiteness assumption on the label group.

This is the algebraic pairing used before Whitney-circle construction in
Freedman's section 10, not a geometric sign comparison, Whitney disk or DET.
-/

open Finset

attribute [local instance] Classical.propDecidable

namespace Poincare4D.GroupRingSignPairing

variable {I G : Type*} [Fintype I]

/-- The coefficient at a label is the signed sum in that label fiber. -/
lemma fiber_sum_zero
    (label : I → G) (sign : I → ℤ)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ))
    (g : G) :
    ∑ i ∈ Finset.univ.filter (fun i => label i = g), sign i = 0 := by
  classical
  have hcoeff : (∑ i, Finsupp.single (label i) (sign i)) g = 0 := by
    rw [hzero]
    rfl
  rw [Finsupp.finsetSum_apply] at hcoeff
  rw [Finset.sum_filter]
  simpa [Finsupp.single_apply] using hcoeff

/-- The fiber sum recast on its finite subtype; the label group stays arbitrary. -/
lemma fiber_subtype_sum_zero
    (label : I → G) (sign : I → ℤ)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ))
    (g : G) :
    ∑ i : {i // label i = g}, sign i = 0 := by
  classical
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun i => label i = g))
    (h := by intro x; simp) (f := sign)]
  exact fiber_sum_zero label sign hzero g

/-- A zero group-ring sum of finitely many `±1` terms has a label-preserving,
fixed-point-free, sign-reversing involution, including when the index set is empty.
No per-label vanishing or pre-existing pairing is assumed. -/
theorem exists_label_preserving_opposite_pairing [Group G]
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
  let tauSigma : (Σ g : G, {i // label i = g}) ≃ (Σ g : G, {i // label i = g}) :=
    Equiv.sigmaCongrRight τg
  let σ : I ≃ I := e.symm.trans (tauSigma.trans e)
  have htauSigma_apply : ∀ (g : G) (i : {i // label i = g}),
      tauSigma ⟨g, i⟩ = ⟨g, τg g i⟩ := by
    intro g i
    exact Equiv.sigmaCongrRight_apply τg ⟨g, i⟩
  have hσ_apply : ∀ i : I, σ i = e (tauSigma (e.symm i)) := by
    intro i
    rfl
  have htauSigma_invol : Function.Involutive tauSigma := by
    intro p
    rcases p with ⟨g, j⟩
    rw [htauSigma_apply, htauSigma_apply, hτg_invol g j]
  have htauSigma_fixed : ∀ p, tauSigma p = p → False := by
    intro p hp
    rcases p with ⟨g, j⟩
    have h3 : τg g j = j := by
      simpa [tauSigma, Equiv.sigmaCongrRight_apply] using hp
    exact hτg_ne g j h3
  have hlabel_e : ∀ p : Σ g : G, {i // label i = g}, label (e p) = p.1 := by
    intro p
    rcases p with ⟨g, ⟨j, hj⟩⟩
    exact hj
  have hsign_e : ∀ p : Σ g : G, {i // label i = g}, sign (e p) = sign p.2 := by
    intro p
    rfl
  have hlabel_tauSigma : ∀ p, (tauSigma p).1 = p.1 := by
    intro p
    rcases p with ⟨g, j⟩
    rw [htauSigma_apply]
  have hsign_tauSigma : ∀ p, sign ((tauSigma p).2) = - sign p.2 := by
    intro p
    rcases p with ⟨g, j⟩
    rw [htauSigma_apply]
    exact hτg_sign g j
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i
    have h : tauSigma (tauSigma (e.symm i)) = e.symm i := htauSigma_invol (e.symm i)
    rw [hσ_apply, hσ_apply, Equiv.symm_apply_apply, h, Equiv.apply_symm_apply]
  · intro i hfix
    have h1 : tauSigma (e.symm i) = e.symm i := by
      have h2 := congrArg e.symm hfix
      rwa [hσ_apply, Equiv.symm_apply_apply] at h2
    exact htauSigma_fixed (e.symm i) h1
  · intro i
    rw [hσ_apply]
    calc
      label (e (tauSigma (e.symm i))) = (tauSigma (e.symm i)).1 := hlabel_e _
      _ = (e.symm i).1 := hlabel_tauSigma _
      _ = label i := rfl
  · intro i
    rw [hσ_apply]
    calc
      sign (e (tauSigma (e.symm i))) = sign ((tauSigma (e.symm i)).2) := hsign_e _
      _ = - sign ((e.symm i).2) := hsign_tauSigma _
      _ = - sign i := rfl

end Poincare4D.GroupRingSignPairing
