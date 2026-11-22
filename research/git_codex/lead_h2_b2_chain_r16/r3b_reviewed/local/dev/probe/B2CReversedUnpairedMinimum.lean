import B2CUnpairedMinimum
import B2CReversedLowR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.B2S.HalfBirth

open ProperCobordism Section10Skeleton StandaloneR3b

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- There is an actual top-index point in the reflected input for the high
elimination leaf. Reflecting once more leaves an unpaired minimum. -/
theorem reversed_unpaired_minimum_obstructs_low_supplies :
    (∃ S : StandaloneR3b.AdmissibleState (reverseInputR3b admissible),
      Pi1Data (reversedTriad triad) ∧ Allowed S.val {k | 2 ≤ k} ∧
        0 < countIndex S.val 5) ∧
    ¬ B2CReversedLowSuppliesR3b (reverseInputR3b admissible) := by
  obtain ⟨S,p,hS,hzero⟩ := exists_single_critical_minimum
  have hp : p ∈ Crit S.val := hS.symm ▸ mem_singleton p
  let A' := reverseInputR3b admissible
  let R : StandaloneR3b.AdmissibleState A' :=
    reversedAdmissibleStateR3 (A := admissible.toPredecessor) S
  have hR : Crit R.val = {p} := (crit_reversedMorseState S.val).trans hS
  have hpR : p ∈ Crit R.val := hR.symm ▸ mem_singleton p
  have hfive : Index R.val p = 5 := by
    change Index (reversedMorseState S.val) p = 5
    rw [index_reversedMorseState S.val p hp,hzero]
  have hπR := pi1Data_reversedTriad half_birth_box_pi1
  constructor
  · refine ⟨R,hπR,?_,?_⟩
    · intro x hx
      have he : x = p := mem_singleton_iff.mp (show x ∈ {p} from hR ▸ hx)
      change 2 ≤ Index R.val x
      rw [he,hfive]
      decide
    · apply Nat.zero_lt_of_ne_zero
      intro h
      exact (b2c_countIndex_zero_iff R.val 5).mp h p hpR hfive
  · intro low
    let F : StandaloneR3b.AdmissibleState (reverseInputR3b A') :=
      reversedAdmissibleStateR3 (A := A'.toPredecessor) R
    have hF : Crit F.val = {p} := (crit_reversedMorseState R.val).trans hR
    have hpF : p ∈ Crit F.val := hF.symm ▸ mem_singleton p
    have hzeroF : Index F.val p = 0 := by
      change Index (reversedMorseState R.val) p = 0
      rw [index_reversedMorseState R.val p hpR,hfive]
    have ho : Ordered F.val := by
      intro x hx y hy hlt
      have he : x = p := mem_singleton_iff.mp (show x ∈ {p} from hF ▸ hx)
      have hf : y = p := mem_singleton_iff.mp (show y ∈ {p} from hF ▸ hy)
      rw [he,hf] at hlt
      exact (lt_irrefl _ hlt).elim
    have hpositive : 0 < countIndex F.val 0 := by
      apply Nat.zero_lt_of_ne_zero
      intro h
      exact (b2c_countIndex_zero_iff F.val 0).mp h p hpF hzeroF
    have hno : countIndex F.val 1 = 0 := (b2c_countIndex_zero_iff F.val 1).mpr (by
      intro x hx he
      have hxp : x = p := mem_singleton_iff.mp (show x ∈ {p} from hF ▸ hx)
      rw [hxp,hzeroF] at he
      omega)
    obtain ⟨T,_,_,hcounts,C,hCp,_,_⟩ :=
      low.1 (pi1Data_reversedTriad hπR) F ho hpositive
    have hCq : Index T.val C.q = 1 := by rw [C.adjacent,hCp]
    exact (b2c_countIndex_zero_iff T.val 1).mp ((hcounts 1).trans hno) C.q C.qcrit hCq

end Poincare4D.B2S.HalfBirth

open Lean Elab Command in
run_cmd do
  let n := `Poincare4D.B2S.HalfBirth.reversed_unpaired_minimum_obstructs_low_supplies
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let axioms ← collectAxioms n
  unless axioms.all allowed.contains do throwError "Unexpected axioms for {n}: {axioms}"
  logInfo m!"Checked {n}. Axioms {axioms}"
