import B2CHalfBirthHeight
import B2CHalfBirthPi1
import B2CIsolatedZeroOneWindowR3b
import Lean

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts ZeroOne StandaloneR3b
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The admissible carrier is a box. Its unmarked physical end cuts
the index-one center off the axial birth and keeps the index-zero center. -/
theorem exists_single_critical_minimum :
    ∃ (S : StandaloneR3b.AdmissibleState admissible) (p : HW),
      Crit S.val = {p} ∧ Index S.val p = 0 := by
  obtain ⟨L⟩ := ZeroOne.literal_supported_height (ball (0:E5) (1/64))
    isOpen_ball (mem_ball_self (by norm_num))
  let M := halfSeedHeight L
  let : SigmaCompactSpace HW := b2c_ambient_sigmaCompactR3b
  obtain ⟨S,hf⟩ := exists_banded_state_of_physical_seed_height M
  have hp : Crit S.val = {minimum L} := by
    ext x
    change x ∈ carrier ∧ IsCriticalPointAt nativeModel S.val.f x ↔ x = minimum L
    rw [hf]
    change x ∈ carrier ∧ IsCriticalPointAt nativeModel (halfHeight L) x ↔ x = minimum L
    rw [halfHeight_critical]
    exact ⟨And.right,fun h => ⟨h.symm ▸ minimum_carrier L,h⟩⟩
  refine ⟨S,minimum L,hp,?_⟩
  change morseIndex nativeModel S.val.f (minimum L) = 0
  rw [hf]
  exact (half_minimum_index L).2

/-- Even with the fundamental-group input, supported isolation keeping
critical counts cannot furnish the requested 0/1 pair on this carrier. -/
theorem exists_no_count_preserving_zero_one_isolation :
    ∃ (S : StandaloneR3b.AdmissibleState admissible), Pi1Data triad ∧ Ordered S.val ∧
      0 < countIndex S.val 0 ∧ countIndex S.val 1 = 0 ∧
      ∀ T : StandaloneR3b.AdmissibleState admissible, (∀ k, countIndex T.val k = countIndex S.val k) →
        ¬ ∃ q ∈ Crit T.val, Index T.val q = 1 := by
  obtain ⟨S,p,hp,hi⟩ := exists_single_critical_minimum
  have hpC : p ∈ Crit S.val := hp.symm ▸ mem_singleton p
  have h0 : 0 < countIndex S.val 0 := by
    apply Nat.zero_lt_of_ne_zero
    intro h
    exact (b2c_countIndex_zero_iff _ _).mp h p hpC hi
  have h1 : countIndex S.val 1 = 0 := by
    apply (b2c_countIndex_zero_iff _ _).mpr
    intro q hq hq1
    have he : q = p := mem_singleton_iff.mp (show q ∈ {p} from hp ▸ hq)
    rw [he,hi] at hq1
    omega
  refine ⟨S,half_birth_box_pi1,?_,h0,h1,?_⟩
  · intro x hx y hy hxy
    have he : x = p := mem_singleton_iff.mp (show x ∈ {p} from hp ▸ hx)
    have he' : y = p := mem_singleton_iff.mp (show y ∈ {p} from hp ▸ hy)
    rw [he,he'] at hxy
    exact (lt_irrefl _ hxy).elim
  · intro T hk
    rintro ⟨q,hq,hq1⟩
    exact (b2c_countIndex_zero_iff _ _).mp ((hk 1).trans h1) q hq hq1

/-- The previously isolated producer is false as a universal claim on admissible inputs. -/
theorem not_prepared_zero_one_supply :
    ¬ B2CPreparedZeroOneCrossingSupplyR3b admissible := by
  intro prepare
  obtain ⟨S,hπ,ho,h0,_,hno⟩ := exists_no_count_preserving_zero_one_isolation
  obtain ⟨T,_,_,hcounts,C,hp,_,_⟩ := prepare hπ S ho h0
  exact hno T hcounts ⟨C.q,C.qcrit,by rw [C.adjacent,hp]⟩

theorem not_supported_zero_one_isolation :
    ¬ B2CSupportedZeroOneIsolationR3b admissible :=
  fun supply => not_prepared_zero_one_supply (prepared_zero_one_of_supported_isolationR3b supply)

/-- Ordinary 0/1 births and cancellations preserve the signed difference,
so even a sequence of these moves cannot reach the required output here. -/
theorem exists_zero_one_count_obstruction :
    ∃ (S : StandaloneR3b.AdmissibleState admissible), Pi1Data triad ∧ Ordered S.val ∧
      ∀ T : StandaloneR3b.AdmissibleState admissible,
        (countIndex T.val 0 : ℤ) - countIndex T.val 1 =
          (countIndex S.val 0 : ℤ) - countIndex S.val 1 →
        ¬ Allowed T.val {k | 1 ≤ k} := by
  obtain ⟨S,hπ,ho,h0,h1,_⟩ := exists_no_count_preserving_zero_one_isolation
  refine ⟨S,hπ,ho,?_⟩
  intro T hd hAllow
  have hZero : countIndex T.val 0 = 0 := (b2c_countIndex_zero_iff _ _).mpr (fun x hx he => by
    have h := hAllow x hx
    change 1 ≤ Index T.val x at h
    omega)
  omega

def signedCriticalCount (S : MorseState boundaryData) : ℤ :=
  (countIndex S 0 : ℤ) - countIndex S 1 + countIndex S 2 -
    countIndex S 3 + countIndex S 4 - countIndex S 5

/-- Keeping the higher counts and the signed Morse count obstructs even
a route that uses interior births and cancellations of other indices. -/
theorem exists_signed_count_obstruction :
    ∃ (S : StandaloneR3b.AdmissibleState admissible), Pi1Data triad ∧ Ordered S.val ∧
      ∀ T : StandaloneR3b.AdmissibleState admissible,
        (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k) →
        signedCriticalCount T.val = signedCriticalCount S.val →
        ¬ Allowed T.val {k | 1 ≤ k} := by
  obtain ⟨S,hπ,ho,h⟩ := exists_zero_one_count_obstruction
  refine ⟨S,hπ,ho,?_⟩
  intro T hk hs
  apply h T
  unfold signedCriticalCount at hs
  rw [hk 2 (by decide),hk 3 (by decide),hk 4 (by decide),hk 5 (by decide)] at hs
  omega

private local instance : IsManifold fiveModel ∞ HW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ HW
  infer_instance

private def referenceState : MorseState boundaryData where
  f := baseHeight
  smooth := baseHeight_smooth
  fixed := fun _ _ => rfl
  range := fun _ hx => hx.1
  critical := finite_empty.subset (fun x hx => (baseHeight_regular x hx.2).elim)
  nondegenerate := fun x _ h => (baseHeight_regular x h).elim
  critical_interior := fun x _ h => (baseHeight_regular x h).elim
  support := ⟨∅,⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl⟩
  V := ref
  V_smooth := ref_smooth
  V_fixed := fun _ _ => rfl
  negative := fun x _ _ => (ref_rate x).trans_lt (by norm_num)
  chart := fun x _ h => (baseHeight_regular x h).elim
  model := fun x _ h _ _ => (baseHeight_regular x h).elim
  joint_support := ⟨∅,⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩

/-- The example distinguishes the specified isolation route from the
frozen target, whose output allows a move with no index-one cancellation. -/
theorem unpaired_example_has_leaf_output :
    ∃ (S T : StandaloneR3b.AdmissibleState admissible) (p : HW),
      Crit S.val = {p} ∧ Index S.val p = 0 ∧ Changes S.val T.val ∧
        Allowed T.val {k | 1 ≤ k} ∧ (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k) := by
  obtain ⟨S,p,hp,hi⟩ := exists_single_critical_minimum
  let T : StandaloneR3b.AdmissibleState admissible :=
    ⟨referenceState,fun x hx => (baseHeight_regular x hx.2).elim⟩
  obtain ⟨K,hK,hf,hV⟩ := S.val.joint_support
  refine ⟨S,T,p,hp,hi,⟨K,hK,fun x hx => (hf hx).symm,fun x hx => (hV x hx).symm⟩,?_,?_⟩
  · exact fun x hx => (baseHeight_regular x hx.2).elim
  · intro k hk
    have hT : countIndex T.val k = 0 :=
      (b2c_countIndex_zero_iff _ _).mpr (fun x hx => (baseHeight_regular x hx.2).elim)
    have hS : countIndex S.val k = 0 := by
      apply (b2c_countIndex_zero_iff _ _).mpr
      intro x hx hxk
      have he : x = p := mem_singleton_iff.mp (show x ∈ {p} from hp ▸ hx)
      rw [he,hi] at hxk
      omega
    exact hT.trans hS.symm

end Poincare4D.B2S.HalfBirth

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in [`Poincare4D.B2S.HalfBirth.not_supported_zero_one_isolation,
      `Poincare4D.B2S.HalfBirth.not_prepared_zero_one_supply,
      `Poincare4D.B2S.HalfBirth.exists_signed_count_obstruction,
      `Poincare4D.B2S.HalfBirth.unpaired_example_has_leaf_output] do
    let xs ← collectAxioms n
    unless xs.all allowed.contains do throwError "Unexpected axioms for {n}: {xs}"
    logInfo m!"Checked {n}. Axioms {xs}"
