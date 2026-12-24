import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.IntervalRaiseLift
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.IntervalTriviality
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.IntervalLiftConsumer
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteLiftComposition
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteControlCover
import Mathlib.Order.RelClasses

noncomputable section

/-! Milnor's interval-retraction lift: ordered locally finite composition of
actual supported lifts. All covers, functions and representatives are produced
from local interval triviality; a global lift is not an input. -/

noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing.Microbundle
open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace T]

private theorem compose_raise_eq_one (lam : ι → C(A, unitInterval))
    (l : List ι) (a : A) (t : unitInterval) (i : ι) (hi : i ∈ l)
    (hone : lam i a = 1) :
    composeBase (fun j ↦ intervalRaise (lam j)) l (a, t) = (a, 1) := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j l ih =>
    have hfst : (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).1 = a :=
      composeBase_preserves _ Prod.fst (fun _ _ ↦ rfl) l (a,t)
    rcases List.mem_cons.mp hi with rfl | hi
    · apply Prod.ext
      · exact hfst
      · change max (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).2
          (lam i (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).1) = 1
        rw [hfst, hone]
        exact max_eq_right (unitInterval.le_one _)
    · change intervalRaise (lam j) (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)) = _
      rw [ih hi]
      exact Prod.ext rfl (max_eq_left (unitInterval.le_one _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The locally trivial cylinders are consumed by an actual lift construction.
This intermediate form also records exactly what Lemma 6.8 must supply. -/
theorem exists_intervalRetractionLift_of_local_trivializations
    [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E (A × unitInterval) T)
    (V : ι → Opens A) (hcover : ⋃ i, (V i : Set A) = univ)
    (ht : ∀ i, (pullback ξ (intervalNeighbourhoodInclusion (V i))).IsTrivial) :
    Nonempty (BundleMapRepresentative ξ ξ (intervalRetraction A)) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨lam, _P, _hPc, _hPf, _hPcover, _hPV, _hPone, hKfin, hKV, hnear⟩ :=
    MicrobundleHomotopy.exists_subordinate_max_functions
      (fun i ↦ (V i : Set A)) (fun i ↦ (V i).isOpen) hcover
  let K : ι → Set A := fun i ↦ tsupport (fun a ↦ (lam i a : ℝ))
  have hstage (i : ι) : ∃ R : BundleMapRepresentative ξ ξ (intervalRaise (lam i)),
      ∀ z ∈ R.source, lam i (ξ.projection z).1 ≤ (ξ.projection z).2 → R.toFun z = z :=
    exists_intervalRaise_lift ξ (lam i) (V i) (hKV i) (ht i)
  choose R hR using hstage
  obtain ⟨C, F, hCc, hCf, hCcover, hcontrol⟩ :=
    MicrobundleHomotopy.exists_locallyFinite_control_cover K hKfin
  let active : ι → A → Bool := fun i a ↦ decide (a ∈ K i)
  have hfix : ∀ i z, z ∈ (R i).source → active i (ξ.projection z).1 = false →
      (R i).toFun z = z := by
    intro i z hz hinactive
    have hout : (ξ.projection z).1 ∉ K i := of_decide_eq_false hinactive
    have hzero : lam i (ξ.projection z).1 = 0 :=
      Subtype.ext (image_eq_zero_of_notMem_tsupport (f := fun a ↦ (lam i a : ℝ)) hout)
    apply hR i z hz
    rw [hzero]
    exact unitInterval.nonneg _
  let D : A → Set (A × unitInterval) := fun j ↦ Prod.fst ⁻¹' C j
  have hDc : ∀ j, IsClosed (D j) := fun j ↦ (hCc j).preimage continuous_fst
  have hDf : LocallyFinite D := hCf.preimage_continuous continuous_fst
  have hDcover : ⋃ j, D j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro p
    exact iUnion_eq_univ_iff.mp hCcover p.1
  have hbase : ∀ j p, p ∈ D j →
      composeBase (fun i ↦ intervalRaise (lam i)) ((F j).sort (· ≤ ·)) p = intervalRetraction A p := by
    intro j p hp
    obtain ⟨i, hi⟩ := hnear p.1
    have hone : lam i p.1 = 1 := mem_of_mem_nhds (x := p.1) hi
    have hKi : p.1 ∈ K i := by
      apply subset_closure
      change (lam i p.1 : ℝ) ≠ 0
      rw [hone]
      exact one_ne_zero
    exact compose_raise_eq_one lam ((F j).sort (· ≤ ·)) p.1 p.2 i
      ((Finset.mem_sort (· ≤ ·)).mpr (hcontrol j i ⟨p.1, hKi, hp⟩)) hone
  obtain ⟨G, _hG⟩ := exists_pasting_of_filtered_words ξ
    (fun i ↦ intervalRaise (lam i)) R Prod.fst (fun _ _ ↦ rfl) active hfix
    D hDc hDf hDcover (fun j ↦ (F j).sort (· ≤ ·)) (intervalRetraction A) hbase
    (fun j k p hj hk ↦ MicrobundleHomotopy.control_cover_active_words_eq
      K C F hcontrol hj hk)
  exact ⟨G⟩

/-- Milnor Lemma 6.9: the specific whole-interval retraction has a genuine
bundle-map representative on an open neighbourhood of the entire section. -/
theorem exists_intervalRetractionLift [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E (A × unitInterval) T) :
    Nonempty (BundleMapRepresentative ξ ξ (intervalRetraction A)) := by
  classical
  choose V hb ht using exists_local_interval_trivialization ξ
  exact exists_intervalRetractionLift_of_local_trivializations ξ V
    (iUnion_eq_univ_iff.mpr fun a ↦ ⟨a, hb a⟩) ht

end PunctureSmoothing.Microbundle
