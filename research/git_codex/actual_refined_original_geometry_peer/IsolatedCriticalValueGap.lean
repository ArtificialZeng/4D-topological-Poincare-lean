import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Basic

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical

namespace Poincare4D.ActualIsolatedCriticalValueGap

/-- A locally finite real set has a genuine punctured gap at EVERY center,
including a center which itself belongs to the set. -/
theorem exists_punctured_gap (B : Set ℝ)
    (hfinite : ∀ a b : ℝ, (B ∩ Icc a b).Finite) (c : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ t : ℝ, |t-c|<δ → t≠c → t∉B := by
  let K : Set ℝ := (B ∩ Icc (c-1) (c+1)) \ {c}
  have hK : K.Finite := (hfinite (c-1) (c+1)).sdiff
  have hc : c∈Kᶜ := by simp [K]
  obtain ⟨l,u,hlu,hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hK.isClosed.isOpen_compl.mem_nhds hc)
  let δ : ℝ := min 1 (min (c-l) (u-c))
  have hδ : 0<δ := lt_min (by norm_num) (lt_min (sub_pos.mpr hlu.1) (sub_pos.mpr hlu.2))
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro t ht htc htB
  have ht1 : |t-c|<1 := ht.trans_le (min_le_left _ _)
  have htl : |t-c|<c-l := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htu : |t-c|<u-c := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hlo,hhi⟩ := abs_lt.mp ht1
  have hlt : l<t := by have := (abs_lt.mp htl).1; linarith
  have htu' : t<u := by have := (abs_lt.mp htu).2; linarith
  apply hsub ⟨hlt,htu'⟩
  exact ⟨⟨htB,by constructor <;> linarith⟩,by simpa only [mem_singleton_iff] using htc⟩

/-- The entire closed band on the positive side is disjoint from B. -/
theorem right_closed_band_disjoint {B : Set ℝ} {c δ a b : ℝ}
    (hgap : ∀ t : ℝ, |t-c|<δ → t≠c → t∉B)
    (hca : c<a) (_hab : a≤b) (hbd : b<c+δ) : Disjoint (Icc a b) B := by
  apply Set.disjoint_left.mpr
  intro t ht htB
  have hct : c<t := hca.trans_le ht.1
  have htgap : |t-c|<δ := by rw [abs_of_pos (sub_pos.mpr hct)]; linarith [ht.2]
  exact hgap t htgap (ne_of_gt hct) htB

/-- The entire closed band on the negative side is disjoint from B. -/
theorem left_closed_band_disjoint {B : Set ℝ} {c δ a b : ℝ}
    (hgap : ∀ t : ℝ, |t-c|<δ → t≠c → t∉B)
    (hda : c-δ<a) (_hab : a≤b) (hbc : b<c) : Disjoint (Icc a b) B := by
  apply Set.disjoint_left.mpr
  intro t ht htB
  have htc : t<c := ht.2.trans_lt hbc
  have htgap : |t-c|<δ := by rw [abs_of_neg (sub_neg.mpr htc)]; linarith [ht.1]
  exact hgap t htgap (ne_of_lt htc) htB

/-- Explicit center-in-set witness: the puncture is necessary and genuine. -/
theorem singleton_has_punctured_gap (c : ℝ) :
    ∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c → t∉({c} : Set ℝ) :=
  exists_punctured_gap {c} (fun _ _ => (finite_singleton c).inter_of_left _) c

/-- The same contract is meaningful when the center is outside B as well. -/
theorem empty_has_punctured_gap (c : ℝ) :
    ∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c → t∉(∅ : Set ℝ) :=
  exists_punctured_gap ∅ (fun _ _ => (finite_empty : (∅ : Set ℝ).Finite).inter_of_left _) c

end Poincare4D.ActualIsolatedCriticalValueGap
