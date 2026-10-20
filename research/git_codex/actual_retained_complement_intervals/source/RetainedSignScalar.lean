import FiniteNegativeExcursions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.ActualRetainedComplementIntervals

/-- An actual closed retained parameter locus Q is encoded by a smooth scalar
on Icc01. Positive raw-tail islands outside Q are absorbed internally by a
bump supported AWAY from Q, so germs at real retained feet are unchanged. -/
theorem exists_retained_sign_scalar (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : ℝ)
    (Q : Set ℝ) (hQ : IsClosed Q) (hQraw : ∀ t ∈ Q, a ≤ φ t)
    (hKinput : IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ a ≤ φ t ∧ t ∉ Q}) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ t < 0 ↔ t ∉ Q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0 → t ∈ Q ∧ φ t = a) ∧
      ∀ t ∈ Q, ψ =ᶠ[𝓝 t] (fun s => φ s - a) := by
  let K : Set ℝ := Icc (0 : ℝ) 1 ∩ ({t : ℝ | a ≤ φ t} \ Q)
  have hK : IsCompact K := hKinput
  have hKQ : K ⊆ Qᶜ := fun _ hx => hx.2.2
  obtain ⟨O, hO, hKO, hclO, _hOc⟩ :=
    exists_open_between_and_isCompact_closure hK hQ.isOpen_compl hKQ
  obtain ⟨β, hβ, hβrange, hβsupport, hβone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO hK.isClosed hKO
  have hts : tsupport β ⊆ Qᶜ := by
    change closure (support β) ⊆ Qᶜ
    rw [hβsupport]
    exact hclO
  have hβzero (t : ℝ) (ht : t ∈ Q) : β =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hts h ht)
  obtain ⟨u, _hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by constructor <;> norm_num⟩)
    hφ.continuous.continuousOn
  let M : ℝ := max 0 (φ u - a) + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left 0 (φ u - a)]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : φ t - a < M := by
    have hh : φ t ≤ φ u := hmax ht
    dsimp [M]
    linarith [le_max_right 0 (φ u - a)]
  let ψ : ℝ → ℝ := fun t => φ t - a - M * β t
  have hlocal (t : ℝ) (ht : t ∈ Q) : ψ =ᶠ[𝓝 t] (fun s => φ s - a) := by
    filter_upwards [hβzero t ht] with s hs
    simp [ψ, hs]
  have hneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ t < 0 ↔ t ∉ Q := by
    constructor
    · intro hn hq
      have he := (hlocal t hq).eq_of_nhds
      rw [he] at hn
      linarith [hQraw t hq]
    · intro hnot
      by_cases hraw : a ≤ φ t
      · have hone : β t = 1 := (hβone t).mp ⟨ht, hraw, hnot⟩
        dsimp [ψ]
        rw [hone, mul_one]
        linarith [hbound t ht]
      · have hb : 0 ≤ β t := (hβrange ⟨t, rfl⟩).1
        have hmul : 0 ≤ M * β t := mul_nonneg hM.le hb
        dsimp [ψ]
        linarith [lt_of_not_ge hraw]
  refine ⟨ψ, (hφ.sub contDiff_const).sub (contDiff_const.mul hβ), hneg, ?_, hlocal⟩
  intro t ht hz
  have hq : t ∈ Q := by
    by_contra hn
    have hh := (hneg t ht).mpr hn
    rw [hz] at hh
    exact (lt_irrefl 0) hh
  refine ⟨hq, ?_⟩
  have he := (hlocal t hq).eq_of_nhds
  rw [hz] at he
  linarith

/-- Complete finite intervals of the ACTUAL complement of Q, not merely
negative sublevel pieces of the original φ. No bump or decomposition input. -/
theorem finite_retained_complement_intervals
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : ℝ)
    (Q : Set ℝ) (hQ : IsClosed Q) (hQraw : ∀ t ∈ Q, a ≤ φ t)
    (hKinput : IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ a ≤ φ t ∧ t ∉ Q})
    (hq0 : (0 : ℝ) ∈ Q) (hq1 : (1 : ℝ) ∈ Q)
    (h0 : a < φ 0) (h1 : a < φ 1)
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, φ t = a → deriv φ t ≠ 0) :
    ∃ (N : ℕ) (l r : Fin N → ℝ),
      (∀ i, 0 < l i ∧ l i < r i ∧ r i < 1 ∧ l i ∈ Q ∧ r i ∈ Q ∧
        φ (l i) = a ∧ φ (r i) = a ∧ deriv φ (l i) < 0 ∧ 0 < deriv φ (r i)) ∧
      (∀ i j, i < j → r i < l j) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ t ∉ Q} = ⋃ i, Ioo (l i) (r i) := by
  obtain ⟨ψ, hψ, hneg, hzero, hlocal⟩ := exists_retained_sign_scalar φ hφ a Q hQ hQraw hKinput
  have hderiv (t : ℝ) (ht : t ∈ Q) : deriv ψ t = deriv φ t := by
    calc
      deriv ψ t = deriv (fun s => φ s - a) t := (hlocal t ht).deriv_eq
      _ = deriv φ t := ((hφ.differentiable (by simp) t).hasDerivAt.sub_const a).deriv
  have hψtrans : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0 → deriv ψ t ≠ 0 := by
    intro t ht hz
    obtain ⟨hq, he⟩ := hzero t ht hz
    rw [hderiv t hq]
    exact htrans t ht he
  have hψ0 : 0 < ψ 0 := by rw [(hlocal 0 hq0).eq_of_nhds]; exact sub_pos.mpr h0
  have hψ1 : 0 < ψ 1 := by rw [(hlocal 1 hq1).eq_of_nhds]; exact sub_pos.mpr h1
  obtain ⟨N, l, r, hprops, hsep, hcover⟩ := finite_negative_excursions ψ
    (hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)) 0 hψtrans hψ0 hψ1
  refine ⟨N, l, r, ?_, hsep, ?_⟩
  · intro i
    obtain ⟨hl, hlr, hr, hzl, hzr, hdl, hdr⟩ := hprops i
    have hlI : l i ∈ Icc (0 : ℝ) 1 := ⟨hl.le, (hlr.trans hr).le⟩
    have hrI : r i ∈ Icc (0 : ℝ) 1 := ⟨(hl.trans hlr).le, hr.le⟩
    obtain ⟨hlQ, hlφ⟩ := hzero (l i) hlI hzl
    obtain ⟨hrQ, hrφ⟩ := hzero (r i) hrI hzr
    refine ⟨hl, hlr, hr, hlQ, hrQ, hlφ, hrφ, ?_, ?_⟩
    · rwa [hderiv (l i) hlQ] at hdl
    · rwa [hderiv (r i) hrQ] at hdr
  · rw [← hcover]
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [mem_ofPred_eq, ht, true_and, hneg t ht]
    · simp only [mem_ofPred_eq, ht, false_and]

end Poincare4D.ActualRetainedComplementIntervals
