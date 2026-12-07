import Poincare4DModern.Outer.BKKPR20_Step2_SimultaneousTubeClearance5D
import Poincare4DModern.Outer.BKKPR20_Step2_ParallelBlockPasting5D

/-! Block neighborhoods for separated radius windows. The size of the
middle-level zones depends only on the active cores and the shell-path
constant, not on the current widths of tubes or the past slide count. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Filter Function Topology
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem exists_step2_separated_block_zones
    {M κ β : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → ℝ) (hr : Continuous r)
    (hrcompact : ∀ a b : ℝ, IsCompact (r ⁻¹' Icc a b))
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : HasControlledPaths r C)
    (core : κ → Set M)
    (hcoreCompact : ∀ j, IsCompact (core j))
    (hcoreTrace : ∀ j, IsSmooth2DTrace (core j))
    (hcorePath : ∀ j, IsPathConnected (core j))
    (hcoreDisj : Pairwise (Disjoint on core))
    (hcoreLF : LocallyFinite core)
    (S : β → Finset κ) (hS : ∀ b, (S b).Nonempty)
    (center : β → ℝ)
    (hactive : ∀ b j, j ∈ S b → ∀ x ∈ core j, |r x - center b| ≤ L)
    (hsep : ∀ b b', b ≠ b' → 2 * (L + C + 2) < |center b - center b'|)
    (htend : Tendsto center cofinite atTop) :
    ∃ U K : β → Set M,
      (∀ b, IsOpen (U b)) ∧ (∀ b, IsPathConnected (U b)) ∧
      (∀ b, IsCompact (K b)) ∧ (∀ b, U b ⊆ K b) ∧
      LocallyFinite K ∧ Pairwise (Disjoint on K) ∧
      (∀ b j, j ∈ S b → core j ⊆ U b) ∧
      (∀ b j, j ∉ S b → Disjoint (K b) (core j)) ∧
      (∀ b x, x ∈ K b → |r x - center b| ≤ L + C + 2) := by
  classical
  letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Euc4 M
  have hex (b : β) : ∃ U : Set M, IsOpen U ∧ IsPathConnected U ∧
      IsCompact (closure U) ∧ (∀ j ∈ S b, core j ⊆ U) ∧
      (∀ j ∉ S b, Disjoint (closure U) (core j)) ∧
      (∀ x ∈ closure U, |r x - center b| ≤ L + C + 2) := by
    let a := center b - L - 1
    let c := center b + L + 1
    have hactive' : ∀ j ∈ S b, core j ⊆ r ⁻¹' Ioo a c := by
      intro j hj x hx
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hactive b j hj x hx)
      change a < r x ∧ r x < c
      dsimp only [a,c]
      constructor <;> linarith
    obtain ⟨V, hVo, hVp, hSV, hVdisj, hVwin⟩ :=
      exists_pathConnected_openSlab_avoiding_cores_4d r hr hrcompact C a c hC hp
        core hcoreCompact hcoreTrace (fun j => (hcorePath j).nonempty)
        hcoreDisj hcoreLF (S b) (hS b) hactive'
    obtain ⟨U, hUo, hUp, hclV, hSU⟩ :=
      exists_connected_neighborhood_closure_of_finite_cores hVo hVp core (S b)
        (fun j _ => hcoreCompact j) (fun j _ => hcorePath j) hSV
    have hclwin : closure U ⊆ r ⁻¹' Icc (a - C - 1) (c + C + 1) :=
      hclV.trans (hVwin.trans (preimage_mono Ioo_subset_Icc_self))
    refine ⟨U, hUo, hUp,
      (hrcompact _ _).of_isClosed_subset isClosed_closure hclwin, hSU,
      fun j hj => (hVdisj j hj).mono_left hclV, ?_⟩
    intro x hx
    have hw := hclwin hx
    change a - C - 1 ≤ r x ∧ r x ≤ c + C + 1 at hw
    dsimp only [a,c] at hw
    exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  choose U hUo hUp hKc hSU hKdisj hwin using hex
  let K := fun b => closure (U b)
  refine ⟨U, K, hUo, hUp, hKc, fun _ => subset_closure, ?_, ?_, hSU, hKdisj, hwin⟩
  · apply locallyFinite_of_radius_window r hr K
        (fun b => center b - (L + C + 2)) (fun b => center b + (L + C + 2))
    · intro b x hx
      obtain ⟨hl,hh⟩ := abs_le.mp (hwin b x hx)
      change center b - (L+C+2) ≤ r x ∧ r x ≤ center b + (L+C+2)
      constructor <;> linarith
    · rw [tendsto_atTop]
      intro B
      filter_upwards [htend.eventually (eventually_ge_atTop (B + (L+C+2)))] with b hb
      linarith
  · intro b b' hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hw := hwin b x hx
    have hw' := hwin b' x hx'
    have ht : |center b - center b'| ≤ 2 * (L+C+2) := by
      rw [abs_le] at hw hw' ⊢
      constructor <;> linarith [hw.1,hw.2,hw'.1,hw'.2]
    exact (not_lt_of_ge ht) (hsep b b' hne)

/-- A fixed stride suffices for all rounds: centers at integral multiples
of a positive bin width have pairwise separated windows in the same
residue class. -/
theorem step2_stride_separates
    (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (W : ℝ) (hW : 2 * W < (N : ℝ))
    {b b' : ℕ} (hne : b ≠ b') (hmod : b % N = b' % N) :
    2 * W < |(D : ℝ) * (b : ℝ) - (D : ℝ) * (b' : ℝ)| := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : b / N ≠ b' / N := by
    intro he
    have h₁ := Nat.mod_add_div b N
    have h₂ := Nat.mod_add_div b' N
    rw [hmod,he] at h₁
    exact hne (h₁.symm.trans h₂)
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hle : b + N ≤ b' := by
      have h₁ := Nat.mod_add_div b N
      have h₂ := Nat.mod_add_div b' N
      have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hh
      omega
    have hle' : (b : ℝ) + (N : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hle
    have hprod : (N : ℝ) ≤ (D : ℝ) * ((b' : ℝ) - b) := by
      calc (N : ℝ) ≤ (b' : ℝ) - b := by linarith
           _ ≤ (D : ℝ) * ((b' : ℝ) - b) := by nlinarith
    rw [abs_of_nonpos (by nlinarith : (D : ℝ) * b - (D : ℝ) * b' ≤ 0)]
    linarith
  · have hle : b' + N ≤ b := by
      have h₁ := Nat.mod_add_div b N
      have h₂ := Nat.mod_add_div b' N
      have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hh
      omega
    have hle' : (b' : ℝ) + (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    have hprod : (N : ℝ) ≤ (D : ℝ) * ((b : ℝ) - b') := by
      calc (N : ℝ) ≤ (b : ℝ) - b' := by linarith
           _ ≤ (D : ℝ) * ((b : ℝ) - b') := by nlinarith
    rw [abs_of_nonneg (by nlinarith : 0 ≤ (D : ℝ) * b - (D : ℝ) * b')]
    linarith

#print axioms exists_step2_separated_block_zones
#print axioms step2_stride_separates

end Poincare4DModern.Outer
