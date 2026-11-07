import TypeIIRefinedSameLimitAnalysis

/-!
# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: refined address classes and the fibre law of the SAME limit

`same_addresses` works on the SAME refined persistent set `Γ = ⋂ n, ⋃ q, pieceAt n q`. It returns:
- compactness (finite unions, `finite_refinedAt`) and `Γ ⊆ truncDisk 2`;
- Cantor EXIT of `Θinf` on `Γ` (`exists_openGap_of_mem_compl`);
- a unique coherent refined address for each point (same-stage disjointness and strict nesting);
- the `4 η n` separation (`8 η n` minus two `2 η n` errors), and the exact fibre law (`η n → 0`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

open Set Metric Topology Filter
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIRefinedAllDepth (RefinedAt pieceAt parentAt)
open Poincare4D.BingShrinking.Whitehead (truncDisk)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

variable {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)}

/-- **Refined address classes of the SAME limit.** -/
theorem same_addresses (L : ℝ) (m₀ : ℕ) (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → RefinedAt T D w n → ℝ)
    (η : ℕ → ℝ) (Θinf : ℝ × ℝ → ℝ)
    (hgK : ∀ (n : ℕ) (q : RefinedAt T D w n), IsCompact (pieceAt T D w L n q))
    (hgD : ∀ (n : ℕ) (q q' : RefinedAt T D w n), q ≠ q' → Disjoint (pieceAt T D w L n q) (pieceAt T D w L n q'))
    (hnest : ∀ (n : ℕ) (q : RefinedAt T D w (n + 1)),
      pieceAt T D w L (n + 1) q ⊆ interior (pieceAt T D w L n (parentAt T D w n q)))
    (hsub0 : ∀ q : RefinedAt T D w 0, pieceAt T D w L 0 q ⊆ truncDisk 2)
    (hpos : ∀ n, 0 < η n)
    (hplat : ∀ n (q : RefinedAt T D w n), ∀ x ∈ pieceAt T D w L n q, Θ n x = b n q)
    (hsep : ∀ n (q q' : RefinedAt T D w n), q ≠ q' → 8 * η n ≤ |b n q - b n q'|)
    (hdecay : ∀ n m, η (n + m) ≤ η n * (1 / 2 : ℝ) ^ m)
    (hbound : ∀ (n : ℕ) (x : ℝ × ℝ), |Θinf x - Θ n x| ≤ 2 * η n)
    (hgapInf : ∀ (n : ℕ) (q : RefinedAt T D w n) (x : ℝ × ℝ), x ∈ pieceAt T D w L n q →
      ∀ u : List Bool, u.length < m₀ + n + 4 → Θinf x ∉ closedGap u)
    (hIoo : ∀ x, Θinf x ∈ Ioo (0 : ℝ) 1) :
    IsCompact (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q) ∧
    (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q) ⊆ truncDisk 2 ∧
    (∀ x ∈ (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q), Θinf x ∈ cantorExitLevels) ∧
    (∀ x ∈ (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q), ∃! i : (n : ℕ) → RefinedAt T D w n,
      (∀ n : ℕ, x ∈ pieceAt T D w L n (i n)) ∧ (∀ n : ℕ, i n = parentAt T D w n (i (n + 1)))) ∧
    (∀ (n : ℕ) (q q' : RefinedAt T D w n) (x y : ℝ × ℝ), x ∈ pieceAt T D w L n q → y ∈ pieceAt T D w L n q' →
      q ≠ q' → 4 * η n ≤ |Θinf x - Θinf y|) ∧
    (∀ x ∈ (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q),
      ∀ y ∈ (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q),
        Θinf x = Θinf y ↔ ∀ n : ℕ, ∃ q : RefinedAt T D w n, x ∈ pieceAt T D w L n q ∧ y ∈ pieceAt T D w L n q) := by
  classical
  set Γ := ⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w L n q with hΓ
  have hmemΓ : ∀ {x}, x ∈ Γ → ∀ n, ∃ q : RefinedAt T D w n, x ∈ pieceAt T D w L n q := fun hx n =>
    mem_iUnion.1 (mem_iInter.1 hx n)
  have hfin : ∀ n : ℕ, IsCompact (⋃ q : RefinedAt T D w n, pieceAt T D w L n q) := fun n => by
    have := Poincare4D.ActualTypeIIRefinedAllDepth.finite_refinedAt T D w n
    exact isCompact_iUnion fun q => hgK n q
  have huniq : ∀ (n : ℕ) (a a' : RefinedAt T D w n) {x : ℝ × ℝ},
      x ∈ pieceAt T D w L n a → x ∈ pieceAt T D w L n a' → a = a' := fun n a a' x ha ha' =>
    by_contra fun hne => (hgD n a a' hne).ne_of_mem ha ha' rfl
  have hsep4 : ∀ (n : ℕ) (q q' : RefinedAt T D w n) (x y : ℝ × ℝ), x ∈ pieceAt T D w L n q →
      y ∈ pieceAt T D w L n q' → q ≠ q' → 4 * η n ≤ |Θinf x - Θinf y| := by
    intro n q q' x y hx hy hne
    have e1 := hplat n q x hx
    have e2 := hplat n q' y hy
    have h8 := hsep n q q' hne
    have hb1 := abs_le.1 (hbound n x)
    have hb2 := abs_le.1 (hbound n y)
    rw [e1] at hb1
    rw [e2] at hb2
    rcases le_abs'.1 h8 with h | h
    · exact le_abs'.2 (Or.inl (by linarith [hb1.1, hb1.2, hb2.1, hb2.2]))
    · exact le_abs'.2 (Or.inr (by linarith [hb1.1, hb1.2, hb2.1, hb2.2]))
  refine ⟨(hfin 0).of_isClosed_subset (isClosed_iInter fun n => (hfin n).isClosed) (iInter_subset _ 0),
    (iInter_subset _ 0).trans (iUnion_subset hsub0), ?_, ?_, hsep4, ?_⟩
  · -- Cantor EXIT on the persistent set
    intro x hx
    have hnogap : ∀ u : List Bool, Θinf x ∉ closedGap u := by
      intro u
      obtain ⟨q, hq⟩ := hmemΓ hx u.length
      exact hgapInf u.length q x hq u (by omega)
    refine ⟨⟨?_, hIoo x⟩, ?_⟩
    · by_contra hc
      obtain ⟨u, hu⟩ := DS045CantorGapIntervals.exists_openGap_of_mem_compl (Ioo_subset_Icc_self (hIoo x)) hc
      exact hnogap u (Ioo_subset_Icc_self hu)
    · simp only [mem_iUnion, not_exists]
      exact hnogap
  · -- unique coherent refined addresses
    intro x hx
    choose i hi using hmemΓ hx
    refine ⟨i, ⟨hi, fun n => huniq n _ _ (hi n) ?_⟩, fun i' hi' => funext fun n => huniq n _ _ (hi'.1 n) (hi n)⟩
    exact interior_subset (hnest n (i (n + 1)) (hi (n + 1)))
  · -- the exact fibre law
    intro x hx y hy
    constructor
    · intro heq n
      obtain ⟨q, hq⟩ := hmemΓ hx n
      obtain ⟨q', hq'⟩ := hmemΓ hy n
      by_cases hne : q = q'
      · subst hne
        exact ⟨q, hq, hq'⟩
      · have h4 := hsep4 n q q' x y hq hq' hne
        rw [heq, sub_self, abs_zero] at h4
        linarith [hpos n]
    · intro hall
      have hle : ∀ n : ℕ, |Θinf x - Θinf y| ≤ 4 * (η 0 * (1 / 2 : ℝ) ^ n) := by
        intro n
        obtain ⟨q, hxq, hyq⟩ := hall n
        have hb1 := abs_le.1 (hbound n x)
        have hb2 := abs_le.1 (hbound n y)
        rw [hplat n q x hxq] at hb1
        rw [hplat n q y hyq] at hb2
        have hd : η n ≤ η 0 * (1 / 2 : ℝ) ^ n := by simpa using hdecay 0 n
        exact abs_le.2 ⟨by linarith [hb1.1, hb1.2, hb2.1, hb2.2, hd], by linarith [hb1.1, hb1.2, hb2.1, hb2.2, hd]⟩
      have hlim : Tendsto (fun n : ℕ => 4 * (η 0 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (η 0)).const_mul 4
        simpa using this
      have h0 : |Θinf x - Θinf y| ≤ 0 := ge_of_tendsto' hlim hle
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Poincare4D.ActualTypeIIRefinedSameLimit
