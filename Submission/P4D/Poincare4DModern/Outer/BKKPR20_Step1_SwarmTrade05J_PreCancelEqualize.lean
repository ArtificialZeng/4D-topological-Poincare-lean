import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05J_LevelShiftEngine
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_ActualCancellations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #6 Final Seal — Pre-Cancellation Exact Survivor Equalizer (`05J_PreCancelEqualize`)

Before invoking the two directed `04B` cancellations on the prepared belt-birth-twist output
`W2SwarmBeltBirthTwistOutput5D`, every forward-born surviving index-3 critical point `q₃ (.inl i)`
lies inside the isolated open strip-projection sector `strip.π_M4⁻¹ (O (.inl i))` strictly above
its paired index-2 partner `q₂ (.inl i)`, and symmetrically every reverse-born surviving index-2
critical point `q₂ (.inr j)` lies inside `strip.π_M4⁻¹ (O (.inr j))` strictly below `q₃ (.inr j)`.

Using `w2_swarm_exists_invariant_tube_bump_5d` and `w2_swarm_simultaneous_height_shift_5d`
(leaving `X = R.X_tw` identically unchanged!), we simultaneously move:
- every `q₃ (.inl i)` UP from `(2.41, 2.43)` to the **exact common height `2.46`**, and
- every `q₂ (.inr j)` DOWN from `(2.57, 2.59)` to the **exact common height `2.54`**,
inside compact invariant tubes completely disjoint from shrunk cancellation charts of `q₂ (.inl i)`
and `q₃ (.inr j)` and preserving all transit height bounds.

Calling `w2_swarm_belt_cancel_inputs_5d` and `w2_swarm_cancel_both_directed_5d` then produces
`W2SwarmFourLevelSurvivors5D T`: a bounded-spread Morse pair whose ONLY critical levels are the
exact four levels `2`, `2.46`, `2.54`, `3` (eliminating all same-window saddle-to-saddle
connections before leveling!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- Post-cancellation survivor certificate with EXACT four critical heights `2`, `2.46`, `2.54`, `3`
and adapted Morse germs at every critical point. -/
structure W2SwarmFourLevelSurvivors5D (T : WallTrappedSelfIndexedStructure hU D eU δ) where
  g : CappedInterior U → ℝ
  Y : SmoothVectorField 5 (CappedInterior U)
  R : ℝ
  hR : 0 ≤ R
  hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g
  hm : IsMorse 5 g
  hb : ∀ x, -(1 / 2 : ℝ) < g x ∧ g x < 11 / 2
  hnn : ∀ x, 0 ≤ Y.lieDeriv g x
  hpos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x
  hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
    IsPosCollinearCurve Y γ a b → |T.r_sm (γ b).1 - T.r_sm (γ a).1| ≤ R
  hends : ∀ x, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 →
    g x = T.F_self x.1 ∧ Y.toFun x = T.X_self.toFun x
  hcharts : ∀ x, IsCriticalPt 5 g x →
    ((g x = 2 ∨ g x = 2.54) ∧ W2SwarmAdaptedGerm5D g Y x 2) ∨
    ((g x = 3 ∨ g x = 2.46) ∧ W2SwarmAdaptedGerm5D g Y x 3)

/-! ## Section 1 — Strip-Sector Trapping Inside Disjoint Protected Birth Sectors `O k` -/

section StripSectorTrapping

private lemma morseQuad_2_ring_5d (η θ : ℝ) (hη : 0 ≤ η) :
    morseQuad 2 5 (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0) = -η := by
  unfold morseQuad
  simp only [Finset.sum_filter, Fin.sum_univ_five, mkEuc5_zero, mkEuc5_one, mkEuc5_two,
    mkEuc5_three, mkEuc5_four]
  norm_num
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq := Real.sq_sqrt hη
  nlinarith [mul_pow (Real.sqrt η) (Real.cos θ) 2, mul_pow (Real.sqrt η) (Real.sin θ) 2]

/-- Any `B.X_born`-positive-collinear curve staying in `{2.40 < B.F_born < 2.60}` that starts in
`B.K_box k₀` never visits any other `B.K_box k` (`k ≠ k₀`) and stays inside
`{9/4 < F < 11/4 ∧ strip.π_M4 ∈ O k₀}` throughout `[a, b]`. -/
private lemma w2_swarm_05j_birth_sector_fwd_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {c : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X (9 / 4) c (11 / 4) hreg)
    (hband : ∀ x, (9 / 4 : ℝ) < F x → F x < 11 / 4 → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWlf : LocallyFinite W)
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hO : ∀ k x, x ∈ W k → strip.π_M4 x ∈ O k)
    (hWband : ∀ k x, x ∈ W k → (9 / 4 : ℝ) < F x ∧ F x < 11 / 4)
    (k₀ : ι) {a b : ℝ} (_hab : a ≤ b) {α : ℝ → M}
    (hα : IsPosCollinearCurve B.X_born α a b)
    (hαa : α a ∈ B.K_box k₀)
    (hαG : ∀ t ∈ Set.Icc a b, (2.40 : ℝ) < B.F_born (α t) ∧ B.F_born (α t) < 2.60) :
    ∀ t ∈ Set.Icc a b, (9 / 4 : ℝ) < F (α t) ∧ F (α t) < 11 / 4 ∧ strip.π_M4 (α t) ∈ O k₀ := by
  let K_other : Set M := ⋃ (k : {k : ι // k ≠ k₀}), B.K_box k.1
  have hKother_cl : IsClosed K_other :=
    ((hWlf.comp_injective Subtype.val_injective).subset fun k => (B.hK_cpt k.1).2).isClosed_iUnion
      fun k => (B.hK_cpt k.1).1.isClosed
  have hno_other : ∀ t ∈ Set.Icc a b, α t ∉ K_other := by
    by_contra h
    push Not at h
    let S : Set ℝ := {t ∈ Set.Icc a b | α t ∈ K_other}
    have hS_ne : S.Nonempty := h
    have hS_cl : IsClosed S := hα.1.preimage_isClosed_of_isClosed isClosed_Icc hKother_cl
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem hS_ne ⟨a, fun _ ht => ht.1.1⟩
    obtain ⟨⟨k₁, hk₁_ne⟩, ht₁_K₁⟩ := Set.mem_iUnion.mp ht₁_mem.2
    have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun hEq => by
      have h1 : α a ∈ W k₀ := (B.hK_cpt k₀).2 hαa
      have h2 : α a ∈ W k₁ := (B.hK_cpt k₁).2 (hEq ▸ ht₁_K₁)
      exact Set.disjoint_left.mp (hOpw hk₁_ne) (hO k₁ _ h2) (hO k₀ _ h1)
    let S₀ : Set ℝ := {t ∈ Set.Icc a t₁ | α t ∈ B.K_box k₀}
    have hS₀_ne : S₀.Nonempty := ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, hαa⟩
    have hS₀_cl : IsClosed S₀ :=
      (hα.1.mono (Set.Icc_subset_Icc_right ht₁_mem.1.2)).preimage_isClosed_of_isClosed
        isClosed_Icc (B.hK_cpt k₀).1.isClosed
    let t₀ : ℝ := sSup S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_cl.csSup_mem hS₀_ne ⟨t₁, fun _ ht => ht.1.2⟩
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun hEq => by
      have h1 : α t₁ ∈ W k₀ := (B.hK_cpt k₀).2 (hEq ▸ ht₀_mem.2)
      have h2 : α t₁ ∈ W k₁ := (B.hK_cpt k₁).2 ht₁_K₁
      exact Set.disjoint_left.mp (hOpw hk₁_ne) (hO k₁ _ h2) (hO k₀ _ h1)
    have hα_X : IsPosCollinearCurve X α t₀ t₁ := by
      refine ⟨hα.1.mono (Set.Icc_subset_Icc ht₀_mem.1.1 ht₁_mem.1.2), fun t ht => ?_⟩
      obtain ⟨c_t, hc_pos, hder⟩ := hα.2 t ⟨lt_of_le_of_lt ht₀_mem.1.1 ht.1, lt_of_lt_of_le ht.2 ht₁_mem.1.2⟩
      refine ⟨c_t, hc_pos, fun e he hsrc => ?_⟩
      have hnot : ∀ k, α t ∉ B.K_box k := fun k hk => by
        by_cases hkk : k = k₀
        · subst hkk
          have hmem : t ∈ S₀ := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hk⟩
          exact not_lt.mpr (le_csSup ⟨t₁, fun _ hs => (by exact hs.1.2)⟩ hmem) ht.1
        · have hmem : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩,
            Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩⟩
          exact not_lt.mpr (csInf_le ⟨a, fun _ hs => (by exact hs.1.1)⟩ hmem) ht.2
      have hcv : chartVec e B.X_born.toFun (e (α t)) = chartVec e X.toFun (e (α t)) := by
        unfold chartVec; rw [e.left_inv hsrc, B.hX_out (α t) hnot]
      have hd := hder e he hsrc
      rwa [hcv] at hd
    have hproj := w2_swarm_strip_collinear_projection hnn strip hband ht₀_lt_t₁.le hα_X
      (hWband k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)).1 (hWband k₁ _ ((B.hK_cpt k₁).2 ht₁_K₁)).2
    exact Set.disjoint_left.mp (hOpw hk₁_ne)
      (hO k₁ _ ((B.hK_cpt k₁).2 ht₁_K₁))
      (hproj ▸ hO k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2))
  intro t ht
  by_cases htk : α t ∈ B.K_box k₀
  · have hW := (B.hK_cpt k₀).2 htk
    exact ⟨(hWband k₀ _ hW).1, (hWband k₀ _ hW).2, hO k₀ _ hW⟩
  · have hnot_t : ∀ k, α t ∉ B.K_box k := fun k hk => by
      by_cases hkk : k = k₀
      · subst hkk; exact htk hk
      · exact hno_other t ht (Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩)
    have hFt : F (α t) = B.F_born (α t) := (B.hF_out (α t) hnot_t).symm
    have hFband : (9 / 4 : ℝ) < F (α t) ∧ F (α t) < 11 / 4 := by
      rw [hFt]; exact ⟨by linarith [(hαG t ht).1], by linarith [(hαG t ht).2]⟩
    let S₀ : Set ℝ := {s ∈ Set.Icc a t | α s ∈ B.K_box k₀}
    have hS₀_ne : S₀.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hαa⟩
    have hS₀_cl : IsClosed S₀ :=
      (hα.1.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc (B.hK_cpt k₀).1.isClosed
    let t₀ : ℝ := sSup S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_cl.csSup_mem hS₀_ne ⟨t, fun _ hs => hs.1.2⟩
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun hEq => htk (hEq ▸ ht₀_mem.2)
    have hα_X : IsPosCollinearCurve X α t₀ t := by
      refine ⟨hα.1.mono (Set.Icc_subset_Icc ht₀_mem.1.1 ht.2), fun s hs => ?_⟩
      obtain ⟨c_s, hc_pos, hder⟩ := hα.2 s ⟨lt_of_le_of_lt ht₀_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      refine ⟨c_s, hc_pos, fun e he hsrc => ?_⟩
      have hnot : ∀ k, α s ∉ B.K_box k := fun k hk => by
        by_cases hkk : k = k₀
        · subst hkk
          have hmem : s ∈ S₀ := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hk⟩
          exact not_lt.mpr (le_csSup ⟨t, fun _ hr => (by exact hr.1.2)⟩ hmem) hs.1
        · exact hno_other s ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩ (Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩)
      have hcv : chartVec e B.X_born.toFun (e (α s)) = chartVec e X.toFun (e (α s)) := by
        unfold chartVec; rw [e.left_inv hsrc, B.hX_out (α s) hnot]
      have hd := hder e he hsrc
      rwa [hcv] at hd
    have hproj := w2_swarm_strip_collinear_projection hnn strip hband ht₀_lt.le hα_X
      (hWband k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)).1 hFband.2
    exact ⟨hFband.1, hFband.2, hproj ▸ hO k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)⟩

/-- Backward twin of `w2_swarm_05j_birth_sector_fwd_5d`: any `B.X_born`-positive-collinear curve
staying in `{2.40 < B.F_born < 2.60}` that ENDS in `B.K_box k₀` stays inside
`{9/4 < F < 11/4 ∧ strip.π_M4 ∈ O k₀}` throughout `[a, b]`. -/
private lemma w2_swarm_05j_birth_sector_bwd_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {c : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X (9 / 4) c (11 / 4) hreg)
    (hband : ∀ x, (9 / 4 : ℝ) < F x → F x < 11 / 4 → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWlf : LocallyFinite W)
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hO : ∀ k x, x ∈ W k → strip.π_M4 x ∈ O k)
    (hWband : ∀ k x, x ∈ W k → (9 / 4 : ℝ) < F x ∧ F x < 11 / 4)
    (k₀ : ι) {a b : ℝ} (_hab : a ≤ b) {α : ℝ → M}
    (hα : IsPosCollinearCurve B.X_born α a b)
    (hαb : α b ∈ B.K_box k₀)
    (hαG : ∀ t ∈ Set.Icc a b, (2.40 : ℝ) < B.F_born (α t) ∧ B.F_born (α t) < 2.60) :
    ∀ t ∈ Set.Icc a b, (9 / 4 : ℝ) < F (α t) ∧ F (α t) < 11 / 4 ∧ strip.π_M4 (α t) ∈ O k₀ := by
  let K_other : Set M := ⋃ (k : {k : ι // k ≠ k₀}), B.K_box k.1
  have hKother_cl : IsClosed K_other :=
    ((hWlf.comp_injective Subtype.val_injective).subset fun k => (B.hK_cpt k.1).2).isClosed_iUnion
      fun k => (B.hK_cpt k.1).1.isClosed
  have hno_other : ∀ t ∈ Set.Icc a b, α t ∉ K_other := by
    by_contra h
    push Not at h
    let S : Set ℝ := {t ∈ Set.Icc a b | α t ∈ K_other}
    have hS_ne : S.Nonempty := h
    have hS_cl : IsClosed S := hα.1.preimage_isClosed_of_isClosed isClosed_Icc hKother_cl
    let t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_cl.csSup_mem hS_ne ⟨b, fun _ ht => ht.1.2⟩
    obtain ⟨⟨k₁, hk₁_ne⟩, ht₁_K₁⟩ := Set.mem_iUnion.mp ht₁_mem.2
    have ht₁_lt_b : t₁ < b := lt_of_le_of_ne ht₁_mem.1.2 fun hEq => by
      have h1 : α b ∈ W k₀ := (B.hK_cpt k₀).2 hαb
      have h2 : α b ∈ W k₁ := (B.hK_cpt k₁).2 (hEq ▸ ht₁_K₁)
      exact Set.disjoint_left.mp (hOpw hk₁_ne) (hO k₁ _ h2) (hO k₀ _ h1)
    let S₀ : Set ℝ := {t ∈ Set.Icc t₁ b | α t ∈ B.K_box k₀}
    have hS₀_ne : S₀.Nonempty := ⟨b, ⟨ht₁_lt_b.le, le_rfl⟩, hαb⟩
    have hS₀_cl : IsClosed S₀ :=
      (hα.1.mono (Set.Icc_subset_Icc_left ht₁_mem.1.1)).preimage_isClosed_of_isClosed
        isClosed_Icc (B.hK_cpt k₀).1.isClosed
    let t₀ : ℝ := sInf S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_cl.csInf_mem hS₀_ne ⟨t₁, fun _ ht => ht.1.1⟩
    have ht₁_lt_t₀ : t₁ < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun hEq => by
      have h1 : α t₁ ∈ W k₀ := (B.hK_cpt k₀).2 (hEq ▸ ht₀_mem.2)
      have h2 : α t₁ ∈ W k₁ := (B.hK_cpt k₁).2 ht₁_K₁
      exact Set.disjoint_left.mp (hOpw hk₁_ne) (hO k₁ _ h2) (hO k₀ _ h1)
    have hα_X : IsPosCollinearCurve X α t₁ t₀ := by
      refine ⟨hα.1.mono (Set.Icc_subset_Icc ht₁_mem.1.1 ht₀_mem.1.2), fun t ht => ?_⟩
      obtain ⟨c_t, hc_pos, hder⟩ := hα.2 t ⟨lt_of_le_of_lt ht₁_mem.1.1 ht.1, lt_of_lt_of_le ht.2 ht₀_mem.1.2⟩
      refine ⟨c_t, hc_pos, fun e he hsrc => ?_⟩
      have hnot : ∀ k, α t ∉ B.K_box k := fun k hk => by
        by_cases hkk : k = k₀
        · subst hkk
          have hmem : t ∈ S₀ := ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, hk⟩
          exact not_lt.mpr (csInf_le ⟨t₁, fun _ hs => (by exact hs.1.1)⟩ hmem) ht.2
        · have hmem : t ∈ S := ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩,
            Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩⟩
          exact not_lt.mpr (le_csSup ⟨b, fun _ hs => (by exact hs.1.2)⟩ hmem) ht.1
      have hcv : chartVec e B.X_born.toFun (e (α t)) = chartVec e X.toFun (e (α t)) := by
        unfold chartVec; rw [e.left_inv hsrc, B.hX_out (α t) hnot]
      have hd := hder e he hsrc
      rwa [hcv] at hd
    have hproj := w2_swarm_strip_collinear_projection hnn strip hband ht₁_lt_t₀.le hα_X
      (hWband k₁ _ ((B.hK_cpt k₁).2 ht₁_K₁)).1 (hWband k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)).2
    exact Set.disjoint_left.mp (hOpw hk₁_ne)
      (hO k₁ _ ((B.hK_cpt k₁).2 ht₁_K₁))
      (hproj.symm ▸ hO k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2))
  intro t ht
  by_cases htk : α t ∈ B.K_box k₀
  · have hW := (B.hK_cpt k₀).2 htk
    exact ⟨(hWband k₀ _ hW).1, (hWband k₀ _ hW).2, hO k₀ _ hW⟩
  · have hnot_t : ∀ k, α t ∉ B.K_box k := fun k hk => by
      by_cases hkk : k = k₀
      · subst hkk; exact htk hk
      · exact hno_other t ht (Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩)
    have hFt : F (α t) = B.F_born (α t) := (B.hF_out (α t) hnot_t).symm
    have hFband : (9 / 4 : ℝ) < F (α t) ∧ F (α t) < 11 / 4 := by
      rw [hFt]; exact ⟨by linarith [(hαG t ht).1], by linarith [(hαG t ht).2]⟩
    let S₀ : Set ℝ := {s ∈ Set.Icc t b | α s ∈ B.K_box k₀}
    have hS₀_ne : S₀.Nonempty := ⟨b, ⟨ht.2, le_rfl⟩, hαb⟩
    have hS₀_cl : IsClosed S₀ :=
      (hα.1.mono (Set.Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed
        isClosed_Icc (B.hK_cpt k₀).1.isClosed
    let t₀ : ℝ := sInf S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_cl.csInf_mem hS₀_ne ⟨t, fun _ hs => hs.1.1⟩
    have ht_lt : t < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun hEq => htk (hEq ▸ ht₀_mem.2)
    have hα_X : IsPosCollinearCurve X α t t₀ := by
      refine ⟨hα.1.mono (Set.Icc_subset_Icc ht.1 ht₀_mem.1.2), fun s hs => ?_⟩
      obtain ⟨c_s, hc_pos, hder⟩ := hα.2 s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 ht₀_mem.1.2⟩
      refine ⟨c_s, hc_pos, fun e he hsrc => ?_⟩
      have hnot : ∀ k, α s ∉ B.K_box k := fun k hk => by
        by_cases hkk : k = k₀
        · subst hkk
          have hmem : s ∈ S₀ := ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hk⟩
          exact not_lt.mpr (csInf_le ⟨t, fun _ hr => (by exact hr.1.1)⟩ hmem) hs.2
        · exact hno_other s ⟨ht.1.trans hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩ (Set.mem_iUnion.mpr ⟨⟨k, hkk⟩, hk⟩)
      have hcv : chartVec e B.X_born.toFun (e (α s)) = chartVec e X.toFun (e (α s)) := by
        unfold chartVec; rw [e.left_inv hsrc, B.hX_out (α s) hnot]
      have hd := hder e he hsrc
      rwa [hcv] at hd
    have hproj := w2_swarm_strip_collinear_projection hnn strip hband ht_lt.le hα_X
      hFband.1 (hWband k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)).2
    exact ⟨hFband.1, hFband.2, hproj.symm ▸ hO k₀ _ ((B.hK_cpt k₀).2 ht₀_mem.2)⟩

end StripSectorTrapping

/-! ## Section 2 — Pre-Cancellation Exact Survivor Equalizer + Both 04B Cancellations -/

section PreCancelEqualize

set_option maxHeartbeats 2400000 in
/-- **Four-Level Actual Cancellation (`w2_swarm_05j_four_level_cancel_5d`)**:
Equalizes every surviving forward-born index-3 critical point `q₃ (.inl i)` UP to exact height
`2.46` and every surviving reverse-born index-2 critical point `q₂ (.inr j)` DOWN to exact height
`2.54` inside their disjoint protected birth sectors BEFORE invoking `w2_swarm_cancel_both_directed_5d`,
producing `Nonempty (W2SwarmFourLevelSurvivors5D T)`. -/
theorem w2_swarm_05j_four_level_cancel_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel T.toBoundedSpread) (hNo : W2No05 T.toBoundedSpread)
    (hcharts : ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      W2SwarmAdaptedGerm5D (T.F_self ∘ Subtype.val) T.X_self x (T.critIdx x).1)
    (hzero : ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.toFun (e x) = 0)
    (hzeroR : ∀ x : CappedInterior U, IsCriticalPt 5 ((W2DirectedMorseData5D.reverse T).F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) Euc5,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.neg.toFun (e x) = 0)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9 / 4) (((2 : Fin 5).1 : ℝ) + 1 / 2) (11 / 4) (T.toBoundedSpread.regular_five_levels 2)) :
    let I₁ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 1}
    let I₄ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 4}
    ∀ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) i.1)
      (dataHi : ∀ i : I₄, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) i.1),
      W2SwarmBeltBirthTwistOutput5D T strip I₁ I₄ Subtype.val Subtype.val dataLo dataHi →
      Nonempty (W2SwarmFourLevelSurvivors5D T) := by
  intro I₁ I₄ dataLo dataHi hout
  let _ := T.toBoundedSpread.intermediateLevelChartedSpace 2
  let _ := T.toBoundedSpread.intermediateLevel_isManifold 2
  let _ : ChartedSpace Euc4 {x : CappedInterior U // (T.F_self ∘ Subtype.val) x = (((2 : Fin 5).1 : ℝ) + 1 / 2)} :=
    regularLevelChartedSpace T.F_self_smooth_int (T.toBoundedSpread.regular_five_levels 2)
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : CappedInterior U // (T.F_self ∘ Subtype.val) x = (((2 : Fin 5).1 : ℝ) + 1 / 2)} :=
    (regular_level_is_smooth_4manifold T.F_self_smooth_int (T.toBoundedSpread.regular_five_levels 2)).1
  unfold W2SwarmBeltBirthTwistOutput5D at hout
  dsimp only at hout
  obtain ⟨W, B, L, R, hWo, hWp, hWpw, hWlf, hW, hK, hcrit, hgerm, hborn, hLie, hOut, _, hSpread,
    O, hOo, hOpw, _, hO, _⟩ := hout
  let F : CappedInterior U → ℝ := T.F_self ∘ Subtype.val
  let r : CappedInterior U → ℝ := T.r_sm ∘ Subtype.val
  have hr_cont : Continuous r := T.r_sm_continuous.comp continuous_subtype_val
  let X := R.X_tw
  let G := B.F_born
  let q₂ := fun i => (B.e_box i).symm (localBirth23_p2 (B.δ i))
  let q₃ := fun i => (B.e_box i).symm (localBirth23_p3 (B.δ i))
  have hJlo : ∀ i : I₁, ∀ x ∈ W (.inl i), F x ∈ Set.Ioo (2.41 : ℝ) 2.43 := by
    intro i x hx; have h := abs_lt.mp (hW (.inl i) x hx).1; dsimp at h
    change _ < _ ∧ _ < _; dsimp [F]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hJhi : ∀ i : I₄, ∀ x ∈ W (.inr i), F x ∈ Set.Ioo (2.57 : ℝ) 2.59 := by
    intro i x hx; have h := abs_lt.mp (hW (.inr i) x hx).1; dsimp at h
    change _ < _ ∧ _ < _; dsimp [F]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hKlo : ∀ i : I₁, ∀ x ∈ B.K_box (.inl i), G x ∈ Set.Ioo (2.41 : ℝ) 2.43 := by
    intro i x hx; have h := abs_lt.mp (hK (.inl i) x hx); dsimp at h
    change _ < _ ∧ _ < _; dsimp [G]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hKhi : ∀ i : I₄, ∀ x ∈ B.K_box (.inr i), G x ∈ Set.Ioo (2.57 : ℝ) 2.59 := by
    intro i x hx; have h := abs_lt.mp (hK (.inr i) x hx); dsimp at h
    change _ < _ ∧ _ < _; dsimp [G]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let J : I₁ ⊕ I₄ → Set ℝ := Sum.elim (fun _ => Set.Ioo (2.41 : ℝ) 2.43) (fun _ => Set.Ioo (2.57 : ℝ) 2.59)
  have hWG := w2_swarm_birth_window_on_W_5d B hWpw J
    (fun i x hx => by cases i with | inl i => exact hJlo i x hx | inr i => exact hJhi i x hx)
    (fun i x hx => by cases i with | inl i => exact hKlo i x hx | inr i => exact hKhi i x hx)
  have hWband : ∀ k x, x ∈ W k → (9 / 4 : ℝ) < F x ∧ F x < 11 / 4 := fun k x hx => by
    cases k with
    | inl i => exact ⟨by linarith [(hJlo i x hx).1], by linarith [(hJlo i x hx).2]⟩
    | inr i => exact ⟨by linarith [(hJhi i x hx).1], by linarith [(hJhi i x hx).2]⟩
  have hX_eq_born_mid : ∀ x, (2.40 : ℝ) ≤ G x → G x ≤ 2.60 → X.toFun x = B.X_born.toFun x := fun x h1 h2 =>
    hOut x (fun hn => by linarith [hn.2]) (fun hn => by linarith [hn.1])
  have hWX : ∀ i x, x ∈ W i → X.toFun x = B.X_born.toFun x := fun i x hx => by
    have h := hWG i x hx
    cases i with
    | inl i => exact hX_eq_born_mid x (by linarith [h.1]) (by linarith [h.2])
    | inr i => exact hX_eq_born_mid x (by linarith [h.1]) (by linarith [h.2])
  have hAg : ∀ x, F x ≤ 2.28 ∨ 2.72 ≤ F x → G x = F x ∧ X.toFun x = T.X_self.toFun x := by
    intro x hx
    have hnot : ∀ i, x ∉ B.K_box i := fun i hi => by
      have hw := (B.hK_cpt i).2 hi
      cases i with
      | inl i => have hh := hJlo i x hw; rcases hx with h | h <;> linarith [hh.1, hh.2]
      | inr i => have hh := hJhi i x hw; rcases hx with h | h <;> linarith [hh.1, hh.2]
    have he : B.F_born x = F x := B.hF_out x hnot
    refine ⟨he, ?_⟩
    rw [hOut x (fun hn => by rw [he] at hn; rcases hx with hl | hu <;> linarith [hn.1, hn.2])
      (fun hn => by rw [he] at hn; rcases hx with hl | hu <;> linarith [hn.1, hn.2])]
    exact B.hX_out x hnot
  have hnn : ∀ x, 0 ≤ X.lieDeriv G x := fun x => by rw [hLie]; exact B.hX_nn x
  have hpos : ∀ x, 0 < X.lieDeriv G x ↔ ¬ IsCriticalPt 5 G x := fun x => by rw [hLie]; exact B.hX_pos x
  have hband : ∀ x, (9 / 4 : ℝ) < F x → F x < 11 / 4 → 0 < T.X_self.lieDeriv F x := by
    intro x hx hy
    apply (T.X_self_pos x).mpr; intro hc
    have he := hSame x hc; change F x = ((T.critIdx x).1 : ℝ) at he
    have hi : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
    rcases hi with hi | hi
    · have h' : ((T.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast hi
      linarith
    · have h' : (3 : ℝ) ≤ ((T.critIdx x).1 : ℝ) := by exact_mod_cast hi
      linarith
  have hOldHeight : ∀ x, IsCriticalPt 5 F x → F x = ((T.critIdx x).1 : ℝ) := hSame
  have hOldQ : ∀ x, IsCriticalPt 5 F x → G x = F x := fun x hx => (hgerm x hx).1.eq_of_nhds
  have hq₂crit : ∀ i, IsCriticalPt 5 G (q₂ i) := fun i => (hcrit _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  have hq₃crit : ∀ i, IsCriticalPt 5 G (q₃ i) := fun i => (hcrit _).mpr (Or.inr (Or.inr ⟨i, rfl⟩))
  obtain ⟨hqi₂, hqi₃, _⟩ := w2_swarm_born_partner_window_injective_5d B hWpw hborn
  have hbox₂ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m2 i) → (B.φ₂ i).symm z ∈ W i := fun i z hz =>
    B.hW_R i ((Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ2_cb i).2 ⟨z, hz, rfl⟩))
  have hbox₃ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m3 i) → (B.φ₃ i).symm z ∈ W i := fun i z hz =>
    B.hW_R i ((Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ3_cb i).2 ⟨z, hz, rfl⟩))
  have hbox₂_K : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m2 i) → (B.φ₂ i).symm z ∈ B.K_box i := fun i z hz => by
    rw [B.hK_eq i]
    exact (Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ2_cb i).2 ⟨z, hz, rfl⟩)
  have hbox₃_K : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m3 i) → (B.φ₃ i).symm z ∈ B.K_box i := fun i z hz => by
    rw [B.hK_eq i]
    exact (Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [(B.hparams i).1])))) ((B.hφ3_cb i).2 ⟨z, hz, rfl⟩)
  have hModel₂ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m2 i) → chartVec (B.φ₂ i) X.toFun z = morseGrad2 2 z :=
    fun i z hz => by unfold chartVec; rw [hWX i _ (hbox₂ i z hz)]; exact B.hφ2_X i z hz
  have hModel₃ : ∀ i z, z ∈ Metric.closedBall 0 (B.r_m3 i) → chartVec (B.φ₃ i) X.toFun z = morseGrad2 3 z :=
    fun i z hz => by unfold chartVec; rw [hWX i _ (hbox₃ i z hz)]; exact B.hφ3_X i z hz
  have hKG_all : ∀ a b s : ℝ, (0.25 : ℝ) ≤ a → b ≤ 4.75 →
      IsCompact {x : CappedInterior U | a ≤ G x ∧ G x ≤ b ∧ r x ≤ s} := fun a b s ha hb =>
    w2_swarm_compact_radial_slabs_of_band_edit B.hF_sm.continuous hr_cont
      (fun t => by
        convert T.toBoundedSpread.compact_int_band_sublevel t 0.25 4.75 (by norm_num) (by norm_num) using 1
        ext x; simp only [Set.mem_ofPred_eq, F, r, Function.comp_apply]; tauto)
      (fun x hx => (hAg x (hx.imp (fun h => by linarith) (fun h => by linarith))).1)
      a b s ha hb
  obtain ⟨_, hfin₁⟩ := w2_trade_critical_anchors_finite T.toBoundedSpread (fun i : I₁ => i.1) Subtype.val_injective (fun i => i.2.1)
  obtain ⟨_, hfin₄⟩ := w2_trade_critical_anchors_finite T.toBoundedSpread (fun i : I₄ => i.1) Subtype.val_injective (fun i => i.2.1)
  -- =====================================================================================
  -- STEP A: Shift every `q₃ (.inl i)` UP from `(2.41, 2.43)` to exact height `2.46`!
  -- =====================================================================================
  let GR₀ : CappedInterior U → ℝ := fun z => 5 - G z
  have hGR₀_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ GR₀ := contMDiff_const.sub B.hF_sm
  have hGR₀_morse : IsMorse 5 GR₀ := (w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).2 (B.hMorse T.F_self_isMorse)
  have hXr₀_nn : ∀ z, 0 ≤ X.neg.lieDeriv GR₀ z := fun z => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d B.hF_sm]; exact hnn z
  have hXr₀_pos : ∀ z, 0 < X.neg.lieDeriv GR₀ z ↔ ¬ IsCriticalPt 5 GR₀ z := fun z => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d B.hF_sm, (w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1]
    exact hpos z
  have hT_up : ∀ i : I₁,
      ∃ (T_i : Set (CappedInterior U)) (ρ_i : CappedInterior U → ℝ) (η_i : ℝ),
        0 < η_i ∧
        G (q₂ (.inl i)) + (G (q₃ (.inl i)) - G (q₂ (.inl i))) / 4 < G (q₃ (.inl i)) - 2 * η_i ∧
        G (q₃ (.inl i)) - η_i < 2.46 ∧
        IsCompact T_i ∧ q₃ (.inl i) ∈ T_i ∧
        (∀ z ∈ T_i, (9 / 4 : ℝ) < F z ∧ F z < 11 / 4 ∧ strip.π_M4 z ∈ O (.inl i) ∧
          |r z - T.r_sm i.1.1| < 17 + R.R_new + 2 ∧
          G (q₃ (.inl i)) - 2 * η_i ≤ G z ∧ G z ≤ 2.485) ∧
        (∀ z ∈ T_i, IsCriticalPt 5 GR₀ z → z = q₃ (.inl i)) ∧
        ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_i ∧
        (∀ z, ρ_i z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z ∉ T_i, ρ_i z = 0) ∧
        (ρ_i =ᶠ[𝓝 (q₃ (.inl i))] fun _ => 1) ∧
        (∀ z ∈ T_i, GR₀ z ∈ Set.Ioo (5 - 2.48) (GR₀ (q₃ (.inl i)) + η_i) → X.neg.lieDeriv ρ_i z = 0) := by
    intro i
    have hval := B.hvals (.inl i)
    have hΔ_pos : 0 < G (q₃ (.inl i)) - G (q₂ (.inl i)) := by dsimp [G, q₂, q₃]; linarith [hval.2.1]
    have hq3_hi : G (q₃ (.inl i)) < 2.43 := (hKlo i _ (hborn (.inl i)).2).2
    have hq3_lo : (2.41 : ℝ) < G (q₃ (.inl i)) := (hKlo i _ (hborn (.inl i)).2).1
    let r_m : ℝ := B.r_m3 (.inl i)
    have hrm_pos : 0 < r_m := (B.hparams (.inl i)).2.2.2.2.2.2.2.2.1
    obtain ⟨φR, hφR_ma, hφR_src, hφR_0, hφR_cb, hφR_img, hφR_F, hφR_X, hφR_coord⟩ :=
      w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := 5) hrm_pos (B.hφ3_ma (.inl i))
        (B.hφ3_src (.inl i)).1 (B.hφ3_src (.inl i)).2 (B.hφ3_cb (.inl i)).1
        (B.hφ3_F (.inl i)) (hModel₃ (.inl i))
    let η_i : ℝ := min (r_m ^ 2 / 32) (min ((G (q₃ (.inl i)) - G (q₂ (.inl i))) / 16) 0.001)
    have hη_pos : 0 < η_i := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hη_sm : 4 * η_i < r_m ^ 2 / 4 := by
      have h1 : η_i ≤ r_m ^ 2 / 32 := min_le_left _ _; nlinarith [sq_pos_of_pos hrm_pos]
    have hη_Δ : η_i ≤ (G (q₃ (.inl i)) - G (q₂ (.inl i))) / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_001 : η_i ≤ 0.001 := (min_le_right _ _).trans (min_le_right _ _)
    let K_cut : Set (CappedInterior U) :=
      {z : CappedInterior U | (2.40 : ℝ) ≤ G z ∧ G z ≤ 2.495 ∧ r z ≤ T.r_sm i.1.1 + 17 + R.R_new + 2}
    have hKcut_cpt : IsCompact K_cut := hKG_all 2.40 2.495 _ (by norm_num) (by norm_num)
    obtain ⟨Y_i, W_i, _, Φ_i, hWi_open, hKWi, _, _, _, hYi_eq, _, ⟨χ_i, _, hχi_Icc, hYi_smul⟩,
      hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
      exists_w2_compact_cutoff_flow_5d X.neg hKcut_cpt isOpen_univ (Set.subset_univ K_cut)
    have hYi_nn : ∀ z, 0 ≤ Y_i.lieDeriv GR₀ z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYi_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hχi_Icc z).1 (hXr₀_nn z)
    have hmono : ∀ z, Monotone (fun t => GR₀ (Φ_i t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hGR₀_sm (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hGR₀_sm (Set.mem_univ t)).deriv]; exact hYi_nn _)
    let Ω_i : Set (CappedInterior U) :=
      W_i ∩ {z : CappedInterior U | G (q₃ (.inl i)) < G z ∧ G z < 2.495 ∧
        (9 / 4 : ℝ) < F z ∧ F z < 11 / 4 ∧ strip.π_M4 z ∈ O (.inl i) ∧
        |r z - T.r_sm i.1.1| < 17 + R.R_new + 2}
    have hΩ_open : IsOpen Ω_i := by
      have hV_strip : IsOpen {z : CappedInterior U | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} :=
        (isOpen_lt continuous_const T.F_self_smooth_int.continuous).inter
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const)
      have hO_pre : IsOpen ({z : CappedInterior U | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inl i)) :=
        strip.hπ_sm.continuousOn.isOpen_inter_preimage hV_strip (hOo (.inl i))
      have hEq : Ω_i = ((W_i ∩ {z | G (q₃ (.inl i)) < G z ∧ G z < 2.495}) ∩
          ({z | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inl i))) ∩
          {z | |r z - T.r_sm i.1.1| < 17 + R.R_new + 2} := by
        ext z; simp only [Ω_i, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hEq]
      exact ((hWi_open.inter ((isOpen_lt continuous_const B.hF_sm.continuous).inter
        (isOpen_lt B.hF_sm.continuous continuous_const))).inter hO_pre).inter
        (isOpen_lt (hr_cont.sub continuous_const).abs continuous_const)
    have hΩ_pos : ∀ z ∈ Ω_i, 0 < X.neg.lieDeriv GR₀ z := fun z hz => by
      rw [hXr₀_pos, (w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1]
      intro hc
      rcases (hcrit z).mp hc with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 := hOldHeight z hOld
        have hnat : (T.critIdx z).1 ≤ 2 ∨ 3 ≤ (T.critIdx z).1 := by omega
        rcases hnat with hn | hn
        · have hle : ((T.critIdx z).1 : ℝ) ≤ 2 := by exact_mod_cast hn
          linarith [hz.2.2.2.1]
        · have hge : (3 : ℝ) ≤ ((T.critIdx z).1 : ℝ) := by exact_mod_cast hn
          linarith [hz.2.2.2.2.1]
      · by_cases hk : k = .inl i
        · subst hk; linarith [hz.2.1, hΔ_pos]
        · exact Set.disjoint_left.mp (hOpw hk) (hO k _ ((B.hK_cpt k).2 (hborn k).1)) hz.2.2.2.2.2.1
      · by_cases hk : k = .inl i
        · subst hk; linarith [hz.2.1]
        · exact Set.disjoint_left.mp (hOpw hk) (hO k _ ((B.hK_cpt k).2 (hborn k).2)) hz.2.2.2.2.2.1
    -- Every point on `S¹_asc(q₃ (.inl i); η_i)` flows backward under `Φ_i` (= forward under `X`)
    -- to `GR₀ = 5 - 2.485` staying inside `Ω_i`!
    have hS_down : ∀ θ : ℝ, ∃ T_h < 0,
        GR₀ (Φ_i T_h (φR.symm (mkEuc5 (Real.sqrt η_i * Real.cos θ) (Real.sqrt η_i * Real.sin θ) 0 0 0))) = 5 - 2.485 ∧
        ∀ t ∈ Set.Icc T_h 0,
          Φ_i t (φR.symm (mkEuc5 (Real.sqrt η_i * Real.cos θ) (Real.sqrt η_i * Real.sin θ) 0 0 0)) ∈ Ω_i := by
      intro θ
      let z_θ : Euc5 := mkEuc5 (Real.sqrt η_i * Real.cos θ) (Real.sqrt η_i * Real.sin θ) 0 0 0
      let x₀ : CappedInterior U := φR.symm z_θ
      have hzθ_cb : z_θ ∈ Metric.closedBall (0 : Euc5) r_m := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z_θ‖ ^ 2 = η_i := by
          rw [norm_sq_euc5]; simp only [z_θ, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          calc _ = (Real.sqrt η_i) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
               _ = η_i := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hη_pos.le]
        nlinarith [norm_nonneg z_θ, hη_sm, hrm_pos]
      have hx₀_Kbox : x₀ ∈ B.K_box (.inl i) := by
        have hmem : x₀ ∈ φR.symm '' Metric.closedBall (0 : Euc5) r_m := ⟨z_θ, hzθ_cb, rfl⟩
        rw [hφR_img] at hmem; rcases hmem with ⟨w, hw, hw_eq⟩; rw [← hw_eq]; exact hbox₃_K (.inl i) w hw
      have hx₀_W : x₀ ∈ W (.inl i) := (B.hK_cpt (.inl i)).2 hx₀_Kbox
      have hx₀_rad : |r x₀ - T.r_sm i.1.1| < 17 := (hW (.inl i) x₀ hx₀_W).2
      have hx₀_G : G x₀ = G (q₃ (.inl i)) + η_i := by
        have h1 := hφR_F z_θ hzθ_cb
        have hmq : morseQuad 2 5 z_θ = -η_i := morseQuad_2_ring_5d η_i θ hη_pos.le
        dsimp [GR₀] at h1; linarith
      -- Use forward flow `Ψ t z := Φ_i (-t) z` (integral curve of `Y_i.neg`) and forward dichotomy on `G`!
      let Ψ : ℝ → CappedInterior U → CappedInterior U := fun t z => Φ_i (-t) z
      have hΨ0 : ∀ z, Ψ 0 z = z := fun z => by dsimp [Ψ]; rw [neg_zero, hΦ0]
      have hΨadd : ∀ s t z, Ψ s (Ψ t z) = Ψ (s + t) z := fun s t z => by
        dsimp [Ψ]; rw [hΦadd]; congr 1; ring
      have hΨsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Ψ) :=
        hΦsm.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
      have hΨcurv : ∀ z, Y_i.neg.IsIntegralCurve (fun t => Ψ t z) Set.univ := fun z =>
        w2_swarm_escape_isIntegralCurve_neg_reverse_5d (hΦcurv z)
      have hYneg_eq : ∀ z ∈ W_i, Y_i.neg.toFun z = X.toFun z := fun z hz => by
        change (-1 : ℝ) • Y_i.toFun z = X.toFun z
        rw [hYi_eq z hz]; change (-1 : ℝ) • ((-1 : ℝ) • X.toFun z) = X.toFun z; rw [smul_smul]; norm_num
      have hYneg_smul : ∀ z, Y_i.neg.toFun z = χ_i z • X.toFun z := fun z => by
        change (-1 : ℝ) • Y_i.toFun z = χ_i z • X.toFun z
        rw [hYi_smul z]; change (-1 : ℝ) • (χ_i z • ((-1 : ℝ) • X.toFun z)) = _
        rw [smul_smul, smul_smul]; congr 1; ring
      have hKx_cpt : IsCompact {z : CappedInterior U | (2.40 : ℝ) ≤ G z ∧ G z ≤ 2.485 ∧ r z ≤ r x₀ + R.R_new} :=
        hKG_all 2.40 2.485 _ (by norm_num) (by norm_num)
      have hKx_W : {z : CappedInterior U | (2.40 : ℝ) ≤ G z ∧ G z ≤ 2.485 ∧ r z ≤ r x₀ + R.R_new} ⊆ W_i :=
        fun z hz => hKWi ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2, (abs_lt.mp hx₀_rad).2]⟩
      -- Helper: any segment `t ∈ [0, T_seg]` staying in `K_cut` (with `2.40 < G < 2.60`) stays in `Ω_i`!
      have hseg_in_Ω : ∀ (T_seg : ℝ), 0 ≤ T_seg →
          (∀ t ∈ Set.Icc (0 : ℝ) T_seg, G x₀ ≤ G (Ψ t x₀) ∧ G (Ψ t x₀) ≤ 2.485 ∧
            |r (Ψ t x₀) - r x₀| ≤ R.R_new ∧ Ψ t x₀ ∈ W_i) →
          ∀ t ∈ Set.Icc (0 : ℝ) T_seg, Ψ t x₀ ∈ Ω_i := by
        intro T_seg hT_seg hst
        have hcol_B : IsPosCollinearCurve B.X_born (fun t => Ψ t x₀) 0 T_seg := by
          have hc : Continuous (fun t => Ψ t x₀) :=
            hΨsm.continuous.comp (continuous_id.prodMk continuous_const)
          refine ⟨hc.continuousOn, fun t ht => ⟨1, one_pos, fun e he hsrc => ?_⟩⟩
          have hd := (hΨcurv x₀).2 t (Set.mem_univ t) e he hsrc
          have htIcc := Set.Ioo_subset_Icc_self ht
          have hcv : chartVec e Y_i.neg.toFun (e (Ψ t x₀)) = chartVec e B.X_born.toFun (e (Ψ t x₀)) := by
            unfold chartVec
            rw [e.left_inv hsrc, hYneg_eq _ (hst t htIcc).2.2.2,
              hX_eq_born_mid _ (by linarith [(hst t htIcc).1, hx₀_G, hq3_lo, hη_pos])
                (by linarith [(hst t htIcc).2.1])]
          rw [one_smul, ← hcv]; exact hd
        have hsec := w2_swarm_05j_birth_sector_fwd_5d T.X_self_nn strip hband B hWlf O hOpw hO hWband
          (.inl i) hT_seg hcol_B (by rw [hΨ0]; exact hx₀_Kbox)
          fun t ht => ⟨by linarith [(hst t ht).1, hx₀_G, hq3_lo, hη_pos], by linarith [(hst t ht).2.1]⟩
        intro t ht
        have hs := hst t ht
        have ho := hsec t ht
        exact ⟨hs.2.2.2, by linarith [hs.1, hx₀_G, hη_pos], by linarith [hs.2.1],
          ho.1, ho.2.1, ho.2.2, by
            rw [abs_lt] at hx₀_rad ⊢; rw [abs_le] at hs
            exact ⟨by linarith [hx₀_rad.1, hs.2.2.1.1], by linarith [hx₀_rad.2, hs.2.2.1.2]⟩⟩
      rcases w2_swarm_escape_forward_dichotomy_5d B.hF_sm hnn hpos R.hR_nn hSpread hYneg_eq hχi_Icc
          hYneg_smul hΨ0 hΨadd hΨsm hΨcurv (a_lo := 2.40) (b_hi := 2.485) (x₀ := x₀)
          (by linarith [hx₀_G, hq3_lo, hη_pos]) (by linarith [hx₀_G, hq3_hi, hη_001]) hKx_cpt hKx_W with
        ⟨T_hit, hTh_pos, hGT, hstay⟩ | ⟨q, hq_crit, hGq_lo, hGq_hi, _, hclust⟩
      · refine ⟨-T_hit, by linarith, by dsimp [GR₀]; change 5 - B.F_born (Ψ T_hit x₀) = 5 - 2.485; rw [hGT], fun t ht => ?_⟩
        have hΩ := hseg_in_Ω T_hit hTh_pos.le hstay (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa [Ψ] using hΩ
      · exfalso
        have hmono_G : Monotone (fun t => G (Ψ t x₀)) := fun s t hst => by
          have h1 := hmono x₀ (show -t ≤ -s by linarith); dsimp [GR₀, Ψ] at h1 ⊢; linarith
        have hstay_all : ∀ t ≥ (0 : ℝ), G x₀ ≤ G (Ψ t x₀) ∧ G (Ψ t x₀) ≤ 2.485 ∧
            |r (Ψ t x₀) - r x₀| ≤ R.R_new ∧ Ψ t x₀ ∈ W_i := fun t ht => by
          have hge : G x₀ ≤ G (Ψ t x₀) := by simpa [hΨ0] using hmono_G ht
          have hle : G (Ψ t x₀) ≤ 2.485 := by
            by_contra hgt; push Not at hgt
            have ho : IsOpen {z : CappedInterior U | G z < G (Ψ t x₀)} := isOpen_lt B.hF_sm.continuous continuous_const
            obtain ⟨t', ht'_lt, ht'_ge⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              (ho.mem_nhds (show G q < G (Ψ t x₀) by dsimp [G]; linarith))).and_eventually (eventually_ge_atTop t)).exists
            exact not_lt.mpr (hmono_G ht'_ge) ht'_lt
          have hsp : |r (Ψ t x₀) - r x₀| ≤ R.R_new := by
            simpa [hΨ0] using w2_nonnegative_smul_flow_spread_5d χ_i (fun z => (hχi_Icc z).1) hYneg_smul
              r R.R_new R.hR_nn hSpread Ψ hΨ0 hΨadd hΨcurv x₀ 0 t ht
          exact ⟨hge, hle, hsp, hKx_W ⟨by linarith [hx₀_G, hq3_lo, hη_pos], hle, by linarith [(abs_le.mp hsp).2]⟩⟩
        have hAll_Ω : ∀ t ≥ (0 : ℝ), Ψ t x₀ ∈ Ω_i := fun t ht =>
          hseg_in_Ω t ht (fun s hs => hstay_all s hs.1) t ⟨ht, le_rfl⟩
        rcases (hcrit q).mp hq_crit with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 := hOldHeight q hOld; rw [← hOldQ q hOld] at h1
          have hnat : (T.critIdx q).1 ≤ 2 ∨ 3 ≤ (T.critIdx q).1 := by omega
          rcases hnat with hn | hn
          · have hle : ((T.critIdx q).1 : ℝ) ≤ 2 := by exact_mod_cast hn
            linarith [hx₀_G, hq3_lo, hη_pos]
          · have hge : (3 : ℝ) ≤ ((T.critIdx q).1 : ℝ) := by exact_mod_cast hn
            linarith
        · by_cases hk : k = .inl i
          · subst hk; linarith [hx₀_G, hΔ_pos, hη_pos]
          · obtain ⟨t', ht'_W, ht'_nn⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              ((hWo k).mem_nhds ((B.hK_cpt k).2 (hborn k).1))).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
            exact Set.disjoint_left.mp (hOpw hk) (hO k _ ht'_W) (hAll_Ω t' ht'_nn).2.2.2.2.2.1
        · by_cases hk : k = .inl i
          · subst hk; linarith [hx₀_G, hη_pos]
          · obtain ⟨t', ht'_W, ht'_nn⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              ((hWo k).mem_nhds ((B.hK_cpt k).2 (hborn k).2))).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
            exact Set.disjoint_left.mp (hOpw hk) (hO k _ ht'_W) (hAll_Ω t' ht'_nn).2.2.2.2.2.1
    obtain ⟨T_i, ρ_i, hTi_cpt, hq3_Ti, hTi_sub, hTi_F, hTi_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_5d hGR₀_sm hXr₀_nn hXr₀_pos
        (((w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1 _).mpr (hq₃crit (.inl i)))
        hφR_ma hφR_src hφR_0 hrm_pos hφR_cb hφR_F hφR_X
        (a := 5 - 2.48) (a_ext := 5 - 2.485) (η := η_i)
        (by norm_num) hη_pos hη_sm (by dsimp [GR₀]; linarith [hq3_hi, hη_001])
        hΦ0 hΦadd hΦsm hΦcurv hmono hΩ_open (fun z hz => hYi_eq z hz.1) hΩ_pos hS_down
    refine ⟨T_i, ρ_i, η_i, hη_pos, by linarith [hη_Δ], by linarith [hq3_hi, hη_pos],
      hTi_cpt, hq3_Ti, fun z hz => ?_, hTi_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩
    have hFbd := hTi_F hz
    dsimp [GR₀] at hFbd
    rcases hTi_sub hz with hzΩ | ⟨w, hw, rfl⟩
    · exact ⟨hzΩ.2.2.2.1, hzΩ.2.2.2.2.1, hzΩ.2.2.2.2.2.1, hzΩ.2.2.2.2.2.2, by linarith [hFbd.2], by linarith [hFbd.1]⟩
    · have hw_cb : w ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw)
      have hmem : φR.symm w ∈ φR.symm '' Metric.closedBall (0 : Euc5) r_m := ⟨w, hw_cb, rfl⟩
      rw [hφR_img] at hmem; rcases hmem with ⟨v, hv, hv_eq⟩
      have hW_mem : φR.symm w ∈ W (.inl i) := hv_eq ▸ hbox₃ (.inl i) v hv
      exact ⟨(hWband (.inl i) _ hW_mem).1, (hWband (.inl i) _ hW_mem).2, hO (.inl i) _ hW_mem,
        lt_trans (hW (.inl i) _ hW_mem).2 (by linarith [R.hR_nn]), by linarith [hFbd.2], by linarith [hFbd.1]⟩
  choose T_up ρ_up η_up hηu_pos hηu_sep hηu_246 hTu_cpt hq3_Tu hTu_props hTu_crit
    hρu_sm hρu_Icc hρu_van hρu_one hρu_inv using hT_up
  have hTu_pw : Pairwise (Disjoint on T_up) := fun i j hij => Set.disjoint_left.mpr fun z hzi hzj =>
    Set.disjoint_left.mp (hOpw (fun h => hij (Sum.inl.inj h))) (hTu_props i z hzi).2.2.1 (hTu_props j z hzj).2.2.1
  have hTu_lf : LocallyFinite T_up := fun x => by
    refine ⟨{z : CappedInterior U | r z < r x + 1},
      (isOpen_lt hr_cont continuous_const).mem_nhds (by change r x < r x + 1; linarith), ?_⟩
    exact (hfin₁ (r x + 1 + (17 + R.R_new + 2))).subset fun i ⟨z, hzi, hzx⟩ => by
      change r z < r x + 1 at hzx
      have hrad := (abs_lt.mp (hTu_props i z hzi).2.2.2.1).1
      change T.r_sm i.1.1 ≤ r x + 1 + (17 + R.R_new + 2); linarith
  obtain ⟨GR₁, hGR₁_sm, hGR₁_morse, hGR₁_out, hGR₁_p, hGR₁_evp, hGR₁_crit, hGR₁_evother,
    hGR₁_nn, hGR₁_pos, _⟩ :=
    w2_swarm_simultaneous_height_shift_5d hGR₀_sm hGR₀_morse X.neg hXr₀_nn hXr₀_pos
      (fun i : I₁ => q₃ (.inl i))
      (fun i => ((w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1 _).mpr (hq₃crit (.inl i)))
      (fun _ => 5 - 2.48) (fun i => GR₀ (q₃ (.inl i)) + η_up i) (fun _ => 5 - 2.46)
      (fun i => ⟨by dsimp [GR₀]; linarith [(hKlo i _ (hborn (.inl i)).2).2], by linarith [hηu_pos i]⟩)
      (fun i => ⟨by norm_num, by dsimp [GR₀]; linarith [hηu_246 i]⟩)
      T_up hTu_cpt hq3_Tu hTu_pw hTu_lf hTu_crit ρ_up hρu_sm hρu_Icc hρu_van hρu_one hρu_inv
  let G₁ : CappedInterior U → ℝ := fun z => 5 - GR₁ z
  have hG₁_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ G₁ := contMDiff_const.sub hGR₁_sm
  have hG₁_morse : IsMorse 5 G₁ := (w2_swarm_escape_reflect_crit_and_morse_5d hGR₁_sm 5).2 hGR₁_morse
  have hG₁_lie : ∀ z, X.lieDeriv G₁ z = X.neg.lieDeriv GR₁ z := fun z => by
    have h1 := w2_swarm_escape_reflect_lieDeriv_5d hGR₁_sm X.neg 5 z
    have hnn_eq : X.neg.neg.toFun z = X.toFun z := by
      change (-1 : ℝ) • ((-1 : ℝ) • X.toFun z) = X.toFun z; rw [smul_smul]; norm_num
    unfold SmoothVectorField.lieDeriv at h1 ⊢; rw [hnn_eq] at h1; exact h1
  have hG₁_nn : ∀ z, 0 ≤ X.lieDeriv G₁ z := fun z => by rw [hG₁_lie]; exact hGR₁_nn z
  have hG₁_crit : ∀ z, IsCriticalPt 5 G₁ z ↔ IsCriticalPt 5 G z := fun z => by
    dsimp [G₁]
    rw [(w2_swarm_escape_reflect_crit_and_morse_5d hGR₁_sm 5).1, hGR₁_crit,
      (w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1]
  have hG₁_pos : ∀ z, 0 < X.lieDeriv G₁ z ↔ ¬ IsCriticalPt 5 G₁ z := fun z => by
    rw [hG₁_lie, hGR₁_pos]; dsimp [G₁]; rw [(w2_swarm_escape_reflect_crit_and_morse_5d hGR₁_sm 5).1]
  have hG₁_out : ∀ z, (∀ i : I₁, z ∉ T_up i) → G₁ z = G z := fun z hz => by
    dsimp [G₁]; rw [hGR₁_out z hz]; dsimp [GR₀]; ring
  have hG₁_hi : ∀ z, (2.49 : ℝ) ≤ G z → G₁ z = G z := fun z hz =>
    hG₁_out z fun i hi => by linarith [(hTu_props i z hi).2.2.2.2.2]
  have hG₁_lo : ∀ z, G z ≤ 2.41 → G₁ z = G z := fun z hz =>
    hG₁_out z fun i hi => by
      have h1 := (hTu_props i z hi).2.2.2.2.1
      have h2 := hηu_sep i
      have h3 := (hKlo i _ (hborn (.inl i)).1).1
      have h4 := (B.hvals (.inl i)).2.1
      dsimp [G, q₂, q₃] at h1 h2 h3 ⊢; linarith
  have hG₁_bd_Tu : ∀ i : I₁, ∀ z ∈ T_up i, (2.41 : ℝ) ≤ G₁ z ∧ G₁ z ≤ 2.485 := by
    intro i z hz
    -- Build single-tube open neighborhood separating `T_up i` from `⋃_{j ≠ i} T_up j`!
    have hUi_open : IsOpen ({w : CappedInterior U | (9 / 4 : ℝ) < F w ∧ F w < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inl i)) :=
      strip.hπ_sm.continuousOn.isOpen_inter_preimage
        ((isOpen_lt continuous_const T.F_self_smooth_int.continuous).inter
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const)) (hOo (.inl i))
    let Ui := {w : CappedInterior U | (9 / 4 : ℝ) < F w ∧ F w < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inl i)
    let gi : CappedInterior U → ℝ := fun w => if w ∈ Ui then G₁ w else G w
    have hTu_Ui : T_up i ⊆ Ui := fun w hw => ⟨⟨(hTu_props i w hw).1, (hTu_props i w hw).2.1⟩, (hTu_props i w hw).2.2.1⟩
    have hgi_out : ∀ w ∉ T_up i, gi w = G w := fun w hw => by
      dsimp only [gi]; split_ifs with hwu
      · refine hG₁_out w fun j hj => ?_
        by_cases hji : j = i
        · subst hji; exact hw hj
        · exact Set.disjoint_left.mp (hOpw (fun h => hji (Sum.inl.inj h))) (hTu_props j w hj).2.2.1 hwu.2
      · rfl
    have hgi_ev_Ui : ∀ w ∈ Ui, gi =ᶠ[𝓝 w] G₁ := fun w hw =>
      Filter.eventually_of_mem (hUi_open.mem_nhds hw) fun x hx => ite_eq_left hx
    have hgi_ev_out : ∀ w ∉ T_up i, gi =ᶠ[𝓝 w] G := fun w hw =>
      Filter.eventually_of_mem ((hTu_cpt i).isClosed.isOpen_compl.mem_nhds hw) fun x hx => hgi_out x hx
    have hgi_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ gi := fun w => by
      by_cases hw : w ∈ T_up i
      · exact (hG₁_sm w).congr_of_eventuallyEq (hgi_ev_Ui w (hTu_Ui hw))
      · exact (B.hF_sm w).congr_of_eventuallyEq (hgi_ev_out w hw)
    have hgi_nn : ∀ w, 0 ≤ X.lieDeriv gi w := fun w => by
      by_cases hw : w ∈ T_up i
      · unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ui w (hTu_Ui hw))]; exact hG₁_nn w
      · unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_out w hw)]; exact hnn w
    have hbd := w2_swarm_compact_tube_height_bounds B.hF_sm.continuous hgi_sm hgi_nn (hTu_cpt i)
      (a_lo := 2.41) (b_hi := 2.485)
      (fun w hw => ⟨by
        have h1 := (hTu_props i w hw).2.2.2.2.1; have h2 := hηu_sep i
        have h3 := (hKlo i _ (hborn (.inl i)).1).1; have h4 := (B.hvals (.inl i)).2.1
        dsimp [G, q₂, q₃] at h1 h2 h3 ⊢; linarith, (hTu_props i w hw).2.2.2.2.2⟩)
      hgi_out (some (q₃ (.inl i)))
      (fun q hq => by
        have hqe : q = q₃ (.inl i) := Option.some.inj hq.symm; subst hqe
        rw [show gi (q₃ (.inl i)) = G₁ (q₃ (.inl i)) from ite_eq_left (hTu_Ui (hq3_Tu i))]
        dsimp [G₁]; rw [hGR₁_p i]; norm_num)
      (fun w hw hne => by
        unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ui w (hTu_Ui hw))]
        exact (hG₁_pos w).mpr fun hc => hne (q₃ (.inl i)) rfl
          (hTu_crit i w hw (((w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1 w).mpr ((hG₁_crit w).mp hc))))
      z hz
    rwa [show gi z = G₁ z from ite_eq_left (hTu_Ui hz)] at hbd
  -- =====================================================================================
  -- STEP B: Shift every `q₂ (.inr j)` DOWN from `(2.57, 2.59)` to exact height `2.54`!
  -- =====================================================================================
  have hT_dn : ∀ j : I₄,
      ∃ (T_j : Set (CappedInterior U)) (ρ_j : CappedInterior U → ℝ) (η_j : ℝ),
        0 < η_j ∧
        G (q₂ (.inr j)) + 2 * η_j < G (q₃ (.inr j)) - (G (q₃ (.inr j)) - G (q₂ (.inr j))) / 4 ∧
        2.54 < G (q₂ (.inr j)) + η_j ∧
        IsCompact T_j ∧ q₂ (.inr j) ∈ T_j ∧
        (∀ z ∈ T_j, (9 / 4 : ℝ) < F z ∧ F z < 11 / 4 ∧ strip.π_M4 z ∈ O (.inr j) ∧
          |r z - T.r_sm j.1.1| < 17 + R.R_new + 2 ∧
          2.515 ≤ G₁ z ∧ G₁ z ≤ G (q₂ (.inr j)) + 2 * η_j) ∧
        (∀ z ∈ T_j, IsCriticalPt 5 G₁ z → z = q₂ (.inr j)) ∧
        ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_j ∧
        (∀ z, ρ_j z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z ∉ T_j, ρ_j z = 0) ∧
        (ρ_j =ᶠ[𝓝 (q₂ (.inr j))] fun _ => 1) ∧
        (∀ z ∈ T_j, G₁ z ∈ Set.Ioo (2.52 : ℝ) (G₁ (q₂ (.inr j)) + η_j) → X.lieDeriv ρ_j z = 0) := by
    intro j
    have hval := B.hvals (.inr j)
    have hΔ_pos : 0 < G (q₃ (.inr j)) - G (q₂ (.inr j)) := by dsimp [G, q₂, q₃]; linarith [hval.2.1]
    have hq2_lo : (2.57 : ℝ) < G (q₂ (.inr j)) := (hKhi j _ (hborn (.inr j)).1).1
    have hq2_hi : G (q₂ (.inr j)) < 2.59 := (hKhi j _ (hborn (.inr j)).1).2
    let r_m : ℝ := B.r_m2 (.inr j)
    have hrm_pos : 0 < r_m := (B.hparams (.inr j)).2.2.2.2.2.2.2.1
    let η_j : ℝ := min (r_m ^ 2 / 32) (min ((G (q₃ (.inr j)) - G (q₂ (.inr j))) / 16) 0.001)
    have hη_pos : 0 < η_j := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hη_sm : 4 * η_j < r_m ^ 2 / 4 := by
      have h1 : η_j ≤ r_m ^ 2 / 32 := min_le_left _ _; nlinarith [sq_pos_of_pos hrm_pos]
    have hη_Δ : η_j ≤ (G (q₃ (.inr j)) - G (q₂ (.inr j))) / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_001 : η_j ≤ 0.001 := (min_le_right _ _).trans (min_le_right _ _)
    have hG₁_q2 : G₁ (q₂ (.inr j)) = G (q₂ (.inr j)) := hG₁_hi _ (by linarith)
    have hφ2_G₁ : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, G₁ ((B.φ₂ (.inr j)).symm z) = G₁ (q₂ (.inr j)) + morseQuad 2 5 z := by
      intro z hz
      have hW_mem := hbox₂ (.inr j) z hz
      have hG_hi : (2.57 : ℝ) < G ((B.φ₂ (.inr j)).symm z) := (hWG (.inr j) _ hW_mem).1
      rw [hG₁_hi _ (by linarith), hG₁_q2]; exact B.hφ2_F (.inr j) z hz
    let K_cut : Set (CappedInterior U) :=
      {z : CappedInterior U | (2.505 : ℝ) ≤ G z ∧ G z ≤ 2.60 ∧ r z ≤ T.r_sm j.1.1 + 17 + R.R_new + 2}
    have hKcut_cpt : IsCompact K_cut := hKG_all 2.505 2.60 _ (by norm_num) (by norm_num)
    obtain ⟨Y_j, W_j, _, Φ_j, hWj_open, hKWj, _, _, _, hYj_eq, _, ⟨χ_j, _, hχj_Icc, hYj_smul⟩,
      hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
      exists_w2_compact_cutoff_flow_5d X hKcut_cpt isOpen_univ (Set.subset_univ K_cut)
    have hYj_nn : ∀ z, 0 ≤ Y_j.lieDeriv G₁ z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYj_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hχj_Icc z).1 (hG₁_nn z)
    have hmono : ∀ z, Monotone (fun t => G₁ (Φ_j t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hG₁_sm (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hG₁_sm (Set.mem_univ t)).deriv]; exact hYj_nn _)
    let Ω_j : Set (CappedInterior U) :=
      W_j ∩ {z : CappedInterior U | (2.505 : ℝ) < G z ∧ G z < G (q₂ (.inr j)) ∧
        (9 / 4 : ℝ) < F z ∧ F z < 11 / 4 ∧ strip.π_M4 z ∈ O (.inr j) ∧
        |r z - T.r_sm j.1.1| < 17 + R.R_new + 2}
    have hΩ_open : IsOpen Ω_j := by
      have hV_strip : IsOpen {z : CappedInterior U | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} :=
        (isOpen_lt continuous_const T.F_self_smooth_int.continuous).inter
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const)
      have hO_pre : IsOpen ({z : CappedInterior U | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inr j)) :=
        strip.hπ_sm.continuousOn.isOpen_inter_preimage hV_strip (hOo (.inr j))
      have hEq : Ω_j = ((W_j ∩ {z | (2.505 : ℝ) < G z ∧ G z < G (q₂ (.inr j))}) ∩
          ({z | (9 / 4 : ℝ) < F z ∧ F z < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inr j))) ∩
          {z | |r z - T.r_sm j.1.1| < 17 + R.R_new + 2} := by
        ext z; simp only [Ω_j, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hEq]
      exact ((hWj_open.inter ((isOpen_lt continuous_const B.hF_sm.continuous).inter
        (isOpen_lt B.hF_sm.continuous continuous_const))).inter hO_pre).inter
        (isOpen_lt (hr_cont.sub continuous_const).abs continuous_const)
    have hΩ_pos : ∀ z ∈ Ω_j, 0 < X.lieDeriv G₁ z := fun z hz => by
      rw [hG₁_pos, hG₁_crit]
      intro hc
      rcases (hcrit z).mp hc with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 := hOldHeight z hOld
        have hnat : (T.critIdx z).1 ≤ 2 ∨ 3 ≤ (T.critIdx z).1 := by omega
        rcases hnat with hn | hn
        · have hle : ((T.critIdx z).1 : ℝ) ≤ 2 := by exact_mod_cast hn
          linarith [hz.2.2.2.1]
        · have hge : (3 : ℝ) ≤ ((T.critIdx z).1 : ℝ) := by exact_mod_cast hn
          linarith [hz.2.2.2.2.1]
      · by_cases hk : k = .inr j
        · subst hk; linarith [hz.2.2.1]
        · exact Set.disjoint_left.mp (hOpw hk) (hO k _ ((B.hK_cpt k).2 (hborn k).1)) hz.2.2.2.2.2.1
      · by_cases hk : k = .inr j
        · subst hk; linarith [hz.2.2.1, hΔ_pos]
        · exact Set.disjoint_left.mp (hOpw hk) (hO k _ ((B.hK_cpt k).2 (hborn k).2)) hz.2.2.2.2.2.1
    have hS_down : ∀ θ : ℝ, ∃ T_h < 0,
        G₁ (Φ_j T_h ((B.φ₂ (.inr j)).symm (mkEuc5 (Real.sqrt η_j * Real.cos θ) (Real.sqrt η_j * Real.sin θ) 0 0 0))) = 2.515 ∧
        ∀ t ∈ Set.Icc T_h 0,
          Φ_j t ((B.φ₂ (.inr j)).symm (mkEuc5 (Real.sqrt η_j * Real.cos θ) (Real.sqrt η_j * Real.sin θ) 0 0 0)) ∈ Ω_j := by
      intro θ
      let z_θ : Euc5 := mkEuc5 (Real.sqrt η_j * Real.cos θ) (Real.sqrt η_j * Real.sin θ) 0 0 0
      let x₀ : CappedInterior U := (B.φ₂ (.inr j)).symm z_θ
      have hzθ_cb : z_θ ∈ Metric.closedBall (0 : Euc5) r_m := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z_θ‖ ^ 2 = η_j := by
          rw [norm_sq_euc5]; simp only [z_θ, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          calc _ = (Real.sqrt η_j) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
               _ = η_j := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hη_pos.le]
        nlinarith [norm_nonneg z_θ, hη_sm, hrm_pos]
      have hx₀_Kbox : x₀ ∈ B.K_box (.inr j) := hbox₂_K (.inr j) z_θ hzθ_cb
      have hx₀_W : x₀ ∈ W (.inr j) := (B.hK_cpt (.inr j)).2 hx₀_Kbox
      have hx₀_rad : |r x₀ - T.r_sm j.1.1| < 17 := (hW (.inr j) x₀ hx₀_W).2
      have hx₀_G : G x₀ = G (q₂ (.inr j)) - η_j := by
        have h1 := B.hφ2_F (.inr j) z_θ hzθ_cb
        have hmq : morseQuad 2 5 z_θ = -η_j := morseQuad_2_ring_5d η_j θ hη_pos.le
        dsimp [G, q₂, x₀] at h1 ⊢; linarith
      -- Run forward dichotomy on `(5 - G, X.neg)` using `Ψ t z := Φ_j (-t) z`!
      let Ψ : ℝ → CappedInterior U → CappedInterior U := fun t z => Φ_j (-t) z
      have hΨ0 : ∀ z, Ψ 0 z = z := fun z => by dsimp [Ψ]; rw [neg_zero, hΦ0]
      have hΨadd : ∀ s t z, Ψ s (Ψ t z) = Ψ (s + t) z := fun s t z => by
        dsimp [Ψ]; rw [hΦadd]; congr 1; ring
      have hΨsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Ψ) :=
        hΦsm.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
      have hΨcurv : ∀ z, Y_j.neg.IsIntegralCurve (fun t => Ψ t z) Set.univ := fun z =>
        w2_swarm_escape_isIntegralCurve_neg_reverse_5d (hΦcurv z)
      have hYjneg_eq : ∀ z ∈ W_j, Y_j.neg.toFun z = X.neg.toFun z := fun z hz => by
        change (-1 : ℝ) • Y_j.toFun z = (-1 : ℝ) • X.toFun z; rw [hYj_eq z hz]
      have hYjneg_smul : ∀ z, Y_j.neg.toFun z = χ_j z • X.neg.toFun z := fun z => by
        change (-1 : ℝ) • Y_j.toFun z = χ_j z • ((-1 : ℝ) • X.toFun z)
        rw [hYj_smul z, smul_smul, smul_smul, mul_comm]
      have hKx_cpt : IsCompact {z : CappedInterior U | (5 - 2.60 : ℝ) ≤ GR₀ z ∧ GR₀ z ≤ 5 - 2.515 ∧ r z ≤ r x₀ + R.R_new} := by
        convert hKG_all 2.515 2.60 (r x₀ + R.R_new) (by norm_num) (by norm_num) using 1
        ext z; simp only [Set.mem_ofPred_eq, GR₀]; constructor <;> intro h <;> exact ⟨by linarith, by linarith, h.2.2⟩
      have hKx_W : {z : CappedInterior U | (5 - 2.60 : ℝ) ≤ GR₀ z ∧ GR₀ z ≤ 5 - 2.515 ∧ r z ≤ r x₀ + R.R_new} ⊆ W_j :=
        fun z hz => hKWj ⟨by dsimp [GR₀] at hz; linarith, by dsimp [GR₀] at hz; linarith,
          by linarith [hz.2.2, (abs_lt.mp hx₀_rad).2]⟩
      have hseg_in_Ω : ∀ (T_seg : ℝ), 0 ≤ T_seg →
          (∀ t ∈ Set.Icc (0 : ℝ) T_seg, GR₀ x₀ ≤ GR₀ (Ψ t x₀) ∧ GR₀ (Ψ t x₀) ≤ 5 - 2.515 ∧
            |r (Ψ t x₀) - r x₀| ≤ R.R_new ∧ Ψ t x₀ ∈ W_j) →
          ∀ t ∈ Set.Icc (0 : ℝ) T_seg, Ψ t x₀ ∈ Ω_j := by
        intro T_seg hT_seg hst
        -- `t ↦ Φ_j t x₀` on `[-T_seg, 0]` is `B.X_born`-positive-collinear ending at `x₀ ∈ B.K_box (.inr j)`!
        have hcol_B : IsPosCollinearCurve B.X_born (fun t => Φ_j t x₀) (-T_seg) 0 := by
          have hc : Continuous (fun t => Φ_j t x₀) :=
            hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
          refine ⟨hc.continuousOn, fun t ht => ⟨1, one_pos, fun e he hsrc => ?_⟩⟩
          have hd := (hΦcurv x₀).2 t (Set.mem_univ t) e he hsrc
          have hmt : -t ∈ Set.Icc (0 : ℝ) T_seg := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hs := hst (-t) hmt
          have hΨeq : Ψ (-t) x₀ = Φ_j t x₀ := by dsimp [Ψ]; rw [neg_neg]
          rw [hΨeq] at hs
          have hcv : chartVec e Y_j.toFun (e (Φ_j t x₀)) = chartVec e B.X_born.toFun (e (Φ_j t x₀)) := by
            unfold chartVec
            rw [e.left_inv hsrc, hYj_eq _ hs.2.2.2,
              hX_eq_born_mid _ (by dsimp [GR₀] at hs; linarith [hs.2.1])
                (by dsimp [GR₀] at hs; linarith [hs.1, hx₀_G, hq2_hi, hη_pos])]
          rw [one_smul, ← hcv]; exact hd
        have hsec := w2_swarm_05j_birth_sector_bwd_5d T.X_self_nn strip hband B hWlf O hOpw hO hWband
          (.inr j) (by linarith : -T_seg ≤ 0) hcol_B (by rw [hΦ0]; exact hx₀_Kbox)
          fun t ht => by
            have hs := hst (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            have hΨeq : Ψ (-t) x₀ = Φ_j t x₀ := by dsimp [Ψ]; rw [neg_neg]
            rw [hΨeq] at hs; dsimp [GR₀] at hs
            exact ⟨by linarith [hs.2.1], by linarith [hs.1, hx₀_G, hq2_hi, hη_pos]⟩
        intro t ht
        have hs := hst t ht
        have ho := hsec (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        dsimp [GR₀] at hs
        exact ⟨hs.2.2.2, by linarith [hs.2.1], by linarith [hs.1, hx₀_G, hη_pos],
          ho.1, ho.2.1, ho.2.2, by
            rw [abs_lt] at hx₀_rad ⊢; rw [abs_le] at hs
            exact ⟨by linarith [hx₀_rad.1, hs.2.2.1.1], by linarith [hx₀_rad.2, hs.2.2.1.2]⟩⟩
      rcases w2_swarm_escape_forward_dichotomy_5d hGR₀_sm hXr₀_nn hXr₀_pos R.hR_nn
          (w2_swarm_escape_neg_spread_5d hSpread) hYjneg_eq hχj_Icc hYjneg_smul hΨ0 hΨadd hΨsm hΨcurv
          (a_lo := 5 - 2.60) (b_hi := 5 - 2.515) (x₀ := x₀)
          (by dsimp [GR₀]; linarith [hx₀_G, hq2_hi, hη_pos])
          (by dsimp [GR₀]; linarith [hx₀_G, hq2_lo, hη_001]) hKx_cpt hKx_W with
        ⟨T_hit, hTh_pos, hGRT, hstay⟩ | ⟨q, hq_crit, hGRq_lo, hGRq_hi, _, hclust⟩
      · have hGT : G (Φ_j (-T_hit) x₀) = 2.515 := by dsimp [GR₀, Ψ] at hGRT; linarith
        refine ⟨-T_hit, by linarith, by rw [hG₁_hi _ (by linarith)]; exact hGT, fun t ht => ?_⟩
        have hΩ := hseg_in_Ω T_hit hTh_pos.le hstay (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa [Ψ] using hΩ
      · exfalso
        have hq_critG : IsCriticalPt 5 G q := ((w2_swarm_escape_reflect_crit_and_morse_5d B.hF_sm 5).1 q).mp hq_crit
        have hmono_GR : Monotone (fun t => GR₀ (Ψ t x₀)) :=
          monotone_of_deriv_nonneg
            (fun t => ((hΨcurv x₀).hasDerivAt_comp isOpen_univ hGR₀_sm (Set.mem_univ t)).differentiableAt)
            (fun t => by
              rw [((hΨcurv x₀).hasDerivAt_comp isOpen_univ hGR₀_sm (Set.mem_univ t)).deriv]
              unfold SmoothVectorField.lieDeriv; rw [hYjneg_smul, map_smul, smul_eq_mul]
              exact mul_nonneg (hχj_Icc _).1 (hXr₀_nn _))
        have hstay_all : ∀ t ≥ (0 : ℝ), GR₀ x₀ ≤ GR₀ (Ψ t x₀) ∧ GR₀ (Ψ t x₀) ≤ 5 - 2.515 ∧
            |r (Ψ t x₀) - r x₀| ≤ R.R_new ∧ Ψ t x₀ ∈ W_j := fun t ht => by
          have hge : GR₀ x₀ ≤ GR₀ (Ψ t x₀) := by simpa [hΨ0] using hmono_GR ht
          have hle : GR₀ (Ψ t x₀) ≤ 5 - 2.515 := by
            by_contra hgt; push Not at hgt
            have ho : IsOpen {z : CappedInterior U | GR₀ z < GR₀ (Ψ t x₀)} := isOpen_lt hGR₀_sm.continuous continuous_const
            obtain ⟨t', ht'_lt, ht'_ge⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              (ho.mem_nhds (show GR₀ q < GR₀ (Ψ t x₀) by linarith))).and_eventually (eventually_ge_atTop t)).exists
            exact not_lt.mpr (hmono_GR ht'_ge) ht'_lt
          have hsp : |r (Ψ t x₀) - r x₀| ≤ R.R_new := by
            simpa [hΨ0] using w2_nonnegative_smul_flow_spread_5d χ_j (fun z => (hχj_Icc z).1) hYjneg_smul
              r R.R_new R.hR_nn (w2_swarm_escape_neg_spread_5d hSpread) Ψ hΨ0 hΨadd hΨcurv x₀ 0 t ht
          exact ⟨hge, hle, hsp, hKx_W ⟨by dsimp [GR₀] at hge ⊢; linarith [hx₀_G, hq2_hi, hη_pos], hle,
            by linarith [(abs_le.mp hsp).2]⟩⟩
        have hAll_Ω : ∀ t ≥ (0 : ℝ), Ψ t x₀ ∈ Ω_j := fun t ht =>
          hseg_in_Ω t ht (fun s hs => hstay_all s hs.1) t ⟨ht, le_rfl⟩
        rcases (hcrit q).mp hq_critG with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 := hOldHeight q hOld; rw [← hOldQ q hOld] at h1
          have hnat : (T.critIdx q).1 ≤ 2 ∨ 3 ≤ (T.critIdx q).1 := by omega
          rcases hnat with hn | hn
          · have hle : ((T.critIdx q).1 : ℝ) ≤ 2 := by exact_mod_cast hn
            dsimp [GR₀] at hGRq_hi; linarith
          · have hge : (3 : ℝ) ≤ ((T.critIdx q).1 : ℝ) := by exact_mod_cast hn
            dsimp [GR₀] at hGRq_lo; linarith [hx₀_G, hq2_hi, hη_pos]
        · by_cases hk : k = .inr j
          · subst hk; dsimp [GR₀] at hGRq_lo; linarith [hx₀_G, hη_pos]
          · obtain ⟨t', ht'_W, ht'_nn⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              ((hWo k).mem_nhds ((B.hK_cpt k).2 (hborn k).1))).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
            exact Set.disjoint_left.mp (hOpw hk) (hO k _ ht'_W) (hAll_Ω t' ht'_nn).2.2.2.2.2.1
        · by_cases hk : k = .inr j
          · subst hk; dsimp [GR₀] at hGRq_lo; linarith [hx₀_G, hΔ_pos, hη_pos]
          · obtain ⟨t', ht'_W, ht'_nn⟩ := ((mapClusterPt_iff_frequently.mp hclust _
              ((hWo k).mem_nhds ((B.hK_cpt k).2 (hborn k).2))).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
            exact Set.disjoint_left.mp (hOpw hk) (hO k _ ht'_W) (hAll_Ω t' ht'_nn).2.2.2.2.2.1
    obtain ⟨T_j, ρ_j, hTj_cpt, hq2_Tj, hTj_sub, hTj_F, hTj_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_5d hG₁_sm hG₁_nn hG₁_pos
        ((hG₁_crit _).mpr (hq₂crit (.inr j)))
        (B.hφ2_ma (.inr j)) (B.hφ2_src (.inr j)).1 (B.hφ2_src (.inr j)).2 hrm_pos (B.hφ2_cb (.inr j)).1
        hφ2_G₁ (hModel₂ (.inr j))
        (a := 2.52) (a_ext := 2.515) (η := η_j)
        (by norm_num) hη_pos hη_sm (by rw [hG₁_q2]; linarith [hq2_lo, hη_001])
        hΦ0 hΦadd hΦsm hΦcurv hmono hΩ_open (fun z hz => hYj_eq z hz.1) hΩ_pos hS_down
    refine ⟨T_j, ρ_j, η_j, hη_pos, by linarith [hη_Δ], by linarith [hq2_lo, hη_pos],
      hTj_cpt, hq2_Tj, fun z hz => ?_, hTj_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩
    have hFbd := hTj_F hz; rw [hG₁_q2] at hFbd
    rcases hTj_sub hz with hzΩ | ⟨w, hw, rfl⟩
    · exact ⟨hzΩ.2.2.2.1, hzΩ.2.2.2.2.1, hzΩ.2.2.2.2.2.1, hzΩ.2.2.2.2.2.2, hFbd.1, hFbd.2⟩
    · have hw_cb : w ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw)
      have hW_mem : (B.φ₂ (.inr j)).symm w ∈ W (.inr j) := hbox₂ (.inr j) w hw_cb
      exact ⟨(hWband (.inr j) _ hW_mem).1, (hWband (.inr j) _ hW_mem).2, hO (.inr j) _ hW_mem,
        lt_trans (hW (.inr j) _ hW_mem).2 (by linarith [R.hR_nn]), hFbd.1, hFbd.2⟩
  choose T_dn ρ_dn η_dn hηd_pos hηd_sep hηd_254 hTd_cpt hq2_Td hTd_props hTd_crit
    hρd_sm hρd_Icc hρd_van hρd_one hρd_inv using hT_dn
  have hTd_pw : Pairwise (Disjoint on T_dn) := fun i j hij => Set.disjoint_left.mpr fun z hzi hzj =>
    Set.disjoint_left.mp (hOpw (fun h => hij (Sum.inr.inj h))) (hTd_props i z hzi).2.2.1 (hTd_props j z hzj).2.2.1
  have hTd_lf : LocallyFinite T_dn := fun x => by
    refine ⟨{z : CappedInterior U | r z < r x + 1},
      (isOpen_lt hr_cont continuous_const).mem_nhds (by change r x < r x + 1; linarith), ?_⟩
    exact (hfin₄ (r x + 1 + (17 + R.R_new + 2))).subset fun j ⟨z, hzj, hzx⟩ => by
      change r z < r x + 1 at hzx
      have hrad := (abs_lt.mp (hTd_props j z hzj).2.2.2.1).1
      change T.r_sm j.1.1 ≤ r x + 1 + (17 + R.R_new + 2); linarith
  obtain ⟨G₂, hG₂_sm, hG₂_morse, hG₂_out, hG₂_p, hG₂_evp, hG₂_crit, hG₂_evother,
    hG₂_nn, hG₂_pos, _⟩ :=
    w2_swarm_simultaneous_height_shift_5d hG₁_sm hG₁_morse X hG₁_nn hG₁_pos
      (fun j : I₄ => q₂ (.inr j)) (fun j => (hG₁_crit _).mpr (hq₂crit (.inr j)))
      (fun _ => 2.52) (fun j => G₁ (q₂ (.inr j)) + η_dn j) (fun _ => 2.54)
      (fun j => ⟨by rw [hG₁_hi _ (by linarith [(hKhi j _ (hborn (.inr j)).1).1])]; linarith [(hKhi j _ (hborn (.inr j)).1).1],
        by linarith [hηd_pos j]⟩)
      (fun j => ⟨by norm_num, by rw [hG₁_hi _ (by linarith [(hKhi j _ (hborn (.inr j)).1).1])]; exact hηd_254 j⟩)
      T_dn hTd_cpt hq2_Td hTd_pw hTd_lf hTd_crit ρ_dn hρd_sm hρd_Icc hρd_van hρd_one hρd_inv
  have hG₂_crit_eq : ∀ z, IsCriticalPt 5 G₂ z ↔ IsCriticalPt 5 G z := fun z =>
    (hG₂_crit z).trans (hG₁_crit z)
  have hG₂_bd_Td : ∀ j : I₄, ∀ z ∈ T_dn j, (2.515 : ℝ) ≤ G₂ z ∧ G₂ z ≤ 2.59 := by
    intro j z hz
    have hUj_open : IsOpen ({w : CappedInterior U | (9 / 4 : ℝ) < F w ∧ F w < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inr j)) :=
      strip.hπ_sm.continuousOn.isOpen_inter_preimage
        ((isOpen_lt continuous_const T.F_self_smooth_int.continuous).inter
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const)) (hOo (.inr j))
    let Uj := {w : CappedInterior U | (9 / 4 : ℝ) < F w ∧ F w < 11 / 4} ∩ strip.π_M4 ⁻¹' O (.inr j)
    let gj : CappedInterior U → ℝ := fun w => if w ∈ Uj then G₂ w else G₁ w
    have hTd_Uj : T_dn j ⊆ Uj := fun w hw => ⟨⟨(hTd_props j w hw).1, (hTd_props j w hw).2.1⟩, (hTd_props j w hw).2.2.1⟩
    have hgj_out : ∀ w ∉ T_dn j, gj w = G₁ w := fun w hw => by
      dsimp only [gj]; split_ifs with hwu
      · refine hG₂_out w fun k hk => ?_
        by_cases hkj : k = j
        · subst hkj; exact hw hk
        · exact Set.disjoint_left.mp (hOpw (fun h => hkj (Sum.inr.inj h))) (hTd_props k w hk).2.2.1 hwu.2
      · rfl
    have hgj_ev_Uj : ∀ w ∈ Uj, gj =ᶠ[𝓝 w] G₂ := fun w hw =>
      Filter.eventually_of_mem (hUj_open.mem_nhds hw) fun x hx => ite_eq_left hx
    have hgj_ev_out : ∀ w ∉ T_dn j, gj =ᶠ[𝓝 w] G₁ := fun w hw =>
      Filter.eventually_of_mem ((hTd_cpt j).isClosed.isOpen_compl.mem_nhds hw) fun x hx => hgj_out x hx
    have hgj_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ gj := fun w => by
      by_cases hw : w ∈ T_dn j
      · exact (hG₂_sm w).congr_of_eventuallyEq (hgj_ev_Uj w (hTd_Uj hw))
      · exact (hG₁_sm w).congr_of_eventuallyEq (hgj_ev_out w hw)
    have hgj_nn : ∀ w, 0 ≤ X.lieDeriv gj w := fun w => by
      by_cases hw : w ∈ T_dn j
      · unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgj_ev_Uj w (hTd_Uj hw))]; exact hG₂_nn w
      · unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgj_ev_out w hw)]; exact hG₁_nn w
    have hbd := w2_swarm_compact_tube_height_bounds hG₁_sm.continuous hgj_sm hgj_nn (hTd_cpt j)
      (a_lo := 2.515) (b_hi := 2.59)
      (fun w hw => ⟨(hTd_props j w hw).2.2.2.2.1, by
        have h1 := (hTd_props j w hw).2.2.2.2.2; have h2 := hηd_sep j
        have h3 := (hKhi j _ (hborn (.inr j)).2).2; have h4 := (B.hvals (.inr j)).2.1
        dsimp [G, q₂, q₃] at h1 h2 h3 ⊢; linarith⟩)
      hgj_out (some (q₂ (.inr j)))
      (fun q hq => by
        have hqe : q = q₂ (.inr j) := Option.some.inj hq.symm; subst hqe
        rw [show gj (q₂ (.inr j)) = G₂ (q₂ (.inr j)) from ite_eq_left (hTd_Uj (hq2_Td j)), hG₂_p j]
        norm_num)
      (fun w hw hne => by
        unfold SmoothVectorField.lieDeriv
        rw [mfderivReal_congr_of_eventuallyEq (hgj_ev_Uj w (hTd_Uj hw))]
        exact (hG₂_pos w).mpr fun hc => hne (q₂ (.inr j)) rfl (hTd_crit j w hw ((hG₂_crit w).mp hc)))
      z hz
    rwa [show gj z = G₂ z from ite_eq_left (hTd_Uj hz)] at hbd
  -- Basic global properties of `G₂`:
  have hG₂_eq_G_out : ∀ z, G z ≤ 2.41 ∨ 2.59 ≤ G z → G₂ z = G z := fun z hz => by
    have hnot_d : ∀ j, z ∉ T_dn j := fun j hj => by
      have h1 := (hTd_props j z hj).2.2.2.2.1
      have h2 := (hTd_props j z hj).2.2.2.2.2
      have h3 := hηd_sep j
      have h4 := (hKhi j _ (hborn (.inr j)).2).2
      have h5 := (B.hvals (.inr j)).2.1
      have hG₁_eq : G₁ z = G z := by
        rcases hz with h | h
        · exact hG₁_lo z h
        · exact hG₁_hi z (by linarith)
      rw [hG₁_eq] at h1 h2; dsimp [G, q₂, q₃] at h2 h3 h4 ⊢
      rcases hz with h | h <;> linarith
    rw [hG₂_out z hnot_d]
    rcases hz with h | h
    · exact hG₁_lo z h
    · exact hG₁_hi z (by linarith)
  have hG₂_eq_G_mid_bd : ∀ z, (2.41 : ℝ) < G z → G z < 2.59 → (2.41 : ℝ) ≤ G₂ z ∧ G₂ z ≤ 2.59 := fun z h1 h2 => by
    by_cases hd : ∃ j, z ∈ T_dn j
    · rcases hd with ⟨j, hj⟩; have h := hG₂_bd_Td j z hj; exact ⟨by linarith [h.1], h.2⟩
    · push Not at hd; rw [hG₂_out z hd]
      by_cases hu : ∃ i, z ∈ T_up i
      · rcases hu with ⟨i, hi⟩; have h := hG₁_bd_Tu i z hi; exact ⟨h.1, by linarith [h.2]⟩
      · push Not at hu; rw [hG₁_out z hu]; exact ⟨h1.le, h2.le⟩
  have hG₂_lo_eq : ∀ z, G z ≤ 2.41 → G₂ z = G z := fun z hz => hG₂_eq_G_out z (.inl hz)
  have hG₂_hi_eq : ∀ z, 2.59 ≤ G z → G₂ z = G z := fun z hz => hG₂_eq_G_out z (.inr hz)
  have hG₂_q3_eq : ∀ i : I₁, G₂ (q₃ (.inl i)) = 2.46 := fun i => by
    have hnot : ∀ j : I₄, q₃ (.inl i) ∉ T_dn j := fun j hj =>
      Set.disjoint_left.mp (hOpw (by simp : Sum.inr j ≠ Sum.inl i))
        (hTd_props j _ hj).2.2.1 (hO (.inl i) _ ((B.hK_cpt (.inl i)).2 (hborn (.inl i)).2))
    rw [hG₂_out _ hnot]; dsimp [G₁]; rw [hGR₁_p i]; norm_num
  have hG₂_q3_ev : ∀ i : I₁, G₂ =ᶠ[𝓝 (q₃ (.inl i))] fun w => G w + (2.46 - G (q₃ (.inl i))) := fun i => by
    have hnot : ∀ j : I₄, q₃ (.inl i) ∉ T_dn j := fun j hj =>
      Set.disjoint_left.mp (hOpw (by simp : Sum.inr j ≠ Sum.inl i))
        (hTd_props j _ hj).2.2.1 (hO (.inl i) _ ((B.hK_cpt (.inl i)).2 (hborn (.inl i)).2))
    have hcl : IsClosed (⋃ j : I₄, T_dn j) := hTd_lf.isClosed_iUnion fun j => (hTd_cpt j).isClosed
    have hmem : q₃ (.inl i) ∈ (⋃ j : I₄, T_dn j)ᶜ := by simpa using hnot
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem, hGR₁_evp i] with w hw hev
    rw [hG₂_out w (by simpa using hw)]
    dsimp [G₁, GR₀] at hev ⊢; linarith
  have hG₂_q2r_ev : ∀ j : I₄, G₂ =ᶠ[𝓝 (q₂ (.inr j))] fun w => G w + (2.54 - G (q₂ (.inr j))) := fun j => by
    have hopen : IsOpen {w : CappedInterior U | (2.49 : ℝ) < G w} := isOpen_lt continuous_const B.hF_sm.continuous
    have hmem : q₂ (.inr j) ∈ {w : CappedInterior U | (2.49 : ℝ) < G w} := by
      change (2.49 : ℝ) < G (q₂ (.inr j)); linarith [(hKhi j _ (hborn (.inr j)).1).1]
    filter_upwards [hG₂_evp j, hopen.mem_nhds hmem] with w hev hw
    rw [hev, hG₁_hi w (le_of_lt hw), hG₁_hi _ (by linarith [(hKhi j _ (hborn (.inr j)).1).1])]
  -- =====================================================================================
  -- STEP C: Assemble shrunk directed cancellation inputs `A` and `A'` on `(G₂, X)` and cancel!
  -- =====================================================================================
  have hAL₂ : ∀ x, F x ≤ 2.28 → G₂ x = F x ∧ X.toFun x = T.X_self.toFun x ∧
      (IsCriticalPt 5 G₂ x ↔ IsCriticalPt 5 F x) := fun x hx => by
    have h1 := hAg x (.inl hx)
    have h2 : G₂ x = G x := hG₂_lo_eq x (by rw [h1.1]; linarith)
    refine ⟨h2.trans h1.1, h1.2, (hG₂_crit_eq x).trans ?_⟩
    rw [hcrit]; refine ⟨?_, Or.inl⟩
    rintro (h | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact h
    · have hw := (B.hK_cpt k).2 (hborn k).1
      cases k with
      | inl i => linarith [(hJlo i _ hw).1]
      | inr j => linarith [(hJhi j _ hw).1]
    · have hw := (B.hK_cpt k).2 (hborn k).2
      cases k with
      | inl i => linarith [(hJlo i _ hw).1]
      | inr j => linarith [(hJhi j _ hw).1]
  have hAR₂ : ∀ x, 2.72 ≤ F x → G₂ x = F x ∧ X.toFun x = T.X_self.toFun x ∧
      (IsCriticalPt 5 G₂ x ↔ IsCriticalPt 5 F x) := fun x hx => by
    have h1 := hAg x (.inr hx)
    have h2 : G₂ x = G x := hG₂_hi_eq x (by rw [h1.1]; linarith)
    refine ⟨h2.trans h1.1, h1.2, (hG₂_crit_eq x).trans ?_⟩
    rw [hcrit]; refine ⟨?_, Or.inl⟩
    rintro (h | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact h
    · have hw := (B.hK_cpt k).2 (hborn k).1
      cases k with
      | inl i => linarith [(hJlo i _ hw).2]
      | inr j => linarith [(hJhi j _ hw).2]
    · have hw := (B.hK_cpt k).2 (hborn k).2
      cases k with
      | inl i => linarith [(hJlo i _ hw).2]
      | inr j => linarith [(hJhi j _ hw).2]
  have hγmid : (((2 : Fin 5).1 : ℝ) + 1 / 2) = 5 / 2 := by norm_num
  obtain ⟨hlegsL, hlegsR⟩ := w2_swarm_twisted_birth_legs_5d strip T.X_self_nn hband B hWpw hWlf O hOpw hO
    hJlo hJhi hKlo hKhi (fun i => (dataLo i).γ) (fun i => (dataHi i).γ) L R
  obtain ⟨hKoldL, hKoldR, hRegL, hRegR⟩ := w2_swarm_original_directed_escape_inputs_5d T hSame hNo
  have hpdL : ∀ i : I₁, T.F_self i.1.1 = 1 := fun i => by
    have h := hOldHeight i.1 i.2.1; rw [i.2.2] at h; simpa [F] using h
  have hpdR : ∀ i : I₄, (W2DirectedMorseData5D.reverse T).F_self i.1.1 = 1 := fun i => by
    have h := hOldHeight i.1 i.2.1; rw [i.2.2] at h; change 5 - F i.1 = 1; norm_num at h; linarith
  have hmidL : ∀ i : I₁, ∀ θ, T.F_self ((dataLo i).γ θ).1.1 = 5 / 2 := fun i θ => ((dataLo i).γ θ).2.trans hγmid
  have hmidR : ∀ i : I₄, ∀ θ, (W2DirectedMorseData5D.reverse T).F_self ((dataHi i).γ θ).1.1 = 5 / 2 := fun i θ => by
    change 5 - F ((dataHi i).γ θ).1 = 5 / 2
    have h := ((dataHi i).γ θ).2.trans hγmid; change F ((dataHi i).γ θ).1 = 5 / 2 at h; linarith
  -- Shrunk radii for `q₂ (.inl i)` and `q₃ (.inr j)` so their chart balls avoid ALL `T_up` and `T_dn`!
  let RqL : I₁ → ℝ := fun i => min (B.r_m2 (.inl i)) (Real.sqrt ((G (q₃ (.inl i)) - G (q₂ (.inl i))) / 4))
  have hRqL_pos : ∀ i, 0 < RqL i := fun i =>
    lt_min (B.hparams (.inl i)).2.2.2.2.2.2.2.1 (Real.sqrt_pos.mpr (by dsimp [G, q₂, q₃]; linarith [(B.hvals (.inl i)).2.1]))
  have hRqL_le : ∀ i, RqL i ≤ B.r_m2 (.inl i) := fun i => min_le_left _ _
  have hRqL_eq : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (RqL i),
      G₂ ((B.φ₂ (.inl i)).symm z) = G ((B.φ₂ (.inl i)).symm z) := fun i z hz => by
    have hz' : z ∈ Metric.closedBall (0 : Euc5) (B.r_m2 (.inl i)) := Metric.closedBall_subset_closedBall (hRqL_le i) hz
    have hW_mem := hbox₂ (.inl i) z hz'
    have hnot_d : ∀ j : I₄, (B.φ₂ (.inl i)).symm z ∉ T_dn j := fun j hj =>
      Set.disjoint_left.mp (hOpw (by simp : Sum.inr j ≠ Sum.inl i)) (hTd_props j _ hj).2.2.1 (hO (.inl i) _ hW_mem)
    rw [hG₂_out _ hnot_d]
    refine hG₁_out _ fun k hk => ?_
    by_cases hki : k = i
    · subst hki
      have hFz : G ((B.φ₂ (.inl k)).symm z) ≤ G (q₂ (.inl k)) + (G (q₃ (.inl k)) - G (q₂ (.inl k))) / 4 := by
        dsimp only [G]; rw [B.hφ2_F (.inl k) z hz', w2MorseQuad_eq_pos_sub_neg]
        have hpos_le : w2MorsePosSq 2 z ≤ ‖z‖ ^ 2 := by
          linarith [w2NormSq_eq_neg_add_pos 2 z, w2MorseNegSq_nonneg 2 z]
        have hzn : ‖z‖ ≤ RqL k := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hsq : (RqL k) ^ 2 ≤ (G (q₃ (.inl k)) - G (q₂ (.inl k))) / 4 := by
          have h1 : RqL k ≤ Real.sqrt ((G (q₃ (.inl k)) - G (q₂ (.inl k))) / 4) := min_le_right _ _
          nlinarith [Real.sq_sqrt (show 0 ≤ (G (q₃ (.inl k)) - G (q₂ (.inl k))) / 4 by
            dsimp [G, q₂, q₃]; linarith [(B.hvals (.inl k)).2.1]), hRqL_pos k]
        have hzsq : ‖z‖ ^ 2 ≤ (RqL k) ^ 2 := by nlinarith [norm_nonneg z, hRqL_pos k]
        dsimp [G, q₂, q₃] at hsq ⊢; linarith [w2MorseNegSq_nonneg 2 z]
      linarith [hηu_sep k, (hTu_props k _ hk).2.2.2.2.1]
    · exact Set.disjoint_left.mp (hOpw (fun h => hki (Sum.inl.inj h))) (hTu_props k _ hk).2.2.1 (hO (.inl i) _ hW_mem)
  let RqR : I₄ → ℝ := fun j => min (B.r_m3 (.inr j)) (Real.sqrt ((G (q₃ (.inr j)) - G (q₂ (.inr j))) / 4))
  have hRqR_pos : ∀ j, 0 < RqR j := fun j =>
    lt_min (B.hparams (.inr j)).2.2.2.2.2.2.2.2.1 (Real.sqrt_pos.mpr (by dsimp [G, q₂, q₃]; linarith [(B.hvals (.inr j)).2.1]))
  have hRqR_le : ∀ j, RqR j ≤ B.r_m3 (.inr j) := fun j => min_le_left _ _
  have hRqR_eq : ∀ j, ∀ z ∈ Metric.closedBall (0 : Euc5) (RqR j),
      G₂ ((B.φ₃ (.inr j)).symm z) = G ((B.φ₃ (.inr j)).symm z) := fun j z hz => by
    have hz' : z ∈ Metric.closedBall (0 : Euc5) (B.r_m3 (.inr j)) := Metric.closedBall_subset_closedBall (hRqR_le j) hz
    have hW_mem := hbox₃ (.inr j) z hz'
    have hnot_u : ∀ i : I₁, (B.φ₃ (.inr j)).symm z ∉ T_up i := fun i hi =>
      Set.disjoint_left.mp (hOpw (by simp : Sum.inl i ≠ Sum.inr j)) (hTu_props i _ hi).2.2.1 (hO (.inr j) _ hW_mem)
    have hG₁_z : G₁ ((B.φ₃ (.inr j)).symm z) = G ((B.φ₃ (.inr j)).symm z) := hG₁_out _ hnot_u
    rw [← hG₁_z]
    refine hG₂_out _ fun k hk => ?_
    by_cases hkj : k = j
    · subst hkj
      have hFz : G (q₃ (.inr k)) - (G (q₃ (.inr k)) - G (q₂ (.inr k))) / 4 ≤ G ((B.φ₃ (.inr k)).symm z) := by
        dsimp only [G]; rw [B.hφ3_F (.inr k) z hz', w2MorseQuad_eq_pos_sub_neg]
        have hneg_le : w2MorseNegSq 3 z ≤ ‖z‖ ^ 2 := by
          linarith [w2NormSq_eq_neg_add_pos 3 z, w2MorsePosSq_nonneg 3 z]
        have hzn : ‖z‖ ≤ RqR k := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hsq : (RqR k) ^ 2 ≤ (G (q₃ (.inr k)) - G (q₂ (.inr k))) / 4 := by
          have h1 : RqR k ≤ Real.sqrt ((G (q₃ (.inr k)) - G (q₂ (.inr k))) / 4) := min_le_right _ _
          nlinarith [Real.sq_sqrt (show 0 ≤ (G (q₃ (.inr k)) - G (q₂ (.inr k))) / 4 by
            dsimp [G, q₂, q₃]; linarith [(B.hvals (.inr k)).2.1]), hRqR_pos k]
        have hzsq : ‖z‖ ^ 2 ≤ (RqR k) ^ 2 := by nlinarith [norm_nonneg z, hRqR_pos k]
        dsimp [G, q₂, q₃] at hsq ⊢; linarith [w2MorsePosSq_nonneg 3 z]
      have h1 := (hTd_props k _ hk).2.2.2.2.2; rw [hG₁_z] at h1
      linarith [hηd_sep k]
    · exact Set.disjoint_left.mp (hOpw (fun h => hkj (Sum.inr.inj h))) (hTd_props k _ hk).2.2.1 (hO (.inr j) _ hW_mem)
  -- Reverse Morse charts at `q₃ (.inr j)` on `5 - G₂`:
  let GR₂ : CappedInterior U → ℝ := fun x => 5 - G₂ x
  have hGR₂_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ GR₂ := contMDiff_const.sub hG₂_sm
  have hReverseChart : ∀ j : I₄, ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
      q₃ (.inr j) ∈ φ.source ∧ φ (q₃ (.inr j)) = 0 ∧
      Metric.closedBall 0 (RqR j) ⊆ φ.target ∧
      φ.symm '' Metric.closedBall 0 (RqR j) = (B.φ₃ (.inr j)).symm '' Metric.closedBall 0 (RqR j) ∧
      (∀ z ∈ Metric.closedBall 0 (RqR j), GR₂ (φ.symm z) = GR₂ (q₃ (.inr j)) + morseQuad 2 5 z) ∧
      (∀ z ∈ Metric.closedBall 0 (RqR j), chartVec φ X.neg.toFun z = morseGrad2 2 z) ∧
      (∀ a b : ℝ, φ.symm (mkEuc5 a b 0 0 0) = (B.φ₃ (.inr j)).symm (mkEuc5 0 0 0 a b)) := fun j => by
    have hq3_eq : G₂ (q₃ (.inr j)) = G (q₃ (.inr j)) := by
      have h0 := hRqR_eq j 0 (Metric.mem_closedBall_self (hRqR_pos j).le)
      rwa [← (B.hφ3_src (.inr j)).2, (B.φ₃ (.inr j)).left_inv (B.hφ3_src (.inr j)).1] at h0
    have hF_ball : ∀ z ∈ Metric.closedBall 0 (RqR j), G₂ ((B.φ₃ (.inr j)).symm z) = G₂ (q₃ (.inr j)) + morseQuad 3 5 z :=
      fun z hz => by rw [hRqR_eq j z hz, hq3_eq]; exact B.hφ3_F (.inr j) z (Metric.closedBall_subset_closedBall (hRqR_le j) hz)
    exact w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := 5) (hRqR_pos j)
      (B.hφ3_ma (.inr j)) (B.hφ3_src (.inr j)).1 (B.hφ3_src (.inr j)).2
      ((Metric.closedBall_subset_closedBall (hRqR_le j)).trans (B.hφ3_cb (.inr j)).1)
      hF_ball (fun z hz => hModel₃ (.inr j) z (Metric.closedBall_subset_closedBall (hRqR_le j) hz))
  choose φR hφR hφRsrc hφRzero hφRcb hφRimage hφRF hφRX hφRcoord using hReverseChart
  have hG₂_in_band : ∀ z, (0.40 : ℝ) ≤ G z → G z ≤ 2.55 → (0.40 : ℝ) ≤ G₂ z ∧ G₂ z ≤ 2.59 := fun z h1 h2 => by
    by_cases hlo : G z ≤ 2.41
    · rw [hG₂_lo_eq z hlo]; exact ⟨h1, by linarith⟩
    · push Not at hlo
      have h := hG₂_eq_G_mid_bd z hlo (by linarith)
      exact ⟨by linarith [h.1], h.2⟩
  -- Build forward cancellation input `A`:
  have hq2l_eq : ∀ i : I₁, G₂ (q₂ (.inl i)) = G (q₂ (.inl i)) := fun i => by
    have h0 := hRqL_eq i 0 (Metric.mem_closedBall_self (hRqL_pos i).le)
    rwa [← (B.hφ2_src (.inl i)).2, (B.φ₂ (.inl i)).left_inv (B.hφ2_src (.inl i)).1] at h0
  have hq3r_eq : ∀ j : I₄, G₂ (q₃ (.inr j)) = G (q₃ (.inr j)) := fun j => by
    have h0 := hRqR_eq j 0 (Metric.mem_closedBall_self (hRqR_pos j).le)
    rwa [← (B.hφ3_src (.inr j)).2, (B.φ₃ (.inr j)).left_inv (B.hφ3_src (.inr j)).1] at h0
  obtain ⟨A⟩ := w2_swarm_belt_cancel_inputs_5d T (W2DirectedMorseData5D.forward T)
    (fun i : I₁ => i.1) (fun i => q₂ (.inl i)) dataLo Subtype.val_injective
    (fun _ _ h => Sum.inl.inj (hqi₂ h)) (fun i => i.2.1) hpdL (fun i => i.2.1)
    hzero hmidL T.X_self_nn (w2_directed_forward_spread T) hKoldL hRegL hG₂_sm hG₂_nn
    hAL₂ (fun i => (hG₂_crit_eq _).mpr (hq₂crit (.inl i)))
    (fun i => by rw [hq2l_eq i]; have h := hKlo i _ (hborn (.inl i)).1; exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun i => B.φ₂ (.inl i)) RqL hRqL_pos (fun i => B.hφ2_ma (.inl i))
    (fun i => (Metric.closedBall_subset_closedBall (hRqL_le i)).trans (B.hφ2_cb (.inl i)).1)
    (fun i => by rw [← (B.hφ2_src (.inl i)).2, (B.φ₂ (.inl i)).left_inv (B.hφ2_src (.inl i)).1])
    (fun i z hz => by rw [hRqL_eq i z hz, hq2l_eq i]; exact B.hφ2_F (.inl i) z (Metric.closedBall_subset_closedBall (hRqL_le i) hz))
    (fun i z hz => hModel₂ (.inl i) z (Metric.closedBall_subset_closedBall (hRqL_le i) hz))
    (fun i z hz => by
      rw [hRqL_eq i z hz]
      have hw := hbox₂ (.inl i) z (Metric.closedBall_subset_closedBall (hRqL_le i) hz)
      have hh := hWG (.inl i) _ hw
      exact ⟨by linarith [hh.1], by linarith [hh.2], (hW (.inl i) _ hw).2.le⟩)
    (fun i θ x hx ht => by
      have hleg := w2_swarm_connect_prepared_lower_5d strip T.X_self_nn hband hγmid
        (fun z hz => by
          have h1 := hAg z (.inl hz)
          refine ⟨h1.1, h1.2, ?_⟩
          rw [hcrit]; refine ⟨?_, Or.inl⟩
          rintro (h | ⟨k, rfl⟩ | ⟨k, rfl⟩)
          · exact h
          · cases k with
            | inl k => linarith [(hJlo k _ ((B.hK_cpt (.inl k)).2 (hborn (.inl k)).1)).1]
            | inr k => linarith [(hJhi k _ ((B.hK_cpt (.inr k)).2 (hborn (.inr k)).1)).1]
          · cases k with
            | inl k => linarith [(hJlo k _ ((B.hK_cpt (.inl k)).2 (hborn (.inl k)).2)).1]
            | inr k => linarith [(hJhi k _ ((B.hK_cpt (.inr k)).2 (hborn (.inr k)).2)).1])
        ((dataLo i).γ θ) hx ht
        (hlegsL i θ (RqL i / 8) (by positivity [hRqL_pos i]) (by linarith [hRqL_le i, hRqL_pos i]))
      have href := w2_swarm_transit_refine_upper_5d B.hF_sm hnn hleg
      have htop_lt : G ((B.φ₂ (.inl i)).symm (mkEuc5 (-(RqL i / 8) * Real.sin θ) (RqL i / 8 * Real.cos θ) 0 0 0)) < 2.43 := by
        have hcb_pt : mkEuc5 (-(RqL i / 8) * Real.sin θ) (RqL i / 8 * Real.cos θ) 0 0 0 ∈ Metric.closedBall 0 (B.r_m2 (.inl i)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖mkEuc5 (-(RqL i / 8) * Real.sin θ) (RqL i / 8 * Real.cos θ) 0 0 0‖ ^ 2 = (RqL i / 8) ^ 2 := by
            rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
            calc _ = (RqL i / 8) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
                 _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
          nlinarith [norm_nonneg (mkEuc5 (-(RqL i / 8) * Real.sin θ) (RqL i / 8 * Real.cos θ) 0 0 0), hRqL_le i, hRqL_pos i]
        exact (hWG (.inl i) _ (hbox₂ (.inl i) _ hcb_pt)).2
      exact w2_swarm_transit_mono_5d href fun z hz => by
        have hGz_lt : G z < 2.43 := lt_of_le_of_lt hz.2 htop_lt
        have hbd : (0.40 : ℝ) ≤ G₂ z ∧ G₂ z ≤ 2.55 := by
          by_cases hlo : G z ≤ 2.41
          · rw [hG₂_lo_eq z hlo]; exact ⟨hz.1.1, by linarith⟩
          · push Not at hlo
            have hnot_d : ∀ j : I₄, z ∉ T_dn j := fun j hj => by
              have h1 := (hTd_props j z hj).2.2.2.2.1
              by_cases hu : ∃ k, z ∈ T_up k
              · rcases hu with ⟨k, hk⟩; linarith [(hG₁_bd_Tu k z hk).2]
              · push Not at hu; rw [hG₁_out z hu] at h1; linarith
            rw [hG₂_out z hnot_d]
            by_cases hu : ∃ k, z ∈ T_up k
            · rcases hu with ⟨k, hk⟩; have hb := hG₁_bd_Tu k z hk; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
            · push Not at hu; rw [hG₁_out z hu]; exact ⟨by linarith, by linarith⟩
        exact ⟨hbd.1, hbd.2, (not_iff_not.mpr (hG₂_crit_eq z)).mpr hz.1.2.2⟩)
  -- Build reverse cancellation input `A'`:
  have hAgreeR₂ : ∀ x, (W2DirectedMorseData5D.reverse T).F_self x.1 ≤ 2.28 →
      GR₂ x = (W2DirectedMorseData5D.reverse T).F_self x.1 ∧ X.neg.toFun x = T.X_self.neg.toFun x ∧
      (IsCriticalPt 5 GR₂ x ↔ IsCriticalPt 5 ((W2DirectedMorseData5D.reverse T).F_self ∘ Subtype.val) x) := by
    intro x hx
    change 5 - F x ≤ 2.28 at hx
    have he := hAR₂ x (by linarith)
    refine ⟨by dsimp [GR₂]; change 5 - G₂ x = 5 - F x; rw [he.1], ?_, ?_⟩
    · change (-1 : ℝ) • X.toFun x = (-1 : ℝ) • T.X_self.toFun x; rw [he.2.1]
    · rw [w2_swarm_reflect_crit_5d hG₂_sm, w2_reverse_crit_iff]; exact he.2.2
  have hnr₂ : ∀ x, 0 ≤ X.neg.lieDeriv GR₂ x := fun x => by
    rw [w2_swarm_reflect_lie_5d hG₂_sm]; exact hG₂_nn x
  obtain ⟨A'⟩ := w2_swarm_belt_cancel_inputs_5d T (W2DirectedMorseData5D.reverse T)
    (fun i : I₄ => i.1) (fun i => q₃ (.inr i)) dataHi Subtype.val_injective
    (fun _ _ h => Sum.inr.inj (hqi₃ h)) (fun i => i.2.1) hpdR
    (fun i => (w2_reverse_crit_iff T i.1).mpr i.2.1)
    hzeroR hmidR
    (fun x => by change T.X_self.neg.lieDeriv (fun z => 5 - F z) x ≥ 0; rw [w2_swarm_reflect_lie_5d T.F_self_smooth_int]; exact T.X_self_nn x)
    (w2_directed_reverse_spread T) hKoldR hRegR hGR₂_sm hnr₂ hAgreeR₂
    (fun j => (w2_swarm_reflect_crit_5d hG₂_sm 5 _).mpr ((hG₂_crit_eq _).mpr (hq₃crit (.inr j))))
    (fun j => by dsimp [GR₂]; rw [hq3r_eq j]; have h := hKhi j _ (hborn (.inr j)).2; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
    φR RqR hRqR_pos hφR hφRcb (fun j => by rw [← hφRzero j, (φR j).left_inv (hφRsrc j)]) hφRF hφRX
    (fun j z hz => by
      have hw : (φR j).symm z ∈ W (.inr j) := by
        have he : (φR j).symm z ∈ (φR j).symm '' Metric.closedBall 0 (RqR j) := ⟨z, hz, rfl⟩
        rw [hφRimage j] at he; rcases he with ⟨w, hw, hew⟩; rw [← hew]
        exact hbox₃ (.inr j) w (Metric.closedBall_subset_closedBall (hRqR_le j) hw)
      have hG₂_eq : G₂ ((φR j).symm z) = G ((φR j).symm z) := by
        have he : (φR j).symm z ∈ (φR j).symm '' Metric.closedBall 0 (RqR j) := ⟨z, hz, rfl⟩
        rw [hφRimage j] at he; rcases he with ⟨w, hw, hew⟩; rw [← hew]; exact hRqR_eq j w hw
      have hh := hWG (.inr j) _ hw
      dsimp [GR₂]; rw [hG₂_eq]
      exact ⟨by linarith [hh.2], by linarith [hh.1], (hW (.inr j) _ hw).2.le⟩)
    (fun j θ x hx ht => by
      rw [hφRcoord]
      have hleg := w2_swarm_connect_prepared_upper_5d strip T.X_self_nn hband hγmid B.hF_sm
        (fun z hz => by
          have h1 := hAg z (.inr hz)
          refine ⟨h1.1, h1.2, ?_⟩
          rw [hcrit]; refine ⟨?_, Or.inl⟩
          rintro (h | ⟨k, rfl⟩ | ⟨k, rfl⟩)
          · exact h
          · cases k with
            | inl k => linarith [(hJlo k _ ((B.hK_cpt (.inl k)).2 (hborn (.inl k)).1)).2]
            | inr k => linarith [(hJhi k _ ((B.hK_cpt (.inr k)).2 (hborn (.inr k)).1)).2]
          · cases k with
            | inl k => linarith [(hJlo k _ ((B.hK_cpt (.inl k)).2 (hborn (.inl k)).2)).2]
            | inr k => linarith [(hJhi k _ ((B.hK_cpt (.inr k)).2 (hborn (.inr k)).2)).2])
        ((dataHi j).γ θ) (by change 5 - F x < 2.28 at hx; linarith) ht
        (hlegsR j θ (RqR j / 8) (by positivity [hRqR_pos j]) (by linarith [hRqR_le j, hRqR_pos j]))
      have href := w2_swarm_transit_refine_upper_5d hGR₀_sm hXr₀_nn hleg
      have htop_lt : GR₀ ((B.φ₃ (.inr j)).symm (mkEuc5 0 0 0 (-(RqR j / 8) * Real.sin θ) (RqR j / 8 * Real.cos θ))) < 2.43 := by
        have hcb_pt : mkEuc5 0 0 0 (-(RqR j / 8) * Real.sin θ) (RqR j / 8 * Real.cos θ) ∈ Metric.closedBall 0 (B.r_m3 (.inr j)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖mkEuc5 0 0 0 (-(RqR j / 8) * Real.sin θ) (RqR j / 8 * Real.cos θ)‖ ^ 2 = (RqR j / 8) ^ 2 := by
            rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
            calc _ = (RqR j / 8) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
                 _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
          nlinarith [norm_nonneg (mkEuc5 0 0 0 (-(RqR j / 8) * Real.sin θ) (RqR j / 8 * Real.cos θ)), hRqR_le j, hRqR_pos j]
        dsimp [GR₀]; linarith [(hWG (.inr j) _ (hbox₃ (.inr j) _ hcb_pt)).1]
      exact w2_swarm_transit_mono_5d href fun z hz => by
        have hGRz_lt : GR₀ z < 2.43 := lt_of_le_of_lt hz.2 htop_lt
        have hGz_gt : (2.57 : ℝ) < G z := by dsimp [GR₀] at hGRz_lt; linarith
        have hbd : (0.40 : ℝ) ≤ GR₂ z ∧ GR₂ z ≤ 2.55 := by
          dsimp [GR₂]
          by_cases hhi : 2.59 ≤ G z
          · rw [hG₂_hi_eq z hhi]; dsimp [GR₀] at hz; exact ⟨hz.1.1, by linarith⟩
          · push Not at hhi
            have hmid := hG₂_eq_G_mid_bd z (by linarith) hhi
            have hnot_u : ∀ i : I₁, z ∉ T_up i := fun i hi => by linarith [(hTu_props i z hi).2.2.2.2.2]
            have hG₁_z : G₁ z = G z := hG₁_out z hnot_u
            by_cases hd : ∃ k, z ∈ T_dn k
            · rcases hd with ⟨k, hk⟩; have hb := hG₂_bd_Td k z hk; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
            · push Not at hd; rw [hG₂_out z hd, hG₁_z]; exact ⟨by linarith, by linarith⟩
        refine ⟨hbd.1, hbd.2, ?_⟩
        rw [w2_swarm_reflect_crit_5d hG₂_sm, hG₂_crit_eq]
        exact (not_iff_not.mpr (w2_swarm_reflect_crit_5d B.hF_sm 5 z)).mp hz.1.2.2)
  -- Global bounds, compact slabs, and other-critical height lower bounds for `G₂`:
  have hG₂_bounds : ∀ x, -(1 / 2 : ℝ) < G₂ x ∧ G₂ x < 11 / 2 := fun x => by
    by_cases hout : G x ≤ 2.41 ∨ 2.59 ≤ G x
    · rw [hG₂_eq_G_out x hout]
      by_cases hx : ∃ k, x ∈ B.K_box k
      · rcases hx with ⟨k, hk⟩
        cases k with
        | inl i => exact ⟨by linarith [(hKlo i x hk).1], by linarith [(hKlo i x hk).2]⟩
        | inr j => exact ⟨by linarith [(hKhi j x hk).1], by linarith [(hKhi j x hk).2]⟩
      · push Not at hx; dsimp only [G]; rw [B.hF_out x hx]; exact T.F_self_int_bounds x
    · push Not at hout; have hb := hG₂_eq_G_mid_bd x hout.1 hout.2; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hKG₂ : ∀ s : ℝ, IsCompact {x : CappedInterior U | (0.25 : ℝ) ≤ G₂ x ∧ G₂ x ≤ 4.75 ∧ r x ≤ s} := fun s =>
    w2_swarm_compact_radial_slabs_of_band_edit hG₂_sm.continuous hr_cont
      (fun t => by
        convert T.toBoundedSpread.compact_int_band_sublevel t 0.25 4.75 (by norm_num) (by norm_num) using 1
        ext x; simp only [Set.mem_ofPred_eq, F, r, Function.comp_apply]; tauto)
      (fun x hx => (hG₂_eq_G_out x (hx.imp (fun h => by rw [(hAg x (.inl (by linarith))).1]; linarith)
        (fun h => by rw [(hAg x (.inr (by linarith))).1]; linarith))).trans
        (hAg x (hx.imp (fun h => by linarith) (fun h => by linarith))).1)
      0.25 4.75 s le_rfl le_rfl
  have hother₂ : ∀ x, IsCriticalPt 5 G₂ x → (∀ i : I₁, x ≠ i.1) → (∀ i : I₁, x ≠ q₂ (.inl i)) → 1.5 ≤ G₂ x := by
    intro x hx hp hq
    rcases (hcrit x).mp ((hG₂_crit_eq x).mp hx) with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hi : (T.critIdx x).1 ≠ 1 := fun hi => hp ⟨x, hOld, hi⟩ rfl
      have hh := (w2_swarm_old_other_directed_critical_height_5d T hSame hNo x hOld).1 hi
      have hGeq : G x = F x := hOldQ x hOld
      have hG₂eq : G₂ x = G x := hG₂_eq_G_out x (by
        have he := hOldHeight x hOld
        have hnat : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
        rcases hnat with hn | hn
        · left; rw [hGeq, he]
          have hle : ((T.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast hn
          linarith
        · right; rw [hGeq, he]
          have hge : (3 : ℝ) ≤ ((T.critIdx x).1 : ℝ) := by exact_mod_cast hn
          linarith)
      rw [hG₂eq, hGeq]; dsimp [F]; linarith
    · cases k with
      | inl i => exact False.elim (hq i rfl)
      | inr j => rw [hG₂_p j]; norm_num
    · cases k with
      | inl i => rw [hG₂_q3_eq i]; norm_num
      | inr j => rw [hq3r_eq j]; linarith [(hKhi j _ (hborn (.inr j)).2).1]
  have hotherR₂ : ∀ x, IsCriticalPt 5 G₂ x → (∀ j : I₄, x ≠ j.1) → (∀ j : I₄, x ≠ q₃ (.inr j)) → 1.5 ≤ 5 - G₂ x := by
    intro x hx hp hq
    rcases (hcrit x).mp ((hG₂_crit_eq x).mp hx) with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hi : (T.critIdx x).1 ≠ 4 := fun hi => hp ⟨x, hOld, hi⟩ rfl
      have hh := (w2_swarm_old_other_directed_critical_height_5d T hSame hNo x hOld).2 hi
      have hGeq : G x = F x := hOldQ x hOld
      have hG₂eq : G₂ x = G x := hG₂_eq_G_out x (by
        have he := hOldHeight x hOld
        have hnat : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
        rcases hnat with hn | hn
        · left; rw [hGeq, he]
          have hle : ((T.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast hn
          linarith
        · right; rw [hGeq, he]
          have hge : (3 : ℝ) ≤ ((T.critIdx x).1 : ℝ) := by exact_mod_cast hn
          linarith)
      rw [hG₂eq, hGeq]; dsimp [F]; linarith
    · cases k with
      | inl i => rw [hq2l_eq i]; linarith [(hKlo i _ (hborn (.inl i)).1).2]
      | inr j => rw [hG₂_p j]; norm_num
    · cases k with
      | inl i => rw [hG₂_q3_eq i]; norm_num
      | inr j => exact False.elim (hq j rfl)
  obtain ⟨g, Y, L', hL', hg, hm, hb, hy, hypos, hc, he, heends, hsp⟩ :=
    w2_swarm_cancel_both_directed_5d A A' hG₂_sm hG₂_morse hr_cont hG₂_bounds hKG₂ hG₂_nn hG₂_pos
      R.hR_nn hSpread hother₂ hotherR₂
  refine ⟨⟨g, Y, L', hL', hg, hm, hb, hy, hypos, hsp, ?_, ?_⟩⟩
  · intro x hx
    change F x ≤ 0.45 ∨ 4.55 ≤ F x at hx
    have h1 := hAg x (hx.imp (fun h => by linarith) (fun h => by linarith))
    have h2 : G₂ x = G x := hG₂_eq_G_out x (hx.imp (fun h => by rw [h1.1]; linarith) (fun h => by rw [h1.1]; linarith))
    have hh : G₂ x ≤ 0.45 ∨ 4.55 ≤ G₂ x := by rw [h2, h1.1]; exact hx
    have h' := heends x hh
    exact ⟨h'.1.trans (h2.trans h1.1), h'.2.trans h1.2⟩
  · intro x hx
    have hh := (hc x).mp hx
    have hEq := he x hx
    rcases (hcrit x).mp ((hG₂_crit_eq x).mp hh.1) with hOld | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hi₁ : (T.critIdx x).1 ≠ 1 := fun hi => hh.2.1 ⟨x, hOld, hi⟩ rfl
      have hi₄ : (T.critIdx x).1 ≠ 4 := fun hi => hh.2.2.2.1 ⟨x, hOld, hi⟩ rfl
      have hno := hNo x hOld; change (T.critIdx x).1 ≠ 0 ∧ (T.critIdx x).1 ≠ 5 at hno
      have hidx : (T.critIdx x).1 = 2 ∨ (T.critIdx x).1 = 3 := by omega
      have hG₂_ev_G : G₂ =ᶠ[𝓝 x] G := by
        have hopen : IsOpen {z : CappedInterior U | G z < 2.41 ∨ 2.59 < G z} :=
          (isOpen_lt B.hF_sm.continuous continuous_const).union (isOpen_lt continuous_const B.hF_sm.continuous)
        have hmem : G x < 2.41 ∨ 2.59 < G x := by
          rw [hOldQ x hOld, hOldHeight x hOld]
          rcases hidx with h | h <;> rw [h] <;> norm_num
        exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz =>
          hG₂_eq_G_out z (hz.imp le_of_lt le_of_lt)
      have hF' := (hEq.1.trans hG₂_ev_G).trans (hgerm x hOld).1
      have hX' : Y.toFun =ᶠ[𝓝 x] T.X_self.toFun := by
        have hh' : F x < 2.28 ∨ 2.72 < F x := by
          rw [hOldHeight x hOld]; rcases hidx with h | h <;> rw [h] <;> norm_num
        have ho : IsOpen {z : CappedInterior U | F z < 2.28 ∨ 2.72 < F z} :=
          (isOpen_lt T.F_self_smooth_int.continuous continuous_const).union
            (isOpen_lt continuous_const T.F_self_smooth_int.continuous)
        exact hEq.2.trans (Filter.eventually_of_mem (ho.mem_nhds hh') fun z hz => (hAg z (hz.imp le_of_lt le_of_lt)).2)
      have hGerm := w2_swarm_adapted_germ_congr_5d (hcharts x hOld) hF' hX'
      have hval : g x = F x := hF'.eq_of_nhds
      rw [hOldHeight x hOld] at hval
      rcases hidx with hi | hi
      · left; rw [hi] at hval hGerm; exact ⟨Or.inl (by norm_num at hval; exact hval), hGerm⟩
      · right; rw [hi] at hval hGerm; exact ⟨Or.inl (by norm_num at hval; exact hval), hGerm⟩
    · cases k with
      | inl i => exact False.elim (hh.2.2.1 i rfl)
      | inr j =>
        left
        have hmodel : W2SwarmAdaptedGerm5D G X (q₂ (.inr j)) 2 :=
          ⟨B.φ₂ (.inr j), B.r_m2 (.inr j), B.hφ2_ma _, (B.hφ2_src _).1, (B.hφ2_src _).2,
            (B.hparams _).2.2.2.2.2.2.2.1, (B.hφ2_cb _).1, B.hφ2_F _, hModel₂ _⟩
        exact ⟨Or.inr (hEq.1.eq_of_nhds.trans (hG₂_p j)),
          w2_swarm_adapted_germ_shift_5d hmodel (hEq.1.trans (hG₂_q2r_ev j)) hEq.2⟩
    · cases k with
      | inr j => exact False.elim (hh.2.2.2.2 j rfl)
      | inl i =>
        right
        have hmodel : W2SwarmAdaptedGerm5D G X (q₃ (.inl i)) 3 :=
          ⟨B.φ₃ (.inl i), B.r_m3 (.inl i), B.hφ3_ma _, (B.hφ3_src _).1, (B.hφ3_src _).2,
            (B.hparams _).2.2.2.2.2.2.2.2.1, (B.hφ3_cb _).1, B.hφ3_F _, hModel₃ _⟩
        exact ⟨Or.inr (hEq.1.eq_of_nhds.trans (hG₂_q3_eq i)),
          w2_swarm_adapted_germ_shift_5d hmodel (hEq.1.trans (hG₂_q3_ev i)) hEq.2⟩

end PreCancelEqualize

#print axioms w2_swarm_05j_four_level_cancel_5d

end Poincare4DModern.Outer
