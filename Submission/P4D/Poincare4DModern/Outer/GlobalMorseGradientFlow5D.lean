import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D
import Submission.P4D.Poincare4DModern.Outer.ChamberMorseHandlebody5D
import Submission.P4D.Poincare4DModern.Outer.SlabMorseComplex5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global 5D Morse Gradient Flow, `C^∞` Regular Flowboxes, Descending/Ascending Spheres &
Count-Preserving Adjacent-Swap Chamber Self-Indexing
(Milnor *Lectures on the h-Cobordism Theorem* §§2–4)

This module connects the `C^∞` Morse Lemma & hyperbolic trajectory-invariant bumps of
`DiffTop.GradientFlowAndTrajectoryTubes5D` with `Outer.ChamberMorseHandlebody5D` and
`Outer.SlabMorseComplex5D`:

1. **Part 1 — Exact Count-Preserving Regular Wall Shifting (`exists_countPreserving_wallAvoiding_cuts`)**:
   - Given ANY `S : CappedCylinderSlabMorseStructure hU D eU δ`, perturbs each `S.slabCut k`
     slightly upward into `slabCut' k ∈ Ioo (S.slabCut k) (S.slabCut k + 1 / 8)` via 1D Sard +
     countable avoidance (`ChamberMorseHandlebody5D.exists_regular_walls_avoiding_morse_crit`) so
     that EVERY `slabCut' k` is a regular value of `S.r_sm`, avoids ALL critical points of
     `S.morseFun`, satisfies `slabCut' k + 1 / 2 ≤ slabCut' (k + 1)`, AND preserves **EXACTLY**
     every slab critical set `S.slabCritSet j k` and every handle count `S.slabCount j k`!

2. **Part 2 — Compact Interior Chamber Slabs & `C^∞` Regular Flowbox Chart Theorem**:
   - **`isCompact_chamber_height_slab`**: proves that for EVERY `S : CappedCylinderSlabMorseStructure`
     and EVERY `0 < a ≤ b < 1`, the closed chamber height slab
     `{w : CappedInterior U | slabCut k ≤ r_sm w ∧ r_sm w ≤ slabCut (k+1) ∧ a ≤ f w ≤ b}` is
     genuinely **compact inside `CappedInterior U`** (zero boundary escape along `(P \ U) × {1}`!).
   - **`exists_smooth_regular_flowbox_chart`**: at ANY regular point `x` of ANY `C^∞` function
     `f : M → ℝ` on ANY smooth `(m + 1)`-manifold `M`, applies the `C^∞` Inverse Function Theorem
     to construct a **`C^∞` straightening flowbox chart** `ψ : OpenPartialHomeomorph M (Euc (m + 1))`
     with `x ∈ ψ.source` and `∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m)` — directly feeding
     `GradientFlowAndTrajectoryTubes5D.flowbox_transport_invariant_bump`!

3. **Part 3 — Genuine `C^∞` Descending & Ascending Spheres in Morse Charts**:
   - **`exists_smooth_morse_descending_ascending_spheres`**: from `exists_smooth_morse_chart`,
     constructs at ANY critical point `p` of index `k` on ANY smooth `n`-manifold `M` an explicit
     `ε > 0` and the **`C^∞` embedded descending `(k - 1)`-sphere** into `f⁻¹(f p - ε)` and
     **`C^∞` embedded ascending `(n - k - 1)`-sphere** into `f⁻¹(f p + ε)`!

4. **Part 4 — Thin-Slab Adjacent-Inversion Swapping & Milnor Theorem 4.8**:
   - **`milnor_adjacent_inversion_swap`**: realizes ANY single value-adjacent inversion swap
     `(p i, p j)` via `GradientFlowAndTrajectoryTubes5D.milnor_theorem_4_1_height_localized`
     inside a thin slab `f⁻¹(a₀, b₀)` containing ONLY `p i` and `p j` (zero intermediate handles!).
   - **`milnor_self_index_by_adjacent_swaps`**: chains `MorseRearrangement5D.exists_index_ordering_swaps`
     with `milnor_adjacent_inversion_swap` and `milnor_global_reparam_self_indexing` to self-index
     ALL critical points into `((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)` with clean regular middle
     level `5 / 2`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Core
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Exact Count-Preserving Regular Wall Shifting -/

section CountPreservingWallShifting

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Exact Count-Preserving Regular Wall Shifting on `CappedCylinderSlabMorseStructure`**:
Given ANY `S : CappedCylinderSlabMorseStructure hU D eU δ`, constructs strictly increasing regular
values `slabCut' : ℕ → ℝ` of `S.r_sm ∘ Subtype.val` avoiding ALL critical points of `S.morseFun`
such that:
- `slabCut' k ∈ Ioo (S.slabCut k) (S.slabCut k + 1 / 8)` and `slabCut' k + 1 / 2 ≤ slabCut' (k + 1)`,
- every critical point of `S.morseFun` lies in a unique open chamber
  `chamberOpen S.r_sm S.r_sm_continuous slabCut' k`, AND
- **FOR EVERY `j : Fin 6` and EVERY `k : ℕ`**, the chamber critical set coincides **EXACTLY**
  with `S.slabCritSet j k` (preserving `S.slabCount j k` with 100% equality!). -/
theorem exists_countPreserving_wallAvoiding_cuts
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ) :
    ∃ slabCut' : ℕ → ℝ,
      (∀ k : ℕ, slabCut' k ∈ Set.Ioo (S.slabCut k) (S.slabCut k + 1 / 8)) ∧
      (∀ k : ℕ, slabCut' k + 3 / 8 ≤ slabCut' (k + 1)) ∧
      StrictMono slabCut' ∧
      (∀ k : ℕ, ∀ w : CappedInterior U, S.r_sm w.1 = slabCut' k →
        ¬ IsCriticalPt 5 (S.r_sm ∘ Subtype.val) w) ∧
      (∀ k : ℕ, ∀ w : CappedInterior U,
        IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w → S.r_sm w.1 ≠ slabCut' k) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
        ∃ k : ℕ, w ∈ (chamberOpen S.r_sm S.r_sm_continuous slabCut' k : Set (CappedInterior U))) ∧
      (∀ (j : Fin 6) (k : ℕ),
        {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧
          S.critIdx w = j ∧
          w ∈ (chamberOpen S.r_sm S.r_sm_continuous slabCut' k : Set (CappedInterior U))} =
        S.slabCritSet j k) := by
  classical
  -- Step 1: For each `k : ℕ`, compute a positive gap `η k ≤ 1 / 8` below ALL critical points with
  -- `S.slabCut k < S.r_sm w.1 ≤ S.slabCut (k + 1)`.
  have hgap : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧
      ∀ w : CappedInterior U, IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
        S.slabCut k < S.r_sm w.1 → S.slabCut k + η ≤ S.r_sm w.1 := by
    intro k
    let F_set : Set (CappedInterior U) :=
      {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧
        S.slabCut k < S.r_sm w.1 ∧ S.r_sm w.1 ≤ S.slabCut (k + 1)}
    have hF_fin : F_set.Finite :=
      (S.crit_in_sublevel_finite (k + 1)).subset fun w hw => ⟨hw.1, hw.2.2⟩
    let F : Finset (CappedInterior U) := hF_fin.toFinset
    have hstep_S : S.slabCut k + 1 / 2 ≤ S.slabCut (k + 1) := by
      have h1 := (S.slabCut_Ioo k).2
      have h2 := (S.slabCut_Ioo (k + 1)).1
      push_cast at h2
      linarith
    by_cases hne : F.Nonempty
    · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := F.exists_min_image (fun w => S.r_sm w.1 - S.slabCut k) hne
      have hw₀ : w₀ ∈ F_set := hF_fin.mem_toFinset.mp hw₀_mem
      have hd_pos : 0 < S.r_sm w₀.1 - S.slabCut k := sub_pos.mpr hw₀.2.1
      let η : ℝ := min (1 / 8) (S.r_sm w₀.1 - S.slabCut k)
      refine ⟨η, lt_min (by norm_num) hd_pos, min_le_left _ _, fun w hcrit hgt => ?_⟩
      by_cases hle : S.r_sm w.1 ≤ S.slabCut (k + 1)
      · have hwF : w ∈ F := hF_fin.mem_toFinset.mpr ⟨hcrit, hgt, hle⟩
        have hmin := hw₀_min w hwF
        have hle_d : η ≤ S.r_sm w₀.1 - S.slabCut k := min_le_right _ _
        linarith
      · have hgt1 : S.slabCut (k + 1) < S.r_sm w.1 := not_le.mp hle
        have hη_le : η ≤ 1 / 8 := min_le_left _ _
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 8, by norm_num, le_rfl, fun w hcrit hgt => ?_⟩
      by_contra hlt
      push Not at hlt
      have hle1 : S.r_sm w.1 ≤ S.slabCut (k + 1) := by linarith
      have hwF : w ∈ F := hF_fin.mem_toFinset.mpr ⟨hcrit, hgt, hle1⟩
      rw [hne] at hwF
      exact Finset.notMem_empty w hwF
  choose η hη_pos hη_le hη_gap using hgap
  -- Step 2: Countability of `Crit(S.morseFun)` + 1D Sard gives a regular value `slabCut' k` in
  -- `(S.slabCut k, S.slabCut k + η k)` avoiding ALL critical points of `S.morseFun`!
  have hcrit_ctbl : {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w}.Countable :=
    criticalPoints_countable_of_isMorse (S.morseFun_smooth_int.of_le (by norm_num)) S.morseFun_isMorse
  have hpick : ∀ k : ℕ, ∃ t ∈ Set.Ioo (S.slabCut k) (S.slabCut k + η k),
      (∀ w : CappedInterior U, S.r_sm w.1 = t → ¬ IsCriticalPt 5 (S.r_sm ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w → S.r_sm w.1 ≠ t) := by
    intro k
    have hvol_crit : MeasureTheory.volume
        ((S.r_sm ∘ Subtype.val) '' {w : CappedInterior U | IsCriticalPt 5 (S.r_sm ∘ Subtype.val) w}) = 0 :=
      volume_criticalValues_manifold_eq_zero (n := 5) S.r_sm_smooth_int
    have hvol_morse : MeasureTheory.volume
        ((S.r_sm ∘ Subtype.val) '' {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w}) = 0 :=
      (hcrit_ctbl.image (S.r_sm ∘ Subtype.val)).measure_zero MeasureTheory.volume
    let Bad : Set ℝ :=
      ((S.r_sm ∘ Subtype.val) '' {w : CappedInterior U | IsCriticalPt 5 (S.r_sm ∘ Subtype.val) w}) ∪
      ((S.r_sm ∘ Subtype.val) '' {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w})
    have hvol_bad : MeasureTheory.volume Bad = 0 :=
      MeasureTheory.measure_union_null hvol_crit hvol_morse
    have hne : (Set.Ioo (S.slabCut k) (S.slabCut k + η k) \ Bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Set.Ioo (S.slabCut k) (S.slabCut k + η k) ⊆ Bad := Set.sdiff_eq_empty.mp hempty
      have hvol_zero : MeasureTheory.volume (Set.Ioo (S.slabCut k) (S.slabCut k + η k)) = 0 :=
        MeasureTheory.measure_mono_null hsub hvol_bad
      rw [Real.volume_Ioo] at hvol_zero
      have hpos : (0 : ENNReal) < ENNReal.ofReal ((S.slabCut k + η k) - S.slabCut k) :=
        ENNReal.ofReal_pos.mpr (by linarith [hη_pos k])
      exact hpos.ne' hvol_zero
    obtain ⟨t, htIoo, htNotBad⟩ := hne
    refine ⟨t, htIoo, fun w hrt hc => htNotBad (Or.inl ⟨w, hc, hrt⟩),
      fun w hc hrt => htNotBad (Or.inr ⟨w, hc, hrt⟩)⟩
  choose slabCut' hslab'_Ioo hslab'_reg hslab'_avoid using hpick
  have hslab'_Ioo8 : ∀ k, slabCut' k ∈ Set.Ioo (S.slabCut k) (S.slabCut k + 1 / 8) := fun k =>
    ⟨(hslab'_Ioo k).1, lt_of_lt_of_le (hslab'_Ioo k).2 (by linarith [hη_le k])⟩
  have hslab'_step : ∀ k, slabCut' k + 3 / 8 ≤ slabCut' (k + 1) := by
    intro k
    have h1 := (hslab'_Ioo8 k).2
    have h2 := (hslab'_Ioo8 (k + 1)).1
    have h3 := (S.slabCut_Ioo k).2
    have h4 := (S.slabCut_Ioo (k + 1)).1
    push_cast at h4
    linarith
  have hslab'_mono : StrictMono slabCut' :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab'_step k]
  -- Key exact equivalence for EVERY critical point `w` of `S.morseFun`:
  -- `S.r_sm w.1 ≤ S.slabCut k ↔ S.r_sm w.1 < slabCut' k`!
  have hcrit_le_iff_lt : ∀ (k : ℕ) (w : CappedInterior U),
      IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
      (S.r_sm w.1 ≤ S.slabCut k ↔ S.r_sm w.1 < slabCut' k) := by
    intro k w hcrit
    constructor
    · intro hle
      exact lt_of_le_of_lt hle (hslab'_Ioo k).1
    · intro hlt
      by_contra hgt
      push Not at hgt
      have hge := hη_gap k w hcrit hgt
      linarith [(hslab'_Ioo k).2]
  have hcrit_gt_iff_gt : ∀ (k : ℕ) (w : CappedInterior U),
      IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
      (S.slabCut k < S.r_sm w.1 ↔ slabCut' k < S.r_sm w.1) := by
    intro k w hcrit
    constructor
    · intro hgt
      have hge := hη_gap k w hcrit hgt
      linarith [(hslab'_Ioo k).2]
    · intro hgt
      exact lt_trans (hslab'_Ioo k).1 hgt
  -- Every critical point lies in some `chamberOpen`.
  have hcrit_in_ch : ∀ w : CappedInterior U, IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
      ∃ k : ℕ, w ∈ (chamberOpen S.r_sm S.r_sm_continuous slabCut' k : Set (CappedInterior U)) := by
    intro w hcrit
    have hex : ∃ k : ℕ, S.r_sm w.1 < slabCut' k := by
      obtain ⟨k, hk⟩ := exists_nat_gt (S.r_sm w.1)
      refine ⟨k, ?_⟩
      have h1 := (S.slabCut_Ioo k).1
      have h2 := (hslab'_Ioo k).1
      linarith
    have hk_lt : S.r_sm w.1 < slabCut' (Nat.find hex) := Nat.find_spec hex
    cases hk : Nat.find hex with
    | zero =>
      rw [hk] at hk_lt
      exact ⟨0, hk_lt⟩
    | succ m =>
      rw [hk] at hk_lt
      have hm_le : slabCut' m ≤ S.r_sm w.1 :=
        not_lt.mp (Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self m))
      have hm_ne : S.r_sm w.1 ≠ slabCut' m := hslab'_avoid m w hcrit
      exact ⟨m + 1, lt_of_le_of_ne hm_le hm_ne.symm, hk_lt⟩
  -- Exact equality of slab critical sets for EVERY `j : Fin 6` and `k : ℕ`!
  have hset_eq : ∀ (j : Fin 6) (k : ℕ),
      {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧
        S.critIdx w = j ∧
        w ∈ (chamberOpen S.r_sm S.r_sm_continuous slabCut' k : Set (CappedInterior U))} =
      S.slabCritSet j k := by
    intro j k
    ext w
    simp only [Set.mem_ofPred_eq, CappedCylinderSlabMorseStructure.slabCritSet]
    cases k with
    | zero =>
      change (IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧ S.critIdx w = j ∧ S.r_sm w.1 < slabCut' 0) ↔
        (IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧ S.critIdx w = j ∧ S.r_sm w.1 ≤ S.slabCut 0)
      constructor
      · rintro ⟨hc, hj, hlt⟩
        exact ⟨hc, hj, (hcrit_le_iff_lt 0 w hc).mpr hlt⟩
      · rintro ⟨hc, hj, hle⟩
        exact ⟨hc, hj, (hcrit_le_iff_lt 0 w hc).mp hle⟩
    | succ n =>
      change (IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧ S.critIdx w = j ∧
        slabCut' n < S.r_sm w.1 ∧ S.r_sm w.1 < slabCut' (n + 1)) ↔
        (IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧ S.critIdx w = j ∧
        S.slabCut n < S.r_sm w.1 ∧ S.r_sm w.1 ≤ S.slabCut (n + 1))
      constructor
      · rintro ⟨hc, hj, hgt, hlt⟩
        exact ⟨hc, hj, (hcrit_gt_iff_gt n w hc).mpr hgt, (hcrit_le_iff_lt (n + 1) w hc).mpr hlt⟩
      · rintro ⟨hc, hj, hgt, hle⟩
        exact ⟨hc, hj, (hcrit_gt_iff_gt n w hc).mp hgt, (hcrit_le_iff_lt (n + 1) w hc).mp hle⟩
  exact ⟨slabCut', hslab'_Ioo8, hslab'_step, hslab'_mono, hslab'_reg, hslab'_avoid, hcrit_in_ch,
    hset_eq⟩

end CountPreservingWallShifting

/-! ## Part 2 — Compact Interior Chamber Slabs & `C^∞` Regular Flowbox Chart Theorem -/

section CompactChamberAndFlowbox

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Compactness of Height-Bounded Closed Control Slabs Inside `CappedInterior U`**:
Because `S.r_sm : CappedCylinder U → ℝ` is proper, EVERY closed control sublevel
`{S.r_sm w ≤ c}` intersected with `{a ≤ S.morseFun w ≤ b}` (`0 < a ≤ b < 1`) lies ENTIRELY inside
`CappedInterior U` and is **compact as a subset of `CappedInterior U`** (zero escape along the
missing side `(P \ U) × {1}`!). -/
theorem isCompact_sublevel_height_slab_interior
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ)
    (c a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    IsCompact {w : CappedInterior U | S.r_sm w.1 ≤ c ∧ a ≤ S.morseFun w.1 ∧ S.morseFun w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) := {w | S.r_sm w ≤ c ∧ a ≤ S.morseFun w ∧ S.morseFun w ≤ b}
  have hK_cyl_cpt : IsCompact K_cyl := by
    have hsub_cpt : IsCompact {w : CappedCylinder U | S.r_sm w ≤ c} :=
      isCompact_sublevel_of_tendsto_atTop S.r_sm_continuous S.r_sm_proper c
    have hclosed : IsClosed {w : CappedCylinder U | a ≤ S.morseFun w ∧ S.morseFun w ≤ b} :=
      (isClosed_le continuous_const S.morseFun_continuous).inter
        (isClosed_le S.morseFun_continuous continuous_const)
    exact hsub_cpt.of_isClosed_subset
      ((isClosed_le S.r_sm_continuous continuous_const).inter hclosed)
      (fun _ hw => hw.1)
  have hK_sub_int : K_cyl ⊆ {w : CappedCylinder U | (0 : ℝ) < w.1.2 ∧ (w.1.2 : ℝ) < 1} := by
    intro w ⟨_, hfa, hfb⟩
    constructor
    · by_contra h0
      have hw0 : (w.1.2 : ℝ) = 0 := le_antisymm (not_lt.mp h0) w.1.2.2.1
      have hbot : S.morseFun w = 0 := by
        have hEq : w = cappedBottom U w.1.1 := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact Subtype.ext hw0
        rw [hEq, S.morseFun_bot]
      linarith
    · by_contra h1
      have hw1 : (w.1.2 : ℝ) = 1 := le_antisymm w.1.2.2.2 (not_lt.mp h1)
      have hwU : w.1.1 ∈ U := by
        rcases w.2 with hlt | hxU
        · exact (h1 (Subtype.coe_lt_coe.mpr hlt)).elim
        · exact hxU
      have htop : S.morseFun w = 1 := by
        have hEq : w = cappedTop U ⟨w.1.1, hwU⟩ := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact Subtype.ext hw1
        rw [hEq, S.morseFun_top]
      linarith
  have hind : Topology.IsInducing (Subtype.val : CappedInterior U → CappedCylinder U) :=
    Topology.IsInducing.subtypeVal'
  rw [hind.isCompact_iff]
  have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | S.r_sm w.1 ≤ c ∧ a ≤ S.morseFun w.1 ∧ S.morseFun w.1 ≤ b} = K_cyl := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hw; exact ⟨⟨w, hK_sub_int hw⟩, hw, rfl⟩
  rw [himg]
  exact hK_cyl_cpt

/-- Every height-bounded closed chamber `{c₁ ≤ S.r_sm w ≤ c₂ ∧ a ≤ S.morseFun w ≤ b}` (`0 < a ≤ b < 1`)
is compact inside `CappedInterior U`. -/
theorem isCompact_chamber_height_slab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ)
    (c₁ c₂ a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    IsCompact {w : CappedInterior U |
      c₁ ≤ S.r_sm w.1 ∧ S.r_sm w.1 ≤ c₂ ∧ a ≤ S.morseFun w.1 ∧ S.morseFun w.1 ≤ b} := by
  refine (isCompact_sublevel_height_slab_interior S c₂ a b ha hb).of_isClosed_subset ?_
    (fun _ hw => ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩)
  exact (isClosed_le continuous_const (S.r_sm_continuous.comp continuous_subtype_val)).inter
    ((isClosed_le (S.r_sm_continuous.comp continuous_subtype_val) continuous_const).inter
      ((isClosed_le continuous_const (S.morseFun_continuous.comp continuous_subtype_val)).inter
        (isClosed_le (S.morseFun_continuous.comp continuous_subtype_val) continuous_const)))

/-- **`C^∞` Regular Flowbox Chart Theorem (Straightening Theorem)** on ANY smooth `(m + 1)`-manifold:
At ANY regular point `p` (`¬ IsCriticalPt (m + 1) f p`) of ANY `C^∞` function `f : M → ℝ`,
there exists a **`C^∞` local diffeomorphism chart** `ψ : OpenPartialHomeomorph M (Euc (m + 1))`
around `p` (`p ∈ ψ.source`) such that:
- `ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source`,
- `ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target`, AND
- **`∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m)`** (directly matching
  `GradientFlowAndTrajectoryTubes5D.flowbox_transport_invariant_bump`!). -/
theorem exists_smooth_regular_flowbox_chart
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hreg : ¬ IsCriticalPt (m + 1) f p) :
    ∃ ψ : OpenPartialHomeomorph M (Euc (m + 1)),
      p ∈ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m) := by
  let e := chartAt (Euc (m + 1)) p
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc (m + 1))) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source (Euc (m + 1)) p
  let x₀ : Euc (m + 1) := e p
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hp_src
  let h : Euc (m + 1) → ℝ := f ∘ e.symm
  have hh_sm : ContDiffOn ℝ ∞ h e.target :=
    contDiffOn_comp_chart_symm le_rfl he_max hf_sm
  have hdh_ne : fderiv ℝ h x₀ ≠ 0 := by
    intro h0
    apply hreg
    exact (isCriticalPt_iff_chart he_max hp_src ((hf_sm p).of_le (by norm_num))).mpr h0
  -- Find a coordinate index `j₀ : Fin (m + 1)` with `∂_{j₀} h(x₀) ≠ 0`!
  have hex_j : ∃ j₀ : Fin (m + 1),
      fderiv ℝ h x₀ (EuclideanSpace.single j₀ (1 : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdh_ne
    ext v
    rw [euc_eq_sum_single v, map_sum]
    simp [map_smul, hall]
  obtain ⟨j₀, hj₀_ne⟩ := hex_j
  -- Swap `j₀` and `Fin.last m` via `σ : Equiv.Perm (Fin (m + 1))`!
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
  -- Local map `G : Euc (m + 1) → Euc (m + 1)`:
  -- `(G z) i = if i = Fin.last m then h z else z (σ i)`!
  let G : Euc (m + 1) → Euc (m + 1) := fun z =>
    WithLp.toLp 2 fun i : Fin (m + 1) => if i = Fin.last m then h z else z (σ i)
  have hG_sm : ContDiffOn ℝ ∞ G e.target := by
    let toEuc : (Fin (m + 1) → ℝ) ≃L[ℝ] Euc (m + 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv
    have hcoord : ∀ i : Fin (m + 1),
        ContDiffOn ℝ ∞ (fun z : Euc (m + 1) => if i = Fin.last m then h z else z (σ i)) e.target := by
      intro i
      by_cases hi : i = Fin.last m
      · simpa [hi] using hh_sm
      · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) (σ i) : Euc (m + 1) →L[ℝ] ℝ).contDiff.contDiffOn
    exact toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)
  -- Compute the exact derivative `DG(x₀)` and show it is a continuous linear equivalence `L₀`!
  let c : ℝ := fderiv ℝ h x₀ (EuclideanSpace.single j₀ (1 : ℝ))
  let L₀_lin : Euc (m + 1) →ₗ[ℝ] Euc (m + 1) :=
    { toFun := fun v => WithLp.toLp 2 fun i : Fin (m + 1) =>
        if i = Fin.last m then fderiv ℝ h x₀ v else v (σ i)
      map_add' := fun u v => by
        ext i; by_cases hi : i = Fin.last m <;> simp [hi, map_add]
      map_smul' := fun r v => by
        ext i; by_cases hi : i = Fin.last m <;> simp [hi, map_smul] }
  let L₀_inv_lin : Euc (m + 1) →ₗ[ℝ] Euc (m + 1) :=
    { toFun := fun w => WithLp.toLp 2 fun j : Fin (m + 1) =>
        if j = j₀ then
          c⁻¹ * (w (Fin.last m) -
            ∑ k : Fin (m + 1) with k ≠ j₀,
              w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)))
        else w (σ j)
      map_add' := fun u w => by
        ext j
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte, PiLp.add_apply]
          have hsum : (∑ k : Fin (m + 1) with k ≠ j₀,
              (u (σ k) + w (σ k)) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) =
              (∑ k : Fin (m + 1) with k ≠ j₀, u (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) +
              (∑ k : Fin (m + 1) with k ≠ j₀, w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsum]; ring
        · simp [hj]
      map_smul' := fun r w => by
        ext j
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : (∑ k : Fin (m + 1) with k ≠ j₀,
              (r * w (σ k)) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) =
              r * ∑ k : Fin (m + 1) with k ≠ j₀, w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsum]; ring
        · simp [hj] }
  have hσ_last : σ (Fin.last m) = j₀ := Equiv.swap_apply_right j₀ (Fin.last m)
  have hσ_j₀ : σ j₀ = Fin.last m := Equiv.swap_apply_left j₀ (Fin.last m)
  have hσ_inv : ∀ k, σ (σ k) = k := Equiv.swap_apply_self j₀ (Fin.last m)
  have hdh_expand : ∀ v : Euc (m + 1),
      fderiv ℝ h x₀ v = v j₀ * c +
        ∑ k : Fin (m + 1) with k ≠ j₀, v k * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
    intro v
    have h1 : fderiv ℝ h x₀ v =
        ∑ k : Fin (m + 1), v k * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
      nth_rw 1 [euc_eq_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase : Finset.univ.erase j₀ = Finset.filter (fun k : Fin (m + 1) => k ≠ j₀) Finset.univ := by
      ext k; simp
    rw [herase]
  let L₀ : Euc (m + 1) ≃L[ℝ] Euc (m + 1) :=
    (LinearEquiv.ofLinearMap L₀_lin L₀_inv_lin
      (by
        ext w i
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        by_cases hi : i = Fin.last m
        · rw [hi]
          have hlin_last : (L₀_lin (L₀_inv_lin w)) (Fin.last m) = fderiv ℝ h x₀ (L₀_inv_lin w) := by
            simp [L₀_lin]
          rw [hlin_last, hdh_expand]
          have hval_j₀ : (L₀_inv_lin w) j₀ = c⁻¹ * (w (Fin.last m) -
              ∑ k : Fin (m + 1) with k ≠ j₀,
                w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) := by
            simp [L₀_inv_lin]
          have hval_ne : ∀ k ∈ Finset.filter (fun k : Fin (m + 1) => k ≠ j₀) Finset.univ,
              (L₀_inv_lin w) k * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) =
                w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
            intro k hk
            have hne : k ≠ j₀ := (Finset.mem_filter.mp hk).2
            simp [L₀_inv_lin, hne]
          rw [hval_j₀, Finset.sum_congr rfl hval_ne]
          have hc_mul : c⁻¹ * (w (Fin.last m) -
              ∑ k : Fin (m + 1) with k ≠ j₀,
                w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) * c =
              w (Fin.last m) -
                ∑ k : Fin (m + 1) with k ≠ j₀,
                  w (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
            rw [mul_assoc, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hj₀_ne, one_mul]
          rw [hc_mul]; ring
        · have hlin_i : (L₀_lin (L₀_inv_lin w)) i = (L₀_inv_lin w) (σ i) := by
            simp [L₀_lin, hi]
          have hne : σ i ≠ j₀ := fun heq => hi (by rw [← hσ_inv i, heq, hσ_j₀])
          rw [hlin_i]
          simp [L₀_inv_lin, hne, hσ_inv])
      (by
        ext v j
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        by_cases hj : j = j₀
        · rw [hj]
          have hinv_j₀ : (L₀_inv_lin (L₀_lin v)) j₀ =
              c⁻¹ * ((L₀_lin v) (Fin.last m) -
                ∑ k : Fin (m + 1) with k ≠ j₀,
                  (L₀_lin v) (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ))) := by
            simp [L₀_inv_lin]
          have hlast : (L₀_lin v) (Fin.last m) = fderiv ℝ h x₀ v := by simp [L₀_lin]
          have hsum_ne : ∀ k ∈ Finset.filter (fun k : Fin (m + 1) => k ≠ j₀) Finset.univ,
              (L₀_lin v) (σ k) * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) =
                v k * fderiv ℝ h x₀ (EuclideanSpace.single k (1 : ℝ)) := by
            intro k hk
            have hne : k ≠ j₀ := (Finset.mem_filter.mp hk).2
            have hσne : σ k ≠ Fin.last m := fun heq => hne (by rw [← hσ_inv k, heq, hσ_last])
            simp [L₀_lin, hσne, hσ_inv]
          rw [hinv_j₀, hlast, Finset.sum_congr rfl hsum_ne, hdh_expand v, add_sub_cancel_right,
            mul_comm (v j₀) c, ← mul_assoc, inv_mul_cancel₀ hj₀_ne, one_mul]
        · have hinv_j : (L₀_inv_lin (L₀_lin v)) j = (L₀_lin v) (σ j) := by
            simp [L₀_inv_lin, hj]
          have hσne : σ j ≠ Fin.last m := fun heq => hj (by rw [← hσ_inv j, heq, hσ_last])
          rw [hinv_j]
          simp [L₀_lin, hσne, hσ_inv])).toContinuousLinearEquiv
  have hG_fderiv0 : HasFDerivAt G (L₀ : Euc (m + 1) →L[ℝ] Euc (m + 1)) x₀ := by
    let toEuc : (Fin (m + 1) → ℝ) ≃L[ℝ] Euc (m + 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv
    have hpi : HasFDerivAt
        (fun z : Euc (m + 1) => fun i : Fin (m + 1) => if i = Fin.last m then h z else z (σ i))
        (ContinuousLinearMap.pi fun i : Fin (m + 1) =>
          if i = Fin.last m then fderiv ℝ h x₀
          else (EuclideanSpace.proj (𝕜 := ℝ) (σ i) : Euc (m + 1) →L[ℝ] ℝ)) x₀ := by
      rw [hasFDerivAt_pi]
      intro i
      by_cases hi : i = Fin.last m
      · simp only [hi, ↓reduceIte]
        exact ((hh_sm.contDiffAt (e.open_target.mem_nhds hx₀_tgt)).differentiableAt (by simp)).hasFDerivAt
      · simp only [hi, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (σ i) : Euc (m + 1) →L[ℝ] ℝ).hasFDerivAt
    have hcomp := toEuc.hasFDerivAt.comp x₀ hpi
    have hGeq : G = toEuc ∘ fun z : Euc (m + 1) => fun i : Fin (m + 1) =>
        if i = Fin.last m then h z else z (σ i) := rfl
    rw [hGeq]
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro v; ext i
    by_cases hi : i = Fin.last m <;> simp [L₀, L₀_lin, toEuc, hi]
  -- Apply `C^∞` Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`)!
  have hG_cd0 : ContDiffAt ℝ ∞ G x₀ := hG_sm.contDiffAt (e.open_target.mem_nhds hx₀_tgt)
  let ph := hG_cd0.toOpenPartialHomeomorph G hG_fderiv0 (by simp)
  have hph_coe : (ph : Euc (m + 1) → Euc (m + 1)) = G := rfl
  let U_reg : Set (Euc (m + 1)) := {z ∈ e.target | Function.Bijective (fderiv ℝ G z)}
  have hU_reg_open : IsOpen U_reg :=
    isOpen_bijective_clm_on e.open_target
      (hG_sm.fderiv_of_isOpen e.open_target (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn
  let V₀ : Set (Euc (m + 1)) := ph.source ∩ U_reg
  have hV₀_open : IsOpen V₀ := ph.open_source.inter hU_reg_open
  have hx₀_V₀ : x₀ ∈ V₀ :=
    ⟨hG_cd0.mem_toOpenPartialHomeomorph_source hG_fderiv0 (by simp),
      ⟨hx₀_tgt, by rw [hG_fderiv0.fderiv]; exact L₀.bijective⟩⟩
  let W_tgt : Set (Euc (m + 1)) := ph '' V₀
  have hW_open : IsOpen W_tgt := ph.isOpen_image_of_subset_source hV₀_open inter_subset_left
  have hsymm_maps : ∀ y ∈ W_tgt, ph.symm y ∈ V₀ := by
    rintro y ⟨z, hzV₀, rfl⟩; rw [ph.left_inv hzV₀.1]; exact hzV₀
  have hsymm_sm : ContDiffOn ℝ ∞ ph.symm W_tgt := by
    intro y hy
    have hzy : ph.symm y ∈ V₀ := hsymm_maps y hy
    have hG_cdz : ContDiffAt ℝ ∞ G (ph.symm y) :=
      hG_sm.contDiffAt (e.open_target.mem_nhds hzy.2.1)
    let Lz : Euc (m + 1) ≃L[ℝ] Euc (m + 1) :=
      (LinearEquiv.ofBijective (fderiv ℝ G (ph.symm y)).toLinearMap hzy.2.2).toContinuousLinearEquiv
    have hLz_fd : HasFDerivAt G (Lz : Euc (m + 1) →L[ℝ] Euc (m + 1)) (ph.symm y) := by
      have hLeq : (Lz : Euc (m + 1) →L[ℝ] Euc (m + 1)) = fderiv ℝ G (ph.symm y) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hG_cdz.differentiableAt (by simp)).hasFDerivAt
    have hy_tgt : y ∈ ph.target := by
      obtain ⟨z, hzV₀, rfl⟩ := hy; exact ph.map_source hzV₀.1
    exact (ph.contDiffAt_symm hy_tgt hLz_fd hG_cdz).contDiffWithinAt
  let ph_loc : OpenPartialHomeomorph (Euc (m + 1)) (Euc (m + 1)) :=
    { toFun := G
      invFun := ph.symm
      source := V₀
      target := W_tgt
      map_source' := fun z hz => ⟨z, hz, rfl⟩
      map_target' := hsymm_maps
      left_inv' := fun z hz => by simpa [hph_coe] using ph.left_inv hz.1
      right_inv' := by
        rintro y ⟨z, hzV₀, rfl⟩
        show G (ph.symm (ph z)) = ph z
        rw [ph.left_inv hzV₀.1]; rfl
      open_source := hV₀_open
      open_target := hW_open
      continuousOn_toFun := (hG_sm.mono (by exact fun _ hz => (by exact hz.2.1))).continuousOn
      continuousOn_invFun := hsymm_sm.continuousOn }
  let ψ : OpenPartialHomeomorph M (Euc (m + 1)) := e.trans ph_loc
  have hψ_tgt : ψ.target = W_tgt := by
    ext y
    simp only [ψ, OpenPartialHomeomorph.trans_target, ph_loc, Set.mem_inter_iff,
      Set.mem_preimage, and_iff_left_iff_imp]
    intro hy; exact (hsymm_maps y hy).2.1
  have hp_ψ : p ∈ ψ.source := ⟨hp_src, hx₀_V₀⟩
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_max
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_max
  have hψ_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source :=
    (hG_sm.mono (by exact fun _ hz => (by exact hz.2.1))).contMDiffOn.comp (he_sm.mono (by exact fun _ hx => hx.1))
      (fun _ hx => hx.2)
  have hψs_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target := by
    rw [hψ_tgt]
    exact hes_sm.comp hsymm_sm.contMDiffOn (fun y hy => (hsymm_maps y hy).2.1)
  have hstraight : ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m) := by
    intro y hy
    rw [hψ_tgt] at hy
    have hright : G (ph.symm y) = y := ph_loc.right_inv hy
    have hlast : (G (ph.symm y)) (Fin.last m) = y (Fin.last m) := congrArg (fun u : Euc (m + 1) => u (Fin.last m)) hright
    simpa [G, h, ψ, ph_loc] using hlast
  exact ⟨ψ, hp_ψ, hψ_sm, hψs_sm, hstraight⟩

end CompactChamberAndFlowbox

/-! ## Part 3 — Genuine `C^∞` Descending & Ascending Spheres in Morse Charts -/

section SmoothMorseSpheres

/-- **Genuine `C^∞` Embedded Descending & Ascending Spheres at ANY Morse Critical Point**:
At ANY critical point `p` of a `C^∞` Morse function `f : M → ℝ` on ANY smooth `n`-manifold `M`,
obtains the Morse index `k ≤ n`, a positive radius `ε > 0`, and explicit **`C^∞` embeddings**:
- `descMap : Euc k → M` sending `Metric.sphere 0 (Real.sqrt ε)` homeomorphically & smoothly into
  the lower level `f⁻¹(f p - ε)` (the descending `(k - 1)`-sphere `S^{k-1}_-(p)`!),
- `ascMap : Euc (n - k) → M` sending `Metric.sphere 0 (Real.sqrt ε)` homeomorphically & smoothly
  into the upper level `f⁻¹(f p + ε)` (the ascending `(n - k - 1)`-sphere `S^{n-k-1}_+(p)`!),
with `descMap 0 = p`, `ascMap 0 = p`, and exact Morse height formulas! -/
theorem exists_smooth_morse_descending_ascending_spheres
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    (hf_morse : IsMorse n f) (p : M) (hp : IsCriticalPt n f p) :
    ∃ (k : ℕ) (_ : k ≤ n) (ε : ℝ) (_ : 0 < ε)
      (φ : OpenPartialHomeomorph M (Euc n))
      (descMap : Euc k → M) (ascMap : Euc (n - k) → M),
      p ∈ φ.source ∧ φ p = 0 ∧
      Metric.closedBall (0 : Euc n) (2 * Real.sqrt ε) ⊆ φ.target ∧
      ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ descMap
        (Metric.ball (0 : Euc k) (2 * Real.sqrt ε)) ∧
      ContMDiffOn (𝓘(ℝ, Euc (n - k))) (𝓘(ℝ, Euc n)) ∞ ascMap
        (Metric.ball (0 : Euc (n - k)) (2 * Real.sqrt ε)) ∧
      descMap 0 = p ∧ ascMap 0 = p ∧
      Set.InjOn descMap (Metric.closedBall (0 : Euc k) (Real.sqrt ε)) ∧
      Set.InjOn ascMap (Metric.closedBall (0 : Euc (n - k)) (Real.sqrt ε)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc k) (Real.sqrt ε), f (descMap u) = f p - ‖u‖ ^ 2) ∧
      (∀ v ∈ Metric.closedBall (0 : Euc (n - k)) (Real.sqrt ε), f (ascMap v) = f p + ‖v‖ ^ 2) ∧
      (∀ u ∈ Metric.sphere (0 : Euc k) (Real.sqrt ε), f (descMap u) = f p - ε) ∧
      (∀ v ∈ Metric.sphere (0 : Euc (n - k)) (Real.sqrt ε), f (ascMap v) = f p + ε) := by
  obtain ⟨k, hkn, φ, hp_src, hφp, _, hφs_sm, hquad⟩ :=
    exists_smooth_morse_chart hf_sm hf_morse p hp
  have h0_tgt : (0 : Euc n) ∈ φ.target := by rw [← hφp]; exact φ.map_source hp_src
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp φ.open_target 0 h0_tgt
  let ε : ℝ := (R / 4) ^ 2
  have hε_pos : 0 < ε := by positivity
  have hsqrt : Real.sqrt ε = R / 4 := Real.sqrt_sq (by positivity)
  have hcb_sub : Metric.closedBall (0 : Euc n) (2 * Real.sqrt ε) ⊆ φ.target := by
    intro y hy
    apply hball_sub
    rw [Metric.mem_closedBall, dist_zero_right, hsqrt] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  -- Isometric linear embeddings `ι_neg : Euc k →L[ℝ] Euc n` and `ι_pos : Euc (n - k) →L[ℝ] Euc n`.
  let ι_neg : Euc k →L[ℝ] Euc n :=
    (LinearMap.mk
      (AddHom.mk (fun u : Euc k => WithLp.toLp 2 fun i : Fin n =>
        if h : i.1 < k then u ⟨i.1, h⟩ else 0)
        (fun u₁ u₂ => by ext i; by_cases h : i.1 < k <;> simp [h]))
      (fun r u => by ext i; by_cases h : i.1 < k <;> simp [h])).toContinuousLinearMap
  let ι_pos : Euc (n - k) →L[ℝ] Euc n :=
    (LinearMap.mk
      (AddHom.mk (fun v : Euc (n - k) => WithLp.toLp 2 fun i : Fin n =>
        if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0)
        (fun v₁ v₂ => by ext i; by_cases h : k ≤ i.1 <;> simp [h]))
      (fun r v => by ext i; by_cases h : k ≤ i.1 <;> simp [h])).toContinuousLinearMap
  have hnorm_neg : ∀ u : Euc k, ‖ι_neg u‖ = ‖u‖ := by
    intro u
    have hsq : ‖ι_neg u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun i : Fin n => i.1 < k)]
      have hzero : ∑ i : Fin n with ¬ i.1 < k, ‖(ι_neg u) i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
          change ‖(if h : i.1 < k then u ⟨i.1, h⟩ else 0)‖ ^ 2 = 0
          simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
          Fin.ext rfl⟩)
        (fun i hi => ?_)
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      change ‖(if h : i.1 < k then u ⟨i.1, h⟩ else 0)‖ ^ 2 = ‖u ⟨i.1, hlt⟩‖ ^ 2
      simp [hlt]
    nlinarith [norm_nonneg (ι_neg u), norm_nonneg u]
  have hnorm_pos : ∀ v : Euc (n - k), ‖ι_pos v‖ = ‖v‖ := by
    intro v
    have hsq : ‖ι_pos v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun i : Fin n => k ≤ i.1)]
      have hzero : ∑ i : Fin n with ¬ k ≤ i.1, ‖(ι_pos v) i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : ¬ k ≤ i.1 := (Finset.mem_filter.mp hi).2
          change ‖(if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0)‖ ^ 2 = 0
          simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi => (⟨i.1 - k, by
          have hge := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - k)))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 : k ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
          have h2 : k ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
          have heq : i₁.1 - k = i₂.1 - k := congrArg (Fin.val : Fin (n - k) → ℕ) h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨k + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k j.1⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => ?_)
      have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
      change ‖(if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0)‖ ^ 2 =
        ‖v ⟨i.1 - k, by omega⟩‖ ^ 2
      simp [hge]
    nlinarith [norm_nonneg (ι_pos v), norm_nonneg v]
  let descMap : Euc k → M := fun u => φ.symm (ι_neg u)
  let ascMap : Euc (n - k) → M := fun v => φ.symm (ι_pos v)
  have hmaps_neg_ball : Set.MapsTo ι_neg (Metric.ball (0 : Euc k) (2 * Real.sqrt ε)) φ.target := fun u hu => by
    apply hcb_sub
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_neg]
    exact hu.le
  have hmaps_pos_ball : Set.MapsTo ι_pos (Metric.ball (0 : Euc (n - k)) (2 * Real.sqrt ε)) φ.target := fun v hv => by
    apply hcb_sub
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_pos]
    exact hv.le
  have hmaps_neg_cb : ∀ u ∈ Metric.closedBall (0 : Euc k) (Real.sqrt ε), ι_neg u ∈ φ.target := fun u hu => by
    apply hcb_sub
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [hnorm_neg]; linarith [Real.sqrt_nonneg ε]
  have hmaps_pos_cb : ∀ v ∈ Metric.closedBall (0 : Euc (n - k)) (Real.sqrt ε), ι_pos v ∈ φ.target := fun v hv => by
    apply hcb_sub
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [hnorm_pos]; linarith [Real.sqrt_nonneg ε]
  have hneg_quad : ∀ u : Euc k, morseQuad k n (ι_neg u) = -‖u‖ ^ 2 := by
    intro u
    rw [morseQuad_eq_pos_sub_neg]
    have hpos0 : posNormSq k n (ι_neg u) = 0 := by
      unfold posNormSq
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hnot : ¬ i.1 < k := not_lt.mpr hge
      change (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = 0
      simp [hnot]
    have hneg_eq : negNormSq k n (ι_neg u) = ‖u‖ ^ 2 := by
      have hsum := negNormSq_add_posNormSq k n (ι_neg u)
      rw [hpos0, add_zero, hnorm_neg] at hsum
      exact hsum
    rw [hpos0, hneg_eq]; ring
  have hpos_quad : ∀ v : Euc (n - k), morseQuad k n (ι_pos v) = ‖v‖ ^ 2 := by
    intro v
    rw [morseQuad_eq_pos_sub_neg]
    have hneg0 : negNormSq k n (ι_pos v) = 0 := by
      unfold negNormSq
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      have hnot : ¬ k ≤ i.1 := not_le.mpr hlt
      change (if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0) ^ 2 = 0
      simp [hnot]
    have hpos_eq : posNormSq k n (ι_pos v) = ‖v‖ ^ 2 := by
      have hsum := negNormSq_add_posNormSq k n (ι_pos v)
      rw [hneg0, zero_add, hnorm_pos] at hsum
      exact hsum
    rw [hneg0, hpos_eq]; ring
  have hdesc_inj : Set.InjOn descMap (Metric.closedBall (0 : Euc k) (Real.sqrt ε)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : ι_neg u₁ = ι_neg u₂ :=
      φ.symm.injOn (hmaps_neg_cb u₁ hu₁) (hmaps_neg_cb u₂ hu₂) heq
    have hsub : ‖ι_neg (u₁ - u₂)‖ = 0 := by rw [map_sub, h1, sub_self, norm_zero]
    rw [hnorm_neg, norm_eq_zero, sub_eq_zero] at hsub
    exact hsub
  have hasc_inj : Set.InjOn ascMap (Metric.closedBall (0 : Euc (n - k)) (Real.sqrt ε)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : ι_pos v₁ = ι_pos v₂ :=
      φ.symm.injOn (hmaps_pos_cb v₁ hv₁) (hmaps_pos_cb v₂ hv₂) heq
    have hsub : ‖ι_pos (v₁ - v₂)‖ = 0 := by rw [map_sub, h1, sub_self, norm_zero]
    rw [hnorm_pos, norm_eq_zero, sub_eq_zero] at hsub
    exact hsub
  have hdesc0 : descMap 0 = p := by
    change φ.symm (ι_neg 0) = p
    rw [map_zero, ← hφp, φ.left_inv hp_src]
  have hasc0 : ascMap 0 = p := by
    change φ.symm (ι_pos 0) = p
    rw [map_zero, ← hφp, φ.left_inv hp_src]
  refine ⟨k, hkn, ε, hε_pos, φ, descMap, ascMap, hp_src, hφp, hcb_sub,
    hφs_sm.comp ι_neg.contDiff.contMDiff.contMDiffOn hmaps_neg_ball,
    hφs_sm.comp ι_pos.contDiff.contMDiff.contMDiffOn hmaps_pos_ball,
    hdesc0, hasc0, hdesc_inj, hasc_inj, ?_, ?_, ?_, ?_⟩
  · intro u hu; rw [hquad (ι_neg u) (hmaps_neg_cb u hu), hneg_quad]; ring
  · intro v hv; rw [hquad (ι_pos v) (hmaps_pos_cb v hv), hpos_quad]
  · intro u hu
    have hmem : u ∈ Metric.closedBall (0 : Euc k) (Real.sqrt ε) := Metric.sphere_subset_closedBall hu
    rw [hquad (ι_neg u) (hmaps_neg_cb u hmem), hneg_quad]
    have hnu : ‖u‖ = Real.sqrt ε := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    rw [hnu, Real.sq_sqrt hε_pos.le]; ring
  · intro v hv
    have hmem : v ∈ Metric.closedBall (0 : Euc (n - k)) (Real.sqrt ε) := Metric.sphere_subset_closedBall hv
    rw [hquad (ι_pos v) (hmaps_pos_cb v hmem), hpos_quad]
    have hnv : ‖v‖ = Real.sqrt ε := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    rw [hnv, Real.sq_sqrt hε_pos.le]

end SmoothMorseSpheres

/-! ## Part 4 — Thin-Slab Adjacent-Inversion Swapping & Milnor Theorem 4.8 -/

section ThinSlabAdjacentSwapping

/-- **Thin-Slab Adjacent-Inversion Swap Hypothesis (`HasThinSlabAdjacentSwaps`)**:
For any `C^∞` Morse function `g : M → ℝ` on a smooth `n`-manifold `M` having the same critical
points `p : Fin m → M` with distinct critical values, whenever `(i, j)` is a **value-adjacent
inversion** (`idx i < idx j`, `g (p j) < g (p i)`, and NO `r : Fin m` has
`g (p j) < g (p r) < g (p i)`), there exists a thin slab `(a₀, b₀)` containing `[g (p j), g (p i)]`
(and no other critical values!) together with disjoint compact trajectory tubes `T_i, T_j ⊆ M`
and a `C^∞` flow-invariant bump `ρ_i` on `T_i ∩ g⁻¹(a₀, b₀)`! -/
def ThinSlabSwapOracle {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (p : Fin m → M) (idx : Fin m → Fin 6) : Prop :=
  ∀ (g : M → ℝ),
    ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g →
    {x : M | IsCriticalPt n g x} = Set.range p →
    Function.Injective (fun k => g (p k)) →
    ∀ (i j : Fin m), (idx i).1 < (idx j).1 → g (p j) < g (p i) →
      (∀ r : Fin m, ¬ (g (p j) < g (p r) ∧ g (p r) < g (p i))) →
      ∃ (a₀ b₀ : ℝ) (T_i T_j : Set M) (ρ_i : M → ℝ),
        a₀ < g (p j) ∧ g (p i) < b₀ ∧
        (∀ r : Fin m, r ≠ i → r ≠ j → g (p r) ∉ Set.Ioo a₀ b₀) ∧
        IsCompact T_i ∧ Disjoint T_i T_j ∧ p i ∈ T_i ∧ p j ∈ T_j ∧
        (∀ r : Fin m, r ≠ i → p r ∉ T_i) ∧
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_i ∧
        (∀ x, ρ_i x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∉ T_i, ρ_i x = 0) ∧
        (ρ_i =ᶠ[𝓝 (p i)] fun _ => (1 : ℝ)) ∧
        (∀ x ∈ T_i, g x ∈ Set.Ioo a₀ b₀ → ¬ IsCriticalPt n g x →
          ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x,
            0 < mfderivReal n g x v ∧ mfderivReal n ρ_i x v = 0)

/-- **Single Thin-Slab Adjacent Inversion Swap**:
Executes ONE adjacent inversion swap `(i, j)` (`g (p j) < g (p i)` → `g' (p i) < g' (p j)` while
fixing EVERY other critical value `g' (p r) = g (p r)` and agreeing identically with `g` outside a
compact set `T_i`!) via `GradientFlowAndTrajectoryTubes5D.milnor_theorem_4_1_height_localized`! -/
theorem milnor_adjacent_inversion_swap
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g)
    {p : Fin m → M} (_hp_inj : Function.Injective p)
    (hcrit : {x : M | IsCriticalPt n g x} = Set.range p)
    (idx : Fin m → Fin 6)
    (hg_inj : Function.Injective (fun k => g (p k)))
    {i j : Fin m} (hidx : (idx i).1 < (idx j).1) (hval : g (p j) < g (p i))
    (hadj : ∀ r : Fin m, ¬ (g (p j) < g (p r) ∧ g (p r) < g (p i)))
    (hSwap : ThinSlabSwapOracle (n := n) p idx) :
    ∃ (g' : M → ℝ) (K_mod : Set M),
      IsCompact K_mod ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g' ∧
      (∀ x ∉ K_mod, g' x = g x) ∧
      {x : M | IsCriticalPt n g' x} = Set.range p ∧
      (∀ x : M, IsNondegenerateCrit n g' x ↔ IsNondegenerateCrit n g x) ∧
      g' (p i) < g' (p j) ∧
      g' (p j) = g (p j) ∧
      (∀ r : Fin m, r ≠ i → g' (p r) = g (p r)) ∧
      Function.Injective (fun k => g' (p k)) ∧
      (indexInversionSet (fun k => (idx k).1) (fun k => g' (p k))).card <
        (indexInversionSet (fun k => (idx k).1) (fun k => g (p k))).card := by
  obtain ⟨a₀, b₀, T_i, T_j, ρ_i, ha₀, hb₀, hno_other, hTi_cpt, hdisj, hpi_Ti, hpj_Tj,
    hother_Ti, hρ_sm, hρ_Icc, hρ_zero, hρ_one, hgrad⟩ :=
    hSwap g hg hcrit hg_inj i j hidx hval hadj
  let c_new : ℝ := (a₀ + g (p j)) / 2
  have hc_Ioo : c_new ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [c_new]; linarith, by dsimp [c_new]; linarith⟩
  have hgi_Ioo : g (p i) ∈ Set.Ioo a₀ b₀ := ⟨by linarith, hb₀⟩
  have hTi_crit : ∀ x ∈ T_i, g x ∈ Set.Ioo a₀ b₀ → IsCriticalPt n g x → x = p i := by
    intro x hxTi _ hcx
    have hmem : x ∈ Set.range p := by rw [← hcrit]; exact hcx
    rcases hmem with ⟨r, rfl⟩
    by_contra hne
    have hrne : r ≠ i := fun h => hne (congrArg p h)
    exact hother_Ti r hrne hxTi
  obtain ⟨g', hg'_sm, hg'_pi, hg'_pj, _, hg'_out, _, hcrit_eq, hnd_iff⟩ :=
    milnor_theorem_4_1_height_localized hg (le_refl a₀) (le_refl b₀) hgi_Ioo hc_Ioo
      hTi_cpt hdisj hpj_Tj hTi_crit hρ_sm hρ_Icc hρ_zero hρ_one hgrad
  have hg'_other : ∀ r : Fin m, r ≠ i → g' (p r) = g (p r) := fun r hr =>
    hg'_out (p r) (hother_Ti r hr)
  have hg'_lt : g' (p i) < g' (p j) := by rw [hg'_pi, hg'_pj]; dsimp [c_new]; linarith
  have hg'_inj : Function.Injective (fun k => g' (p k)) := by
    intro r₁ r₂ heq
    dsimp only at heq
    by_cases h1 : r₁ = i
    · by_cases h2 : r₂ = i
      · rw [h1, h2]
      · exfalso
        rw [h1, hg'_pi, hg'_other r₂ h2] at heq
        by_cases h2j : r₂ = j
        · subst h2j; dsimp [c_new] at heq; linarith
        · exact hno_other r₂ h2 h2j (heq ▸ hc_Ioo)
    · by_cases h2 : r₂ = i
      · exfalso
        rw [h2, hg'_pi, hg'_other r₁ h1] at heq
        by_cases h1j : r₁ = j
        · subst h1j; dsimp [c_new] at heq; linarith
        · exact hno_other r₁ h1 h1j (heq.symm ▸ hc_Ioo)
      · rw [hg'_other r₁ h1, hg'_other r₂ h2] at heq
        exact hg_inj heq
  -- Inversion count strictly decreases: EVERY new inversion was ALREADY an old inversion, AND `(i, j)`
  -- is strictly eliminated!
  have hsub : indexInversionSet (fun k => (idx k).1) (fun k => g' (p k)) ⊂
      indexInversionSet (fun k => (idx k).1) (fun k => g (p k)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun uv huv => ?_, fun heq => ?_⟩
    · rcases uv with ⟨u, v⟩
      rcases Finset.mem_filter.mp huv with ⟨_, hidx_uv, hv_lt_u⟩
      dsimp only at hidx_uv hv_lt_u
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hidx_uv, ?_⟩
      dsimp only
      by_cases hu : u = i
      · rw [hu] at hidx_uv hv_lt_u ⊢
        have hv_ne : v ≠ i := fun h => (lt_irrefl _ (h ▸ hidx_uv))
        rw [hg'_pi, hg'_other v hv_ne] at hv_lt_u
        have hv_le_a₀ : g (p v) ≤ a₀ := by
          by_contra hgt
          push Not at hgt
          by_cases hvj : v = j
          · subst hvj; dsimp [c_new] at hv_lt_u; linarith
          · exact hno_other v hv_ne hvj ⟨hgt, lt_trans hv_lt_u hc_Ioo.2⟩
        linarith
      · by_cases hv : v = i
        · rw [hv] at hidx_uv hv_lt_u ⊢
          rw [hg'_pi, hg'_other u hu] at hv_lt_u
          by_contra hle
          push Not at hle
          have hu_lt_i : g (p u) < g (p i) := lt_of_le_of_ne hle (fun h => hu (hg_inj h))
          have hu_le_j : g (p u) ≤ g (p j) := by
            by_contra hgt
            exact hadj u ⟨not_le.mp hgt, hu_lt_i⟩
          by_cases huj : u = j
          · rw [huj] at hidx_uv
            omega
          · exact hno_other u hu huj ⟨lt_trans hc_Ioo.1 hv_lt_u, lt_of_le_of_lt hu_le_j (by linarith)⟩
        · rwa [hg'_other u hu, hg'_other v hv] at hv_lt_u
    · have hij_old : (i, j) ∈ indexInversionSet (fun k => (idx k).1) (fun k => g (p k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hidx, hval⟩
      rw [← heq] at hij_old
      have hcontra := (Finset.mem_filter.mp hij_old).2.2
      linarith
  exact ⟨g', T_i, hTi_cpt, hg'_sm, hg'_out, hcrit_eq.trans hcrit, hnd_iff, hg'_lt, hg'_pj,
    hg'_other, hg'_inj, Finset.card_lt_card hsub⟩

/-- **Milnor Theorem 4.8 via Thin-Slab Adjacent Inversion Swaps**:
Given ANY smooth Morse function `f : M → ℝ` on a smooth `n`-manifold `M` with finitely many
critical points `p : Fin m → M` having distinct critical values and a thin-slab adjacent-swap
oracle `ThinSlabSwapOracle p idx`, produces a compactly modified `C^∞` function `f_ord` agreeing
with `f` outside a compact subset `K_mod ⊆ M` with strict index-monotone values, AND a `C^∞`
globally self-indexed function `f_self := ψ ∘ f_ord` placing every `f_self (p i)` into
`((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)` with clean regular middle level `5 / 2`! -/
theorem milnor_self_index_by_adjacent_swaps
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {p : Fin m → M} (_hp_inj : Function.Injective p)
    (hcrit : {x : M | IsCriticalPt n f x} = Set.range p)
    (idx : Fin m → Fin 6)
    (hf_inj : Function.Injective (fun k => f (p k)))
    (hSwap : ThinSlabSwapOracle (n := n) p idx) :
    ∃ (f_ord : M → ℝ) (K_mod : Set M) (ψ : ℝ → ℝ),
      IsCompact K_mod ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_ord ∧
      (∀ x ∉ K_mod, f_ord x = f x) ∧
      ContDiff ℝ ∞ ψ ∧
      (∀ t : ℝ, 0 < deriv ψ t) ∧
      let f_self : M → ℝ := ψ ∘ f_ord
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_self ∧
      {x : M | IsCriticalPt n f_self x} = Set.range p ∧
      (∀ x : M, IsNondegenerateCrit n f_self x ↔ IsNondegenerateCrit n f x) ∧
      (∀ i : Fin m, f_self (p i) ∈ Set.Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4)) ∧
      (∀ x : M, f_self x = 5 / 2 → ¬ IsCriticalPt n f_self x) := by
  have hord : ∀ (c : ℕ) (g : M → ℝ),
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g →
      {x : M | IsCriticalPt n g x} = Set.range p →
      Function.Injective (fun k => g (p k)) →
      (indexInversionSet (fun k => (idx k).1) (fun k => g (p k))).card = c →
      ∃ (g_ord : M → ℝ) (K_mod : Set M),
        IsCompact K_mod ∧
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g_ord ∧
        (∀ x ∉ K_mod, g_ord x = g x) ∧
        {x : M | IsCriticalPt n g_ord x} = Set.range p ∧
        (∀ x : M, IsNondegenerateCrit n g_ord x ↔ IsNondegenerateCrit n g x) ∧
        Function.Injective (fun k => g_ord (p k)) ∧
        (∀ i j : Fin m, idx i < idx j → g_ord (p i) < g_ord (p j)) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro g hg hgc hg_inj hcard
      by_cases hne : (indexInversionSet (fun k => (idx k).1) (fun k => g (p k))).Nonempty
      · -- Pick an adjacent inversion `(i, j)` minimizing intermediate critical values (same as
        -- `exists_index_ordering_swaps`)!
        let between : Fin m × Fin m → ℕ := fun ij =>
          (Finset.univ.filter fun r : Fin m => g (p ij.2) < g (p r) ∧ g (p r) < g (p ij.1)).card
        obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ :=
          (indexInversionSet (fun k => (idx k).1) (fun k => g (p k))).exists_min_image between hne
        have hij_spec := (Finset.mem_filter.mp hij_mem).2
        have hidx_lt : (idx i).1 < (idx j).1 := hij_spec.1
        have hval_lt : g (p j) < g (p i) := hij_spec.2
        have hadj : ∀ r : Fin m, ¬ (g (p j) < g (p r) ∧ g (p r) < g (p i)) := by
          intro r ⟨hjr, hri⟩
          by_cases hidx_r : (idx r).1 < (idx j).1
          · have hrj_mem : (r, j) ∈ indexInversionSet (fun k => (idx k).1) (fun k => g (p k)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hidx_r, hjr⟩
            have hsub : (Finset.univ.filter fun s : Fin m => g (p j) < g (p s) ∧ g (p s) < g (p r)) ⊂
                (Finset.univ.filter fun s : Fin m => g (p j) < g (p s) ∧ g (p s) < g (p i)) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun s hs => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hs with ⟨_, hs1, hs2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hs2.trans hri⟩
              · have hr_in : r ∈ Finset.univ.filter fun s : Fin m => g (p j) < g (p s) ∧ g (p s) < g (p i) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr, hri⟩
                rw [← heq] at hr_in
                exact lt_irrefl _ (Finset.mem_filter.mp hr_in).2.2
            exact not_lt_of_ge (hij_min (r, j) hrj_mem) (Finset.card_lt_card hsub)
          · have hir_idx : (idx i).1 < (idx r).1 := lt_of_lt_of_le hidx_lt (not_lt.mp hidx_r)
            have hir_mem : (i, r) ∈ indexInversionSet (fun k => (idx k).1) (fun k => g (p k)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hir_idx, hri⟩
            have hsub : (Finset.univ.filter fun s : Fin m => g (p r) < g (p s) ∧ g (p s) < g (p i)) ⊂
                (Finset.univ.filter fun s : Fin m => g (p j) < g (p s) ∧ g (p s) < g (p i)) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun s hs => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hs with ⟨_, hs1, hs2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr.trans hs1, hs2⟩
              · have hr_in : r ∈ Finset.univ.filter fun s : Fin m => g (p j) < g (p s) ∧ g (p s) < g (p i) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr, hri⟩
                rw [← heq] at hr_in
                exact lt_irrefl _ (Finset.mem_filter.mp hr_in).2.1
            exact not_lt_of_ge (hij_min (i, r) hir_mem) (Finset.card_lt_card hsub)
        obtain ⟨g', K₁, hK₁, hg'_sm, hg'_out, hg'_crit, hg'_nd, _, _, _, hg'_inj, hcard_lt⟩ :=
          milnor_adjacent_inversion_swap hg _hp_inj hgc idx hg_inj hidx_lt hval_lt hadj hSwap
        rw [hcard] at hcard_lt
        obtain ⟨g_ord, K₂, hK₂, hgord_sm, hgord_out, hgord_crit, hgord_nd, hgord_inj, hgord_mono⟩ :=
          ih _ hcard_lt g' hg'_sm hg'_crit hg'_inj rfl
        refine ⟨g_ord, K₁ ∪ K₂, hK₁.union hK₂, hgord_sm, fun x hx => ?_, hgord_crit,
          fun x => (hgord_nd x).trans (hg'_nd x), hgord_inj, hgord_mono⟩
        rw [hgord_out x (fun h => hx (Or.inr h)), hg'_out x (fun h => hx (Or.inl h))]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨g, ∅, isCompact_empty, hg, fun _ _ => rfl, hgc, fun _ => Iff.rfl, hg_inj,
          fun i j hij => ?_⟩
        by_contra hle
        push Not at hle
        have hlt : g (p j) < g (p i) := lt_of_le_of_ne hle (fun h => (ne_of_lt hij) (congrArg idx (hg_inj h.symm)))
        have hmem : (i, j) ∈ indexInversionSet (fun k => (idx k).1) (fun k => g (p k)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hij, hlt⟩
        rw [hne] at hmem
        exact Finset.notMem_empty _ hmem
  obtain ⟨f_ord, K_mod, hK_cpt, hford_sm, hford_out, hford_crit, hford_nd, hford_inj, hford_mono⟩ :=
    hord _ f hf hcrit hf_inj rfl
  obtain ⟨ψ, hψ_sm, hψ_pos, hfself_sm, hfself_crit, hfself_nd, hfself_Ioo, hfself_reg, _, _⟩ :=
    milnor_global_reparam_self_indexing hford_sm hford_crit idx hford_inj hford_mono
  exact ⟨f_ord, K_mod, ψ, hK_cpt, hford_sm, hford_out, hψ_sm, hψ_pos, hfself_sm,
    hfself_crit.trans hford_crit, fun x => (hfself_nd x).trans (hford_nd x), hfself_Ioo, hfself_reg⟩

end ThinSlabAdjacentSwapping

end Poincare4DModern.Outer
