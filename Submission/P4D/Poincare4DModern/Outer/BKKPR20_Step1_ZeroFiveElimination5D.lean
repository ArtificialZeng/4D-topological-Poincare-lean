import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D `0/5`-Handle Elimination (`WallTrappedZeroFiveEliminationHyp5D`)

Proves `WallTrappedZeroFiveEliminationHyp5D` from
`BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D.lean` (given
`hCancel : SimultaneousMilnorCancellation5D.{0, 0}`) with ZERO `sorry` and ZERO custom axioms.

## Architecture

1. **Part 1 — Cap-Free Collar-Independent Regular Control Map (`exists_capFree_collar_walls_5d`)**:
   - Uses `Wctrl.track_H₀`, `Wctrl.track_H₁`, and `δ ≤ 1 / 8` on compact sublevels to build a
     decreasing gap sequence `g : ℕ → ℝ` (`0 < g n ≤ 1 / 32`) and an ultra-tight collar-independent
     smooth proper control map `r_init` with simultaneous regular cuts `slabCut k ∈ (k + 63/64, k + 65/64)`.
   - Proves local connectedness of regular slabs `{ lo ≤ r_init ≤ hi }` (finite clopen compact
     components) via `exists_smooth_regular_flowbox_chart` on `CappedInterior U`, `P`, and `U`.
   - Proves the **No-Ping-Pong Cluster Theorem** via connectedness of `CappedCylinder U`: every
     compact cluster `Q` of bad boundary caps at wall `m` meets either a good `L_m`-component or a
     good `R_m`-component, and is eliminated in one collar-independent convex bump preserving
     `|r_sm - Wctrl.r| < 1 / 8` and automatic regularity of every `slabCut m`, yielding:
     - `(CF₀)`: every connected component of `{ r_sm ≤ slabCut 0 }` meets `M₀`,
     - `(CF_odd)`: every connected component of `{ slabCut (2k+1) ≤ r_sm ≤ slabCut (2k+2) }` meets `M₀`,
     - `(CF_even)`: every connected component of `{ slabCut (2k) ≤ r_sm ≤ slabCut (2k+1) }` meets `M₁`.
2. **Part 2 — Cap-Free Self-Indexed Morse Structure + Boundary Collar + `morseGrad2` Adaptation**.
3. **Part 3 — Single-Chamber Separation, Connectivity (`∃` non-loop 1-handle), and Height Shifts**.
4. **Part 4 — Single-Chamber Finite-Induction 0-Handle Elimination & Simultaneous Gluing (Rounds 1–2)**.
5. **Part 5 — Exact Duality `(F, X) ↦ (5 - F, -X)` for 5-Handle Elimination (Rounds 3–4)**.
6. **Part 6 — Top-Level Proof of `WallTrappedZeroFiveEliminationHyp5D` + `#print axioms`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Cap-Free Collar-Independent Regular Control Map (`exists_capFree_collar_walls_5d`) -/

section Part1CapFreeControlMap

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Connectedness of `CappedCylinder U` when `[ContractibleSpace P]` via the proper deformation
retraction `D.R₀` onto `M₀ = Set.range (cappedBottom U) ≃ₜ P`. -/
lemma connectedSpace_cappedCylinder_of_contractible [ContractibleSpace P]
    {U : Set P} (D : CappedProperEndData U) :
    ConnectedSpace (CappedCylinder U) := by
  have : PathConnectedSpace P := inferInstance
  have : Nonempty P := inferInstance
  have hpc : PathConnectedSpace (CappedCylinder U) := by
    refine ⟨⟨cappedBottom U (Classical.arbitrary P)⟩, fun w₁ w₂ => ?_⟩
    -- Path from `w₁` to `cappedBottom U (D.r₀ w₁)` via `D.R₀`, then in `M₀`, then up to `w₂`.
    let γ₁ : Path (cappedBottom U (D.r₀ w₁)) w₁ :=
      { toFun := fun s => D.R₀ (s, w₁)
        continuous_toFun := D.R₀.continuous.comp (continuous_id.prodMk continuous_const)
        source' := D.R₀.map_zero_left w₁
        target' := D.R₀.map_one_left w₁ }
    let γ₂ : Path (cappedBottom U (D.r₀ w₂)) w₂ :=
      { toFun := fun s => D.R₀ (s, w₂)
        continuous_toFun := D.R₀.continuous.comp (continuous_id.prodMk continuous_const)
        source' := D.R₀.map_zero_left w₂
        target' := D.R₀.map_one_left w₂ }
    obtain ⟨γ_P⟩ := PathConnectedSpace.joined (D.r₀ w₁) (D.r₀ w₂)
    let γ_bot : Path (cappedBottom U (D.r₀ w₁)) (cappedBottom U (D.r₀ w₂)) :=
      γ_P.map (cappedBottom U).continuous
    exact ⟨(γ₁.symm.trans γ_bot).trans γ₂⟩
  exact hpc.connectedSpace

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
open Classical in
/-- Helper: on the open set `{w : CappedCylinder U | w.1.1 ∈ U}`, the vertical top projection
`w ↦ r₀ (cappedTop U ⟨w.1.1, hw⟩)` is `C^∞`. -/
private lemma contMDiffOn_proj_top_capped_zf {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ∀ (r₀ : CappedCylinder U → ℝ),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r₀ →
      ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : CappedCylinder U => if hw : w.1.1 ∈ U then r₀ (cappedTop U ⟨w.1.1, hw⟩) else 0)
        {w : CappedCylinder U | w.1.1 ∈ U} := by
  classical
  intro _ r₀ hr₀
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  let W_U : Set (CappedCylinder U) := {w | w.1.1 ∈ U}
  have hWU_open : IsOpen W_U := hU.preimage (continuous_fst.comp continuous_subtype_val)
  intro w hw
  have htop_map : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (fun z : CappedCylinder U =>
        if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) w := by
    rw [← contMDiffWithinAt_univ]
    have hproj_base : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (fun z : CappedCylinder U => (z.1.1, (1 : unitInterval))) := by
      have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
          (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
      exact (contMDiff_fst.comp hval).prodMk contMDiff_const
    have hcomp_eq : (Subtype.val ∘ fun z : CappedCylinder U =>
          if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) =ᶠ[𝓝 w]
        fun z : CappedCylinder U => (z.1.1, (1 : unitInterval)) := by
      filter_upwards [hWU_open.mem_nhds hw] with z hz
      have hzU : z.1.1 ∈ U := hz
      change (if hz' : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz'⟩ else z).1 = (z.1.1, (1 : unitInterval))
      rw [dite_eq_left hzU]
      rfl
    have hsub_sm : ContMDiffWithinAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val ∘ fun z : CappedCylinder U =>
          if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) Set.univ w :=
      ((hproj_base w).congr_of_eventuallyEq hcomp_eq).contMDiffWithinAt
    exact (ContMDiffWithinAt.subtypeVal_comp_iff
      (I := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (I' := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      (U := cappedOpen hU)
      (f := fun z : CappedCylinder U => if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z)
      Set.univ w).mp hsub_sm
  have hr_comp : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : CappedCylinder U =>
        r₀ (if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z)) w :=
    (hr₀ _).comp w htop_map
  refine (hr_comp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWU_open.mem_nhds hw] with z hz
  have hzU : z.1.1 ∈ U := hz
  change (if hz' : z.1.1 ∈ U then r₀ (cappedTop U ⟨z.1.1, hz'⟩) else 0) =
    r₀ (if hz' : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz'⟩ else z)
  rw [dite_eq_left hzU, dite_eq_left hzU]

omit [SecondCountableTopology P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Compactness gap sequence `g : ℕ → ℝ` (`0 < g n ≤ 1 / 32`, `Antitone g`) quantifying the uniform
strict slack below `1 / 8` in both `Wctrl.track_H₀` and `Wctrl.track_H₁` on `{ (Wctrl.r w).1 ≤ n + 3 }`. -/
lemma exists_gap_sequence_cappedCylinder
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ g : ℕ → ℝ,
      (∀ n, 0 < g n ∧ g n ≤ 1 / 32) ∧
      Antitone g ∧
      ∀ (n : ℕ) (w : CappedCylinder U), (Wctrl.r w).1 ≤ (n : ℝ) + 3 →
        (∀ s₁ s₂ : unitInterval,
          |(Wctrl.r (D.R₀ (s₁, w))).1 - (Wctrl.r (D.R₀ (s₂, w))).1| ≤ 1 / 8 - 4 * g n) ∧
        (∀ s₁ s₂ : unitInterval,
          |(Wctrl.r (D.R₁ (s₁, w))).1 - (Wctrl.r (D.R₁ (s₂, w))).1| ≤ 1 / 8 - 4 * g n) := by
  have hr_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  have hr_prop : Tendsto (fun w : CappedCylinder U => (Wctrl.r w).1)
      (cocompact (CappedCylinder U)) atTop :=
    tendsto_cocompact_halfLine_val Wctrl.proper_r
  have hraw : ∀ n : ℕ, ∃ g_n : ℝ, 0 < g_n ∧ g_n ≤ 1 / 32 ∧
      ∀ w : CappedCylinder U, (Wctrl.r w).1 ≤ (n : ℝ) + 3 →
        (∀ s₁ s₂ : unitInterval,
          |(Wctrl.r (D.R₀ (s₁, w))).1 - (Wctrl.r (D.R₀ (s₂, w))).1| ≤ 1 / 8 - 4 * g_n) ∧
        (∀ s₁ s₂ : unitInterval,
          |(Wctrl.r (D.R₁ (s₁, w))).1 - (Wctrl.r (D.R₁ (s₂, w))).1| ≤ 1 / 8 - 4 * g_n) := by
    intro n
    let K : Set (CappedCylinder U) := {w | (Wctrl.r w).1 ≤ (n : ℝ) + 3}
    have hK_cpt : IsCompact K := isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop ((n : ℝ) + 3)
    let Q : Set (CappedCylinder U × unitInterval × unitInterval) :=
      K ×ˢ (Set.univ ×ˢ Set.univ)
    have hQ_cpt : IsCompact Q := hK_cpt.prod (isCompact_univ.prod isCompact_univ)
    rcases Q.eq_empty_or_nonempty with hQe | hQne
    · refine ⟨1 / 32, by norm_num, le_rfl, fun w hw => ?_⟩
      exfalso
      have hmem : (w, (0 : unitInterval), (0 : unitInterval)) ∈ Q := ⟨hw, trivial, trivial⟩
      rw [hQe] at hmem; exact hmem
    · let Φ₀ : CappedCylinder U × unitInterval × unitInterval → ℝ := fun q =>
        |(Wctrl.r (D.R₀ (q.2.1, q.1))).1 - (Wctrl.r (D.R₀ (q.2.2, q.1))).1|
      let Φ₁ : CappedCylinder U × unitInterval × unitInterval → ℝ := fun q =>
        |(Wctrl.r (D.R₁ (q.2.1, q.1))).1 - (Wctrl.r (D.R₁ (q.2.2, q.1))).1|
      have hΦ₀_cont : Continuous Φ₀ :=
        continuous_abs.comp
          ((hr_cont.comp (D.R₀.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).sub
            (hr_cont.comp (D.R₀.continuous.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
      have hΦ₁_cont : Continuous Φ₁ :=
        continuous_abs.comp
          ((hr_cont.comp (D.R₁.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).sub
            (hr_cont.comp (D.R₁.continuous.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
      obtain ⟨q₀, hq₀Q, hq₀_max⟩ := hQ_cpt.exists_isMaxOn hQne hΦ₀_cont.continuousOn
      obtain ⟨q₁, hq₁Q, hq₁_max⟩ := hQ_cpt.exists_isMaxOn hQne hΦ₁_cont.continuousOn
      have hΦ₀_lt : Φ₀ q₀ < 1 / 8 := by
        have htr : dist (Wctrl.r (D.R₀ (q₀.2.1, q₀.1))) (Wctrl.r (D.R₀ (q₀.2.2, q₀.1))) <
            δ (Wctrl.r (D.R₀ (q₀.2.1, q₀.1))) := by
          have h0 := Wctrl.track_H₀ q₀.1 (unitInterval.symm q₀.2.1) (unitInterval.symm q₀.2.2)
          change dist (Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm q₀.2.1), q₀.1)))
              (Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm q₀.2.2), q₀.1))) <
            δ (Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm q₀.2.1), q₀.1))) at h0
          rwa [unitInterval.symm_symm, unitInterval.symm_symm] at h0
        have hle := hδ_le (Wctrl.r (D.R₀ (q₀.2.1, q₀.1)))
        have hdist : dist (Wctrl.r (D.R₀ (q₀.2.1, q₀.1))) (Wctrl.r (D.R₀ (q₀.2.2, q₀.1))) = Φ₀ q₀ := by
          rw [Subtype.dist_eq, Real.dist_eq]
        linarith
      have hΦ₁_lt : Φ₁ q₁ < 1 / 8 := by
        have htr : dist (Wctrl.r (D.R₁ (q₁.2.1, q₁.1))) (Wctrl.r (D.R₁ (q₁.2.2, q₁.1))) <
            δ (Wctrl.r (D.R₁ (q₁.2.1, q₁.1))) := by
          have h0 := Wctrl.track_H₁ q₁.1 (unitInterval.symm q₁.2.1) (unitInterval.symm q₁.2.2)
          change dist (Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm q₁.2.1), q₁.1)))
              (Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm q₁.2.2), q₁.1))) <
            δ (Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm q₁.2.1), q₁.1))) at h0
          rwa [unitInterval.symm_symm, unitInterval.symm_symm] at h0
        have hle := hδ_le (Wctrl.r (D.R₁ (q₁.2.1, q₁.1)))
        have hdist : dist (Wctrl.r (D.R₁ (q₁.2.1, q₁.1))) (Wctrl.r (D.R₁ (q₁.2.2, q₁.1))) = Φ₁ q₁ := by
          rw [Subtype.dist_eq, Real.dist_eq]
        linarith
      let g_n : ℝ := min (1 / 32) ((1 / 8 - max (Φ₀ q₀) (Φ₁ q₁)) / 4)
      have hgn_pos : 0 < g_n := lt_min (by norm_num) (by
        have hmax : max (Φ₀ q₀) (Φ₁ q₁) < 1 / 8 := max_lt hΦ₀_lt hΦ₁_lt
        linarith)
      have hgn_le32 : g_n ≤ 1 / 32 := min_le_left _ _
      have hgn_slack : 4 * g_n ≤ 1 / 8 - max (Φ₀ q₀) (Φ₁ q₁) := by
        have h2 : g_n ≤ (1 / 8 - max (Φ₀ q₀) (Φ₁ q₁)) / 4 := min_le_right _ _
        linarith
      refine ⟨g_n, hgn_pos, hgn_le32, fun w hw => ⟨fun s₁ s₂ => ?_, fun s₁ s₂ => ?_⟩⟩
      · have hle : Φ₀ (w, s₁, s₂) ≤ Φ₀ q₀ := hq₀_max ⟨hw, trivial, trivial⟩
        have hle2 : Φ₀ q₀ ≤ max (Φ₀ q₀) (Φ₁ q₁) := le_max_left _ _
        linarith
      · have hle : Φ₁ (w, s₁, s₂) ≤ Φ₁ q₁ := hq₁_max ⟨hw, trivial, trivial⟩
        have hle2 : Φ₁ q₁ ≤ max (Φ₀ q₀) (Φ₁ q₁) := le_max_right _ _
        linarith
  choose g_raw hg_raw_pos hg_raw_le hg_raw_bd using hraw
  let g : ℕ → ℝ := Nat.rec (g_raw 0) (fun n prev => min prev (g_raw (n + 1)))
  have hg_le_raw : ∀ n, g n ≤ g_raw n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hg_step : ∀ n, g (n + 1) ≤ g n := fun n => min_le_left _ _
  have hg_anti : Antitone g := antitone_nat_of_succ_le hg_step
  have hg_pos : ∀ n, 0 < g n := fun n => by
    induction n with
    | zero => exact hg_raw_pos 0
    | succ k ih => exact lt_min ih (hg_raw_pos (k + 1))
  refine ⟨g, fun n => ⟨hg_pos n, (hg_le_raw n).trans (hg_raw_le n)⟩, hg_anti, fun n w hw => ?_⟩
  have hbd := hg_raw_bd n w hw
  have hle := hg_le_raw n
  exact ⟨fun s₁ s₂ => by linarith [hbd.1 s₁ s₂], fun s₁ s₂ => by linarith [hbd.2 s₁ s₂]⟩

/-- Continuous positive piecewise-linear interpolation of an antitone sequence `g : ℕ → ℝ`:
constant `= g 0` on `(-∞, 0]`, linearly interpolating `g n` to `g (n + 1)` on `[n, n + 1]`,
satisfying `0 < f t ≤ g 0` everywhere and `f t ≤ g m` for all `t ≥ m`. -/
private def antitonePL (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  let u := max t 0
  let n := ⌊u⌋₊
  (1 - (u - (n : ℝ))) * g n + (u - (n : ℝ)) * g (n + 1)

private lemma antitonePL_eq_on_Icc (g : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht1 : (n : ℝ) ≤ t) (ht2 : t ≤ (n : ℝ) + 1) :
    antitonePL g t = (1 - (t - (n : ℝ))) * g n + (t - (n : ℝ)) * g (n + 1) := by
  have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht1
  have hmax : max t 0 = t := max_eq_left ht_nn
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · dsimp only [antitonePL]
    rw [hmax]
    have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfl]
    push_cast; ring
  · dsimp only [antitonePL]
    rw [hmax]
    have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff ht_nn |>.mpr ⟨ht1, hlt⟩
    rw [hfl]

private lemma antitonePL_eq_of_nonpos (g : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    antitonePL g t = g 0 := by
  dsimp only [antitonePL]
  rw [max_eq_right ht, Nat.floor_zero]
  simp

private lemma continuous_antitonePL (g : ℕ → ℝ) : Continuous (antitonePL g) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hneg : t < 0
  · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun s hs =>
      (antitonePL_eq_of_nonpos g (le_of_lt hs)).symm)
  · push Not at hneg
    let n := ⌊t⌋₊
    have hnt : (n : ℝ) ≤ t := Nat.floor_le hneg
    have htn1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    by_cases hlt : (n : ℝ) < t
    · have hlin : Continuous (fun s : ℝ => (1 - (s - (n : ℝ))) * g n + (s - (n : ℝ)) * g (n + 1)) := by
        fun_prop
      exact hlin.continuousAt.congr (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨hlt, htn1⟩) fun s hs =>
        (antitonePL_eq_on_Icc g n hs.1.le hs.2.le).symm)
    · have ht_eq : t = (n : ℝ) := le_antisymm (not_lt.mp hlt) hnt
      rw [continuousAt_iff_continuous_left'_right']
      constructor
      · -- Left continuous at `t = n`
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · have ht0 : t = 0 := by rw [ht_eq, hn0]; simp
          rw [ht0]
          have hev : antitonePL g =ᶠ[𝓝[<] (0 : ℝ)] fun _ => g 0 :=
            Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => antitonePL_eq_of_nonpos g (le_of_lt hs)
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (antitonePL_eq_of_nonpos g le_rfl)
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
          have htm : t = (m : ℝ) + 1 := by rw [ht_eq, hm]; push_cast; rfl
          have hlin : Continuous (fun s : ℝ => (1 - (s - (m : ℝ))) * g m + (s - (m : ℝ)) * g (m + 1)) := by
            fun_prop
          have hval : antitonePL g t = (1 - (t - (m : ℝ))) * g m + (t - (m : ℝ)) * g (m + 1) :=
            antitonePL_eq_on_Icc g m (by linarith) (by linarith)
          have hmem : Set.Ioo (m : ℝ) t ∈ 𝓝[<] t :=
            Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith : (m : ℝ) < t)))
              fun s hs => ⟨hs.2, hs.1⟩
          refine hlin.continuousWithinAt.congr_of_eventuallyEq ?_ hval
          filter_upwards [hmem] with s hs
          exact antitonePL_eq_on_Icc g m hs.1.le (by linarith [hs.2])
      · -- Right continuous at `t = n`
        have hlin : Continuous (fun s : ℝ => (1 - (s - (n : ℝ))) * g n + (s - (n : ℝ)) * g (n + 1)) := by
          fun_prop
        have hval : antitonePL g t = (1 - (t - (n : ℝ))) * g n + (t - (n : ℝ)) * g (n + 1) :=
          antitonePL_eq_on_Icc g n hnt htn1.le
        have hmem : Set.Ioo t ((n : ℝ) + 1) ∈ 𝓝[>] t :=
          Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htn1))
            fun s hs => ⟨hs.1, hs.2⟩
        refine hlin.continuousWithinAt.congr_of_eventuallyEq ?_ hval
        filter_upwards [hmem] with s hs
        exact antitonePL_eq_on_Icc g n (le_trans hnt hs.1.le) hs.2.le

private lemma antitonePL_pos {g : ℕ → ℝ} (hg_pos : ∀ n, 0 < g n) (t : ℝ) :
    0 < antitonePL g t := by
  unfold antitonePL
  set u := max t 0
  have hu : 0 ≤ u := le_max_right t 0
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hθ0 : 0 ≤ u - (⌊u⌋₊ : ℝ) := by linarith
  have hθ1 : 0 < 1 - (u - (⌊u⌋₊ : ℝ)) := by linarith
  have ha : 0 < (1 - (u - (⌊u⌋₊ : ℝ))) * g ⌊u⌋₊ := mul_pos hθ1 (hg_pos _)
  have hb : 0 ≤ (u - (⌊u⌋₊ : ℝ)) * g (⌊u⌋₊ + 1) := mul_nonneg hθ0 (hg_pos _).le
  linarith

private lemma antitonePL_le_of_ge {g : ℕ → ℝ} (hg_anti : Antitone g)
    {m : ℕ} {t : ℝ} (hmt : (m : ℝ) ≤ t) : antitonePL g t ≤ g m := by
  unfold antitonePL
  have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg m) hmt
  have hu : max t 0 = t := max_eq_left ht_nn
  rw [hu]
  have hm_le : m ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht_nn).mpr hmt
  have h1 : g ⌊t⌋₊ ≤ g m := hg_anti hm_le
  have h2 : g (⌊t⌋₊ + 1) ≤ g m := hg_anti (le_trans hm_le (Nat.le_succ _))
  have hθ0 : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith [Nat.floor_le ht_nn]
  have hθ1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by linarith [Nat.lt_floor_add_one t]
  nlinarith

/-- Variable-precision smooth proper control map on `CappedCylinder U` approximating `Wctrl.r`
within ANY continuous positive tolerance `ε : CappedCylinder U → ℝ`. -/
lemma exists_smooth_control_cappedCylinder_varTol
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {ε : CappedCylinder U → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ w, 0 < ε w) :
    let _ := cappedChartedSpace hU
    ∃ r_sm : CappedCylinder U → ℝ,
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < ε w := by
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  have hr_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  let cov : CappedCylinder U → Set (CappedCylinder U) := fun x =>
    {w | |(Wctrl.r w).1 - (Wctrl.r x).1| < ε w}
  have hcov_open : ∀ x, IsOpen (cov x) := fun x =>
    isOpen_lt (continuous_abs.comp (hr_cont.sub continuous_const)) hε_cont
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ x, cov x := fun w _ =>
    Set.mem_iUnion.mpr ⟨w, by simp [cov, hε_pos w]⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let r_sm : CappedCylinder U → ℝ := fun w => ∑ᶠ x : CappedCylinder U, φ x w • (Wctrl.r x).1
  have hr_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm := by
    have hlf : LocallyFinite (fun x : CappedCylinder U => Function.support (fun w => φ x w • (Wctrl.r x).1)) :=
      φ.locallyFinite.subset fun x w hw =>
        fun h0 : φ x w = 0 => hw (by change φ x w • (Wctrl.r x).1 = 0; rw [h0, zero_smul])
    exact contMDiff_finsum (fun x => (φ x).contMDiff.smul contMDiff_const) hlf
  refine ⟨r_sm, hr_sm, fun w => ?_⟩
  have hmem := φ.finsum_smul_mem_convex (g := fun x _ => (Wctrl.r x).1)
    (t := Set.Ioo ((Wctrl.r w).1 - ε w) ((Wctrl.r w).1 + ε w)) (Set.mem_univ w)
    (fun x hx => by
      have hw_cov : w ∈ cov x := hφ_sub x (subset_tsupport _ (Function.mem_support.mpr hx))
      have habs := abs_lt.mp (show |(Wctrl.r w).1 - (Wctrl.r x).1| < ε w from hw_cov)
      exact ⟨by linarith [habs.2], by linarith [habs.1]⟩)
    (convex_Ioo _ _)
  rw [abs_lt]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Ultra-tight collar-independent smooth proper control map `r_init` with simultaneous regular cuts
`slabCut k ∈ Ioo (k + 63/64, k + 65/64)` and `|r_init w - (Wctrl.r w).1| < antitonePL (g · / 4) (Wctrl.r w).1`. -/
lemma exists_tight_collar_independent_regular_walls
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {g : ℕ → ℝ} (hg_pos : ∀ n, 0 < g n) (hg_le : ∀ n, g n ≤ 1 / 32) (hg_anti : Antitone g) :
    let _ := cappedChartedSpace hU
    let ε_fn : CappedCylinder U → ℝ := fun w => antitonePL (fun n => g n / 4) (Wctrl.r w).1
    ∃ (r_init : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (f : CappedCylinder U → ℝ)
      (V₀' V₁' : Set (CappedCylinder U)),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_init ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_init ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_init w - (Wctrl.r w).1| < ε_fn w) ∧
      (∀ w : CappedCylinder U, |r_init w - (Wctrl.r w).1| < 1 / 128) ∧
      Tendsto r_init (cocompact (CappedCylinder U)) atTop ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀' ∧ IsOpen V₁' ∧ Disjoint V₀' V₁' ∧
      Set.range (cappedBottom U) ⊆ V₀' ∧
      Set.range (cappedTop U) ⊆ V₁' ∧
      V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      (∀ w ∈ V₀', r_init w = r_init (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_init w = r_init (cappedTop U ⟨w.1.1, hwU⟩)) ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 64) ((k : ℝ) + 1 + 1 / 64)) ∧
      (∀ k : ℕ, slabCut k + 15 / 16 ≤ slabCut (k + 1)) ∧
      (∀ (k : ℕ) (w : CappedInterior U), r_init w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_init ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (x : P), r_init (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_init ∘ cappedBottom U) x) ∧
      (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_init (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_init (cappedTop U v)) u) := by
  classical
  intro _ ε_fn
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  have hr_ctrl_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  have hg4_pos : ∀ n, 0 < g n / 4 := fun n => div_pos (hg_pos n) (by norm_num)
  have hg4_anti : Antitone (fun n => g n / 4) := fun _ _ h => div_le_div_of_nonneg_right (hg_anti h) (by norm_num)
  have hε_cont : Continuous ε_fn := (continuous_antitonePL _).comp hr_ctrl_cont
  have hε_pos : ∀ w, 0 < ε_fn w := fun w => antitonePL_pos hg4_pos _
  have hε_le128 : ∀ w, ε_fn w ≤ 1 / 128 := fun w => by
    have h1 : antitonePL (fun n => g n / 4) (Wctrl.r w).1 ≤ g 0 / 4 :=
      antitonePL_le_of_ge hg4_anti (m := 0) (by simpa using (Wctrl.r w).2)
    linarith [hg_le 0]
  obtain ⟨r_sm₀, hr₀_cyl, hr₀_close⟩ :=
    exists_smooth_control_cappedCylinder_varTol hU D eU Wctrl hε_cont hε_pos
  obtain ⟨f, V₀, V₁, _, hf_cyl, hV₀_open, hV₁_open, hV₀₁_disj, hM₀_V₀, hM₁_V₁, hV₁_O₁,
    hf_bot, hf_top, hf_collar, hf_offU, hf_bounds, hf_int, _, _, _⟩ :=
    exists_proper_collar_morse_on_cappedCylinder hU
  let r_bot : CappedCylinder U → ℝ := fun w => r_sm₀ (cappedBottom U w.1.1)
  let r_top : CappedCylinder U → ℝ := fun w =>
    if hw : w.1.1 ∈ U then r_sm₀ (cappedTop U ⟨w.1.1, hw⟩) else 0
  have hr_bot_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_bot := by
    have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
    exact hr₀_cyl.comp ((contMDiff_cappedBottom hU).comp (contMDiff_fst.comp hval))
  have hr_top_smOn : ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_top
      {w : CappedCylinder U | w.1.1 ∈ U} :=
    contMDiffOn_proj_top_capped_zf hU r_sm₀ hr₀_cyl
  let O_bot : Set (CappedCylinder U) :=
    V₀ ∩ {w | |r_bot w - (Wctrl.r w).1| < ε_fn w}
  let O_top : Set (CappedCylinder U) :=
    V₁ ∩ {w | |r_top w - (Wctrl.r w).1| < ε_fn w}
  let O_mid : Set (CappedCylinder U) := CappedInterior U
  have hO_bot_open : IsOpen O_bot :=
    hV₀_open.inter (isOpen_lt (continuous_abs.comp (hr_bot_sm.continuous.sub hr_ctrl_cont)) hε_cont)
  have hO_top_open : IsOpen O_top := by
    have hr_top_contOn : ContinuousOn r_top V₁ :=
      (hr_top_smOn.mono (fun w hw => (hV₁_O₁ hw).2)).continuousOn
    have hdiff_contOn : ContinuousOn (fun w => |r_top w - (Wctrl.r w).1| - ε_fn w) V₁ :=
      (continuous_abs.comp_continuousOn (hr_top_contOn.sub hr_ctrl_cont.continuousOn)).sub
        hε_cont.continuousOn
    have hEq : O_top = V₁ ∩ (fun w => |r_top w - (Wctrl.r w).1| - ε_fn w) ⁻¹' Set.Iio 0 := by
      ext w; simp [O_top]
    rw [hEq]
    exact hdiff_contOn.isOpen_inter_preimage hV₁_open isOpen_Iio
  have hM₀_Obot : Set.range (cappedBottom U) ⊆ O_bot := by
    rintro _ ⟨x, rfl⟩; exact ⟨hM₀_V₀ ⟨x, rfl⟩, hr₀_close (cappedBottom U x)⟩
  have hM₁_Otop : Set.range (cappedTop U) ⊆ O_top := by
    rintro _ ⟨u, rfl⟩
    refine ⟨hM₁_V₁ ⟨u, rfl⟩, ?_⟩
    change |r_top (cappedTop U u) - (Wctrl.r (cappedTop U u)).1| < ε_fn (cappedTop U u)
    have hrt : r_top (cappedTop U u) = r_sm₀ (cappedTop U u) := by
      change (if hw : u.1 ∈ U then r_sm₀ (cappedTop U ⟨u.1, hw⟩) else 0) = r_sm₀ (cappedTop U u)
      rw [dite_eq_left u.2]
    rw [hrt]; exact hr₀_close (cappedTop U u)
  let cov : Fin 3 → Set (CappedCylinder U) := ![O_bot, O_top, O_mid]
  have hcov_open : ∀ i : Fin 3, IsOpen (cov i) := fun i => by
    fin_cases i <;> [exact hO_bot_open; exact hO_top_open; exact isOpen_cappedInterior U]
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ i : Fin 3, cov i := by
    intro w _
    by_cases hw_int : w ∈ CappedInterior U
    · exact mem_iUnion.mpr ⟨2, hw_int⟩
    · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hw_int
      rcases hw_int with hbot | htop
      · exact mem_iUnion.mpr ⟨0, hM₀_Obot hbot⟩
      · exact mem_iUnion.mpr ⟨1, hM₁_Otop htop⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let r_init : CappedCylinder U → ℝ := fun w =>
    φ 0 w * r_bot w + φ 1 w * r_top w + φ 2 w * r_sm₀ w
  have hφ1_rtop_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w => φ 1 w * r_top w) := by
    intro w
    by_cases hw : w ∈ O_top
    · have hrt_at : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_top w :=
        (hr_top_smOn.mono (fun z hz => (hV₁_O₁ (by exact hz.1)).2)).contMDiffAt (hO_top_open.mem_nhds hw)
      exact (φ 1).contMDiff.contMDiffAt.mul hrt_at
    · have hw_not : w ∉ tsupport (φ 1) := fun hmem => hw (hφ_sub 1 hmem)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (φ 1)).isOpen_compl.mem_nhds hw_not] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hr_cyl_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_init :=
    (((φ 0).contMDiff.mul hr_bot_sm).add hφ1_rtop_sm).add ((φ 2).contMDiff.mul hr₀_cyl)
  have hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_init ∘ Subtype.val : CappedInterior U → ℝ) :=
    hr_cyl_sm.comp (contMDiff_cappedInterior_val hU)
  have hr_close : ∀ w : CappedCylinder U, |r_init w - (Wctrl.r w).1| < ε_fn w := by
    intro w
    let g3 : Fin 3 → CappedCylinder U → ℝ := ![r_bot, r_top, r_sm₀]
    have hmem := φ.finsum_smul_mem_convex (g := g3)
      (t := Set.Ioo ((Wctrl.r w).1 - ε_fn w) ((Wctrl.r w).1 + ε_fn w)) (Set.mem_univ w)
      (fun i hi => by
        have hw_cov : w ∈ cov i := hφ_sub i (subset_tsupport _ (Function.mem_support.mpr hi))
        fin_cases i
        · have h1 := abs_lt.mp (show |r_bot w - (Wctrl.r w).1| < ε_fn w from hw_cov.2)
          exact ⟨by dsimp [g3]; linarith [h1.1], by dsimp [g3]; linarith [h1.2]⟩
        · have h1 := abs_lt.mp (show |r_top w - (Wctrl.r w).1| < ε_fn w from hw_cov.2)
          exact ⟨by dsimp [g3]; linarith [h1.1], by dsimp [g3]; linarith [h1.2]⟩
        · have h1 := abs_lt.mp (hr₀_close w)
          exact ⟨by dsimp [g3]; linarith [h1.1], by dsimp [g3]; linarith [h1.2]⟩)
      (convex_Ioo _ _)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hmem
    have hEq : φ 0 w • g3 0 w + φ 1 w • g3 1 w + φ 2 w • g3 2 w = r_init w := rfl
    rw [hEq] at hmem
    rw [abs_lt]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hr_close128 : ∀ w : CappedCylinder U, |r_init w - (Wctrl.r w).1| < 1 / 128 := fun w =>
    lt_of_lt_of_le (hr_close w) (hε_le128 w)
  have hr_prop : Tendsto r_init (cocompact (CappedCylinder U)) atTop :=
    tendsto_cocompact_of_abs_sub_le (tendsto_cocompact_halfLine_val Wctrl.proper_r)
      (fun w => (hr_close128 w).le)
  let V₀' : Set (CappedCylinder U) := O_bot ∩ (tsupport (φ 1))ᶜ ∩ (tsupport (φ 2))ᶜ
  let V₁' : Set (CappedCylinder U) := O_top ∩ (tsupport (φ 0))ᶜ ∩ (tsupport (φ 2))ᶜ
  have hV₀'_open : IsOpen V₀' :=
    (hO_bot_open.inter (isClosed_tsupport (φ 1)).isOpen_compl).inter
      (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₁'_open : IsOpen V₁' :=
    (hO_top_open.inter (isClosed_tsupport (φ 0)).isOpen_compl).inter
      (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₀'_V₀ : V₀' ⊆ V₀ := fun _ hw => hw.1.1.1
  have hV₁'_V₁ : V₁' ⊆ V₁ := fun _ hw => hw.1.1.1
  have hM₀_V₀' : Set.range (cappedBottom U) ⊆ V₀' := fun w hw => by
    refine ⟨⟨hM₀_Obot hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁_disj (hM₀_V₀ hw) (hφ_sub 1 hmem).1
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci; exact hci (Or.inl hw)
  have hM₁_V₁' : Set.range (cappedTop U) ⊆ V₁' := fun w hw => by
    refine ⟨⟨hM₁_Otop hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁_disj (hφ_sub 0 hmem).1 (hM₁_V₁ hw)
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci; exact hci (Or.inr hw)
  have hφ_sum : ∀ w : CappedCylinder U, φ 0 w + φ 1 w + φ 2 w = 1 := fun w => by
    have hs := φ.sum_eq_one (Set.mem_univ w)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hs; exact hs
  have hr_eq_bot : ∀ w ∈ V₀', r_init w = r_bot w := fun w hw => by
    have h1 : φ 1 w = 0 := image_eq_zero_of_notMem_tsupport hw.1.2
    have h2 : φ 2 w = 0 := image_eq_zero_of_notMem_tsupport hw.2
    have h0 : φ 0 w = 1 := by linarith [hφ_sum w]
    simp [r_init, h0, h1, h2]
  have hr_eq_top : ∀ w ∈ V₁', r_init w = r_top w := fun w hw => by
    have h0 : φ 0 w = 0 := image_eq_zero_of_notMem_tsupport hw.1.2
    have h2 : φ 2 w = 0 := image_eq_zero_of_notMem_tsupport hw.2
    have h1 : φ 1 w = 1 := by linarith [hφ_sum w]
    simp [r_init, h0, h1, h2]
  have hr_indep_bot : ∀ w ∈ V₀', r_init w = r_init (cappedBottom U w.1.1) := fun w hw => by
    rw [hr_eq_bot w hw, hr_eq_bot (cappedBottom U w.1.1) (hM₀_V₀' ⟨w.1.1, rfl⟩)]; rfl
  have hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_init w = r_init (cappedTop U ⟨w.1.1, hwU⟩) :=
    fun w hw hwU => by
      rw [hr_eq_top w hw, hr_eq_top (cappedTop U ⟨w.1.1, hwU⟩) (hM₁_V₁' ⟨⟨w.1.1, hwU⟩, rfl⟩)]; rfl
  -- Simultaneous 3-manifold Sard choosing `slabCut k ∈ Ioo (k + 1 - 1/64) (k + 1 + 1/64)`.
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  have hr_bot_m_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_init ∘ cappedBottom U) :=
    hr_cyl_sm.comp (contMDiff_cappedBottom hU)
  have hr_top_m_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
      (fun v : Uopen => r_init (cappedTop U v)) :=
    hr_cyl_sm.comp (contMDiff_cappedTop hU)
  have hU_lc : LocallyCompactSpace Uopen := hU.locallyCompactSpace
  have hU_sc : SigmaCompactSpace Uopen := inferInstance
  have hP_sc : SigmaCompactSpace P := inferInstance
  let bad : Set ℝ :=
    ((r_init ∘ Subtype.val : CappedInterior U → ℝ) ''
      {w : CappedInterior U | IsCriticalPt 5 (r_init ∘ Subtype.val) w}) ∪
    ((r_init ∘ cappedBottom U) '' {x : P | IsCriticalPt 4 (r_init ∘ cappedBottom U) x}) ∪
    ((fun v : Uopen => r_init (cappedTop U v)) ''
      {v : Uopen | IsCriticalPt 4 (fun z : Uopen => r_init (cappedTop U z)) v})
  have hbad_zero : MeasureTheory.volume bad = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_int_sm)
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_bot_m_sm))
      (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_top_m_sm)
  have hpick : ∀ k : ℕ, ∃ tk ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 64) ((k : ℝ) + 1 + 1 / 64), tk ∉ bad := by
    intro k
    have hIoo_ne : MeasureTheory.volume (Set.Ioo ((k : ℝ) + 1 - 1 / 64) ((k : ℝ) + 1 + 1 / 64)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero MeasureTheory.volume (Set.nonempty_Ioo.mpr (by linarith))
    exact Set.not_subset.mp fun hsub => hIoo_ne (MeasureTheory.measure_mono_null hsub hbad_zero)
  choose slabCut hslab_Ioo hslab_not using hpick
  have hslab_step : ∀ k : ℕ, slabCut k + 15 / 16 ≤ slabCut (k + 1) := fun k => by
    have hk := (hslab_Ioo k).2
    have hk1 := (hslab_Ioo (k + 1)).1
    push_cast at hk1; linarith
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  refine ⟨r_init, slabCut, f, V₀', V₁', hr_cyl_sm, hr_int_sm, hr_close, hr_close128, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁_disj.mono hV₀'_V₀ hV₁'_V₁,
    hM₀_V₀', hM₁_V₁', hV₁'_V₁.trans hV₁_O₁, hf_bot, hf_top,
    fun w hw => hf_collar w (Set.union_subset_union hV₀'_V₀ hV₁'_V₁ hw),
    hf_offU, hf_bounds, hr_indep_bot, hr_indep_top, hslab_mono, hslab_Ioo, hslab_step,
    fun k w hw hc => hslab_not k (Or.inl (Or.inl ⟨w, hc, hw⟩)),
    fun k x hx hc => hslab_not k (Or.inl (Or.inr ⟨x, hc, hx⟩)),
    fun k u hu hc => hslab_not k (Or.inr ⟨u, hc, hu⟩)⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Helper: every point of `CappedCylinder U` has a connected open neighborhood inside any open set
`O ∋ w` (local connectedness of `CappedCylinder U`). -/
lemma exists_connected_open_nhd_cappedCylinder {U : Set P} (hU : IsOpen U)
    {O : Set (CappedCylinder U)} (hO : IsOpen O) {w : CappedCylinder U} (hw : w ∈ O) :
    ∃ W : Set (CappedCylinder U), IsOpen W ∧ w ∈ W ∧ W ⊆ O ∧ IsConnected W := by
  by_cases hint : w ∈ CappedInterior U
  · let e := chartAt (Euc 5) (⟨w, hint⟩ : CappedInterior U)
    have hO_int : IsOpen ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' O) :=
      hO.preimage continuous_subtype_val
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' O)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hO_int
    have hmem : e ⟨w, hint⟩ ∈ e.target ∩ e.symm ⁻¹' ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' O) :=
      ⟨e.map_source (mem_chart_source _ _), by
        change (e.symm (e ⟨w, hint⟩)).1 ∈ O
        rw [e.left_inv (mem_chart_source _ _)]; exact hw⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen _ hmem
    let B : Set (CappedInterior U) := e.symm '' Metric.ball (e ⟨w, hint⟩) r
    have hB_open_int : IsOpen B := by
      have hEq : B = e.source ∩ e ⁻¹' Metric.ball (e ⟨w, hint⟩) r := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨e.map_target (hr_sub hy).1, by rw [Set.mem_preimage, e.right_inv (hr_sub hy).1]; exact hy⟩
        · rintro ⟨hz_src, hz_b⟩
          exact ⟨e z, hz_b, e.left_inv hz_src⟩
      rw [hEq]
      exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    let W : Set (CappedCylinder U) := (Subtype.val : CappedInterior U → CappedCylinder U) '' B
    have hW_open : IsOpen W := (isOpen_cappedInterior U).isOpenMap_subtype_val B hB_open_int
    have hW_conn : IsConnected W := by
      have hball_conn : IsConnected (Metric.ball (e ⟨w, hint⟩) r) :=
        (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hr_pos)
      exact (hball_conn.image e.symm (e.continuousOn_symm.mono fun y hy => (hr_sub hy).1)).image
        Subtype.val continuous_subtype_val.continuousOn
    refine ⟨W, hW_open, ⟨⟨w, hint⟩, ⟨e ⟨w, hint⟩, Metric.mem_ball_self hr_pos, e.left_inv (mem_chart_source _ _)⟩, rfl⟩,
      ?_, hW_conn⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact (hr_sub hy).2
  · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hint
    rcases hint with ⟨x, rfl⟩ | ⟨u, rfl⟩
    · -- Bottom boundary `w = cappedBottom U x`
      have hO_prod : IsOpen (Subtype.val '' O : Set (P × unitInterval)) :=
        (isOpen_cappedCylinder hU).isOpenMap_subtype_val O hO
      have hmem0 : (x, (0 : unitInterval)) ∈ (Subtype.val '' O : Set (P × unitInterval)) :=
        ⟨cappedBottom U x, hw, rfl⟩
      obtain ⟨U_P, U_I, hUP_open, hUI_open, hxUP, h0UI, hprod_sub⟩ :=
        isOpen_prod_iff.mp hO_prod x 0 hmem0
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUI_open 0 h0UI
      let ε' : ℝ := min ε (1 / 2)
      have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
      let e4 := chartAt (Euc 4) x
      have hopen4 : IsOpen (e4.target ∩ e4.symm ⁻¹' U_P) :=
        e4.continuousOn_symm.isOpen_inter_preimage e4.open_target hUP_open
      have hmem4 : e4 x ∈ e4.target ∩ e4.symm ⁻¹' U_P :=
        ⟨e4.map_source (mem_chart_source _ _), by
          change e4.symm (e4 x) ∈ U_P; rw [e4.left_inv (mem_chart_source _ _)]; exact hxUP⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen4 _ hmem4
      let B4 : Set P := e4.symm '' Metric.ball (e4 x) r
      have hB4_open : IsOpen B4 := by
        have hEq : B4 = e4.source ∩ e4 ⁻¹' Metric.ball (e4 x) r := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨e4.map_target (hr_sub hy).1, by rw [Set.mem_preimage, e4.right_inv (hr_sub hy).1]; exact hy⟩
          · rintro ⟨hz_src, hz_b⟩
            exact ⟨e4 z, hz_b, e4.left_inv hz_src⟩
        rw [hEq]
        exact e4.continuousOn.isOpen_inter_preimage e4.open_source Metric.isOpen_ball
      let J : Set unitInterval := {t : unitInterval | (t : ℝ) < ε'}
      have hJ_open : IsOpen J := isOpen_lt continuous_subtype_val continuous_const
      let W : Set (CappedCylinder U) := {z : CappedCylinder U | z.1.1 ∈ B4 ∧ z.1.2 ∈ J}
      have hW_open : IsOpen W :=
        (hB4_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (hJ_open.preimage (continuous_snd.comp continuous_subtype_val))
      have hW_sub : W ⊆ O := by
        intro z hz
        have hz_UP : z.1.1 ∈ U_P := by rcases hz.1 with ⟨y, hy, hyEq⟩; rw [← hyEq]; exact (hr_sub hy).2
        have hz_UI : z.1.2 ∈ U_I := hε_sub (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
            abs_of_nonneg z.1.2.2.1]
          exact lt_of_lt_of_le hz.2 (min_le_left _ _))
        rcases hprod_sub ⟨hz_UP, hz_UI⟩ with ⟨z', hz'O, hz'Eq⟩
        exact Subtype.ext hz'Eq ▸ hz'O
      have hJ_conn : IsConnected J := by
        have hI : IsConnected (Set.Ico (0 : ℝ) ε') :=
          (convex_Ico 0 ε').isConnected ⟨0, le_rfl, hε'_pos⟩
        have hEq : J = Subtype.val ⁻¹' Set.Ico (0 : ℝ) ε' := by
          ext t; simp [J, t.2.1]
        have hmap : J = (fun r : Set.Ico (0 : ℝ) ε' =>
            (⟨r.1, r.2.1, le_trans r.2.2.le (by linarith [min_le_right ε (1 / 2 : ℝ)])⟩ : unitInterval)) ''
            Set.univ := by
          ext t; constructor
          · intro ht; exact ⟨⟨t.1, t.2.1, ht⟩, trivial, Subtype.ext rfl⟩
          · rintro ⟨r, _, rfl⟩; exact r.2.2
        rw [hmap]
        have : ConnectedSpace (Set.Ico (0 : ℝ) ε') := isConnected_iff_connectedSpace.mp hI
        exact isConnected_univ.image _ ((continuous_subtype_val).subtype_mk _).continuousOn
      have hB4_conn : IsConnected B4 :=
        ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hr_pos)).image
          e4.symm (e4.continuousOn_symm.mono fun y hy => (hr_sub hy).1)
      have hW_conn : IsConnected W := by
        let φ_emb : B4 × J → CappedCylinder U := fun p =>
          ⟨(p.1.1, p.2.1), Or.inl (show (p.2.1 : ℝ) < 1 by have hp : (p.2.1 : ℝ) < ε' := p.2.2; linarith [min_le_right ε (1 / 2 : ℝ)])⟩
        have hW_eq : W = φ_emb '' Set.univ := by
          ext z; constructor
          · intro hz; exact ⟨(⟨z.1.1, hz.1⟩, ⟨z.1.2, hz.2⟩), trivial, Subtype.ext (Prod.ext rfl rfl)⟩
          · rintro ⟨p, _, rfl⟩; exact ⟨p.1.2, p.2.2⟩
        rw [hW_eq]
        have : ConnectedSpace B4 := isConnected_iff_connectedSpace.mp hB4_conn
        have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
        exact isConnected_univ.image φ_emb
          (((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
      refine ⟨W, hW_open, ⟨⟨e4 x, Metric.mem_ball_self hr_pos, e4.left_inv (mem_chart_source _ _)⟩,
        by change (0 : ℝ) < ε'; exact hε'_pos⟩, hW_sub, hW_conn⟩
    · -- Top boundary `w = cappedTop U u`
      have hO_prod : IsOpen (Subtype.val '' O : Set (P × unitInterval)) :=
        (isOpen_cappedCylinder hU).isOpenMap_subtype_val O hO
      have hmem1 : (u.1, (1 : unitInterval)) ∈ (Subtype.val '' O : Set (P × unitInterval)) :=
        ⟨cappedTop U u, hw, rfl⟩
      obtain ⟨U_P, U_I, hUP_open, hUI_open, huUP, h1UI, hprod_sub⟩ :=
        isOpen_prod_iff.mp hO_prod u.1 1 hmem1
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUI_open 1 h1UI
      let ε' : ℝ := min ε (1 / 2)
      have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
      let e4 := chartAt (Euc 4) u.1
      have hopen4 : IsOpen (e4.target ∩ e4.symm ⁻¹' (U_P ∩ U)) :=
        e4.continuousOn_symm.isOpen_inter_preimage e4.open_target (hUP_open.inter hU)
      have hmem4 : e4 u.1 ∈ e4.target ∩ e4.symm ⁻¹' (U_P ∩ U) :=
        ⟨e4.map_source (mem_chart_source _ _), by
          change e4.symm (e4 u.1) ∈ U_P ∩ U; rw [e4.left_inv (mem_chart_source _ _)]; exact ⟨huUP, u.2⟩⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen4 _ hmem4
      let B4 : Set P := e4.symm '' Metric.ball (e4 u.1) r
      have hB4_open : IsOpen B4 := by
        have hEq : B4 = e4.source ∩ e4 ⁻¹' Metric.ball (e4 u.1) r := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨e4.map_target (hr_sub hy).1, by rw [Set.mem_preimage, e4.right_inv (hr_sub hy).1]; exact hy⟩
          · rintro ⟨hz_src, hz_b⟩
            exact ⟨e4 z, hz_b, e4.left_inv hz_src⟩
        rw [hEq]
        exact e4.continuousOn.isOpen_inter_preimage e4.open_source Metric.isOpen_ball
      let J : Set unitInterval := {t : unitInterval | 1 - ε' < (t : ℝ)}
      have hJ_open : IsOpen J := isOpen_lt continuous_const continuous_subtype_val
      let W : Set (CappedCylinder U) := {z : CappedCylinder U | z.1.1 ∈ B4 ∧ z.1.2 ∈ J}
      have hW_open : IsOpen W :=
        (hB4_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
          (hJ_open.preimage (continuous_snd.comp continuous_subtype_val))
      have hW_sub : W ⊆ O := by
        intro z hz
        have hz_UP : z.1.1 ∈ U_P := by rcases hz.1 with ⟨y, hy, hyEq⟩; rw [← hyEq]; exact (hr_sub hy).2.1
        have hz_UI : z.1.2 ∈ U_I := hε_sub (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr z.1.2.2.2)]
          have h1 : 1 - ε' < (z.1.2 : ℝ) := hz.2
          have h2 : ε' ≤ ε := min_le_left _ _
          linarith)
        rcases hprod_sub ⟨hz_UP, hz_UI⟩ with ⟨z', hz'O, hz'Eq⟩
        exact Subtype.ext hz'Eq ▸ hz'O
      have hJ_conn : IsConnected J := by
        have hI : IsConnected (Set.Ioc (1 - ε') (1 : ℝ)) :=
          (convex_Ioc (1 - ε') 1).isConnected ⟨1, by linarith, le_rfl⟩
        have hmap : J = (fun r : Set.Ioc (1 - ε') (1 : ℝ) =>
            (⟨r.1, by linarith [r.2.1, min_le_right ε (1 / 2 : ℝ)], r.2.2⟩ : unitInterval)) ''
            Set.univ := by
          ext t; constructor
          · intro ht; exact ⟨⟨t.1, ht, t.2.2⟩, trivial, Subtype.ext rfl⟩
          · rintro ⟨r, _, rfl⟩; exact r.2.1
        rw [hmap]
        have : ConnectedSpace (Set.Ioc (1 - ε') (1 : ℝ)) := isConnected_iff_connectedSpace.mp hI
        exact isConnected_univ.image _ ((continuous_subtype_val).subtype_mk _).continuousOn
      have hB4_conn : IsConnected B4 :=
        ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hr_pos)).image
          e4.symm (e4.continuousOn_symm.mono fun y hy => (hr_sub hy).1)
      have hB4_U : ∀ x' ∈ B4, x' ∈ U := by
        rintro _ ⟨y, hy, rfl⟩; exact (hr_sub hy).2.2
      have hW_conn : IsConnected W := by
        let φ_emb : B4 × J → CappedCylinder U := fun p =>
          ⟨(p.1.1, p.2.1), Or.inr (hB4_U p.1.1 p.1.2)⟩
        have hW_eq : W = φ_emb '' Set.univ := by
          ext z; constructor
          · intro hz; exact ⟨(⟨z.1.1, hz.1⟩, ⟨z.1.2, hz.2⟩), trivial, Subtype.ext (Prod.ext rfl rfl)⟩
          · rintro ⟨p, _, rfl⟩; exact ⟨p.1.2, p.2.2⟩
        rw [hW_eq]
        have : ConnectedSpace B4 := isConnected_iff_connectedSpace.mp hB4_conn
        have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
        exact isConnected_univ.image φ_emb
          (((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
      refine ⟨W, hW_open, ⟨⟨e4 u.1, Metric.mem_ball_self hr_pos, e4.left_inv (mem_chart_source _ _)⟩,
        by change 1 - ε' < (1 : ℝ); linarith⟩, hW_sub, hW_conn⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Local Connectedness & Finite Clopen Decomposition of Regular Slabs on `CappedCylinder U`**:
If `r_sm` is collar-independent on `V₀' ⊇ M₀`, `V₁' ⊇ M₁`, and `hi` (and `a` when `lo = some a`)
are simultaneously regular values of `r_sm` on `CappedInterior U`, `M₀ = P`, and `M₁ = U`, then EVERY
point `w ∈ S := { z | (∀ a ∈ lo, a ≤ r_sm z) ∧ r_sm z ≤ hi }` has a **connected** open neighborhood
in `S` — hence every `connectedComponentIn S w` is **open** (and closed) in `S`! -/
lemma isOpen_connectedComponentIn_regular_slab
    {U : Set P} (hU : IsOpen U) {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm)
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U))
    (hr_top_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
      (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)))
    {V₀' V₁' : Set (CappedCylinder U)} (hV₀'_open : IsOpen V₀') (hV₁'_open : IsOpen V₁')
    (hM₀_V₀' : Set.range (cappedBottom U) ⊆ V₀') (hM₁_V₁' : Set.range (cappedTop U) ⊆ V₁')
    (hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1))
    (hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩))
    {lo : Option ℝ} {hi : ℝ}
    (hlo_lt : ∀ a ∈ lo, a < hi)
    (hreg_int : ∀ c : ℝ, (c ∈ lo ∨ c = hi) → ∀ w : CappedInterior U, r_sm w.1 = c →
      ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w)
    (hreg_bot : ∀ c : ℝ, (c ∈ lo ∨ c = hi) → ∀ x : P, r_sm (cappedBottom U x) = c →
      ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x)
    (hreg_top : ∀ c : ℝ, (c ∈ lo ∨ c = hi) → ∀ u : (⟨U, hU⟩ : TopologicalSpace.Opens P),
      r_sm (cappedTop U u) = c →
      ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u)
    (w : CappedCylinder U)
    (hw : w ∈ {z : CappedCylinder U | (∀ a ∈ lo, a ≤ r_sm z) ∧ r_sm z ≤ hi}) :
    ∃ W : Set (CappedCylinder U), IsOpen W ∧ w ∈ W ∧
      IsConnected (W ∩ {z : CappedCylinder U | (∀ a ∈ lo, a ≤ r_sm z) ∧ r_sm z ≤ hi}) := by
  let S : Set (CappedCylinder U) := {z | (∀ a ∈ lo, a ≤ r_sm z) ∧ r_sm z ≤ hi}
  -- Helper: given a boundary value `c` (`c ∈ lo ∨ c = hi`), build a connected half-ball neighborhood.
  have hbdry_nhd : ∀ (c : ℝ) (hc : c ∈ lo ∨ c = hi) (hside : Bool),
      r_sm w = c →
      (if hside then ∀ a ∈ lo, a < c else c < hi) →
      ∃ W : Set (CappedCylinder U), IsOpen W ∧ w ∈ W ∧
        (∀ z ∈ W, (if hside then (∀ a ∈ lo, a < r_sm z) else r_sm z < hi)) ∧
        IsConnected (W ∩ {z | if hside then r_sm z ≤ c else c ≤ r_sm z}) := by
    intro c hc hside hrw hstrict
    let O_opp : Set (CappedCylinder U) :=
      if hside then
        match lo with
        | none => Set.univ
        | some a => {z | a < r_sm z}
      else {z | r_sm z < hi}
    have hOopp_open : IsOpen O_opp := by
      dsimp only [O_opp]; split_ifs
      · cases lo with
        | none => exact isOpen_univ
        | some a => exact isOpen_lt continuous_const hr_cont
      · exact isOpen_lt hr_cont continuous_const
    have hw_Oopp : w ∈ O_opp := by
      dsimp only [O_opp]; split_ifs with hs
      · cases lo with
        | none => trivial
        | some a =>
          change a < r_sm w; rw [hrw]
          have hst : ∀ a' ∈ (some a : Option ℝ), a' < c := by simpa [hs] using hstrict
          exact hst a rfl
      · change r_sm w < hi; rw [hrw]; simpa [hs] using hstrict
    have hOopp_imp : ∀ z ∈ O_opp, (if hside then (∀ a ∈ lo, a < r_sm z) else r_sm z < hi) := by
      intro z hz; dsimp only [O_opp] at hz; split_ifs at hz ⊢
      · cases lo with
        | none => intro _ ha; exact (Option.not_mem_none _ ha).elim
        | some a => intro a' ha'; cases ha'; exact hz
      · exact hz
    by_cases hint : w ∈ CappedInterior U
    · obtain ⟨ψ, hw_src, hψ_sm, hψs_sm, hψ_r⟩ :=
        @exists_smooth_regular_flowbox_chart 4 (CappedInterior U) _
          (inferInstanceAs (ChartedSpace (Euc 5) (CappedInterior U)))
          (inferInstanceAs (IsManifold (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U)))
          (r_sm ∘ Subtype.val) hr_int_sm ⟨w, hint⟩ (hreg_int c hc ⟨w, hint⟩ hrw)
      have hopen : IsOpen (ψ.target ∩ ψ.symm ⁻¹' ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' O_opp)) :=
        ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (hOopp_open.preimage continuous_subtype_val)
      have hmem : ψ ⟨w, hint⟩ ∈ ψ.target ∩ ψ.symm ⁻¹' ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' O_opp) :=
        ⟨ψ.map_source hw_src, by
          change (ψ.symm (ψ ⟨w, hint⟩)).1 ∈ O_opp; rw [ψ.left_inv hw_src]; exact hw_Oopp⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen _ hmem
      let B_int : Set (CappedInterior U) := ψ.symm '' Metric.ball (ψ ⟨w, hint⟩) r
      have hB_open_int : IsOpen B_int := by
        have hEq : B_int = ψ.source ∩ ψ ⁻¹' Metric.ball (ψ ⟨w, hint⟩) r := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨ψ.map_target (hr_sub hy).1, by rw [Set.mem_preimage, ψ.right_inv (hr_sub hy).1]; exact hy⟩
          · rintro ⟨hz_src, hz_b⟩; exact ⟨ψ z, hz_b, ψ.left_inv hz_src⟩
        rw [hEq]; exact ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
      let W : Set (CappedCylinder U) := (Subtype.val : CappedInterior U → CappedCylinder U) '' B_int
      have hW_open : IsOpen W := (isOpen_cappedInterior U).isOpenMap_subtype_val B_int hB_open_int
      have hW_Oopp : W ⊆ O_opp := by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact (hr_sub hy).2
      let H : Set (Euc 5) :=
        Metric.ball (ψ ⟨w, hint⟩) r ∩ {y : Euc 5 | if hside then y (Fin.last 4) ≤ c else c ≤ y (Fin.last 4)}
      have hH_conv : Convex ℝ H := by
        refine (convex_ball _ _).inter ?_
        split_ifs
        · exact convex_halfSpace_le (EuclideanSpace.proj (Fin.last 4) : Euc 5 →L[ℝ] ℝ).isLinear _
        · exact convex_halfSpace_ge (EuclideanSpace.proj (Fin.last 4) : Euc 5 →L[ℝ] ℝ).isLinear _
      have hH_ne : H.Nonempty := by
        refine ⟨ψ ⟨w, hint⟩, Metric.mem_ball_self hr_pos, ?_⟩
        have hval : ψ ⟨w, hint⟩ (Fin.last 4) = c := by
          have := hψ_r (ψ ⟨w, hint⟩) (ψ.map_source hw_src)
          rw [ψ.left_inv hw_src] at this; exact this.symm.trans hrw
        change if hside then ψ ⟨w, hint⟩ (Fin.last 4) ≤ c else c ≤ ψ ⟨w, hint⟩ (Fin.last 4)
        rw [hval]; split_ifs <;> exact le_rfl
      have hWH_eq : W ∩ {z | if hside then r_sm z ≤ c else c ≤ r_sm z} =
          (fun y => (ψ.symm y).1) '' H := by
        ext z; constructor
        · rintro ⟨⟨z', ⟨y, hy, rfl⟩, rfl⟩, hzc⟩
          refine ⟨y, ⟨hy, ?_⟩, rfl⟩
          have hr_eq : r_sm (ψ.symm y).1 = y (Fin.last 4) := hψ_r y (hr_sub hy).1
          have hzc' : if hside then r_sm (ψ.symm y).1 ≤ c else c ≤ r_sm (ψ.symm y).1 := hzc
          change if hside then y (Fin.last 4) ≤ c else c ≤ y (Fin.last 4)
          simpa only [hr_eq] using hzc'
        · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
          have hr_eq : r_sm (ψ.symm y).1 = y (Fin.last 4) := hψ_r y (hr_sub hy).1
          have hyc' : if hside then y (Fin.last 4) ≤ c else c ≤ y (Fin.last 4) := hyc
          refine ⟨⟨ψ.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
          change if hside then r_sm (ψ.symm y).1 ≤ c else c ≤ r_sm (ψ.symm y).1
          simpa only [hr_eq] using hyc'
      refine ⟨W, hW_open, ⟨⟨w, hint⟩, ⟨ψ ⟨w, hint⟩, Metric.mem_ball_self hr_pos, ψ.left_inv hw_src⟩, rfl⟩,
        fun z hz => hOopp_imp z (hW_Oopp hz), ?_⟩
      rw [hWH_eq]
      exact (hH_conv.isConnected hH_ne).image (fun y => (ψ.symm y).1)
        (continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono fun y hy => (hr_sub hy.1).1))
    · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hint
      rcases hint with ⟨x, hxEq⟩ | ⟨u, huEq⟩
      · -- Bottom boundary `w = cappedBottom U x`
        subst hxEq
        obtain ⟨ψ₄, hx_src, hψ_sm, hψs_sm, hψ_r⟩ :=
          exists_smooth_regular_flowbox_chart hr_bot_sm (hreg_bot c hc x hrw)
        have hO_int : IsOpen (V₀' ∩ O_opp) := hV₀'_open.inter hOopp_open
        have hO_prod : IsOpen (Subtype.val '' (V₀' ∩ O_opp) : Set (P × unitInterval)) :=
          (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ hO_int
        obtain ⟨U_P, U_I, hUP_open, hUI_open, hxUP, h0UI, hprod_sub⟩ :=
          isOpen_prod_iff.mp hO_prod x 0 ⟨cappedBottom U x, ⟨hM₀_V₀' ⟨x, rfl⟩, hw_Oopp⟩, rfl⟩
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUI_open 0 h0UI
        let ε' : ℝ := min ε (1 / 2)
        have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
        have hopen4 : IsOpen (ψ₄.target ∩ ψ₄.symm ⁻¹' U_P) :=
          ψ₄.continuousOn_symm.isOpen_inter_preimage ψ₄.open_target hUP_open
        have hmem4 : ψ₄ x ∈ ψ₄.target ∩ ψ₄.symm ⁻¹' U_P :=
          ⟨ψ₄.map_source hx_src, by change ψ₄.symm (ψ₄ x) ∈ U_P; rw [ψ₄.left_inv hx_src]; exact hxUP⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen4 _ hmem4
        let B4 : Set P := ψ₄.symm '' Metric.ball (ψ₄ x) r
        have hB4_open : IsOpen B4 := by
          have hEq : B4 = ψ₄.source ∩ ψ₄ ⁻¹' Metric.ball (ψ₄ x) r := by
            ext z; constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨ψ₄.map_target (hr_sub hy).1, by rw [Set.mem_preimage, ψ₄.right_inv (hr_sub hy).1]; exact hy⟩
            · rintro ⟨hz_src, hz_b⟩; exact ⟨ψ₄ z, hz_b, ψ₄.left_inv hz_src⟩
          rw [hEq]; exact ψ₄.continuousOn.isOpen_inter_preimage ψ₄.open_source Metric.isOpen_ball
        let J : Set unitInterval := {t : unitInterval | (t : ℝ) < ε'}
        have hJ_open : IsOpen J := isOpen_lt continuous_subtype_val continuous_const
        let W : Set (CappedCylinder U) := {z : CappedCylinder U | z.1.1 ∈ B4 ∧ z.1.2 ∈ J}
        have hW_open : IsOpen W :=
          (hB4_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
            (hJ_open.preimage (continuous_snd.comp continuous_subtype_val))
        have hW_VO : W ⊆ V₀' ∩ O_opp := fun z hz => by
          have hz_UP : z.1.1 ∈ U_P := by rcases hz.1 with ⟨y, hy, hyEq⟩; rw [← hyEq]; exact (hr_sub hy).2
          have hz_UI : z.1.2 ∈ U_I := hε_sub (by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
              abs_of_nonneg z.1.2.2.1]
            exact lt_of_lt_of_le hz.2 (min_le_left _ _))
          rcases hprod_sub ⟨hz_UP, hz_UI⟩ with ⟨z', hz', hz'Eq⟩
          exact Subtype.ext hz'Eq ▸ hz'
        let H4 : Set (Euc 4) :=
          Metric.ball (ψ₄ x) r ∩ {y : Euc 4 | if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3)}
        have hH4_conv : Convex ℝ H4 := by
          refine (convex_ball _ _).inter ?_
          split_ifs
          · exact convex_halfSpace_le (EuclideanSpace.proj (Fin.last 3) : Euc 4 →L[ℝ] ℝ).isLinear _
          · exact convex_halfSpace_ge (EuclideanSpace.proj (Fin.last 3) : Euc 4 →L[ℝ] ℝ).isLinear _
        have hH4_ne : H4.Nonempty := by
          refine ⟨ψ₄ x, Metric.mem_ball_self hr_pos, ?_⟩
          have hval : ψ₄ x (Fin.last 3) = c := by
            have := hψ_r (ψ₄ x) (ψ₄.map_source hx_src)
            rw [ψ₄.left_inv hx_src] at this; exact this.symm.trans hrw
          change if hside then ψ₄ x (Fin.last 3) ≤ c else c ≤ ψ₄ x (Fin.last 3)
          rw [hval]; split_ifs <;> exact le_rfl
        have hH4_conn : IsConnected H4 := hH4_conv.isConnected hH4_ne
        have hJ_conn : IsConnected J := by
          have hI : IsConnected (Set.Ico (0 : ℝ) ε') :=
            (convex_Ico 0 ε').isConnected ⟨0, le_rfl, hε'_pos⟩
          have hmap : J = (fun r : Set.Ico (0 : ℝ) ε' =>
              (⟨r.1, r.2.1, le_trans r.2.2.le (by linarith [min_le_right ε (1 / 2 : ℝ)])⟩ : unitInterval)) ''
              Set.univ := by
            ext t; constructor
            · intro ht; exact ⟨⟨t.1, t.2.1, ht⟩, trivial, Subtype.ext rfl⟩
            · rintro ⟨r, _, rfl⟩; exact r.2.2
          rw [hmap]
          have : ConnectedSpace (Set.Ico (0 : ℝ) ε') := isConnected_iff_connectedSpace.mp hI
          exact isConnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn
        let φ_emb : H4 × J → CappedCylinder U := fun p =>
          ⟨(ψ₄.symm p.1.1, p.2.1), Or.inl (show (p.2.1 : ℝ) < 1 by have hp : (p.2.1 : ℝ) < ε' := p.2.2; linarith [min_le_right ε (1 / 2 : ℝ)])⟩
        have hWH_eq : W ∩ {z | if hside then r_sm z ≤ c else c ≤ r_sm z} = φ_emb '' Set.univ := by
          ext z; constructor
          · rintro ⟨hzW, hzc⟩
            rcases hzW.1 with ⟨y, hy, hyEq⟩
            have hr_eq : r_sm z = y (Fin.last 3) := by
              rw [hr_indep_bot z (hW_VO hzW).1, ← hyEq]; exact hψ_r y (hr_sub hy).1
            have hzc' : if hside then r_sm z ≤ c else c ≤ r_sm z := hzc
            refine ⟨(⟨y, hy, ?_⟩, ⟨z.1.2, hzW.2⟩), trivial, Subtype.ext (Prod.ext hyEq rfl)⟩
            change if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3)
            simpa only [hr_eq] using hzc'
          · rintro ⟨⟨⟨y, hy, hyc⟩, ⟨t, ht⟩⟩, _, rfl⟩
            have hzW : φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩) ∈ W := ⟨⟨y, hy, rfl⟩, ht⟩
            have hr_eq : r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩)) = y (Fin.last 3) := by
              rw [hr_indep_bot _ (hW_VO hzW).1]; exact hψ_r y (hr_sub hy).1
            have hyc' : if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3) := hyc
            refine ⟨hzW, ?_⟩
            change if hside then r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩)) ≤ c else c ≤ r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩))
            simpa only [hr_eq] using hyc'
        refine ⟨W, hW_open, ⟨⟨ψ₄ x, Metric.mem_ball_self hr_pos, ψ₄.left_inv hx_src⟩,
          by change (0 : ℝ) < ε'; exact hε'_pos⟩, fun z hz => hOopp_imp z (hW_VO hz).2, ?_⟩
        rw [hWH_eq]
        have : ConnectedSpace H4 := isConnected_iff_connectedSpace.mp hH4_conn
        have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
        have hψs_cont : Continuous (fun p : H4 => ψ₄.symm p.1) :=
          continuousOn_iff_continuous_domRestrict.mp (ψ₄.continuousOn_symm.mono fun y hy => (hr_sub hy.1).1)
        exact isConnected_univ.image φ_emb
          (((hψs_cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
      · -- Top boundary `w = cappedTop U u`
        subst huEq
        let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
        let u_op : Uopen := ⟨u.1, u.2⟩
        obtain ⟨ψ₄, hu_src, hψ_sm, hψs_sm, hψ_r⟩ :=
          exists_smooth_regular_flowbox_chart hr_top_sm (hreg_top c hc u_op hrw)
        have hO_int : IsOpen (V₁' ∩ O_opp) := hV₁'_open.inter hOopp_open
        have hO_prod : IsOpen (Subtype.val '' (V₁' ∩ O_opp) : Set (P × unitInterval)) :=
          (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ hO_int
        obtain ⟨U_P, U_I, hUP_open, hUI_open, huUP, h1UI, hprod_sub⟩ :=
          isOpen_prod_iff.mp hO_prod u.1 1 ⟨cappedTop U u, ⟨hM₁_V₁' ⟨u, rfl⟩, hw_Oopp⟩, rfl⟩
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUI_open 1 h1UI
        let ε' : ℝ := min ε (1 / 2)
        have hε'_pos : 0 < ε' := lt_min hε_pos (by norm_num)
        have hopen4 : IsOpen (ψ₄.target ∩ ψ₄.symm ⁻¹' ((Subtype.val : Uopen → P) ⁻¹' U_P)) :=
          ψ₄.continuousOn_symm.isOpen_inter_preimage ψ₄.open_target (hUP_open.preimage continuous_subtype_val)
        have hmem4 : ψ₄ u_op ∈ ψ₄.target ∩ ψ₄.symm ⁻¹' ((Subtype.val : Uopen → P) ⁻¹' U_P) :=
          ⟨ψ₄.map_source hu_src, by
            change (ψ₄.symm (ψ₄ u_op)).1 ∈ U_P; rw [ψ₄.left_inv hu_src]; exact huUP⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen4 _ hmem4
        let B4_op : Set Uopen := ψ₄.symm '' Metric.ball (ψ₄ u_op) r
        have hB4_op_open : IsOpen B4_op := by
          have hEq : B4_op = ψ₄.source ∩ ψ₄ ⁻¹' Metric.ball (ψ₄ u_op) r := by
            ext z; constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨ψ₄.map_target (hr_sub hy).1, by rw [Set.mem_preimage, ψ₄.right_inv (hr_sub hy).1]; exact hy⟩
            · rintro ⟨hz_src, hz_b⟩; exact ⟨ψ₄ z, hz_b, ψ₄.left_inv hz_src⟩
          rw [hEq]; exact ψ₄.continuousOn.isOpen_inter_preimage ψ₄.open_source Metric.isOpen_ball
        let B4 : Set P := (Subtype.val : Uopen → P) '' B4_op
        have hB4_open : IsOpen B4 := hU.isOpenMap_subtype_val B4_op hB4_op_open
        let J : Set unitInterval := {t : unitInterval | 1 - ε' < (t : ℝ)}
        have hJ_open : IsOpen J := isOpen_lt continuous_const continuous_subtype_val
        let W : Set (CappedCylinder U) := {z : CappedCylinder U | z.1.1 ∈ B4 ∧ z.1.2 ∈ J}
        have hW_open : IsOpen W :=
          (hB4_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
            (hJ_open.preimage (continuous_snd.comp continuous_subtype_val))
        have hW_VO : W ⊆ V₁' ∩ O_opp := fun z hz => by
          have hz_UP : z.1.1 ∈ U_P := by
            rcases hz.1 with ⟨v, ⟨y, hy, rfl⟩, hvEq⟩; rw [← hvEq]; exact (hr_sub hy).2
          have hz_UI : z.1.2 ∈ U_I := hε_sub (by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr z.1.2.2.2)]
            have h1 : 1 - ε' < (z.1.2 : ℝ) := hz.2
            have h2 : ε' ≤ ε := min_le_left _ _
            linarith)
          rcases hprod_sub ⟨hz_UP, hz_UI⟩ with ⟨z', hz', hz'Eq⟩
          exact Subtype.ext hz'Eq ▸ hz'
        let H4 : Set (Euc 4) :=
          Metric.ball (ψ₄ u_op) r ∩ {y : Euc 4 | if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3)}
        have hH4_conv : Convex ℝ H4 := by
          refine (convex_ball _ _).inter ?_
          split_ifs
          · exact convex_halfSpace_le (EuclideanSpace.proj (Fin.last 3) : Euc 4 →L[ℝ] ℝ).isLinear _
          · exact convex_halfSpace_ge (EuclideanSpace.proj (Fin.last 3) : Euc 4 →L[ℝ] ℝ).isLinear _
        have hH4_ne : H4.Nonempty := by
          refine ⟨ψ₄ u_op, Metric.mem_ball_self hr_pos, ?_⟩
          have hval : ψ₄ u_op (Fin.last 3) = c := by
            have := hψ_r (ψ₄ u_op) (ψ₄.map_source hu_src)
            rw [ψ₄.left_inv hu_src] at this; exact this.symm.trans hrw
          change if hside then ψ₄ u_op (Fin.last 3) ≤ c else c ≤ ψ₄ u_op (Fin.last 3)
          rw [hval]; split_ifs <;> exact le_rfl
        have hH4_conn : IsConnected H4 := hH4_conv.isConnected hH4_ne
        have hJ_conn : IsConnected J := by
          have hI : IsConnected (Set.Ioc (1 - ε') (1 : ℝ)) :=
            (convex_Ioc (1 - ε') 1).isConnected ⟨1, by linarith, le_rfl⟩
          have hmap : J = (fun r : Set.Ioc (1 - ε') (1 : ℝ) =>
              (⟨r.1, by linarith [r.2.1, min_le_right ε (1 / 2 : ℝ)], r.2.2⟩ : unitInterval)) ''
              Set.univ := by
            ext t; constructor
            · intro ht; exact ⟨⟨t.1, ht, t.2.2⟩, trivial, Subtype.ext rfl⟩
            · rintro ⟨r, _, rfl⟩; exact r.2.1
          rw [hmap]
          have : ConnectedSpace (Set.Ioc (1 - ε') (1 : ℝ)) := isConnected_iff_connectedSpace.mp hI
          exact isConnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn
        let φ_emb : H4 × J → CappedCylinder U := fun p =>
          ⟨((ψ₄.symm p.1.1).1, p.2.1), Or.inr (ψ₄.symm p.1.1).2⟩
        have hWH_eq : W ∩ {z | if hside then r_sm z ≤ c else c ≤ r_sm z} = φ_emb '' Set.univ := by
          ext z; constructor
          · rintro ⟨hzW, hzc⟩
            rcases hzW.1 with ⟨v, ⟨y, hy, rfl⟩, hvEq⟩
            have hzU : z.1.1 ∈ U := hvEq ▸ (ψ₄.symm y).2
            have hr_eq : r_sm z = y (Fin.last 3) := by
              rw [hr_indep_top z (hW_VO hzW).1 hzU]
              have hv_eq : (⟨z.1.1, hzU⟩ : U) = ⟨(ψ₄.symm y).1, (ψ₄.symm y).2⟩ := Subtype.ext hvEq.symm
              rw [hv_eq]; exact hψ_r y (hr_sub hy).1
            have hzc' : if hside then r_sm z ≤ c else c ≤ r_sm z := hzc
            refine ⟨(⟨y, hy, ?_⟩, ⟨z.1.2, hzW.2⟩), trivial, Subtype.ext (Prod.ext hvEq rfl)⟩
            change if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3)
            simpa only [hr_eq] using hzc'
          · rintro ⟨⟨⟨y, hy, hyc⟩, ⟨t, ht⟩⟩, _, rfl⟩
            have hzW : φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩) ∈ W := ⟨⟨ψ₄.symm y, ⟨y, hy, rfl⟩, rfl⟩, ht⟩
            have hr_eq : r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩)) = y (Fin.last 3) := by
              rw [hr_indep_top _ (hW_VO hzW).1 (ψ₄.symm y).2]; exact hψ_r y (hr_sub hy).1
            have hyc' : if hside then y (Fin.last 3) ≤ c else c ≤ y (Fin.last 3) := hyc
            refine ⟨hzW, ?_⟩
            change if hside then r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩)) ≤ c else c ≤ r_sm (φ_emb (⟨y, hy, hyc⟩, ⟨t, ht⟩))
            simpa only [hr_eq] using hyc'
        refine ⟨W, hW_open, ⟨⟨u_op, ⟨ψ₄ u_op, Metric.mem_ball_self hr_pos, ψ₄.left_inv hu_src⟩, rfl⟩,
          by change 1 - ε' < (1 : ℝ); linarith⟩, fun z hz => hOopp_imp z (hW_VO hz).2, ?_⟩
        rw [hWH_eq]
        have : ConnectedSpace H4 := isConnected_iff_connectedSpace.mp hH4_conn
        have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
        have hψs_cont : Continuous (fun p : H4 => (ψ₄.symm p.1).1) :=
          continuous_subtype_val.comp
            (continuousOn_iff_continuous_domRestrict.mp (ψ₄.continuousOn_symm.mono fun y hy => (hr_sub hy.1).1))
        exact isConnected_univ.image φ_emb
          (((hψs_cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
  -- Dispatch on whether `r_sm w = hi`, `r_sm w ∈ lo`, or strictly interior!
  by_cases hhi : r_sm w = hi
  · obtain ⟨W, hW_open, hwW, hW_lo, hW_conn⟩ := hbdry_nhd hi (Or.inr rfl) true hhi hlo_lt
    refine ⟨W, hW_open, hwW, ?_⟩
    have hEq : W ∩ S = W ∩ {z | r_sm z ≤ hi} := by
      ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a ha => (hW_lo z h1 a ha).le, h2⟩⟩
    rw [hEq]; exact hW_conn
  · by_cases hlo_eq : ∃ a ∈ lo, r_sm w = a
    · rcases hlo_eq with ⟨a, ha_mem, hrwa⟩
      obtain ⟨W, hW_open, hwW, hW_hi, hW_conn⟩ :=
        hbdry_nhd a (Or.inl ha_mem) false hrwa (hlo_lt a ha_mem)
      refine ⟨W, hW_open, hwW, ?_⟩
      have hEq : W ∩ S = W ∩ {z | a ≤ r_sm z} := by
        ext z; refine ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.1 a ha_mem⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_, (hW_hi z h1).le⟩⟩
        intro a' ha'
        have ha_eq : a' = a := Option.some.inj (by rw [← ha', ha_mem])
        exact ha_eq ▸ h2
      rw [hEq]; exact hW_conn
    · -- Strictly interior: `∀ a ∈ lo, a < r_sm w` and `r_sm w < hi`.
      let O_int : Set (CappedCylinder U) :=
        {z | (∀ a ∈ lo, a < r_sm z) ∧ r_sm z < hi}
      have hOint_open : IsOpen O_int := by
        refine IsOpen.inter (s := {z : CappedCylinder U | ∀ a ∈ lo, a < r_sm z}) ?_ (isOpen_lt hr_cont continuous_const)
        cases lo with
        | none =>
          have hEq : {z : CappedCylinder U | ∀ a ∈ (none : Option ℝ), a < r_sm z} = Set.univ := by ext z; simp
          change IsOpen {z : CappedCylinder U | ∀ a ∈ (none : Option ℝ), a < r_sm z}
          rw [hEq]; exact isOpen_univ
        | some a =>
          have hEq : {z : CappedCylinder U | ∀ a' ∈ (some a : Option ℝ), a' < r_sm z} = {z | a < r_sm z} := by
            ext z; simp
          change IsOpen {z : CappedCylinder U | ∀ a' ∈ (some a : Option ℝ), a' < r_sm z}
          rw [hEq]; exact isOpen_lt continuous_const hr_cont
      have hw_Oint : w ∈ O_int := ⟨fun a ha => lt_of_le_of_ne (hw.1 a ha) fun h => hlo_eq ⟨a, ha, h.symm⟩,
        lt_of_le_of_ne hw.2 hhi⟩
      obtain ⟨W, hW_open, hwW, hW_sub, hW_conn⟩ :=
        exists_connected_open_nhd_cappedCylinder hU hOint_open hw_Oint
      have hEq : W ∩ S = W := Set.inter_eq_left.mpr fun z hz =>
        ⟨fun a ha => ((hW_sub hz).1 a ha).le, (hW_sub hz).2.le⟩
      exact ⟨W, hW_open, hwW, by rw [hEq]; exact hW_conn⟩

/-- Finite clopen decomposition of any compact locally-connected subset `S` of a space `X`:
if every `w ∈ S` has an open neighborhood `W` with `W ∩ S` connected, then every connected
component of `S` is clopen & compact in `S`, and `S` has finitely many connected components! -/
lemma finite_clopen_components_of_local_connected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS_cpt : IsCompact S)
    (hloc : ∀ w ∈ S, ∃ W : Set X, IsOpen W ∧ w ∈ W ∧ IsConnected (W ∩ S)) :
    (∀ w ∈ S, IsCompact (connectedComponentIn S w) ∧
      ∃ O : Set X, IsOpen O ∧ O ∩ S = connectedComponentIn S w) ∧
    ∃ F : Finset (Set X),
      (∀ C ∈ F, ∃ w ∈ S, C = connectedComponentIn S w) ∧
      (∀ w ∈ S, connectedComponentIn S w ∈ F) := by
  classical
  have hcomp_open : ∀ w ∈ S, ∃ O : Set X, IsOpen O ∧ O ∩ S = connectedComponentIn S w := by
    intro w hw
    let C := connectedComponentIn S w
    have hnhd : ∀ z ∈ C, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ W ∩ S ⊆ C := by
      intro z hz
      have hzS : z ∈ S := connectedComponentIn_subset S w hz
      obtain ⟨W, hW_open, hzW, hW_conn⟩ := hloc z hzS
      refine ⟨W, hW_open, hzW, ?_⟩
      have hC_eq : C = connectedComponentIn S z := connectedComponentIn_eq hz
      rw [hC_eq]
      exact hW_conn.isPreconnected.subset_connectedComponentIn ⟨hzW, hzS⟩ Set.inter_subset_right
    choose W_z hWz_open hz_Wz hWz_sub using fun z : C => hnhd z.1 z.2
    refine ⟨⋃ z : C, W_z z, isOpen_iUnion hWz_open, ?_⟩
    ext x; constructor
    · rintro ⟨hxU, hxS⟩
      rcases Set.mem_iUnion.mp hxU with ⟨z, hxz⟩
      exact hWz_sub z ⟨hxz, hxS⟩
    · intro hxC
      exact ⟨Set.mem_iUnion.mpr ⟨⟨x, hxC⟩, hz_Wz ⟨x, hxC⟩⟩, connectedComponentIn_subset S w hxC⟩
  have hcomp_closed : ∀ w ∈ S, IsCompact (connectedComponentIn S w) := by
    intro w hw
    have hcl_in : IsClosed {x : S | x.1 ∈ connectedComponentIn S w} := by
      rw [← isOpen_compl_iff]
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨Ox, hOx_open, hOx_eq⟩ := hcomp_open x.1 x.2
      refine ⟨Subtype.val ⁻¹' Ox, fun y hy hmem => ?_, hOx_open.preimage continuous_subtype_val,
        by change x.1 ∈ Ox; exact (hOx_eq ▸ mem_connectedComponentIn x.2).1⟩
      have hy_comp : y.1 ∈ connectedComponentIn S x.1 := hOx_eq ▸ ⟨hy, y.2⟩
      have heq : connectedComponentIn S w = connectedComponentIn S x.1 :=
        (connectedComponentIn_eq hmem).trans (connectedComponentIn_eq hy_comp).symm
      exact hx (heq ▸ mem_connectedComponentIn x.2)
    have himg : connectedComponentIn S w = Subtype.val '' {x : S | x.1 ∈ connectedComponentIn S w} := by
      ext z; constructor
      · intro hz; exact ⟨⟨z, connectedComponentIn_subset S w hz⟩, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [himg]
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_cpt
    exact hcl_in.isCompact.image continuous_subtype_val
  choose O_w hOw_open hOw_eq using fun x : S => hcomp_open x.1 x.2
  obtain ⟨t, ht_cov⟩ := hS_cpt.elim_finite_subcover O_w hOw_open fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hOw_eq ⟨x, hx⟩ ▸ mem_connectedComponentIn hx).1⟩
  refine ⟨fun w hw => ⟨hcomp_closed w hw, hcomp_open w hw⟩,
    t.image (fun x : S => connectedComponentIn S x.1), ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · intro w hw
    have hw_cov := ht_cov hw
    rw [Set.mem_iUnion₂] at hw_cov
    rcases hw_cov with ⟨x, hx_t, hwx⟩
    have hmem : w ∈ connectedComponentIn S x.1 := hOw_eq x ▸ ⟨hwx, hw⟩
    rw [← connectedComponentIn_eq hmem]
    exact Finset.mem_image.mpr ⟨x, hx_t, rfl⟩

/-- **Collar-Independent Smooth Bump for a Locally Finite Family of Disjoint Compact Sets in Open Sets**:
Given a locally finite family of pairwise-disjoint compact sets `K m ⊆ O m` (`O m` open, locally finite
in `CappedCylinder U`), constructs ONE global pair of shrunk open collars `V₀'' ⊇ M₀`, `V₁'' ⊇ M₁`
and a family of `C^∞` bumps `ρ m : CappedCylinder U → [0, 1]` such that for EVERY `m : ℕ`:
- `ρ m = 1` on `K m`,
- `ρ m = 0` outside `O m`,
- `ρ m` is **identically independent of `t`** on `V₀''` AND on `V₁''`! -/
lemma exists_collar_independent_bump_family_cappedCylinder
    {U : Set P} (hU : IsOpen U)
    {V₀' V₁' : Set (CappedCylinder U)} (hV₀'_open : IsOpen V₀') (hV₁'_open : IsOpen V₁')
    (hV₀₁'_disj : Disjoint V₀' V₁')
    (hM₀_V₀' : Set.range (cappedBottom U) ⊆ V₀') (hM₁_V₁' : Set.range (cappedTop U) ⊆ V₁')
    (hV₁'_O₁ : V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U})
    {ι : Type*}
    {K O : ι → Set (CappedCylinder U)}
    (hK_cpt : ∀ i, IsCompact (K i)) (hO_open : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i)
    (hO_lf : LocallyFinite O) :
    let _ := cappedChartedSpace hU
    ∃ (V₀'' V₁'' : Set (CappedCylinder U)) (ρ : ι → CappedCylinder U → ℝ),
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ V₀'' ⊆ V₀' ∧ V₁'' ⊆ V₁' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧ Set.range (cappedTop U) ⊆ V₁'' ∧
      (∀ i, ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i w, ρ i w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ w ∈ K i, ρ i w = 1) ∧
      (∀ i, ∀ w ∉ O i, ρ i w = 0) ∧
      (∀ i, ∀ w ∈ V₀'', ρ i w = ρ i (cappedBottom U w.1.1)) ∧
      (∀ i, ∀ w ∈ V₁'', ∀ hwU : w.1.1 ∈ U, ρ i w = ρ i (cappedTop U ⟨w.1.1, hwU⟩)) := by
  classical
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  -- Step 1: Boundary bumps `ρ₀ i` on `P` and `ρ₁ i` on `Uopen` for each `i`.
  have hbot_bump : ∀ i : ι, ∃ (ρ₀ : P → ℝ) (W₀ K₀ : Set P),
      IsOpen W₀ ∧ (cappedBottom U ⁻¹' K i) ⊆ W₀ ∧ IsCompact K₀ ∧ K₀ ⊆ (cappedBottom U ⁻¹' O i) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ ρ₀ ∧ (∀ x, ρ₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W₀, ρ₀ x = 1) ∧ (∀ x ∉ K₀, ρ₀ x = 0) := fun i => by
    have hK0_cpt : IsCompact (cappedBottom U ⁻¹' K i) := by
      have hcl : IsClosed (cappedBottom U ⁻¹' K i) := (hK_cpt i).isClosed.preimage (cappedBottom U).continuous
      have hsub : cappedBottom U ⁻¹' K i ⊆ (fun w : CappedCylinder U => w.1.1) '' K i := fun x hx =>
        ⟨cappedBottom U x, hx, rfl⟩
      exact ((hK_cpt i).image (continuous_fst.comp continuous_subtype_val)).of_isClosed_subset hcl hsub
    obtain ⟨ρ₀, W₀, K₀, hW₀, hKW₀, _, hK₀, hK₀O, hsm, hIcc, h1, h0⟩ :=
      exists_smooth_bump_on_compact_in_open (n := 4) hK0_cpt ((hO_open i).preimage (cappedBottom U).continuous)
        (Set.preimage_mono (hKO i))
    exact ⟨ρ₀, W₀, K₀, hW₀, hKW₀, hK₀, hK₀O, hsm, hIcc, h1, h0⟩
  choose ρ₀ W₀_P K₀_P hW₀P_open hK_W₀P hK₀P_cpt hK₀P_O hρ₀_sm hρ₀_Icc hρ₀_1 hρ₀_0 using hbot_bump
  have htop_bump : ∀ i : ι, ∃ (ρ₁ : Uopen → ℝ) (W₁ K₁ : Set Uopen),
      IsOpen W₁ ∧ ((fun v : Uopen => cappedTop U v) ⁻¹' K i) ⊆ W₁ ∧
      IsCompact K₁ ∧ K₁ ⊆ ((fun v : Uopen => cappedTop U v) ⁻¹' O i) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ ρ₁ ∧ (∀ v, ρ₁ v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v ∈ W₁, ρ₁ v = 1) ∧ (∀ v ∉ K₁, ρ₁ v = 0) := fun i => by
    have hK1_inter : IsCompact (K i ∩ Set.range (cappedTop U)) :=
      (hK_cpt i).inter_right (isClosed_range_cappedTop U)
    have hsub_cpt : IsCompact {w : Set.range (cappedTop U) | w.1 ∈ K i} := by
      rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
      have himg : (Subtype.val : Set.range (cappedTop U) → CappedCylinder U) ''
          {w : Set.range (cappedTop U) | w.1 ∈ K i} = K i ∩ Set.range (cappedTop U) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2⟩
        · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz2⟩, hz1, rfl⟩
      rw [himg]; exact hK1_inter
    have hK1_cpt : IsCompact ((fun v : Uopen => cappedTop U v) ⁻¹' K i) := by
      have hEq : (fun v : Uopen => cappedTop U v) ⁻¹' K i =
          (cappedTopHomeoRange U).symm '' {w : Set.range (cappedTop U) | w.1 ∈ K i} := by
        ext u; constructor
        · intro hu; exact ⟨cappedTopHomeoRange U u, hu, (cappedTopHomeoRange U).left_inv u⟩
        · rintro ⟨w, hw, rfl⟩
          have hcap : cappedTop U ((cappedTopHomeoRange U).symm w) = w.1 :=
            congrArg Subtype.val ((cappedTopHomeoRange U).right_inv w)
          change cappedTop U ((cappedTopHomeoRange U).symm w) ∈ K i
          rwa [hcap]
      rw [hEq]; exact hsub_cpt.image (cappedTopHomeoRange U).symm.continuous
    obtain ⟨ρ₁, W₁, K₁, hW₁, hKW₁, _, hK₁, hK₁O, hsm, hIcc, h1, h0⟩ :=
      exists_smooth_bump_on_compact_in_open (n := 4) hK1_cpt
        ((hO_open i).preimage (cappedTop U).continuous) (Set.preimage_mono (hKO i))
    exact ⟨ρ₁, W₁, K₁, hW₁, hKW₁, hK₁, hK₁O, hsm, hIcc, h1, h0⟩
  choose ρ₁ W₁_U K₁_U hW₁U_open hK_W₁U hK₁U_cpt hK₁U_O hρ₁_sm hρ₁_Icc hρ₁_1 hρ₁_0 using htop_bump
  -- Step 2: Open collars `O₀_col ⊆ V₀'` (`M₀ ⊆ O₀_col`) and `O₁_col ⊆ V₁'` (`M₁ ⊆ O₁_col`)
  -- ensuring `ρ₀ i` and `ρ₁ i` respect `K i ⊆ O i` for ALL `i : ι` simultaneously.
  have hO₀_loc : ∀ x : P, ∃ N : Set (CappedCylinder U), IsOpen N ∧ cappedBottom U x ∈ N ∧ N ⊆ V₀' ∧
      ∀ i : ι, ∀ w ∈ N, (w.1.1 ∈ K₀_P i → w ∈ O i) ∧ (w ∈ K i → w.1.1 ∈ W₀_P i) := by
    intro x
    obtain ⟨T, hT_nhds, hT_fin⟩ := hO_lf (cappedBottom U x)
    obtain ⟨T₀, hT₀_sub, hT₀_open, hx_T₀⟩ := _root_.mem_nhds_iff.mp hT_nhds
    have hV_prod : IsOpen (Subtype.val '' (T₀ ∩ V₀') : Set (P × unitInterval)) :=
      (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ (hT₀_open.inter hV₀'_open)
    obtain ⟨U_P, U_I, hUP_open, hUI_open, hxUP, h0UI, hprod_sub⟩ :=
      isOpen_prod_iff.mp hV_prod x 0 ⟨cappedBottom U x, ⟨hx_T₀, hM₀_V₀' ⟨x, rfl⟩⟩, rfl⟩
    let N_raw : Set (CappedCylinder U) := {w | w.1.1 ∈ U_P ∧ w.1.2 ∈ U_I}
    have hNraw_open : IsOpen N_raw :=
      (hUP_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (hUI_open.preimage (continuous_snd.comp continuous_subtype_val))
    have hNraw_sub : N_raw ⊆ T₀ ∩ V₀' := fun w hw => by
      rcases hprod_sub ⟨hw.1, hw.2⟩ with ⟨z, hz, hzEq⟩; exact Subtype.ext hzEq ▸ hz
    let F_fin : Finset ι := hT_fin.toFinset
    let C_bad : ι → Set (CappedCylinder U) := fun i =>
      ({w | w.1.1 ∈ K₀_P i} ∩ (O i)ᶜ) ∪ (K i ∩ {w | w.1.1 ∉ W₀_P i})
    have hCbad_closed : ∀ i, IsClosed (C_bad i) := fun i =>
      (((hK₀P_cpt i).isClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (hO_open i).isClosed_compl).union
      ((hK_cpt i).isClosed.inter
        ((hW₀P_open i).isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)))
    let C_tot : Set (CappedCylinder U) := ⋃ i ∈ F_fin, C_bad i
    have hCtot_closed : IsClosed C_tot := isClosed_biUnion_finset fun i _ => hCbad_closed i
    have hx_not_C : cappedBottom U x ∉ C_tot := by
      intro hxC
      rcases Set.mem_iUnion₂.mp hxC with ⟨i, _, hbad⟩
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hK₀P_O i h1)
      · exact h2 (hK_W₀P i h1)
    refine ⟨N_raw ∩ C_totᶜ, hNraw_open.inter hCtot_closed.isOpen_compl,
      ⟨⟨hxUP, h0UI⟩, hx_not_C⟩, fun _ hw => (hNraw_sub hw.1).2, fun i w hw => ?_⟩
    constructor
    · intro hwK0
      have hbot_in : cappedBottom U w.1.1 ∈ O i := hK₀P_O i hwK0
      have hbot_N : cappedBottom U w.1.1 ∈ N_raw := ⟨hw.1.1, h0UI⟩
      have hiF : i ∈ F_fin := hT_fin.mem_toFinset.mpr ⟨cappedBottom U w.1.1, hbot_in, hT₀_sub (hNraw_sub hbot_N).1⟩
      by_contra hnotO
      exact hw.2 (Set.mem_iUnion₂.mpr ⟨i, hiF, Or.inl ⟨hwK0, hnotO⟩⟩)
    · intro hwK
      have hiF : i ∈ F_fin := hT_fin.mem_toFinset.mpr ⟨w, hKO i hwK, hT₀_sub (hNraw_sub hw.1).1⟩
      by_contra hnotW0
      exact hw.2 (Set.mem_iUnion₂.mpr ⟨i, hiF, Or.inr ⟨hwK, hnotW0⟩⟩)
  choose N₀ hN₀_open hN₀_mem hN₀_sub hN₀_prop using hO₀_loc
  let O₀_col : Set (CappedCylinder U) := ⋃ x : P, N₀ x
  have hO₀_open : IsOpen O₀_col := isOpen_iUnion hN₀_open
  have hO₀_V₀' : O₀_col ⊆ V₀' := Set.iUnion_subset hN₀_sub
  have hM₀_O₀ : Set.range (cappedBottom U) ⊆ O₀_col := by rintro _ ⟨x, rfl⟩; exact Set.mem_iUnion.mpr ⟨x, hN₀_mem x⟩
  have hO₀_prop : ∀ i : ι, ∀ w ∈ O₀_col, (w.1.1 ∈ K₀_P i → w ∈ O i) ∧ (w ∈ K i → w.1.1 ∈ W₀_P i) := by
    intro i w hw; rcases Set.mem_iUnion.mp hw with ⟨x, hwx⟩; exact hN₀_prop x i w hwx
  have hO₁_loc : ∀ u : Uopen, ∃ N : Set (CappedCylinder U), IsOpen N ∧ cappedTop U u ∈ N ∧ N ⊆ V₁' ∧
      ∀ i : ι, ∀ w ∈ N, ∀ hwU : w.1.1 ∈ U,
        ((⟨w.1.1, hwU⟩ : Uopen) ∈ K₁_U i → w ∈ O i) ∧ (w ∈ K i → (⟨w.1.1, hwU⟩ : Uopen) ∈ W₁_U i) := by
    intro u
    obtain ⟨T, hT_nhds, hT_fin⟩ := hO_lf (cappedTop U u)
    obtain ⟨T₀, hT₀_sub, hT₀_open, hu_T₀⟩ := _root_.mem_nhds_iff.mp hT_nhds
    have hV_prod : IsOpen (Subtype.val '' (T₀ ∩ V₁') : Set (P × unitInterval)) :=
      (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ (hT₀_open.inter hV₁'_open)
    obtain ⟨U_P, U_I, hUP_open, hUI_open, huUP, h1UI, hprod_sub⟩ :=
      isOpen_prod_iff.mp hV_prod u.1 1 ⟨cappedTop U u, ⟨hu_T₀, hM₁_V₁' ⟨u, rfl⟩⟩, rfl⟩
    let N_raw : Set (CappedCylinder U) := {w | w.1.1 ∈ U_P ∩ U ∧ w.1.2 ∈ U_I}
    have hNraw_open : IsOpen N_raw :=
      ((hUP_open.inter hU).preimage (continuous_fst.comp continuous_subtype_val)).inter
        (hUI_open.preimage (continuous_snd.comp continuous_subtype_val))
    have hNraw_sub : N_raw ⊆ T₀ ∩ V₁' := fun w hw => by
      rcases hprod_sub ⟨hw.1.1, hw.2⟩ with ⟨z, hz, hzEq⟩; exact Subtype.ext hzEq ▸ hz
    let F_fin : Finset ι := hT_fin.toFinset
    let K₁_P : ι → Set P := fun i => (Subtype.val : Uopen → P) '' K₁_U i
    let W₁_P : ι → Set P := fun i => (Subtype.val : Uopen → P) '' W₁_U i
    have hK₁P_cpt : ∀ i, IsCompact (K₁_P i) := fun i => (hK₁U_cpt i).image continuous_subtype_val
    have hW₁P_open : ∀ i, IsOpen (W₁_P i) := fun i => hU.isOpenMap_subtype_val _ (hW₁U_open i)
    let C_bad : ι → Set (CappedCylinder U) := fun i =>
      ({w | w.1.1 ∈ K₁_P i} ∩ (O i)ᶜ) ∪ (K i ∩ {w | w.1.1 ∉ W₁_P i})
    have hCbad_closed : ∀ i, IsClosed (C_bad i) := fun i =>
      (((hK₁P_cpt i).isClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (hO_open i).isClosed_compl).union
      ((hK_cpt i).isClosed.inter
        ((hW₁P_open i).isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)))
    let C_tot : Set (CappedCylinder U) := ⋃ i ∈ F_fin, C_bad i
    have hCtot_closed : IsClosed C_tot := isClosed_biUnion_finset fun i _ => hCbad_closed i
    have hu_not_C : cappedTop U u ∉ C_tot := by
      intro huC
      rcases Set.mem_iUnion₂.mp huC with ⟨i, _, hbad⟩
      rcases hbad with ⟨⟨v, hvK1, hvEq⟩, hnotO⟩ | ⟨huK, hnotW1⟩
      · have hveq : v = u := Subtype.ext hvEq
        exact hnotO (hK₁U_O i (hveq ▸ hvK1))
      · exact hnotW1 ⟨u, hK_W₁U i huK, rfl⟩
    refine ⟨N_raw ∩ C_totᶜ, hNraw_open.inter hCtot_closed.isOpen_compl,
      ⟨⟨⟨huUP, u.2⟩, h1UI⟩, hu_not_C⟩, fun _ hw => (hNraw_sub hw.1).2, fun i w hw hwU => ?_⟩
    constructor
    · intro hwK1
      have htop_in : cappedTop U ⟨w.1.1, hwU⟩ ∈ O i := hK₁U_O i hwK1
      have htop_N : cappedTop U ⟨w.1.1, hwU⟩ ∈ N_raw := ⟨hw.1.1, h1UI⟩
      have hiF : i ∈ F_fin := hT_fin.mem_toFinset.mpr ⟨cappedTop U ⟨w.1.1, hwU⟩, htop_in, hT₀_sub (hNraw_sub htop_N).1⟩
      by_contra hnotO
      exact hw.2 (Set.mem_iUnion₂.mpr ⟨i, hiF, Or.inl ⟨⟨⟨w.1.1, hwU⟩, hwK1, rfl⟩, hnotO⟩⟩)
    · intro hwK
      have hiF : i ∈ F_fin := hT_fin.mem_toFinset.mpr ⟨w, hKO i hwK, hT₀_sub (hNraw_sub hw.1).1⟩
      by_contra hnotW1
      have hnotW1P : w.1.1 ∉ W₁_P i := by
        rintro ⟨v, hv, hvEq⟩
        have hveq : v = (⟨w.1.1, hwU⟩ : Uopen) := Subtype.ext hvEq
        exact hnotW1 (hveq ▸ hv)
      exact hw.2 (Set.mem_iUnion₂.mpr ⟨i, hiF, Or.inr ⟨hwK, hnotW1P⟩⟩)
  choose N₁ hN₁_open hN₁_mem hN₁_sub hN₁_prop using hO₁_loc
  let O₁_col : Set (CappedCylinder U) := ⋃ u : Uopen, N₁ u
  have hO₁_open : IsOpen O₁_col := isOpen_iUnion hN₁_open
  have hO₁_V₁' : O₁_col ⊆ V₁' := Set.iUnion_subset hN₁_sub
  have hM₁_O₁ : Set.range (cappedTop U) ⊆ O₁_col := by rintro _ ⟨u, rfl⟩; exact Set.mem_iUnion.mpr ⟨u, hN₁_mem u⟩
  have hO₁_prop : ∀ i : ι, ∀ w ∈ O₁_col, ∀ hwU : w.1.1 ∈ U,
      ((⟨w.1.1, hwU⟩ : Uopen) ∈ K₁_U i → w ∈ O i) ∧ (w ∈ K i → (⟨w.1.1, hwU⟩ : Uopen) ∈ W₁_U i) := by
    intro i w hw hwU; rcases Set.mem_iUnion.mp hw with ⟨u, hwu⟩; exact hN₁_prop u i w hwu hwU
  -- Step 3: Global 3-set partition of unity subordinate to `{O₀_col, O₁_col, CappedInterior U}`.
  let cov : Fin 3 → Set (CappedCylinder U) := ![O₀_col, O₁_col, CappedInterior U]
  have hcov_open : ∀ j : Fin 3, IsOpen (cov j) := fun j => by
    fin_cases j <;> [exact hO₀_open; exact hO₁_open; exact isOpen_cappedInterior U]
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ j : Fin 3, cov j := fun w _ => by
    by_cases hint : w ∈ CappedInterior U
    · exact Set.mem_iUnion.mpr ⟨2, hint⟩
    · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hint
      rcases hint with hbot | htop
      · exact Set.mem_iUnion.mpr ⟨0, hM₀_O₀ hbot⟩
      · exact Set.mem_iUnion.mpr ⟨1, hM₁_O₁ htop⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  have hφ_sum : ∀ w, φ 0 w + φ 1 w + φ 2 w = 1 := fun w => by
    have hs := φ.sum_eq_one (Set.mem_univ w)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hs; exact hs
  -- Step 4: Direct smooth bump `ρ_int_ext i` on `CappedCylinder U` equal to `1` on `K i` and `0` off `O i`.
  have hint_bump : ∀ i : ι, ∃ ρ_int : CappedCylinder U → ℝ,
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ ρ_int ∧
      (∀ w, ρ_int w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∈ K i, ρ_int w = 1) ∧
      (∀ w ∉ O i, ρ_int w = 0) := fun i => by
    let cov2 : Fin 2 → Set (CappedCylinder U) := ![O i, (K i)ᶜ]
    have hcov2_open : ∀ j : Fin 2, IsOpen (cov2 j) := fun j => by
      fin_cases j <;> [exact hO_open i; exact (hK_cpt i).isClosed.isOpen_compl]
    have hcov2_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ j : Fin 2, cov2 j := fun w _ => by
      by_cases hwK : w ∈ K i
      · exact Set.mem_iUnion.mpr ⟨0, hKO i hwK⟩
      · exact Set.mem_iUnion.mpr ⟨1, hwK⟩
    obtain ⟨ψ, hψ_sub⟩ :=
      SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
        isClosed_univ cov2 hcov2_open hcov2_univ
    have hψ_sum : ∀ w, ψ 0 w + ψ 1 w = 1 := fun w => by
      have hs := ψ.sum_eq_one (Set.mem_univ w)
      rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at hs; exact hs
    refine ⟨fun w => ψ 0 w, (ψ 0).contMDiff, fun w => ⟨ψ.nonneg 0 w, ψ.le_one 0 w⟩, fun w hwK => ?_, fun w hwO => ?_⟩
    · have h1 : ψ 1 w = 0 := by
        by_contra hne
        exact (hψ_sub 1 (subset_tsupport _ (Function.mem_support.mpr hne))) hwK
      linarith [hψ_sum w]
    · by_contra hne
      exact hwO (hψ_sub 0 (subset_tsupport _ (Function.mem_support.mpr hne)))
  choose ρ_int_ext hρint_sm hρint_Icc hρint_1 hρint_0 using hint_bump
  -- Step 5: Assemble the collar-independent smooth bump `ρ i` and shrunk collars `V₀'', V₁''`.
  let ρ_bot_ext : ι → CappedCylinder U → ℝ := fun i w => ρ₀ i w.1.1
  let ρ_top_ext : ι → CappedCylinder U → ℝ := fun i w =>
    if hw : w.1.1 ∈ U then ρ₁ i ⟨w.1.1, hw⟩ else 0
  let ρ : ι → CappedCylinder U → ℝ := fun i w =>
    φ 0 w * ρ_bot_ext i w + φ 1 w * ρ_top_ext i w + φ 2 w * ρ_int_ext i w
  have hρbot_sm : ∀ i, ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (ρ_bot_ext i) := fun i => by
    have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
    exact (hρ₀_sm i).comp (contMDiff_fst.comp hval)
  have hρtop_sm : ∀ i, ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w => φ 1 w * ρ_top_ext i w) := fun i w => by
    by_cases hw : w ∈ O₁_col
    · have hwU : w.1.1 ∈ U := (hV₁'_O₁ (hO₁_V₁' hw)).2
      have hWU_open : IsOpen {z : CappedCylinder U | z.1.1 ∈ U} :=
        hU.preimage (continuous_fst.comp continuous_subtype_val)
      have hproj_sm : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (𝓘(ℝ, Euc4)) ∞
          (fun z : CappedCylinder U => (⟨if hz : z.1.1 ∈ U then z.1.1 else w.1.1,
            by split_ifs with hz; exact hz; exact hwU⟩ : Uopen)) w := by
        rw [← contMDiffWithinAt_univ]
        have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
            (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
        have hsub : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (𝓘(ℝ, Euc4)) ∞
            (Subtype.val ∘ fun z : CappedCylinder U => (⟨if hz : z.1.1 ∈ U then z.1.1 else w.1.1,
              by split_ifs with hz; exact hz; exact hwU⟩ : Uopen)) w := by
          refine ((contMDiff_fst.comp hval) w).congr_of_eventuallyEq ?_
          filter_upwards [hWU_open.mem_nhds hwU] with z hz
          have hzU : z.1.1 ∈ U := hz
          change (if hz' : z.1.1 ∈ U then z.1.1 else w.1.1) = z.1.1
          rw [dite_eq_left hzU]
        exact (ContMDiffWithinAt.subtypeVal_comp_iff
          (I := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, Euc4)) (U := Uopen)
          (f := fun z : CappedCylinder U => (⟨if hz : z.1.1 ∈ U then z.1.1 else w.1.1,
            by split_ifs with hz; exact hz; exact hwU⟩ : Uopen))
          Set.univ w).mp hsub.contMDiffWithinAt
      have htop_at : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (ρ_top_ext i) w := by
        refine (((hρ₁_sm i) _).comp w hproj_sm).congr_of_eventuallyEq ?_
        filter_upwards [hWU_open.mem_nhds hwU] with z hz
        have hzU : z.1.1 ∈ U := hz
        dsimp only [ρ_top_ext]; rw [dite_eq_left hzU]
        congr 1; exact Subtype.ext (by simp [hzU])
      exact (φ 1).contMDiff.contMDiffAt.mul htop_at
    · have hw_not : w ∉ tsupport (φ 1) := fun hmem => hw (hφ_sub 1 hmem)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (φ 1)).isOpen_compl.mem_nhds hw_not] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  let V₀'' : Set (CappedCylinder U) := O₀_col ∩ (tsupport (φ 1))ᶜ ∩ (tsupport (φ 2))ᶜ
  let V₁'' : Set (CappedCylinder U) := O₁_col ∩ (tsupport (φ 0))ᶜ ∩ (tsupport (φ 2))ᶜ
  have hV₀''_open : IsOpen V₀'' :=
    (hO₀_open.inter (isClosed_tsupport (φ 1)).isOpen_compl).inter (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₁''_open : IsOpen V₁'' :=
    (hO₁_open.inter (isClosed_tsupport (φ 0)).isOpen_compl).inter (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₀''_sub : V₀'' ⊆ V₀' := fun _ hw => hO₀_V₀' hw.1.1
  have hV₁''_sub : V₁'' ⊆ V₁' := fun _ hw => hO₁_V₁' hw.1.1
  have hM₀_V₀'' : Set.range (cappedBottom U) ⊆ V₀'' := fun w hw => by
    refine ⟨⟨hM₀_O₀ hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁'_disj (hM₀_V₀' hw) (hO₁_V₁' (hφ_sub 1 hmem))
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci; exact hci (Or.inl hw)
  have hM₁_V₁'' : Set.range (cappedTop U) ⊆ V₁'' := fun w hw => by
    refine ⟨⟨hM₁_O₁ hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁'_disj (hO₀_V₀' (hφ_sub 0 hmem)) (hM₁_V₁' hw)
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci; exact hci (Or.inr hw)
  refine ⟨V₀'', V₁'', ρ, hV₀''_open, hV₁''_open, hV₀''_sub, hV₁''_sub, hM₀_V₀'', hM₁_V₁'',
    fun i => (((φ 0).contMDiff.mul (hρbot_sm i)).add (hρtop_sm i)).add ((φ 2).contMDiff.mul (hρint_sm i)),
    fun i w => ?_, fun i w hwK => ?_, fun i w hwO => ?_, fun i w hw => ?_, fun i w hw hwU => ?_⟩
  · -- `ρ i w ∈ [0, 1]`
    have h0 : ρ_bot_ext i w ∈ Set.Icc (0 : ℝ) 1 := hρ₀_Icc i w.1.1
    have h1 : ρ_top_ext i w ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [ρ_top_ext]; split_ifs with hwU
      · exact hρ₁_Icc i ⟨w.1.1, hwU⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have h2 : ρ_int_ext i w ∈ Set.Icc (0 : ℝ) 1 := hρint_Icc i w
    have hp0 := φ.nonneg 0 w; have hp1 := φ.nonneg 1 w; have hp2 := φ.nonneg 2 w
    have hsum := hφ_sum w
    exact ⟨by dsimp only [ρ]; nlinarith [h0.1, h1.1, h2.1], by dsimp only [ρ]; nlinarith [h0.2, h1.2, h2.2]⟩
  · -- `w ∈ K i → ρ i w = 1`
    have h0 : φ 0 w * ρ_bot_ext i w = φ 0 w := by
      by_cases hφ0 : φ 0 w = 0
      · simp [hφ0]
      · have hwO0 : w ∈ O₀_col := hφ_sub 0 (subset_tsupport _ (Function.mem_support.mpr hφ0))
        rw [show ρ_bot_ext i w = 1 from hρ₀_1 i w.1.1 ((hO₀_prop i w hwO0).2 hwK), mul_one]
    have h1 : φ 1 w * ρ_top_ext i w = φ 1 w := by
      by_cases hφ1 : φ 1 w = 0
      · simp [hφ1]
      · have hwO1 : w ∈ O₁_col := hφ_sub 1 (subset_tsupport _ (Function.mem_support.mpr hφ1))
        have hwU : w.1.1 ∈ U := (hV₁'_O₁ (hO₁_V₁' hwO1)).2
        have htop1 : ρ_top_ext i w = 1 := by
          dsimp only [ρ_top_ext]; rw [dite_eq_left hwU]
          exact hρ₁_1 i ⟨w.1.1, hwU⟩ ((hO₁_prop i w hwO1 hwU).2 hwK)
        rw [htop1, mul_one]
    have h2 : φ 2 w * ρ_int_ext i w = φ 2 w := by rw [hρint_1 i w hwK, mul_one]
    dsimp only [ρ]; rw [h0, h1, h2]; exact hφ_sum w
  · -- `w ∉ O i → ρ i w = 0`
    have h0 : φ 0 w * ρ_bot_ext i w = 0 := by
      by_cases hφ0 : φ 0 w = 0
      · simp [hφ0]
      · have hwO0 : w ∈ O₀_col := hφ_sub 0 (subset_tsupport _ (Function.mem_support.mpr hφ0))
        have hnotK0 : w.1.1 ∉ K₀_P i := fun hmem => hwO ((hO₀_prop i w hwO0).1 hmem)
        rw [show ρ_bot_ext i w = 0 from hρ₀_0 i w.1.1 hnotK0, mul_zero]
    have h1 : φ 1 w * ρ_top_ext i w = 0 := by
      by_cases hφ1 : φ 1 w = 0
      · simp [hφ1]
      · have hwO1 : w ∈ O₁_col := hφ_sub 1 (subset_tsupport _ (Function.mem_support.mpr hφ1))
        have hwU : w.1.1 ∈ U := (hV₁'_O₁ (hO₁_V₁' hwO1)).2
        have hnotK1 : (⟨w.1.1, hwU⟩ : Uopen) ∉ K₁_U i := fun hmem => hwO ((hO₁_prop i w hwO1 hwU).1 hmem)
        have htop0 : ρ_top_ext i w = 0 := by
          dsimp only [ρ_top_ext]; rw [dite_eq_left hwU]; exact hρ₁_0 i ⟨w.1.1, hwU⟩ hnotK1
        rw [htop0, mul_zero]
    have h2 : φ 2 w * ρ_int_ext i w = 0 := by rw [hρint_0 i w hwO, mul_zero]
    dsimp only [ρ]; linarith
  · -- Collar-independent on `V₀''`
    have h_eq : ∀ z ∈ V₀'', ρ i z = ρ₀ i z.1.1 := fun z hz => by
      have h1 : φ 1 z = 0 := image_eq_zero_of_notMem_tsupport hz.1.2
      have h2 : φ 2 z = 0 := image_eq_zero_of_notMem_tsupport hz.2
      have h0 : φ 0 z = 1 := by linarith [hφ_sum z]
      simp [ρ, ρ_bot_ext, h0, h1, h2]
    rw [h_eq w hw, h_eq (cappedBottom U w.1.1) (hM₀_V₀'' ⟨w.1.1, rfl⟩)]; rfl
  · -- Collar-independent on `V₁''`
    have h_eq : ∀ z ∈ V₁'', ∀ hzU : z.1.1 ∈ U, ρ i z = ρ₁ i ⟨z.1.1, hzU⟩ := fun z hz hzU => by
      have h0 : φ 0 z = 0 := image_eq_zero_of_notMem_tsupport hz.1.2
      have h2 : φ 2 z = 0 := image_eq_zero_of_notMem_tsupport hz.2
      have h1 : φ 1 z = 1 := by linarith [hφ_sum z]
      simp only [ρ, ρ_top_ext, h0, h1, h2, zero_mul, one_mul, zero_add, add_zero]
      rw [dite_eq_left hzU]
    rw [h_eq w hw hwU, h_eq (cappedTop U ⟨w.1.1, hwU⟩) (hM₁_V₁'' ⟨⟨w.1.1, hwU⟩, rfl⟩) hwU]; rfl

private def capFreeLoOpt (slabCut : ℕ → ℝ) : ℕ → Option ℝ
  | 0 => none
  | k + 1 => some (slabCut k)

private def capFreeCh {U : Set P} (r : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedCylinder U) :=
  {z | (∀ a ∈ capFreeLoOpt slabCut m, a ≤ r z) ∧ r z ≤ slabCut m}

private def capFreeTargetM (U : Set P) (m : ℕ) : Set (CappedCylinder U) :=
  if Even m then Set.range (cappedBottom U) else Set.range (cappedTop U)

private def capFreeTargetPath {U : Set P} (D : CappedProperEndData U) (m : ℕ)
    (w : CappedCylinder U) (s : unitInterval) : CappedCylinder U :=
  if Even m then D.R₀ (s, w) else D.R₁ (s, w)

private def capFreeBadL {U : Set P} (r : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedCylinder U) :=
  {w ∈ capFreeCh r slabCut m |
    Disjoint (connectedComponentIn (capFreeCh r slabCut m) w) (capFreeTargetM U m) ∧
    slabCut m - 3 / 16 < r w}

private def capFreeBadR {U : Set P} (r : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedCylinder U) :=
  {w ∈ capFreeCh r slabCut (m + 1) |
    Disjoint (connectedComponentIn (capFreeCh r slabCut (m + 1)) w) (capFreeTargetM U (m + 1)) ∧
    r w < slabCut m + 3 / 16}

omit [SecondCountableTopology P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Per-wall cluster surgery (`capFree_wall_surgery_at_m`): isolates the No-Ping-Pong cluster
decomposition and open separation at a single wall `m` in a clean, minimal local context. -/
private lemma capFree_wall_surgery_at_m
    {U : Set P} [ConnectedSpace (CappedCylinder U)] {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hnot_cpt_cyl : ¬ IsCompact (Set.univ : Set (CappedCylinder U)))
    {g : ℕ → ℝ} (hg_bd : ∀ n, 0 < g n ∧ g n ≤ 1 / 32) (hg_anti : Antitone g)
    (hg_slack : ∀ n : ℕ, ∀ w : CappedCylinder U, (Wctrl.r w).1 ≤ (n : ℝ) + 3 →
      (∀ s₁ s₂ : unitInterval, |(Wctrl.r (D.R₀ (s₁, w))).1 - (Wctrl.r (D.R₀ (s₂, w))).1| ≤ 1 / 8 - 4 * g n) ∧
      (∀ s₁ s₂ : unitInterval, |(Wctrl.r (D.R₁ (s₁, w))).1 - (Wctrl.r (D.R₁ (s₂, w))).1| ≤ 1 / 8 - 4 * g n))
    {r_init : CappedCylinder U → ℝ} (hr_cont : Continuous r_init)
    (hr_eps : ∀ w, |r_init w - (Wctrl.r w).1| < antitonePL (fun n => g n / 4) (Wctrl.r w).1)
    (hr_128 : ∀ w, |r_init w - (Wctrl.r w).1| < 1 / 128)
    {slabCut : ℕ → ℝ}
    (hslab_Ioo : ∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 63 / 64) ((k : ℝ) + 65 / 64))
    (hslab_step : ∀ k : ℕ, slabCut k + 15 / 16 ≤ slabCut (k + 1))
    (htarget_cont : ∀ m w, Continuous (capFreeTargetPath D m w))
    (htarget_0 : ∀ m w, capFreeTargetPath D m w 0 ∈ capFreeTargetM U m)
    (htarget_1 : ∀ m w, capFreeTargetPath D m w 1 = w)
    (htarget_drift : ∀ m w s, |r_init (capFreeTargetPath D m w s) - r_init w| < 9 / 64)
    (hCh_decomp : ∀ m : ℕ,
      (∀ w ∈ capFreeCh r_init slabCut m,
        IsCompact (connectedComponentIn (capFreeCh r_init slabCut m) w) ∧
        ∃ W : Set (CappedCylinder U), IsOpen W ∧
          W ∩ capFreeCh r_init slabCut m = connectedComponentIn (capFreeCh r_init slabCut m) w) ∧
      ∃ F : Finset (Set (CappedCylinder U)),
        (∀ C ∈ F, ∃ w ∈ capFreeCh r_init slabCut m, C = connectedComponentIn (capFreeCh r_init slabCut m) w) ∧
        (∀ w ∈ capFreeCh r_init slabCut m, connectedComponentIn (capFreeCh r_init slabCut m) w ∈ F))
    (hbad_dichot : ∀ (m : ℕ) (w : CappedCylinder U), w ∈ capFreeCh r_init slabCut m →
      Disjoint (connectedComponentIn (capFreeCh r_init slabCut m) w) (capFreeTargetM U m) →
      (∀ z ∈ connectedComponentIn (capFreeCh r_init slabCut m) w, slabCut m - 3 / 16 < r_init z) ∨
      (∃ k, m = k + 1 ∧ ∀ z ∈ connectedComponentIn (capFreeCh r_init slabCut m) w, r_init z < slabCut k + 3 / 16))
    (hBadL_union : ∀ m : ℕ, ∃ FL : Finset (Set (CappedCylinder U)),
      (∀ C ∈ FL, ∃ w ∈ capFreeCh r_init slabCut m, C = connectedComponentIn (capFreeCh r_init slabCut m) w ∧
        Disjoint C (capFreeTargetM U m) ∧ ∀ z ∈ C, slabCut m - 3 / 16 < r_init z) ∧
      capFreeBadL r_init slabCut m = ⋃ C ∈ FL, C)
    (hBadR_union : ∀ m : ℕ, ∃ FR : Finset (Set (CappedCylinder U)),
      (∀ C ∈ FR, ∃ w ∈ capFreeCh r_init slabCut (m + 1), C = connectedComponentIn (capFreeCh r_init slabCut (m + 1)) w ∧
        Disjoint C (capFreeTargetM U (m + 1)) ∧ ∀ z ∈ C, r_init z < slabCut m + 3 / 16) ∧
      capFreeBadR r_init slabCut m = ⋃ C ∈ FR, C)
    (m : ℕ) :
    let Ch := capFreeCh r_init slabCut
    let BadL := capFreeBadL r_init slabCut
    let BadR := capFreeBadR r_init slabCut
    let targetM := capFreeTargetM U
    ∃ (K_dn U_dn K_up U_up : Set (CappedCylinder U)),
      IsCompact K_dn ∧ IsOpen U_dn ∧ K_dn ⊆ U_dn ∧ K_dn ⊆ BadR m ∧
      IsCompact K_up ∧ IsOpen U_up ∧ K_up ⊆ U_up ∧ K_up ⊆ BadL m ∧
      Disjoint U_dn U_up ∧
      U_dn ⊆ {z | slabCut m - 1 / 4 < r_init z ∧ r_init z < slabCut m + 1 / 4} ∧
      U_up ⊆ {z | slabCut m - 1 / 4 < r_init z ∧ r_init z < slabCut m + 1 / 4} ∧
      Disjoint U_dn (Ch (m + 1) \ K_dn) ∧
      Disjoint U_up (Ch m \ K_up) ∧
      (∀ z ∈ U_dn, (Wctrl.r z).1 < slabCut m + 1 / 8 - 2 * g m ∧
        slabCut m - g m / 2 > (Wctrl.r z).1 - 1 / 8 ∧ slabCut m - g m / 2 < (Wctrl.r z).1 + 1 / 8) ∧
      (∀ z ∈ U_up, slabCut m - 1 / 8 + 2 * g m < (Wctrl.r z).1 ∧
        slabCut m + g m / 2 > (Wctrl.r z).1 - 1 / 8 ∧ slabCut m + g m / 2 < (Wctrl.r z).1 + 1 / 8) ∧
      (∀ w ∈ (BadL m \ K_up) ∪ K_dn,
        ∃ G : Set (CappedCylinder U), IsConnected G ∧ G ⊆ (Ch m \ BadL m) ∪ (BadL m \ K_up) ∪ K_dn ∧
          (∀ z ∈ G, ∀ k, m = k + 1 → z ∉ BadR k) ∧
          w ∈ G ∧ (G ∩ targetM m).Nonempty) ∧
      (∀ w ∈ (BadR m \ K_dn) ∪ K_up,
        ∃ G : Set (CappedCylinder U), IsConnected G ∧ G ⊆ (Ch (m + 1) \ BadR m) ∪ (BadR m \ K_dn) ∪ K_up ∧
          (∀ z ∈ G, z ∉ BadL (m + 1)) ∧
          w ∈ G ∧ (G ∩ targetM (m + 1)).Nonempty) := by
  classical
  intro Ch BadL BadR targetM
  let loOpt := capFreeLoOpt slabCut
  let targetPath := capFreeTargetPath D
  have hr_ctrl_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  obtain ⟨FL, hFL_spec0, hFL_eq0⟩ := hBadL_union m
  obtain ⟨FR, hFR_spec0, hFR_eq0⟩ := hBadR_union m
  have hFL_spec : ∀ C ∈ FL, ∃ w ∈ Ch m, C = connectedComponentIn (Ch m) w ∧
      Disjoint C (targetM m) ∧ ∀ z ∈ C, slabCut m - 3 / 16 < r_init z := hFL_spec0
  have hFL_eq : BadL m = ⋃ C ∈ FL, C := hFL_eq0
  have hFR_spec : ∀ C ∈ FR, ∃ w ∈ Ch (m + 1), C = connectedComponentIn (Ch (m + 1)) w ∧
      Disjoint C (targetM (m + 1)) ∧ ∀ z ∈ C, r_init z < slabCut m + 3 / 16 := hFR_spec0
  have hFR_eq : BadR m = ⋃ C ∈ FR, C := hFR_eq0
  let Bad_m : Set (CappedCylinder U) := BadL m ∪ BadR m
  have hBad_eq : Bad_m = ⋃ C ∈ (FL ∪ FR), C := by
    dsimp only [Bad_m]; rw [hFL_eq, hFR_eq]
    ext z; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
    constructor
    · rintro (⟨C, hC, hz⟩ | ⟨C, hC, hz⟩)
      · exact ⟨C, Or.inl hC, hz⟩
      · exact ⟨C, Or.inr hC, hz⟩
    · rintro ⟨C, hL | hR, hz⟩
      · exact Or.inl ⟨C, hL, hz⟩
      · exact Or.inr ⟨C, hR, hz⟩
  have hBad_band : Bad_m ⊆ {z | slabCut m - 3 / 16 < r_init z ∧ r_init z < slabCut m + 3 / 16} := by
    intro z hz
    rcases hz with hL | hR
    · exact ⟨hL.2.2, lt_of_le_of_lt hL.1.2 (by linarith)⟩
    · exact ⟨lt_of_lt_of_le (by linarith) (hR.1.1 (slabCut m) rfl), hR.2.2⟩
  have hQ_clopen : ∀ w ∈ Bad_m, ∃ FQ : Finset (Set (CappedCylinder U)), FQ ⊆ FL ∪ FR ∧
      connectedComponentIn Bad_m w = ⋃ C ∈ FQ, C := by
    intro w hw
    let FQ := (FL ∪ FR).filter fun C => C ⊆ connectedComponentIn Bad_m w
    refine ⟨FQ, Finset.filter_subset _ _, ?_⟩
    ext z; constructor
    · intro hzQ
      have hzBad : z ∈ Bad_m := connectedComponentIn_subset _ _ hzQ
      rw [hBad_eq] at hzBad
      rcases Set.mem_iUnion₂.mp hzBad with ⟨C, hCmem, hzC⟩
      have hC_conn : IsPreconnected C := by
        rcases Finset.mem_union.mp hCmem with hL | hR
        · rcases hFL_spec C hL with ⟨u, _, rfl, _, _⟩; exact isPreconnected_connectedComponentIn
        · rcases hFR_spec C hR with ⟨u, _, rfl, _, _⟩; exact isPreconnected_connectedComponentIn
      have hC_sub_Bad : C ⊆ Bad_m := fun x hx => hBad_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hCmem, hx⟩
      have hC_sub_Q : C ⊆ connectedComponentIn Bad_m w := by
        rw [connectedComponentIn_eq hzQ]
        exact hC_conn.subset_connectedComponentIn hzC hC_sub_Bad
      exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCmem, hC_sub_Q⟩, hzC⟩
    · intro hzU
      rcases Set.mem_iUnion₂.mp hzU with ⟨C, hCFQ, hzC⟩
      exact (Finset.mem_filter.mp hCFQ).2 hzC
  have hQ_cpt : ∀ w ∈ Bad_m, IsCompact (connectedComponentIn Bad_m w) := fun w hw => by
    obtain ⟨FQ, hFQ_sub, hFQ_eq⟩ := hQ_clopen w hw
    rw [hFQ_eq]; refine FQ.isCompact_biUnion fun C hC => ?_
    rcases Finset.mem_union.mp (hFQ_sub hC) with hL | hR
    · rcases hFL_spec C hL with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp m).1 u hu).1
    · rcases hFR_spec C hR with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp (m + 1)).1 u hu).1
  have hGoodL_cpt : IsCompact (Ch m \ BadL m) := by
    obtain ⟨F, hF_mem, hF_all⟩ := (hCh_decomp m).2
    have hEq : Ch m \ BadL m = ⋃ C ∈ (F.filter fun C => Disjoint C (BadL m)), C := by
      ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨hzCh, hzNot⟩
        refine ⟨connectedComponentIn (Ch m) z, ⟨hF_all z hzCh, ?_⟩, mem_connectedComponentIn hzCh⟩
        rw [Set.disjoint_left]; intro y hy hzBad
        have hEqC := connectedComponentIn_eq hy
        rw [hFL_eq] at hzBad
        rcases Set.mem_iUnion₂.mp hzBad with ⟨C, hCFL, hyC⟩
        rcases hFL_spec C hCFL with ⟨u, _, rfl, _, _⟩
        have hEq2 := connectedComponentIn_eq hyC
        have hz_in : z ∈ connectedComponentIn (Ch m) u := (hEqC.trans hEq2.symm) ▸ mem_connectedComponentIn hzCh
        exact hzNot (hFL_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFL, hz_in⟩)
      · rintro ⟨C, ⟨hCF, hdisj⟩, hzC⟩
        rcases hF_mem C hCF with ⟨u, _, rfl⟩
        exact ⟨connectedComponentIn_subset _ _ hzC, fun hzBad => Set.disjoint_left.mp hdisj hzC hzBad⟩
    rw [hEq]; refine (F.filter _).isCompact_biUnion fun C hC => ?_
    rcases hF_mem C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl⟩
    exact ((hCh_decomp m).1 u hu).1
  have hGoodR_cpt : IsCompact (Ch (m + 1) \ BadR m) := by
    obtain ⟨F, hF_mem, hF_all⟩ := (hCh_decomp (m + 1)).2
    have hEq : Ch (m + 1) \ BadR m = ⋃ C ∈ (F.filter fun C => Disjoint C (BadR m)), C := by
      ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨hzCh, hzNot⟩
        refine ⟨connectedComponentIn (Ch (m + 1)) z, ⟨hF_all z hzCh, ?_⟩, mem_connectedComponentIn hzCh⟩
        rw [Set.disjoint_left]; intro y hy hzBad
        have hEqC := connectedComponentIn_eq hy
        rw [hFR_eq] at hzBad
        rcases Set.mem_iUnion₂.mp hzBad with ⟨C, hCFR, hyC⟩
        rcases hFR_spec C hCFR with ⟨u, _, rfl, _, _⟩
        have hEq2 := connectedComponentIn_eq hyC
        have hz_in : z ∈ connectedComponentIn (Ch (m + 1)) u := (hEqC.trans hEq2.symm) ▸ mem_connectedComponentIn hzCh
        exact hzNot (hFR_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFR, hz_in⟩)
      · rintro ⟨C, ⟨hCF, hdisj⟩, hzC⟩
        rcases hF_mem C hCF with ⟨u, _, rfl⟩
        exact ⟨connectedComponentIn_subset _ _ hzC, fun hzBad => Set.disjoint_left.mp hdisj hzC hzBad⟩
    rw [hEq]; refine (F.filter _).isCompact_biUnion fun C hC => ?_
    rcases hF_mem C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl⟩
    exact ((hCh_decomp (m + 1)).1 u hu).1
  have hNoPingPong : ∀ w ∈ Bad_m,
      (connectedComponentIn Bad_m w ∩ (Ch m \ BadL m)).Nonempty ∨
      (connectedComponentIn Bad_m w ∩ (Ch (m + 1) \ BadR m)).Nonempty := by
    intro w hw
    by_contra hneither
    push Not at hneither
    let Q := connectedComponentIn Bad_m w
    have hQ_isCpt : IsCompact Q := hQ_cpt w hw
    let FQ_rest := (FL ∪ FR).filter fun C => ¬ C ⊆ Q
    have hRest_eq : Bad_m \ Q = ⋃ C ∈ FQ_rest, C := by
      ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hzBad, hzNotQ⟩
        rw [hBad_eq] at hzBad
        rcases Set.mem_iUnion₂.mp hzBad with ⟨C, hCmem, hzC⟩
        exact ⟨C, Finset.mem_filter.mpr ⟨hCmem, fun hsub => hzNotQ (hsub hzC)⟩, hzC⟩
      · rintro ⟨C, hCFQ, hzC⟩
        rcases Finset.mem_filter.mp hCFQ with ⟨hCmem, hCnotSub⟩
        refine ⟨hBad_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hCmem, hzC⟩, fun hzQ => ?_⟩
        have hC_conn : IsPreconnected C := by
          rcases Finset.mem_union.mp hCmem with hL | hR
          · rcases hFL_spec C hL with ⟨u, _, rfl, _, _⟩; exact isPreconnected_connectedComponentIn
          · rcases hFR_spec C hR with ⟨u, _, rfl, _, _⟩; exact isPreconnected_connectedComponentIn
        have hC_sub_Q : C ⊆ Q := by
          change C ⊆ connectedComponentIn Bad_m w
          rw [connectedComponentIn_eq hzQ]
          exact hC_conn.subset_connectedComponentIn hzC (fun x hx => hBad_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hCmem, hx⟩)
        exact hCnotSub hC_sub_Q
    have hRest_cpt : IsCompact (Bad_m \ Q) := by
      rw [hRest_eq]; refine FQ_rest.isCompact_biUnion fun C hC => ?_
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hC).1 with hL | hR
      · rcases hFL_spec C hL with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp m).1 u hu).1
      · rcases hFR_spec C hR with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp (m + 1)).1 u hu).1
    let Rest : Set (CappedCylinder U) := (Bad_m \ Q) ∪ (Ch m \ BadL m) ∪ (Ch (m + 1) \ BadR m)
    have hRest_closed : IsClosed Rest :=
      (hRest_cpt.isClosed.union hGoodL_cpt.isClosed).union hGoodR_cpt.isClosed
    let O_band : Set (CappedCylinder U) :=
      {z | slabCut m - 3 / 16 < r_init z ∧ r_init z < slabCut m + 3 / 16}
    have hOband_open : IsOpen O_band :=
      (isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const)
    have hQ_eq : Q = O_band ∩ Restᶜ := by
      ext z; constructor
      · intro hzQ
        refine ⟨hBad_band (connectedComponentIn_subset _ _ hzQ), fun hzR => ?_⟩
        rcases hzR with (⟨_, hzNotQ⟩ | hzGL) | hzGR
        · exact hzNotQ hzQ
        · exact Set.not_nonempty_iff_eq_empty.mpr hneither.1 ⟨z, hzQ, hzGL⟩
        · exact Set.not_nonempty_iff_eq_empty.mpr hneither.2 ⟨z, hzQ, hzGR⟩
      · rintro ⟨hzBand, hzNotR⟩
        have hzLR : z ∈ Ch m ∪ Ch (m + 1) := by
          by_cases hle : r_init z ≤ slabCut m
          · left; refine ⟨fun a ha => ?_, hle⟩
            cases m with
            | zero => exact (Option.not_mem_none _ ha).elim
            | succ k => cases ha; linarith only [hzBand.1, hslab_step k]
          · right; refine ⟨fun a ha => ?_, ?_⟩
            · cases ha; linarith only [hle]
            · linarith only [hzBand.2, hslab_step m]
        by_contra hzNotQ
        apply hzNotR
        by_cases hzBad : z ∈ Bad_m
        · exact Or.inl (Or.inl ⟨hzBad, hzNotQ⟩)
        · rcases hzLR with hzL | hzR
          · exact Or.inl (Or.inr ⟨hzL, fun h => hzBad (Or.inl h)⟩)
          · exact Or.inr ⟨hzR, fun h => hzBad (Or.inr h)⟩
    have hQ_clopen_cyl : IsClopen Q := ⟨hQ_isCpt.isClosed, by rw [hQ_eq]; exact hOband_open.inter hRest_closed.isOpen_compl⟩
    have hQ_univ : Q = Set.univ :=
      isClopen_iff.mp hQ_clopen_cyl |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨w, mem_connectedComponentIn hw⟩)
    exact hnot_cpt_cyl (hQ_univ ▸ hQ_isCpt)
  let meetsGoodL : Set (CappedCylinder U) → Prop := fun Q => (Q ∩ (Ch m \ BadL m)).Nonempty
  let K_dn : Set (CappedCylinder U) :=
    {w ∈ BadR m | meetsGoodL (connectedComponentIn Bad_m w)}
  let K_up : Set (CappedCylinder U) :=
    {w ∈ BadL m | ¬ meetsGoodL (connectedComponentIn Bad_m w)}
  let FR_dn := FR.filter fun C => ∃ w ∈ C, meetsGoodL (connectedComponentIn Bad_m w)
  let FR_keep := FR.filter fun C => ¬ ∃ w ∈ C, meetsGoodL (connectedComponentIn Bad_m w)
  have hKdn_eq : K_dn = ⋃ C ∈ FR_dn, C := by
    ext z; simp only [K_dn, Set.mem_ofPred_eq, Set.mem_iUnion, FR_dn, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hzR, hmeet⟩
      have hzR' := hzR; rw [hFR_eq] at hzR'
      rcases Set.mem_iUnion₂.mp hzR' with ⟨C, hCFR, hzC⟩
      exact ⟨C, ⟨hCFR, z, hzC, hmeet⟩, hzC⟩
    · rintro ⟨C, ⟨hCFR, w, hwC, hmeet⟩, hzC⟩
      rcases hFR_spec C hCFR with ⟨u, _, rfl, _, _⟩
      have hC_sub_Bad : connectedComponentIn (Ch (m + 1)) u ⊆ Bad_m := fun x hx =>
        Or.inr (hFR_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFR, hx⟩)
      have hEqQ : connectedComponentIn Bad_m z = connectedComponentIn Bad_m w :=
        (connectedComponentIn_eq (isPreconnected_connectedComponentIn.subset_connectedComponentIn hwC hC_sub_Bad hzC)).symm
      exact ⟨hFR_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFR, hzC⟩, hEqQ ▸ hmeet⟩
  have hBadR_diff_eq : BadR m \ K_dn = ⋃ C ∈ FR_keep, C := by
    ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, FR_keep, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hzR, hzNot⟩
      have hzR' := hzR; rw [hFR_eq] at hzR'
      rcases Set.mem_iUnion₂.mp hzR' with ⟨C, hCFR, hzC⟩
      refine ⟨C, ⟨hCFR, fun ⟨w, hwC, hmeet⟩ => hzNot ?_⟩, hzC⟩
      exact hKdn_eq ▸ Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCFR, w, hwC, hmeet⟩, hzC⟩
    · rintro ⟨C, ⟨hCFR, hno⟩, hzC⟩
      refine ⟨hFR_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hCFR, hzC⟩, fun hzDn => ?_⟩
      exact hno ⟨z, hzC, hzDn.2⟩
  let FL_up := FL.filter fun C => ∃ w ∈ C, ¬ meetsGoodL (connectedComponentIn Bad_m w)
  let FL_keep := FL.filter fun C => ¬ ∃ w ∈ C, ¬ meetsGoodL (connectedComponentIn Bad_m w)
  have hKup_eq : K_up = ⋃ C ∈ FL_up, C := by
    ext z; simp only [K_up, Set.mem_ofPred_eq, Set.mem_iUnion, FL_up, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hzL, hnot⟩
      have hzL' := hzL; rw [hFL_eq] at hzL'
      rcases Set.mem_iUnion₂.mp hzL' with ⟨C, hCFL, hzC⟩
      exact ⟨C, ⟨hCFL, z, hzC, hnot⟩, hzC⟩
    · rintro ⟨C, ⟨hCFL, w, hwC, hnot⟩, hzC⟩
      rcases hFL_spec C hCFL with ⟨u, _, rfl, _, _⟩
      have hC_sub_Bad : connectedComponentIn (Ch m) u ⊆ Bad_m := fun x hx =>
        Or.inl (hFL_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFL, hx⟩)
      have hEqQ : connectedComponentIn Bad_m z = connectedComponentIn Bad_m w :=
        (connectedComponentIn_eq (isPreconnected_connectedComponentIn.subset_connectedComponentIn hwC hC_sub_Bad hzC)).symm
      exact ⟨hFL_eq ▸ Set.mem_iUnion₂.mpr ⟨_, hCFL, hzC⟩, hEqQ ▸ hnot⟩
  have hBadL_diff_eq : BadL m \ K_up = ⋃ C ∈ FL_keep, C := by
    ext z; simp only [Set.mem_sdiff, Set.mem_iUnion, FL_keep, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hzL, hzNot⟩
      have hzL' := hzL; rw [hFL_eq] at hzL'
      rcases Set.mem_iUnion₂.mp hzL' with ⟨C, hCFL, hzC⟩
      refine ⟨C, ⟨hCFL, fun ⟨w, hwC, hnot⟩ => hzNot ?_⟩, hzC⟩
      exact hKup_eq ▸ Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCFL, w, hwC, hnot⟩, hzC⟩
    · rintro ⟨C, ⟨hCFL, hno⟩, hzC⟩
      refine ⟨hFL_eq ▸ Set.mem_iUnion₂.mpr ⟨C, hCFL, hzC⟩, fun hzUp => ?_⟩
      exact hno ⟨z, hzC, hzUp.2⟩
  have hKdn_cpt : IsCompact K_dn := by
    rw [hKdn_eq]; refine FR_dn.isCompact_biUnion fun C hC => ?_
    rcases hFR_spec C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp (m + 1)).1 u hu).1
  have hKup_cpt : IsCompact K_up := by
    rw [hKup_eq]; refine FL_up.isCompact_biUnion fun C hC => ?_
    rcases hFL_spec C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp m).1 u hu).1
  have hChR_diff_cpt : IsCompact (Ch (m + 1) \ K_dn) := by
    have hEq : Ch (m + 1) \ K_dn = (Ch (m + 1) \ BadR m) ∪ (BadR m \ K_dn) := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        by_cases h : z ∈ BadR m
        · exact Or.inr ⟨h, hz2⟩
        · exact Or.inl ⟨hz1, h⟩
      · rintro (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
        · exact ⟨hz1, fun h => hz2 h.1⟩
        · exact ⟨hz1.1, hz2⟩
    rw [hEq]; refine hGoodR_cpt.union ?_
    rw [hBadR_diff_eq]; refine FR_keep.isCompact_biUnion fun C hC => ?_
    rcases hFR_spec C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp (m + 1)).1 u hu).1
  have hChL_diff_cpt : IsCompact (Ch m \ K_up) := by
    have hEq : Ch m \ K_up = (Ch m \ BadL m) ∪ (BadL m \ K_up) := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        by_cases h : z ∈ BadL m
        · exact Or.inr ⟨h, hz2⟩
        · exact Or.inl ⟨hz1, h⟩
      · rintro (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
        · exact ⟨hz1, fun h => hz2 h.1⟩
        · exact ⟨hz1.1, hz2⟩
    rw [hEq]; refine hGoodL_cpt.union ?_
    rw [hBadL_diff_eq]; refine FL_keep.isCompact_biUnion fun C hC => ?_
    rcases hFL_spec C (Finset.mem_filter.mp hC).1 with ⟨u, hu, rfl, _, _⟩; exact ((hCh_decomp m).1 u hu).1
  have hKdn_Kup_disj : Disjoint K_dn K_up := by
    rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.2 hz1.2
  have hKdn_bound : ∀ w ∈ K_dn, (Wctrl.r w).1 < slabCut m + 1 / 8 - 2 * g m ∧
      slabCut m - g m / 2 > (Wctrl.r w).1 - 1 / 8 ∧ slabCut m - g m / 2 < (Wctrl.r w).1 + 1 / 8 := by
    intro w hw
    have hwR := hw.1
    have hnot_sub : ¬ (targetPath (m + 1) w '' Set.univ ⊆ Ch (m + 1)) := fun hsub => by
      have hconn : IsConnected (targetPath (m + 1) w '' Set.univ) :=
        isConnected_univ.image _ (htarget_cont (m + 1) w).continuousOn
      have h0 := hconn.isPreconnected.subset_connectedComponentIn ⟨1, trivial, htarget_1 (m + 1) w⟩ hsub
        ⟨0, trivial, rfl⟩
      exact Set.disjoint_left.mp hwR.2.1 h0 (htarget_0 (m + 1) w)
    rcases Set.not_subset.mp hnot_sub with ⟨_, ⟨s₁, _, rfl⟩, hs₁_not⟩
    have hs₁_lt : r_init (targetPath (m + 1) w s₁) < slabCut m := by
      by_contra hge; push Not at hge
      have hd := abs_lt.mp (htarget_drift (m + 1) w s₁)
      have hle : r_init (targetPath (m + 1) w s₁) ≤ slabCut (m + 1) := by
        linarith only [hwR.2.2, hslab_step m, hd.2]
      exact hs₁_not ⟨fun a ha => by cases ha; exact hge, hle⟩
    have hw_ge : slabCut m ≤ r_init w := hwR.1.1 (slabCut m) rfl
    let φ : ℝ → ℝ := fun t => r_init (targetPath (m + 1) w (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    have hφ_cont : Continuous φ := hr_cont.comp ((htarget_cont (m + 1) w).comp continuous_projIcc)
    have hφ_s1 : φ s₁.1 = r_init (targetPath (m + 1) w s₁) := by simp [φ, Set.projIcc_of_mem _ s₁.2]
    have hφ_1 : φ 1 = r_init w := by
      dsimp only [φ]
      rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) from Set.projIcc_right zero_le_one,
        show targetPath (m + 1) w 1 = w from htarget_1 (m + 1) w]
    have hmem_Icc : slabCut m ∈ Set.Icc (φ s₁.1) (φ 1) := ⟨by linarith only [hs₁_lt, hφ_s1], by linarith only [hw_ge, hφ_1]⟩
    obtain ⟨t_star, _, ht_eq⟩ := intermediate_value_Icc s₁.2.2 hφ_cont.continuousOn hmem_Icc
    let s_star : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t_star
    let z_star : CappedCylinder U := targetPath (m + 1) w s_star
    have hz_eq : r_init z_star = slabCut m := ht_eq
    have hz_ge_m : (m : ℝ) ≤ (Wctrl.r z_star).1 := by
      have h1 := (hslab_Ioo m).1; have h2 := (abs_lt.mp (hr_128 z_star)).2; linarith only [h1, h2, hz_eq]
    have hz_eps : |r_init z_star - (Wctrl.r z_star).1| < g m / 4 :=
      lt_of_lt_of_le (hr_eps z_star) (antitonePL_le_of_ge (fun _ _ h => div_le_div_of_nonneg_right (hg_anti h) (by norm_num)) hz_ge_m)
    have hw_le_m3 : (Wctrl.r w).1 ≤ (m : ℝ) + 3 := by
      have h1 := (hslab_Ioo m).2; have h2 := (abs_lt.mp (hr_128 w)).1; linarith only [h1, h2, hwR.2.2]
    have hdist_wz : |(Wctrl.r w).1 - (Wctrl.r z_star).1| ≤ 1 / 8 - 4 * g m := by
      have h1 := (hg_slack m w hw_le_m3)
      dsimp only [z_star, targetPath, capFreeTargetPath]
      split_ifs with hev
      · have hR := h1.1 1 s_star; rw [show D.R₀ (1, w) = w from D.R₀.apply_one w] at hR; exact hR
      · have hR := h1.2 1 s_star; rw [show D.R₁ (1, w) = w from D.R₁.apply_one w] at hR; exact hR
    have hw_gt_m : (m : ℝ) ≤ (Wctrl.r w).1 := by
      have h1 := (hslab_Ioo m).1; have h2 := (abs_lt.mp (hr_128 w)).2; linarith only [h1, h2, hw_ge]
    have hw_eps : |r_init w - (Wctrl.r w).1| < g m / 4 :=
      lt_of_lt_of_le (hr_eps w) (antitonePL_le_of_ge (fun _ _ h => div_le_div_of_nonneg_right (hg_anti h) (by norm_num)) hw_gt_m)
    have hgm_pos := (hg_bd m).1
    have hgm_le := (hg_bd m).2
    have h1 := abs_lt.mp hz_eps; have h2 := abs_le.mp hdist_wz; have h3 := abs_lt.mp hw_eps
    refine ⟨by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq],
      by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq],
      by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq]⟩
  have hKup_bound : ∀ w ∈ K_up, slabCut m - 1 / 8 + 2 * g m < (Wctrl.r w).1 ∧
      slabCut m + g m / 2 > (Wctrl.r w).1 - 1 / 8 ∧ slabCut m + g m / 2 < (Wctrl.r w).1 + 1 / 8 := by
    intro w hw
    have hwL := hw.1
    have hnot_sub : ¬ (targetPath m w '' Set.univ ⊆ Ch m) := fun hsub => by
      have hconn : IsConnected (targetPath m w '' Set.univ) :=
        isConnected_univ.image _ (htarget_cont m w).continuousOn
      have h0 := hconn.isPreconnected.subset_connectedComponentIn ⟨1, trivial, htarget_1 m w⟩ hsub
        ⟨0, trivial, rfl⟩
      exact Set.disjoint_left.mp hwL.2.1 h0 (htarget_0 m w)
    rcases Set.not_subset.mp hnot_sub with ⟨_, ⟨s₁, _, rfl⟩, hs₁_not⟩
    have hs₁_gt : slabCut m < r_init (targetPath m w s₁) := by
      by_contra hle; push Not at hle
      have hd := abs_lt.mp (htarget_drift m w s₁)
      have hlo : ∀ a ∈ loOpt m, a ≤ r_init (targetPath m w s₁) := fun a ha => by
        cases m with
        | zero => exact (Option.not_mem_none _ ha).elim
        | succ k => cases ha; linarith only [hwL.2.2, hslab_step k, hd.1]
      exact hs₁_not ⟨hlo, hle⟩
    have hw_le : r_init w ≤ slabCut m := hwL.1.2
    let φ : ℝ → ℝ := fun t => r_init (targetPath m w (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    have hφ_cont : Continuous φ := hr_cont.comp ((htarget_cont m w).comp continuous_projIcc)
    have hφ_s1 : φ s₁.1 = r_init (targetPath m w s₁) := by simp [φ, Set.projIcc_of_mem _ s₁.2]
    have hφ_1 : φ 1 = r_init w := by
      dsimp only [φ]
      rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) from Set.projIcc_right zero_le_one,
        show targetPath m w 1 = w from htarget_1 m w]
    have hmem_Icc : slabCut m ∈ Set.Icc (φ 1) (φ s₁.1) := ⟨by linarith only [hw_le, hφ_1], by linarith only [hs₁_gt, hφ_s1]⟩
    obtain ⟨t_star, _, ht_eq⟩ := intermediate_value_Icc' s₁.2.2 hφ_cont.continuousOn hmem_Icc
    let s_star : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t_star
    let z_star : CappedCylinder U := targetPath m w s_star
    have hz_eq : r_init z_star = slabCut m := ht_eq
    have hz_ge_m : (m : ℝ) ≤ (Wctrl.r z_star).1 := by
      have h1 := (hslab_Ioo m).1; have h2 := (abs_lt.mp (hr_128 z_star)).2; linarith only [h1, h2, hz_eq]
    have hz_eps : |r_init z_star - (Wctrl.r z_star).1| < g m / 4 :=
      lt_of_lt_of_le (hr_eps z_star) (antitonePL_le_of_ge (fun _ _ h => div_le_div_of_nonneg_right (hg_anti h) (by norm_num)) hz_ge_m)
    have hw_le_m3 : (Wctrl.r w).1 ≤ (m : ℝ) + 3 := by
      have h1 := (hslab_Ioo m).2; have h2 := (abs_lt.mp (hr_128 w)).1; linarith only [h1, h2, hw_le]
    have hdist_wz : |(Wctrl.r w).1 - (Wctrl.r z_star).1| ≤ 1 / 8 - 4 * g m := by
      have h1 := (hg_slack m w hw_le_m3)
      dsimp only [z_star, targetPath, capFreeTargetPath]
      split_ifs with hev
      · have hR := h1.1 1 s_star; rw [show D.R₀ (1, w) = w from D.R₀.apply_one w] at hR; exact hR
      · have hR := h1.2 1 s_star; rw [show D.R₁ (1, w) = w from D.R₁.apply_one w] at hR; exact hR
    have hw_gt_m : (m : ℝ) ≤ (Wctrl.r w).1 := by
      have h1 := (hslab_Ioo m).1; have h2 := (abs_lt.mp (hr_128 w)).2; linarith only [h1, h2, hwL.2.2]
    have hw_eps : |r_init w - (Wctrl.r w).1| < g m / 4 :=
      lt_of_lt_of_le (hr_eps w) (antitonePL_le_of_ge (fun _ _ h => div_le_div_of_nonneg_right (hg_anti h) (by norm_num)) hw_gt_m)
    have hgm_pos := (hg_bd m).1
    have hgm_le := (hg_bd m).2
    have h1 := abs_lt.mp hz_eps; have h2 := abs_le.mp hdist_wz; have h3 := abs_lt.mp hw_eps
    refine ⟨by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq],
      by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq],
      by linarith only [hgm_pos, hgm_le, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hz_eq]⟩
  have hsep : ∃ V_dn V_up : Set (CappedCylinder U),
      IsOpen V_dn ∧ IsOpen V_up ∧ K_dn ⊆ V_dn ∧ K_up ⊆ V_up ∧ Disjoint V_dn V_up := by
    by_cases h1 : K_dn = ∅
    · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, h1 ▸ Set.Subset.refl _, Set.subset_univ _,
        Set.disjoint_left.mpr fun _ h => False.elim h⟩
    · by_cases h2 : K_up = ∅
      · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.subset_univ _, h2 ▸ Set.Subset.refl _,
          Set.disjoint_right.mpr fun _ h => False.elim h⟩
      · have h1_ne : (Subtype.val '' K_dn : Set (P × unitInterval)).Nonempty :=
          (Set.nonempty_iff_ne_empty.mpr h1).image _
        have h2_ne : (Subtype.val '' K_up : Set (P × unitInterval)).Nonempty :=
          (Set.nonempty_iff_ne_empty.mpr h2).image _
        have hK1_cl : IsClosed (Subtype.val '' K_dn : Set (P × unitInterval)) :=
          (hKdn_cpt.image continuous_subtype_val).isClosed
        have hK2_cl : IsClosed (Subtype.val '' K_up : Set (P × unitInterval)) :=
          (hKup_cpt.image continuous_subtype_val).isClosed
        let d₁ : CappedCylinder U → ℝ := fun z => Metric.infDist z.1 (Subtype.val '' K_dn)
        let d₂ : CappedCylinder U → ℝ := fun z => Metric.infDist z.1 (Subtype.val '' K_up)
        have hd₁_cont : Continuous d₁ := (Metric.continuous_infDist_pt _).comp continuous_subtype_val
        have hd₂_cont : Continuous d₂ := (Metric.continuous_infDist_pt _).comp continuous_subtype_val
        refine ⟨{z | d₁ z < d₂ z}, {z | d₂ z < d₁ z},
          isOpen_lt hd₁_cont hd₂_cont, isOpen_lt hd₂_cont hd₁_cont,
          fun z hz => ?_, fun z hz => ?_,
          Set.disjoint_left.mpr fun z (hz1 : d₁ z < d₂ z) (hz2 : d₂ z < d₁ z) => lt_asymm hz1 hz2⟩
        · change d₁ z < d₂ z
          dsimp only [d₁, d₂]
          rw [Metric.infDist_zero_of_mem (show z.1 ∈ Subtype.val '' K_dn from ⟨z, hz, rfl⟩)]
          refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 => ?_)
          rcases (hK2_cl.mem_iff_infDist_zero h2_ne).mpr h0 with ⟨z', hz', hz'Eq⟩
          exact Set.disjoint_left.mp hKdn_Kup_disj hz (Subtype.ext hz'Eq ▸ hz')
        · change d₂ z < d₁ z
          dsimp only [d₁, d₂]
          rw [Metric.infDist_zero_of_mem (show z.1 ∈ Subtype.val '' K_up from ⟨z, hz, rfl⟩)]
          refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 => ?_)
          rcases (hK1_cl.mem_iff_infDist_zero h1_ne).mpr h0 with ⟨z', hz', hz'Eq⟩
          exact Set.disjoint_right.mp hKdn_Kup_disj hz (Subtype.ext hz'Eq ▸ hz')
  obtain ⟨V_dn, V_up, hVdn_open, hVup_open, hKdn_Vdn, hKup_Vup, hV_disj⟩ := hsep
  let U_dn : Set (CappedCylinder U) :=
    V_dn ∩ {z | slabCut m - 1 / 4 < r_init z ∧ r_init z < slabCut m + 1 / 4} ∩
      (Ch (m + 1) \ K_dn)ᶜ ∩
      {z | (Wctrl.r z).1 < slabCut m + 1 / 8 - 2 * g m ∧
        slabCut m - g m / 2 > (Wctrl.r z).1 - 1 / 8 ∧ slabCut m - g m / 2 < (Wctrl.r z).1 + 1 / 8}
  let U_up : Set (CappedCylinder U) :=
    V_up ∩ {z | slabCut m - 1 / 4 < r_init z ∧ r_init z < slabCut m + 1 / 4} ∩
      (Ch m \ K_up)ᶜ ∩
      {z | slabCut m - 1 / 8 + 2 * g m < (Wctrl.r z).1 ∧
        slabCut m + g m / 2 > (Wctrl.r z).1 - 1 / 8 ∧ slabCut m + g m / 2 < (Wctrl.r z).1 + 1 / 8}
  have hUdn_open : IsOpen U_dn :=
    ((hVdn_open.inter ((isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const))).inter
      hChR_diff_cpt.isClosed.isOpen_compl).inter
      ((isOpen_lt hr_ctrl_cont continuous_const).inter
        ((isOpen_lt (hr_ctrl_cont.sub continuous_const) continuous_const).inter
          (isOpen_lt continuous_const (hr_ctrl_cont.add continuous_const))))
  have hUup_open : IsOpen U_up :=
    ((hVup_open.inter ((isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const))).inter
      hChL_diff_cpt.isClosed.isOpen_compl).inter
      ((isOpen_lt continuous_const hr_ctrl_cont).inter
        ((isOpen_lt (hr_ctrl_cont.sub continuous_const) continuous_const).inter
          (isOpen_lt continuous_const (hr_ctrl_cont.add continuous_const))))
  have hKdn_Udn : K_dn ⊆ U_dn := fun w hw =>
    ⟨⟨⟨hKdn_Vdn hw, ⟨lt_of_lt_of_le (by linarith) (hw.1.1.1 (slabCut m) rfl),
      lt_trans hw.1.2.2 (by linarith)⟩⟩, fun h => h.2 hw⟩, hKdn_bound w hw⟩
  have hKup_Uup : K_up ⊆ U_up := fun w hw =>
    ⟨⟨⟨hKup_Vup hw, ⟨lt_trans (by linarith) hw.1.2.2, lt_of_le_of_lt hw.1.1.2 (by linarith)⟩⟩,
      fun h => h.2 hw⟩, hKup_bound w hw⟩
  refine ⟨K_dn, U_dn, K_up, U_up, hKdn_cpt, hUdn_open, hKdn_Udn, fun _ hw => hw.1,
    hKup_cpt, hUup_open, hKup_Uup, fun _ hw => hw.1,
    hV_disj.mono (fun _ hz => hz.1.1.1) (fun _ hz => hz.1.1.1),
    fun _ hz => hz.1.1.2, fun _ hz => hz.1.1.2,
    Set.disjoint_left.mpr fun _ hz => hz.1.2,
    Set.disjoint_left.mpr fun _ hz => hz.1.2,
    fun _ hz => hz.2, fun _ hz => hz.2, ?_, ?_⟩
  · intro w hw
    have hwBad : w ∈ Bad_m := by rcases hw with h | h; exact Or.inl h.1; exact Or.inr h.1
    have hmeetL : meetsGoodL (connectedComponentIn Bad_m w) := by
      rcases hw with ⟨_, hnotUp⟩ | ⟨_, hm⟩
      · by_contra hno; exact hnotUp ⟨by assumption, hno⟩
      · exact hm
    rcases hmeetL with ⟨z₀, hz₀Q, hz₀GL⟩
    let Q := connectedComponentIn Bad_m w
    let C₀ := connectedComponentIn (Ch m) z₀
    have hC₀_good : (C₀ ∩ targetM m).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint C₀ (targetM m) := Set.disjoint_iff_inter_eq_empty.mpr hemp
      rcases hbad_dichot m z₀ hz₀GL.1 hdisj with hL | ⟨k, hkEq, hR⟩
      · exact hz₀GL.2 ⟨hz₀GL.1, hdisj, hL z₀ (mem_connectedComponentIn hz₀GL.1)⟩
      · have hz₀_band := hBad_band (connectedComponentIn_subset _ _ hz₀Q)
        subst hkEq; linarith only [hz₀_band.1, hR z₀ (mem_connectedComponentIn hz₀GL.1), hslab_step k]
    have hC₀_sub : C₀ ⊆ Ch m \ BadL m := fun x hx => ⟨connectedComponentIn_subset _ _ hx, fun hxBad => by
      have hEq := connectedComponentIn_eq hx
      rcases hC₀_good with ⟨u, hu1, hu2⟩
      exact Set.disjoint_left.mp hxBad.2.1 (hEq.symm ▸ hu1) hu2⟩
    have hQ_sub : Q ⊆ (BadL m \ K_up) ∪ K_dn := fun x hx => by
      have hxBad : x ∈ Bad_m := connectedComponentIn_subset _ _ hx
      have hEqQ : connectedComponentIn Bad_m x = Q := (connectedComponentIn_eq hx).symm
      rcases hxBad with hxL | hxR
      · exact Or.inl ⟨hxL, fun hUp => hUp.2 (hEqQ ▸ ⟨z₀, hz₀Q, hz₀GL⟩)⟩
      · exact Or.inr ⟨hxR, hEqQ ▸ ⟨z₀, hz₀Q, hz₀GL⟩⟩
    have hQ_conn : IsConnected Q := ⟨⟨w, mem_connectedComponentIn hwBad⟩, isPreconnected_connectedComponentIn⟩
    have hC₀_conn : IsConnected C₀ := ⟨⟨z₀, mem_connectedComponentIn hz₀GL.1⟩, isPreconnected_connectedComponentIn⟩
    refine ⟨Q ∪ C₀, ⟨⟨w, Or.inl (mem_connectedComponentIn hwBad)⟩,
        hQ_conn.isPreconnected.union' ⟨z₀, hz₀Q, mem_connectedComponentIn hz₀GL.1⟩ hC₀_conn.isPreconnected⟩, ?_, ?_,
      Or.inl (mem_connectedComponentIn hwBad), ?_⟩
    · rintro x (hxQ | hxC)
      · rcases hQ_sub hxQ with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · exact Or.inl (Or.inl (hC₀_sub hxC))
    · rintro x (hxQ | hxC) k rfl hxBadRk
      · have hb := hBad_band (connectedComponentIn_subset _ _ hxQ)
        linarith only [hb.1, hxBadRk.2.2, hslab_step k]
      · have hEq := connectedComponentIn_eq hxC
        rcases hC₀_good with ⟨u, hu1, hu2⟩
        exact Set.disjoint_left.mp hxBadRk.2.1 (hEq.symm ▸ hu1) hu2
    · rcases hC₀_good with ⟨u, hu1, hu2⟩; exact ⟨u, Or.inr hu1, hu2⟩
  · intro w hw
    have hwBad : w ∈ Bad_m := by rcases hw with h | h; exact Or.inr h.1; exact Or.inl h.1
    have hnotMeetL : ¬ meetsGoodL (connectedComponentIn Bad_m w) := by
      rcases hw with ⟨_, hnotDn⟩ | ⟨_, hno⟩
      · intro hm; exact hnotDn ⟨by assumption, hm⟩
      · exact hno
    have hmeetR : (connectedComponentIn Bad_m w ∩ (Ch (m + 1) \ BadR m)).Nonempty :=
      (hNoPingPong w hwBad).resolve_left hnotMeetL
    rcases hmeetR with ⟨z₀, hz₀Q, hz₀GR⟩
    let Q := connectedComponentIn Bad_m w
    let C₀ := connectedComponentIn (Ch (m + 1)) z₀
    have hC₀_good : (C₀ ∩ targetM (m + 1)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint C₀ (targetM (m + 1)) := Set.disjoint_iff_inter_eq_empty.mpr hemp
      rcases hbad_dichot (m + 1) z₀ hz₀GR.1 hdisj with hL | ⟨k, hkEq, hR⟩
      · have hz₀_band := hBad_band (connectedComponentIn_subset _ _ hz₀Q)
        linarith only [hz₀_band.2, hL z₀ (mem_connectedComponentIn hz₀GR.1), hslab_step m]
      · have hk : k = m := Nat.succ.inj hkEq.symm; subst hk
        exact hz₀GR.2 ⟨hz₀GR.1, hdisj, hR z₀ (mem_connectedComponentIn hz₀GR.1)⟩
    have hC₀_sub : C₀ ⊆ Ch (m + 1) \ BadR m := fun x hx => ⟨connectedComponentIn_subset _ _ hx, fun hxBad => by
      have hEq := connectedComponentIn_eq hx
      rcases hC₀_good with ⟨u, hu1, hu2⟩
      exact Set.disjoint_left.mp hxBad.2.1 (hEq.symm ▸ hu1) hu2⟩
    have hnotQ : ¬ meetsGoodL Q := hnotMeetL
    have hQ_sub : Q ⊆ (BadR m \ K_dn) ∪ K_up := fun x hx => by
      have hxBad : x ∈ Bad_m := connectedComponentIn_subset _ _ hx
      have hEqQ : connectedComponentIn Bad_m x = Q := (connectedComponentIn_eq hx).symm
      rcases hxBad with hxL | hxR
      · exact Or.inr ⟨hxL, hEqQ.symm ▸ hnotQ⟩
      · exact Or.inl ⟨hxR, fun hDn => hnotQ (hEqQ ▸ hDn.2)⟩
    have hQ_conn : IsConnected Q := ⟨⟨w, mem_connectedComponentIn hwBad⟩, isPreconnected_connectedComponentIn⟩
    have hC₀_conn : IsConnected C₀ := ⟨⟨z₀, mem_connectedComponentIn hz₀GR.1⟩, isPreconnected_connectedComponentIn⟩
    refine ⟨Q ∪ C₀, ⟨⟨w, Or.inl (mem_connectedComponentIn hwBad)⟩,
        hQ_conn.isPreconnected.union' ⟨z₀, hz₀Q, mem_connectedComponentIn hz₀GR.1⟩ hC₀_conn.isPreconnected⟩, ?_, ?_,
      Or.inl (mem_connectedComponentIn hwBad), ?_⟩
    · rintro x (hxQ | hxC)
      · rcases hQ_sub hxQ with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · exact Or.inl (Or.inl (hC₀_sub hxC))
    · rintro x (hxQ | hxC) hxBadL
      · have hb := hBad_band (connectedComponentIn_subset _ _ hxQ)
        linarith only [hb.2, hxBadL.2.2, hslab_step m]
      · have hEq := connectedComponentIn_eq hxC
        rcases hC₀_good with ⟨u, hu1, hu2⟩
        exact Set.disjoint_left.mp hxBadL.2.1 (hEq.symm ▸ hu1) hu2
    · rcases hC₀_good with ⟨u, hu1, hu2⟩; exact ⟨u, Or.inr hu1, hu2⟩

/-- **Part 1 Main Theorem — Cap-Free Collar-Independent Smooth Proper Control Map & Regular Walls
(`exists_capFree_collar_walls_5d`)**:
For ANY contractible smooth 4-manifold `P`, ANY `Wctrl` with `δ ≤ 1 / 8`:
constructs a collar-independent `C^∞` proper control map `r_sm` (`|r_sm w - (Wctrl.r w).1| < 1 / 8`),
simultaneous 3-manifold regular cuts `slabCut k ∈ Ioo (k + 63/64, k + 65/64)` (`⊆ (k + 3/4, k + 5/4)`),
and proper-collar Morse function `f` with disjoint open collars `V₀'', V₁''` satisfying ALL THREE
cap-free conditions:
- `(CF₀)`: every connected component of `{ r_sm ≤ slabCut 0 }` intersects `M₀`,
- `(CF_odd)`: every connected component of `{ slabCut (2k+1) ≤ r_sm ≤ slabCut (2k+2) }` intersects `M₀`,
- `(CF_even)`: every connected component of `{ slabCut (2k) ≤ r_sm ≤ slabCut (2k+1) }` intersects `M₁`! -/
theorem exists_capFree_collar_walls_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    let _ := cappedChartedSpace hU
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (f : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U)),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w ∈ V₀'' ∪ V₁'', f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      (∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁'', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) ∧
      (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) ∧
      (∀ w : CappedCylinder U, r_sm w ≤ slabCut 0 →
        (connectedComponentIn {z : CappedCylinder U | r_sm z ≤ slabCut 0} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k + 1) ≤ r_sm w → r_sm w ≤ slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U | slabCut (2 * k + 1) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k) ≤ r_sm w → r_sm w ≤ slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U | slabCut (2 * k) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty) := by
  classical
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) := isManifold_cappedCylinder hU
  have : ConnectedSpace (CappedCylinder U) := connectedSpace_cappedCylinder_of_contractible D
  -- Noncompactness of `CappedCylinder U` (since `U ≃ₜ Euc4` embeds as closed `M₁`).
  have hnot_cpt_cyl : ¬ IsCompact (Set.univ : Set (CappedCylinder U)) := by
    intro hcpt
    have hM1_cpt : IsCompact (Set.range (cappedTop U)) := hcpt.of_isClosed_subset (isClosed_range_cappedTop U) (Set.subset_univ _)
    have hU_cpt : IsCompact (Set.univ : Set U) := by
      have hEq : (Set.univ : Set U) = (cappedTopHomeoRange U).symm '' Set.univ := by
        ext u; exact ⟨fun _ => ⟨cappedTopHomeoRange U u, trivial, (cappedTopHomeoRange U).left_inv u⟩, fun _ => trivial⟩
      rw [hEq]
      have : CompactSpace (Set.range (cappedTop U)) := isCompact_iff_compactSpace.mp hM1_cpt
      exact isCompact_univ.image (cappedTopHomeoRange U).symm.continuous
    have hEuc_cpt : IsCompact (Set.univ : Set Euc4) := by
      have hEq : (Set.univ : Set Euc4) = eU '' Set.univ := by rw [Set.image_univ, eU.surjective.range_eq]
      rw [hEq]; exact hU_cpt.image eU.continuous
    have hbdd : Bornology.IsBounded (Set.univ : Set Euc4) := hEuc_cpt.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euc4)
    let v : Euc4 := EuclideanSpace.single (0 : Fin 4) (|R| + 1)
    have hv := hR (Set.mem_univ v)
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hnorm : ‖v‖ = |R| + 1 := by
      simp [v, PiLp.norm_single, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
    linarith [le_abs_self R]
  -- Step 1: Gap sequence & ultra-tight collar-independent `r_init`.
  obtain ⟨g, hg_bd, hg_anti, hg_slack⟩ := exists_gap_sequence_cappedCylinder Wctrl hδ_le
  obtain ⟨r_init, slabCut, f, V₀', V₁', hr_cyl, hr_int, hr_eps, hr_128, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁'_disj, hM₀_V₀', hM₁_V₁', hV₁'_O₁,
    hf_bot, hf_top, hf_collar, hf_offU, hf_bounds, hr_indep_bot, hr_indep_top,
    hslab_mono, hslab_Ioo, hslab_step, hreg_int, hreg_bot, hreg_top⟩ :=
    exists_tight_collar_independent_regular_walls hU D eU Wctrl (fun n => (hg_bd n).1) (fun n => (hg_bd n).2) hg_anti
  have hr_cont : Continuous r_init := hr_cyl.continuous
  have hr_ctrl_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  have hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_init ∘ cappedBottom U) :=
    hr_cyl.comp (contMDiff_cappedBottom hU)
  have hr_top_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
      (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_init (cappedTop U u)) :=
    hr_cyl.comp (contMDiff_cappedTop hU)
  -- Chamber family `Ch m` (`m = 0` is `{r_init ≤ slabCut 0}`, `m = k+1` is `[slabCut k, slabCut (k+1)]`),
  -- with target boundary `targetM m`: even `m` → `M₀` (`D.R₀`), odd `m` → `M₁` (`D.R₁`)!
  let loOpt := capFreeLoOpt slabCut
  let Ch := capFreeCh r_init slabCut
  let targetM := capFreeTargetM U
  let targetPath := capFreeTargetPath D
  have htarget_cont : ∀ m w, Continuous (targetPath m w) := fun m w => by
    change Continuous (fun s : unitInterval => if Even m then D.R₀ (s, w) else D.R₁ (s, w))
    split_ifs
    · exact D.R₀.continuous.comp (continuous_id.prodMk continuous_const)
    · exact D.R₁.continuous.comp (continuous_id.prodMk continuous_const)
  have htarget_0 : ∀ m w, targetPath m w 0 ∈ targetM m := fun m w => by
    dsimp only [targetPath, capFreeTargetPath, targetM, capFreeTargetM]; split_ifs
    · exact ⟨D.r₀ w, (D.R₀.map_zero_left w).symm⟩
    · exact ⟨D.r₁ w, (D.R₁.map_zero_left w).symm⟩
  have htarget_1 : ∀ m w, targetPath m w 1 = w := fun m w => by
    dsimp only [targetPath, capFreeTargetPath]; split_ifs
    · exact D.R₀.map_one_left w
    · exact D.R₁.map_one_left w
  have htarget_drift : ∀ m w s, |r_init (targetPath m w s) - r_init w| < 9 / 64 := fun m w s => by
    have htr : |(Wctrl.r (targetPath m w s)).1 - (Wctrl.r w).1| < 1 / 8 := by
      dsimp only [targetPath, capFreeTargetPath]; split_ifs
      · have h1 : dist (Wctrl.r (D.R₀ (s, w))) (Wctrl.r (D.R₀ (1, w))) <
            δ (Wctrl.r (D.R₀ (s, w))) := by
          have h0 := Wctrl.track_H₀ w (unitInterval.symm s) 0
          change dist (Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm s), w)))
              (Wctrl.r (D.R₀ (unitInterval.symm 0, w))) <
            δ (Wctrl.r (D.R₀ (unitInterval.symm (unitInterval.symm s), w))) at h0
          rwa [unitInterval.symm_symm, unitInterval.symm_zero] at h0
        rw [show D.R₀ (1, w) = w from D.R₀.apply_one w, Subtype.dist_eq, Real.dist_eq] at h1
        exact lt_of_lt_of_le h1 (hδ_le _)
      · have h1 : dist (Wctrl.r (D.R₁ (s, w))) (Wctrl.r (D.R₁ (1, w))) <
            δ (Wctrl.r (D.R₁ (s, w))) := by
          have h0 := Wctrl.track_H₁ w (unitInterval.symm s) 0
          change dist (Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm s), w)))
              (Wctrl.r (D.R₁ (unitInterval.symm 0, w))) <
            δ (Wctrl.r (D.R₁ (unitInterval.symm (unitInterval.symm s), w))) at h0
          rwa [unitInterval.symm_symm, unitInterval.symm_zero] at h0
        rw [show D.R₁ (1, w) = w from D.R₁.apply_one w, Subtype.dist_eq, Real.dist_eq] at h1
        exact lt_of_lt_of_le h1 (hδ_le _)
    have h1 := abs_lt.mp (hr_128 (targetPath m w s))
    have h2 := abs_lt.mp (hr_128 w)
    have h3 := abs_lt.mp htr
    rw [abs_lt]; exact ⟨by linarith only [h1.1, h2.2, h3.1], by linarith only [h1.2, h2.1, h3.2]⟩
  have hCh_cpt : ∀ m : ℕ, IsCompact (Ch m) := fun m => by
    cases m with
    | zero =>
      have hEq : Ch 0 = r_init ⁻¹' Set.Iic (slabCut 0) := by ext z; simp [Ch, capFreeCh, capFreeLoOpt]
      rw [hEq]; exact isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut 0)
    | succ k =>
      have hEq : Ch (k + 1) = r_init ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)) := by
        ext z; simp [Ch, capFreeCh, capFreeLoOpt]
      rw [hEq]; exact isCompact_slab_of_tendsto_atTop hr_cont hr_prop (slabCut k) (slabCut (k + 1))
  have hCh_loc : ∀ m : ℕ, ∀ w ∈ Ch m, ∃ W : Set (CappedCylinder U), IsOpen W ∧ w ∈ W ∧
      IsConnected (W ∩ Ch m) := fun m w hw => by
    apply isOpen_connectedComponentIn_regular_slab hU hr_cont hr_int hr_bot_sm hr_top_sm
      hV₀'_open hV₁'_open hM₀_V₀' hM₁_V₁' hr_indep_bot hr_indep_top
    · intro a ha
      cases m with
      | zero => exact (Option.not_mem_none _ ha).elim
      | succ k => cases ha; exact hslab_mono (Nat.lt_succ_self k)
    · intro c hc z hzc
      rcases hc with hlo | rfl
      · cases m with
        | zero => exact (Option.not_mem_none _ hlo).elim
        | succ k => cases hlo; exact hreg_int k z hzc
      · exact hreg_int m z hzc
    · intro c hc x hxc
      rcases hc with hlo | rfl
      · cases m with
        | zero => exact (Option.not_mem_none _ hlo).elim
        | succ k => cases hlo; exact hreg_bot k x hxc
      · exact hreg_bot m x hxc
    · intro c hc u huc
      rcases hc with hlo | rfl
      · cases m with
        | zero => exact (Option.not_mem_none _ hlo).elim
        | succ k => cases hlo; exact hreg_top k u huc
      · exact hreg_top m u huc
    · exact hw
  have hCh_decomp := fun m => finite_clopen_components_of_local_connected (hCh_cpt m) (hCh_loc m)
  have hCh_mid_good : ∀ (m : ℕ) (w : CappedCylinder U), w ∈ Ch m →
      (∀ a ∈ loOpt m, a + 3 / 16 ≤ r_init w) → r_init w ≤ slabCut m - 3 / 16 →
      (connectedComponentIn (Ch m) w ∩ targetM m).Nonempty := by
    intro m w hw hlo hhi
    let img : Set (CappedCylinder U) := targetPath m w '' Set.univ
    have himg_conn : IsConnected img := isConnected_univ.image _ (htarget_cont m w).continuousOn
    have himg_sub : img ⊆ Ch m := by
      rintro _ ⟨s, _, rfl⟩
      have hd := abs_lt.mp (htarget_drift m w s)
      refine ⟨fun a ha => ?_, by linarith only [hhi, hd.2]⟩
      have := hlo a ha; linarith only [this, hd.1]
    have hw_img : w ∈ img := ⟨1, trivial, htarget_1 m w⟩
    have h0_img : targetPath m w 0 ∈ img := ⟨0, trivial, rfl⟩
    exact ⟨targetPath m w 0, himg_conn.isPreconnected.subset_connectedComponentIn hw_img himg_sub h0_img,
      htarget_0 m w⟩
  let BadL := capFreeBadL r_init slabCut
  let BadR := capFreeBadR r_init slabCut
  have hbad_dichot : ∀ (m : ℕ) (w : CappedCylinder U), w ∈ Ch m →
      Disjoint (connectedComponentIn (Ch m) w) (targetM m) →
      (∀ z ∈ connectedComponentIn (Ch m) w, slabCut m - 3 / 16 < r_init z) ∨
      (∃ k, m = k + 1 ∧ ∀ z ∈ connectedComponentIn (Ch m) w, r_init z < slabCut k + 3 / 16) := by
    intro m w hw hdisj
    have hno_mid : ∀ z ∈ connectedComponentIn (Ch m) w,
        ¬ ((∀ a ∈ loOpt m, a + 3 / 16 ≤ r_init z) ∧ r_init z ≤ slabCut m - 3 / 16) := by
      intro z hz hmid
      have hne := hCh_mid_good m z (connectedComponentIn_subset _ _ hz) hmid.1 hmid.2
      rw [← connectedComponentIn_eq hz] at hne
      rcases hne with ⟨u, hu1, hu2⟩
      exact Set.disjoint_left.mp hdisj hu1 hu2
    cases m with
    | zero =>
      left; intro z hz
      by_contra hle; push Not at hle
      exact hno_mid z hz ⟨fun _ ha => (Option.not_mem_none _ ha).elim, hle⟩
    | succ k =>
      let mid : ℝ := (slabCut k + slabCut (k + 1)) / 2
      have hmid_lo : slabCut k + 3 / 16 < mid := by dsimp [mid]; linarith only [hslab_step k]
      have hmid_hi : mid < slabCut (k + 1) - 3 / 16 := by dsimp [mid]; linarith only [hslab_step k]
      have hmid_not : mid ∉ r_init '' connectedComponentIn (Ch (k + 1)) w := by
        rintro ⟨z, hz, hzEq⟩
        exact hno_mid z hz ⟨fun a ha => by cases ha; linarith only [hzEq, hmid_lo], by linarith only [hzEq, hmid_hi]⟩
      by_cases hgt : mid < r_init w
      · left; intro z hz
        by_contra hle; push Not at hle
        have hlt : r_init z < mid := by
          by_contra hge; push Not at hge
          exact hno_mid z hz ⟨fun a ha => by cases ha; linarith only [hge, hmid_lo], hle⟩
        have hmem_mid : mid ∈ Set.Icc (r_init z) (r_init w) := ⟨hlt.le, hgt.le⟩
        exact hmid_not (isPreconnected_connectedComponentIn.intermediate_value hz
          (mem_connectedComponentIn hw) hr_cont.continuousOn hmem_mid)
      · right; refine ⟨k, rfl, fun z hz => ?_⟩
        have hw_lt : r_init w < mid := lt_of_le_of_ne (not_lt.mp hgt) fun heq =>
          hmid_not ⟨w, mem_connectedComponentIn hw, heq⟩
        by_contra hge; push Not at hge
        have hgt_z : mid < r_init z := by
          by_contra hle; push Not at hle
          exact hno_mid z hz ⟨fun a ha => by cases ha; exact hge, by linarith only [hle, hmid_hi]⟩
        have hmem_mid : mid ∈ Set.Icc (r_init w) (r_init z) := ⟨hw_lt.le, hgt_z.le⟩
        exact hmid_not (isPreconnected_connectedComponentIn.intermediate_value
          (mem_connectedComponentIn hw) hz hr_cont.continuousOn hmem_mid)
  have hBadL_union : ∀ m : ℕ, ∃ FL : Finset (Set (CappedCylinder U)),
      (∀ C ∈ FL, ∃ w ∈ Ch m, C = connectedComponentIn (Ch m) w ∧
        Disjoint C (targetM m) ∧ ∀ z ∈ C, slabCut m - 3 / 16 < r_init z) ∧
      BadL m = ⋃ C ∈ FL, C := by
    intro m
    obtain ⟨F, hF_mem, hF_all⟩ := (hCh_decomp m).2
    let FL := F.filter fun C => Disjoint C (targetM m) ∧ ∀ z ∈ C, slabCut m - 3 / 16 < r_init z
    refine ⟨FL, fun C hC => ?_, ?_⟩
    · rcases Finset.mem_filter.mp hC with ⟨hCF, hdisj, hgt⟩
      rcases hF_mem C hCF with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl, hdisj, hgt⟩
    · ext w; simp only [BadL, capFreeBadL, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hw, hdisj, hgt⟩
        refine ⟨connectedComponentIn (Ch m) w, Finset.mem_filter.mpr ⟨hF_all w hw, hdisj, ?_⟩,
          mem_connectedComponentIn hw⟩
        rcases hbad_dichot m w hw hdisj with hL | ⟨k, rfl, hR⟩
        · exact hL
        · exfalso; linarith only [hR w (mem_connectedComponentIn hw), hgt, hslab_step k]
      · rintro ⟨C, hCFL, hwC⟩
        rcases Finset.mem_filter.mp hCFL with ⟨hCF, hdisj, hgt⟩
        rcases hF_mem C hCF with ⟨u, hu, rfl⟩
        have hEq := connectedComponentIn_eq hwC
        exact ⟨connectedComponentIn_subset _ _ hwC, hEq ▸ hdisj, hgt w hwC⟩
  have hBadR_union : ∀ m : ℕ, ∃ FR : Finset (Set (CappedCylinder U)),
      (∀ C ∈ FR, ∃ w ∈ Ch (m + 1), C = connectedComponentIn (Ch (m + 1)) w ∧
        Disjoint C (targetM (m + 1)) ∧ ∀ z ∈ C, r_init z < slabCut m + 3 / 16) ∧
      BadR m = ⋃ C ∈ FR, C := by
    intro m
    obtain ⟨F, hF_mem, hF_all⟩ := (hCh_decomp (m + 1)).2
    let FR := F.filter fun C => Disjoint C (targetM (m + 1)) ∧ ∀ z ∈ C, r_init z < slabCut m + 3 / 16
    refine ⟨FR, fun C hC => ?_, ?_⟩
    · rcases Finset.mem_filter.mp hC with ⟨hCF, hdisj, hlt⟩
      rcases hF_mem C hCF with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl, hdisj, hlt⟩
    · ext w; simp only [BadR, capFreeBadR, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hw, hdisj, hlt⟩
        refine ⟨connectedComponentIn (Ch (m + 1)) w, Finset.mem_filter.mpr ⟨hF_all w hw, hdisj, ?_⟩,
          mem_connectedComponentIn hw⟩
        rcases hbad_dichot (m + 1) w hw hdisj with hL | ⟨k, hkEq, hR⟩
        · exfalso; linarith only [hL w (mem_connectedComponentIn hw), hlt, hslab_step m]
        · have hk : k = m := Nat.succ.inj hkEq.symm
          subst hk; exact hR
      · rintro ⟨C, hCFR, hwC⟩
        rcases Finset.mem_filter.mp hCFR with ⟨hCF, hdisj, hlt⟩
        rcases hF_mem C hCF with ⟨u, hu, rfl⟩
        have hEq := connectedComponentIn_eq hwC
        exact ⟨connectedComponentIn_subset _ _ hwC, hEq ▸ hdisj, hlt w hwC⟩
  have hwall_surgery := fun m =>
    capFree_wall_surgery_at_m Wctrl hnot_cpt_cyl hg_bd hg_anti hg_slack
      hr_cont hr_eps hr_128 (fun k => ⟨by linarith [(hslab_Ioo k).1], by linarith [(hslab_Ioo k).2]⟩) hslab_step
      htarget_cont htarget_0 htarget_1 htarget_drift
      hCh_decomp hbad_dichot hBadL_union hBadR_union m
  choose K_dn U_dn K_up U_up hKdn_cpt hUdn_open hKdn_Udn hKdn_BadR
    hKup_cpt hUup_open hKup_Uup hKup_BadL hU_disj hUdn_band hUup_band
    hUdn_disjR hUup_disjL hUdn_ctrl hUup_ctrl hConnL hConnR using hwall_surgery
  -- Assemble the locally finite family indexed by `ℕ × Bool` and build collar-independent bumps `ρ`.
  let K_fam : ℕ × Bool → Set (CappedCylinder U) := fun p => if p.2 then K_up p.1 else K_dn p.1
  let U_fam : ℕ × Bool → Set (CappedCylinder U) := fun p => if p.2 then U_up p.1 else U_dn p.1
  have hUfam_band : ∀ p : ℕ × Bool, U_fam p ⊆ {z | slabCut p.1 - 1 / 4 < r_init z ∧ r_init z < slabCut p.1 + 1 / 4} :=
    fun ⟨m, b⟩ => by cases b <;> [exact hUdn_band m; exact hUup_band m]
  have hUfam_pw : Pairwise (Disjoint on U_fam) := by
    rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hne
    by_cases hm : m₁ = m₂
    · subst hm
      have hb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · exact hU_disj m₁
      · exact (hU_disj m₁).symm
      · exact (hb rfl).elim
    · change Disjoint (U_fam (m₁, b₁)) (U_fam (m₂, b₂))
      rw [Set.disjoint_left]; intro z hz1 hz2
      have h1 := hUfam_band (m₁, b₁) hz1
      have h2 := hUfam_band (m₂, b₂) hz2
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hstep : slabCut m₁ + 15 / 16 ≤ slabCut m₂ := by
          have : slabCut (m₁ + 1) ≤ slabCut m₂ := hslab_mono.monotone (Nat.succ_le_of_lt hlt)
          linarith [hslab_step m₁]
        linarith [h1.2, h2.1]
      · have hstep : slabCut m₂ + 15 / 16 ≤ slabCut m₁ := by
          have : slabCut (m₂ + 1) ≤ slabCut m₁ := hslab_mono.monotone (Nat.succ_le_of_lt hgt)
          linarith [hslab_step m₂]
        linarith [h2.2, h1.1]
  have hUfam_lf : LocallyFinite U_fam := fun z => by
    let O_z : Set (CappedCylinder U) := {w | r_init w < r_init z + 1}
    have hOz_open : IsOpen O_z := isOpen_lt hr_cont continuous_const
    let N : ℕ := Nat.ceil (max (r_init z + 2) 0)
    refine ⟨O_z, hOz_open.mem_nhds (by dsimp [O_z]; linarith),
      ((Finset.range (N + 1)).product (Finset.univ : Finset Bool)).finite_toSet.subset ?_⟩
    rintro ⟨m, b⟩ ⟨w, hwU, hwO⟩
    have h1 := (hUfam_band (m, b) hwU).1
    have h2 := (hslab_Ioo m).1
    have hlt : (m : ℝ) < r_init z + 2 := by dsimp [O_z] at hwO; linarith
    have hm_le : m ≤ N := by
      have : (m : ℝ) ≤ max (r_init z + 2) 0 := le_trans hlt.le (le_max_left _ _)
      exact Nat.cast_le.mp (le_trans this (Nat.le_ceil _))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), Finset.mem_univ b⟩
  -- Shrink each `U_fam p` to an open `U'_fam p` with `K_fam p ⊆ U'_fam p` and `closure (U'_fam p) ⊆ U_fam p`
  -- (so `tsupport (ρ p) ⊆ closure (U'_fam p) ⊆ U_fam p`, making `r_sm =ᶠ[𝓝 w] r_init` at EVERY wall point!).
  have hshrink_U : ∀ p : ℕ × Bool, ∃ U' : Set (CappedCylinder U),
      IsOpen U' ∧ K_fam p ⊆ U' ∧ closure U' ⊆ U_fam p := by
    rintro ⟨m, b⟩
    have hK_cpt : IsCompact (K_fam (m, b)) := by cases b <;> [exact hKdn_cpt m; exact hKup_cpt m]
    have hU_open : IsOpen (U_fam (m, b)) := by cases b <;> [exact hUdn_open m; exact hUup_open m]
    have hKU : K_fam (m, b) ⊆ U_fam (m, b) := by cases b <;> [exact hKdn_Udn m; exact hKup_Uup m]
    have hloc : ∀ x ∈ K_fam (m, b), ∃ W : Set (CappedCylinder U), IsOpen W ∧ x ∈ W ∧ closure W ⊆ U_fam (m, b) := by
      intro x hx
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x (hKU hx)
      exact ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr_pos),
        Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (by linarith)).trans hr_sub)⟩
    choose W_x hWx_open hx_Wx hWx_cl using fun x : K_fam (m, b) => hloc x.1 x.2
    obtain ⟨S, hS_cov⟩ := hK_cpt.elim_finite_subcover W_x hWx_open fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_Wx ⟨x, hx⟩⟩
    refine ⟨⋃ x ∈ S, W_x x, isOpen_biUnion fun x _ => hWx_open x, hS_cov, ?_⟩
    have hcl : ∀ T : Finset (K_fam (m, b)), closure (⋃ x ∈ T, W_x x) ⊆ U_fam (m, b) := fun T => by
      refine Finset.induction_on T (by simp) fun a s _ ih => ?_
      rw [Finset.set_biUnion_insert, closure_union]
      exact Set.union_subset (hWx_cl a) ih
    exact hcl S
  choose U'_fam hU'_open hKU' hU'_cl using hshrink_U
  have hU'_sub : ∀ p, U'_fam p ⊆ U_fam p := fun p => subset_closure.trans (hU'_cl p)
  have hU'_lf : LocallyFinite U'_fam := hUfam_lf.subset hU'_sub
  obtain ⟨V₀'', V₁'', ρ, hV₀''_open, hV₁''_open, hV₀''_sub, hV₁''_sub, hM₀_V₀'', hM₁_V₁'',
    hρ_sm, hρ_Icc, hρ_1, hρ_0_U', hρ_indep_bot, hρ_indep_top⟩ :=
    exists_collar_independent_bump_family_cappedCylinder hU hV₀'_open hV₁'_open hV₀₁'_disj
      hM₀_V₀' hM₁_V₁' hV₁'_O₁
      (fun ⟨m, b⟩ => by cases b <;> [exact hKdn_cpt m; exact hKup_cpt m])
      hU'_open hKU' hU'_lf
  have hρ_0 : ∀ p w, w ∉ U_fam p → ρ p w = 0 := fun p w hw => hρ_0_U' p w fun h => hw (hU'_sub p h)
  have hρ_tsupp : ∀ p, tsupport (ρ p) ⊆ U_fam p := fun p =>
    (closure_minimal (fun w hw => by by_contra hnot; exact hw (hρ_0_U' p w fun h => hnot (subset_closure h)))
      isClosed_closure).trans (hU'_cl p)
  -- Define `r_sm` via locally finite convex bumps!
  let term : ℕ × Bool → CappedCylinder U → ℝ := fun p w =>
    ρ p w * ((if p.2 then slabCut p.1 + g p.1 / 2 else slabCut p.1 - g p.1 / 2) - r_init w)
  have hterm_supp : ∀ p : ℕ × Bool, Function.support (term p) ⊆ U_fam p := fun p w hw => by
    by_contra hnot
    exact hw (by dsimp [term]; rw [hρ_0 p w hnot, zero_mul])
  have hterm_tsupp : ∀ p : ℕ × Bool, tsupport (term p) ⊆ U_fam p := fun p =>
    (closure_minimal (fun w hw => subset_tsupport (ρ p)
      (show ρ p w ≠ 0 from fun h0 => Function.mem_support.mp hw (by dsimp [term]; rw [h0, zero_mul])))
      (isClosed_tsupport (ρ p))).trans (hρ_tsupp p)
  have hterm_lf : LocallyFinite (fun p => Function.support (term p)) := hUfam_lf.subset hterm_supp
  let r_sm : CappedCylinder U → ℝ := fun w => r_init w + ∑ᶠ p : ℕ × Bool, term p w
  have hrsm_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm :=
    hr_cyl.add (contMDiff_finsum (fun p => (hρ_sm p).mul (contMDiff_const.sub hr_cyl)) hterm_lf)
  have hrsm_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) :=
    hrsm_cyl.comp (contMDiff_cappedInterior_val hU)
  -- Pointwise value of `r_sm`!
  have hrsm_eq_on : ∀ p w, w ∈ U_fam p →
      r_sm w = (1 - ρ p w) * r_init w +
        ρ p w * (if p.2 then slabCut p.1 + g p.1 / 2 else slabCut p.1 - g p.1 / 2) := by
    intro p w hw
    have hsum : (∑ᶠ q : ℕ × Bool, term q w) = term p w := by
      rw [finsum_eq_single _ p]
      intro q hqp
      have hnot : w ∉ U_fam q := Set.disjoint_left.mp (hUfam_pw hqp.symm) hw
      dsimp only [term]; rw [hρ_0 q w hnot, zero_mul]
    dsimp only [r_sm]; rw [hsum]; dsimp only [term]; ring
  have hrsm_eq_out : ∀ w, (∀ p, w ∉ U_fam p) → r_sm w = r_init w := fun w hw => by
    have hsum : (∑ᶠ q : ℕ × Bool, term q w) = 0 := finsum_eq_zero_of_forall_eq_zero fun q => by
      dsimp only [term]; rw [hρ_0 q w (hw q), zero_mul]
    dsimp only [r_sm]; rw [hsum, add_zero]
  -- `|r_sm w - (Wctrl.r w).1| < 1 / 8` EVERYWHERE!
  have hrsm_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8 := by
    intro w
    by_cases hmem : ∃ p, w ∈ U_fam p
    · rcases hmem with ⟨⟨m, b⟩, hw⟩
      rw [hrsm_eq_on (m, b) w hw]
      have hρb := hρ_Icc (m, b) w
      have hconv_lt : ∀ (t x y c : ℝ), 0 ≤ t → t ≤ 1 → |x - c| < 1 / 8 →
          c - 1 / 8 < y → y < c + 1 / 8 → |(1 - t) * x + t * y - c| < 1 / 8 := by
        intro t x y c ht0 ht1 hx hy1 hy2
        have hx' := abs_lt.mp hx
        rw [abs_lt]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · exact ⟨by linarith only [hx'.1], by linarith only [hx'.2]⟩
        · have h1m : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          constructor <;> nlinarith only [h1m, ht_pos, hx'.1, hx'.2, hy1, hy2]
      cases b
      · have hc := hUdn_ctrl m w hw
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hconv_lt _ _ _ _ hρb.1 hρb.2 (lt_trans (hr_128 w) (by norm_num)) hc.2.1 hc.2.2
      · have hc := hUup_ctrl m w hw
        simp only [↓reduceIte]
        exact hconv_lt _ _ _ _ hρb.1 hρb.2 (lt_trans (hr_128 w) (by norm_num)) hc.2.1 hc.2.2
    · push Not at hmem
      rw [hrsm_eq_out w hmem]
      exact lt_trans (hr_128 w) (by norm_num)
  have hrsm_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop :=
    tendsto_cocompact_of_abs_sub_le (tendsto_cocompact_halfLine_val Wctrl.proper_r)
      (fun w => (hrsm_close w).le)
  -- Key sign properties of `r_sm` on `U_dn m` and `U_up m`!
  have hrsm_Udn_lt : ∀ m w, w ∈ U_dn m → r_sm w < slabCut m ∧ slabCut m - 1 / 4 < r_sm w := by
    intro m w hw
    rw [hrsm_eq_on (m, false) w hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hρb := hρ_Icc (m, false) w
    have hband := hUdn_band m hw
    have hgm_pos := (hg_bd m).1; have hgm_le := (hg_bd m).2
    have h1m : 0 ≤ 1 - ρ (m, false) w := sub_nonneg.mpr hρb.2
    constructor
    · by_cases hwK : w ∈ K_dn m
      · rw [hρ_1 (m, false) w hwK]; linarith only [hgm_pos]
      · have hw_lt : r_init w < slabCut m := by
          by_contra hge; push Not at hge
          have hwCh : w ∈ Ch (m + 1) := ⟨fun a ha => by cases ha; exact hge, by linarith only [hband.2, hslab_step m]⟩
          exact Set.disjoint_left.mp (hUdn_disjR m) hw ⟨hwCh, hwK⟩
        rcases eq_or_lt_of_le hρb.1 with h0 | hpos
        · rw [← h0]; linarith only [hw_lt]
        · nlinarith only [h1m, hpos, hw_lt, hgm_pos]
    · rcases eq_or_lt_of_le hρb.1 with h0 | hpos
      · rw [← h0]; linarith only [hband.1]
      · nlinarith only [h1m, hpos, hband.1, hgm_le]
  have hrsm_Uup_gt : ∀ m w, w ∈ U_up m → slabCut m < r_sm w ∧ r_sm w < slabCut m + 1 / 4 := by
    intro m w hw
    rw [hrsm_eq_on (m, true) w hw]
    simp only [↓reduceIte]
    have hρb := hρ_Icc (m, true) w
    have hband := hUup_band m hw
    have hgm_pos := (hg_bd m).1; have hgm_le := (hg_bd m).2
    have h1m : 0 ≤ 1 - ρ (m, true) w := sub_nonneg.mpr hρb.2
    constructor
    · by_cases hwK : w ∈ K_up m
      · rw [hρ_1 (m, true) w hwK]; linarith only [hgm_pos]
      · have hw_gt : slabCut m < r_init w := by
          by_contra hle; push Not at hle
          have hwCh : w ∈ Ch m := ⟨fun a ha => by
            cases m with
            | zero => exact (Option.not_mem_none _ ha).elim
            | succ k => cases ha; linarith only [hband.1, hslab_step k], hle⟩
          exact Set.disjoint_left.mp (hUup_disjL m) hw ⟨hwCh, hwK⟩
        rcases eq_or_lt_of_le hρb.1 with h0 | hpos
        · rw [← h0]; linarith only [hw_gt]
        · nlinarith only [h1m, hpos, hw_gt, hgm_pos]
    · rcases eq_or_lt_of_le hρb.1 with h0 | hpos
      · rw [← h0]; linarith only [hband.2]
      · nlinarith only [h1m, hpos, hband.2, hgm_le]
  -- **Automatic Regularity**: `r_sm =ᶠ[𝓝 w] r_init` at EVERY point `w` with `r_sm w = slabCut k`!
  have hrsm_ev_wall : ∀ (k : ℕ) (w : CappedCylinder U), r_sm w = slabCut k →
      r_sm =ᶠ[𝓝 w] r_init ∧ r_init w = slabCut k := by
    intro k w hwk
    have hnot_any : ∀ p : ℕ × Bool, w ∉ U_fam p := by
      rintro ⟨m, b⟩ hwU
      by_cases hmk : m = k
      · subst hmk
        cases b
        · linarith [(hrsm_Udn_lt m w hwU).1]
        · linarith [(hrsm_Uup_gt m w hwU).1]
      · have hrsm_band : slabCut m - 1 / 4 < r_sm w ∧ r_sm w < slabCut m + 1 / 4 := by
          cases b
          · exact ⟨(hrsm_Udn_lt m w hwU).2, lt_trans (hrsm_Udn_lt m w hwU).1 (by linarith)⟩
          · exact ⟨lt_trans (by linarith) (hrsm_Uup_gt m w hwU).1, (hrsm_Uup_gt m w hwU).2⟩
        rcases lt_or_gt_of_ne hmk with hlt | hgt
        · have : slabCut (m + 1) ≤ slabCut k := hslab_mono.monotone (Nat.succ_le_of_lt hlt)
          linarith [hrsm_band.2, hslab_step m]
        · have : slabCut (k + 1) ≤ slabCut m := hslab_mono.monotone (Nat.succ_le_of_lt hgt)
          linarith [hrsm_band.1, hslab_step k]
    have hinit_eq : r_init w = slabCut k := by rw [← hrsm_eq_out w hnot_any]; exact hwk
    have hZ_closed : IsClosed (⋃ p : ℕ × Bool, tsupport (term p)) :=
      (hUfam_lf.subset hterm_tsupp).isClosed_iUnion fun p => isClosed_tsupport (term p)
    have hw_notZ : w ∉ ⋃ p : ℕ × Bool, tsupport (term p) := by
      intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨p, hwp⟩
      exact hnot_any p (hterm_tsupp p hwp)
    refine ⟨?_, hinit_eq⟩
    filter_upwards [hZ_closed.isOpen_compl.mem_nhds hw_notZ] with z hz
    have hsum : (∑ᶠ p : ℕ × Bool, term p z) = 0 := finsum_eq_zero_of_forall_eq_zero fun p =>
      image_eq_zero_of_notMem_tsupport fun hzp => hz (Set.mem_iUnion.mpr ⟨p, hzp⟩)
    dsimp only [r_sm]; rw [hsum, add_zero]
  -- Collar independence of `r_sm` on `V₀''` and `V₁''`!
  have hrsm_indep_bot : ∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1) := fun w hw => by
    dsimp only [r_sm, term]
    rw [hr_indep_bot w (hV₀''_sub hw)]
    congr 1; apply finsum_congr; intro p
    rw [hρ_indep_bot p w hw]
  have hrsm_indep_top : ∀ w ∈ V₁'', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩) :=
    fun w hw hwU => by
      dsimp only [r_sm, term]
      rw [hr_indep_top w (hV₁''_sub hw) hwU]
      congr 1; apply finsum_congr; intro p
      rw [hρ_indep_top p w hw hwU]
  -- Exact chamber characterization for `Ch_new m`!
  let Ch_new : ℕ → Set (CappedCylinder U) := fun m =>
    {z | (∀ a ∈ loOpt m, a ≤ r_sm z) ∧ r_sm z ≤ slabCut m}
  have hCh_new_iff : ∀ (m : ℕ) (z : CappedCylinder U),
      z ∈ Ch_new m ↔
        (z ∈ Ch m ∧ z ∉ K_up m ∧ ∀ k, m = k + 1 → z ∉ K_dn k) ∨
        z ∈ K_dn m ∨
        ∃ k, m = k + 1 ∧ z ∈ K_up k := by
    intro m z
    constructor
    · intro hz
      by_cases hmem : ∃ p : ℕ × Bool, z ∈ U_fam p
      · rcases hmem with ⟨⟨j, b⟩, hzj⟩
        have hband_sm : slabCut j - 1 / 4 < r_sm z ∧ r_sm z < slabCut j + 1 / 4 := by
          cases b
          · exact ⟨(hrsm_Udn_lt j z hzj).2, lt_trans (hrsm_Udn_lt j z hzj).1 (by linarith)⟩
          · exact ⟨lt_trans (by linarith) (hrsm_Uup_gt j z hzj).1, (hrsm_Uup_gt j z hzj).2⟩
        have hj_cases : j = m ∨ ∃ k, m = k + 1 ∧ j = k := by
          by_cases hjm : j = m
          · exact Or.inl hjm
          · right
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · cases m with
              | zero => omega
              | succ k =>
                by_cases hjk : j = k
                · exact ⟨k, rfl, hjk⟩
                · exfalso
                  have hj_lt_k : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hjk
                  have hstep : slabCut (j + 1) ≤ slabCut k := hslab_mono.monotone (Nat.succ_le_of_lt hj_lt_k)
                  have hlo := hz.1 (slabCut k) rfl
                  linarith [hband_sm.2, hslab_step j]
            · exfalso
              have hstep : slabCut (m + 1) ≤ slabCut j := hslab_mono.monotone (Nat.succ_le_of_lt hgt)
              linarith [hz.2, hband_sm.1, hslab_step m]
        rcases hj_cases with rfl | ⟨k, rfl, rfl⟩
        · cases b
          · by_cases hzK : z ∈ K_dn j
            · exact Or.inr (Or.inl hzK)
            · left
              have hinit_lt : r_init z < slabCut j := by
                by_contra hge; push Not at hge
                have hChR : z ∈ Ch (j + 1) := ⟨fun a ha => by cases ha; exact hge,
                  by linarith [(hUdn_band j hzj).2, hslab_step j]⟩
                exact Set.disjoint_left.mp (hUdn_disjR j) hzj ⟨hChR, hzK⟩
              refine ⟨⟨fun a ha => ?_, hinit_lt.le⟩,
                fun h => Set.disjoint_left.mp (hU_disj j) hzj (hKup_Uup j h),
                fun k hk h => Set.disjoint_left.mp
                  (hUfam_pw (show (j, false) ≠ (k, false) by intro heq; have := congrArg Prod.fst heq; omega))
                  hzj (hKdn_Udn k h)⟩
              cases j with
              | zero => exact (Option.not_mem_none _ ha).elim
              | succ r => cases ha; linarith [(hUdn_band (r + 1) hzj).1, hslab_step r]
          · exfalso; linarith [hz.2, (hrsm_Uup_gt j z hzj).1]
        · cases b
          · exfalso; linarith [hz.1 (slabCut j) rfl, (hrsm_Udn_lt j z hzj).1]
          · by_cases hzK : z ∈ K_up j
            · exact Or.inr (Or.inr ⟨j, rfl, hzK⟩)
            · left
              have hinit_gt : slabCut j < r_init z := by
                by_contra hle; push Not at hle
                have hChL : z ∈ Ch j := ⟨fun a ha => by
                  cases j with
                  | zero => exact (Option.not_mem_none _ ha).elim
                  | succ r => cases ha; linarith [(hUup_band (r + 1) hzj).1, hslab_step r], hle⟩
                exact Set.disjoint_left.mp (hUup_disjL j) hzj ⟨hChL, hzK⟩
              refine ⟨⟨fun a ha => by cases ha; exact hinit_gt.le,
                by linarith [(hUup_band j hzj).2, hslab_step j]⟩,
                fun h => Set.disjoint_left.mp
                  (hUfam_pw (show (j, true) ≠ (j + 1, true) by intro heq; have := congrArg Prod.fst heq; omega))
                  hzj (hKup_Uup (j + 1) h),
                fun k' hk' h => by
                  rcases Nat.succ.inj hk' with rfl
                  exact Set.disjoint_left.mp (hU_disj j) (hKdn_Udn j h) hzj⟩
      · push Not at hmem
        have hEq := hrsm_eq_out z hmem
        left
        refine ⟨⟨fun a ha => hEq ▸ hz.1 a ha, hEq ▸ hz.2⟩,
          fun h => hmem (m, true) (hKup_Uup m h),
          fun k _ h => hmem (k, false) (hKdn_Udn k h)⟩
    · rintro (⟨hzCh, hzNotUp, hzNotDn⟩ | hzKdn | ⟨k, rfl, hzKup⟩)
      · by_cases hmem : ∃ p : ℕ × Bool, z ∈ U_fam p
        · rcases hmem with ⟨⟨j, b⟩, hzj⟩
          have hband := hUfam_band (j, b) hzj
          have hj_cases : j = m ∨ ∃ k, m = k + 1 ∧ j = k := by
            by_cases hjm : j = m
            · exact Or.inl hjm
            · right
              rcases lt_or_gt_of_ne hjm with hlt | hgt
              · cases m with
                | zero => omega
                | succ k =>
                  by_cases hjk : j = k
                  · exact ⟨k, rfl, hjk⟩
                  · exfalso
                    have hstep : slabCut (j + 1) ≤ slabCut k :=
                      hslab_mono.monotone (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hjk))
                    linarith [hzCh.1 (slabCut k) rfl, hband.2, hslab_step j]
              · exfalso
                have hstep : slabCut (m + 1) ≤ slabCut j := hslab_mono.monotone (Nat.succ_le_of_lt hgt)
                linarith [hzCh.2, hband.1, hslab_step m]
          rcases hj_cases with rfl | ⟨k, rfl, rfl⟩
          · cases b
            · have hlt := hrsm_Udn_lt j z hzj
              refine ⟨fun a ha => ?_, hlt.1.le⟩
              cases j with
              | zero => exact (Option.not_mem_none _ ha).elim
              | succ r => cases ha; linarith [hlt.2, hslab_step r]
            · exact (Set.disjoint_left.mp (hUup_disjL j) hzj ⟨hzCh, hzNotUp⟩).elim
          · cases b
            · exact (Set.disjoint_left.mp (hUdn_disjR j) hzj ⟨hzCh, hzNotDn j rfl⟩).elim
            · have hgt := hrsm_Uup_gt j z hzj
              exact ⟨fun a ha => by cases ha; exact hgt.1.le, by linarith [hgt.2, hslab_step j]⟩
        · push Not at hmem
          have hEq := hrsm_eq_out z hmem
          exact ⟨fun a ha => hEq.symm ▸ hzCh.1 a ha, hEq.symm ▸ hzCh.2⟩
      · have hlt := hrsm_Udn_lt m z (hKdn_Udn m hzKdn)
        refine ⟨fun a ha => ?_, hlt.1.le⟩
        cases m with
        | zero => exact (Option.not_mem_none _ ha).elim
        | succ r => cases ha; linarith [hlt.2, hslab_step r]
      · have hgt := hrsm_Uup_gt k z (hKup_Uup k hzKup)
        exact ⟨fun a ha => by cases ha; exact hgt.1.le, by linarith [hgt.2, hslab_step k]⟩
  -- **CAP-FREE PROOF FOR EVERY `Ch_new m`**: every point `w ∈ Ch_new m` connects inside `Ch_new m` to `targetM m`!
  have hCh_new_capFree : ∀ (m : ℕ) (w : CappedCylinder U), w ∈ Ch_new m →
      (connectedComponentIn (Ch_new m) w ∩ targetM m).Nonempty := by
    intro m w hw
    have hw_cases := (hCh_new_iff m w).mp hw
    by_cases hL : w ∈ (BadL m \ K_up m) ∪ K_dn m
    · obtain ⟨G, hG_conn, hG_sub, hG_noPrev, hwG, hG_M⟩ := hConnL m w hL
      have hG_in : G ⊆ Ch_new m := fun z hz => by
        rw [hCh_new_iff]
        rcases hG_sub hz with (⟨hzCh, hzNotL⟩ | ⟨hzBadL, hzNotUp⟩) | hzKdn
        · exact Or.inl ⟨hzCh, fun h => hzNotL (hKup_BadL m h),
            fun k hk h => hG_noPrev z hz k hk (hKdn_BadR k h)⟩
        · exact Or.inl ⟨hzBadL.1, hzNotUp, fun k hk h => hG_noPrev z hz k hk (hKdn_BadR k h)⟩
        · exact Or.inr (Or.inl hzKdn)
      rcases hG_M with ⟨u, huG, huM⟩
      exact ⟨u, hG_conn.isPreconnected.subset_connectedComponentIn hwG hG_in huG, huM⟩
    · by_cases hR : ∃ k, m = k + 1 ∧ w ∈ (BadR k \ K_dn k) ∪ K_up k
      · rcases hR with ⟨k, rfl, hwR⟩
        obtain ⟨G, hG_conn, hG_sub, hG_noNext, hwG, hG_M⟩ := hConnR k w hwR
        have hG_in : G ⊆ Ch_new (k + 1) := fun z hz => by
          rw [hCh_new_iff]
          rcases hG_sub hz with (⟨hzCh, hzNotR⟩ | ⟨hzBadR, hzNotDn⟩) | hzKup
          · exact Or.inl ⟨hzCh, fun h => hG_noNext z hz (hKup_BadL (k + 1) h),
              fun k' hk' h => by rcases Nat.succ.inj hk' with rfl; exact hzNotR (hKdn_BadR k h)⟩
          · exact Or.inl ⟨hzBadR.1, fun h => hG_noNext z hz (hKup_BadL (k + 1) h),
              fun k' hk' h => by rcases Nat.succ.inj hk' with rfl; exact hzNotDn h⟩
          · exact Or.inr (Or.inr ⟨k, rfl, hzKup⟩)
        rcases hG_M with ⟨u, huG, huM⟩
        exact ⟨u, hG_conn.isPreconnected.subset_connectedComponentIn hwG hG_in huG, huM⟩
      · -- `w ∈ Ch m`, `w ∉ BadL m`, and (if `m = k+1`) `w ∉ BadR k` ⇒ `connectedComponentIn (Ch m) w` is GOOD & `⊆ Ch_new m`!
        have hwCh : w ∈ Ch m := by
          rcases hw_cases with ⟨h1, _, _⟩ | h2 | ⟨k, hk, h3⟩
          · exact h1
          · exact (hL (Or.inr h2)).elim
          · exact (hR ⟨k, hk, Or.inr h3⟩).elim
        have hw_not_BadL : w ∉ BadL m := fun h => by
          rcases hw_cases with ⟨_, hnotUp, _⟩ | h2 | ⟨k, hk, h3⟩
          · exact hL (Or.inl ⟨h, hnotUp⟩)
          · exact hL (Or.inr h2)
          · exact hR ⟨k, hk, Or.inr h3⟩
        have hw_not_BadR : ∀ k, m = k + 1 → w ∉ BadR k := fun k hk h => by
          rcases hw_cases with ⟨_, _, hnotDn⟩ | h2 | ⟨k', hk', h3⟩
          · exact hR ⟨k, hk, Or.inl ⟨h, hnotDn k hk⟩⟩
          · exact hL (Or.inr h2)
          · exact hR ⟨k', hk', Or.inr h3⟩
        let C := connectedComponentIn (Ch m) w
        have hC_good : (C ∩ targetM m).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint C (targetM m) := Set.disjoint_iff_inter_eq_empty.mpr hemp
          rcases hbad_dichot m w hwCh hdisj with hgt | ⟨k, rfl, hlt⟩
          · exact hw_not_BadL ⟨hwCh, hdisj, hgt w (mem_connectedComponentIn hwCh)⟩
          · exact hw_not_BadR k rfl ⟨hwCh, hdisj, hlt w (mem_connectedComponentIn hwCh)⟩
        have hC_in : C ⊆ Ch_new m := fun z hz => by
          rw [hCh_new_iff]
          left
          have hEq := connectedComponentIn_eq hz
          refine ⟨connectedComponentIn_subset _ _ hz, fun hzUp => ?_, fun k hk hzDn => ?_⟩
          · rcases hC_good with ⟨u, hu1, hu2⟩
            exact Set.disjoint_left.mp (hKup_BadL m hzUp).2.1 (hEq.symm ▸ hu1) hu2
          · subst hk
            rcases hC_good with ⟨u, hu1, hu2⟩
            exact Set.disjoint_left.mp (hKdn_BadR k hzDn).2.1 (hEq.symm ▸ hu1) hu2
        rcases hC_good with ⟨u, huC, huM⟩
        exact ⟨u, isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hwCh) hC_in huC, huM⟩
  -- Assemble the complete result!
  refine ⟨r_sm, slabCut, f, V₀'', V₁'', hrsm_cyl, hrsm_int, hrsm_close, hrsm_prop,
    hf_cyl, hf_int, hV₀''_open, hV₁''_open, hV₀₁'_disj.mono hV₀''_sub hV₁''_sub,
    hM₀_V₀'', hM₁_V₁'', hV₁''_sub.trans hV₁'_O₁, hf_bot, hf_top,
    fun w hw => hf_collar w (Set.union_subset_union hV₀''_sub hV₁''_sub hw),
    hf_offU, hf_bounds, hrsm_indep_bot, hrsm_indep_top, hslab_mono,
    fun k => ⟨by linarith [(hslab_Ioo k).1], by linarith [(hslab_Ioo k).2]⟩,
    fun k => by linarith [hslab_step k],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Regular on `CappedInterior U`
    intro k w hwk
    obtain ⟨hev, hinit⟩ := hrsm_ev_wall k w.1 hwk
    have hev_int : (r_sm ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w] (r_init ∘ Subtype.val) :=
      continuous_subtype_val.continuousAt.eventually hev
    rw [isCriticalPt_congr_of_eventuallyEq hev_int]
    exact hreg_int k w hinit
  · -- Regular on `M₀ = P`
    intro k x hxk
    obtain ⟨hev, hinit⟩ := hrsm_ev_wall k (cappedBottom U x) hxk
    have hev_bot : (r_sm ∘ cappedBottom U) =ᶠ[𝓝 x] (r_init ∘ cappedBottom U) :=
      (cappedBottom U).continuous.continuousAt.eventually hev
    rw [isCriticalPt_congr_of_eventuallyEq hev_bot]
    exact hreg_bot k x hinit
  · -- Regular on `M₁ = U`
    intro k u huk
    obtain ⟨hev, hinit⟩ := hrsm_ev_wall k (cappedTop U u) huk
    have hev_top : (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) =ᶠ[𝓝 u]
        (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_init (cappedTop U v)) :=
      (cappedTop U).continuous.continuousAt.eventually hev
    rw [isCriticalPt_congr_of_eventuallyEq hev_top]
    exact hreg_top k u hinit
  · -- `(CF₀)`
    intro w hw
    have hEq : {z : CappedCylinder U | r_sm z ≤ slabCut 0} = Ch_new 0 := by ext z; simp [Ch_new, loOpt, capFreeLoOpt]
    rw [hEq]
    simpa [targetM, capFreeTargetM] using hCh_new_capFree 0 w (hEq ▸ hw)
  · -- `(CF_odd)`
    intro k w hlo hhi
    have hEq : {z : CappedCylinder U | slabCut (2 * k + 1) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 2)} =
        Ch_new (2 * k + 2) := by ext z; simp [Ch_new, loOpt, capFreeLoOpt]
    rw [hEq]
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    simpa [targetM, capFreeTargetM, hev] using hCh_new_capFree (2 * k + 2) w (hEq ▸ ⟨hlo, hhi⟩)
  · -- `(CF_even)`
    intro k w hlo hhi
    have hEq : {z : CappedCylinder U | slabCut (2 * k) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 1)} =
        Ch_new (2 * k + 1) := by ext z; simp [Ch_new, loOpt, capFreeLoOpt]
    rw [hEq]
    have hodd : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
    simpa [targetM, capFreeTargetM, hodd] using hCh_new_capFree (2 * k + 1) w (hEq ▸ ⟨hlo, hhi⟩)

end Part1CapFreeControlMap

/-! ## Part 2 — Cap-Free Self-Indexed Morse Structure + Boundary Collar + `morseGrad2` Adaptation -/

section Part2CapFreeSelfIndexedStructure

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

private lemma exists_nested_collar_between_zf
    {U : Set P} (hU : IsOpen U)
    {A O : Set (CappedCylinder U)}
    (hA_closed : IsClosed A) (hO_open : IsOpen O) (hAO : A ⊆ O) :
    ∃ V C : Set (CappedCylinder U),
      IsOpen V ∧ IsClosed C ∧ A ⊆ V ∧ V ⊆ C ∧ C ⊆ O := by
  let _ := cappedChartedSpace hU
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  let cov : Bool → Set (CappedCylinder U) := fun b => if b then O else Aᶜ
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact hA_closed.isOpen_compl
    · exact hO_open
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ b, cov b := by
    intro w _
    by_cases hw : w ∈ A
    · exact Set.mem_iUnion.mpr ⟨true, hAO hw⟩
    · exact Set.mem_iUnion.mpr ⟨false, hw⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let ψ : CappedCylinder U → ℝ := φ true
  have hψ_cont : Continuous ψ := (φ true).contMDiff.continuous
  let V : Set (CappedCylinder U) := {w | 1 / 2 < ψ w}
  let C : Set (CappedCylinder U) := {w | 1 / 2 ≤ ψ w}
  refine ⟨V, C, isOpen_lt continuous_const hψ_cont, isClosed_le continuous_const hψ_cont,
    ?_, fun w hw => show 1 / 2 ≤ ψ w from le_of_lt hw, ?_⟩
  · intro w hwA
    have hfalse_zero : φ false w = 0 := by
      by_contra hne
      exact (hφ_sub false (subset_tsupport _ (Function.mem_support.mpr hne))) hwA
    have hsum : φ false w + φ true w = 1 := by
      have hs := φ.sum_eq_one (Set.mem_univ w)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hs
      linarith
    have hψ1 : ψ w = 1 := by dsimp [ψ]; linarith
    change 1 / 2 < ψ w
    linarith
  · intro w hwC
    have hne : ψ w ≠ 0 := by change 1 / 2 ≤ ψ w at hwC; linarith
    exact hφ_sub true (subset_tsupport _ (Function.mem_support.mpr hne))

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private lemma isCompact_interior_slab_diff_collar_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {V : Set (CappedCylinder U)}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hV_open : IsOpen V) (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V)
    (a b : ℝ) :
    IsCompact {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} := by
  have hslab_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b) :=
    isCompact_slab_of_tendsto_atTop hr_cont hr_prop a b
  have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b \ V) := hslab_cpt.diff hV_open
  rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
  have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} =
      r_sm ⁻¹' Set.Icc a b \ V := by
    ext z; constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hz_int : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]; intro hm; exact h3 (hV_bdry hm)
      exact ⟨⟨z, hz_int⟩, ⟨h1, h2, h3⟩, rfl⟩
  rw [himg]; exact hdiff_cpt

private lemma exists_pos_gap_on_compact_zf {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) {c δ_max : ℝ}
    (hδ_max : 0 < δ_max) (hne : ∀ x ∈ K, g x ≠ c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_max ∧ ∀ x ∈ K, δ ≤ |g x - c| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨δ_max, hδ_max, le_rfl, fun _ hx => False.elim hx⟩
  · have hcont : Continuous (fun x => |g x - c|) := continuous_abs.comp (hg.sub continuous_const)
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hpos : 0 < |g x₀ - c| := abs_pos.mpr (sub_ne_zero.mpr (hne x₀ hx₀K))
    refine ⟨min δ_max |g x₀ - c|, lt_min hδ_max hpos, min_le_left _ _, fun x hx => ?_⟩
    exact (min_le_right _ _).trans (hx₀_min hx)

set_option maxHeartbeats 1200000 in
/-- **Cap-Free Wall-Trapped Morse Gradient with Boundary Collars (`exists_capFree_wallTrapped_gradient_5d`)**:
Constructs `(r_sm, slabCut, F_morse, V₀'', V₁'', β, X_trap, δ_wall)` directly on top of our
cap-free control map `exists_capFree_collar_walls_5d` WITHOUT perturbing `slabCut`, so ALL THREE
cap-free conditions `(CF₀)`, `(CF_odd)`, `(CF_even)` and wall-avoidance `δ_wall k < |r_sm p - slabCut k|`
hold simultaneously! -/
theorem exists_capFree_wallTrapped_gradient_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (F_morse : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U)) (β : ℝ → ℝ)
      (X_trap : SmoothVectorField 5 (CappedInterior U)) (δ_wall : ℕ → ℝ),
      Continuous r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      Continuous F_morse ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      ContDiff ℝ ∞ β ∧
      (∀ s : ℝ, |β s| ≤ 1) ∧
      (∀ w ∈ V₀'' ∪ V₁'',
        F_morse w = (w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (r_sm w)) ∧
      (∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁'', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
        (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ∧
      (∀ x : P, F_morse (cappedBottom U x) = 0) ∧
      (∀ u : U, F_morse (cappedTop U u) = 1) ∧
      (∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1) ∧
      IsMorse 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (F_morse ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w} ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      (∀ k : ℕ, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w →
        ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k|) ∧
      (∀ w : CappedInterior U, 0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U,
        0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔
          ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap ∧
      (∀ w : CappedCylinder U, r_sm w ≤ slabCut 0 →
        (connectedComponentIn {z : CappedCylinder U | r_sm z ≤ slabCut 0} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k + 1) ≤ r_sm w → r_sm w ≤ slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U | slabCut (2 * k + 1) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k) ≤ r_sm w → r_sm w ≤ slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U | slabCut (2 * k) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty) := by
  classical
  let _ := cappedChartedSpace hU
  obtain ⟨r_sm, slabCut, f, V₀', V₁', hr_cyl, hr_int, hr_close, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁'_disj, hM₀_V₀', hM₁_V₁', hV₁'_O₁,
    hf_bot, hf_top, hf_collar, _, hf_bounds, hr_indep_bot, hr_indep_top,
    hslab_mono, hslab_Ioo, hslab_step, hreg_int, hreg_bot, hreg_top,
    hCF₀, hCF_odd, hCF_even⟩ :=
    exists_capFree_collar_walls_5d hU D eU Wctrl hδ_le
  have hr_cont : Continuous r_sm := hr_cyl.continuous
  have hf_cont : Continuous f := hf_cyl.continuous
  have hsub_cpt : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k)) := fun k =>
    isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc 5))
      (M := CappedInterior U) isClosed_univ
      (fun i : CappedInterior U => (chartAt (Euc 5) i).source)
      (fun i => (chartAt (Euc 5) i).open_source)
      (fun w _ => Set.mem_iUnion.mpr ⟨w, mem_chart_source (Euc 5) w⟩)
  let g_fr : CappedInterior U → ℝ := productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int (r_sm ∘ Subtype.val)
  let g_rr : CappedInterior U → ℝ := productCometric ρ hρ_sub (r_sm ∘ Subtype.val) hr_int (r_sm ∘ Subtype.val)
  have hg_fr_cont : Continuous g_fr :=
    ((productChartGradVF ρ hρ_sub (f ∘ Subtype.val) hf_int).contMDiff_lieDeriv hr_int).continuous
  have hg_rr_cont : Continuous g_rr :=
    ((productChartGradVF ρ hρ_sub (r_sm ∘ Subtype.val) hr_int).contMDiff_lieDeriv hr_int).continuous
  have hpick_L : ∀ k : ℕ, ∃ L_k : ℝ, 0 < L_k ∧
      ∀ w : CappedInterior U, r_sm w.1 = slabCut k → w.1 ∉ V₀' ∪ V₁' →
        |g_fr w| < L_k * ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w) := by
    intro k
    let K_k : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k ∧ w.1 ∉ V₀' ∪ V₁'}
    have hKk_cpt : IsCompact K_k :=
      isCompact_interior_slab_diff_collar_zf hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k) (slabCut k)
    rcases K_k.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, zero_lt_one, fun w hrw hnot => ?_⟩
      have hmem : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      rw [hKe] at hmem; exact False.elim hmem
    · let denom : CappedInterior U → ℝ := fun w => (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w
      have hdenom_cont : Continuous denom :=
        ((continuous_const.mul (hf_cont.comp continuous_subtype_val)).mul
          (continuous_const.sub (hf_cont.comp continuous_subtype_val))).mul hg_rr_cont
      obtain ⟨w_min, hw_min_K, hw_min_le⟩ := hKk_cpt.exists_isMinOn hKne hdenom_cont.continuousOn
      obtain ⟨w_max, _, hw_max_ge⟩ :=
        hKk_cpt.exists_isMaxOn hKne (continuous_abs.comp hg_fr_cont).continuousOn
      have hc_pos : 0 < denom w_min := by
        have hfb := hf_bounds w_min
        have hreq : r_sm w_min.1 = slabCut k := le_antisymm hw_min_K.2.1 hw_min_K.1
        have hgrr_pos : 0 < g_rr w_min :=
          (productCometric_self_pos_iff ρ hρ_sub hr_int w_min).mpr (hreg_int k w_min hreq)
        dsimp [denom]
        have h1 : 0 < f w_min.1 * (1 - f w_min.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2)
        nlinarith
      let c_k : ℝ := denom w_min
      let M_k : ℝ := |g_fr w_max|
      have hMk_nn : 0 ≤ M_k := abs_nonneg _
      let L_k : ℝ := M_k / c_k + 1
      have hLk_pos : 0 < L_k := by dsimp [L_k]; positivity
      refine ⟨L_k, hLk_pos, fun w hrw hnot => ?_⟩
      have hwK : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      have h1 : |g_fr w| ≤ M_k := hw_max_ge hwK
      have h2 : c_k ≤ denom w := hw_min_le hwK
      have h3 : L_k * c_k = M_k + c_k := by
        dsimp [L_k]; rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]
      have h4 : L_k * c_k ≤ L_k * denom w := mul_le_mul_of_nonneg_left h2 hLk_pos.le
      change |g_fr w| < L_k * denom w; linarith
  choose L hL_pos hL_dom using hpick_L
  obtain ⟨β, η, hβ_cd, hβ_Icc, hη_spec, hβ_zero, _, _, hβ'_even, hβ'_odd⟩ :=
    exists_alternating_wall_slope_profile hslab_step hL_pos
  have hβ_bound : ∀ s : ℝ, |β s| ≤ 1 := fun s => by
    have h := hβ_Icc s; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  let F : CappedCylinder U → ℝ := oscillatingCobordismFun f r_sm β
  have hF_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F :=
    contMDiff_oscillatingCobordismFun_cylinder hU hf_cyl hr_cyl hβ_cd
  have hF_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ) :=
    contMDiff_oscillatingCobordismFun_interior hf_int hr_int hβ_cd
  let X_raw : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F ∘ Subtype.val) hF_int
  have hXraw_r_cont : Continuous (X_raw.lieDeriv (r_sm ∘ Subtype.val)) :=
    (X_raw.contMDiff_lieDeriv hr_int).continuous
  have hXraw_r_eq : ∀ w : CappedInterior U,
      X_raw.lieDeriv (r_sm ∘ Subtype.val) w =
        (1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)) * g_fr w +
        ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)) * g_rr w := fun w =>
    productCometric_oscillating_r ρ hρ_sub hf_int hr_int hβ_cd w
  have hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl.comp (contMDiff_cappedBottom hU)
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  let r₁ : Uopen → ℝ := fun v => r_sm (cappedTop U v)
  have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ r₁ := hr_cyl.comp (contMDiff_cappedTop hU)
  have hwall_collar : ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ d ≤ η k / 2 ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut k| < d →
        (Even k → 0 < X_raw.lieDeriv (r_sm ∘ Subtype.val) w) ∧
        (Odd k → X_raw.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
    intro k
    have hηk_pos : 0 < η k := (hη_spec k).1
    let S_int : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k - η k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k + η k ∧
        w.1 ∉ V₀' ∪ V₁'}
    have hSint_cpt : IsCompact S_int :=
      isCompact_interior_slab_diff_collar_zf hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k - η k) (slabCut k + η k)
    let Bad_int : Set (CappedInterior U) :=
      if Even k then
        S_int ∩ {w : CappedInterior U | X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0}
      else
        S_int ∩ {w : CappedInterior U | 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w}
    have hBad_int_cpt : IsCompact Bad_int := by
      dsimp [Bad_int]; split_ifs
      · exact hSint_cpt.inter_right (isClosed_le hXraw_r_cont continuous_const)
      · exact hSint_cpt.inter_right (isClosed_le continuous_const hXraw_r_cont)
    have hBad_int_ne : ∀ w ∈ Bad_int, (r_sm ∘ Subtype.val) w ≠ slabCut k := by
      intro w hw hreq
      change r_sm w.1 = slabCut k at hreq
      have hnot_col : w.1 ∉ V₀' ∪ V₁' := by dsimp [Bad_int] at hw; split_ifs at hw <;> exact hw.1.2.2
      have hdom := hL_dom k w hreq hnot_col
      have hβ0 : β (r_sm w.1) = 0 := by rw [hreq]; exact hβ_zero k
      have hmem_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
        rw [hreq]; exact ⟨by linarith, by linarith⟩
      dsimp [Bad_int] at hw
      split_ifs at hw with hev
      · rcases hev with ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hreq hmem_Ioo hdom
        have hd : deriv β (r_sm w.1) = L (2 * m) := hβ'_even m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : -|g_fr w| ≤ g_fr w := neg_abs_le _
        have hle0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0 := hw.2
        linarith
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        have hd : deriv β (r_sm w.1) = -L (2 * m + 1) := hβ'_odd m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : g_fr w ≤ |g_fr w| := le_abs_self _
        have hge0 : 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w := hw.2
        linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_gap⟩ :=
      exists_pos_gap_on_compact_zf hBad_int_cpt (hr_cont.comp continuous_subtype_val)
        (half_pos hηk_pos) hBad_int_ne
    have hK₀_cpt : IsCompact ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedBottom_Icc hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₀ : Set P :=
      ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩
        {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}
    have hCrit₀_cpt : IsCompact Crit₀ := hK₀_cpt.inter_right (isClosed_isCriticalPt hr_bot_sm)
    obtain ⟨δ₂, hδ₂_pos, _, hδ₂_gap⟩ :=
      exists_pos_gap_on_compact_zf hCrit₀_cpt hr_bot_sm.continuous (half_pos hηk_pos)
        (fun x hx hreq => hreg_bot k x hreq hx.2)
    have hK₁_cpt : IsCompact (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedTop_Icc hU hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₁ : Set Uopen :=
      (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩ {v : Uopen | IsCriticalPt 4 r₁ v}
    have hCrit₁_cpt : IsCompact Crit₁ := hK₁_cpt.inter_right (isClosed_isCriticalPt hr₁_sm)
    obtain ⟨δ₃, hδ₃_pos, _, hδ₃_gap⟩ :=
      exists_pos_gap_on_compact_zf hCrit₁_cpt hr₁_sm.continuous (half_pos hηk_pos)
        (fun v hv hreq => hreg_top k v hreq hv.2)
    let d : ℝ := min (min δ₁ δ₂) δ₃
    have hd_pos : 0 < d := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hd_le : d ≤ η k / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le
    refine ⟨d, hd_pos, hd_le, fun w hw_abs => ?_⟩
    have hw_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
      have habs := abs_lt.mp hw_abs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    by_cases hw_col : w.1 ∈ V₀' ∪ V₁'
    · have hgfr0 : g_fr w = 0 :=
        productCometric_collar_orthogonal ρ hρ_sub hV₀'_open hV₁'_open hV₁'_O₁
          hf_collar hr_indep_bot hr_indep_top hf_int hr_int w hw_col
      have hreg_w : ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
        rcases hw_col with hw0 | hw1
        · apply not_isCriticalPt_interior_of_bottom_collar hV₀'_open hr_indep_bot hr_int hw0
          intro hcrit₀
          have hr_eq : (r_sm ∘ cappedBottom U) w.1.1.1 = r_sm w.1 := (hr_indep_bot w.1 hw0).symm
          have hmem₀ : w.1.1.1 ∈ Crit₀ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₀⟩
          have hge := hδ₂_gap w.1.1.1 hmem₀
          rw [hr_eq] at hge
          have hd_le2 : d ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        · have hwU : w.1.1.1 ∈ U := (hV₁'_O₁ hw1).2
          apply not_isCriticalPt_interior_of_top_collar hU hV₁'_open hr_indep_top hr_int hw1 hwU
          intro hcrit₁
          have hr_eq : r₁ ⟨w.1.1.1, hwU⟩ = r_sm w.1 := (hr_indep_top w.1 hw1 hwU).symm
          have hmem₁ : (⟨w.1.1.1, hwU⟩ : Uopen) ∈ Crit₁ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₁⟩
          have hge := hδ₃_gap ⟨w.1.1.1, hwU⟩ hmem₁
          rw [hr_eq] at hge
          have hd_le3 : d ≤ δ₃ := min_le_right _ _
          linarith
      have hgrr_pos : 0 < g_rr w :=
        (productCometric_self_pos_iff ρ hρ_sub hr_int w).mpr hreg_w
      have hfb := hf_bounds w
      have hprod_pos : 0 < (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w := by
        have h1 : 0 < f w.1 * (1 - f w.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2); nlinarith
      have hval := hXraw_r_eq w
      rw [hgfr0, mul_zero, zero_add] at hval
      constructor
      · rintro ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hw_Ioo; rw [hval, hβ'_even m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m) := hL_pos (2 * m); nlinarith
      · rintro ⟨m, rfl⟩
        rw [hval, hβ'_odd m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m + 1) := hL_pos (2 * m + 1); nlinarith
    · have hwS : w ∈ S_int := ⟨hw_Ioo.1.le, hw_Ioo.2.le, hw_col⟩
      have hwNotBad : w ∉ Bad_int := fun hbad => by
        have hge : δ₁ ≤ |r_sm w.1 - slabCut k| := hδ₁_gap w hbad
        have hd_le1 : d ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      constructor
      · intro hev; by_contra hle; push Not at hle
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_left hev]; exact ⟨hwS, hle⟩
      · intro hodd
        have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        by_contra hge; push Not at hge
        apply hwNotBad; dsimp [Bad_int]; rw [ite_eq_right hnot_ev]; exact ⟨hwS, hge⟩
  choose δ_raw hδraw_pos hδraw_le hδraw_sign using hwall_collar
  obtain ⟨V₀_mid, C₀_big, hV₀m_open, hC₀b_closed, hM₀_V₀m, hV₀m_C₀b, hC₀b_V₀'⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedBottom U) hV₀'_open hM₀_V₀'
  obtain ⟨V₁_mid, C₁_big, hV₁m_open, hC₁b_closed, hM₁_V₁m, hV₁m_C₁b, hC₁b_V₁'⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedTop U) hV₁'_open hM₁_V₁'
  obtain ⟨V₀'', C₀_small, hV₀''_open, hC₀s_closed, hM₀_V₀'', hV₀''_C₀s, hC₀s_V₀m⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedBottom U) hV₀m_open hM₀_V₀m
  obtain ⟨V₁'', C₁_small, hV₁''_open, hC₁s_closed, hM₁_V₁'', hV₁''_C₁s, hC₁s_V₁m⟩ :=
    exists_nested_collar_between_zf hU (isClosed_range_cappedTop U) hV₁m_open hM₁_V₁m
  have hband_locfin : ∀ (c : ℕ → ℝ), (∀ k, c k ≤ 1 / 16) →
      LocallyFinite (fun k : ℕ => {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ c k}) := by
    intro c hc w
    let W_w : Set (CappedInterior U) := {z : CappedInterior U | |r_sm z.1 - r_sm w.1| < 1 / 32}
    have hWw_open : IsOpen W_w :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    refine ⟨W_w, hWw_open.mem_nhds (by change |r_sm w.1 - r_sm w.1| < 1 / 32; norm_num), ?_⟩
    have hsub : {k : ℕ | ({z : CappedInterior U | |r_sm z.1 - slabCut k| ≤ c k} ∩ W_w).Nonempty}.Subsingleton := by
      rintro j ⟨z₁, hz₁_b, hz₁_W⟩ k ⟨z₂, hz₂_b, hz₂_W⟩
      by_contra hne
      have hge := abs_sub_ge_quarter_of_step hslab_step hne
      have htri : |slabCut k - slabCut j| ≤
          |slabCut k - r_sm z₂.1| + |r_sm z₂.1 - r_sm w.1| +
            |r_sm w.1 - r_sm z₁.1| + |r_sm z₁.1 - slabCut j| := by
        have ha1 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) + (r_sm w.1 - r_sm z₁.1))
          (r_sm z₁.1 - slabCut j)
        have ha2 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1))
          (r_sm w.1 - r_sm z₁.1)
        have ha3 := abs_add_le (slabCut k - r_sm z₂.1) (r_sm z₂.1 - r_sm w.1)
        have hEq : (slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) +
            (r_sm w.1 - r_sm z₁.1) + (r_sm z₁.1 - slabCut j) = slabCut k - slabCut j := by ring
        rw [hEq] at ha1; linarith
      rw [abs_sub_comm (slabCut k) (r_sm z₂.1), abs_sub_comm (r_sm w.1) (r_sm z₁.1)] at htri
      have h1 : |r_sm z₁.1 - slabCut j| ≤ c j := hz₁_b
      have h2 : |r_sm z₂.1 - slabCut k| ≤ c k := hz₂_b
      have h3 : |r_sm z₁.1 - r_sm w.1| < 1 / 32 := hz₁_W
      have h4 : |r_sm z₂.1 - r_sm w.1| < 1 / 32 := hz₂_W
      linarith [hc j, hc k]
    exact hsub.finite
  have hδraw_lt16 : ∀ k, δ_raw k ≤ 1 / 16 := fun k => by linarith [(hη_spec k).2, hδraw_le k]
  let U_reg : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀' ∪ V₁')) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < δ_raw k}
  have hUreg_open : IsOpen U_reg :=
    ((hV₀'_open.union hV₁'_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hF_no_crit_Ureg : ∀ w ∈ U_reg, ¬ IsCriticalPt 5 (F ∘ Subtype.val : CappedInterior U → ℝ) w := by
    rintro w (hw_col | hw_wall)
    · exact not_isCriticalPt_oscillatingCobordismFun_collar hV₀'_open hV₁'_open hV₁'_O₁
        hf_collar hf_bounds hf_int hr_int hr_indep_bot hr_indep_top hβ_cd hβ_Icc w hw_col
    · rcases Set.mem_iUnion.mp hw_wall with ⟨k, hwk⟩
      intro hcrit
      have hlie0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w = 0 := by
        change productCometric ρ hρ_sub (F ∘ Subtype.val) hF_int (r_sm ∘ Subtype.val) w = 0
        rw [productCometric_eq_finsum ρ hρ_sub hF_int hr_int w]
        have hzero : ∀ i : CappedInterior U,
            (if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = 0 := by
          intro i
          split_ifs with hw_src
          · have hfd0 : fderiv ℝ ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 :=
              (isCriticalPt_iff_chart (IsManifold.chart_mem_maximalAtlas i) hw_src
                ((hF_int w).of_le (by norm_num))).mp hcrit
            have hg0 : eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 := (eucGrad_eq_zero_iff _ _).mpr hfd0
            rw [hg0, inner_zero_left, mul_zero]
          · rfl
        rw [show (fun i : CappedInterior U =>
            if w ∈ (chartAt (Euc 5) i).source then
              ρ i w * inner ℝ (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
                (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            else 0) = fun _ => 0 from funext hzero, finsum_zero]
      rcases Nat.even_or_odd k with hev | hodd
      · linarith [(hδraw_sign k w hwk).1 hev]
      · linarith [(hδraw_sign k w hwk).2 hodd]
  let C_lock_big : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_big ∪ C₁_big)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4}
  let U_lock : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀_mid ∪ V₁_mid)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4}
  let C_lock_small : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_small ∪ C₁_small)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ δ_raw k / 2}
  have hClock_big_closed : IsClosed C_lock_big :=
    ((hC₀b_closed.union hC₁b_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => 3 * δ_raw k / 4) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hUlock_open : IsOpen U_lock :=
    ((hV₀m_open.union hV₁m_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hClock_small_closed : IsClosed C_lock_small :=
    ((hC₀s_closed.union hC₁s_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => δ_raw k / 2) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hCbig_Ureg : C_lock_big ⊆ U_reg := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀b_V₀' hC₁b_V₁' hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < δ_raw k by linarith [hδraw_pos k]⟩)
  have hUlock_Cbig : U_lock ⊆ C_lock_big := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hV₀m_C₀b hV₁m_C₁b hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 from le_of_lt hwk'⟩)
  have hCsmall_Ulock : C_lock_small ⊆ U_lock := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀s_V₀m hC₁s_V₁m hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ δ_raw k / 2 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 by linarith [hδraw_pos k]⟩)
  let ε₁ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (F w.1 / 4) ((1 - F w.1) / 4))
  have hε₁_cont : Continuous ε₁ :=
    continuous_const.min
      (((hF_int.continuous.div_const 4)).min ((continuous_const.sub hF_int.continuous).div_const 4))
  have hε₁_pos : ∀ w : CappedInterior U, 0 < ε₁ w := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₁, hg₁_sm, hg₁_morse, hg₁_eq, hg₁_close⟩ :=
    exists_morse_approx_manifold hF_int hClock_big_closed hUreg_open hCbig_Ureg
      (fun w hw hc => False.elim (hF_no_crit_Ureg w hw hc)) hε₁_cont hε₁_pos
  have hg₁_bounds : ∀ w : CappedInterior U, 0 < g₁ w ∧ g₁ w < 1 := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    have hcl : -(ε₁ w) < g₁ w - F w.1 ∧ g₁ w - F w.1 < ε₁ w := abs_lt.mp (hg₁_close w)
    have hle1 : ε₁ w ≤ F w.1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₁ w ≤ (1 - F w.1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1, hb.1], by linarith [hcl.2, hb.2]⟩
  have hg₁_reg_small : ∀ w ∈ C_lock_small, ¬ IsCriticalPt 5 g₁ w := by
    intro w hw
    have hev : g₁ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hUlock_open.mem_nhds (hCsmall_Ulock hw)] with z hz
      exact hg₁_eq (hUlock_Cbig hz)
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock hw)))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  let ε₂ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (g₁ w / 2) ((1 - g₁ w) / 2))
  have hε₂_cont : Continuous ε₂ :=
    continuous_const.min
      ((hg₁_sm.continuous.div_const 2).min ((continuous_const.sub hg₁_sm.continuous).div_const 2))
  have hε₂_pos : ∀ w : CappedInterior U, 0 < ε₂ w := fun w => by
    have hb := hg₁_bounds w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₂, hg₂_sm, hg₂_morse, _, hg₂_eq, hg₂_close, hg₂_inj⟩ :=
    exists_morse_distinct_critical_values_rel hg₁_sm hg₁_morse hClock_small_closed
      hg₁_reg_small hε₂_cont hε₂_pos
  let F_morse : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then g₂ ⟨w, hw⟩ else F w
  have hFmorse_int_eq : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) = g₂ := by
    funext w; simp [F_morse, w.2]
  have hFmorse_eq_F_on_small : ∀ w : CappedInterior U, w ∈ C_lock_small → g₂ w = F w.1 :=
    fun w hw => (hg₂_eq hw).trans (hg₁_eq (hUlock_Cbig (hCsmall_Ulock hw)))
  have hFmorse_eq_F_collar : ∀ w ∈ V₀'' ∪ V₁'', F_morse w = F w := by
    intro w hw; dsimp [F_morse]
    split_ifs with hint
    · exact hFmorse_eq_F_on_small ⟨w, hint⟩ (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw))
    · rfl
  have hFmorse_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F_morse := by
    refine contMDiff_cappedCylinder_of_interior_and_collar hU (hV₀''_open.union hV₁''_open)
      (Set.union_subset_union hM₀_V₀'' hM₁_V₁'') ?_ (by rwa [hFmorse_int_eq])
    exact hF_cyl.contMDiffOn.congr fun w hw => hFmorse_eq_F_collar w hw
  have hFmorse_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) := by rwa [hFmorse_int_eq]
  have hFmorse_bounds : ∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1 := fun w => by
    change 0 < (F_morse ∘ Subtype.val) w ∧ (F_morse ∘ Subtype.val) w < 1
    rw [hFmorse_int_eq]
    have hb := hg₁_bounds w
    have hcl := abs_lt.mp (hg₂_close w)
    have hle1 : ε₂ w ≤ g₁ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₂ w ≤ (1 - g₁ w) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
  have hFmorse_reg_collar : ∀ w : CappedInterior U, w.1 ∈ V₀'' ∪ V₁'' →
      ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) w := by
    intro w hw; rw [hFmorse_int_eq]
    have hev : g₂ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [((hV₀''_open.union hV₁''_open).preimage continuous_subtype_val).mem_nhds hw]
        with z hz
      exact hFmorse_eq_F_on_small z (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hz))
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock
      (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw)))))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]; exact hc
  have hFmorse_crit_fin : ∀ k : ℕ,
      {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite := by
    intro k
    have hK_cpt : IsCompact {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'')) :=
        (hsub_cpt k).diff (hV₀''_open.union hV₁''_open)
      rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
      have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
          {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} =
          r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'') := by
        ext z; constructor
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          have hz_int : z ∈ CappedInterior U := by
            rw [cappedInterior_eq_compl_ends]
            intro hm; exact h2 (Set.union_subset_union hM₀_V₀'' hM₁_V₁'' hm)
          exact ⟨⟨z, hz_int⟩, ⟨h2, h1⟩, rfl⟩
      rw [himg]; exact hdiff_cpt
    have hmorse_K : IsManifoldMorseOn 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ)
        {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      rw [hFmorse_int_eq]; exact hg₂_morse.mono (Set.subset_univ _)
    refine (criticalPoints_inter_compact_finite (hFmorse_int.of_le (by norm_num))
      hK_cpt hmorse_K).subset ?_
    rintro w ⟨hc, hrle⟩; exact ⟨⟨fun hw_col => hFmorse_reg_collar w hw_col hc, hrle⟩, hc⟩
  let X_trap : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F_morse ∘ Subtype.val) hFmorse_int
  -- Choose `δ_wall k := δ_raw k / 4`, keeping `slabCut` 100% UNCHANGED while avoiding ALL critical points!
  let δ_wall : ℕ → ℝ := fun k => δ_raw k / 4
  have hδwall_bd : ∀ k, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16 := fun k =>
    ⟨by dsimp only [δ_wall]; linarith [hδraw_pos k], by dsimp only [δ_wall]; linarith [hδraw_lt16 k]⟩
  have hFmorse_ev_wall : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut k| ≤ δ_wall k →
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w]
        (F ∘ Subtype.val : CappedInterior U → ℝ) := by
    intro k w hwk
    have hopen : IsOpen {z : CappedInterior U | |r_sm z.1 - slabCut k| < δ_raw k / 2} :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    filter_upwards [hopen.mem_nhds (show |r_sm w.1 - slabCut k| < δ_raw k / 2 by
      dsimp only [δ_wall] at hwk; linarith [hδraw_pos k])] with z hz
    change (F_morse ∘ Subtype.val) z = F z.1
    rw [hFmorse_int_eq]
    exact hFmorse_eq_F_on_small z (Or.inr (Set.mem_iUnion.mpr ⟨k, le_of_lt hz⟩))
  have hFmorse_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w →
      ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k| := by
    intro w hcw k
    by_contra hle; push Not at hle
    have hev := hFmorse_ev_wall k w hle
    rw [isCriticalPt_congr_of_eventuallyEq hev] at hcw
    exact hF_no_crit_Ureg w (Or.inr (Set.mem_iUnion.mpr ⟨k,
      show |r_sm w.1 - slabCut k| < δ_raw k by dsimp only [δ_wall] at hle; linarith [hδraw_pos k]⟩)) hcw
  have hXtrap_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap := by
    refine ⟨fun k w hwk => ?_, fun k w hwk => ?_⟩
    · have hXeq : X_trap.toFun w = X_raw.toFun w :=
        productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int (hFmorse_ev_wall (2 * k) w hwk)
      change 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_trap.toFun w)
      rw [hXeq]
      exact (hδraw_sign (2 * k) w (by dsimp [δ_wall] at hwk; linarith [hδraw_pos (2 * k)])).1 ⟨k, by ring⟩
    · have hXeq : X_trap.toFun w = X_raw.toFun w :=
        productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int (hFmorse_ev_wall (2 * k + 1) w hwk)
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_trap.toFun w) < 0
      rw [hXeq]
      exact (hδraw_sign (2 * k + 1) w (by dsimp [δ_wall] at hwk; linarith [hδraw_pos (2 * k + 1)])).2 ⟨k, rfl⟩
  have hV₀''_V₀' : V₀'' ⊆ V₀' := (hV₀''_C₀s.trans hC₀s_V₀m).trans (hV₀m_C₀b.trans hC₀b_V₀')
  have hV₁''_V₁' : V₁'' ⊆ V₁' := (hV₁''_C₁s.trans hC₁s_V₁m).trans (hV₁m_C₁b.trans hC₁b_V₁')
  refine ⟨r_sm, slabCut, F_morse, V₀'', V₁'', β, X_trap, δ_wall,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hFmorse_cyl.continuous, hFmorse_int, hV₀''_open, hV₁''_open, hV₀₁'_disj.mono hV₀''_V₀' hV₁''_V₁',
    hM₀_V₀'', hM₁_V₁'', hV₁''_V₁'.trans hV₁'_O₁, hβ_cd, hβ_bound, ?_, ?_, ?_, hr_bot_sm, hr₁_sm,
    fun x => by rw [hFmorse_eq_F_collar _ (Or.inl (hM₀_V₀'' ⟨x, rfl⟩))]; exact oscillatingCobordismFun_bot hf_bot x,
    fun u => by rw [hFmorse_eq_F_collar _ (Or.inr (hM₁_V₁'' ⟨u, rfl⟩))]; exact oscillatingCobordismFun_top hf_top u,
    hFmorse_bounds, by rwa [hFmorse_int_eq], by rwa [hFmorse_int_eq], hFmorse_crit_fin,
    hδwall_bd, hFmorse_no_wall,
    fun w => productCometric_self_nonneg ρ hρ_sub hFmorse_int w,
    fun w => productCometric_self_pos_iff ρ hρ_sub hFmorse_int w,
    hXtrap_walls, hCF₀, hCF_odd, hCF_even⟩
  · intro w hw
    rw [hFmorse_eq_F_collar w hw]
    unfold F oscillatingCobordismFun
    rw [hf_collar w (Set.union_subset_union hV₀''_V₀' hV₁''_V₁' hw)]
  · exact fun w hw => hr_indep_bot w (hV₀''_V₀' hw)
  · exact fun w hw hwU => hr_indep_top w (hV₁''_V₁' hw) hwU

private def revEuc5ZF : Euc 5 ≃L[ℝ] Euc 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      invFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      left_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      right_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private lemma morseQuad_revEuc5ZF {k : ℕ} (hk : k ≤ 5) (y : Euc 5) :
    morseQuad (5 - k) 5 (revEuc5ZF y) = -(morseQuad k 5 y) := by
  rw [morseQuad_eq_pos_sub_neg, morseQuad_eq_pos_sub_neg]
  have h1 : posNormSq (5 - k) 5 (revEuc5ZF y) = negNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.val_rev]; omega)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun _ _ => rfl)
  have h2 : negNormSq (5 - k) 5 (revEuc5ZF y) = posNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.val_rev]; omega)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun _ _ => rfl)
  rw [h1, h2]; ring

private lemma neg_vf_lieDeriv_neg_zf
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (X : SmoothVectorField 5 M) {g : M → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
  have hneg_lie : X.neg.lieDeriv (fun y => -g y) x = -(X.lieDeriv (fun y => -g y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [hneg_lie]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
    congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
  have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal 5 g x (X.toFun x)) =
      -(mfderivReal 5 g x (X.toFun x)) := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  have hmf : mfderivReal 5 (fun y => -g y) x (X.toFun x) =
      -(mfderivReal 5 g x (X.toFun x)) :=
    h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d).trans h2)
  change -(mfderivReal 5 (fun y => -g y) x (X.toFun x)) = mfderivReal 5 g x (X.toFun x)
  rw [hmf, neg_neg]

private lemma restrict_morse_chart_of_eventuallyEq_add_zf
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g g' : M → ℝ} {p : M} {c : ℝ} {k : ℕ}
    {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    (hev : g' =ᶠ[𝓝 p] fun x => g x + c) :
    ∃ φ' : OpenPartialHomeomorph M (Euc 5),
      p ∈ φ'.source ∧ φ' p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ' φ'.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ'.symm φ'.target ∧
      (∀ y ∈ φ'.target, g' (φ'.symm y) = g' p + morseQuad k 5 y) := by
  obtain ⟨U_e, hU_sub, hU_open, hp_U⟩ := _root_.mem_nhds_iff.mp hev
  let V : Set M := φ.source ∩ U_e
  have hV_open : IsOpen V := φ.open_source.inter hU_open
  let φ' : OpenPartialHomeomorph M (Euc 5) := φ.restrOpen V hV_open
  have hsrc : φ'.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hp_src' : p ∈ φ'.source := by rw [hsrc]; exact ⟨hp_src, hp_U⟩
  have hsrc_sub : φ'.source ⊆ φ.source := by rw [hsrc]; exact Set.inter_subset_left
  have htgt_sub : φ'.target ⊆ φ.target := fun _ hy => hy.1
  have hgp' : g' p = g p + c := hU_sub hp_U
  refine ⟨φ', hp_src', hφp, hφ_sm.mono hsrc_sub, hφs_sm.mono htgt_sub, fun y hy => ?_⟩
  have h1 : φ'.symm y ∈ φ'.source := φ'.map_target hy
  rw [hsrc] at h1
  have hge : g' (φ.symm y) = g (φ.symm y) + c := hU_sub h1.2
  change g' (φ.symm y) = g' p + morseQuad k 5 y
  rw [hge, hquad y (htgt_sub hy), hgp']; ring

private lemma isCriticalPt_and_isMorse_affine_zf
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {a b : ℝ} (ha : a ≠ 0) :
    (∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x) ∧
    (IsMorse 5 g → IsMorse 5 (fun z => a * g z + b)) := by
  have hg_aff : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => a * g z + b) :=
    (contMDiff_const.mul hg).add contMDiff_const
  have hloc_cd : ∀ x : M, ContDiffOn ℝ ∞ (localRep 5 g x) (chartAt (Euc 5) x).target := fun x =>
    contDiffOn_comp_chart_symm le_rfl (IsManifold.subset_maximalAtlas (chart_mem_atlas (Euc 5) x)) hg
  have hloc_fd : ∀ x : M,
      fderiv ℝ (localRep 5 (fun z => a * g z + b) x) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc 5)) x x)]
        fun y => a • fderiv ℝ (localRep 5 g x) y := fun x => by
    have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
      (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
    filter_upwards [(chartAt (Euc 5) x).open_target.mem_nhds hmem] with y hy
    have hdiff : DifferentiableAt ℝ (localRep 5 g x) y :=
      ((hloc_cd x).contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hy)).differentiableAt (by simp)
    have hEq : localRep 5 (fun z => a * g z + b) x = fun z => a * localRep 5 g x z + b := rfl
    rw [hEq, fderiv_add_const, fderiv_const_mul hdiff]
  have hcrit : ∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x := fun x => by
    rw [isCriticalPt_iff_localRep ((hg_aff x).mdifferentiableAt (by simp)),
      isCriticalPt_iff_localRep ((hg x).mdifferentiableAt (by simp)),
      (hloc_fd x).eq_of_nhds, smul_eq_zero]
    simp [ha]
  refine ⟨hcrit, fun hmorse x _ hcx => ?_⟩
  have hcx_g : IsCriticalPt 5 g x := (hcrit x).mp hcx
  have hnd := hmorse x (Set.mem_univ _) hcx_g
  refine ⟨hcx, ?_⟩
  have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
    (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) := by
    have h1 := (hloc_cd x).fderiv_of_isOpen (chartAt (Euc 5) x).open_target (m := 1) (by simp)
    exact (h1.contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hmem)).differentiableAt (by simp)
  rw [(hloc_fd x).fderiv_eq, fderiv_fun_const_smul hfd_diff]
  constructor
  · intro u v huv
    apply hnd.2.1
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u =
      a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) v at huv
    exact smul_right_injective _ ha huv
  · intro w
    obtain ⟨u, hu⟩ := hnd.2.2 (a⁻¹ • w)
    refine ⟨u, ?_⟩
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u = w
    rw [hu, smul_smul, mul_inv_cancel₀ ha, one_smul]

private structure WallTrappedMorseStateZF
    {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut δ_wall : ℕ → ℝ)
    (A_bot B_top : ℝ) (s : Bool)
    (critSet : Set (CappedInterior U)) (critIdx : CappedInterior U → Fin 6) where
  F : CappedCylinder U → ℝ
  X : SmoothVectorField 5 (CappedInterior U)
  F_cont : Continuous F
  F_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x)
  F_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)
  F_int_bounds : ∀ w : CappedInterior U, A_bot < F w.1 ∧ F w.1 < B_top
  g_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ)
  g_morse : IsMorse 5 (F ∘ Subtype.val : CappedInterior U → ℝ)
  crit_eq : {w : CappedInterior U | IsCriticalPt 5 (F ∘ Subtype.val) w} = critSet
  chart_ex : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
    p ∈ φ.source ∧ φ p = 0 ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.target, F (φ.symm y).1 = F p.1 + morseQuad (critIdx p).1 5 y
  inj_B5 : ∀ m : ℕ, Set.InjOn (F ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut m)
  X_nn : ∀ w, 0 ≤ X.lieDeriv (F ∘ Subtype.val) w
  X_pos : ∀ w, 0 < X.lieDeriv (F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (F ∘ Subtype.val) w
  X_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X

private def WallTrappedMorseStateZF.neg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx) :
    WallTrappedMorseStateZF r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩) := by
  have hneg_eq : (fun z : CappedCylinder U => -st.F z) ∘ Subtype.val =
      fun w : CappedInterior U => (-1 : ℝ) * (st.F ∘ Subtype.val) w + 0 := by funext w; simp
  have haff := isCriticalPt_and_isMorse_affine_zf st.g_sm (a := -1) (b := 0) (by norm_num)
  have hcrit_iff : ∀ w, IsCriticalPt 5 ((fun z => -st.F z) ∘ Subtype.val) w ↔
      IsCriticalPt 5 (st.F ∘ Subtype.val) w := fun w => by rw [hneg_eq]; exact haff.1 w
  refine {
    F := fun z => -st.F z
    X := st.X.neg
    F_cont := st.F_cont.neg
    F_bot := fun x => by rcases st.F_bot x with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_top := fun u => by rcases st.F_top u with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_int_bounds := fun w => ⟨by linarith [(st.F_int_bounds w).2], by linarith [(st.F_int_bounds w).1]⟩
    g_sm := st.g_sm.neg
    g_morse := by rw [hneg_eq]; exact haff.2 st.g_morse
    crit_eq := by ext w; simp only [Set.mem_ofPred_eq, hcrit_iff]; exact Set.ext_iff.mp st.crit_eq w
    chart_ex := fun p hp => by
      obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ.transHomeomorph revEuc5ZF.toHomeomorph
      refine ⟨φ', hp_src, by change revEuc5ZF (φ p) = 0; rw [hφp, map_zero],
        revEuc5ZF.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hφ_sm,
        hφs_sm.comp (revEuc5ZF.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),
        fun y hy => ?_⟩
      change -st.F (φ.symm (revEuc5ZF.symm y)).1 = -st.F p.1 + morseQuad (5 - (critIdx p).1) 5 y
      have hq := hquad (revEuc5ZF.symm y) hy
      have hr := morseQuad_revEuc5ZF (Nat.le_of_lt_succ (critIdx p).2) (revEuc5ZF.symm y)
      rw [revEuc5ZF.apply_symm_apply y] at hr
      linarith
    inj_B5 := fun m p hp q hq hEq => st.inj_B5 m hp hq
      (by change st.F p.1 = st.F q.1; change -st.F p.1 = -st.F q.1 at hEq; linarith)
    X_nn := fun w => by
      have hlie := neg_vf_lieDeriv_neg_zf st.X st.g_sm w
      change 0 ≤ st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w
      rw [hlie]; exact st.X_nn w
    X_pos := fun w => by
      have hlie := neg_vf_lieDeriv_neg_zf st.X st.g_sm w
      rw [hcrit_iff w]
      change 0 < st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w ↔ _
      rw [hlie]; exact st.X_pos w
    X_walls := st.X_walls.neg }

private def WallTrappedMorseStateZF.unneg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateZF r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩)) :
    WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx := by
  let st2 := st.neg
  have hs : (!(!s)) = s := Bool.not_not s
  have hAb : -(-A_bot) = A_bot := neg_neg A_bot
  have hBt : -(-B_top) = B_top := neg_neg B_top
  refine {
    F := st2.F
    X := st2.X
    F_cont := st2.F_cont
    F_bot := fun x => by simpa [hAb, hBt] using st2.F_bot x
    F_top := fun u => by simpa [hAb, hBt] using st2.F_top u
    F_int_bounds := fun w => by simpa [hAb, hBt] using st2.F_int_bounds w
    g_sm := st2.g_sm
    g_morse := st2.g_morse
    crit_eq := st2.crit_eq
    chart_ex := fun p hp => by
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := st2.chart_ex p hp
      have hidx : 5 - (5 - (critIdx p).1) = (critIdx p).1 := by omega
      exact ⟨φ, h1, h2, h3, h4, fun y hy => by simpa [hidx] using h5 y hy⟩
    inj_B5 := st2.inj_B5
    X_nn := st2.X_nn
    X_pos := st2.X_pos
    X_walls := by simpa [hs] using st2.X_walls }

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private lemma milnor_wall_trapped_shift_step_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    {m : ℕ} {p_i : CappedInterior U} (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {a₀ b₀ c_new : ℝ} (ha₀_bot : A_bot < a₀) (hb₀_top : b₀ < B_top)
    (hgp_Ioo : st.F p_i.1 ∈ Set.Ioo a₀ b₀) (hc_Ioo : c_new ∈ Set.Ioo a₀ b₀)
    (hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st.F q.1)
    {X_new : SmoothVectorField 5 (CappedInterior U)}
    (hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv (st.F ∘ Subtype.val) w)
    (hXnew_pos : ∀ w, 0 < X_new.lieDeriv (st.F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (st.F ∘ Subtype.val) w)
    (hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new)
    {T_r : Set (CappedInterior U)} {ρ : CappedInterior U → ℝ}
    (hTr_cpt : IsCompact T_r)
    (hpi_Tr : p_i ∈ T_r) (hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r)
    (hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ_Icc : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    (hρ_van : ∀ w ∉ T_r, ρ w = 0)
    (hρ_one : ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ))
    (hρ_inv : ∀ w ∈ T_r, st.F w.1 ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) :
    ∃ st' : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      st'.X = X_new ∧
      (∀ z : CappedCylinder U, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' T_r → st'.F z = st.F z) ∧
      st'.F p_i.1 = c_new ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  let g : CappedInterior U → ℝ := st.F ∘ Subtype.val
  obtain ⟨φ_1d, a', b', η_1d, ha'_gt, hb'_lt, hη_pos, hφ1d_sm, hφ1d_pos, hφ1d_le, hφ1d_ge, hφ1d_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hgp_Ioo hc_Ioo
  have hφ1d_strict : StrictMono φ_1d := strictMono_of_deriv_pos hφ1d_pos
  let g' : CappedInterior U → ℝ := fun w => (1 - ρ w) * g w + ρ w * φ_1d (g w)
  let F' : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g' ⟨z, hz⟩ else st.F z
  have hF'_int : ∀ w : CappedInterior U, F' w.1 = g' w := fun w => by dsimp only [F']; exact dite_eq_left w.2
  have hF'_comp : (F' ∘ Subtype.val : CappedInterior U → ℝ) = g' := funext hF'_int
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' :=
    ((contMDiff_const.sub hρ_sm).mul st.g_sm).add (hρ_sm.mul (hφ1d_sm.contMDiff.comp st.g_sm))
  have hg'_out : ∀ w ∉ T_r, g' w = g w := fun w hw => by simp [g', hρ_van w hw]
  have hF'_out : ∀ z : CappedCylinder U, z ∉ Subtype.val '' T_r → F' z = st.F z := fun z hz => by
    by_cases hint : z ∈ CappedInterior U
    · dsimp only [F']; rw [dite_eq_left hint]
      exact hg'_out ⟨z, hint⟩ fun hw => hz ⟨⟨z, hint⟩, hw, rfl⟩
    · dsimp only [F']; exact dite_eq_right hint
  have hKcyl_cpt : IsCompact ((Subtype.val : CappedInterior U → CappedCylinder U) '' T_r) :=
    hTr_cpt.image continuous_subtype_val
  have hF'_cont : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F' (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F' = g' := funext hF'_int
        rw [hEq]; exact hg'_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotK : z ∉ Subtype.val '' T_r := by rintro ⟨w, _, rfl⟩; exact hint w.2
      exact st.F_cont.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Subtype.val '' T_r)ᶜ, hKcyl_cpt.isClosed.isOpen_compl.mem_nhds hnotK, fun y hy => (hF'_out y hy).symm⟩)
  have hF'_bot : ∀ x : P, F' (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F' (cappedBottom U x) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F' (cappedBottom U x) = st.F (cappedBottom U x) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_bot x
  have hF'_top : ∀ u : U, F' (cappedTop U u) ≤ A_bot ∨ B_top ≤ F' (cappedTop U u) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [show F' (cappedTop U u) = st.F (cappedTop U u) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_top u
  have hg'_le : ∀ w, g w ≤ a' → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_le (g w) hw]; ring
  have hg'_ge : ∀ w, b' ≤ g w → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_ge (g w) hw]; ring
  have hF'_int_bounds : ∀ w : CappedInterior U, A_bot < F' w.1 ∧ F' w.1 < B_top := fun w => by
    rw [hF'_int w]
    by_cases h1 : g w ≤ a'
    · rw [hg'_le w h1]; exact st.F_int_bounds w
    · by_cases h2 : b' ≤ g w
      · rw [hg'_ge w h2]; exact st.F_int_bounds w
      · push Not at h1 h2
        have hφ_lo : a' < φ_1d (g w) := by rw [← hφ1d_le a' le_rfl]; exact hφ1d_strict h1
        have hφ_hi : φ_1d (g w) < b' := by rw [← hφ1d_ge b' le_rfl]; exact hφ1d_strict h2
        have hρ := hρ_Icc w
        dsimp only [g']
        rcases eq_or_lt_of_le hρ.1 with h0 | hpos
        · rw [← h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact st.F_int_bounds w
        · have h1m : 0 ≤ 1 - ρ w := sub_nonneg.mpr hρ.2
          have hlo1 : 0 ≤ (1 - ρ w) * (g w - a') := mul_nonneg h1m (sub_pos.mpr h1).le
          have hlo2 : 0 < ρ w * (φ_1d (g w) - a') := mul_pos hpos (sub_pos.mpr hφ_lo)
          have hhi1 : 0 ≤ (1 - ρ w) * (b' - g w) := mul_nonneg h1m (sub_pos.mpr h2).le
          have hhi2 : 0 < ρ w * (b' - φ_1d (g w)) := mul_pos hpos (sub_pos.mpr hφ_hi)
          exact ⟨by linarith, by linarith⟩
  have hg'_ev_out : ∀ w ∉ T_r, g' =ᶠ[𝓝 w] g := fun w hw => by
    filter_upwards [hTr_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz; exact hg'_out z hz
  have hg'_ev_pi : g' =ᶠ[𝓝 p_i] fun w => g w + (c_new - g p_i) := by
    have hg_nhds : ∀ᶠ w in 𝓝 p_i, g w ∈ Set.Ioo (g p_i - η_1d) (g p_i + η_1d) :=
      st.g_sm.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one, hg_nhds] with w hρw hgw
    simp only [g', hρw, sub_self, zero_mul, zero_add, one_mul]
    exact hφ1d_mid (g w) ⟨hgw.1.le, hgw.2.le⟩
  have hg'_pi : g' p_i = c_new := by have h1 := hg'_ev_pi.eq_of_nhds; linarith
  have hF'_pi : F' p_i.1 = c_new := by rw [hF'_int, hg'_pi]
  have hF'_other : ∀ q ∈ critSet, q ≠ p_i → F' q.1 = st.F q.1 := fun q hq hne => by
    rw [hF'_int, hg'_out q (hother_Tr q hq hne)]; rfl
  have hXnew_lie_g' : ∀ w : CappedInterior U,
      ∃ c > 0, X_new.lieDeriv g' w = c * X_new.lieDeriv g w := fun w => by
    by_cases hwT : w ∈ T_r
    · by_cases hgw : g w ∈ Set.Ioo a₀ b₀
      · refine ⟨(1 - ρ w) + ρ w * deriv φ_1d (g w), ?_, ?_⟩
        · have hρm := hρ_Icc w; have hp := hφ1d_pos (g w)
          rcases eq_or_lt_of_le hρm.1 with h0 | hpos
          · rw [← h0]; norm_num
          · linarith [sub_nonneg.mpr hρm.2, mul_pos hpos hp]
        · change mfderivReal 5 g' w (X_new.toFun w) = _
          rw [mfderivReal_milnor_mod st.g_sm hρ_sm hφ1d_sm w (X_new.toFun w),
            show mfderivReal 5 ρ w (X_new.toFun w) = 0 from hρ_inv w hwT hgw, mul_zero, zero_add]
          rfl
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hgw
        have hev : g' =ᶠ[𝓝 w] g := by
          rcases hgw with hle | hge
          · filter_upwards [(isOpen_lt st.g_sm.continuous continuous_const).mem_nhds (show g w < a' by linarith)]
              with z hz; exact hg'_le z hz.le
          · filter_upwards [(isOpen_lt continuous_const st.g_sm.continuous).mem_nhds (show b' < g w by linarith)]
              with z hz; exact hg'_ge z hz.le
        refine ⟨1, zero_lt_one, ?_⟩
        change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
        rw [mfderivReal_congr_of_eventuallyEq hev, one_mul]
    · refine ⟨1, zero_lt_one, ?_⟩
      change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq (hg'_ev_out w hwT), one_mul]
  have hcrit_eq : {w : CappedInterior U | IsCriticalPt 5 g' w} = critSet := by
    rw [← st.crit_eq]; ext w; simp only [Set.mem_ofPred_eq]
    by_cases hwT : w ∈ T_r
    · by_cases hwp : w = p_i
      · rcases hwp.symm with rfl
        have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_congr_of_eventuallyEq hg'_ev_pi, isCriticalPt_iff_localRep h2, isCriticalPt_iff_localRep h1]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const]
      · have hnot_g : ¬ IsCriticalPt 5 g w := fun hc =>
          hother_Tr w (by rw [← st.crit_eq]; exact hc) hwp hwT
        obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
        have hpos_g' : 0 < X_new.lieDeriv g' w := by rw [hlie]; exact mul_pos hc_pos ((hXnew_pos w).mpr hnot_g)
        have hnot_g' : ¬ IsCriticalPt 5 g' w := fun hc' => by
          rw [← mfderivReal_eq_zero_iff 5] at hc'
          have h0 : X_new.lieDeriv g' w = 0 := by change mfderivReal 5 g' w (X_new.toFun w) = 0; rw [hc']; rfl
          linarith
        exact iff_of_false hnot_g' hnot_g
    · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out w hwT)
  have hg'_morse : IsMorse 5 g' := by
    intro w _ hcw
    have hcw_g : IsCriticalPt 5 g w := by
      have hm : w ∈ {z | IsCriticalPt 5 g' z} := hcw; rw [hcrit_eq, ← st.crit_eq] at hm; exact hm
    by_cases hwT : w ∈ T_r
    · have hwp : w = p_i := by
        by_contra hne; exact hother_Tr w (by rw [← st.crit_eq]; exact hcw_g) hne hwT
      rcases hwp.symm with rfl
      rw [isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_pi]
      have hnd := st.g_morse p_i (Set.mem_univ _) hcw_g
      refine ⟨?_, ?_⟩
      · have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_iff_localRep h2]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const, ← isCriticalPt_iff_localRep h1]; exact hcw_g
      · have hfd : fderiv ℝ (localRep 5 (fun z => g z + (c_new - g p_i)) p_i) = fderiv ℝ (localRep 5 g p_i) := by
          ext y v
          have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun z => localRep 5 g p_i z + (c_new - g p_i) := rfl
          rw [hloc, fderiv_add_const]
        rw [hfd]; exact hnd.2
    · rw [isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out w hwT)]
      exact st.g_morse w (Set.mem_univ _) hcw_g
  have hchart_ex' : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, F' (φ.symm y).1 = F' p.1 + morseQuad (critIdx p).1 5 y := by
    intro p hp
    obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
    by_cases hpi : p = p_i
    · rcases hpi with rfl
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_zf (g := g) (g' := g') hp_src hφp hφ_sm hφs_sm hquad hg'_ev_pi
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
    · obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_zf (g := g) (g' := g') (c := 0) hp_src hφp hφ_sm hφs_sm hquad
          (by filter_upwards [hg'_ev_out p (hother_Tr p hp hpi)] with z hz; linarith)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
  have hinj_B5' : ∀ k : ℕ, Set.InjOn (F' ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut k) := by
    intro k p hp q hq hEq
    change F' p.1 = F' q.1 at hEq
    by_cases h1 : p = p_i
    · by_cases h2 : q = p_i
      · rw [h1, h2]
      · exfalso; subst h1
        rw [hF'_pi, hF'_other q hq.1 h2] at hEq
        exact hc_avoid q hq.1 h2 (slabO1_share_slabB5_le hslab_mono hpi_O1 hp.2 hq.2) hEq
    · by_cases h2 : q = p_i
      · exfalso; subst h2
        rw [hF'_pi, hF'_other p hp.1 h1] at hEq
        exact hc_avoid p hp.1 h1 (slabO1_share_slabB5_le hslab_mono hpi_O1 hq.2 hp.2) hEq.symm
      · rw [hF'_other p hp.1 h1, hF'_other q hq.1 h2] at hEq
        exact st.inj_B5 k hp hq hEq
  refine ⟨{
    F := F'
    X := X_new
    F_cont := hF'_cont
    F_bot := hF'_bot
    F_top := hF'_top
    F_int_bounds := hF'_int_bounds
    g_sm := by rw [hF'_comp]; exact hg'_sm
    g_morse := by rw [hF'_comp]; exact hg'_morse
    crit_eq := by rw [hF'_comp]; exact hcrit_eq
    chart_ex := hchart_ex'
    inj_B5 := hinj_B5'
    X_nn := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie]; exact mul_nonneg hc_pos.le (hXnew_nn w)
    X_pos := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie, mul_pos_iff_of_pos_left hc_pos, hXnew_pos w]
      have hiff : IsCriticalPt 5 g' w ↔ IsCriticalPt 5 g w := by
        have h1 := Set.ext_iff.mp hcrit_eq w; have h2 := Set.ext_iff.mp st.crit_eq w
        simp only [Set.mem_ofPred_eq] at h1 h2; exact h1.trans h2.symm
      exact not_congr hiff.symm
    X_walls := hXnew_walls }, rfl, hF'_out, hF'_pi, hF'_other⟩

private lemma exists_gap_around_Icc_zf {A_bot B_top u v : ℝ}
    (huA : A_bot < u) (huv : u ≤ v) (hvB : v < B_top)
    (S : Finset ℝ) (hdisj : ∀ x ∈ S, x ∉ Set.Icc u v) :
    ∃ η > 0, A_bot < u - η ∧ v + η < B_top ∧ ∀ x ∈ S, x < u - η ∨ v + η < x := by
  let d₀ : ℝ := min ((u - A_bot) / 2) ((B_top - v) / 2)
  have hd₀_pos : 0 < d₀ := lt_min (by linarith) (by linarith)
  by_cases hne : S.Nonempty
  · let distIcc : ℝ → ℝ := fun x => max (u - x) (x - v)
    obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image distIcc hne
    have hx₀_pos : 0 < distIcc x₀ := by
      have hnot := hdisj x₀ hx₀
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
      · exact lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_right _ _)
    refine ⟨min d₀ (distIcc x₀ / 2), lt_min hd₀_pos (half_pos hx₀_pos), ?_, ?_, fun x hx => ?_⟩
    · have : min d₀ (distIcc x₀ / 2) ≤ (u - A_bot) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    · have : min d₀ (distIcc x₀ / 2) ≤ (B_top - v) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    · have hle : distIcc x₀ ≤ distIcc x := hmin x hx
      have hηd : min d₀ (distIcc x₀ / 2) ≤ distIcc x₀ / 2 := min_le_right _ _
      have hnot := hdisj x hx
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · left; have hdx : distIcc x = u - x := max_eq_left (by linarith); rw [hdx] at hle; linarith
      · right; have hdx : distIcc x = x - v := max_eq_right (by linarith); rw [hdx] at hle; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨d₀, hd₀_pos, ?_, ?_, fun x hx => by rw [hne] at hx; exact (Finset.notMem_empty x hx).elim⟩
    · have : d₀ ≤ (u - A_bot) / 2 := min_le_left _ _; linarith
    · have : d₀ ≤ (B_top - v) / 2 := min_le_right _ _; linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private theorem move_single_crit_down_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (_hhi_top : hi < B_top)
    (hpi_gt_lo : lo < st.F p_i.1)
    (hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      lo < st.F q.1 → st.F q.1 < st.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) :
    ∃ (st' : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hpi_B5 : p_i ∈ slabB5 r_sm slabCut m := slabO1_subset_slabB5 hslab_mono m hpi_O1
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_avoid : Finset (CappedInterior U) := (hcrit_fin (m + 4)).toFinset
  let S_between : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx →
      Finset (CappedInterior U) := fun st0 =>
    S_B5.filter (fun q => lo < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1)
  have hind : ∀ n : ℕ, ∀ st0 : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      lo < st0.F p_i.1 →
      (∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st0.F q.1 → st0.F q.1 < st0.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) →
      (S_between st0).card = n →
      ∃ (st' : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st0.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st0.X.toFun w) ∧
        st'.F p_i.1 ∈ Set.Ioo lo hi ∧
        (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st0.F q.1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st0 hpi_lo0 hidx0 hcard
      by_cases hlt_hi : st0.F p_i.1 < hi
      · exact ⟨st0, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
          fun _ _ => rfl, fun _ _ => rfl, ⟨hpi_lo0, hlt_hi⟩, fun _ _ _ => rfl⟩
      · push Not at hlt_hi
        have hpi_Btop : st0.F p_i.1 < B_top := (st0.F_int_bounds p_i).2
        let badVals : Finset ℝ := S_avoid.image (fun q => st0.F q.1)
        let S_above : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F p_i.1 < st0.F q.1)
        have hb₀_ex : ∃ b₀ : ℝ, st0.F p_i.1 < b₀ ∧ b₀ < B_top ∧ ∀ q ∈ S_above, b₀ < st0.F q.1 := by
          by_cases hne : S_above.Nonempty
          · obtain ⟨q₀, hq₀, hmin⟩ := S_above.exists_min_image (fun q => st0.F q.1) hne
            have hgt : st0.F p_i.1 < st0.F q₀.1 := (Finset.mem_filter.mp hq₀).2
            refine ⟨(st0.F p_i.1 + st0.F q₀.1) / 2, by linarith, by linarith [(st0.F_int_bounds q₀).2], fun q hq => ?_⟩
            linarith [hmin q hq]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨(st0.F p_i.1 + B_top) / 2, by linarith, by linarith,
              fun q hq => by rw [hne] at hq; exact (Finset.notMem_empty q hq).elim⟩
        obtain ⟨b₀, hb₀_gt, hb₀_top, hb₀_above⟩ := hb₀_ex
        obtain ⟨φ_i, hpi_src, hφip, hφi_sm, hφis_sm, hquad_i⟩ := st0.chart_ex p_i hpi_crit
        by_cases hne_bet : (S_between st0).Nonempty
        · obtain ⟨p_j, hpj_mem, hpj_max⟩ := (S_between st0).exists_max_image (fun q => st0.F q.1) hne_bet
          have hpj_SB5 : p_j ∈ S_B5 := (Finset.mem_filter.mp hpj_mem).1
          have hpj_crit : p_j ∈ critSet := ((hmem_SB5 p_j).mp hpj_SB5).1
          have hpj_B5 : p_j ∈ slabB5 r_sm slabCut m := ((hmem_SB5 p_j).mp hpj_SB5).2
          have hpj_lo : lo < st0.F p_j.1 := (Finset.mem_filter.mp hpj_mem).2.1
          have hgp_lt : st0.F p_j.1 < st0.F p_i.1 := (Finset.mem_filter.mp hpj_mem).2.2
          have hk_le : (critIdx p_i).1 ≤ (critIdx p_j).1 := hidx0 p_j ⟨hpj_crit, hpj_B5⟩ hpj_lo hgp_lt
          let S_below : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F q.1 < st0.F p_j.1)
          have ha₀_ex : ∃ a₀ : ℝ, lo < a₀ ∧ a₀ < st0.F p_j.1 ∧ ∀ q ∈ S_below, st0.F q.1 < a₀ := by
            by_cases hne_b : S_below.Nonempty
            · obtain ⟨q₀, hq₀, hmax⟩ := S_below.exists_max_image (fun q => st0.F q.1) hne_b
              have hlt : st0.F q₀.1 < st0.F p_j.1 := (Finset.mem_filter.mp hq₀).2
              let lb : ℝ := max lo (st0.F q₀.1)
              have hlb_lt : lb < st0.F p_j.1 := max_lt hpj_lo hlt
              refine ⟨(lb + st0.F p_j.1) / 2, by linarith [le_max_left lo (st0.F q₀.1)], by linarith, fun q hq => ?_⟩
              linarith [hmax q hq, le_max_right lo (st0.F q₀.1)]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne_b
              exact ⟨(lo + st0.F p_j.1) / 2, by linarith, by linarith,
                fun q hq => by rw [hne_b] at hq; exact (Finset.notMem_empty q hq).elim⟩
          obtain ⟨a₀, ha₀_lo, ha₀_lt, ha₀_below⟩ := ha₀_ex
          let others_vals : Finset ℝ := ((S_B5.erase p_i).erase p_j).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nej : q ≠ p_j := (Finset.mem_erase.mp hq).1
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
            have hq_mem := (hmem_SB5 q).mp hq_SB5
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m hq_mem ⟨hpi_crit, hpi_B5⟩ h)
            have hne_j : st0.F q.1 ≠ st0.F p_j.1 := fun h => hq_nej (st0.inj_B5 m hq_mem ⟨hpj_crit, hpj_B5⟩ h)
            rcases lt_or_gt_of_ne hne_j with hltj | hgtj
            · linarith [ha₀_below q (Finset.mem_filter.mpr ⟨hq_SB5, hltj⟩), hIcc.1]
            · rcases lt_or_gt_of_ne hne_i with hlti | hgti
              · have hmem_bet : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, ⟨lt_trans hpj_lo hgtj, hlti⟩⟩
                linarith [hpj_max q hmem_bet]
              · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_zf (lt_trans hlo_bot ha₀_lo) (by linarith) hb₀_top others_vals hdisj_other
          have honly_two : ∀ w ∈ slabB5 r_sm slabCut m,
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w →
              w = p_i ∨ w = p_j := by
            intro w hwB hlo_w hhi_w hcw
            by_contra hnot; push Not at hnot
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, (hmem_SB5 w).mpr ⟨hw_crit, hwB⟩⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          obtain ⟨φ_j, hpj_src, hφjp, hφj_sm, hφjs_sm, hquad_j⟩ := st0.chart_ex p_j hpj_crit
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O5, hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_downward_swap_tube_5d hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top (fun _ => rfl) st0.g_sm st0.X_nn st0.X_pos st0.X_walls
              hk_le (Nat.le_of_lt_succ (critIdx p_j).2) hpi_O1 (hcrit_no_wall p_i hpi_crit)
              (hcrit_no_wall p_j hpj_crit) hgp_lt hpi_src hφip hφi_sm hφis_sm hquad_i
              hpj_src hφjp hφj_sm hφjs_sm hquad_j hη_pos ha₀_lt hb₀_gt hη_Abot hη_Btop honly_two
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT => by
            have hqB5 : q ∈ slabB5 r_sm slabCut m := openWallWindow_subset_closed _ _ _ _ (hTr_O5 hqT)
            have hqb := hTr_band hqT
            have hcq : IsCriticalPt 5 (st0.F ∘ Subtype.val) q := by rwa [← st0.crit_eq] at hq
            rcases honly_two q hqB5 hqb.1 hqb.2 hcq with rfl | rfl
            · exact hne rfl
            · exact hpj_not_Tr hqT
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ := (Set.Ioo_infinite ha₀_lt).exists_notMem_finset badVals
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step_zf hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨lt_trans ha₀_lt hgp_lt, hb₀_gt⟩ ⟨hc_Ioo.1, lt_trans (lt_trans hc_Ioo.2 hgp_lt) hb₀_gt⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
          have hsub_bet : S_between st₁ ⊆ (S_between st0).erase p_j := by
            intro q hq
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_filter.mp hq).1
            have hq_lo : lo < st₁.F q.1 := (Finset.mem_filter.mp hq).2.1
            have hq_lt : st₁.F q.1 < st₁.F p_i.1 := (Finset.mem_filter.mp hq).2.2
            have hq_nei : q ≠ p_i := fun h => by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
            have hq_eq : st₁.F q.1 = st0.F q.1 := hst₁_other q ((hmem_SB5 q).mp hq_SB5).1 hq_nei
            rw [hq_eq] at hq_lo hq_lt; rw [hst₁_pi] at hq_lt
            have hq_nej : q ≠ p_j := fun h => by rw [h] at hq_lt; linarith [hc_Ioo.2]
            exact Finset.mem_erase.mpr ⟨hq_nej, Finset.mem_filter.mpr ⟨hq_SB5, hq_lo, lt_trans (lt_trans hq_lt hc_Ioo.2) hgp_lt⟩⟩
          have hcard_lt : (S_between st₁).card < n := by
            have h1 := Finset.card_le_card hsub_bet
            have h2 := Finset.card_erase_lt_of_mem hpj_mem
            omega
          have hidx₁ : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
              lo < st₁.F q.1 → st₁.F q.1 < st₁.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1 := by
            intro q hq hqlo hqlt
            have hq_bet : q ∈ S_between st₁ := Finset.mem_filter.mpr ⟨(hmem_SB5 q).mpr hq, hqlo, hqlt⟩
            have hq_bet0 : q ∈ S_between st0 := (Finset.mem_erase.mp (hsub_bet hq_bet)).2
            exact hidx0 q hq (Finset.mem_filter.mp hq_bet0).2.1 (Finset.mem_filter.mp hq_bet0).2.2
          obtain ⟨st₂, K_f₂, K_x₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_pi, hst₂_other⟩ :=
            ih (S_between st₁).card hcard_lt st₁ (by rw [hst₁_pi]; exact lt_trans ha₀_lo hc_Ioo.1) hidx₁ rfl
          refine ⟨st₂, T_r ∪ K_f₂, K_x ∪ K_x₂, hTr_cpt.union hKf₂_cpt, Set.union_subset hTr_O5 hKf₂_O5,
            hKx_cpt.union hKx₂_cpt, Set.union_subset hKx_O5 hKx₂_O5, ?_, ?_, hst₂_pi, ?_⟩
          · intro z hz
            rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
              hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
          · intro w hw
            rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_X, hXnew_out w (fun h => hw (Or.inl h))]
          · intro q hq hne; rw [hst₂_other q hq hne, hst₁_other q hq hne]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_bet
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ :=
            (Set.Ioo_infinite (show (lo + hi) / 2 < hi by linarith)).exists_notMem_finset badVals
          let a₀ : ℝ := (lo + c_new) / 2
          have ha₀_lo : lo < a₀ := by dsimp [a₀]; linarith [hc_Ioo.1]
          have ha₀_c : a₀ < c_new := by dsimp [a₀]; linarith [hc_Ioo.1]
          let others_vals : Finset ℝ := (S_B5.erase p_i).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp hq).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp hq).2
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m ((hmem_SB5 q).mp hq_SB5) ⟨hpi_crit, hpi_B5⟩ h)
            rcases lt_or_gt_of_ne hne_i with hlti | hgti
            · by_cases hlo_q : lo < st0.F q.1
              · have hmem : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, hlo_q, hlti⟩
                rw [hne_bet] at hmem; exact Finset.notMem_empty q hmem
              · linarith [hIcc.1]
            · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_zf (lt_trans hlo_bot ha₀_lo) (by linarith [hc_Ioo.2]) hb₀_top others_vals hdisj_other
          have hB3_B5 : closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabB5 r_sm slabCut m := fun w hw => by
            rcases m with _ | _ | _ | k
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw.2 (hslab_mono (by omega)).le
            · exact ⟨le_trans (hslab_mono (by omega)).le hw.1, le_trans hw.2 (hslab_mono (by omega)).le⟩
          have honly_one : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1),
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w → w = p_i := by
            intro w hw3 hlo_w hhi_w hcw
            by_contra hne
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hne, (hmem_SB5 w).mpr ⟨hw_crit, hB3_B5 hw3⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          have hO1_O5 : slabO1 r_sm slabCut m ⊆ slabO5 r_sm slabCut m :=
            (openWallWindow_subset_expand r_sm hslab_mono _ _).trans (openWallWindow_subset_expand r_sm hslab_mono _ _)
          have hO3_O5 : openWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabO5 r_sm slabCut m :=
            openWallWindow_subset_expand r_sm hslab_mono _ _
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O1, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O3, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_normalized_tube_in_3slab_block hr_cont hr_int hr_prop hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top st0.g_sm (fun _ => rfl) st0.X_nn st0.X_pos st0.X_walls
              hpi_O1 (hcrit_no_wall p_i hpi_crit) hpi_src hφip hφi_sm hφis_sm hquad_i
              (a₀ := a₀) (b₀ := b₀) hη_pos hη_Abot (show a₀ < st0.F p_i.1 by linarith [hc_Ioo.2]) hb₀_gt hη_Btop honly_one
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT =>
            hne (honly_one q (openWallWindow_subset_closed _ _ _ _ (hTr_O3 hqT))
              (hTr_band hqT).1 (hTr_band hqT).2 (by rwa [← st0.crit_eq] at hq))
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step_zf hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨by linarith [hc_Ioo.2], hb₀_gt⟩ ⟨ha₀_c, by linarith [hc_Ioo.2]⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one (fun w _ hgw => hρ_inv w hgw)
          exact ⟨st₁, T_r, K_x, hTr_cpt, hTr_O3.trans hO3_O5, hKx_cpt, hKx_O1.trans hO1_O5,
            hst₁_out, fun w hw => by rw [hst₁_X, hXnew_out w hw],
            by rw [hst₁_pi]; exact ⟨by linarith [hc_Ioo.1], hc_Ioo.2⟩, hst₁_other⟩
  exact hind (S_between st).card st hpi_gt_lo hidx_le rfl

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
private lemma move_finset_down_in_slab_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (m : ℕ) (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (S : Finset (CappedInterior U))
    (hS_sub : ∀ p ∈ S, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt)
    (st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (hS_gt_lo : ∀ p ∈ S, lo < st.F p.1)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo) :
    ∃ (st' : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      (∀ p ∈ S, st'.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, q ∉ S → st'.F q.1 = st.F q.1) := by
  classical
  induction S using Finset.induction_on generalizing st with
  | empty =>
    exact ⟨st, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert p₀ S' hp₀_not ih =>
    have hp₀_spec := hS_sub p₀ (Finset.mem_insert_self p₀ S')
    have hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st.F q.1 → st.F q.1 < st.F p₀.1 → (critIdx p₀).1 ≤ (critIdx q).1 := by
      intro q hq hlo_q _
      rw [hp₀_spec.2.2]
      by_contra hlt; push Not at hlt
      linarith [hbarrier q hq.1 hlt]
    obtain ⟨st₁, Kf₁, Kx₁, hKf₁_cpt, hKf₁_O5, hKx₁_cpt, hKx₁_O5, hst₁_out, hst₁_Xout, hst₁_p₀, hst₁_other⟩ :=
      move_single_crit_down_zf hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall st m p₀ hp₀_spec.1 hp₀_spec.2.1 hlo_bot hlo_hi hhi_top
        (hS_gt_lo p₀ (Finset.mem_insert_self p₀ S')) hidx_le
    have hS'_sub : ∀ p ∈ S', p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt :=
      fun p hp => hS_sub p (Finset.mem_insert_of_mem hp)
    have hS'_gt : ∀ p ∈ S', lo < st₁.F p.1 := fun p hp => by
      have hne : p ≠ p₀ := fun h => hp₀_not (h ▸ hp)
      rw [hst₁_other p (hS'_sub p hp).1 hne]
      exact hS_gt_lo p (Finset.mem_insert_of_mem hp)
    have hbar₁ : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₁.F q.1 ≤ lo := fun q hq hlt => by
      have hne : q ≠ p₀ := fun h => by rw [h, hp₀_spec.2.2] at hlt; exact lt_irrefl _ hlt
      rw [hst₁_other q hq hne]; exact hbarrier q hq hlt
    obtain ⟨st₂, Kf₂, Kx₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_S', hst₂_other⟩ :=
      ih hS'_sub st₁ hS'_gt hbar₁
    refine ⟨st₂, Kf₁ ∪ Kf₂, Kx₁ ∪ Kx₂, hKf₁_cpt.union hKf₂_cpt, Set.union_subset hKf₁_O5 hKf₂_O5,
      hKx₁_cpt.union hKx₂_cpt, Set.union_subset hKx₁_O5 hKx₂_O5, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
        hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
    · intro w hw
      rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_Xout w (fun h => hw (Or.inl h))]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [hst₂_other p hp₀_spec.1 hp₀_not]; exact hst₁_p₀
      · exact hst₂_S' p hp'
    · intro q hq hnot
      have hne : q ≠ p₀ := fun h => hnot (h ▸ Finset.mem_insert_self p₀ S')
      have hnot' : q ∉ S' := fun h => hnot (Finset.mem_insert_of_mem h)
      rw [hst₂_other q hq hnot', hst₁_other q hq hne]

private theorem global_downward_pass_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₀.F q.1 ≤ lo) :
    ∃ st_inf : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → st_inf.F p.1 < hi) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st₀.F p.1 → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U →
        ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st_inf.F y = st₀.F y) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hO1_fin : ∀ m : ℕ, (critSet ∩ slabO1 r_sm slabCut m).Finite := fun m =>
    (hcrit_fin m).subset fun w hw => ⟨hw.1, (slabO1_r_lt m hw.2).le⟩
  let S_m : ℕ → Finset (CappedInterior U) := fun m =>
    (hO1_fin m).toFinset.filter (fun p => critIdx p = k_tgt ∧ lo < st₀.F p.1)
  have hSm_mem : ∀ m p, p ∈ S_m m ↔ p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt ∧ lo < st₀.F p.1 := by
    intro m p; simp only [S_m, Finset.mem_filter, (hO1_fin m).mem_toFinset, Set.mem_inter_iff]; tauto
  let Inv : ℕ → WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx → Prop := fun m st =>
    (∀ q ∈ critSet, (∀ r < m, q ∉ S_m r) → st.F q.1 = st₀.F q.1) ∧
    (∀ r < m, ∀ p ∈ S_m r, st.F p.1 ∈ Set.Ioo lo hi)
  have hstep : ∀ (m : ℕ) (cur : {st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st}),
      ∃ (nxt : {st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv (m + 1) st})
        (Kf Kx : Set (CappedInterior U)),
        IsCompact Kf ∧ Kf ⊆ slabO5 r_sm slabCut m ∧
        IsCompact Kx ∧ Kx ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf → nxt.1.F z = cur.1.F z) ∧
        (∀ w ∉ Kx, nxt.1.X.toFun w = cur.1.X.toFun w) := by
    intro m ⟨st, hnot_yet, hdone⟩
    have hSm_sub : ∀ p ∈ S_m m, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt := fun p hp => by
      have h := (hSm_mem m p).mp hp; exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hSm_gt : ∀ p ∈ S_m m, lo < st.F p.1 := fun p hp => by
      have h := (hSm_mem m p).mp hp
      have hnot_prev : ∀ r < m, p ∉ S_m r := fun r hr hpr =>
        Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hr)) ((hSm_mem r p).mp hpr).2.1 h.2.1
      rw [hnot_yet p h.1 hnot_prev]; exact h.2.2.2
    have hbar_cur : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo := fun q hq hlt => by
      have hnot_prev : ∀ r < m, q ∉ S_m r := fun r _ hqr => by
        rw [((hSm_mem r q).mp hqr).2.2.1] at hlt; exact lt_irrefl _ hlt
      rw [hnot_yet q hq hnot_prev]; exact hbarrier q hq hlt
    obtain ⟨st', Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hSm_in, hother⟩ :=
      move_finset_down_in_slab_zf hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall m k_tgt hlo_bot hlo_hi hhi_top (S_m m) hSm_sub st hSm_gt hbar_cur
    refine ⟨⟨st', ?_, ?_⟩, Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout⟩
    · intro q hq hnot
      rw [hother q hq (hnot m (Nat.lt_succ_self m)), hnot_yet q hq (fun r hr => hnot r (Nat.lt_succ_of_lt hr))]
    · intro r hr p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · have hnot_m : p ∉ S_m m := fun hpm =>
          Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hlt))
            ((hSm_mem r p).mp hp).2.1 ((hSm_mem m p).mp hpm).2.1
        rw [hother p ((hSm_mem r p).mp hp).1 hnot_m]; exact hdone r hlt p hp
      · exact hSm_in p hp
  let seq : (m : ℕ) → {st : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st} :=
    Nat.rec ⟨st₀, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩ (fun m cur => (hstep m cur).choose)
  let stSeq : ℕ → WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx := fun m => (seq m).1
  let KfSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose
  let KxSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose_spec.choose
  have hspec : ∀ m : ℕ,
      IsCompact (KfSeq m) ∧ KfSeq m ⊆ slabO5 r_sm slabCut m ∧
      IsCompact (KxSeq m) ∧ KxSeq m ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' KfSeq m → (stSeq (m + 1)).F z = (stSeq m).F z) ∧
      (∀ w ∉ KxSeq m, (stSeq (m + 1)).X.toFun w = (stSeq m).X.toFun w) := fun m =>
    (hstep m (seq m)).choose_spec.choose_spec.choose_spec
  have hKf_B5 : ∀ m, KfSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKx_B5 : ∀ m, KxSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.2.2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKf_lf_int : LocallyFinite KfSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKf_B5
  have hKx_lf_int : LocallyFinite KxSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKx_B5
  have hKf_lf_cyl : LocallyFinite (fun m => (Subtype.val : CappedInterior U → CappedCylinder U) '' KfSeq m) :=
    (locallyFinite_slabB5_cyl hr_cont hslab_step).subset fun m => Set.image_mono (hKf_B5 m)
  obtain ⟨g_inf, hg_loc, hginf_sm, hginf_morse, hginf_crit_pres, hginf_chart_pres⟩ :=
    exists_locally_finite_limit_of_morse_sequence (n := 5) (fun m => (stSeq m).F ∘ Subtype.val) KfSeq
      (fun m => (stSeq m).g_sm) (fun m => (stSeq m).g_morse) (fun m => (hspec m).1) hKf_lf_int
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
  obtain ⟨F_inf, hFinf_cont, hFinf_int, hFinf_bdry⟩ :=
    exists_continuous_cappedCylinder_extension_of_locallyFinite st₀.F_cont
      (g := fun m => (stSeq m).F ∘ Subtype.val) (fun _ => rfl) hginf_sm.continuous
      (fun m => (hspec m).1) hKf_lf_cyl
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
      (fun w => by obtain ⟨N, _, _, hwU, hEq, _⟩ := hg_loc w; exact ⟨N, hEq w hwU⟩)
  obtain ⟨X_inf, hX_loc⟩ :=
    exists_locally_finite_limit_of_vf_sequence (fun m => (stSeq m).X) KxSeq hKx_lf_int
      (fun m w hw => (hspec m).2.2.2.2.2 w hw)
  have hFinf_comp : (F_inf ∘ Subtype.val : CappedInterior U → ℝ) = g_inf := funext hFinf_int
  have hFinf_bdry_eq : ∀ z : CappedCylinder U, z ∉ CappedInterior U → F_inf z = st₀.F z := fun z hz => by
    obtain ⟨V, _, hzV, hVeq⟩ := hFinf_bdry z hz; exact hVeq z hzV
  have hsim_loc : ∀ w : CappedInterior U, ∃ (N : ℕ) (U_w : Set (CappedInterior U)),
      IsOpen U_w ∧ w ∈ U_w ∧ (∀ y ∈ U_w, g_inf y = (stSeq N).F y.1) ∧
      (∀ y ∈ U_w, X_inf.toFun y = (stSeq N).X.toFun y) := fun w => by
    obtain ⟨Nf, Uf, hUf, hwUf, hEqf, hstabf⟩ := hg_loc w
    obtain ⟨Nx, Ux, hUx, hwUx, hEqx, hstabx⟩ := hX_loc w
    refine ⟨max Nf Nx, Uf ∩ Ux, hUf.inter hUx, ⟨hwUf, hwUx⟩,
      fun y hy => by rw [hEqf y hy.1, ← hstabf (max Nf Nx) (le_max_left _ _) y hy.1]; rfl,
      fun y hy => by rw [hEqx y hy.2, ← hstabx (max Nf Nx) (le_max_right _ _) y hy.2]⟩
  have hB5_stable : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      ∀ m ≥ k + 6, (stSeq m).F w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hnot : w ∉ KfSeq (k + 6 + d) := fun hmem =>
        Set.disjoint_left.mp (slabB5_disjoint_of_add_six hslab_mono (by omega : k + 6 ≤ k + 6 + d))
          hwk (hKf_B5 _ hmem)
      rw [(hspec (k + 6 + d)).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hnot (Subtype.ext hEq ▸ hz)), ih (by omega)]
  have hFinf_eq_B5 : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      F_inf w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk
    obtain ⟨N, U_w, _, hwU, hEq, hstab⟩ := hg_loc w
    have hM : (stSeq (max N (k + 6))).F w.1 = (stSeq N).F w.1 := hstab (max N (k + 6)) (le_max_left _ _) w hwU
    have hM2 : (stSeq (max N (k + 6))).F w.1 = (stSeq (k + 6)).F w.1 := hB5_stable k w hwk _ (le_max_right _ _)
    rw [hFinf_int w, hEq w hwU]; change (stSeq N).F w.1 = (stSeq (k + 6)).F w.1; rw [← hM, hM2]
  have hcrit_eq_inf : {w : CappedInterior U | IsCriticalPt 5 g_inf w} = critSet := by
    rw [hginf_crit_pres (fun m => (stSeq m).crit_eq.trans st₀.crit_eq.symm)]; exact st₀.crit_eq
  let st_inf : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx := {
    F := F_inf
    X := X_inf
    F_cont := hFinf_cont
    F_bot := fun x => by
      have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
        have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_bot x
    F_top := fun u => by
      have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
        have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_top u
    F_int_bounds := fun w => by
      obtain ⟨N, U_w, _, hwU, hEq, _⟩ := hg_loc w
      rw [hFinf_int w, hEq w hwU]; exact (stSeq N).F_int_bounds w
    g_sm := by rw [hFinf_comp]; exact hginf_sm
    g_morse := by rw [hFinf_comp]; exact hginf_morse
    crit_eq := by rw [hFinf_comp]; exact hcrit_eq_inf
    chart_ex := fun p hp => by
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ := hginf_chart_pres p (critIdx p).1 (fun m => (stSeq m).chart_ex p hp)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hFinf_int] using h5 y hy⟩
    inj_B5 := fun k p hp q hq hEq => by
      change F_inf p.1 = F_inf q.1 at hEq
      rw [hFinf_eq_B5 k p hp.2, hFinf_eq_B5 k q hq.2] at hEq
      exact (stSeq (k + 6)).inj_B5 k hp hq hEq
    X_nn := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 ≤ mfderivReal 5 g_inf w (X_inf.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU]
      exact (stSeq N).X_nn w
    X_pos := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 < mfderivReal 5 g_inf w (X_inf.toFun w) ↔ _
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU, isCriticalPt_congr_of_eventuallyEq hev]
      exact (stSeq N).X_pos w
    X_walls := ⟨fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
          else mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
        rw [hEqx w hwU]; exact (stSeq N).X_walls.1 k w hwall,
      fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
          else 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
        rw [hEqx w hwU]; exact (stSeq N).X_walls.2 k w hwall⟩ }
  refine ⟨st_inf, ?_, ?_, ?_, hFinf_bdry⟩
  · intro p hp hidx
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 < hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    by_cases hgt : lo < st₀.F p.1
    · exact ((seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)).2
    · have hnot_all : ∀ r < m + 6, p ∉ S_m r := fun r _ hpr => hgt ((hSm_mem r p).mp hpr).2.2.2
      rw [(seq (m + 6)).2.1 p hp hnot_all]; linarith
  · intro p hp hidx hgt
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 ∈ Set.Ioo lo hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)
  · intro q hq hne
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall q hq)
    change F_inf q.1 = st₀.F q.1
    rw [hFinf_eq_B5 m q (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.1 q hq (fun r _ hqr => hne ((hSm_mem r q).mp hqr).2.2.1)

private theorem global_upward_pass_zf
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, k_tgt.1 < (critIdx q).1 → hi ≤ st₀.F q.1) :
    ∃ st_inf : WallTrappedMorseStateZF r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st_inf.F p.1) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → st₀.F p.1 < hi → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U →
        ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st_inf.F y = st₀.F y) := by
  let k' : Fin 6 := ⟨5 - k_tgt.1, by omega⟩
  obtain ⟨st_neg', hlt, hIoo, hother, hbdry⟩ :=
    global_downward_pass_zf hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st₀.neg k' (lo := -hi) (hi := -lo)
      (by linarith) (by linarith) (by linarith)
      (fun q hq hlt' => by
        change -st₀.F q.1 ≤ -hi
        have hgt : k_tgt.1 < (critIdx q).1 := by
          change 5 - (critIdx q).1 < 5 - k_tgt.1 at hlt'; omega
        linarith [hbarrier q hq hgt])
  refine ⟨st_neg'.unneg, ?_, ?_, ?_, ?_⟩
  · intro p hp hidx
    have h1 := hlt p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
    change lo < -st_neg'.F p.1; linarith
  · intro p hp hidx hlt0
    have h1 := hIoo p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
      (show -hi < -st₀.F p.1 by linarith)
    exact ⟨show lo < -st_neg'.F p.1 by linarith [h1.2], show -st_neg'.F p.1 < hi by linarith [h1.1]⟩
  · intro q hq hne
    have hne' : (⟨5 - (critIdx q).1, by omega⟩ : Fin 6) ≠ k' := fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp [k'] at this; omega))
    change -st_neg'.F q.1 = st₀.F q.1
    rw [hother q hq hne']; change -(-st₀.F q.1) = st₀.F q.1; ring
  · intro z hz
    obtain ⟨V, hV_open, hzV, hVeq⟩ := hbdry z hz
    refine ⟨V, hV_open, hzV, fun y hy => ?_⟩
    change -st_neg'.F y = st₀.F y
    rw [hVeq y hy]; change -(-st₀.F y) = st₀.F y; ring

set_option maxHeartbeats 1200000 in
/-- **Part 2A Main Theorem — Cap-Free Wall-Trapped Self-Indexed Morse Structure WITH Boundary Collars**:
Produces `(S : WallTrappedSelfIndexedStructure hU D eU δ, C_col : CappedBoundaryCollarData5D S)` with
`S.Wctrl = Wctrl` AND all three cap-free conditions `(CF₀)`, `(CF_odd)`, `(CF_even)` verbatim on
`(S.r_sm, S.slabCut)`! -/
theorem exists_capFree_wallTrapped_selfIndexed_with_collar_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ S.slabCut 0 →
        (connectedComponentIn {z : CappedCylinder U | S.r_sm z ≤ S.slabCut 0} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), S.slabCut (2 * k + 1) ≤ S.r_sm w → S.r_sm w ≤ S.slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U | S.slabCut (2 * k + 1) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), S.slabCut (2 * k) ≤ S.r_sm w → S.r_sm w ≤ S.slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U | S.slabCut (2 * k) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty) := by
  classical
  obtain ⟨r_sm, slabCut, F_morse, V₀'', V₁'', β, X_trap, δ_wall,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hFm_cont, hFm_int, hV₀''_open, hV₁''_open, hV₀₁''_disj, hM₀_V₀'', hM₁_V₁'', hV₁''_sub,
    hβ_cd, hβ_bound, hFm_collar, hr_indep_bot, hr_indep_top, hr_bot_sm, hr_top_sm,
    hFm_bot, hFm_top, hFm_bounds, hFm_morse, hFm_inj, hFm_crit_fin,
    hδ_bd, hcrit_no_wall₀, hXtrap_nn, hXtrap_pos, hXtrap_walls,
    hCF₀, hCF_odd, hCF_even⟩ :=
    exists_capFree_wallTrapped_gradient_5d hU D eU Wctrl hδ_le
  have hδ_pos : ∀ k, 0 < δ_wall k := fun k => (hδ_bd k).1
  have hδ_le16 : ∀ k, δ_wall k ≤ 1 / 16 := fun k => (hδ_bd k).2
  let F₀ : CappedCylinder U → ℝ := fun z => 6 * F_morse z - 1 / 2
  have hF₀_comp : (F₀ ∘ Subtype.val : CappedInterior U → ℝ) = fun w => 6 * (F_morse ∘ Subtype.val) w + (-(1 / 2 : ℝ)) := by
    funext w; dsimp [F₀]; ring
  have hF₀_cont : Continuous F₀ := (continuous_const.mul hFm_cont).sub continuous_const
  have hF₀_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F₀ ∘ Subtype.val : CappedInterior U → ℝ) :=
    (contMDiff_const.mul hFm_int).sub contMDiff_const
  have haff := isCriticalPt_and_isMorse_affine_zf hFm_int (a := 6) (b := -(1 / 2 : ℝ)) (by norm_num)
  have hcrit_iff₀ : ∀ w, IsCriticalPt 5 (F₀ ∘ Subtype.val) w ↔ IsCriticalPt 5 (F_morse ∘ Subtype.val) w := fun w => by
    rw [hF₀_comp]; exact haff.1 w
  have hF₀_morse : IsMorse 5 (F₀ ∘ Subtype.val : CappedInterior U → ℝ) := by
    rw [hF₀_comp]; exact haff.2 hFm_morse
  let critSet : Set (CappedInterior U) := {w : CappedInterior U | IsCriticalPt 5 (F₀ ∘ Subtype.val) w}
  have hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite := fun k =>
    (hFm_crit_fin k).subset fun w ⟨hcw, hrle⟩ => ⟨(hcrit_iff₀ w).mp hcw, hrle⟩
  have hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j| := fun p hp j =>
    hcrit_no_wall₀ p ((hcrit_iff₀ p).mp hp) j
  have hidx_chart : ∀ p : CappedInterior U, ∃ j : Fin 6,
      p ∈ critSet →
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F₀ (φ.symm y).1 = F₀ p.1 + morseQuad j.1 5 y) ∧
      (∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, F₀ (φ'.symm y).1 = F₀ p.1 + morseQuad k' 5 y) →
        k' = j.1) := by
    intro p
    by_cases hp : p ∈ critSet
    · obtain ⟨k, hk5, φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩ := exists_smooth_morse_chart hF₀_int_sm hF₀_morse p hp
      obtain ⟨k₀, _, huniq₀, _⟩ := morse_critical_point_chart_and_index hF₀_int_sm hF₀_morse p hp
      have hk_eq : k = k₀ := huniq₀ k hk5 φ hps hφp (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      subst hk_eq
      exact ⟨⟨k, Nat.lt_succ_of_le hk5⟩, fun _ => ⟨⟨φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩, huniq₀⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose critIdx hcritIdx_spec using hidx_chart
  have hXtrap_lie₀ : ∀ w, X_trap.lieDeriv (F₀ ∘ Subtype.val) w = 6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
    intro w
    let f_aff : ℝ → ℝ := fun t => 6 * t - 1 / 2
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) w
      (f := F_morse ∘ Subtype.val) (g := f_aff)
      (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _)))
      ((hFm_int w).mdifferentiableAt (by simp))
    have hlin_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) = fderiv ℝ f_aff (F_morse w.1) := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) :=
        mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _))
      ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (f_aff ∘ (F_morse ∘ Subtype.val)) w (X_trap.toFun w) : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1)
          ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ) :=
      congrArg (fun L => (L (X_trap.toFun w) : ℝ)) hcomp
    have h2 : fderiv ℝ f_aff (F_morse w.1) (X_trap.lieDeriv (F_morse ∘ Subtype.val) w) =
        6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
      have hd : HasDerivAt f_aff 6 (F_morse w.1) := by
        simpa [f_aff] using ((hasDerivAt_id (F_morse w.1)).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
      rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]
    exact h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ)) hlin_d).trans h2)
  let st₀ : WallTrappedMorseStateZF r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx := {
    F := F₀
    X := X_trap
    F_cont := hF₀_cont
    F_bot := fun x => Or.inl (by dsimp [F₀]; rw [hFm_bot x]; norm_num)
    F_top := fun u => Or.inr (by dsimp [F₀]; rw [hFm_top u]; norm_num)
    F_int_bounds := fun w => ⟨by dsimp [F₀]; linarith [(hFm_bounds w).1], by dsimp [F₀]; linarith [(hFm_bounds w).2]⟩
    g_sm := hF₀_int_sm
    g_morse := hF₀_morse
    crit_eq := rfl
    chart_ex := fun p hp => (hcritIdx_spec p hp).1
    inj_B5 := fun _ p hp q hq hEq => hFm_inj ((hcrit_iff₀ p).mp hp.1) ((hcrit_iff₀ q).mp hq.1)
      (by change 6 * F_morse p.1 - 1 / 2 = 6 * F_morse q.1 - 1 / 2 at hEq; change F_morse p.1 = F_morse q.1; linarith)
    X_nn := fun w => by rw [hXtrap_lie₀ w]; linarith [hXtrap_nn w]
    X_pos := fun w => by
      rw [hXtrap_lie₀ w, hcrit_iff₀ w]
      constructor
      · intro h; exact (hXtrap_pos w).mp (by linarith)
      · intro h; linarith [(hXtrap_pos w).mpr h]
    X_walls := hXtrap_walls }
  have hup_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseStateZF r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, 6 - d ≤ (critIdx p).1 → ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st.F y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st₀, fun p _ h => by have := (critIdx p).2; omega,
        fun z _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hge_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨6 - (d + 1), by omega⟩
      have hbar : ∀ q ∈ critSet, j.1 < (critIdx q).1 → (j.1 : ℝ) + 1 / 4 ≤ st.F q.1 := fun q hq hlt => by
        have hstep_q : (j.1 : ℝ) + 1 ≤ ((critIdx q).1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_lo := hge_prev q hq (by dsimp [j] at hlt; omega)
        linarith
      obtain ⟨st', hgt_j, _, hother_j, hbdry_j⟩ :=
        global_upward_pass_zf hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le16 hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp hge => ?_, fun z hz => ?_⟩
      · by_cases heq : critIdx p = j
        · rw [heq]; exact hgt_j p hp heq
        · rw [hother_j p hp heq]
          exact hge_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
      · obtain ⟨V₁, hV₁_open, hzV₁, hV₁_eq⟩ := hbdry_j z hz
        obtain ⟨V₂, hV₂_open, hzV₂, hV₂_eq⟩ := hbdry_prev z hz
        exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hzV₁, hzV₂⟩, fun y hy => (hV₁_eq y hy.1).trans (hV₂_eq y hy.2)⟩
  obtain ⟨st_up, hup_all, hup_bdry⟩ := hup_passes 6 le_rfl
  have hdn_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseStateZF r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ p ∈ critSet, (critIdx p).1 < d → st.F p.1 < ((critIdx p).1 : ℝ) + 1 / 4) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, st.F y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st_up, fun p hp => hup_all p hp (by omega),
        fun _ _ h => (Nat.not_lt_zero _ h).elim, hup_bdry⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hlo_all, hhi_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨d, by omega⟩
      have hbar : ∀ q ∈ critSet, (critIdx q).1 < j.1 → st.F q.1 ≤ (j.1 : ℝ) - 1 / 4 := fun q hq hlt => by
        have hstep_q : ((critIdx q).1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_hi := hhi_prev q hq hlt
        linarith
      obtain ⟨st', hlt_j, hIoo_j, hother_j, hbdry_j⟩ :=
        global_downward_pass_zf hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le16 hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp => ?_, fun p hp hlt => ?_, fun z hz => ?_⟩
      · by_cases heq : critIdx p = j
        · rw [heq]; exact (hIoo_j p hp heq (by rw [← heq]; exact hlo_all p hp)).1
        · rw [hother_j p hp heq]; exact hlo_all p hp
      · by_cases heq : critIdx p = j
        · rw [heq]; exact hlt_j p hp heq
        · rw [hother_j p hp heq]
          exact hhi_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
      · obtain ⟨V₁, hV₁_open, hzV₁, hV₁_eq⟩ := hbdry_j z hz
        obtain ⟨V₂, hV₂_open, hzV₂, hV₂_eq⟩ := hbdry_prev z hz
        exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hzV₁, hzV₂⟩, fun y hy => (hV₁_eq y hy.1).trans (hV₂_eq y hy.2)⟩
  obtain ⟨st_self, hself_lo, hself_hi, hself_bdry_nhd⟩ := hdn_passes 6 le_rfl
  have hbot_not_int : ∀ x : P, cappedBottom U x ∉ CappedInterior U := fun x h => by
    have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
  have htop_not_int : ∀ u : U, cappedTop U u ∉ CappedInterior U := fun u h => by
    have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
  choose V_bot hVbot_open hVbot_mem hVbot_eq using fun x : P => hself_bdry_nhd (cappedBottom U x) (hbot_not_int x)
  choose V_top hVtop_open hVtop_mem hVtop_eq using fun u : U => hself_bdry_nhd (cappedTop U u) (htop_not_int u)
  let V₀_col : Set (CappedCylinder U) := V₀'' ∩ ⋃ x : P, V_bot x
  let V₁_col : Set (CappedCylinder U) := V₁'' ∩ ⋃ u : U, V_top u
  have hV₀col_open : IsOpen V₀_col := hV₀''_open.inter (isOpen_iUnion hVbot_open)
  have hV₁col_open : IsOpen V₁_col := hV₁''_open.inter (isOpen_iUnion hVtop_open)
  have hFself_eq_F₀_col : ∀ w ∈ V₀_col ∪ V₁_col, st_self.F w = F₀ w := by
    rintro w (⟨_, hw⟩ | ⟨_, hw⟩)
    · rcases Set.mem_iUnion.mp hw with ⟨x, hwx⟩; exact hVbot_eq x w hwx
    · rcases Set.mem_iUnion.mp hw with ⟨u, hwu⟩; exact hVtop_eq u w hwu
  have hFself_bot : ∀ x : P, st_self.F (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    rw [hVbot_eq x _ (hVbot_mem x)]; dsimp [F₀]; rw [hFm_bot x]; norm_num
  have hFself_top : ∀ u : U, st_self.F (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    rw [hVtop_eq u _ (hVtop_mem u)]; dsimp [F₀]; rw [hFm_top u]; norm_num
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) w →
      st_self.F w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4) := fun w hcw => by
    have hw_c : w ∈ critSet := by rw [← st_self.crit_eq]; exact hcw
    exact ⟨hself_lo w hw_c, hself_hi w hw_c (critIdx w).2⟩
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U), st_self.F w.1 = (j.1 : ℝ) + 1 / 2 →
      ¬ IsCriticalPt 5 (st_self.F ∘ Subtype.val) w := fun j w hw hcw => by
    have hIoo := hself_Ioo w hcw; rw [hw] at hIoo
    have hle_or_ge : (critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (critIdx w).1 := by omega
    rcases hle_or_ge with hle | hge
    · have : ((critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have : (j.1 : ℝ) + 1 ≤ ((critIdx w).1 : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  have hidx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, st_self.F (φ'.symm y).1 = st_self.F p.1 + morseQuad k' 5 y) →
        k' = (critIdx p).1 := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
    have hp_c : p ∈ critSet := by rw [← st_self.crit_eq]; exact hp
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index st_self.g_sm st_self.g_morse p hp
    obtain ⟨φ₀, hp0, hφ0p, hφ0_sm, hφ0s_sm, hquad0⟩ := st_self.chart_ex p hp_c
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (critIdx p).1 (Nat.le_of_lt_succ (critIdx p).2) φ₀ hp0 hφ0p
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | st_self.F w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ st_self.F w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ st_self.F w ∧ st_self.F w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k; fin_cases k
    · exact isClosed_le st_self.F_cont continuous_const
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact isClosed_le continuous_const st_self.F_cont
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : st_self.F w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : st_self.F w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : st_self.F w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : st_self.F w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : st_self.F w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  let midEmb : {w : CappedInterior U // st_self.F w.1 = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = st_self.F ⁻¹' {5 / 2} := by
    ext z; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, midEmb]
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact hw
    · intro hz
      have hint : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
        · linarith [hFself_bot x]
        · linarith [hFself_top u]
      exact ⟨⟨⟨z, hint⟩, hz⟩, rfl⟩
  have hmid_closedEmb : Topology.IsClosedEmbedding midEmb := by
    refine ⟨⟨Topology.IsInducing.subtypeVal'.comp Topology.IsInducing.subtypeVal',
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]; exact isClosed_singleton.preimage st_self.F_cont
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : st_self.F z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  obtain ⟨htrap_Icc, htrap_Iic⟩ :=
    wall_trapping_3slab_of_alternatingSigns hr_int hslab_mono hδ_pos st_self.X_walls
  let S : WallTrappedSelfIndexedStructure hU D eU δ := {
    Wctrl := Wctrl
    r_sm := r_sm
    slabCut := slabCut
    δ_wall := δ_wall
    F_self := st_self.F
    X_self := st_self.X
    critIdx := critIdx
    layer := layer
    r_sm_continuous := hr_cont
    r_sm_smooth_int := hr_int
    r_sm_close := hr_close
    r_sm_proper := hr_prop
    slabCut_strictMono := hslab_mono
    slabCut_Ioo := hslab_Ioo
    slabCut_step := hslab_step
    slab_compact := fun k => isCompact_slab_of_tendsto_atTop hr_cont hr_prop (slabCut k) (slabCut (k + 1))
    sublevel_compact := fun k => isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)
    δ_wall_bounds := hδ_bd
    F_self_continuous := st_self.F_cont
    F_self_bot := hFself_bot
    F_self_top := hFself_top
    F_self_int_bounds := st_self.F_int_bounds
    F_self_smooth_int := st_self.g_sm
    F_self_isMorse := st_self.g_morse
    crit_in_sublevel_finite := fun k =>
      (hcrit_fin k).subset fun w ⟨h1, h2⟩ => ⟨(Set.ext_iff.mp st_self.crit_eq w).mp h1, h2⟩
    crit_no_wall := fun w hcw => hcrit_no_wall w ((Set.ext_iff.mp st_self.crit_eq w).mp hcw)
    critIdx_unique := hidx_uniq
    self_indexed := hself_Ioo
    regular_five_levels := hreg_five
    isClosed_layer := hlayer_closed
    cover_layers := hlayer_cover
    isClosedEmbedding_midEmb := hmid_closedEmb
    mid_in_interface := hmid_iface
    X_self_nn := st_self.X_nn
    X_self_pos := st_self.X_pos
    X_self_walls := st_self.X_walls
    X_self_trapping_Icc := htrap_Icc
    X_self_trapping_Iic := htrap_Iic }
  let C_col : CappedBoundaryCollarData5D S := {
    V₀ := V₀_col
    V₁ := V₁_col
    β := β
    hV₀_open := hV₀col_open
    hV₁_open := hV₁col_open
    hV₀₁_disj := hV₀₁''_disj.mono Set.inter_subset_left Set.inter_subset_left
    hM₀_V₀ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨hM₀_V₀'' ⟨x, rfl⟩, Set.mem_iUnion.mpr ⟨x, hVbot_mem x⟩⟩
    hM₁_V₁ := by
      rintro _ ⟨u, rfl⟩
      exact ⟨hM₁_V₁'' ⟨u, rfl⟩, Set.mem_iUnion.mpr ⟨u, hVtop_mem u⟩⟩
    hV₁_sub := Set.inter_subset_left.trans hV₁''_sub
    hβ_sm := hβ_cd
    hβ_bound := hβ_bound
    hF_collar := fun w hw => by
      change st_self.F w = _
      rw [hFself_eq_F₀_col w hw]
      dsimp only [F₀]
      rw [hFm_collar w (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left hw)]
    hr_bot_indep := fun w hw => hr_indep_bot w hw.1
    hr_top_indep := fun w hw hwU => hr_indep_top w hw.1 hwU
    hr_bot_sm := hr_bot_sm
    hr_top_sm := hr_top_sm }
  exact ⟨S, C_col, rfl, hCF₀, hCF_odd, hCF_even⟩

/-- **Part 2B — Global `morseGrad2` Adaptation (`exists_morseGrad2_adapted_structure_5d`)**:
Replaces `S.X_self` with `2 • X_glob` from `exists_global_adapted_morse_vf_5d S`, preserving
`Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `F_self`, `critIdx`, and `CappedBoundaryCollarData5D`, while
making `chartVec (φ_p p) X_self.toFun y = morseGrad2 (S.critIdx p.1).1 y` on `closedBall 0 (R_p p / 2)`
around EVERY critical point `p`! -/
theorem exists_morseGrad2_adapted_structure_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S) :
    let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (φ_p : {p : CappedInterior U // IsCriticalPt 5 g p} →
        OpenPartialHomeomorph (CappedInterior U) Euc5)
      (R_p : {p : CappedInterior U // IsCriticalPt 5 g p} → ℝ),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧
      S'.δ_wall = S.δ_wall ∧ S'.F_self = S.F_self ∧ S'.critIdx = S.critIdx ∧
      (∀ p, p.1 ∈ (φ_p p).source) ∧
      (∀ p, φ_p p p.1 = 0) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p) (φ_p p).source) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p).symm (φ_p p).target) ∧
      (∀ p, ∀ y ∈ (φ_p p).target, g ((φ_p p).symm y) = g p.1 + morseQuad (S.critIdx p.1).1 5 y) ∧
      (∀ p, 0 < R_p p) ∧
      (∀ p, Metric.closedBall (0 : Euc5) (R_p p) ⊆ (φ_p p).target) ∧
      Pairwise (fun p₁ p₂ => Disjoint ((φ_p p₁).symm '' Metric.closedBall (0 : Euc5) (R_p p₁))
        ((φ_p p₂).symm '' Metric.closedBall (0 : Euc5) (R_p p₂))) ∧
      (∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p p / 2),
        chartVec (φ_p p) S'.X_self.toFun y = morseGrad2 (S.critIdx p.1).1 y) := by
  classical
  intro g
  obtain ⟨X_glob, φ_p, R_p, hX_nn, hX_pos, hX_walls, hsrc, hzero, hφ_sm, hφs_sm, hquad,
    hR_pos, hcb, hdisj, hmorse⟩ := exists_global_adapted_morse_vf_5d S
  let X₂ : SmoothVectorField 5 (CappedInterior U) := X_glob.smul (fun _ => (2 : ℝ)) contMDiff_const
  have hX₂_lie : ∀ (h : CappedInterior U → ℝ) (w : CappedInterior U),
      X₂.lieDeriv h w = 2 * X_glob.lieDeriv h w := fun h w => by
    dsimp only [X₂]; rw [SmoothVectorField.lieDeriv_smul]
  have hX₂_nn : ∀ w, 0 ≤ X₂.lieDeriv g w := fun w => by
    rw [hX₂_lie g w]; linarith [hX_nn w]
  have hX₂_pos : ∀ w, 0 < X₂.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := fun w => by
    rw [hX₂_lie g w, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]; exact hX_pos w
  have hX₂_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X₂ := by
    refine ⟨fun k w hw => ?_, fun k w hw => ?_⟩
    · change 0 < X₂.lieDeriv (S.r_sm ∘ Subtype.val) w
      have h1 : 0 < X_glob.lieDeriv (S.r_sm ∘ Subtype.val) w := hX_walls.1 k w hw
      rw [hX₂_lie]; linarith
    · change X₂.lieDeriv (S.r_sm ∘ Subtype.val) w < 0
      have h2 : X_glob.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := hX_walls.2 k w hw
      rw [hX₂_lie]; linarith
  obtain ⟨htrap_Icc, htrap_Iic⟩ :=
    wall_trapping_3slab_of_alternatingSigns S.r_sm_smooth_int S.slabCut_strictMono
      (fun k => (S.δ_wall_bounds k).1) hX₂_walls
  let S' : WallTrappedSelfIndexedStructure hU D eU δ := {
    S with
    X_self := X₂
    X_self_nn := hX₂_nn
    X_self_pos := hX₂_pos
    X_self_walls := hX₂_walls
    X_self_trapping_Icc := htrap_Icc
    X_self_trapping_Iic := htrap_Iic }
  let C_col' : CappedBoundaryCollarData5D S' := {
    V₀ := C_col.V₀
    V₁ := C_col.V₁
    β := C_col.β
    hV₀_open := C_col.hV₀_open
    hV₁_open := C_col.hV₁_open
    hV₀₁_disj := C_col.hV₀₁_disj
    hM₀_V₀ := C_col.hM₀_V₀
    hM₁_V₁ := C_col.hM₁_V₁
    hV₁_sub := C_col.hV₁_sub
    hβ_sm := C_col.hβ_sm
    hβ_bound := C_col.hβ_bound
    hF_collar := C_col.hF_collar
    hr_bot_indep := C_col.hr_bot_indep
    hr_top_indep := C_col.hr_top_indep
    hr_bot_sm := C_col.hr_bot_sm
    hr_top_sm := C_col.hr_top_sm }
  refine ⟨S', C_col', φ_p, R_p, rfl, rfl, rfl, rfl, rfl, rfl,
    hsrc, hzero, hφ_sm, hφs_sm, hquad, hR_pos, hcb, hdisj, fun p y hy => ?_⟩
  change chartVec (φ_p p) X₂.toFun y = morseGrad2 (S.critIdx p.1).1 y
  unfold chartVec morseGrad2
  change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ_p p) ((φ_p p).symm y)
      ((2 : ℝ) • X_glob.toFun ((φ_p p).symm y)) =
    (2 : ℝ) • morseGradVec (S.critIdx p.1).1 5 y
  rw [map_smul]
  exact congrArg ((2 : ℝ) • ·) (hmorse p y hy)

end Part2CapFreeSelfIndexedStructure

#print axioms exists_capFree_collar_walls_5d
#print axioms exists_capFree_wallTrapped_gradient_5d
#print axioms exists_capFree_wallTrapped_selfIndexed_with_collar_5d
#print axioms exists_morseGrad2_adapted_structure_5d

end Poincare4DModern.Outer
