import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeCounterSourceGradient5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroFiveClosure5D
import Batteries.Tactic.OpenPrivate

/-! Build the strict-wall, locally distinct self-indexed initial Morse
structure for any prescribed regular radial function and cut sequence. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private WallTrappedMorseStateZF WallTrappedMorseStateZF.mk
  WallTrappedMorseStateZF.F WallTrappedMorseStateZF.X WallTrappedMorseStateZF.crit_eq
  WallTrappedMorseStateZF.F_cont WallTrappedMorseStateZF.F_int_bounds
  WallTrappedMorseStateZF.g_sm WallTrappedMorseStateZF.g_morse WallTrappedMorseStateZF.chart_ex
  WallTrappedMorseStateZF.inj_B5 WallTrappedMorseStateZF.X_nn WallTrappedMorseStateZF.X_pos WallTrappedMorseStateZF.X_walls
  global_downward_pass_zf global_upward_pass_zf
  isCriticalPt_and_isMorse_affine_zf
  from Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Self-indexing with prescribed radial function and cuts; critical heights
remain distinct in every five-slab block. -/
theorem exists_w2_trade_distinct_wallTrapped_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧ S.r_sm = r_sm ∧ S.slabCut = slabCut ∧
      W2LocalDistinctCriticalHeights5D S := by
  classical
  intro _ hr_cyl hr_int' hr_close' hr_prop' hf_cyl hf_int
    hV₀'_open hV₁'_open hV₀₁'_disj hM₀_V₀' hM₁_V₁' hV₁'_O₁
    hf_bot hf_top hf_collar hf_bounds hr_indep_bot' hr_indep_top'
    hslab_mono' hslab_Ioo' hslab_step' hreg_int hreg_bot hreg_top
  obtain ⟨F_morse, V₀'', V₁'', β, X_trap, δ_wall,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hFm_cont, hFm_int, hV₀''_open, hV₁''_open, hV₀₁''_disj, hM₀_V₀'', hM₁_V₁'', hV₁''_sub,
    hβ_cd, hβ_bound, hFm_collar, hr_indep_bot, hr_indep_top, hr_bot_sm, hr_top_sm,
    hFm_bot, hFm_top, hFm_bounds, hFm_morse, hFm_inj, hFm_crit_fin,
    hδ_bd, hcrit_no_wall₀, hXtrap_nn, hXtrap_pos, hXtrap_walls⟩ :=
    exists_w2_trade_wallTrapped_gradient_of_radial_5d hU D eU Wctrl r_sm slabCut f V₀' V₁'
      hr_cyl hr_int' hr_close' hr_prop' hf_cyl hf_int hV₀'_open hV₁'_open hV₀₁'_disj
      hM₀_V₀' hM₁_V₁' hV₁'_O₁ hf_bot hf_top hf_collar hf_bounds hr_indep_bot' hr_indep_top'
      hslab_mono' hslab_Ioo' hslab_step' hreg_int hreg_bot hreg_top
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
  let st₀ : WallTrappedMorseStateZF r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx :=
    WallTrappedMorseStateZF.mk F₀ X_trap hF₀_cont
      (fun x => Or.inl (by dsimp [F₀]; rw [hFm_bot x]; norm_num))
      (fun u => Or.inr (by dsimp [F₀]; rw [hFm_top u]; norm_num))
      (fun w => ⟨by dsimp [F₀]; linarith [(hFm_bounds w).1], by dsimp [F₀]; linarith [(hFm_bounds w).2]⟩)
      hF₀_int_sm hF₀_morse rfl
      (fun p hp => (hcritIdx_spec p hp).1)
      (fun _ p hp q hq hEq => hFm_inj ((hcrit_iff₀ p).mp hp.1) ((hcrit_iff₀ q).mp hq.1)
        (by change 6 * F_morse p.1 - 1 / 2 = 6 * F_morse q.1 - 1 / 2 at hEq; change F_morse p.1 = F_morse q.1; linarith))
      (fun w => by rw [hXtrap_lie₀ w]; linarith [hXtrap_nn w])
      (fun w => by
        rw [hXtrap_lie₀ w, hcrit_iff₀ w]
        constructor
        · intro h; exact (hXtrap_pos w).mp (by linarith)
        · intro h; linarith [(hXtrap_pos w).mpr h])
      hXtrap_walls
  have hup_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseStateZF r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, 6 - d ≤ (critIdx p).1 → ((critIdx p).1 : ℝ) - 1 / 4 < (WallTrappedMorseStateZF.F st) p.1) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, (WallTrappedMorseStateZF.F st) y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st₀, fun p _ h => by have := (critIdx p).2; omega,
        fun z _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hge_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨6 - (d + 1), by omega⟩
      have hbar : ∀ q ∈ critSet, j.1 < (critIdx q).1 → (j.1 : ℝ) + 1 / 4 ≤ (WallTrappedMorseStateZF.F st) q.1 := fun q hq hlt => by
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
        (∀ p ∈ critSet, ((critIdx p).1 : ℝ) - 1 / 4 < (WallTrappedMorseStateZF.F st) p.1) ∧
        (∀ p ∈ critSet, (critIdx p).1 < d → (WallTrappedMorseStateZF.F st) p.1 < ((critIdx p).1 : ℝ) + 1 / 4) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U →
          ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, (WallTrappedMorseStateZF.F st) y = F₀ y) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st_up, fun p hp => hup_all p hp (by omega),
        fun _ _ h => (Nat.not_lt_zero _ h).elim, hup_bdry⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hlo_all, hhi_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨d, by omega⟩
      have hbar : ∀ q ∈ critSet, (critIdx q).1 < j.1 → (WallTrappedMorseStateZF.F st) q.1 ≤ (j.1 : ℝ) - 1 / 4 := fun q hq hlt => by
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
  have hFself_eq_F₀_col : ∀ w ∈ V₀_col ∪ V₁_col, (WallTrappedMorseStateZF.F st_self) w = F₀ w := by
    rintro w (⟨_, hw⟩ | ⟨_, hw⟩)
    · rcases Set.mem_iUnion.mp hw with ⟨x, hwx⟩; exact hVbot_eq x w hwx
    · rcases Set.mem_iUnion.mp hw with ⟨u, hwu⟩; exact hVtop_eq u w hwu
  have hFself_bot : ∀ x : P, (WallTrappedMorseStateZF.F st_self) (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    rw [hVbot_eq x _ (hVbot_mem x)]; dsimp [F₀]; rw [hFm_bot x]; norm_num
  have hFself_top : ∀ u : U, (WallTrappedMorseStateZF.F st_self) (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    rw [hVtop_eq u _ (hVtop_mem u)]; dsimp [F₀]; rw [hFm_top u]; norm_num
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 ((WallTrappedMorseStateZF.F st_self) ∘ Subtype.val) w →
      (WallTrappedMorseStateZF.F st_self) w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4) := fun w hcw => by
    have hw_c : w ∈ critSet := by rw [← (WallTrappedMorseStateZF.crit_eq st_self)]; exact hcw
    exact ⟨hself_lo w hw_c, hself_hi w hw_c (critIdx w).2⟩
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U), (WallTrappedMorseStateZF.F st_self) w.1 = (j.1 : ℝ) + 1 / 2 →
      ¬ IsCriticalPt 5 ((WallTrappedMorseStateZF.F st_self) ∘ Subtype.val) w := fun j w hw hcw => by
    have hIoo := hself_Ioo w hcw; rw [hw] at hIoo
    have hle_or_ge : (critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (critIdx w).1 := by omega
    rcases hle_or_ge with hle | hge
    · have : ((critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have : (j.1 : ℝ) + 1 ≤ ((critIdx w).1 : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  have hidx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 ((WallTrappedMorseStateZF.F st_self) ∘ Subtype.val) p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, (WallTrappedMorseStateZF.F st_self) (φ'.symm y).1 = (WallTrappedMorseStateZF.F st_self) p.1 + morseQuad k' 5 y) →
        k' = (critIdx p).1 := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
    have hp_c : p ∈ critSet := by rw [← (WallTrappedMorseStateZF.crit_eq st_self)]; exact hp
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index (WallTrappedMorseStateZF.g_sm st_self) (WallTrappedMorseStateZF.g_morse st_self) p hp
    obtain ⟨φ₀, hp0, hφ0p, hφ0_sm, hφ0s_sm, hquad0⟩ := (WallTrappedMorseStateZF.chart_ex st_self) p hp_c
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (critIdx p).1 (Nat.le_of_lt_succ (critIdx p).2) φ₀ hp0 hφ0p
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | (WallTrappedMorseStateZF.F st_self) w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ (WallTrappedMorseStateZF.F st_self) w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ (WallTrappedMorseStateZF.F st_self) w ∧ (WallTrappedMorseStateZF.F st_self) w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k; fin_cases k
    · exact isClosed_le (WallTrappedMorseStateZF.F_cont st_self) continuous_const
    · exact (isClosed_le continuous_const (WallTrappedMorseStateZF.F_cont st_self)).inter (isClosed_le (WallTrappedMorseStateZF.F_cont st_self) continuous_const)
    · exact (isClosed_le continuous_const (WallTrappedMorseStateZF.F_cont st_self)).inter (isClosed_le (WallTrappedMorseStateZF.F_cont st_self) continuous_const)
    · exact (isClosed_le continuous_const (WallTrappedMorseStateZF.F_cont st_self)).inter (isClosed_le (WallTrappedMorseStateZF.F_cont st_self) continuous_const)
    · exact (isClosed_le continuous_const (WallTrappedMorseStateZF.F_cont st_self)).inter (isClosed_le (WallTrappedMorseStateZF.F_cont st_self) continuous_const)
    · exact isClosed_le continuous_const (WallTrappedMorseStateZF.F_cont st_self)
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : (WallTrappedMorseStateZF.F st_self) w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : (WallTrappedMorseStateZF.F st_self) w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : (WallTrappedMorseStateZF.F st_self) w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : (WallTrappedMorseStateZF.F st_self) w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : (WallTrappedMorseStateZF.F st_self) w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  let midEmb : {w : CappedInterior U // (WallTrappedMorseStateZF.F st_self) w.1 = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = (WallTrappedMorseStateZF.F st_self) ⁻¹' {5 / 2} := by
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
    refine ⟨⟨Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal,
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]; exact isClosed_singleton.preimage (WallTrappedMorseStateZF.F_cont st_self)
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : (WallTrappedMorseStateZF.F st_self) z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  obtain ⟨htrap_Icc, htrap_Iic⟩ :=
    wall_trapping_3slab_of_alternatingSigns hr_int hslab_mono hδ_pos (WallTrappedMorseStateZF.X_walls st_self)
  let S : WallTrappedSelfIndexedStructure hU D eU δ := {
    Wctrl := Wctrl
    r_sm := r_sm
    slabCut := slabCut
    δ_wall := δ_wall
    F_self := (WallTrappedMorseStateZF.F st_self)
    X_self := (WallTrappedMorseStateZF.X st_self)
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
    F_self_continuous := (WallTrappedMorseStateZF.F_cont st_self)
    F_self_bot := hFself_bot
    F_self_top := hFself_top
    F_self_int_bounds := (WallTrappedMorseStateZF.F_int_bounds st_self)
    F_self_smooth_int := (WallTrappedMorseStateZF.g_sm st_self)
    F_self_isMorse := (WallTrappedMorseStateZF.g_morse st_self)
    crit_in_sublevel_finite := fun k =>
      (hcrit_fin k).subset fun w ⟨h1, h2⟩ => ⟨(Set.ext_iff.mp (WallTrappedMorseStateZF.crit_eq st_self) w).mp h1, h2⟩
    crit_no_wall := fun w hcw => hcrit_no_wall w ((Set.ext_iff.mp (WallTrappedMorseStateZF.crit_eq st_self) w).mp hcw)
    critIdx_unique := hidx_uniq
    self_indexed := hself_Ioo
    regular_five_levels := hreg_five
    isClosed_layer := hlayer_closed
    cover_layers := hlayer_cover
    isClosedEmbedding_midEmb := hmid_closedEmb
    mid_in_interface := hmid_iface
    X_self_nn := (WallTrappedMorseStateZF.X_nn st_self)
    X_self_pos := (WallTrappedMorseStateZF.X_pos st_self)
    X_self_walls := (WallTrappedMorseStateZF.X_walls st_self)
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
      change (WallTrappedMorseStateZF.F st_self) w = _
      rw [hFself_eq_F₀_col w hw]
      dsimp only [F₀]
      rw [hFm_collar w (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left hw)]
    hr_bot_indep := fun w hw => hr_indep_bot w hw.1
    hr_top_indep := fun w hw hwU => hr_indep_top w hw.1 hwU
    hr_bot_sm := hr_bot_sm
    hr_top_sm := hr_top_sm }
  refine ⟨S, C_col, rfl, rfl, rfl, ?_⟩
  change ∀ k, Set.InjOn ((WallTrappedMorseStateZF.F st_self) ∘ Subtype.val)
    ({w | IsCriticalPt 5 ((WallTrappedMorseStateZF.F st_self) ∘ Subtype.val) w} ∩ slabB5 r_sm slabCut k)
  rw [(WallTrappedMorseStateZF.crit_eq st_self)]
  exact (WallTrappedMorseStateZF.inj_B5 st_self)

/-- The prescribed regular radial function and cuts can be retained through
actual zero/five elimination, provided their chambers satisfy cap-free grounding. -/
theorem exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ((∀ w : CappedCylinder U, r_sm w ≤ slabCut 0 →
      (connectedComponentIn {z : CappedCylinder U | r_sm z ≤ slabCut 0} w ∩
        Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k + 1) ≤ r_sm w →
        r_sm w ≤ slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U |
          slabCut (2 * k + 1) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k) ≤ r_sm w →
        r_sm w ≤ slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U |
          slabCut (2 * k) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty)) →
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧ S.r_sm = r_sm ∧ S.slabCut = slabCut ∧
      W2No05 S.toBoundedSpread ∧ W2CapFreeSlabs5D S ∧ W2LocalDistinctCriticalHeights5D S := by
  classical
  intro _ hr_cyl hr_int hr_close hr_prop hf_cyl hf_int
    hV₀'_open hV₁'_open hV₀₁'_disj hM₀_V₀' hM₁_V₁' hV₁'_O₁
    hf_bot hf_top hf_collar hf_bounds hr_indep_bot hr_indep_top
    hslab_mono hslab_Ioo hslab_step hreg_int hreg_bot hreg_top hCF
  obtain ⟨S,C,hW,hr,hcut,hd⟩ :=
    exists_w2_trade_distinct_wallTrapped_of_radial_5d hU D eU Wctrl r_sm slabCut f V₀' V₁'
      hr_cyl hr_int hr_close hr_prop hf_cyl hf_int hV₀'_open hV₁'_open hV₀₁'_disj
      hM₀_V₀' hM₁_V₁' hV₁'_O₁ hf_bot hf_top hf_collar hf_bounds hr_indep_bot hr_indep_top
      hslab_mono hslab_Ioo hslab_step hreg_int hreg_bot hreg_top
  have hcap : W2CapFreeSlabs5D S := by
    unfold W2CapFreeSlabs5D
    rw [hr,hcut]
    exact hCF
  obtain ⟨T,C',hW',hr',hcut',_,_,hd',hNo⟩ :=
    w2_eliminate_all_zero_five_wallTrapped S C hd hcap hδ
  have hcap' : W2CapFreeSlabs5D T := by
    unfold W2CapFreeSlabs5D
    rw [hr',hcut']
    exact hcap
  exact ⟨T,C',hW'.trans hW,hr'.trans hr,hcut'.trans hcut,hNo,hcap',hd'⟩

#print axioms exists_w2_trade_distinct_wallTrapped_of_radial_5d
#print axioms exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d
end Poincare4DModern.Outer
