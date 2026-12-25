import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_A5_MultiCoreSwap5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A5 Module 2: Moving Any Single Saddle Critical Point (`1 ≤ k ≤ 4`) to Exact Height `k`

Using `exists_wall_trapped_multi_sameHeight_tube_A5` (Module 1), this file moves ANY single
critical point `p` of index `k ∈ {1, 2, 3, 4}` in a `WallTrappedSelfIndexedStructure` directly
to exact height `(k : ℝ)`, WITHOUT requiring `W2LocalDistinctCriticalHeights5D` or
`W2CapFreeSlabs5D`, with compact supports `Kf, Kx ⊆ slabO5 m`, leaving every other critical value
and the critical set unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private
  neg_vf_lieDeriv_neg_5d revEuc5 morseQuad_revEuc5
  restrict_morse_chart_of_eventuallyEq_add_wt isCriticalPt_and_isMorse_affine_5d
  exists_gap_around_Icc_wt
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Global wall-trapped Morse state without any distinct-critical-values assumption. -/
private structure WallTrappedStateNoInj_A5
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
  X_nn : ∀ w, 0 ≤ X.lieDeriv (F ∘ Subtype.val) w
  X_pos : ∀ w, 0 < X.lieDeriv (F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (F ∘ Subtype.val) w
  X_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X

/-- Dualizing `WallTrappedStateNoInj_A5`: sends `(F, X, s, critIdx)` to `(-F, X.neg, !s, 5 - critIdx)`. -/
private def WallTrappedStateNoInj_A5.neg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx) :
    WallTrappedStateNoInj_A5 r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩) := by
  have hneg_eq : (fun z : CappedCylinder U => -st.F z) ∘ Subtype.val =
      fun w : CappedInterior U => (-1 : ℝ) * (st.F ∘ Subtype.val) w + 0 := by
    funext w; simp
  have haff := isCriticalPt_and_isMorse_affine_5d st.g_sm (a := -1) (b := 0) (by norm_num)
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
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ.transHomeomorph revEuc5.toHomeomorph
      refine ⟨φ', hp_src, by change revEuc5 (φ p) = 0; rw [hφp, map_zero],
        revEuc5.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hφ_sm,
        hφs_sm.comp (revEuc5.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),
        fun y hy => ?_⟩
      change -st.F (φ.symm (revEuc5.symm y)).1 = -st.F p.1 + morseQuad (5 - (critIdx p).1) 5 y
      have hq := hquad (revEuc5.symm y) hy
      have hr := morseQuad_revEuc5 (Nat.le_of_lt_succ (critIdx p).2) (revEuc5.symm y)
      rw [revEuc5.apply_symm_apply y] at hr
      linarith
    X_nn := fun w => by
      have hlie := neg_vf_lieDeriv_neg_5d st.X st.g_sm w
      change 0 ≤ st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w
      rw [hlie]; exact st.X_nn w
    X_pos := fun w => by
      have hlie := neg_vf_lieDeriv_neg_5d st.X st.g_sm w
      rw [hcrit_iff w]
      change 0 < st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w ↔ _
      rw [hlie]; exact st.X_pos w
    X_walls := st.X_walls.neg }

/-- Reversing `WallTrappedStateNoInj_A5.neg` back to the exact original parameters. -/
private def WallTrappedStateNoInj_A5.unneg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩)) :
    WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx := by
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
    X_nn := st2.X_nn
    X_pos := st2.X_pos
    X_walls := by simpa [hs] using st2.X_walls }

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Wall-trapped Milnor height-shift step onto ANY `c_new ∈ Ioo a₀ b₀` without distinctness! -/
private lemma milnor_wall_trapped_shift_step_noInj_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    {p_i : CappedInterior U}
    {a₀ b₀ c_new : ℝ} (ha₀_bot : A_bot < a₀) (hb₀_top : b₀ < B_top)
    (hgp_Ioo : st.F p_i.1 ∈ Set.Ioo a₀ b₀) (hc_Ioo : c_new ∈ Set.Ioo a₀ b₀)
    {X_new : SmoothVectorField 5 (CappedInterior U)}
    (hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv (st.F ∘ Subtype.val) w)
    (hXnew_pos : ∀ w, 0 < X_new.lieDeriv (st.F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (st.F ∘ Subtype.val) w)
    (hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new)
    {T_r : Set (CappedInterior U)} {ρ : CappedInterior U → ℝ}
    (hTr_cpt : IsCompact T_r)
    (hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r)
    (hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ_Icc : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    (hρ_van : ∀ w ∉ T_r, ρ w = 0)
    (hρ_one : ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ))
    (hρ_inv : ∀ w ∈ T_r, st.F w.1 ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) :
    ∃ st' : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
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
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1
      change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F' (cappedBottom U x) = st.F (cappedBottom U x) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_bot x
  have hF'_top : ∀ u : U, F' (cappedTop U u) ≤ A_bot ∨ B_top ≤ F' (cappedTop U u) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2
      change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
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
        restrict_morse_chart_of_eventuallyEq_add_wt (g := g) (g' := g') hp_src hφp hφ_sm hφs_sm hquad hg'_ev_pi
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
    · obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_wt (g := g) (g' := g') (c := 0) hp_src hφp hφ_sm hφs_sm hquad
          (by filter_upwards [hg'_ev_out p (hother_Tr p hp hpi)] with z hz; linarith)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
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

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private lemma mem_openWallWindow_of_closed_no_wall_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δ_wall j) {lo : Option ℕ} {hi : ℕ} {w : CappedInterior U}
    (hwB : w ∈ closedWallWindow r_sm slabCut lo hi)
    (hnw : ∀ j : ℕ, δ_wall j < |r_sm w.1 - slabCut j|) :
    w ∈ openWallWindow r_sm slabCut lo hi := by
  cases lo with
  | none =>
    have hle : r_sm w.1 ≤ slabCut hi := hwB
    have hne : r_sm w.1 ≠ slabCut hi := fun h => by
      have := hnw hi; rw [h, sub_self, abs_zero] at this; linarith [hδ_pos hi]
    exact lt_of_le_of_ne hle hne
  | some j =>
    have hle : slabCut j ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut hi := hwB
    have hne1 : r_sm w.1 ≠ slabCut j := fun h => by
      have := hnw j; rw [h, sub_self, abs_zero] at this; linarith [hδ_pos j]
    have hne2 : r_sm w.1 ≠ slabCut hi := fun h => by
      have := hnw hi; rw [h, sub_self, abs_zero] at this; linarith [hδ_pos hi]
    exact ⟨lt_of_le_of_ne hle.1 hne1.symm, lt_of_le_of_ne hle.2 hne2⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Single downward step helper: given a level `c < st0.F p_i.1` with NO critical points in
`slabB5 m` strictly between `c` and `st0.F p_i.1` and every critical point in `slabB5 m` at height
`c` having the SAME index as `p_i` (`1 ≤ k ≤ 4`), constructs the compact tube `(X_new, K_x, T_r, ρ)`
and open interval `(a₀, b₀)` containing `[c, st0.F p_i.1]` with `lb < a₀ < c`! -/
private lemma exists_wall_trapped_step_tube_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ j : ℕ, slabCut j + 1 / 4 ≤ slabCut (j + 1))
    (hδ_pos : ∀ j : ℕ, 0 < δ_wall j) (hδ_le : ∀ j : ℕ, δ_wall j ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ j : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut j}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st0 : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    (hki_lo : 1 ≤ (critIdx p_i).1) (hki_hi : (critIdx p_i).1 ≤ 4)
    {lb c : ℝ} (hlb_bot : A_bot < lb) (hlb_c : lb < c) (hc_lt : c < st0.F p_i.1)
    (hno_between : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, ¬ (c < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1))
    (hidx_at_c : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, st0.F q.1 = c → (critIdx q).1 = (critIdx p_i).1) :
    ∃ (a₀ b₀ : ℝ) (X_new : SmoothVectorField 5 (CappedInterior U))
      (K_x T_r : Set (CappedInterior U)) (ρ : CappedInterior U → ℝ),
      lb < a₀ ∧ a₀ < c ∧ st0.F p_i.1 < b₀ ∧ b₀ < B_top ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ w ∉ K_x, X_new.toFun w = st0.X.toFun w) ∧
      (∀ w, 0 ≤ X_new.lieDeriv (st0.F ∘ Subtype.val) w) ∧
      (∀ w, 0 < X_new.lieDeriv (st0.F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (st0.F ∘ Subtype.val) w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      IsCompact T_r ∧ T_r ⊆ slabO5 r_sm slabCut m ∧
      (∀ q ∈ critSet, q ≠ p_i → q ∉ T_r) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_r, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ w ∈ T_r, st0.F w.1 ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) := by
  classical
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_below : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F q.1 < c)
  have ha₀_ex : ∃ a₀ : ℝ, lb < a₀ ∧ a₀ < c ∧ ∀ q ∈ S_below, st0.F q.1 < a₀ := by
    by_cases hne : S_below.Nonempty
    · obtain ⟨q₀, hq₀, hmax⟩ := S_below.exists_max_image (fun q => st0.F q.1) hne
      have hlt : st0.F q₀.1 < c := (Finset.mem_filter.mp hq₀).2
      let m_lo : ℝ := max lb (st0.F q₀.1)
      have hmlo_lt : m_lo < c := max_lt hlb_c hlt
      refine ⟨(m_lo + c) / 2, by linarith [le_max_left lb (st0.F q₀.1)], by linarith, fun q hq => ?_⟩
      linarith [hmax q hq, le_max_right lb (st0.F q₀.1)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(lb + c) / 2, by linarith, by linarith,
        fun q hq => by rw [hne] at hq; exact (Finset.notMem_empty q hq).elim⟩
  obtain ⟨a₀, ha₀_lb, ha₀_c, ha₀_below⟩ := ha₀_ex
  let S_above : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F p_i.1 < st0.F q.1)
  have hb₀_ex : ∃ b₀ : ℝ, st0.F p_i.1 < b₀ ∧ b₀ < B_top ∧ ∀ q ∈ S_above, b₀ < st0.F q.1 := by
    by_cases hne : S_above.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := S_above.exists_min_image (fun q => st0.F q.1) hne
      have hgt : st0.F p_i.1 < st0.F q₀.1 := (Finset.mem_filter.mp hq₀).2
      refine ⟨(st0.F p_i.1 + st0.F q₀.1) / 2, by linarith, by linarith [(st0.F_int_bounds q₀).2], fun q hq => ?_⟩
      linarith [hmin q hq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(st0.F p_i.1 + B_top) / 2, by linarith [(st0.F_int_bounds p_i).2], by linarith [(st0.F_int_bounds p_i).2],
        fun q hq => by rw [hne] at hq; exact (Finset.notMem_empty q hq).elim⟩
  obtain ⟨b₀, hb₀_gt, hb₀_top, hb₀_above⟩ := hb₀_ex
  let others_vals : Finset ℝ :=
    (S_B5.filter (fun q => st0.F q.1 ≠ c ∧ st0.F q.1 ≠ st0.F p_i.1)).image (fun q => st0.F q.1)
  have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
    intro x hx hIcc
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    have hq_SB5 : q ∈ S_B5 := (Finset.mem_filter.mp hq).1
    have hq_nec : st0.F q.1 ≠ c := (Finset.mem_filter.mp hq).2.1
    have hq_nep : st0.F q.1 ≠ st0.F p_i.1 := (Finset.mem_filter.mp hq).2.2
    rcases lt_or_gt_of_ne hq_nec with hlt | hgt
    · linarith [ha₀_below q (Finset.mem_filter.mpr ⟨hq_SB5, hlt⟩), hIcc.1]
    · rcases lt_or_gt_of_ne hq_nep with hltp | hgtp
      · exact hno_between q ((hmem_SB5 q).mp hq_SB5) ⟨hgt, hltp⟩
      · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgtp⟩), hIcc.2]
  obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
    exists_gap_around_Icc_wt (lt_trans hlb_bot ha₀_lb) (by linarith) hb₀_top others_vals hdisj_other
  let S_at_c : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F q.1 = c)
  obtain ⟨r, ⟨eqQ⟩⟩ : ∃ r : ℕ, Nonempty (Fin r ≃ {q : CappedInterior U // q ∈ S_at_c}) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  let Q : Fin r → CappedInterior U := fun i => (eqQ i).1
  have hQ_inj : Function.Injective Q := fun i j hEq => eqQ.injective (Subtype.ext hEq)
  have hQ_mem : ∀ i : Fin r, Q i ∈ critSet ∧ Q i ∈ slabB5 r_sm slabCut m ∧ st0.F (Q i).1 = c := fun i => by
    have h1 := Finset.mem_filter.mp (eqQ i).2
    have h2 := (hmem_SB5 (Q i)).mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have hQ_O5 : ∀ i : Fin r, Q i ∈ slabO5 r_sm slabCut m := fun i =>
    mem_openWallWindow_of_closed_no_wall_A5 hδ_pos (hQ_mem i).2.1 (hcrit_no_wall (Q i) (hQ_mem i).1)
  have hQ_nw : ∀ i : Fin r, ∀ j : ℕ, δ_wall j < |r_sm (Q i).1 - slabCut j| := fun i =>
    hcrit_no_wall (Q i) (hQ_mem i).1
  have hQ_chart : ∀ i : Fin r, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      Q i ∈ φ.source ∧ φ (Q i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, st0.F (φ.symm y).1 = c + morseQuad (critIdx p_i).1 5 y := fun i => by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := st0.chart_ex (Q i) (hQ_mem i).1
    have hidx := hidx_at_c (Q i) ⟨(hQ_mem i).1, (hQ_mem i).2.1⟩ (hQ_mem i).2.2
    refine ⟨φ, h1, h2, h3, h4, fun y hy => ?_⟩
    rw [h5 y hy, (hQ_mem i).2.2, hidx]
  choose φ_q hQq_src hφqp hφq_sm hφqs_sm hquad_q using hQ_chart
  obtain ⟨φ_i, hpi_src, hφip, hφi_sm, hφis_sm, hquad_i⟩ := st0.chart_ex p_i hpi_crit
  have honly_crit : ∀ w ∈ slabB5 r_sm slabCut m,
      a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w →
      st0.F w.1 = st0.F p_i.1 ∨ ∃ i : Fin r, w = Q i := by
    intro w hwB hlo_w hhi_w hcw
    by_cases hwp : st0.F w.1 = st0.F p_i.1
    · exact Or.inl hwp
    · by_cases hwc : st0.F w.1 = c
      · right
        have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
        have hw_at : w ∈ S_at_c := Finset.mem_filter.mpr ⟨(hmem_SB5 w).mpr ⟨hw_crit, hwB⟩, hwc⟩
        refine ⟨eqQ.symm ⟨w, hw_at⟩, ?_⟩
        dsimp only [Q]; rw [eqQ.apply_symm_apply]
      · exfalso
        have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
        have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨(hmem_SB5 w).mpr ⟨hw_crit, hwB⟩, hwc, hwp⟩, rfl⟩
        rcases hη_gap _ hw_val with hlt | hgt <;> linarith
  have hB5_fin' : ({w : CappedInterior U | IsCriticalPt 5 (st0.F ∘ Subtype.val) w} ∩
      slabB5 r_sm slabCut m).Finite := by
    rw [st0.crit_eq]; exact hSB5_fin
  obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
      hTr_cpt, hTr_O5, _, _, hother_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
    exists_wall_trapped_multi_sameHeight_tube_A5 hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
      st0.F_cont st0.F_bot st0.F_top (fun _ => rfl) st0.g_sm st0.X_nn st0.X_pos st0.X_walls
      hki_lo hki_hi hpi_O1 (hcrit_no_wall p_i hpi_crit) hpi_src hφip hφi_sm hφis_sm hquad_i
      hc_lt hQ_inj hQ_O5 hQ_nw (fun i => (hQ_mem i).2.2) hQq_src hφqp hφq_sm hφqs_sm hquad_q
      hη_pos ha₀_c hb₀_gt hη_Abot hη_Btop hB5_fin' honly_crit
  exact ⟨a₀, b₀, X_new, K_x, T_r, ρ, ha₀_lb, ha₀_c, hb₀_gt, hb₀_top,
    hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
    hTr_cpt, hTr_O5, fun q hq hne => hother_Tr q (by rw [← st0.crit_eq] at hq; exact hq) hne,
    hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Moves a single saddle critical point `p_i ∈ slabO1 m` (`1 ≤ critIdx p_i ≤ 4`) DOWN to EXACT
height `c_tgt < st.F p_i.1` with compact supports `K_f, K_x ⊆ slabO5 m`, leaving every other
critical value untouched and requiring NO distinct-critical-values invariant. -/
private theorem move_single_crit_down_to_exact_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ j : ℕ, slabCut j + 1 / 4 ≤ slabCut (j + 1))
    (hδ_pos : ∀ j : ℕ, 0 < δ_wall j) (hδ_le : ∀ j : ℕ, δ_wall j ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ j : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut j}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    (hki_lo : 1 ≤ (critIdx p_i).1) (hki_hi : (critIdx p_i).1 ≤ 4)
    {c_tgt : ℝ} (hctgt_bot : A_bot < c_tgt) (hpi_gt : c_tgt < st.F p_i.1)
    (hidx_eq : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      c_tgt ≤ st.F q.1 → st.F q.1 < st.F p_i.1 → (critIdx q).1 = (critIdx p_i).1) :
    ∃ (st' : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 = c_tgt ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_between : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx →
      Finset (CappedInterior U) := fun st0 =>
    S_B5.filter (fun q => c_tgt < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1)
  have hind : ∀ n : ℕ, ∀ st0 : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      c_tgt < st0.F p_i.1 →
      (∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        c_tgt ≤ st0.F q.1 → st0.F q.1 < st0.F p_i.1 → (critIdx q).1 = (critIdx p_i).1) →
      (S_between st0).card = n →
      ∃ (st' : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st0.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st0.X.toFun w) ∧
        st'.F p_i.1 = c_tgt ∧
        (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st0.F q.1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st0 hpi_gt0 hidx0 hcard
      by_cases hne_bet : (S_between st0).Nonempty
      · -- Inductive step: move `p_i` strictly below the highest intervening critical height `c`!
        obtain ⟨p_j, hpj_mem, hpj_max⟩ := (S_between st0).exists_max_image (fun q => st0.F q.1) hne_bet
        let c : ℝ := st0.F p_j.1
        have hc_gt : c_tgt < c := (Finset.mem_filter.mp hpj_mem).2.1
        have hc_lt : c < st0.F p_i.1 := (Finset.mem_filter.mp hpj_mem).2.2
        have hno_bet : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, ¬ (c < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1) := by
          intro q hq ⟨h1, h2⟩
          have hmem : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨(hmem_SB5 q).mpr hq, lt_trans hc_gt h1, h2⟩
          linarith [hpj_max q hmem]
        have hidx_c : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, st0.F q.1 = c → (critIdx q).1 = (critIdx p_i).1 :=
          fun q hq hEq => hidx0 q hq (by rw [hEq]; exact hc_gt.le) (by rw [hEq]; exact hc_lt)
        obtain ⟨a₀, b₀, X_new, K_x, T_r, ρ, ha₀_lb, ha₀_c, hb₀_gt, hb₀_top,
            hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
            hTr_cpt, hTr_O5, hother_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
          exists_wall_trapped_step_tube_A5 hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
            hcrit_fin hcrit_no_wall st0 m p_i hpi_crit hpi_O1 hki_lo hki_hi
            hctgt_bot hc_gt hc_lt hno_bet hidx_c
        let c_new : ℝ := (a₀ + c) / 2
        obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
          milnor_wall_trapped_shift_step_noInj_A5 (c_new := c_new) st0 (lt_trans hctgt_bot ha₀_lb) hb₀_top
            ⟨lt_trans ha₀_c hc_lt, hb₀_gt⟩ ⟨by dsimp [c_new]; linarith, by dsimp [c_new]; linarith⟩
            hXnew_nn hXnew_pos hXnew_walls hTr_cpt hother_Tr hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
        have hsub_bet : S_between st₁ ⊆ (S_between st0).erase p_j := by
          intro q hq
          have hq_SB5 : q ∈ S_B5 := (Finset.mem_filter.mp hq).1
          have hq_lo : c_tgt < st₁.F q.1 := (Finset.mem_filter.mp hq).2.1
          have hq_lt : st₁.F q.1 < st₁.F p_i.1 := (Finset.mem_filter.mp hq).2.2
          have hq_nei : q ≠ p_i := fun h => by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
          have hq_eq : st₁.F q.1 = st0.F q.1 := hst₁_other q ((hmem_SB5 q).mp hq_SB5).1 hq_nei
          rw [hq_eq] at hq_lo hq_lt
          rw [hst₁_pi] at hq_lt
          have hq_nej : q ≠ p_j := fun h => by
            have : st0.F q.1 = c := by rw [h]
            dsimp [c_new] at hq_lt; linarith
          exact Finset.mem_erase.mpr ⟨hq_nej, Finset.mem_filter.mpr ⟨hq_SB5, hq_lo, by dsimp [c_new] at hq_lt; linarith⟩⟩
        have hcard_lt : (S_between st₁).card < n := by
          have h1 := Finset.card_le_card hsub_bet
          have h2 := Finset.card_erase_lt_of_mem hpj_mem
          omega
        have hidx₁ : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
            c_tgt ≤ st₁.F q.1 → st₁.F q.1 < st₁.F p_i.1 → (critIdx q).1 = (critIdx p_i).1 := by
          intro q hq hqlo hqlt
          have hq_nei : q ≠ p_i := fun h => by rw [h] at hqlt; exact lt_irrefl _ hqlt
          have hq_eq : st₁.F q.1 = st0.F q.1 := hst₁_other q hq.1 hq_nei
          rw [hq_eq] at hqlo hqlt; rw [hst₁_pi] at hqlt
          exact hidx0 q hq hqlo (by dsimp [c_new] at hqlt; linarith)
        obtain ⟨st₂, K_f₂, K_x₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_pi, hst₂_other⟩ :=
          ih (S_between st₁).card hcard_lt st₁ (by rw [hst₁_pi]; dsimp [c_new]; linarith) hidx₁ rfl
        refine ⟨st₂, T_r ∪ K_f₂, K_x ∪ K_x₂, hTr_cpt.union hKf₂_cpt, Set.union_subset hTr_O5 hKf₂_O5,
          hKx_cpt.union hKx₂_cpt, Set.union_subset hKx_O5 hKx₂_O5, ?_, ?_, hst₂_pi, ?_⟩
        · intro z hz
          rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
            hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
        · intro w hw
          rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_X, hXnew_out w (fun h => hw (Or.inl h))]
        · intro q hq hne; rw [hst₂_other q hq hne, hst₁_other q hq hne]
      · -- Base step: NO critical points in `(c_tgt, st0.F p_i.1)` — shift directly to EXACT `c_tgt`!
        rw [Finset.not_nonempty_iff_eq_empty] at hne_bet
        have hno_bet : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, ¬ (c_tgt < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1) := by
          intro q hq ⟨h1, h2⟩
          have hmem : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨(hmem_SB5 q).mpr hq, h1, h2⟩
          rw [hne_bet] at hmem; exact Finset.notMem_empty q hmem
        have hidx_c : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m, st0.F q.1 = c_tgt → (critIdx q).1 = (critIdx p_i).1 :=
          fun q hq hEq => hidx0 q hq (by rw [hEq]) (by rw [hEq]; exact hpi_gt0)
        obtain ⟨a₀, b₀, X_new, K_x, T_r, ρ, ha₀_lb, ha₀_c, hb₀_gt, hb₀_top,
            hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
            hTr_cpt, hTr_O5, hother_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
          exists_wall_trapped_step_tube_A5 hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
            hcrit_fin hcrit_no_wall st0 m p_i hpi_crit hpi_O1 hki_lo hki_hi
            (lb := (A_bot + c_tgt) / 2) (by linarith) (by linarith) hpi_gt0 hno_bet hidx_c
        obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
          milnor_wall_trapped_shift_step_noInj_A5 st0 (by linarith) hb₀_top
            ⟨lt_trans ha₀_c hpi_gt0, hb₀_gt⟩ ⟨ha₀_c, lt_trans hpi_gt0 hb₀_gt⟩
            hXnew_nn hXnew_pos hXnew_walls hTr_cpt hother_Tr hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
        exact ⟨st₁, T_r, K_x, hTr_cpt, hTr_O5, hKx_cpt, hKx_O5, hst₁_out,
          fun w hw => by rw [hst₁_X, hXnew_out w hw], hst₁_pi, hst₁_other⟩
  exact hind (S_between st).card st hpi_gt hidx_eq rfl

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Exact dual of `move_single_crit_down_to_exact_A5` via `.neg` / `.unneg`: moves a single saddle
critical point `p_i ∈ slabO1 m` (`1 ≤ critIdx p_i ≤ 4`) UP to EXACT height `c_tgt > st.F p_i.1`! -/
private theorem move_single_crit_up_to_exact_A5
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ j : ℕ, slabCut j + 1 / 4 ≤ slabCut (j + 1))
    (hδ_pos : ∀ j : ℕ, 0 < δ_wall j) (hδ_le : ∀ j : ℕ, δ_wall j ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ j : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut j}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    (hki_lo : 1 ≤ (critIdx p_i).1) (hki_hi : (critIdx p_i).1 ≤ 4)
    {c_tgt : ℝ} (hctgt_top : c_tgt < B_top) (hpi_lt : st.F p_i.1 < c_tgt)
    (hidx_eq : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      st.F p_i.1 < st.F q.1 → st.F q.1 ≤ c_tgt → (critIdx q).1 = (critIdx p_i).1) :
    ∃ (st' : WallTrappedStateNoInj_A5 r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 = c_tgt ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  obtain ⟨st_neg', K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hpi_eq, hother⟩ :=
    move_single_crit_down_to_exact_A5 hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st.neg m p_i hpi_crit hpi_O1 (by dsimp; omega) (by dsimp; omega)
      (c_tgt := -c_tgt) (by linarith) (show -c_tgt < -st.F p_i.1 by linarith)
      (fun q hq h1 h2 => by
        change 5 - (critIdx q).1 = 5 - (critIdx p_i).1
        have hEq := hidx_eq q hq (by change -st.F q.1 < -st.F p_i.1 at h2; linarith)
          (by change -c_tgt ≤ -st.F q.1 at h1; linarith)
        omega)
  refine ⟨st_neg'.unneg, K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5,
    fun z hz => by change -st_neg'.F z = st.F z; rw [hout z hz]; change -(-st.F z) = st.F z; ring,
    fun w hw => by
      change (-1 : ℝ) • st_neg'.X.toFun w = st.X.toFun w
      rw [hXout w hw]
      change (-1 : ℝ) • ((-1 : ℝ) • st.X.toFun w) = st.X.toFun w
      rw [smul_smul]; norm_num,
    by change -st_neg'.F p_i.1 = c_tgt; rw [hpi_eq]; ring,
    fun q hq hne => by
      change -st_neg'.F q.1 = st.F q.1
      rw [hother q hq hne]; change -(-st.F q.1) = st.F q.1; ring⟩

/-- **Single-Critical-Point Exact Same-Level Move (`1 ≤ critIdx p ≤ 4`) on `WallTrappedSelfIndexedStructure`**:
Moves one saddle critical point `p ∈ slabO1 m` to EXACT height `((S.critIdx p).1 : ℝ)`, with
compact supports `Kf, Kx ⊆ slabO5 m`, leaving every other critical value, the critical set,
all indices, and all radial wall signs unchanged. No distinct-critical-values assumption is needed! -/
theorem w2_move_wallTrapped_critical_to_exact_level_A5
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hp_no0 : (S.critIdx p).1 ≠ 0) (hp_no5 : (S.critIdx p).1 ≠ 5)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 = ((S.critIdx p).1 : ℝ) ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) := by
  classical
  let k : ℕ := (S.critIdx p).1
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ 4 := by have := (S.critIdx p).2; omega
  have hk_real_lo : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_real_hi : (k : ℝ) ≤ 4 := by exact_mod_cast hk_hi
  by_cases hEq_lvl : S.F_self p.1 = (k : ℝ)
  · exact ⟨S, C, ∅, ∅, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl,
      isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
      fun _ _ => rfl, fun _ _ => rfl, hEq_lvl, fun _ _ _ => rfl⟩
  · let critSet : Set (CappedInterior U) := {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
    have hChart (x : CappedInterior U) (hx : x ∈ critSet) :
        ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
          x ∈ φ.source ∧ φ x = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self x.1 + morseQuad (S.critIdx x).1 5 y := by
      obtain ⟨k', hk', φ, hsrc, hzero, hφ, hφs, hquad⟩ :=
        exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse x hx
      have hi := S.critIdx_unique x hx k' hk' φ hsrc hzero (hφ.of_le (by simp))
        (hφs.of_le (by simp)) hquad
      refine ⟨φ, hsrc, hzero, hφ, hφs, fun y hy => ?_⟩
      rw [← hi]; exact hquad y hy
    let st : WallTrappedStateNoInj_A5 S.r_sm S.slabCut S.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet S.critIdx :=
      { F := S.F_self
        X := S.X_self
        F_cont := S.F_self_continuous
        F_bot := fun x => Or.inl (by rw [S.F_self_bot])
        F_top := fun u => Or.inr (by rw [S.F_self_top])
        F_int_bounds := S.F_self_int_bounds
        g_sm := S.F_self_smooth_int
        g_morse := S.F_self_isMorse
        crit_eq := rfl
        chart_ex := hChart
        X_nn := S.X_self_nn
        X_pos := S.X_self_pos
        X_walls := S.X_self_walls }
    have hp_band := S.self_indexed p hp
    have hmove : ∃ (st' : WallTrappedStateNoInj_A5 S.r_sm S.slabCut S.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet S.critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 S.r_sm S.slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 S.r_sm S.slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
        st'.F p.1 = (k : ℝ) ∧
        (∀ q ∈ critSet, q ≠ p → st'.F q.1 = st.F q.1) := by
      rcases lt_or_gt_of_ne hEq_lvl with hlt | hgt
      · exact move_single_crit_up_to_exact_A5 S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
          S.slabCut_step (fun j => (S.δ_wall_bounds j).1) (fun j => (S.δ_wall_bounds j).2)
          S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hk_lo hk_hi
          (c_tgt := (k : ℝ)) (by linarith) hlt (fun q hq h1 h2 => by
            have hqb := S.self_indexed q hq.1
            have hlt_nat : ¬ (S.critIdx q).1 < k := fun h => by
              have : ((S.critIdx q).1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
              change S.F_self p.1 < S.F_self q.1 at h1
              linarith [hp_band.1, hqb.2]
            have hgt_nat : ¬ k < (S.critIdx q).1 := fun h => by
              have : (k : ℝ) + 1 ≤ ((S.critIdx q).1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
              change S.F_self q.1 ≤ (k : ℝ) at h2
              linarith [hqb.1]
            omega)
      · exact move_single_crit_down_to_exact_A5 S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
          S.slabCut_step (fun j => (S.δ_wall_bounds j).1) (fun j => (S.δ_wall_bounds j).2)
          S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hk_lo hk_hi
          (c_tgt := (k : ℝ)) (by linarith) hgt (fun q hq h1 h2 => by
            have hqb := S.self_indexed q hq.1
            have hlt_nat : ¬ (S.critIdx q).1 < k := fun h => by
              have : ((S.critIdx q).1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
              change (k : ℝ) ≤ S.F_self q.1 at h1
              linarith [hqb.2]
            have hgt_nat : ¬ k < (S.critIdx q).1 := fun h => by
              have : (k : ℝ) + 1 ≤ ((S.critIdx q).1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
              change S.F_self q.1 < S.F_self p.1 at h2
              linarith [hp_band.2, hqb.1]
            omega)
    obtain ⟨st', Kf, Kx, hKf, hKfsub, hKx, hKxsub, hFout, hXout, hpEq, hOther⟩ := hmove
    let g : CappedInterior U → ℝ := st'.F ∘ Subtype.val
    have hcrit (w : CappedInterior U) :
        IsCriticalPt 5 g w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
      Set.ext_iff.mp st'.crit_eq w
    have hfin (j : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ S.slabCut j}.Finite :=
      (S.crit_in_sublevel_finite j).subset fun _ hw => ⟨(hcrit _).mp hw.1, hw.2⟩
    have hidx (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
        ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
          w ∈ φ'.source → φ' w = 0 →
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
          ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
          (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
          k' = (S.critIdx w).1 := by
      intro k' hk' φ' h1 h2 h3 h4 h5
      obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index st'.g_sm st'.g_morse w hw
      obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := st'.chart_ex w ((hcrit w).mp hw)
      have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
      have h2_eq := huniq (S.critIdx w).1 (Nat.le_of_lt_succ (S.critIdx w).2) φ₀ hw0 hφ0w
        (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
      omega
    have hself (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
        g w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1 / 4) (((S.critIdx w).1 : ℝ) + 1 / 4) := by
      by_cases he : w = p
      · subst w
        change st'.F p.1 ∈ _
        rw [hpEq]
        exact ⟨by linarith, by linarith⟩
      · change st'.F w.1 ∈ _
        rw [hOther w ((hcrit w).mp hw) he]
        exact S.self_indexed w ((hcrit w).mp hw)
    let K : Unit → Set (CappedInterior U) := fun _ => Kf ∪ Kx
    have hKcpt (i : Unit) : IsCompact (K i) := hKf.union hKx
    have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) :=
      locallyFinite_of_finite _
    have hgout (w : CappedInterior U) (hw : ∀ i, w ∉ K i) : g w = S.F_self w.1 :=
      hFout w.1 (by rintro ⟨z, hz, he⟩; exact hw () (Or.inl (Subtype.ext he ▸ hz)))
    let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C K hKcpt hKlf g st'.X S.critIdx
      st'.g_sm hgout st'.F_int_bounds st'.g_morse hfin
      (fun w hw => S.crit_no_wall w ((hcrit w).mp hw)) hidx hself st'.X_nn st'.X_pos st'.X_walls
    let S' := built.1.1
    let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
    obtain ⟨_, hW, hr, hs, hδw, hF, hX, hidxEq⟩ := built.2
    have hFc : S'.F_self ∘ Subtype.val = g := hF
    have hFeval (w : CappedInterior U) : S'.F_self w.1 = st'.F w.1 := congrFun hFc w
    have hXeq : S'.X_self = st'.X := hX
    refine ⟨S', C', Kf, Kx, hW, hr, hs, hδw, hidxEq, ?_, hKf, hKfsub, hKx, hKxsub, ?_, ?_, ?_, ?_⟩
    · intro x; rw [hFc]; exact hcrit x
    · intro x hx; rw [hFeval]; exact hFout x.1 (by rintro ⟨z, hz, he⟩; exact hx (Subtype.ext he ▸ hz))
    · intro x hx; rw [hXeq]; exact hXout x hx
    · rw [hFeval]; exact hpEq
    · intro q hq hn; rw [hFeval]; exact hOther q hq hn

/-- Named `Prop` statement of the single-critical-point exact same-level local move (Decision 13,
statement (2)): moves any single saddle critical point `p ∈ slabO1 m` (`1 ≤ critIdx p ≤ 4`) to
EXACT height `((S.critIdx p).1 : ℝ)`, with compact supports `Kf, Kx ⊆ slabO5 m`, leaving every
other critical value, the critical set, all indices, and all radial wall signs unchanged, with
NO `W2LocalDistinctCriticalHeights5D` or `W2CapFreeSlabs5D` requirement. -/
def W2SingleCritToExactLevel5D_A5 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (_ : CappedBoundaryCollarData5D S)
    (p : CappedInterior U),
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
    (S.critIdx p).1 ≠ 0 →
    (S.critIdx p).1 ≠ 5 →
    ∀ m : ℕ, p ∈ slabO1 S.r_sm S.slabCut m →
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 = ((S.critIdx p).1 : ℝ) ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1)

theorem w2_singleCritToExactLevel_A5 : W2SingleCritToExactLevel5D_A5 := by
  intro P _ _ _ _ _ U hU D eU δ S C p hp h0 h5 m hpm
  exact w2_move_wallTrapped_critical_to_exact_level_A5 S C p hp h0 h5 m hpm

#print axioms w2_move_wallTrapped_critical_to_exact_level_A5
#print axioms w2_singleCritToExactLevel_A5

end Poincare4DModern.Outer
