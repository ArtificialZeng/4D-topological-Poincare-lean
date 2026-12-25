import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2CriticalReordering5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Incidence-preserving downward critical-value rearrangements.
In addition to the existing shift invariants, the new strict sublevel at the
moved critical point lies in the old strict sublevel, and the height germ at
the point differs by the exact constant shift. These properties persist
through the finite rearrangement. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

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

private structure W2IncidenceMorseState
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

private lemma w2_incidence_shift_step
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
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
    ∃ st' : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      st'.X = X_new ∧
      (∀ z : CappedCylinder U, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' T_r → st'.F z = st.F z) ∧
      st'.F p_i.1 = c_new ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) ∧
      (c_new ≤ st.F p_i.1 → ∀ x : CappedInterior U,
        st'.F x.1 < st'.F p_i.1 → st.F x.1 < st.F p_i.1) ∧
      (∀ x : CappedInterior U, st'.F x.1 ≤ a₀ → st'.F x.1 = st.F x.1) ∧
      ((fun w : CappedInterior U => st'.F w.1) =ᶠ[𝓝 p_i]
        fun w => st.F w.1 + (st'.F p_i.1 - st.F p_i.1)) := by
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
    X_walls := hXnew_walls }, rfl, hF'_out, hF'_pi, hF'_other, ?_, ?_, ?_⟩
  · intro hdown x hx
    change F' x.1 < F' p_i.1 at hx
    rw [hF'_int,hF'_pi] at hx
    by_contra! hn
    have hφp : φ_1d (g p_i) = c_new := by
      have hm := hφ1d_mid (g p_i) ⟨by change st.F p_i.1 - η_1d ≤ st.F p_i.1; linarith only [hη_pos],
        by change st.F p_i.1 ≤ st.F p_i.1 + η_1d; linarith only [hη_pos]⟩
      change φ_1d (g p_i) = g p_i + (c_new - g p_i) at hm
      linarith only [hm]
    have hg_ge : c_new ≤ g x := hdown.trans hn
    have hφ_ge : c_new ≤ φ_1d (g x) := by
      rw [← hφp]
      exact hφ1d_strict.monotone hn
    have hρ := hρ_Icc x
    dsimp only [g'] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr hg_ge),
      mul_nonneg hρ.1 (sub_nonneg.mpr hφ_ge)]
  · intro x hx
    change F' x.1 ≤ a₀ at hx
    change F' x.1 = g x
    rw [hF'_int] at hx ⊢
    apply hg'_le x
    by_contra! hgt
    have hφgt : a' < φ_1d (g x) := by
      rw [← hφ1d_le a' le_rfl]
      exact hφ1d_strict hgt
    have hρ := hρ_Icc x
    dsimp only [g'] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr hgt.le),
      mul_nonneg hρ.1 (sub_nonneg.mpr hφgt.le)]
  · change (fun w : CappedInterior U => F' w.1) =ᶠ[𝓝 p_i]
      fun w => st.F w.1 + (F' p_i.1 - st.F p_i.1)
    rw [hF'_pi]
    filter_upwards [hg'_ev_pi] with w hw
    rw [hF'_int]
    exact hw

private lemma w2_incidence_gap_around_Icc {A_bot B_top u v : ℝ}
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

private theorem w2_move_single_crit_down_incidence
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
    (st : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (_hhi_top : hi < B_top)
    (hpi_gt_lo : lo < st.F p_i.1)
    (hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      lo < st.F q.1 → st.F q.1 < st.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) :
    ∃ (st' : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) ∧
      (∀ x : CappedInterior U, st'.F x.1 < st'.F p_i.1 → st.F x.1 < st.F p_i.1) ∧
      (∀ x : CappedInterior U, st'.F x.1 ≤ lo → st'.F x.1 = st.F x.1) ∧
      ((fun w : CappedInterior U => st'.F w.1) =ᶠ[𝓝 p_i]
        fun w => st.F w.1 + (st'.F p_i.1 - st.F p_i.1)) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hpi_B5 : p_i ∈ slabB5 r_sm slabCut m := slabO1_subset_slabB5 hslab_mono m hpi_O1
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_avoid : Finset (CappedInterior U) := (hcrit_fin (m + 4)).toFinset
  let S_between : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx →
      Finset (CappedInterior U) := fun st0 =>
    S_B5.filter (fun q => lo < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1)
  have hind : ∀ n : ℕ, ∀ st0 : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      lo < st0.F p_i.1 →
      (∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st0.F q.1 → st0.F q.1 < st0.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) →
      (S_between st0).card = n →
      ∃ (st' : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st0.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st0.X.toFun w) ∧
        st'.F p_i.1 ∈ Set.Ioo lo hi ∧
        (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st0.F q.1) ∧
        (∀ x : CappedInterior U, st'.F x.1 < st'.F p_i.1 → st0.F x.1 < st0.F p_i.1) ∧
        (∀ x : CappedInterior U, st'.F x.1 ≤ lo → st'.F x.1 = st0.F x.1) ∧
        ((fun w : CappedInterior U => st'.F w.1) =ᶠ[𝓝 p_i]
          fun w => st0.F w.1 + (st'.F p_i.1 - st0.F p_i.1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st0 hpi_lo0 hidx0 hcard
      by_cases hlt_hi : st0.F p_i.1 < hi
      · exact ⟨st0, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
          fun _ _ => rfl, fun _ _ => rfl, ⟨hpi_lo0, hlt_hi⟩, fun _ _ _ => rfl,
          fun _ h => h, fun _ _ => rfl, Filter.Eventually.of_forall (fun w => by simp)⟩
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
            w2_incidence_gap_around_Icc (lt_trans hlo_bot ha₀_lo) (by linarith) hb₀_top others_vals hdisj_other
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
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other, hsub₁, hlow₁, hgerm₁⟩ :=
            w2_incidence_shift_step hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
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
          obtain ⟨st₂, K_f₂, K_x₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_pi, hst₂_other, hsub₂, hlow₂, hgerm₂⟩ :=
            ih (S_between st₁).card hcard_lt st₁ (by rw [hst₁_pi]; exact lt_trans ha₀_lo hc_Ioo.1) hidx₁ rfl
          refine ⟨st₂, T_r ∪ K_f₂, K_x ∪ K_x₂, hTr_cpt.union hKf₂_cpt, Set.union_subset hTr_O5 hKf₂_O5,
            hKx_cpt.union hKx₂_cpt, Set.union_subset hKx_O5 hKx₂_O5, ?_, ?_, hst₂_pi, ?_, ?_, ?_ , ?_⟩
          · intro z hz
            rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
              hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
          · intro w hw
            rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_X, hXnew_out w (fun h => hw (Or.inl h))]
          · intro q hq hne; rw [hst₂_other q hq hne, hst₁_other q hq hne]
          · intro x hx
            exact hsub₁ (by linarith [hc_Ioo.2,hgp_lt]) x (hsub₂ x hx)
          · intro x hx
            have he := hlow₂ x hx
            have hx' : st₁.F x.1 ≤ lo := he ▸ hx
            rw [he]
            exact hlow₁ x (hx'.trans ha₀_lo.le)
          · filter_upwards [hgerm₁,hgerm₂] with w hw₁ hw₂
            change st₁.F w.1 = st0.F w.1 + (st₁.F p_i.1 - st0.F p_i.1) at hw₁
            change st₂.F w.1 = st₁.F w.1 + (st₂.F p_i.1 - st₁.F p_i.1) at hw₂
            change st₂.F w.1 = st0.F w.1 + (st₂.F p_i.1 - st0.F p_i.1)
            rw [hw₂,hw₁]
            ring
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
            w2_incidence_gap_around_Icc (lt_trans hlo_bot ha₀_lo) (by linarith [hc_Ioo.2]) hb₀_top others_vals hdisj_other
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
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other, hsub₁, hlow₁, hgerm₁⟩ :=
            w2_incidence_shift_step hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨by linarith [hc_Ioo.2], hb₀_gt⟩ ⟨ha₀_c, by linarith [hc_Ioo.2]⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one (fun w _ hgw => hρ_inv w hgw)
          exact ⟨st₁, T_r, K_x, hTr_cpt, hTr_O3.trans hO3_O5, hKx_cpt, hKx_O1.trans hO1_O5,
            hst₁_out, fun w hw => by rw [hst₁_X, hXnew_out w hw],
            by rw [hst₁_pi]; exact ⟨by linarith [hc_Ioo.1], hc_Ioo.2⟩, hst₁_other,
            hsub₁ (by linarith [hc_Ioo.2]), fun x hx => hlow₁ x (hx.trans ha₀_lo.le), hgerm₁⟩
  exact hind (S_between st).card st hpi_gt_lo hidx_le rfl


variable {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

theorem w2_lower_wallTrapped_critical_preserve_incidence
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) (hlo_lt : lo < S.F_self p.1) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) ∧
      (∀ z : CappedCylinder U, S'.F_self z < S'.F_self p.1 → S.F_self z < S.F_self p.1) ∧
      (∀ x : CappedInterior U, S'.F_self x.1 ≤ lo → S'.F_self x.1 = S.F_self x.1) ∧
      ((fun w : CappedInterior U => S'.F_self w.1) =ᶠ[𝓝 p] fun w =>
        S.F_self w.1 + (S'.F_self p.1 - S.F_self p.1)) := by
  classical
  let critSet : Set (CappedInterior U) := {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
  have hChart (x : CappedInterior U) (hx : x ∈ critSet) :
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        x ∈ φ.source ∧ φ x = 0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self x.1 + morseQuad (S.critIdx x).1 5 y := by
    obtain ⟨k,hk,φ,hsrc,hzero,hφ,hφs,hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse x hx
    have hi := S.critIdx_unique x hx k hk φ hsrc hzero (hφ.of_le (by simp))
      (hφs.of_le (by simp)) hquad
    refine ⟨φ,hsrc,hzero,hφ,hφs,?_⟩
    intro y hy
    rw [← hi]
    exact hquad y hy
  let st : W2IncidenceMorseState S.r_sm S.slabCut S.δ_wall (-(1/2 : ℝ)) (11/2 : ℝ) true critSet S.critIdx :=
    W2IncidenceMorseState.mk S.F_self S.X_self S.F_self_continuous
      (fun x => Or.inl (by rw [S.F_self_bot]))
      (fun u => Or.inr (by rw [S.F_self_top]))
      S.F_self_int_bounds S.F_self_smooth_int S.F_self_isMorse rfl hChart hDistinct
      S.X_self_nn S.X_self_pos S.X_self_walls
  have hp_idx_lo : (0 : ℝ) ≤ ((S.critIdx p).1 : ℝ) := Nat.cast_nonneg _
  have hp_idx_hi : ((S.critIdx p).1 : ℝ) ≤ 5 := by
    exact_mod_cast (show (S.critIdx p).1 ≤ 5 by omega)
  have hA : -(1/2:ℝ) < lo := by linarith
  have hB : hi < (11/2:ℝ) := by linarith
  have hBand := S.self_indexed p hp
  have hDown : ∀ q ∈ critSet ∩ slabB5 S.r_sm S.slabCut m,
      lo < (W2IncidenceMorseState.F st) q.1 → (W2IncidenceMorseState.F st) q.1 < (W2IncidenceMorseState.F st) p.1 → (S.critIdx p).1 ≤ (S.critIdx q).1 := by
    intro q hq hqlo hqp
    by_contra! hbad
    have hc : ((S.critIdx q).1 : ℝ) + 1 ≤ ((S.critIdx p).1 : ℝ) := by
      exact_mod_cast (show (S.critIdx q).1 + 1 ≤ (S.critIdx p).1 from hbad)
    have hh := (S.self_indexed q hq.1).2
    change lo < S.F_self q.1 at hqlo
    linarith
  obtain ⟨st',Kf,Kx,hKf,hKfsub,hKx,hKxsub,hFout,hXout,hpIn,hOther,hSub,hLow,hGerm⟩ :=
    w2_move_single_crit_down_incidence S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
      S.slabCut_step (fun k => (S.δ_wall_bounds k).1) (fun k => (S.δ_wall_bounds k).2)
      S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hA hlt hB hlo_lt hDown
  let g : CappedInterior U → ℝ := (W2IncidenceMorseState.F st') ∘ Subtype.val
  have hcrit (w : CappedInterior U) :
      IsCriticalPt 5 g w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
    Set.ext_iff.mp (W2IncidenceMorseState.crit_eq st') w
  have hfin (k : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ S.slabCut k}.Finite :=
    (S.crit_in_sublevel_finite k).subset fun _ hw => ⟨(hcrit _).mp hw.1,hw.2⟩
  have hidx (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
        k' = (S.critIdx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index (W2IncidenceMorseState.g_sm st') (W2IncidenceMorseState.g_morse st') w hw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := (W2IncidenceMorseState.chart_ex st') w ((hcrit w).mp hw)
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (S.critIdx w).1 (Nat.le_of_lt_succ (S.critIdx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  have hself (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      g w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1/4) (((S.critIdx w).1 : ℝ) + 1/4) := by
    by_cases he : w = p
    · subst w
      exact ⟨hlo.trans_lt hpIn.1,hpIn.2.trans_le hhi⟩
    · change (W2IncidenceMorseState.F st') w.1 ∈ _
      rw [hOther w ((hcrit w).mp hw) he]
      exact S.self_indexed w ((hcrit w).mp hw)
  let K : Unit → Set (CappedInterior U) := fun _ => Kf ∪ Kx
  have hKcpt (i : Unit) : IsCompact (K i) := hKf.union hKx
  have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) :=
    locallyFinite_of_finite _
  have hgout (w : CappedInterior U) (hw : ∀ i, w ∉ K i) : g w = S.F_self w.1 :=
    hFout w.1 (by rintro ⟨z,hz,he⟩; exact hw () (Or.inl (Subtype.ext he ▸ hz)))
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C K hKcpt hKlf g (W2IncidenceMorseState.X st') S.critIdx
    (W2IncidenceMorseState.g_sm st') hgout (W2IncidenceMorseState.F_int_bounds st') (W2IncidenceMorseState.g_morse st') hfin
    (fun w hw => S.crit_no_wall w ((hcrit w).mp hw)) hidx hself (W2IncidenceMorseState.X_nn st') (W2IncidenceMorseState.X_pos st') (W2IncidenceMorseState.X_walls st')
  let S' := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW,hr,hs,hδw,hF,hX,hidxEq⟩ := built.2
  have hFc : S'.F_self ∘ Subtype.val = g := hF
  have hFeval (w : CappedInterior U) : S'.F_self w.1 = (W2IncidenceMorseState.F st') w.1 := congrFun hFc w
  have hXeq : S'.X_self = (W2IncidenceMorseState.X st') := hX
  have hDistinct' : W2LocalDistinctCriticalHeights5D S' := by
    unfold W2LocalDistinctCriticalHeights5D
    rw [hFc]
    change ∀ n, Set.InjOn g ({w | IsCriticalPt 5 g w} ∩ slabB5 S'.r_sm S'.slabCut n)
    rw [hr,hs,(W2IncidenceMorseState.crit_eq st')]
    exact (W2IncidenceMorseState.inj_B5 st')
  refine ⟨S',C',Kf,Kx,hW,hr,hs,hδw,hidxEq,hDistinct',?_,hKf,hKfsub,hKx,hKxsub,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [hFc]
    exact hcrit x
  · intro x hx
    rw [hFeval]
    exact hFout x.1 (by rintro ⟨z,hz,he⟩; exact hx (Subtype.ext he ▸ hz))
  · intro x hx
    rw [hXeq]
    exact hXout x hx
  · rw [hFeval]
    exact hpIn
  · intro q hq hn
    rw [hFeval]
    exact hOther q hq hn

  · intro z hz
    by_cases hzi : z ∈ CappedInterior U
    · have h := hSub (⟨z,hzi⟩ : CappedInterior U)
      apply h
      rw [← hFeval ⟨z,hzi⟩,← hFeval p]
      exact hz
    · rw [cappedInterior_eq_compl_ends] at hzi
      have hm : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ (z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U)) at hzi
        exact not_not.mp hzi
      rcases hm with ⟨x,rfl⟩ | ⟨u,rfl⟩
      · rw [S.F_self_bot]
        exact (S.F_self_int_bounds p).1
      · rw [S'.F_self_top] at hz
        exact False.elim ((S'.F_self_int_bounds p).2.not_ge hz.le)
  · intro x hx
    rw [hFeval] at hx ⊢
    exact hLow x hx
  · filter_upwards [hGerm] with w hw
    rw [hFeval w,hFeval p]
    exact hw

#print axioms w2_lower_wallTrapped_critical_preserve_incidence


/-! Exact time-reversed critical-value moves. Keeping the duality in
this module avoids exporting the private critical-state implementation. -/
open private isCriticalPt_and_isMorse_affine_5d neg_vf_lieDeriv_neg_5d revEuc5 morseQuad_revEuc5
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

private def W2IncidenceMorseState.neg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx) :
    W2IncidenceMorseState r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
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
    inj_B5 := fun m p hp q hq hEq => st.inj_B5 m hp hq (by change st.F p.1 = st.F q.1; change -st.F p.1 = -st.F q.1 at hEq; linarith)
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

/-- Reversing `W2IncidenceMorseState.neg` back to the exact original parameters `(A_bot, B_top, s, critIdx)`
with ZERO dependent type casts! -/
private def W2IncidenceMorseState.unneg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : W2IncidenceMorseState r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩)) :
    W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx := by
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

private theorem w2_move_single_crit_up_incidence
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
    (st : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hpi_lt_hi : st.F p_i.1 < hi)
    (hidx_ge : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      st.F p_i.1 < st.F q.1 → st.F q.1 < hi → (critIdx q).1 ≤ (critIdx p_i).1) :
    ∃ (st' : W2IncidenceMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) ∧
      (∀ x : CappedInterior U, st'.F p_i.1 < st'.F x.1 → st.F p_i.1 < st.F x.1) ∧
      (∀ x : CappedInterior U, hi ≤ st'.F x.1 → st'.F x.1 = st.F x.1) ∧
      ((fun w : CappedInterior U => st'.F w.1) =ᶠ[𝓝 p_i]
        fun w => st.F w.1 + (st'.F p_i.1-st.F p_i.1)) := by
  obtain ⟨st_neg', K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hpi_in, hother, hsub, hlow, hgerm⟩ :=
    w2_move_single_crit_down_incidence hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st.neg m p_i hpi_crit hpi_O1 (lo := -hi) (hi := -lo)
      (by linarith) (by linarith) (by linarith)
      (show -hi < -st.F p_i.1 by linarith)
      (fun q hq h1 h2 => by
        change 5 - (critIdx p_i).1 ≤ 5 - (critIdx q).1
        have hle := hidx_ge q hq (by change -st.F q.1 < -st.F p_i.1 at h2; linarith)
          (by change -hi < -st.F q.1 at h1; linarith)
        omega)
  refine ⟨st_neg'.unneg, K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5,
    fun z hz => by change -st_neg'.F z = st.F z; rw [hout z hz]; change -(-st.F z) = st.F z; ring,
    fun w hw => by
      change (-1 : ℝ) • st_neg'.X.toFun w = st.X.toFun w
      rw [hXout w hw]
      change (-1 : ℝ) • ((-1 : ℝ) • st.X.toFun w) = st.X.toFun w
      rw [smul_smul]; norm_num,
    ⟨show lo < -st_neg'.F p_i.1 by linarith [hpi_in.2],
     show -st_neg'.F p_i.1 < hi by linarith [hpi_in.1]⟩,
    fun q hq hne => by
      change -st_neg'.F q.1 = st.F q.1
      rw [hother q hq hne]; change -(-st.F q.1) = st.F q.1; ring,
    ?_,?_,?_⟩
  · intro x hx
    change -st_neg'.F p_i.1 < -st_neg'.F x.1 at hx
    have hh := hsub x (by linarith)
    change -st.F x.1 < -st.F p_i.1 at hh
    linarith
  · intro x hx
    change hi ≤ -st_neg'.F x.1 at hx
    change -st_neg'.F x.1 = st.F x.1
    have hh := hlow x (by linarith)
    change st_neg'.F x.1 = -st.F x.1 at hh
    linarith
  · filter_upwards [hgerm] with w hw
    change st_neg'.F w.1 = -st.F w.1 + (st_neg'.F p_i.1 - -st.F p_i.1) at hw
    change -st_neg'.F w.1 = st.F w.1 + (-st_neg'.F p_i.1 - st.F p_i.1)
    linarith only [hw]

variable {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

theorem w2_raise_wallTrapped_critical_preserve_incidence
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) (hhi_lt : S.F_self p.1 < hi) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) ∧
      (∀ z : CappedCylinder U, S'.F_self p.1 < S'.F_self z → S.F_self p.1 < S.F_self z) ∧
      (∀ x : CappedInterior U, hi ≤ S'.F_self x.1 → S'.F_self x.1 = S.F_self x.1) ∧
      ((fun w : CappedInterior U => S'.F_self w.1) =ᶠ[𝓝 p] fun w =>
        S.F_self w.1 + (S'.F_self p.1 - S.F_self p.1)) := by
  classical
  let critSet : Set (CappedInterior U) := {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
  have hChart (x : CappedInterior U) (hx : x ∈ critSet) :
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        x ∈ φ.source ∧ φ x = 0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self x.1 + morseQuad (S.critIdx x).1 5 y := by
    obtain ⟨k,hk,φ,hsrc,hzero,hφ,hφs,hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse x hx
    have hi := S.critIdx_unique x hx k hk φ hsrc hzero (hφ.of_le (by simp))
      (hφs.of_le (by simp)) hquad
    refine ⟨φ,hsrc,hzero,hφ,hφs,?_⟩
    intro y hy
    rw [← hi]
    exact hquad y hy
  let st : W2IncidenceMorseState S.r_sm S.slabCut S.δ_wall (-(1/2 : ℝ)) (11/2 : ℝ) true critSet S.critIdx :=
    W2IncidenceMorseState.mk S.F_self S.X_self S.F_self_continuous
      (fun x => Or.inl (by rw [S.F_self_bot]))
      (fun u => Or.inr (by rw [S.F_self_top]))
      S.F_self_int_bounds S.F_self_smooth_int S.F_self_isMorse rfl hChart hDistinct
      S.X_self_nn S.X_self_pos S.X_self_walls
  have hp_idx_lo : (0 : ℝ) ≤ ((S.critIdx p).1 : ℝ) := Nat.cast_nonneg _
  have hp_idx_hi : ((S.critIdx p).1 : ℝ) ≤ 5 := by
    exact_mod_cast (show (S.critIdx p).1 ≤ 5 by omega)
  have hA : -(1/2:ℝ) < lo := by linarith
  have hB : hi < (11/2:ℝ) := by linarith
  have hBand := S.self_indexed p hp
  have hUp : ∀ q ∈ critSet ∩ slabB5 S.r_sm S.slabCut m,
      (W2IncidenceMorseState.F st) p.1 < (W2IncidenceMorseState.F st) q.1 →
      (W2IncidenceMorseState.F st) q.1 < hi → (S.critIdx q).1 ≤ (S.critIdx p).1 := by
    intro q hq hqp hqhi
    by_contra! hbad
    have hc : ((S.critIdx p).1 : ℝ) + 1 ≤ ((S.critIdx q).1 : ℝ) := by
      exact_mod_cast (show (S.critIdx p).1 + 1 ≤ (S.critIdx q).1 from hbad)
    have hh := (S.self_indexed q hq.1).1
    change S.F_self q.1 < hi at hqhi
    linarith
  obtain ⟨st',Kf,Kx,hKf,hKfsub,hKx,hKxsub,hFout,hXout,hpIn,hOther,hSub,hLow,hGerm⟩ :=
    w2_move_single_crit_up_incidence S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
      S.slabCut_step (fun k => (S.δ_wall_bounds k).1) (fun k => (S.δ_wall_bounds k).2)
      S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hA hlt hB hhi_lt hUp
  let g : CappedInterior U → ℝ := (W2IncidenceMorseState.F st') ∘ Subtype.val
  have hcrit (w : CappedInterior U) :
      IsCriticalPt 5 g w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
    Set.ext_iff.mp (W2IncidenceMorseState.crit_eq st') w
  have hfin (k : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ S.slabCut k}.Finite :=
    (S.crit_in_sublevel_finite k).subset fun _ hw => ⟨(hcrit _).mp hw.1,hw.2⟩
  have hidx (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
        k' = (S.critIdx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index (W2IncidenceMorseState.g_sm st') (W2IncidenceMorseState.g_morse st') w hw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := (W2IncidenceMorseState.chart_ex st') w ((hcrit w).mp hw)
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (S.critIdx w).1 (Nat.le_of_lt_succ (S.critIdx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  have hself (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      g w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1/4) (((S.critIdx w).1 : ℝ) + 1/4) := by
    by_cases he : w = p
    · subst w
      exact ⟨hlo.trans_lt hpIn.1,hpIn.2.trans_le hhi⟩
    · change (W2IncidenceMorseState.F st') w.1 ∈ _
      rw [hOther w ((hcrit w).mp hw) he]
      exact S.self_indexed w ((hcrit w).mp hw)
  let K : Unit → Set (CappedInterior U) := fun _ => Kf ∪ Kx
  have hKcpt (i : Unit) : IsCompact (K i) := hKf.union hKx
  have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) :=
    locallyFinite_of_finite _
  have hgout (w : CappedInterior U) (hw : ∀ i, w ∉ K i) : g w = S.F_self w.1 :=
    hFout w.1 (by rintro ⟨z,hz,he⟩; exact hw () (Or.inl (Subtype.ext he ▸ hz)))
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C K hKcpt hKlf g (W2IncidenceMorseState.X st') S.critIdx
    (W2IncidenceMorseState.g_sm st') hgout (W2IncidenceMorseState.F_int_bounds st') (W2IncidenceMorseState.g_morse st') hfin
    (fun w hw => S.crit_no_wall w ((hcrit w).mp hw)) hidx hself (W2IncidenceMorseState.X_nn st') (W2IncidenceMorseState.X_pos st') (W2IncidenceMorseState.X_walls st')
  let S' := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW,hr,hs,hδw,hF,hX,hidxEq⟩ := built.2
  have hFc : S'.F_self ∘ Subtype.val = g := hF
  have hFeval (w : CappedInterior U) : S'.F_self w.1 = (W2IncidenceMorseState.F st') w.1 := congrFun hFc w
  have hXeq : S'.X_self = (W2IncidenceMorseState.X st') := hX
  have hDistinct' : W2LocalDistinctCriticalHeights5D S' := by
    unfold W2LocalDistinctCriticalHeights5D
    rw [hFc]
    change ∀ n, Set.InjOn g ({w | IsCriticalPt 5 g w} ∩ slabB5 S'.r_sm S'.slabCut n)
    rw [hr,hs,(W2IncidenceMorseState.crit_eq st')]
    exact (W2IncidenceMorseState.inj_B5 st')
  refine ⟨S',C',Kf,Kx,hW,hr,hs,hδw,hidxEq,hDistinct',?_,hKf,hKfsub,hKx,hKxsub,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [hFc]
    exact hcrit x
  · intro x hx
    rw [hFeval]
    exact hFout x.1 (by rintro ⟨z,hz,he⟩; exact hx (Subtype.ext he ▸ hz))
  · intro x hx
    rw [hXeq]
    exact hXout x hx
  · rw [hFeval]
    exact hpIn
  · intro q hq hn
    rw [hFeval]
    exact hOther q hq hn

  · intro z hz
    by_cases hzi : z ∈ CappedInterior U
    · have h := hSub (⟨z,hzi⟩ : CappedInterior U)
      apply h
      rw [← hFeval ⟨z,hzi⟩,← hFeval p]
      exact hz
    · rw [cappedInterior_eq_compl_ends] at hzi
      have hm : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ (z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U)) at hzi
        exact not_not.mp hzi
      rcases hm with ⟨x,rfl⟩ | ⟨u,rfl⟩
      · rw [S'.F_self_bot] at hz
        exact False.elim ((S'.F_self_int_bounds p).1.not_ge hz.le)
      · rw [S.F_self_top]
        exact (S.F_self_int_bounds p).2
  · intro x hx
    rw [hFeval] at hx ⊢
    exact hLow x hx
  · filter_upwards [hGerm] with w hw
    rw [hFeval w,hFeval p]
    exact hw

#print axioms w2_raise_wallTrapped_critical_preserve_incidence


end Poincare4DModern.Outer
