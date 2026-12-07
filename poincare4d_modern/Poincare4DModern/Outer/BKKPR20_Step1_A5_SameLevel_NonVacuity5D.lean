import Poincare4DModern.Outer.BKKPR20_Step1_A5_SameLevelClosure5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuitySource5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D
import Batteries.Tactic.OpenPrivate

/-!
# W2-A5 Decision 8/9 Non-Vacuity Witness for `W2WallTrappedSameLevel5D_A5`

Constructs on the concrete Euclidean product cylinder `CappedCylinder (Set.univ : Set Euc4)`
(with `w2ModelCappedEndData` and `w2ModelRadius = 1/32`):
1. A genuine `WallTrappedSelfIndexedStructure` `S₀` with `CappedBoundaryCollarData5D S₀`,
   `W2No05 S₀.toBoundedSpread`, AND an explicit critical point `p` strictly OFF its integer
   level (`S₀.F_self p.1 ≠ ((S₀.critIdx p).1 : ℝ)`).
2. The exact same-level output `(T, CT)` produced by `w2_sameLevel_of_wallTrapped_A5 S₀ C₀`,
   retaining `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx`, and criticality of `p`, while
   moving `p` onto its exact integer level `T.F_self p.1 = ((T.critIdx p).1 : ℝ)` and
   satisfying `W2SameLevel T.toBoundedSpread`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private WallTrappedMorseState WallTrappedMorseState.mk
  WallTrappedMorseState.F WallTrappedMorseState.X WallTrappedMorseState.crit_eq
  WallTrappedMorseState.g_sm WallTrappedMorseState.g_morse WallTrappedMorseState.chart_ex
  WallTrappedMorseState.F_int_bounds WallTrappedMorseState.inj_B5
  WallTrappedMorseState.X_nn WallTrappedMorseState.X_pos WallTrappedMorseState.X_walls
  move_single_crit_down_wallTrapped move_single_crit_up_wallTrapped
  from Poincare4DModern.Outer.WallTrappedSelfIndex5D

/-- Concrete Decision 8/9 non-vacuity witness on `CappedCylinder (Set.univ : Set Euc4)`:
there exists a genuine `WallTrappedSelfIndexedStructure` `S₀` with `W2No05` and an actual
critical point `p` strictly OFF its integer level (`S₀.F_self p.1 ≠ (S₀.critIdx p).1`),
which `w2_sameLevel_of_wallTrapped_A5` moves to its exact integer level `T.F_self p.1 = (T.critIdx p).1`
with `W2SameLevel T.toBoundedSpread`. -/
theorem w2_wallTrapped_sameLevel_A5_nonvacuous :
    ∃ (S₀ : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          w2ModelCappedEndData (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (_ : CappedBoundaryCollarData5D S₀)
      (T : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          w2ModelCappedEndData (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (_ : CappedBoundaryCollarData5D T)
      (p : CappedInterior (Set.univ : Set Euc4)),
      W2No05 S₀.toBoundedSpread ∧
      IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧
      S₀.F_self p.1 ≠ ((S₀.critIdx p).1 : ℝ) ∧
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ T.critIdx = S₀.critIdx ∧
      IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧
      T.F_self p.1 = ((T.critIdx p).1 : ℝ) ∧
      W2SameLevel T.toBoundedSpread := by
  classical
  let U : Set Euc4 := Set.univ
  have hU : IsOpen U := isOpen_univ
  have hL₀_eq : w2ModelCappedEndData.r₀.comp (cappedBottom U) = ContinuousMap.id Euc4 := by
    ext x; rfl
  let L₀ : (w2ModelCappedEndData.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id Euc4) :=
    hL₀_eq ▸ ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)
  have hL₀_proper : IsProperMap L₀ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨L₀.continuous, fun K hK => ?_⟩
    have hpre : (fun p : unitInterval × Euc4 => L₀ p) ⁻¹' K = Set.univ ×ˢ K := by
      ext ⟨t, x⟩
      change L₀ (t, x) ∈ K ↔ t ∈ Set.univ ∧ x ∈ K
      have hval : L₀ (t, x) = x := by dsimp only [L₀]; cases hL₀_eq; rfl
      simp [hval]
    rw [hpre]
    exact isCompact_univ.prod hK
  have hδ : ∀ t : HalfLine, w2ModelRadius t ≤ 1 / 8 := fun _ => by
    change (1 / 32 : ℝ) ≤ 1 / 8; norm_num
  obtain ⟨S_base, C_base, hNo05_base, _, hdist_base, _, _, _⟩ :=
    exists_w2_no05_capFree_wallTrapped_topShellPaths_5d
      (hU := hU) (D := w2ModelCappedEndData) (eU := Homeomorph.Set.univ Euc4) L₀ hL₀_proper hδ
  -- First produce `(S₀, C₀, p)` with `W2No05`, `p` critical, and `S₀.F_self p.1 ≠ (S₀.critIdx p).1`!
  have hOff_ex : ∃ (S₀ : WallTrappedSelfIndexedStructure hU w2ModelCappedEndData (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (_ : CappedBoundaryCollarData5D S₀) (p : CappedInterior U),
      W2No05 S₀.toBoundedSpread ∧
      IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧
      S₀.F_self p.1 ≠ ((S₀.critIdx p).1 : ℝ) := by
    by_cases hEx : ∃ p : CappedInterior U, IsCriticalPt 5 (S_base.F_self ∘ Subtype.val) p
    · -- Branch 1: `S_base` already has a critical point `p`; nudge `p` into `(k + 1/16, k + 1/8)`!
      obtain ⟨p, hp⟩ := hEx
      obtain ⟨m, hpm⟩ := exists_slabO1_of_no_wall S_base.slabCut_step
        (fun j => (S_base.δ_wall_bounds j).1) (S_base.crit_no_wall p hp)
      obtain ⟨S₀, C₀, _, _, _, _, _, _, hidx₀, _, hcrit₀, _, _, _, _, _, _, hp_Ioo, _⟩ :=
        w2_move_wallTrapped_critical_within_index_band S_base C_base hdist_base p hp m hpm
          (lo := ((S_base.critIdx p).1 : ℝ) + 1 / 16) (hi := ((S_base.critIdx p).1 : ℝ) + 1 / 8)
          (by linarith) (by linarith) (by norm_num)
      have hNo05₀ : W2No05 S₀.toBoundedSpread := fun w hw => by
        change (S₀.critIdx w).1 ≠ 0 ∧ (S₀.critIdx w).1 ≠ 5
        rw [hidx₀]; exact hNo05_base w ((hcrit₀ w).mp hw)
      have hne : S₀.F_self p.1 ≠ ((S₀.critIdx p).1 : ℝ) := by
        rw [hidx₀]; linarith [hp_Ioo.1]
      exact ⟨S₀, C₀, p, hNo05₀, (hcrit₀ p).mpr hp, hne⟩
    · -- Branch 2: `S_base` has ZERO critical points; birth one 2/3 pair inside a wall-free slab
      -- and place `p₂` in `(2 + 1/16, 2 + 1/8)` and `p₃` in `(3 - 1/8, 3 - 1/16)`!
      push Not at hEx
      let slice : Euc4 → CappedInterior U := fun x =>
        ⟨⟨(x, ⟨1 / 2, by norm_num, by norm_num⟩), Or.inr trivial⟩, ⟨by norm_num, by norm_num⟩⟩
      have hslice_cont : Continuous (fun x : Euc4 => (slice x).1) :=
        (continuous_id.prodMk continuous_const).subtype_mk _
      let k₀ : ℕ := Nat.ceil (max 0 (S_base.r_sm (slice 0).1 + 1)) + 1
      have hlo_r : S_base.r_sm (slice 0).1 < S_base.slabCut k₀ := by
        have h1 : (k₀ : ℝ) + 3 / 4 < S_base.slabCut k₀ := (S_base.slabCut_Ioo k₀).1
        have h2 : max 0 (S_base.r_sm (slice 0).1 + 1) ≤ (Nat.ceil (max 0 (S_base.r_sm (slice 0).1 + 1)) : ℝ) :=
          Nat.le_ceil _
        have h3 : S_base.r_sm (slice 0).1 + 1 ≤ max 0 (S_base.r_sm (slice 0).1 + 1) := le_max_right _ _
        have h4 : (k₀ : ℝ) = (Nat.ceil (max 0 (S_base.r_sm (slice 0).1 + 1)) : ℝ) + 1 := by
          dsimp [k₀]; push_cast; ring
        linarith
      -- Find `x₂ : Euc4` with `S_base.slabCut (k₀ + 1) < S_base.r_sm (slice x₂).1` using compactness of sublevels!
      have hx₂_ex : ∃ x₂ : Euc4, S_base.slabCut (k₀ + 1) < S_base.r_sm (slice x₂).1 := by
        have hcpt : IsCompact ((fun z : CappedCylinder U => z.1.1) '' (S_base.r_sm ⁻¹' Set.Iic (S_base.slabCut (k₀ + 1)))) :=
          (S_base.sublevel_compact (k₀ + 1)).image (continuous_fst.comp continuous_subtype_val)
        obtain ⟨C_bd, hC_bd⟩ := hcpt.isBounded.subset_closedBall (0 : Euc4)
        let x₂ : Euc4 := (max C_bd 0 + 1) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
        refine ⟨x₂, ?_⟩
        by_contra hle; push Not at hle
        have hx₂_mem : x₂ ∈ (fun z : CappedCylinder U => z.1.1) '' (S_base.r_sm ⁻¹' Set.Iic (S_base.slabCut (k₀ + 1))) :=
          ⟨(slice x₂).1, hle, rfl⟩
        have hle_bd : ‖x₂‖ ≤ C_bd := by
          have := hC_bd hx₂_mem; rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hnorm : ‖x₂‖ = max C_bd 0 + 1 := by
          dsimp only [x₂]
          have hunit : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            simp
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right C_bd 0]), hunit, mul_one]
        linarith [le_max_left C_bd 0]
      obtain ⟨x₂, hhi_r⟩ := hx₂_ex
      let r_mid : ℝ := (S_base.slabCut k₀ + S_base.slabCut (k₀ + 1)) / 2
      have hstep_k₀ : S_base.slabCut k₀ + 1 / 4 ≤ S_base.slabCut (k₀ + 1) := S_base.slabCut_step k₀
      have hcont_line : ContinuousOn (fun t : ℝ => S_base.r_sm (slice (t • x₂)).1) (Set.Icc 0 1) :=
        (S_base.r_sm_continuous.comp (hslice_cont.comp (continuous_id.smul continuous_const))).continuousOn
      have hmid_mem : r_mid ∈ Set.Icc (S_base.r_sm (slice ((0 : ℝ) • x₂)).1) (S_base.r_sm (slice ((1 : ℝ) • x₂)).1) := by
        rw [zero_smul, one_smul]
        exact ⟨by dsimp [r_mid]; linarith, by dsimp [r_mid]; linarith⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont_line hmid_mem
      let w₀ : CappedInterior U := slice (t₀ • x₂)
      have hw₀_r : S_base.r_sm w₀.1 = r_mid := ht₀
      let W_nbd : Set (CappedInterior U) :=
        {w | S_base.slabCut k₀ + 1 / 16 < S_base.r_sm w.1 ∧ S_base.r_sm w.1 < S_base.slabCut (k₀ + 1) - 1 / 16}
      have hWnbd_open : IsOpen W_nbd :=
        (isOpen_lt continuous_const (S_base.r_sm_continuous.comp continuous_subtype_val)).inter
          (isOpen_lt (S_base.r_sm_continuous.comp continuous_subtype_val) continuous_const)
      have hw₀_W : w₀ ∈ W_nbd := by
        change S_base.slabCut k₀ + 1 / 16 < S_base.r_sm w₀.1 ∧ S_base.r_sm w₀.1 < S_base.slabCut (k₀ + 1) - 1 / 16
        rw [hw₀_r]; dsimp [r_mid]; constructor <;> linarith
      have hWnbd_nw : ∀ w ∈ W_nbd, ∀ j : ℕ, S_base.δ_wall j < |S_base.r_sm w.1 - S_base.slabCut j| := by
        intro w hw j
        have hδ_le : S_base.δ_wall j ≤ 1 / 16 := (S_base.δ_wall_bounds j).2
        by_cases hj : j ≤ k₀
        · have hle : S_base.slabCut j ≤ S_base.slabCut k₀ := S_base.slabCut_strictMono.monotone hj
          have hpos : 0 < S_base.r_sm w.1 - S_base.slabCut j := by linarith [hw.1]
          rw [abs_of_pos hpos]; linarith [hw.1]
        · have hge : S_base.slabCut (k₀ + 1) ≤ S_base.slabCut j := S_base.slabCut_strictMono.monotone (by omega)
          have hneg : S_base.r_sm w.1 - S_base.slabCut j < 0 := by linarith [hw.2]
          rw [abs_of_neg hneg]; linarith [hw.2]
      have hWnbd_O1 : W_nbd ⊆ slabO1 S_base.r_sm S_base.slabCut (k₀ + 1) := fun w hw =>
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      let η_b : ℝ := min ((S_base.F_self w₀.1 - (-(1 / 2 : ℝ))) / 4) (((11 / 2 : ℝ) - S_base.F_self w₀.1) / 4)
      have hηb_pos : 0 < η_b := lt_min (by linarith [(S_base.F_self_int_bounds w₀).1])
        (by linarith [(S_base.F_self_int_bounds w₀).2])
      obtain ⟨e, R, ρ, d, _, K_b, g_b, Y_b, hR, hρ, hd, _, _, hbox, _, _, _, hKeq, hK_cpt, hKW,
          hg_sm, hg_out, hY_out, _, _, hcritBall, hvals_b, hChart2, hChart3, hMorse_b, hnn_b, hpos_b, _⟩ :=
        exists_local_23_birth_in_regular_open_5d S_base.F_self_smooth_int S_base.X_self_nn S_base.X_self_pos
          ((S_base.X_self_pos w₀).mpr (hEx w₀)) hWnbd_open hw₀_W hηb_pos
      let p₂ : CappedInterior U := e.symm (localBirth23_p2 d)
      let p₃ : CappedInterior U := e.symm (localBirth23_p3 d)
      have hp₂_ball : localBirth23_p2 d ∈ Metric.ball (0 : Euc5) (R / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖localBirth23_p2 d‖ ^ 2 = (3 * d / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p2]
        nlinarith [norm_nonneg (localBirth23_p2 d)]
      have hp₃_ball : localBirth23_p3 d ∈ Metric.ball (0 : Euc5) (R / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖localBirth23_p3 d‖ ^ 2 = (3 * d / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p3]
        nlinarith [norm_nonneg (localBirth23_p3 d)]
      have hp₂_K : p₂ ∈ K_b := by
        rw [hKeq]; exact ⟨localBirth23_p2 d, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp₂_ball), rfl⟩
      have hp₃_K : p₃ ∈ K_b := by
        rw [hKeq]; exact ⟨localBirth23_p3 d, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp₃_ball), rfl⟩
      have hp₂_crit : IsCriticalPt 5 g_b p₂ :=
        (hcritBall _ (Metric.ball_subset_ball (by linarith : R / 2 ≤ R) hp₂_ball)).mpr (Or.inl rfl)
      have hp₃_crit : IsCriticalPt 5 g_b p₃ :=
        (hcritBall _ (Metric.ball_subset_ball (by linarith : R / 2 ≤ R) hp₃_ball)).mpr (Or.inr rfl)
      have hp23_lt : g_b p₂ < g_b p₃ := hvals_b.2.1
      have hp23_ne : p₂ ≠ p₃ := fun h => hp23_lt.ne (congrArg g_b h)
      have hgb_crit : {w : CappedInterior U | IsCriticalPt 5 g_b w} = ({p₂, p₃} : Set (CappedInterior U)) := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hw
          by_cases hwK : w ∈ K_b
          · rw [hKeq] at hwK; rcases hwK with ⟨y, hy, rfl⟩
            exact ((hcritBall y (Metric.closedBall_subset_ball (by linarith : 3 * R / 4 < R) hy)).mp hw).imp
              (congrArg e.symm) (congrArg e.symm)
          · have hev : g_b =ᶠ[𝓝 w] S_base.F_self ∘ Subtype.val :=
              Filter.eventually_of_mem (hK_cpt.isClosed.isOpen_compl.mem_nhds hwK) fun z hz => hg_out z hz
            exact False.elim (hEx w ((isCriticalPt_congr_of_eventuallyEq hev).mp hw))
        · rintro (rfl | rfl); exacts [hp₂_crit, hp₃_crit]
      have hgb_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g_b w ∧ g_b w < 11 / 2 := by
        have hη1 : η_b ≤ (S_base.F_self w₀.1 - (-(1 / 2 : ℝ))) / 4 := min_le_left _ _
        have hη2 : η_b ≤ ((11 / 2 : ℝ) - S_base.F_self w₀.1) / 4 := min_le_right _ _
        have hvb : S_base.F_self w₀.1 - η_b < g_b p₂ ∧ g_b p₂ < g_b p₃ ∧ g_b p₃ < S_base.F_self w₀.1 + η_b := hvals_b
        intro w
        by_cases hwK : w ∈ K_b
        · constructor
          · obtain ⟨z, hz, hmin⟩ := hK_cpt.exists_isMinOn ⟨w, hwK⟩ hg_sm.continuous.continuousOn
            have hzlo : -(1 / 2 : ℝ) < g_b z := by
              by_contra! hzbad
              have hm : ∀ x : CappedInterior U, g_b z ≤ g_b x := fun x => by
                by_cases hx : x ∈ K_b
                · exact hmin hx
                · rw [hg_out x hx]; exact hzbad.trans (S_base.F_self_int_bounds x).1.le
              have hloc : IsLocalMin (localRep 5 g_b z) (extChartAt (𝓘(ℝ, Euc5)) z z) :=
                Filter.Eventually.of_forall fun y => by
                  change g_b ((chartAt Euc5 z).symm (chartAt Euc5 z z)) ≤ g_b ((chartAt Euc5 z).symm y)
                  rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]; exact hm _
              have hc : IsCriticalPt 5 g_b z :=
                (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
              have hmem : z ∈ ({p₂, p₃} : Set (CappedInterior U)) := by rw [← hgb_crit]; exact hc
              rcases hmem with rfl | rfl <;> linarith [hvb.1, hvb.2.1, hvb.2.2]
            exact hzlo.trans_le (hmin hwK)
          · obtain ⟨z, hz, hmax⟩ := hK_cpt.exists_isMaxOn ⟨w, hwK⟩ hg_sm.continuous.continuousOn
            have hzhi : g_b z < 11 / 2 := by
              by_contra! hzbad
              have hm : ∀ x : CappedInterior U, g_b x ≤ g_b z := fun x => by
                by_cases hx : x ∈ K_b
                · exact hmax hx
                · rw [hg_out x hx]; exact (S_base.F_self_int_bounds x).2.le.trans hzbad
              have hloc : IsLocalMax (localRep 5 g_b z) (extChartAt (𝓘(ℝ, Euc5)) z z) :=
                Filter.Eventually.of_forall fun y => by
                  change g_b ((chartAt Euc5 z).symm y) ≤ g_b ((chartAt Euc5 z).symm (chartAt Euc5 z z))
                  rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]; exact hm _
              have hc : IsCriticalPt 5 g_b z :=
                (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
              have hmem : z ∈ ({p₂, p₃} : Set (CappedInterior U)) := by rw [← hgb_crit]; exact hc
              rcases hmem with rfl | rfl <;> linarith [hvb.1, hvb.2.1, hvb.2.2]
            exact (hmax hwK).trans_lt hzhi
        · rw [hg_out w hwK]; exact S_base.F_self_int_bounds w
      let F_born : CappedCylinder U → ℝ := fun z =>
        if hz : z ∈ CappedInterior U then g_b ⟨z, hz⟩ else S_base.F_self z
      have hFborn_int : ∀ w : CappedInterior U, F_born w.1 = g_b w := fun w => by
        dsimp only [F_born]; exact dite_eq_left w.2
      have hFborn_comp : (F_born ∘ Subtype.val : CappedInterior U → ℝ) = g_b := funext hFborn_int
      have hFborn_out : ∀ z : CappedCylinder U, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K_b →
          F_born z = S_base.F_self z := fun z hz => by
        by_cases hint : z ∈ CappedInterior U
        · dsimp only [F_born]; rw [dite_eq_left hint]
          exact hg_out ⟨z, hint⟩ fun hw => hz ⟨⟨z, hint⟩, hw, rfl⟩
        · dsimp only [F_born]; exact dite_eq_right hint
      have hFborn_cont : Continuous F_born := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hint : z ∈ CappedInterior U
        · have hco : ContinuousOn F_born (CappedInterior U) := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hEq : (CappedInterior U).domRestrict F_born = g_b := funext hFborn_int
            rw [hEq]; exact hg_sm.continuous
          exact hco.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
        · have hnotK : z ∉ Subtype.val '' K_b := by rintro ⟨w, _, rfl⟩; exact hint w.2
          exact S_base.F_self_continuous.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(Subtype.val '' K_b)ᶜ, (hK_cpt.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds hnotK,
              fun y hy => (hFborn_out y hy).symm⟩)
      have hY_walls : HasAlternatingWallSigns S_base.r_sm S_base.slabCut S_base.δ_wall true Y_b := by
        have heq : ∀ (j : ℕ) (w : CappedInterior U), |S_base.r_sm w.1 - S_base.slabCut j| ≤ S_base.δ_wall j →
            Y_b.lieDeriv (S_base.r_sm ∘ Subtype.val) w = S_base.X_self.lieDeriv (S_base.r_sm ∘ Subtype.val) w := fun j w hw => by
          have hnotK : w ∉ K_b := fun hK => not_lt_of_ge hw (hWnbd_nw w (hKW hK) j)
          change mfderivReal 5 (S_base.r_sm ∘ Subtype.val) w (Y_b.toFun w) = _
          rw [hY_out w hnotK]; rfl
        exact ⟨fun j w hw => by rw [heq (2 * j) w hw]; exact S_base.X_self_walls.1 j w hw,
          fun j w hw => by rw [heq (2 * j + 1) w hw]; exact S_base.X_self_walls.2 j w hw⟩
      let idx_b : CappedInterior U → Fin 6 := fun w => if w = p₂ then 2 else 3
      have hidx_p₂ : idx_b p₂ = 2 := by simp [idx_b]
      have hidx_p₃ : idx_b p₃ = 3 := by simp [idx_b, hp23_ne.symm]
      let critSet : Set (CappedInterior U) := {p₂, p₃}
      have hcrit_fin : ∀ j : ℕ, (critSet ∩ {w | S_base.r_sm w.1 ≤ S_base.slabCut j}).Finite := fun _ =>
        ((Set.finite_singleton p₃).insert p₂).subset Set.inter_subset_left
      have hcrit_nw : ∀ q ∈ critSet, ∀ j : ℕ, S_base.δ_wall j < |S_base.r_sm q.1 - S_base.slabCut j| := by
        rintro q (rfl | rfl) j
        · exact hWnbd_nw p₂ (hKW hp₂_K) j
        · exact hWnbd_nw p₃ (hKW hp₃_K) j
      let st_b : WallTrappedMorseState S_base.r_sm S_base.slabCut S_base.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet idx_b :=
        WallTrappedMorseState.mk F_born Y_b hFborn_cont
          (fun x => Or.inl (by
            have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
              have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
            rw [show F_born (cappedBottom U x) = S_base.F_self (cappedBottom U x) by dsimp [F_born]; exact dite_eq_right hnot,
              S_base.F_self_bot]))
          (fun u => Or.inr (by
            have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
              have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
            rw [show F_born (cappedTop U u) = S_base.F_self (cappedTop U u) by dsimp [F_born]; exact dite_eq_right hnot,
              S_base.F_self_top]))
          (fun w => by rw [hFborn_int]; exact hgb_bounds w)
          (by rw [hFborn_comp]; exact hg_sm)
          (by rw [hFborn_comp]; exact hMorse_b S_base.F_self_isMorse)
          (by rw [hFborn_comp]; exact hgb_crit)
          (fun q hq => by
            rcases hq with rfl | rfl
            · obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hChart2
              rw [hidx_p₂]; exact ⟨φ, h1, h2, h3, h4, fun y hy => by rw [hFborn_int, hFborn_int]; exact h5 y hy⟩
            · obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hChart3
              rw [hidx_p₃]; exact ⟨φ, h1, h2, h3, h4, fun y hy => by rw [hFborn_int, hFborn_int]; exact h5 y hy⟩)
          (fun _ q₁ hq₁ q₂ hq₂ hEq => by
            change F_born q₁.1 = F_born q₂.1 at hEq
            rw [hFborn_int, hFborn_int] at hEq
            rcases hq₁.1 with rfl | rfl <;> rcases hq₂.1 with rfl | rfl
            · rfl
            · exact (hp23_lt.ne hEq).elim
            · exact (hp23_lt.ne hEq.symm).elim
            · rfl)
          (by rw [hFborn_comp]; exact hnn_b)
          (by rw [hFborn_comp]; exact hpos_b)
          hY_walls
      -- Helper: move `p₂` into `(2 + 1/16, 2 + 1/8)` and `p₃` into `(3 - 1/8, 3 - 1/16)`!
      -- Notice `p₂, p₃ ∈ slabO1 (k₀ + 1)`, and `idx_b p₂ = 2 ≤ 3 = idx_b p₃`.
      have hp₂_O1 : p₂ ∈ slabO1 S_base.r_sm S_base.slabCut (k₀ + 1) := hWnbd_O1 (hKW hp₂_K)
      have hp₃_O1 : p₃ ∈ slabO1 S_base.r_sm S_base.slabCut (k₀ + 1) := hWnbd_O1 (hKW hp₃_K)
      -- Step A: First move `p₃` UP if `g_b p₃ < 3 - 1/16`, OR move `p₂` DOWN if `2 + 1/16 < g_b p₂`!
      -- Actually: first move `p₃` into `(3 - 1/8, 3 - 1/16)` if `g_b p₃ < 3 - 1/16` (moving UP has `idx q ≤ 3` ALWAYS!),
      -- or if `3 - 1/16 ≤ g_b p₃` and `g_b p₂ < 3 - 1/8`, move `p₃` DOWN (no crit in `(3 - 1/8, g_b p₃)`!).
      -- Simplest 2-step order:
      -- Step 1: move `p₂` DOWN if `2 + 1/16 < g_b p₂` (index `2 ≤ idx q` ALWAYS!), or stay if `g_b p₂ ≤ 2 + 1/16`.
      -- After Step 1, `st₁.F p₂.1 < 2 + 1/8 < 3 - 1/8` ALWAYS!
      -- Step 2: move `p₃` into `(3 - 1/8, 3 - 1/16)` (up if `< 3 - 1/16`, down if `≥ 3 - 1/16` — `p₂` is strictly below `3 - 1/8`!).
      -- Step 3: if `st₂.F p₂.1 ≤ 2 + 1/16`, move `p₂` UP into `(2 + 1/16, 2 + 1/8)` (`p₃` is strictly above `3 - 1/8 > 2 + 1/8`!).
      have hstep1 : ∃ (st₁ : WallTrappedMorseState S_base.r_sm S_base.slabCut S_base.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet idx_b)
          (Kf₁ Kx₁ : Set (CappedInterior U)),
          IsCompact Kf₁ ∧ IsCompact Kx₁ ∧
          (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf₁ → (WallTrappedMorseState.F st₁) z = (WallTrappedMorseState.F st_b) z) ∧
          (∀ w ∉ Kx₁, (WallTrappedMorseState.X st₁).toFun w = (WallTrappedMorseState.X st_b).toFun w) ∧
          (WallTrappedMorseState.F st₁) p₂.1 < 2 + 1 / 8 := by
        by_cases hlt : (WallTrappedMorseState.F st_b) p₂.1 < 2 + 1 / 8
        · exact ⟨st_b, ∅, ∅, isCompact_empty, isCompact_empty, fun _ _ => rfl, fun _ _ => rfl, hlt⟩
        · obtain ⟨st₁, Kf₁, Kx₁, hKf₁, _, hKx₁, _, hFo, hXo, hp2in, _⟩ :=
            move_single_crit_down_wallTrapped S_base.r_sm_continuous S_base.r_sm_proper S_base.r_sm_smooth_int
              S_base.slabCut_step (fun j => (S_base.δ_wall_bounds j).1) (fun j => (S_base.δ_wall_bounds j).2)
              hcrit_fin hcrit_nw st_b (k₀ + 1) p₂ (Or.inl rfl) hp₂_O1
              (lo := 2 + 1 / 16) (hi := 2 + 1 / 8) (by norm_num) (by norm_num) (by norm_num)
              (by linarith) (fun q hq _ _ => by
                rw [hidx_p₂]; rcases hq.1 with rfl | rfl
                · rw [hidx_p₂]
                · rw [hidx_p₃]; omega)
          exact ⟨st₁, Kf₁, Kx₁, hKf₁, hKx₁, hFo, hXo, hp2in.2⟩
      obtain ⟨st₁, Kf₁, Kx₁, hKf₁, hKx₁, hFo₁, hXo₁, hp2_lt₁⟩ := hstep1
      have hstep2 : ∃ (st₂ : WallTrappedMorseState S_base.r_sm S_base.slabCut S_base.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet idx_b)
          (Kf₂ Kx₂ : Set (CappedInterior U)),
          IsCompact Kf₂ ∧ IsCompact Kx₂ ∧
          (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf₂ → (WallTrappedMorseState.F st₂) z = (WallTrappedMorseState.F st₁) z) ∧
          (∀ w ∉ Kx₂, (WallTrappedMorseState.X st₂).toFun w = (WallTrappedMorseState.X st₁).toFun w) ∧
          (WallTrappedMorseState.F st₂) p₃.1 ∈ Set.Ioo (3 - 1 / 8 : ℝ) (3 - 1 / 16) ∧
          (WallTrappedMorseState.F st₂) p₂.1 = (WallTrappedMorseState.F st₁) p₂.1 := by
        by_cases hlt : (WallTrappedMorseState.F st₁) p₃.1 < 3 - 1 / 16
        · obtain ⟨st₂, Kf₂, Kx₂, hKf₂, _, hKx₂, _, hFo, hXo, hp3in, hoth⟩ :=
            move_single_crit_up_wallTrapped S_base.r_sm_continuous S_base.r_sm_proper S_base.r_sm_smooth_int
              S_base.slabCut_step (fun j => (S_base.δ_wall_bounds j).1) (fun j => (S_base.δ_wall_bounds j).2)
              hcrit_fin hcrit_nw st₁ (k₀ + 1) p₃ (Or.inr rfl) hp₃_O1
              (lo := 3 - 1 / 8) (hi := 3 - 1 / 16) (by norm_num) (by norm_num) (by norm_num)
              hlt (fun q hq _ _ => by
                rw [hidx_p₃]; rcases hq.1 with rfl | rfl
                · rw [hidx_p₂]; omega
                · rw [hidx_p₃])
          exact ⟨st₂, Kf₂, Kx₂, hKf₂, hKx₂, hFo, hXo, hp3in, hoth p₂ (Or.inl rfl) hp23_ne⟩
        · obtain ⟨st₂, Kf₂, Kx₂, hKf₂, _, hKx₂, _, hFo, hXo, hp3in, hoth⟩ :=
            move_single_crit_down_wallTrapped S_base.r_sm_continuous S_base.r_sm_proper S_base.r_sm_smooth_int
              S_base.slabCut_step (fun j => (S_base.δ_wall_bounds j).1) (fun j => (S_base.δ_wall_bounds j).2)
              hcrit_fin hcrit_nw st₁ (k₀ + 1) p₃ (Or.inr rfl) hp₃_O1
              (lo := 3 - 1 / 8) (hi := 3 - 1 / 16) (by norm_num) (by norm_num) (by norm_num)
              (by linarith) (fun q hq h1 h2 => by
                rcases hq.1 with rfl | rfl
                · linarith
                · exact (lt_irrefl _ h2).elim)
          exact ⟨st₂, Kf₂, Kx₂, hKf₂, hKx₂, hFo, hXo, hp3in, hoth p₂ (Or.inl rfl) hp23_ne⟩
      obtain ⟨st₂, Kf₂, Kx₂, hKf₂, hKx₂, hFo₂, hXo₂, hp3_in₂, hp2_eq₂⟩ := hstep2
      have hstep3 : ∃ (st₃ : WallTrappedMorseState S_base.r_sm S_base.slabCut S_base.δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet idx_b)
          (Kf₃ Kx₃ : Set (CappedInterior U)),
          IsCompact Kf₃ ∧ IsCompact Kx₃ ∧
          (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf₃ → (WallTrappedMorseState.F st₃) z = (WallTrappedMorseState.F st₂) z) ∧
          (∀ w ∉ Kx₃, (WallTrappedMorseState.X st₃).toFun w = (WallTrappedMorseState.X st₂).toFun w) ∧
          (WallTrappedMorseState.F st₃) p₂.1 ∈ Set.Ioo (2 + 1 / 16 : ℝ) (2 + 1 / 8) ∧
          (WallTrappedMorseState.F st₃) p₃.1 = (WallTrappedMorseState.F st₂) p₃.1 := by
        obtain ⟨st₃, Kf₃, Kx₃, hKf₃, _, hKx₃, _, hFo, hXo, hp2in, hoth⟩ :=
          move_single_crit_up_wallTrapped S_base.r_sm_continuous S_base.r_sm_proper S_base.r_sm_smooth_int
            S_base.slabCut_step (fun j => (S_base.δ_wall_bounds j).1) (fun j => (S_base.δ_wall_bounds j).2)
            hcrit_fin hcrit_nw st₂ (k₀ + 1) p₂ (Or.inl rfl) hp₂_O1
            (lo := 2 + 1 / 16) (hi := 2 + 1 / 8) (by norm_num) (by norm_num) (by norm_num)
            (by rw [hp2_eq₂]; exact hp2_lt₁) (fun q hq h1 h2 => by
              rcases hq.1 with rfl | rfl
              · exact (lt_irrefl _ h1).elim
              · linarith [hp3_in₂.1])
        exact ⟨st₃, Kf₃, Kx₃, hKf₃, hKx₃, hFo, hXo, hp2in, hoth p₃ (Or.inr rfl) hp23_ne.symm⟩
      obtain ⟨st₃, Kf₃, Kx₃, hKf₃, hKx₃, hFo₃, hXo₃, hp2_in₃, hp3_eq₃⟩ := hstep3
      -- Package `st₃` into `(S₀, C₀)` via `mkWallTrappedSelfIndexedOfInteriorEdit_5d`!
      let g₃ : CappedInterior U → ℝ := (WallTrappedMorseState.F st₃) ∘ Subtype.val
      have hcrit₃ (w : CappedInterior U) : IsCriticalPt 5 g₃ w ↔ w ∈ critSet :=
        Set.ext_iff.mp (WallTrappedMorseState.crit_eq st₃) w
      have hfin₃ (j : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g₃ w ∧ S_base.r_sm w.1 ≤ S_base.slabCut j}.Finite :=
        (hcrit_fin j).subset fun _ hw => ⟨(hcrit₃ _).mp hw.1, hw.2⟩
      have hidx₃ (w : CappedInterior U) (hw : IsCriticalPt 5 g₃ w) :
          ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
            w ∈ φ'.source → φ' w = 0 →
            ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
            ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
            (∀ y ∈ φ'.target, g₃ (φ'.symm y) = g₃ w + morseQuad k' 5 y) →
            k' = (idx_b w).1 := by
        intro k' hk' φ' h1 h2 h3 h4 h5
        obtain ⟨k_u, _, huniq, _⟩ := morse_critical_point_chart_and_index (WallTrappedMorseState.g_sm st₃)
          (WallTrappedMorseState.g_morse st₃) w hw
        obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := (WallTrappedMorseState.chart_ex st₃) w ((hcrit₃ w).mp hw)
        have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
        have h2_eq := huniq (idx_b w).1 (Nat.le_of_lt_succ (idx_b w).2) φ₀ hw0 hφ0w
          (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
        omega
      have hself₃ (w : CappedInterior U) (hw : IsCriticalPt 5 g₃ w) :
          g₃ w ∈ Set.Ioo (((idx_b w).1 : ℝ) - 1 / 4) (((idx_b w).1 : ℝ) + 1 / 4) := by
        rcases (hcrit₃ w).mp hw with rfl | rfl
        · rw [hidx_p₂]; change (WallTrappedMorseState.F st₃) p₂.1 ∈ _
          exact ⟨by norm_num; linarith [hp2_in₃.1], by norm_num; linarith [hp2_in₃.2]⟩
        · rw [hidx_p₃]; change (WallTrappedMorseState.F st₃) p₃.1 ∈ _
          rw [hp3_eq₃]; exact ⟨by norm_num; linarith [hp3_in₂.1], by norm_num; linarith [hp3_in₂.2]⟩
      let K_all : Unit → Set (CappedInterior U) := fun _ => K_b ∪ Kf₁ ∪ Kx₁ ∪ Kf₂ ∪ Kx₂ ∪ Kf₃ ∪ Kx₃
      have hKall_cpt : ∀ i : Unit, IsCompact (K_all i) := fun _ =>
        (((((hK_cpt.union hKf₁).union hKx₁).union hKf₂).union hKx₂).union hKf₃).union hKx₃
      have hKall_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_all i) :=
        locallyFinite_of_finite _
      have hg₃_out : ∀ w : CappedInterior U, (∀ i : Unit, w ∉ K_all i) → g₃ w = S_base.F_self w.1 := fun w hw => by
        have hw' := hw ()
        have hnot_Kf3 : w.1 ∉ Subtype.val '' Kf₃ := by rintro ⟨z, hz, hEq⟩; exact hw' (Or.inl (Or.inr (Subtype.ext hEq ▸ hz)))
        have hnot_Kf2 : w.1 ∉ Subtype.val '' Kf₂ := by rintro ⟨z, hz, hEq⟩; exact hw' (Or.inl (Or.inl (Or.inl (Or.inr (Subtype.ext hEq ▸ hz)))))
        have hnot_Kf1 : w.1 ∉ Subtype.val '' Kf₁ := by rintro ⟨z, hz, hEq⟩; exact hw' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Subtype.ext hEq ▸ hz)))))))
        have hnot_Kb : w.1 ∉ Subtype.val '' K_b := by rintro ⟨z, hz, hEq⟩; exact hw' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Subtype.ext hEq ▸ hz)))))))
        change (WallTrappedMorseState.F st₃) w.1 = S_base.F_self w.1
        rw [hFo₃ w.1 hnot_Kf3, hFo₂ w.1 hnot_Kf2, hFo₁ w.1 hnot_Kf1]
        exact hFborn_out w.1 hnot_Kb
      let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S_base C_base K_all hKall_cpt hKall_lf
        g₃ (WallTrappedMorseState.X st₃) idx_b
        (WallTrappedMorseState.g_sm st₃) hg₃_out (WallTrappedMorseState.F_int_bounds st₃)
        (WallTrappedMorseState.g_morse st₃) hfin₃ (fun w hw => hcrit_nw w ((hcrit₃ w).mp hw))
        hidx₃ hself₃ (WallTrappedMorseState.X_nn st₃) (WallTrappedMorseState.X_pos st₃) (WallTrappedMorseState.X_walls st₃)
      let S₀ := built.1.1
      let C₀ : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
      obtain ⟨_, _, _, _, _, hF₀, _, hidx₀⟩ := built.2
      have hNo05₀ : W2No05 S₀.toBoundedSpread := fun w hw => by
        change (S₀.critIdx w).1 ≠ 0 ∧ (S₀.critIdx w).1 ≠ 5
        change IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) w at hw
        rw [hidx₀]; rw [hF₀] at hw
        rcases (hcrit₃ w).mp hw with rfl | rfl
        · rw [hidx_p₂]; omega
        · rw [hidx_p₃]; omega
      have hp₂_crit₀ : IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p₂ := by
        rw [hF₀]; exact (hcrit₃ p₂).mpr (Or.inl rfl)
      have hp₂_off : S₀.F_self p₂.1 ≠ ((S₀.critIdx p₂).1 : ℝ) := by
        have hEv : S₀.F_self p₂.1 = g₃ p₂ := congrFun hF₀ p₂
        rw [hEv, hidx₀, hidx_p₂]
        change (WallTrappedMorseState.F st₃) p₂.1 ≠ ((2 : ℕ) : ℝ)
        norm_num; linarith [hp2_in₃.1]
      exact ⟨S₀, C₀, p₂, hNo05₀, hp₂_crit₀, hp₂_off⟩
  obtain ⟨S₀, C₀, p, hNo05₀, hp_crit₀, hp_off₀⟩ := hOff_ex
  obtain ⟨T, CT, hW, hr, hcut, hwall, hidx, hcrit, hSame⟩ := w2_sameLevel_of_wallTrapped_A5 S₀ C₀ hNo05₀
  have hp_critT : IsCriticalPt 5 (T.F_self ∘ Subtype.val) p := (hcrit p).mpr hp_crit₀
  exact ⟨S₀, C₀, T, CT, p, hNo05₀, hp_crit₀, hp_off₀, hW, hr, hcut, hwall, hidx, hp_critT,
    hSame p hp_critT, hSame⟩

#print axioms w2_wallTrapped_sameLevel_A5_nonvacuous

end Poincare4DModern.Outer
