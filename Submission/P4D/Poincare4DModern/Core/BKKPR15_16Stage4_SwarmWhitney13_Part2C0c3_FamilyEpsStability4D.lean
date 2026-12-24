import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c2_SymPairBuilders4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0c3) — Family Small-`ε` Stability Engine

Assembles the uniform positive family `ε_stab : fb.B.S3.S.κ → ℝ` (`≤ min (1 / 64) (ηM_sym k / 2)`)
yielding `SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph` for every `0 < ε k ≤ ε_stab k`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FamilyEpsStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Main Family Small-`ε` Stability Engine**:
Computes a positive family `ε_stab : fb.B.S3.S.κ → ℝ` (`≤ min (1/64) (ηM_sym k / 2)`) such that
ANY `ε` (`0 < ε k ≤ ε_stab k`) and ANY `SwarmV5FinalSymSphereFamily ... ε` satisfies
`SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph`! -/
theorem swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) :
    ∃ ε_stab : fb.B.S3.S.κ → ℝ,
      (∀ k, 0 < ε_stab k ∧ ε_stab k ≤ min (1 / 64) (pre.ηM_sym k / 2)) ∧
      ∀ (ε : fb.B.S3.S.κ → ℝ), (∀ k, 0 < ε k) → (∀ k, ε k ≤ ε_stab k) →
        ∀ (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
        SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph := by
  classical
  let κ := fb.B.S3.S.κ
  let Obs := fb.B.S3.pkg.bodyObstacle_v4
  have hObs_cl : IsClosed Obs := swarmW13_part2C_isClosed_bodyObs fb
  let η_loc : ControlRadius := chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)
  let rM : ℝ := Real.sqrt (1 / 2)
  have hrM_sq : rM ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hrM_lt1 : rM < 1 := by nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hM_bij : ∀ k s p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW13_part2C_Mdisc pre k s).extMap (handleToEuc4 p)) ∘
        (swarmW13_part2C_Mdisc pre k s).extMap) (handleToEuc4 p)) := fun k s p => by
    cases s; exact pre.MA_par_bij k p; exact pre.MB_par_bij k p
  have hM_obs : ∀ k s (u : ClosedD2), (swarmW13_part2C_Mdisc pre k s).core u ∉ Obs := fun k s u hm =>
    Set.disjoint_left.mp (swarmW13_part2C_Mpar_disj_bodyObs fb pre k)
      (by cases s; exact Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩)
          exact Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩)) hm
  have hMU_tr : ∀ k l s b (u x : ClosedD2), IsManifoldTransverseAt 4
      (discCoreMap4D (swarmW13_part2C_Mdisc pre k s))
      (discCoreMap4D (swarmW13_part2C_Udisc fb l b)) u.1 x.1 := fun k l s b u x hEq => by
    have htr := pre.U_transverse_M_par l k b s x u
    have h0 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mpr
      (by cases b <;> cases s <;> exact htr)
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
    rw [swarmW13_part2C_sign_swap P.orient hEq.symm]; exact h0
  choose hMU_fin hMU_ex using fun (k l : κ) (s b : Bool) =>
    swarmW13_part2C_twoDisc_constOffset_stability_ne (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s) (swarmW13_part2C_Udisc fb l b) (hM_bij k s) hrM_lt1.le le_rfl
      (fun u x hEq => by
        have hi := pre.U_M_par_hit_interior l k b s x u (by cases b <;> cases s <;> exact hEq.symm)
        exact ⟨by nlinarith [norm_nonneg u.1, Real.sqrt_nonneg (1 / 2 : ℝ)], hi.1.trans (by norm_num)⟩)
      (hMU_tr k l s b) (fun u _ _ => hM_obs k s u)
  choose rMU δMU _ hδMU_pos _ hMU_rad hMU_zero hMU_pw hMU_hits hMU_fib using hMU_ex
  choose _ hMMne_ex using fun (k l : κ) (s₁ s₂ : Bool) (hne : (k, s₁) ≠ (l, s₂)) =>
    swarmW13_part2C_twoDisc_constOffset_stability_ne (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s₁) (swarmW13_part2C_Mdisc pre l s₂) (hM_bij k s₁) hrM_lt1.le hrM_lt1.le
      (fun u₁ u₂ hEq => by
        have hi := pre.M_par_hit_interior k l s₁ s₂ u₁ u₂
          (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
          (by cases s₁ <;> cases s₂ <;> exact hEq)
        exact ⟨by nlinarith [norm_nonneg u₁.1, Real.sqrt_nonneg (1 / 2 : ℝ)],
               by nlinarith [norm_nonneg u₂.1, Real.sqrt_nonneg (1 / 2 : ℝ)]⟩)
      (fun u₁ u₂ => by
        have htr := pre.M_par_transverse k l s₁ s₂ u₁ u₂
          (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
        cases s₁ <;> cases s₂ <;> exact htr)
      (fun u₁ _ _ => hM_obs k s₁ u₁)
  choose rMMne δMMne _ hδMMne_pos _ hMMne_rad hMMne_zero hMMne_pw hMMne_hits hMMne_fib using hMMne_ex
  choose _ hMMs_ex using fun (k : κ) (s : Bool) =>
    swarmW13_part2C_twoDisc_constOffset_stability_self (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s) (hM_bij k s) hrM_lt1.le
      (fun u₁ u₂ hne hEq => by
        have hi := pre.M_par_hit_interior k k s s u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h))
          (by cases s <;> exact hEq)
        exact ⟨by nlinarith [norm_nonneg u₁.1, Real.sqrt_nonneg (1 / 2 : ℝ)],
               by nlinarith [norm_nonneg u₂.1, Real.sqrt_nonneg (1 / 2 : ℝ)]⟩)
      (fun u₁ u₂ hne => by
        have htr := pre.M_par_transverse k k s s u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h))
        cases s <;> exact htr)
      (fun u₁ _ _ _ => hM_obs k s u₁)
  choose rMMs δMMs _ hδMMs_pos _ hMMs_rad hMMs_disj hMMs_zero hMMs_pw hMMs_hits hMMs_fib using hMMs_ex
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union
      ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Metric.closedBall_subset_ball (by norm_num))))
  let NearU (k : κ) : Set κ :=
    {l | (((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing) ∩
        pre.closedEnvelope k).Nonempty}
  have hNearU_fin : ∀ k, (NearU k).Finite := fun k =>
    fb.U.transverse_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  let NearM (k : κ) : Set κ := {l | (pre.closedEnvelope l ∩ pre.closedEnvelope k).Nonempty}
  have hNearM_fin : ∀ k, (NearM k).Finite := fun k =>
    pre.env_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  let δPair (k l : κ) : ℝ :=
    min
      (min (if h : (k, false) ≠ (l, false) then min (δMMne k l false false h) (δMMne l k false false h.symm) else 1)
           (if h : (k, false) ≠ (l, true) then min (δMMne k l false true h) (δMMne l k true false h.symm) else 1))
      (min (if h : (k, true) ≠ (l, false) then min (δMMne k l true false h) (δMMne l k false true h.symm) else 1)
           (if h : (k, true) ≠ (l, true) then min (δMMne k l true true h) (δMMne l k true true h.symm) else 1))
  have hδPair_pos : ∀ k l, 0 < δPair k l := fun k l => by
    dsimp only [δPair]
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
      (split_ifs with h; exact lt_min (hδMMne_pos ..) (hδMMne_pos ..); exact zero_lt_one)
  let δU (k l : κ) : ℝ :=
    min (min (δMU k l false false) (δMU k l false true)) (min (δMU k l true false) (δMU k l true true))
  have hδU_pos : ∀ k l, 0 < δU k l := fun k l =>
    lt_min (lt_min (hδMU_pos ..) (hδMU_pos ..)) (lt_min (hδMU_pos ..) (hδMU_pos ..))
  let δ_off (k : κ) : ℝ :=
    min (min (δMMs k false) (δMMs k true))
      (min ((hNearU_fin k).toFinset.fold min (1 : ℝ) (δU k))
           ((hNearM_fin k).toFinset.fold min (1 : ℝ) (δPair k)))
  have hδoff_pos : ∀ k, 0 < δ_off k := fun k =>
    lt_min (lt_min (hδMMs_pos k false) (hδMMs_pos k true))
      (lt_min (swarmW13_part2C_fold_min _ (1 : ℝ) (δU k) zero_lt_one (hδU_pos k)).1
             (swarmW13_part2C_fold_min _ (1 : ℝ) (δPair k) zero_lt_one (hδPair_pos k)).1)
  let ε_stab (k : κ) : ℝ := min (min (1 / 64) (pre.ηM_sym k / 2)) ((pre.ηM_sym k * δ_off k) / 2)
  refine ⟨ε_stab, fun k => ⟨lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
    (half_pos (mul_pos (pre.hηM_pos k) (hδoff_pos k))), min_le_left _ _⟩, ?_⟩
  intro ε hε0 hε_le symFam
  have hε1 : ∀ k, ε k ≤ 1 / 64 := fun k => (hε_le k).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεM : ∀ k, ε k ≤ pre.ηM_sym k / 2 := fun k => (hε_le k).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw_lt : ∀ k σ, ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δ_off k := fun k σ => by
    rw [swarmW13_part2C_symSheetOffset_norm, div_lt_iff₀ (pre.hηM_pos k)]
    have hle : ε k ≤ (pre.ηM_sym k * δ_off k) / 2 := (hε_le k).trans (min_le_right _ _)
    linarith [mul_pos (pre.hηM_pos k) (hδoff_pos k)]
  have hw_lt_s : ∀ k s σ, ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMMs k s :=
    fun k s σ => (hw_lt k σ).trans_le ((min_le_left _ _).trans
      (by cases s; exact min_le_left _ _; exact min_le_right _ _))
  have hw_lt_U : ∀ k l s b σ, l ∈ NearU k →
      ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMU k l s b := fun k l s b σ hl => by
    have h1 : δ_off k ≤ δU k l := (min_le_right _ _).trans ((min_le_left _ _).trans
      ((swarmW13_part2C_fold_min _ (1 : ℝ) (δU k) zero_lt_one (hδU_pos k)).2.2
        l ((hNearU_fin k).mem_toFinset.mpr hl)))
    have h2 : δU k l ≤ δMU k l s b := by
      cases s <;> cases b <;> dsimp only [δU]
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact (hw_lt k σ).trans_le (h1.trans h2)
  have hw_lt_M : ∀ k l s₁ s₂ (hne : (k, s₁) ≠ (l, s₂)) σ, l ∈ NearM k →
      ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMMne k l s₁ s₂ hne :=
    fun k l s₁ s₂ hne σ hl => by
      have h1 : δ_off k ≤ δPair k l := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((swarmW13_part2C_fold_min _ (1 : ℝ) (δPair k) zero_lt_one (hδPair_pos k)).2.2
          l ((hNearM_fin k).mem_toFinset.mpr hl)))
      have h2 : δPair k l ≤ δMMne k l s₁ s₂ hne := by
        cases s₁ <;> cases s₂ <;> dsimp only [δPair]
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by split_ifs; exact min_le_left _ _)
      exact (hw_lt k σ).trans_le (h1.trans h2)
  have hw_lt_M' : ∀ k l s₁ s₂ (hne : (k, s₁) ≠ (l, s₂)) σ, k ∈ NearM l →
      ‖(symSheetOffset (hε0 l) (pre.hηM_pos l) (hεM l) σ : Euc 2)‖ < δMMne k l s₁ s₂ hne :=
    fun k l s₁ s₂ hne σ hk => by
      have h1 : δ_off l ≤ δPair l k := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((swarmW13_part2C_fold_min _ (1 : ℝ) (δPair l) zero_lt_one (hδPair_pos l)).2.2
          k ((hNearM_fin l).mem_toFinset.mpr hk)))
      have h2 : δPair l k ≤ δMMne k l s₁ s₂ hne := by
        cases s₁ <;> cases s₂ <;> dsimp only [δPair]
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
      exact (hw_lt l σ).trans_le (h1.trans h2)
  have hzero_lt : ∀ {c : ℝ}, 0 < c → ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < c :=
    fun hc => by simpa using hc
  let mkUBox (k l : κ) (b : Bool) (hl : l ∈ NearU k) (s : Bool) :
      SwarmW13Part2CSymUBox fb pre k l s b (hε0 k) (hεM k) :=
    let ex := fun σ p₀ => (hMU_hits k l s b _ ⟨0, mem_closedBall_self zero_le_one⟩
      (hw_lt_U k l s b σ hl) (hzero_lt (hδMU_pos k l s b))).2 p₀
    { fin := hMU_fin k l s b
      rB := rMU k l s b
      uU := fun σ p₀ => (ex σ p₀).choose
      xU := fun σ p₀ => (ex σ p₀).choose_spec.choose
      rad := fun p₀ => (hMU_rad k l s b p₀).1
      zeroClear := fun p₀ => (hMU_zero k l s b p₀).1
      pw := hMU_pw k l s b
      sgnNe := fun p₀ => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p₀.2)).mpr (hMU_tr k l s b p₀.1.1 p₀.1.2)
      inU := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.1
      inX := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.1
      eqPt := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.2.1
      sgnEq := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.2.2.1
      capture := fun σ u x hu hfe => by
        obtain ⟨p₀, h1, h2⟩ := (hMU_hits k l s b _ _ (hw_lt_U k l s b σ hl)
          (hzero_lt (hδMU_pos k l s b))).1 u x hu (norm_le_one_of_closedD2 x) hfe
        exact ⟨p₀, (ex σ p₀).choose_spec.choose_spec.2.2.2.2 u x
          (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
      fib := fun p₀ => hMU_fib k l s b p₀ _ _ _
        (hw_lt_U k l s b true hl) (hw_lt_U k l s b false hl) (hzero_lt (hδMU_pos k l s b))
        _ _ (closedD2SegPath _ _)
        (Metric.ball_subset_closedBall (ex true p₀).choose_spec.choose_spec.1)
        (Metric.ball_subset_closedBall (ex false p₀).choose_spec.choose_spec.1)
        (fun t => convex_closedBall _ _
          (Metric.ball_subset_closedBall (ex true p₀).choose_spec.choose_spec.2.1)
          (Metric.ball_subset_closedBall (ex false p₀).choose_spec.choose_spec.2.1)
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
        (by rw [closedD2SegPath_zero]; exact (ex true p₀).choose_spec.choose_spec.2.2.1)
        (by rw [closedD2SegPath_one]; exact (ex false p₀).choose_spec.choose_spec.2.2.1) }
  let mkSBox (k l : κ) (hnm : l ∈ NearM k) (hnm' : k ∈ NearM l) (s₁ s₂ : Bool) :
      SwarmW13Part2CSymSPairBox fb pre k l s₁ s₂ (hε0 k) (hεM k) (hε0 l) (hεM l) :=
    if hks : (k, s₁) = (l, s₂) then by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      let ex := fun σ₁ σ₂ i => (hMMs_hits k s₁ _ _ (hw_lt_s k s₁ σ₁) (hw_lt_s k s₁ σ₂)).2 i
      exact {
        Idx := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (swarmW13_part2C_Mdisc pre k s₁).core p.1 = (swarmW13_part2C_Mdisc pre k s₁).core p.2}
        rB := rMMs k s₁
        pC := Subtype.val
        u1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose
        u2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose
        rad := hMMs_rad k s₁
        selfDisj := fun i _ => ⟨i.2.1, hMMs_disj k s₁ i⟩
        zeroClear := hMMs_zero k s₁
        coreEq := fun i => i.2.2
        sgnNe := fun i => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact i.2.2)).mpr (by
            have ht := pre.M_par_transverse k k s₁ s₁ i.1.1 i.1.2 (fun h => i.2.1 (congrArg (fun z => z.2.2) h))
            cases s₁ <;> exact ht)
        pw := hMMs_pw k s₁
        in1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.1
        in2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.1
        eqPt := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.1
        sgnEq := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.1
        capture := fun σ₁ σ₂ v₁ v₂ hv1 hv2 hne hfe => by
          have hpw : (v₁, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ₁) ≠
              (v₂, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ₂) := fun h => hne (by
            obtain ⟨rfl, hw⟩ := Prod.mk.inj h
            have h1 := congrArg (fun w : ClosedD2 => w.1 1) hw
            have hpos : 0 < ε k / pre.ηM_sym k := div_pos (hε0 k) (pre.hηM_pos k)
            have hσ : σ₁ = σ₂ := by cases σ₁ <;> cases σ₂ <;> simp [symSheetOffset] at h1 ⊢ <;> linarith
            subst hσ; rfl)
          obtain ⟨i, h1, h2⟩ := (hMMs_hits k s₁ _ _ (hw_lt_s k s₁ σ₁) (hw_lt_s k s₁ σ₂)).1 v₁ v₂ hv1 hv2 hpw hfe
          exact ⟨i, (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.2 v₁ v₂
            (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
        fib := fun σ₂ i => hMMs_fib k s₁ i _ _ _
          (hw_lt_s k s₁ true) (hw_lt_s k s₁ false) (hw_lt_s k s₁ σ₂)
          _ _ (closedD2SegPath _ _)
          (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.1)
          (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.1)
          (fun t => convex_closedBall _ _
            (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.2.1)
            (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.2.1)
            (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
          (by rw [closedD2SegPath_zero]; exact (ex true σ₂ i).choose_spec.choose_spec.2.2.1)
          (by rw [closedD2SegPath_one]; exact (ex false σ₂ i).choose_spec.choose_spec.2.2.1) }
    else
      let ex := fun σ₁ σ₂ i => (hMMne_hits k l s₁ s₂ hks _ _
        (hw_lt_M k l s₁ s₂ hks σ₁ hnm) (hw_lt_M' k l s₁ s₂ hks σ₂ hnm')).2 i
      { Idx := {p : ClosedD2 × ClosedD2 |
          (swarmW13_part2C_Mdisc pre k s₁).core p.1 = (swarmW13_part2C_Mdisc pre l s₂).core p.2}
        rB := rMMne k l s₁ s₂ hks
        pC := Subtype.val
        u1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose
        u2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose
        rad := hMMne_rad k l s₁ s₂ hks
        selfDisj := fun _ h => absurd h hks
        zeroClear := hMMne_zero k l s₁ s₂ hks
        coreEq := fun i => i.2
        sgnNe := fun i => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact i.2)).mpr (by
            have ht := pre.M_par_transverse k l s₁ s₂ i.1.1 i.1.2
              (fun h => hks (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
            cases s₁ <;> cases s₂ <;> exact ht)
        pw := hMMne_pw k l s₁ s₂ hks
        in1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.1
        in2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.1
        eqPt := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.1
        sgnEq := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.1
        capture := fun σ₁ σ₂ v₁ v₂ hv1 hv2 _ hfe => by
          obtain ⟨i, h1, h2⟩ := (hMMne_hits k l s₁ s₂ hks _ _
            (hw_lt_M k l s₁ s₂ hks σ₁ hnm) (hw_lt_M' k l s₁ s₂ hks σ₂ hnm')).1 v₁ v₂ hv1 hv2 hfe
          exact ⟨i, (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.2 v₁ v₂
            (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
        fib := fun σ₂ i => hMMne_fib k l s₁ s₂ hks i _ _ _
          (hw_lt_M k l s₁ s₂ hks true hnm) (hw_lt_M k l s₁ s₂ hks false hnm)
          (hw_lt_M' k l s₁ s₂ hks σ₂ hnm') _ _ (closedD2SegPath _ _)
          (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.1)
          (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.1)
          (fun t => convex_closedBall _ _
            (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.2.1)
            (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.2.1)
            (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
          (by rw [closedD2SegPath_zero]; exact (ex true σ₂ i).choose_spec.choose_spec.2.2.1)
          (by rw [closedD2SegPath_one]; exact (ex false σ₂ i).choose_spec.choose_spec.2.2.1) }
  have hFarU : ∀ k l b, l ∉ NearU k → ∀ q x,
      (symFam.sph k).sphere.core q ≠ swarmV5FinalUCore fb l b x := fun k l b hnl q x hEq =>
    hnl ⟨(symFam.sph k).sphere.core q,
      by rw [hEq]; cases b
         · exact Or.inl (Or.inr ((fb.U.meridianA_tubed l).range_core_subset ⟨x, rfl⟩))
         · exact Or.inr ((fb.U.meridianB_tubed l).range_core_subset ⟨x, rfl⟩),
      symFam.framing_sub_env k ((symFam.sph k).sphere.range_core_subset ⟨q, rfl⟩)⟩
  have hFarS : ∀ k l, l ∉ NearM k → ∀ u v, (k, u) ≠ (l, v) →
      (symFam.sph k).sphere.core u ≠ (symFam.sph l).sphere.core v :=
    fun k l hnl u v hne hEq => hnl (swarmW13_part2C_hitS_caps hε0 hε1 symFam hne hEq).1
  exact {
    sym_transverse_U_caps := fun k l b q x => by
      by_cases hl : l ∈ NearU k
      · exact (swarmW13_part2C_buildU_pair fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)).1 q x
      · intro hEq; exact absurd (by
          rw [← swarmW13_part2C_sphereRefl_eq_core, hEq]; cases b <;> exact discCoreMap4D_eq_core _ x)
          (hFarU k l b hl q x)
    sym_transverse_sym := fun k l => by
      by_cases hnm : l ∈ NearM k
      · have hnm' : k ∈ NearM l := by obtain ⟨m, h1, h2⟩ := hnm; exact ⟨m, h2, h1⟩
        exact (swarmW13_part2C_buildS_pair fb pre hε0 hε1 hεM symFam k l (mkSBox k l hnm hnm')).1
      · intro u v hne hEq
        exact absurd (by rwa [swarmW13_part2C_sphereRefl_eq_core, swarmW13_part2C_sphereRefl_eq_core] at hEq)
          (hFarS k l hnm u v hne)
    sym_pair_fill_U_local := fun k l b => by
      by_cases hl : l ∈ NearU k
      · obtain ⟨_, _, inv, hi, hnf, hloc, _, hfill⟩ :=
          swarmW13_part2C_buildU_pair fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)
        exact ⟨inv, hi, hnf, hloc, hfill⟩
      · exact ⟨id, fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2)⟩
    sym_pair_fill_sym_local := fun k l => by
      by_cases hnm : l ∈ NearM k
      · have hnm' : k ∈ NearM l := by obtain ⟨m, h1, h2⟩ := hnm; exact ⟨m, h2, h1⟩
        obtain ⟨_, inv, hi, hnf, hloc, _, hfill⟩ :=
          swarmW13_part2C_buildS_pair fb pre hε0 hε1 hεM symFam k l (mkSBox k l hnm hnm')
        exact ⟨inv, hi, hnf, hloc, hfill⟩
      · exact ⟨id, fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2)⟩
    sym_U_hits_finite := fun k l b => by
      by_cases hl : l ∈ NearU k
      · exact (swarmW13_part2C_buildU_pair fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)).2.1
      · exact Set.finite_empty.subset fun p hp => False.elim (hFarU k l b hl p.1 p.2 hp)
    sym_pair_fill_U_reflect := fun hnp k l b => by
      by_cases hl : l ∈ NearU k
      · obtain ⟨_, _, inv, hi, hnf, _, hrefl, hfill⟩ :=
          swarmW13_part2C_buildU_pair fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)
        exact ⟨inv, hi, hnf, hrefl hnp, hfill⟩
      · exact ⟨id, fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2)⟩
    sym_pair_fill_sym_reflect := fun hnp k l => by
      by_cases hnm : l ∈ NearM k
      · have hnm' : k ∈ NearM l := by obtain ⟨m, h1, h2⟩ := hnm; exact ⟨m, h2, h1⟩
        obtain ⟨_, inv, hi, hnf, _, hrefl, hfill⟩ :=
          swarmW13_part2C_buildS_pair fb pre hε0 hε1 hεM symFam k l (mkSBox k l hnm hnm')
        exact ⟨inv, hi, hnf, hrefl hnp, hfill⟩
      · exact ⟨id, fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2)⟩ }

end FamilyEpsStability

end Poincare4DModern.Core
