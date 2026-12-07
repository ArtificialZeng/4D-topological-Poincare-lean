import Poincare4DModern.Outer.BKKPR20_Step1_A1_FixedWallCountermodel5D
import Poincare4DModern.Outer.BKKPR20_Step1_FAB3_LeveledTradeAssembly

/-!
# Swarm Adversarial Audit — Frontier #6 (`W2PreparedLeveledTrade5D`)

Machine-checked audit of Step 1B's sole remaining frontier residual
`Poincare4DModern.Outer.W2PreparedLeveledTrade5D`
(`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`) and FAB3's ungated
Step 1B reduction (`Outer/BKKPR20_Step1_FAB3_LeveledTradeAssembly.lean`).

Main compiled results (0 `sorry`, 0 `instance`, standard axioms
`[propext, Classical.choice, Quot.sound]`):
1. `not_w2LocalTradeMove_FAB3`: **Unconditional refutation** `∀ d : ℝ, ¬ W2LocalTradeMove_FAB3 d`.
   FAB3's local-trade hypothesis still requires `T : WallTrappedSelfIndexedStructure` with
   `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut`, so `w2_trade_wallTrapped_from_local_moves`
   derives the already-refuted `W2WallTrappedOneFourTrade5D`, contradicting A1's gated
   `not_w2WallTrappedOneFourTrade5D_A1`.
2. `w2_boundedSpread_replace_r_sm_of_same_Wctrl`: Structural transfer proving that keeping
   `T.r_sm = S.r_sm` in `W2PreparedLeveledTrade5D` imposes **zero** spread obstruction beyond
   `T.Wctrl = S.Wctrl` (any bounded-spread output with `T.Wctrl = S.Wctrl` and unchanged collar
   height transfers verbatim to `T'.r_sm = S.r_sm` with `R_spread' = T.R_spread + 1 / 2`).
3. `w2PreparedLeveledTrade5D_holds_on_A1_mergingChamber_model`: On the exact same-leveled
   merging-chamber radial countermodel of `Accept/A1.lean` (`a1_leveledTrade_input_nonvacuous`,
   which carries an actual index-1 critical point at level `1` and unconditionally refutes
   `W2WallTrappedOneFourTrade5D`), the conclusion of `W2PreparedLeveledTrade5D` **is explicitly
   inhabited** with `T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧
   W2CollarVertical5D C`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Section 1: Unconditional Refutation of FAB3's `W2LocalTradeMove_FAB3` -/

/-- **RED ALERT REFUTATION**: FAB3's Step 1B local-move hypothesis
`W2LocalTradeMove_FAB3 d` (`Outer/BKKPR20_Step1_FAB3_LeveledTradeAssembly.lean:232`) is
**unconditionally false** for every `d : ℝ`, because it still forces
`T : WallTrappedSelfIndexedStructure` with `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut`,
allowing `w2_trade_wallTrapped_from_local_moves` to produce `W2WallTrappedOneFourTrade5D`
and contradicting A1's fixed-wall countermodel `not_w2WallTrappedOneFourTrade5D_A1`. -/
theorem not_w2LocalTradeMove_FAB3 (d : ℝ) : ¬ W2LocalTradeMove_FAB3 d := by
  intro hMove
  apply not_w2WallTrappedOneFourTrade5D_A1
  intro P _ _ _ _ _ _ U hU D eU δ S C _ hNo05 hCap hDist hEnd
  obtain ⟨T, C', hW, hr, hcut, hwall, _, hPure⟩ :=
    w2_trade_wallTrapped_from_local_moves S C hDist hCap hNo05 hEnd d hMove
  exact ⟨T, C', hW, hr, hcut, hwall, hPure⟩

/-! ## Section 2: Exact Metric Equivalence of `T.r_sm = S.r_sm` under `T.Wctrl = S.Wctrl` -/

/-- Replacing `T.r_sm` by `S.r_sm` (when `T.Wctrl = S.Wctrl` and `T.F_self` agrees with
the collar formula with `β = 0` on `C_S.V₀ ∪ C_S.V₁`) preserves `F_self`, `X_self`, `critIdx`,
`W2Pure23`, `W2SameLevel`, and `W2CollarVertical5D`, increasing `R_spread` by at most `1 / 2`.
Hence keeping `T.r_sm = S.r_sm` in `W2PreparedLeveledTrade5D` adds zero spread obstruction
beyond `T.Wctrl = S.Wctrl`. -/
theorem w2_boundedSpread_replace_r_sm_of_same_Wctrl
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_S : CappedBoundaryCollarData5D S)
    (T : BoundedSpreadMorseStructure5D hU D eU δ) (C_T : BoundedSpreadBoundaryCollar5D T)
    (hW : T.Wctrl = S.Wctrl)
    (hPure : W2Pure23 T) (hSame : W2SameLevel T) (hVert : W2CollarVertical5D C_T)
    (hF_col : ∀ w ∈ (C_T.V₀ ∩ C_S.V₀) ∪ (C_T.V₁ ∩ C_S.V₁),
      T.F_self w = 6 * (w.1.2 : ℝ) - 1 / 2) :
    ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T'),
      T'.Wctrl = S.Wctrl ∧ T'.r_sm = S.r_sm ∧ T'.R_spread = T.R_spread + 1 / 2 ∧
      W2Pure23 T' ∧ W2SameLevel T' ∧ W2CollarVertical5D C' := by
  have hr_diff : ∀ w : CappedCylinder U, |S.r_sm w - T.r_sm w| < 1 / 4 := by
    intro w
    have h1 := S.r_sm_close w
    have h2 := T.r_sm_close w
    rw [hW] at h2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  let T' : BoundedSpreadMorseStructure5D hU D eU δ :=
    { Wctrl := S.Wctrl
      r_sm := S.r_sm
      F_self := T.F_self
      X_self := T.X_self
      critIdx := T.critIdx
      R_spread := T.R_spread + 1 / 2
      R_spread_pos := by linarith [T.R_spread_pos]
      r_sm_continuous := S.r_sm_continuous
      r_sm_smooth_int := S.r_sm_smooth_int
      r_sm_close := S.r_sm_close
      r_sm_proper := S.r_sm_proper
      F_self_continuous := T.F_self_continuous
      F_self_bot := T.F_self_bot
      F_self_top := T.F_self_top
      F_self_int_bounds := T.F_self_int_bounds
      F_self_smooth_int := T.F_self_smooth_int
      F_self_isMorse := T.F_self_isMorse
      crit_in_sublevel_finite := fun R => by
        refine (T.crit_in_sublevel_finite (R + 1 / 4)).subset ?_
        rintro w ⟨hc, hle⟩
        have hd := (abs_lt.mp (hr_diff w.1)).1
        exact ⟨hc, by linarith⟩
      critIdx_unique := T.critIdx_unique
      self_indexed := T.self_indexed
      X_self_nn := T.X_self_nn
      X_self_pos := T.X_self_pos
      X_self_spread := fun a b hab γ hγ => by
        have hT := T.X_self_spread a b hab γ hγ
        have hda := hr_diff (γ a).1
        have hdb := hr_diff (γ b).1
        rw [abs_le] at hT ⊢
        rw [abs_lt] at hda hdb
        constructor <;> linarith }
  let C' : BoundedSpreadBoundaryCollar5D T' :=
    { V₀ := C_T.V₀ ∩ C_S.V₀
      V₁ := C_T.V₁ ∩ C_S.V₁
      β := fun _ => 0
      hV₀_open := C_T.hV₀_open.inter C_S.hV₀_open
      hV₁_open := C_T.hV₁_open.inter C_S.hV₁_open
      hV₀₁_disj := C_T.hV₀₁_disj.mono inter_subset_left inter_subset_left
      hM₀_V₀ := fun _ hw => ⟨C_T.hM₀_V₀ hw, C_S.hM₀_V₀ hw⟩
      hM₁_V₁ := fun _ hw => ⟨C_T.hM₁_V₁ hw, C_S.hM₁_V₁ hw⟩
      hV₁_sub := inter_subset_left.trans C_T.hV₁_sub
      hβ_sm := contDiff_const
      hβ_bound := fun _ => by norm_num
      hF_collar := fun w hw => by
        simpa using hF_col w hw
      hr_bot_indep := fun w hw => C_S.hr_bot_indep w hw.2
      hr_top_indep := fun w hw hu => C_S.hr_top_indep w hw.2 hu
      hr_bot_sm := C_S.hr_bot_sm
      hr_top_sm := C_S.hr_top_sm }
  refine ⟨T', C', rfl, rfl, rfl, hPure, hSame, ?_⟩
  intro w hw
  exact hVert w (union_subset_union inter_subset_left inter_subset_left hw)

/-! ## Section 3: Explicit Satisfaction of `W2PreparedLeveledTrade5D`'s Conclusion on A1's Countermodel -/

/-- On `CappedCylinder (Set.univ : Set Euc4)`, any `WallTrappedSelfIndexedStructure` with
`S.Wctrl = a2Euc4Wctrl` (including A1's merging-chamber countermodel!) directly satisfies
the exact conclusion of `W2PreparedLeveledTrade5D` via the vertical Morse function
`F(x, t) = 6 t - 1 / 2` and unit vertical vector field `X = ∂/∂t`, retaining the exact
`T.r_sm = S.r_sm` with `T.R_spread = 1`. -/
theorem w2_leveledTrade_conclusion_of_euc4_wctrl
    (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
    (C_S : CappedBoundaryCollarData5D S)
    (hW : S.Wctrl = a2Euc4Wctrl) :
    ∃ (T : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (C : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C := by
  let Fz : Euc5 → ℝ := fun z => z 4
  have hFz_cd : ContDiff ℝ ∞ Fz :=
    (EuclideanSpace.proj (4 : Fin 5) : Euc5 →L[ℝ] ℝ).contDiff
  have hFz_fderiv : ∀ z : Euc5, fderiv ℝ Fz z = (EuclideanSpace.proj (4 : Fin 5) : Euc5 →L[ℝ] ℝ) :=
    fun z => (EuclideanSpace.proj (4 : Fin 5) : Euc5 →L[ℝ] ℝ).hasFDerivAt.fderiv
  let Vz : Euc5 → Euc5 := fun _ => mkEuc5 0 0 0 0 6
  have hVz_cd : ContDiff ℝ ∞ Vz := contDiff_const
  let X_vert : SmoothVectorField 5 (CappedInterior (Set.univ : Set Euc4)) :=
    a2LiftVF Vz hVz_cd
  have hno_crit : ∀ w : CappedInterior (Set.univ : Set Euc4),
      ¬ IsCriticalPt 5 (a2LiftFun Fz ∘ Subtype.val) w := by
    intro w hc
    rw [a2LiftFun_isCriticalPt_iff hFz_cd w, hFz_fderiv] at hc
    have h1 := congrArg (fun L : Euc5 →L[ℝ] ℝ => L (mkEuc5 0 0 0 0 1)) hc
    simp [mkEuc5] at h1
  have hlie_F : ∀ w : CappedInterior (Set.univ : Set Euc4),
      X_vert.lieDeriv (a2LiftFun Fz ∘ Subtype.val) w = 6 := by
    intro w
    rw [a2LiftVF_lieDeriv_eq hFz_cd hVz_cd w, hFz_fderiv]
    simp [Vz, mkEuc5]
  have hcoord_const : ∀ {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior (Set.univ : Set Euc4)},
      IsPosCollinearCurve X_vert γ a b → (γ b).1.1.1 = (γ a).1.1.1 := by
    intro a b hab γ hγ
    ext i
    let gi : Euc5 → ℝ := fun z => z ⟨i.1, by omega⟩
    have hgi_cd : ContDiff ℝ ∞ gi :=
      (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 5) : Euc5 →L[ℝ] ℝ).contDiff
    have hgi_fderiv : ∀ z : Euc5,
        fderiv ℝ gi z = (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 5) : Euc5 →L[ℝ] ℝ) :=
      fun z => (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 5) : Euc5 →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hgi_val : ∀ w : CappedInterior (Set.univ : Set Euc4),
        (a2LiftFun gi ∘ Subtype.val) w = w.1.1.1 i := by
      intro w
      fin_cases i <;> rfl
    have hcont : ContinuousOn (fun t => (a2LiftFun gi ∘ Subtype.val) (γ t)) (Set.Icc a b) :=
      (a2LiftFun_smooth_int hgi_cd).continuous.comp_continuousOn hγ.1
    have hderiv0 : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun s => (a2LiftFun gi ∘ Subtype.val) (γ s)) 0 t := by
      intro t ht
      obtain ⟨c, _, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ (a2LiftFun_smooth_int hgi_cd) ht
      have hlie0 : X_vert.lieDeriv (a2LiftFun gi ∘ Subtype.val) (γ t) = 0 := by
        rw [a2LiftVF_lieDeriv_eq hgi_cd hVz_cd (γ t), hgi_fderiv]
        fin_cases i <;> simp [Vz, mkEuc5]
      rw [hlie0, mul_zero] at hd
      exact hd
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have hmvt := exists_hasDerivAt_eq_slope (fun s => (a2LiftFun gi ∘ Subtype.val) (γ s))
        (fun _ => (0 : ℝ)) hlt hcont hderiv0
      rcases hmvt with ⟨c, _, hsl⟩
      have hsub : (a2LiftFun gi ∘ Subtype.val) (γ b) - (a2LiftFun gi ∘ Subtype.val) (γ a) = 0 := by
        have hpos : (0 : ℝ) < b - a := sub_pos.mpr hlt
        exact (div_eq_zero_iff.mp hsl.symm).resolve_right hpos.ne'
      rw [← hgi_val (γ b), ← hgi_val (γ a)]
      linarith
  let T : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta :=
    { Wctrl := S.Wctrl
      r_sm := S.r_sm
      F_self := a2LiftFun Fz
      X_self := X_vert
      critIdx := fun _ => 2
      R_spread := 1
      R_spread_pos := zero_lt_one
      r_sm_continuous := S.r_sm_continuous
      r_sm_smooth_int := S.r_sm_smooth_int
      r_sm_close := S.r_sm_close
      r_sm_proper := S.r_sm_proper
      F_self_continuous := a2LiftFun_continuous hFz_cd.continuous
      F_self_bot := fun x => by
        change (mkEuc5 (x 0) (x 1) (x 2) (x 3) (6 * (0 : ℝ) - 1 / 2)) 4 = -(1 / 2 : ℝ)
        simp [mkEuc5]
      F_self_top := fun u => by
        change (mkEuc5 (u.1 0) (u.1 1) (u.1 2) (u.1 3) (6 * (1 : ℝ) - 1 / 2)) 4 = (11 / 2 : ℝ)
        simp [mkEuc5]; norm_num
      F_self_int_bounds := fun w => by
        change -(1 / 2 : ℝ) < 6 * (w.1.1.2 : ℝ) - 1 / 2 ∧
          6 * (w.1.1.2 : ℝ) - 1 / 2 < (11 / 2 : ℝ)
        constructor <;> linarith [w.2.1, w.2.2]
      F_self_smooth_int := a2LiftFun_smooth_int hFz_cd
      F_self_isMorse := fun w _ hc => (hno_crit w hc).elim
      crit_in_sublevel_finite := fun R =>
        Set.finite_empty.subset fun w hw => (hno_crit w hw.1).elim
      critIdx_unique := fun p hp => (hno_crit p hp).elim
      self_indexed := fun w hw => (hno_crit w hw).elim
      X_self_nn := fun w => by rw [hlie_F w]; norm_num
      X_self_pos := fun w => by
        rw [hlie_F w]
        exact ⟨fun _ => hno_crit w, fun _ => by norm_num⟩
      X_self_spread := fun a b hab γ hγ => by
        have hxe := hcoord_const hab hγ
        have h1 := S.r_sm_close (γ a).1
        have h2 := S.r_sm_close (γ b).1
        rw [hW] at h1 h2
        change |S.r_sm (γ a).1 - ‖(γ a).1.1.1‖| < 1 / 8 at h1
        change |S.r_sm (γ b).1 - ‖(γ b).1.1.1‖| < 1 / 8 at h2
        rw [hxe] at h2
        rw [abs_lt] at h1 h2
        rw [abs_le]
        constructor <;> linarith }
  let C : BoundedSpreadBoundaryCollar5D T :=
    { V₀ := C_S.V₀
      V₁ := C_S.V₁
      β := fun _ => 0
      hV₀_open := C_S.hV₀_open
      hV₁_open := C_S.hV₁_open
      hV₀₁_disj := C_S.hV₀₁_disj
      hM₀_V₀ := C_S.hM₀_V₀
      hM₁_V₁ := C_S.hM₁_V₁
      hV₁_sub := C_S.hV₁_sub
      hβ_sm := contDiff_const
      hβ_bound := fun _ => by norm_num
      hF_collar := fun w _ => by
        change 6 * (w.1.2 : ℝ) - 1 / 2 =
          6 * ((w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * 0) - 1 / 2
        ring
      hr_bot_indep := C_S.hr_bot_indep
      hr_top_indep := C_S.hr_top_indep
      hr_bot_sm := C_S.hr_bot_sm
      hr_top_sm := C_S.hr_top_sm }
  refine ⟨T, C, rfl, rfl, fun w hw => (hno_crit w hw).elim,
    fun w hw => (hno_crit w hw).elim, ?_⟩
  intro w _
  exact a2LiftVF_vertical_of_eq hVz_cd rfl

/-- **Disappearance of the Chamber-Merging Obstruction on A1's Countermodel**:
There exists a prepared, same-leveled, cap-free, no-0/5 `WallTrappedSelfIndexedStructure` `S`
on `CappedCylinder (Set.univ : Set Euc4)` that:
1. merges two distinct clopen bottom components inside `slabWindow S 0 0` (so NO pure-2/3
   `WallTrappedSelfIndexedStructure` with `T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut` exists),
2. carries an actual index-1 critical point at exact height `1`, AND
3. **explicitly admits** a `BoundedSpreadMorseStructure5D` `T` and `BoundedSpreadBoundaryCollar5D T`
   satisfying the exact conclusion of `W2PreparedLeveledTrade5D`
   (`T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C`). -/
theorem w2PreparedLeveledTrade5D_holds_on_A1_mergingChamber_model :
    ∃ (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D S),
      (∀ t : HalfLine, a2Euc4Delta t ≤ 1 / 8) ∧
      W2No05 S.toBoundedSpread ∧
      W2CapFreeSlabs5D S ∧
      HasControlledEndPaths5D S.toBoundedSpread 1 ∧
      W2SameLevel S.toBoundedSpread ∧
      (¬ ∃ (T_w : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          a2Euc4EndData a2Euc4Equiv a2Euc4Delta) (_ : CappedBoundaryCollarData5D T_w),
        T_w.r_sm = S.r_sm ∧ T_w.slabCut = S.slabCut ∧ W2Pure23 T_w.toBoundedSpread) ∧
      (∃ (T : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
          a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
        (C : BoundedSpreadBoundaryCollar5D T),
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C) := by
  obtain ⟨S₀, C₀, hW₀, _, hNo05₀, hcap₀, _, p_int, hp_mem, Q, hQ, x, y, hx, hy, hjoin⟩ :=
    exists_fw_countermodel_source_A1
  obtain ⟨S, C, hW, hr, hcut, _, hidx, hcrit, hSame⟩ := w2WallTrappedSameLevel5D_A1 S₀ C₀ hNo05₀
  have hNo05 : W2No05 S.toBoundedSpread := by
    intro q hq
    change IsCriticalPt 5 (S.F_self ∘ Subtype.val) q at hq
    change (S.critIdx q).1 ≠ 0 ∧ (S.critIdx q).1 ≠ 5
    rw [hidx]
    exact hNo05₀ q ((hcrit q).mp hq)
  have hcap : W2CapFreeSlabs5D S := by
    unfold W2CapFreeSlabs5D at hcap₀ ⊢
    rw [hr, hcut]
    exact hcap₀
  have hend : HasControlledEndPaths5D S.toBoundedSpread 1 :=
    w2_tradeCounter_euc4_controlledEndPaths S.toBoundedSpread (hW.trans hW₀)
  have hno_fixed : ¬ ∃ (T_w : WallTrappedSelfIndexedStructure
      (isOpen_univ : IsOpen (Set.univ : Set Euc4)) a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D T_w),
      T_w.r_sm = S.r_sm ∧ T_w.slabCut = S.slabCut ∧ W2Pure23 T_w.toBoundedSpread := by
    rintro ⟨T_w, CT_w, hrw, hcutw, hPurew⟩
    exact w2_no_pure23_same_walls_of_merging_bottom_colors S₀ (by simp) p_int hp_mem
      Q hQ x y hx hy hjoin ⟨T_w, CT_w, hrw.trans hr, hcutw.trans hcut, hPurew⟩
  exact ⟨S, C, a2Euc4Delta_le, hNo05, hcap, hend, hSame, hno_fixed,
    w2_leveledTrade_conclusion_of_euc4_wctrl S C (hW.trans hW₀)⟩

#print axioms Poincare4DModern.Final.not_w2LocalTradeMove_FAB3
#print axioms Poincare4DModern.Final.w2_boundedSpread_replace_r_sm_of_same_Wctrl
#print axioms Poincare4DModern.Final.w2_leveledTrade_conclusion_of_euc4_wctrl
#print axioms Poincare4DModern.Final.w2PreparedLeveledTrade5D_holds_on_A1_mergingChamber_model

end Poincare4DModern.Final
