-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05B_CollarFinalize.lean (sha256 b3cc8a3ef4d36702004693d174e499af99177fa63d9c93b5d1bc789a777aa8a2), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05A_InteriorAssembly

/-!
# Final vertical collar restoration after the directed trades

The interior trading geometry can use the original strict-wall field.
Verticalization need not be imposed on this field before forming the
crossing circles: it can be restored on a separated height region afterward.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

theorem w2_swarm_finalize_trade_with_vertical_collars_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U))
    (R : ℝ) (hR : 0 ≤ R)
    (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsMorse 5 f)
    (hb : ∀ x, -(1 / 2 : ℝ) < f x ∧ f x < 11 / 2)
    (hnn : ∀ x, 0 ≤ X.lieDeriv f x)
    (hpos : ∀ x, 0 < X.lieDeriv f x ↔ ¬ IsCriticalPt 5 f x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve X γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R)
    (hends : ∀ x : CappedInterior U, S.F_self x.1 < 1 / 4 ∨ 19 / 4 < S.F_self x.1 →
      f x = S.F_self x.1 ∧ X.toFun x = S.X_self.toFun x)
    (hmid : ∀ x : CappedInterior U, 0 < S.F_self x.1 → S.F_self x.1 < 5 →
      0 < f x ∧ f x < 5)
    (hcharts : ∀ p : CappedInterior U, IsCriticalPt 5 f p →
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        (k = 2 ∨ k = 3) ∧ f p = (k : ℝ) ∧ p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ.symm φ.target ∧
        (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k 5 y)) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' := by
  classical
  let C₀ : CappedBoundaryCollarData5D S :=
    { C with
      V₀ := C.V₀ ∩ S.F_self ⁻¹' Set.Iio (-(1 / 4 : ℝ))
      V₁ := C.V₁ ∩ S.F_self ⁻¹' Set.Ioi (21 / 4 : ℝ)
      hV₀_open := C.hV₀_open.inter (isOpen_Iio.preimage S.F_self_continuous)
      hV₁_open := C.hV₁_open.inter (isOpen_Ioi.preimage S.F_self_continuous)
      hV₀₁_disj := C.hV₀₁_disj.mono inter_subset_left inter_subset_left
      hM₀_V₀ := by
        rintro _ ⟨p, rfl⟩
        exact ⟨C.hM₀_V₀ ⟨p, rfl⟩, by change S.F_self _ < -(1 / 4 : ℝ); rw [S.F_self_bot]; norm_num⟩
      hM₁_V₁ := by
        rintro _ ⟨p, rfl⟩
        exact ⟨C.hM₁_V₁ ⟨p, rfl⟩, by change (21 / 4 : ℝ) < S.F_self _; rw [S.F_self_top]; norm_num⟩
      hV₁_sub := inter_subset_left.trans C.hV₁_sub
      hF_collar := fun x hx => C.hF_collar x (union_subset_union inter_subset_left inter_subset_left hx)
      hr_bot_indep := fun x hx => C.hr_bot_indep x hx.1
      hr_top_indep := fun x hx hu => C.hr_top_indep x hx.1 hu }
  obtain ⟨V, CV, hW, hr, hF, _, _, _, hVert, hVout, _⟩ :=
    exists_w2_verticalized_boundedSpread_5d S C₀
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  have hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  have hend' : ∀ x : CappedInterior U, g x < 1 / 4 ∨ 19 / 4 < g x →
      f x = g x ∧ X.toFun x = S.X_self.toFun x := hends
  have hVmid : ∀ x : CappedInterior U, -(1 / 4 : ℝ) ≤ g x → g x ≤ 21 / 4 →
      V.X_self.toFun x = S.X_self.toFun x := fun x hlo hhi => by
    apply hVout
    rintro (hx | hx)
    · exact not_lt.mpr hlo hx.2
    · exact not_lt.mpr hhi hx.2
  let Yraw : (x : CappedInterior U) → TangentSpace (𝓘(ℝ, Euc 5)) x := fun x =>
    if g x < 0 ∨ 5 < g x then V.X_self.toFun x else X.toFun x
  have hYlow (x : CappedInterior U) (hx : g x < 0 ∨ 5 < g x) :
      Yraw x = V.X_self.toFun x := ite_eq_left hx
  have hYmid (x : CappedInterior U) (hx : 0 ≤ g x ∧ g x ≤ 5) :
      Yraw x = X.toFun x := ite_eq_right (by push Not; exact hx)
  -- The switch levels have full open neighborhoods on which both fields agree.
  have hevX : ∀ x : CappedInterior U, 0 ≤ g x → g x ≤ 5 →
      Yraw =ᶠ[𝓝 x] X.toFun := by
    intro x h0 h5
    have hO : IsOpen {z : CappedInterior U | -(1 / 4 : ℝ) < g z ∧ g z < 21 / 4} :=
      (isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const)
    filter_upwards [hO.mem_nhds (show x ∈ _ from ⟨by linarith, by linarith⟩)] with z hz
    by_cases h : g z < 0 ∨ 5 < g z
    · rw [hYlow z h, hVmid z hz.1.le hz.2.le, (hend' z (h.imp (fun h => by linarith) (fun h => by linarith))).2]
    · push Not at h
      exact hYmid z h
  have hevV : ∀ x : CappedInterior U, g x < 0 ∨ 5 < g x →
      Yraw =ᶠ[𝓝 x] V.X_self.toFun := by
    intro x hx
    have hO : IsOpen {z : CappedInterior U | g z < 0 ∨ 5 < g z} :=
      (isOpen_lt hg.continuous continuous_const).union (isOpen_lt continuous_const hg.continuous)
    exact Filter.eventually_of_mem (hO.mem_nhds hx) fun z hz => hYlow z hz
  let Y : SmoothVectorField 5 (CappedInterior U) :=
    { toFun := Yraw
      smooth_chartVec := fun e he z hz => by
        have hcont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)
        by_cases h : g (e.symm z) < 0 ∨ 5 < g (e.symm z)
        · have hev : chartVec e Yraw =ᶠ[𝓝 z] chartVec e V.X_self.toFun := by
            filter_upwards [hcont.eventually (hevV (e.symm z) h)] with w hw
            unfold chartVec
            rw [hw]
          exact (((V.X_self.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq hev).contDiffWithinAt
        · push Not at h
          have hev : chartVec e Yraw =ᶠ[𝓝 z] chartVec e X.toFun := by
            filter_upwards [hcont.eventually (hevX (e.symm z) h.1 h.2)] with w hw
            unfold chartVec
            rw [hw]
          exact (((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq hev).contDiffWithinAt }
  have hevF : ∀ x : CappedInterior U, g x < 0 ∨ 5 < g x →
      f =ᶠ[𝓝 x] g := by
    intro x hx
    have hO : IsOpen {z : CappedInterior U | g z < 1 / 4 ∨ 19 / 4 < g z} :=
      (isOpen_lt hg.continuous continuous_const).union (isOpen_lt continuous_const hg.continuous)
    exact Filter.eventually_of_mem (hO.mem_nhds (hx.imp (fun h => by linarith) (fun h => by linarith)))
      fun z hz => (hends z hz).1
  have hYlie (x : CappedInterior U) (hx : g x < 0 ∨ 5 < g x) :
      Y.lieDeriv f x = V.X_self.lieDeriv (V.F_self ∘ Subtype.val) x := by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 f x (Yraw x) = _
    rw [hYlow x hx, mfderivReal_congr_of_eventuallyEq (hevF x hx), hF]
  have hYnn : ∀ x, 0 ≤ Y.lieDeriv f x := fun x => by
    by_cases h : g x < 0 ∨ 5 < g x
    · rw [hYlie x h]; exact V.X_self_nn x
    · push Not at h
      change 0 ≤ mfderivReal 5 f x (Yraw x)
      rw [hYmid x h]; exact hnn x
  have hYpos : ∀ x, 0 < Y.lieDeriv f x ↔ ¬ IsCriticalPt 5 f x := fun x => by
    by_cases h : g x < 0 ∨ 5 < g x
    · rw [hYlie x h, V.X_self_pos, hF, isCriticalPt_congr_of_eventuallyEq (hevF x h)]
    · push Not at h
      change 0 < mfderivReal 5 f x (Yraw x) ↔ _
      rw [hYmid x h]; exact hpos x
  have hYends : ∀ x, f x ≤ 0 ∨ 5 ≤ f x → Y.toFun x = V.X_self.toFun x := by
    intro x hx
    change Yraw x = _
    by_cases h : g x < 0 ∨ 5 < g x
    · exact hYlow x h
    · push Not at h
      have he : g x = 0 ∨ g x = 5 := by
        by_contra! hn
        have hh := hmid x (lt_of_le_of_ne h.1 hn.1.symm) (lt_of_le_of_ne h.2 hn.2)
        exact hx.elim (fun h => not_lt.mpr h hh.1) (fun h => not_lt.mpr h hh.2)
      rw [hYmid x h, hVmid x (by linarith [h.1]) (by linarith [h.2])]
      exact (hend' x (he.imp (fun h => by linarith) (fun h => by linarith))).2
  have hYinside : ∀ x, 0 < f x → f x < 5 → Y.toFun x = X.toFun x := by
    intro x hlo hhi
    change Yraw x = _
    apply hYmid
    constructor
    · by_contra! hn
      have he := (hend' x (Or.inl (by linarith))).1
      linarith
    · by_contra! hn
      have he := (hend' x (Or.inr (by linarith))).1
      linarith
  have hVspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve V.X_self γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ V.R_spread := by
    intro a b hab γ hγ
    simpa only [hr] using V.X_self_spread a b hab γ hγ
  have hYspread : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve Y γ a b →
      |V.r_sm (γ b).1 - V.r_sm (γ a).1| ≤ R + 2 * V.R_spread := by
    intro a b hab γ hγ
    rw [hr]
    exact spread_of_height_band_edit S.r_sm_smooth_int.continuous hf V.R_spread_pos.le hR
      hYnn hVspread hYends
      (fun a b hab γ hγ hs => hspread a b hab γ
        (isPosCollinearCurve_congr_eq hγ fun t ht => hYinside (γ t) (hs t ht).1 (hs t ht).2))
      hab hγ
  obtain ⟨T, C', hTW, hTr, hPure, hSame, hTVert⟩ :=
    w2_swarm_assemble_interior_trade_5d V CV hVert f Y (R + 2 * V.R_spread)
      (by linarith [V.R_spread_pos]) hf hm hb hYnn hYpos hYspread
      (fun x hx => by
        rw [hF] at hx ⊢
        exact ⟨(hends x (hx.imp (fun h => by linarith) (fun h => by linarith))).1, hYlow x hx⟩)
      hcharts
  exact ⟨T, C', hTW.trans hW, hTr.trans hr, hPure, hSame, hTVert⟩

#print axioms w2_swarm_finalize_trade_with_vertical_collars_5d
end Poincare4DModern.Outer.Close6
