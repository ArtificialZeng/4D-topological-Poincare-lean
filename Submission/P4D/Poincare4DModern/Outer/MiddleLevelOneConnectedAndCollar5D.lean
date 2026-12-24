import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelGeometricCancel5D
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Wall-Trapped Middle Collar (`CobordismMiddleCollar`), 5D General-Position
2D-Submanifold Avoidance, and Middle-Level Controlled `1`-Connectedness

This module closes three foundational geometric obligations of Pillar 2B unconditionally on
`CappedCylinder U` (using ONLY standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Part 1 — Unconditional Global Regular-Band Flow & `CobordismMiddleCollar` on EVERY Intermediate
   Level `S.intermediateLevel k` (`k : Fin 5`, including `M_{5/2}` for `k = 2`)**:
   - Uses `WallTrappedMorseSmaleUnconditional5D.exists_compact_normalized_collinear_flow_5d`,
     `selfTrappingWindow_backward_avoiding` (both backward at even walls `2 * N + 2` and forward
     via `selfTrappingWindow_forward_avoiding` at odd walls `2 * N + 3`), and ODE uniqueness
     (`SmoothVectorField.integralCurve_unique_of_Ioo`) to paste the compact slab-level normalized
     flows into ONE globally well-defined, globally continuous unit-speed collar flow on the
     regular closed band `[(k.1 : ℝ) + 3 / 8, (k.1 : ℝ) + 5 / 8]` around `S.intermediateLevel k`.
   - Constructs **`exists_cobordismMiddleCollar_intermediateLevel_explicit`**,
     **`exists_cobordismMiddleCollar_intermediateLevel`**, and
     **`exists_cobordismMiddleCollar_middleLevel`**: a literal
     `CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel 2)` on EVERY
     `S : WallTrappedSelfIndexedStructure hU D eU δ` with **ZERO** extra hypotheses!

2. **Part 2 — Unconditional 5D General-Position Avoidance of Smooth `≤ 2`-Dimensional Traces
   (`exists_disc_avoid_smooth2DTrace_5d` & `exists_disc_avoid_smooth2DTrace_5d_same_scale`)**:
   - Defines `IsSmooth2DTrace5D` (covering all ascending manifolds of index `3, 4, 5` and all
     descending manifolds of index `0, 1, 2` in any smooth 5-manifold `X`, closed under countable
     unions and smooth maps from `Euc d` for `d ≤ 2`).
   - Combines Courant piecewise-linear triangulation on `ClosedD2` (`Euc 2 → Euc 5`) with
     `SardTransversality.volume_image_eq_zero_of_lt` (`4 < 5`!) and finite chart-ball domain
     induction to perturb ANY continuous disc `F : C(ClosedD2, X)` rel `BoundaryS1` inside ANY open
     neighborhood `Ω ⊆ ClosedD2 × X` of its graph so that its image COMPLETELY AVOIDS any closed
     `IsSmooth2DTrace5D` obstacle `Z` disjoint from `F(BoundaryS1)`.
   - Immediately implies **`exists_disc_avoid_smooth2DTrace_5d_same_scale`**: avoidance at the
     **EXACT SAME CONTROL SCALE `δ`**!

3. **Part 3 — Unconditional Interior Clamping on `CappedCylinder U`, Control-Radius Rescaling, &
   Controlled `1`-Connectedness of `S.intermediateLevel 2` (`M_{5/2}`)**:
   - **`exists_interior_disc_of_cappedCylinder_disc`**: unconditionally pushes any continuous disc
     `F : C(ClosedD2, CappedCylinder U)` whose boundary lies in `CappedInterior U` strictly inside
     `CappedInterior U` rel `BoundaryS1` within ANY open graph neighborhood `Ω`.
   - **`exists_middleLevel_disc_of_projection_5d`**: chains `S.Wctrl.loop_fill`, interior clamping,
     Part 2 5D avoidance of `Z`, and any continuous wall-trapped projection
     `π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2` to fill EVERY loop on `M_{5/2}`
     by a controlled disc INSIDE `M_{5/2}`!
   - **`exists_controlRescale_of_radius`**: for ANY target `δ_target : ControlRadius` and constant
     `C > 0`, constructs an explicit proper strictly increasing piecewise-linear homeomorphism
     `φ : HalfLine ≃ₜ HalfLine` compressing every `≤ C`-band in `φ`-units into `< δ_target`-diameter!
   - **`isDeltaOneConnected_middleLevel_of_wallTrapped_projection_5d`**: yields literal
     `IsDeltaOneConnected` on `S.intermediateLevel 2` at ANY prescribed control radius `δ_target`!

4. **Part 4 — Non-Vacuity Witness (`nonvacuity_avoid_2plane_euc5`)**:
   - Concrete execution of Part 2 avoiding a coordinate 2-plane in `Euc 5`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Unconditional Global Regular-Band Collar Flow & `CobordismMiddleCollar` on `CappedCylinder U` -/

section UnconditionalMiddleCollar5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] in
/-- Every point `w` of `CappedCylinder U` with `F_self w ∈ (-1/2, 11/2)` lies in `CappedInterior U`! -/
lemma mem_cappedInterior_of_F_self_Ioo
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {w : CappedCylinder U} (hlo : -(1 / 2 : ℝ) < S.F_self w) (hhi : S.F_self w < 11 / 2) :
    w ∈ CappedInterior U := by
  by_contra hnot
  rcases w with ⟨⟨x, t⟩, hw⟩
  change ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1) at hnot
  by_cases ht0 : (t : ℝ) = 0
  · have hEq : (⟨(x, t), hw⟩ : CappedCylinder U) = cappedBottom U x :=
      Subtype.ext (Prod.ext rfl (Subtype.ext ht0))
    rw [hEq, S.F_self_bot x] at hlo
    linarith
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have ht1 : (t : ℝ) = 1 := by
      have hge : 1 ≤ (t : ℝ) := not_lt.mp (fun hlt => hnot ⟨ht_pos, hlt⟩)
      exact le_antisymm t.2.2 hge
    have hxU : x ∈ U := by
      rcases hw with hlt | hUmem
      · have hlt' : (t : ℝ) < 1 := hlt
        linarith
      · exact hUmem
    have hEq : (⟨(x, t), hw⟩ : CappedCylinder U) = cappedTop U ⟨x, hxU⟩ :=
      Subtype.ext (Prod.ext rfl (Subtype.ext ht1))
    rw [hEq, S.F_self_top ⟨x, hxU⟩] at hhi
    linarith

omit [SecondCountableTopology P] in
/-- On the open regular band `((k.1 : ℝ) + 1/4, (k.1 : ℝ) + 3/4)` around `S.intermediateLevel k`
(`k : Fin 5`), `S.F_self` has NO critical points and `S.X_self.lieDeriv (S.F_self ∘ Subtype.val) > 0`! -/
lemma X_self_lieDeriv_pos_on_intermediateBand
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5)
    {w : CappedInterior U}
    (hlo : (k.1 : ℝ) + 1 / 4 < S.F_self w.1) (hhi : S.F_self w.1 < (k.1 : ℝ) + 3 / 4) :
    0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w := by
  refine (S.X_self_pos w).mpr fun hcrit => ?_
  have hmem := S.self_indexed w hcrit
  have h1 : ((S.critIdx w).1 : ℝ) - 1 / 4 < S.F_self w.1 := hmem.1
  have h2 : S.F_self w.1 < ((S.critIdx w).1 : ℝ) + 1 / 4 := hmem.2
  by_cases hle : (S.critIdx w).1 ≤ k.1
  · have hcast : ((S.critIdx w).1 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_le.mpr hle
    linarith
  · have hge : k.1 + 1 ≤ (S.critIdx w).1 := by omega
    have hcast : (k.1 : ℝ) + 1 ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast hge
    linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Symmetric forward self-trapping theorem derived directly by applying
`selfTrappingWindow_backward_avoiding` to `(X_norm.neg, -g, fun τ z => Φ_norm (-τ) z)`! -/
theorem selfTrappingWindow_forward_avoiding
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W Obs : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w.1 - slabCut hi| ≤ δ_wall hi →
      X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w.1 - slabCut l| ≤ δ_wall l →
      0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs → w ∈ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hgz_lo : a_lo ≤ g z) {T_hi : ℝ} (hT_ge0 : 0 ≤ T_hi) (hT_hi : g z + T_hi ≤ b_hi)
    (hno_obs : ∀ τ ∈ Set.Icc 0 T_hi, Φ_norm τ z ∉ Obs) :
    ∀ τ ∈ Set.Icc 0 T_hi,
      Φ_norm τ z ∈ openWallWindow r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  let gNeg : CappedInterior U → ℝ := fun w => -g w
  have hgNeg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ gNeg := hg.neg
  let ΦNeg : ℝ → CappedInterior U → CappedInterior U := fun t x => Φ_norm (-t) x
  have hΦNeg0 : ∀ x, ΦNeg 0 x = x := fun x => by dsimp only [ΦNeg]; rw [neg_zero, hΦ0]
  have hΦNeg_cont : Continuous (Function.uncurry ΦNeg) :=
    hΦ_cont.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)
  have hlie_neg : ∀ (h : CappedInterior U → ℝ) (w : CappedInterior U),
      X_norm.neg.lieDeriv h w = -X_norm.lieDeriv h w := fun h w => by
    unfold SmoothVectorField.neg
    rw [SmoothVectorField.lieDeriv_smul]
    ring
  have hΦNeg_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (ΦNeg τ x)) (X_norm.neg.lieDeriv h (ΦNeg t x)) t := by
    intro h hh t x
    have hd := (hΦ_deriv h hh (-t) x).comp t (hasDerivAt_neg t)
    rw [hlie_neg]
    simpa [ΦNeg, Function.comp_def] using hd
  have hXn_gNeg : ∀ w ∈ W, X_norm.neg.lieDeriv gNeg w = 1 := fun w hw => by
    rw [hlie_neg]
    have h1 := (hΦ_deriv g hg 0 w).neg
    have h2 := hΦ_deriv gNeg hgNeg 0 w
    rw [hΦ0] at h1 h2
    have hEq : X_norm.lieDeriv gNeg w = -X_norm.lieDeriv g w := h2.unique h1
    rw [hEq, neg_neg]
    exact hXn_g w hw
  have hback := selfTrappingWindow_backward_avoiding hr_int hδ_pos hgNeg (X_norm := X_norm.neg)
    (Φ_norm := ΦNeg) hΦNeg0 hΦNeg_cont hΦNeg_deriv hW_open hXn_gNeg
    (lo := lo) (hi := hi)
    (fun w hw hwal => by rw [hlie_neg]; linarith [hwall_hi w hw hwal])
    (fun l hl w hw hwal => by rw [hlie_neg]; linarith [hwall_lo l hl w hw hwal])
    (a_lo := -b_hi) (b_hi := -a_lo)
    (fun w hw h1 h2 hobs => hK_W w hw (by dsimp only [gNeg] at h2; linarith)
      (by dsimp only [gNeg] at h1; linarith) hobs)
    hz_win (by dsimp only [gNeg]; linarith)
    (T_lo := -T_hi) (by linarith) (by dsimp only [gNeg]; linarith)
    (fun τ hτ => hno_obs (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  intro τ hτ
  have hres := hback (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simp only [ΦNeg, neg_neg, gNeg] at hres
  exact ⟨hres.1, by linarith [hres.2.1], hres.2.2⟩

omit [SecondCountableTopology P] in
/-- **Unconditional Global Wall-Trapped Regular-Band Flow & Explicit `CobordismMiddleCollar` on
EVERY Intermediate Level `S.intermediateLevel k` (`k : Fin 5`)**:
On EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ`, constructs an explicit global
`C : CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel k)` on the regular closed band
`[(k.1 : ℝ) + 3 / 8, (k.1 : ℝ) + 5 / 8]` around `S.intermediateLevel k` with exact `lower/collar/upper`
sets, exact mid-slice identity `C.collarHomeo.symm (x, 1/2) = x.1.1`, and explicit wall trapping! -/
theorem exists_cobordismMiddleCollar_intermediateLevel_explicit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5) :
    ∃ C : CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel k),
      C.lower = {w : CappedCylinder U | S.F_self w ≤ (k.1 : ℝ) + 3 / 8} ∧
      C.collar = {w : CappedCylinder U | (k.1 : ℝ) + 3 / 8 ≤ S.F_self w ∧
        S.F_self w ≤ (k.1 : ℝ) + 5 / 8} ∧
      C.upper = {w : CappedCylinder U | (k.1 : ℝ) + 5 / 8 ≤ S.F_self w} ∧
      (∀ (x : S.intermediateLevel k) (t : unitInterval),
        S.F_self (C.collarHomeo.symm (x, t)).1 = (k.1 : ℝ) + 3 / 8 + (t : ℝ) / 4) ∧
      (∀ x : S.intermediateLevel k,
        (C.collarHomeo.symm (x, ⟨1 / 2, by norm_num, by norm_num⟩)).1 = x.1.1) ∧
      (∀ (N : ℕ) (x : S.intermediateLevel k) (t : unitInterval),
        S.r_sm x.1.1 < S.slabCut (2 * N + 2) →
        S.r_sm (C.collarHomeo.symm (x, t)).1 < S.slabCut (2 * N + 3)) := by
  classical
  let c : ℝ := (k.1 : ℝ) + 1 / 2
  let a : ℝ := (k.1 : ℝ) + 3 / 8
  let b : ℝ := (k.1 : ℝ) + 5 / 8
  let a_pad : ℝ := c - 3 / 16
  let b_pad : ℝ := c + 3 / 16
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  have hg_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g := S.F_self_smooth_int
  have hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (S.r_sm ∘ Subtype.val : CappedInterior U → ℝ) :=
    S.r_sm_smooth_int
  have hband_int : ∀ w : CappedCylinder U, a_pad ≤ S.F_self w → S.F_self w ≤ b_pad →
      w ∈ CappedInterior U := fun w hlo hhi =>
    mem_cappedInterior_of_F_self_Ioo S
      (by have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _; dsimp only [a_pad, c] at hlo; linarith)
      (by have : (k.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.1 ≤ 4)
          dsimp only [b_pad, c] at hhi; linarith)
  let U_reg : Set (CappedInterior U) := {w : CappedInterior U | c - 1 / 4 < g w ∧ g w < c + 1 / 4}
  have hUreg_open : IsOpen U_reg :=
    (isOpen_lt continuous_const hg_sm.continuous).inter (isOpen_lt hg_sm.continuous continuous_const)
  have hX_pos : ∀ w ∈ U_reg, 0 < S.X_self.lieDeriv g w := fun w hw => by
    have h1 : c - 1 / 4 < S.F_self w.1 := hw.1
    have h2 : S.F_self w.1 < c + 1 / 4 := hw.2
    exact X_self_lieDeriv_pos_on_intermediateBand S k
      (by dsimp only [c] at h1; linarith)
      (by dsimp only [c] at h2; linarith)
  -- Compactly supported normalized collinear flows `(X_N, W_N, Φ_N)` on each sublevel `{r_sm ≤ slabCut (2*N+4)}`!
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 (CappedInterior U)) (W_N : Set (CappedInterior U))
        (Φ_N : ℝ → CappedInterior U → CappedInterior U),
        IsOpen W_N ∧
        (∀ w : CappedInterior U, S.r_sm w.1 ≤ S.slabCut (2 * N + 4) →
          a_pad ≤ g w → g w ≤ b_pad → w ∈ W_N) ∧
        (∀ w ∈ W_N, X_N.toFun w = (S.X_self.lieDeriv g w)⁻¹ • S.X_self.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv g w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        Continuous (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    let K_cyl : Set (CappedCylinder U) :=
      S.r_sm ⁻¹' Set.Iic (S.slabCut (2 * N + 4)) ∩ {w | a_pad ≤ S.F_self w ∧ S.F_self w ≤ b_pad}
    have hKcyl_cpt : IsCompact K_cyl :=
      (S.sublevel_compact (2 * N + 4)).inter_right
        ((isClosed_le continuous_const S.F_self_continuous).inter
          (isClosed_le S.F_self_continuous continuous_const))
    let K_reg : Set (CappedInterior U) := Subtype.val ⁻¹' K_cyl
    have hKreg_cpt : IsCompact K_reg := by
      have hsub : K_cyl ⊆ Set.range (Subtype.val : CappedInterior U → CappedCylinder U) :=
        fun w hw => ⟨⟨w, hband_int w hw.2.1 hw.2.2⟩, rfl⟩
      have hEq : (Subtype.val : CappedInterior U → CappedCylinder U) '' K_reg = K_cyl :=
        Set.image_preimage_eq_iff.mpr hsub
      exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by rwa [hEq])
    have hKU : K_reg ⊆ U_reg := fun w hw => by
      have h1 : a_pad ≤ g w := hw.2.1
      have h2 : g w ≤ b_pad := hw.2.2
      exact ⟨by dsimp only [a_pad] at h1; linarith, by dsimp only [b_pad] at h2; linarith⟩
    obtain ⟨X_N, W_N, _, Φ_N, hW_open, hKW, _, _, _, _, hXn_col, hXn_g, hΦ0, hΦ_add, _, hΦ_sm,
      hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d hg_sm S.X_self hKreg_cpt hUreg_open hKU hX_pos
    exact ⟨X_N, W_N, Φ_N, hW_open, fun w hr h1 h2 => hKW ⟨hr, h1, h2⟩,
      hXn_col, hXn_g, hΦ0, hΦ_add, hΦ_sm.continuous, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_sub hXN_col hXN_g hΦN0 hΦN_add hΦN_cont hΦN_curve hΦN_deriv
    using hflow_N
  -- Wall signs of `X_N` on `W_N ∩ U_reg`.
  have hXN_even : ∀ (N m : ℕ) (w : CappedInterior U), w ∈ W_N N →
      |S.r_sm w.1 - S.slabCut (2 * m)| ≤ S.δ_wall (2 * m) →
      w ∈ U_reg → 0 < (X_N N).lieDeriv (S.r_sm ∘ Subtype.val) w := by
    intro N m w hw hwal hwU
    change mfderivReal 5 (S.r_sm ∘ Subtype.val) w ((X_N N).toFun w) > 0
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hX_pos w hwU)) (S.X_self_walls.1 m w hwal)
  have hXN_odd : ∀ (N m : ℕ) (w : CappedInterior U), w ∈ W_N N →
      |S.r_sm w.1 - S.slabCut (2 * m + 1)| ≤ S.δ_wall (2 * m + 1) →
      w ∈ U_reg → (X_N N).lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := by
    intro N m w hw hwal hwU
    change mfderivReal 5 (S.r_sm ∘ Subtype.val) w ((X_N N).toFun w) < 0
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hX_pos w hwU)) (S.X_self_walls.2 m w hwal)
  -- Key bidirectional trapping lemma for `Φ_N N` on `[a, b]`!
  have htrap_N : ∀ (N : ℕ) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 < S.slabCut (2 * N + 2) → a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b →
      ∀ τ ∈ Set.uIcc 0 t,
        S.r_sm (Φ_N N τ z).1 < S.slabCut (2 * N + 3) ∧
        g (Φ_N N τ z) = g z + τ ∧
        Φ_N N τ z ∈ W_N N := by
    intro N z t hzr hza hzb hta htb τ hτ
    let WN' : Set (CappedInterior U) := W_N N ∩ U_reg
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUreg_open
    have hWN'_g : ∀ w ∈ WN', (X_N N).lieDeriv g w = 1 := fun w hw => hXN_g N w hw.1
    by_cases ht0 : t ≤ 0
    · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have hback := selfTrappingWindow_backward_avoiding hr_int (fun m => (S.δ_wall_bounds m).1)
        hg_sm (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_g
        (lo := none) (hi := 2 * (N + 1))
        (fun w hw hwal => hXN_even N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a_pad) (b_hi := b_pad)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
            ((hw : S.r_sm w.1 ≤ S.slabCut (2 * (N + 1))).trans
              (S.slabCut_strictMono.monotone (by omega))) h1 h2,
          ⟨by dsimp only [a_pad] at h1; linarith, by dsimp only [b_pad] at h2; linarith⟩⟩)
        (z := z) (by change S.r_sm z.1 < S.slabCut (2 * (N + 1)); convert hzr using 2)
        (by dsimp only [b, b_pad, c] at hzb ⊢; linarith)
        (T_lo := t) ht0 (by dsimp only [a, a_pad, c] at hta ⊢; linarith)
        (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      have hlt23 : S.r_sm (Φ_N N τ z).1 < S.slabCut (2 * N + 3) :=
        lt_trans hback.1 (S.slabCut_strictMono (by omega))
      exact ⟨hlt23, hback.2.1, hback.2.2.1⟩
    · have ht_pos : 0 ≤ t := le_of_not_ge ht0
      have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht_pos] at hτ
      have hfwd := selfTrappingWindow_forward_avoiding hr_int (fun m => (S.δ_wall_bounds m).1)
        hg_sm (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_g
        (lo := none) (hi := 2 * (N + 1) + 1)
        (fun w hw hwal => hXN_odd N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a_pad) (b_hi := b_pad)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
            ((hw : S.r_sm w.1 ≤ S.slabCut (2 * (N + 1) + 1)).trans
              (S.slabCut_strictMono.monotone (by omega))) h1 h2,
          ⟨by dsimp only [a_pad] at h1; linarith, by dsimp only [b_pad] at h2; linarith⟩⟩)
        (z := z) (by
          change S.r_sm z.1 < S.slabCut (2 * (N + 1) + 1)
          exact lt_trans hzr (S.slabCut_strictMono (by omega)))
        (by dsimp only [a, a_pad, c] at hza ⊢; linarith)
        (T_hi := t) ht_pos (by dsimp only [b, b_pad, c] at htb ⊢; linarith)
        (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      have h1 : S.r_sm (Φ_N N τ z).1 < S.slabCut (2 * (N + 1) + 1) := hfwd.1
      have hEq : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
      rw [hEq] at h1
      exact ⟨h1, hfwd.2.1, hfwd.2.2.1⟩
  -- Monotone agreement (`N₁ ≤ N₂`) via ODE uniqueness `integralCurve_unique_of_Ioo`!
  have hΦ_agree_le : ∀ {N₁ N₂ : ℕ} (_ : N₁ ≤ N₂) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 < S.slabCut (2 * N₁ + 2) →
      a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ hle z t hz1 hza hzb hta htb
    let V_open : Set ℝ := (fun τ => Φ_N N₁ τ z) ⁻¹' (W_N N₁ ∩ W_N N₂)
    have hV_open : IsOpen V_open :=
      ((hWN_open N₁).inter (hWN_open N₂)).preimage
        ((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const))
    have hI_sub_V : Set.uIcc 0 t ⊆ V_open := by
      intro τ hτ
      have h1 := htrap_N N₁ z t hz1 hza hzb hta htb τ hτ
      have hr2 : S.r_sm (Φ_N N₁ τ z).1 ≤ S.slabCut (2 * N₂ + 4) :=
        h1.1.le.trans (S.slabCut_strictMono.monotone (by omega))
      have hg_lo : a ≤ g (Φ_N N₁ τ z) := by
        rw [h1.2.1]
        have hτ1 : min 0 t ≤ τ := hτ.1
        rcases le_total 0 t with h0t | ht0
        · rw [min_eq_left h0t] at hτ1; linarith
        · rw [min_eq_right ht0] at hτ1; linarith
      have hg_hi : g (Φ_N N₁ τ z) ≤ b := by
        rw [h1.2.1]
        have hτ2 : τ ≤ max 0 t := hτ.2
        rcases le_total 0 t with h0t | ht0
        · rw [max_eq_right h0t] at hτ2; linarith
        · rw [max_eq_left ht0] at hτ2; linarith
      have hw2 : Φ_N N₁ τ z ∈ W_N N₂ := hKN_sub N₂ _ hr2
        (by dsimp only [a, a_pad, c] at hg_lo ⊢; linarith)
        (by dsimp only [b, b_pad, c] at hg_hi ⊢; linarith)
      exact ⟨h1.2.2, hw2⟩
    -- Thicken compact `Set.uIcc 0 t` inside open `V_open` by an explicit `η > 0`!
    have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
      fun s => Metric.isOpen_iff.mp hV_open s.1 (hI_sub_V s.2)
    choose r_pt hr_pos hr_sub using hex_r
    have hcov : Set.uIcc 0 t ⊆ ⋃ s : Set.uIcc 0 t, Metric.ball s.1 (r_pt s / 2) := fun s hs =>
      Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
      (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have hS_ne : S_fin.Nonempty := by
      have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
      obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov h0)
      exact ⟨s, hs⟩
    let η : ℝ := S_fin.inf' hS_ne (fun s => r_pt s / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
    let loI : ℝ := min 0 t - η
    let hiI : ℝ := max 0 t + η
    have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
      intro τ hτ
      let s₀ : ℝ := max (min 0 t) (min (max 0 t) τ)
      have hs₀_mem : s₀ ∈ Set.uIcc 0 t := by
        change s₀ ∈ Set.Icc (min 0 t) (max 0 t)
        exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
      have hdist_s₀ : dist τ s₀ < η := by
        rw [Real.dist_eq, abs_lt]
        dsimp only [s₀, loI, hiI] at hτ ⊢
        rcases lt_or_ge τ (min 0 t) with hlt | hge
        · have hmin : min (max 0 t) τ = τ := min_eq_right (hlt.le.trans min_le_max)
          rw [hmin, max_eq_left hlt.le]
          exact ⟨by linarith [hτ.1], by linarith⟩
        · rcases le_or_gt τ (max 0 t) with hle2 | hgt2
          · rw [min_eq_right hle2, max_eq_right hge]
            exact ⟨by linarith, by linarith⟩
          · rw [min_eq_left hgt2.le, max_eq_right min_le_max]
            exact ⟨by linarith, by linarith [hτ.2]⟩
      obtain ⟨s, hsS, hs₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
      have hη_le : η ≤ r_pt s / 2 := Finset.inf'_le (fun u => r_pt u / 2) hsS
      have hdist_s : dist τ s.1 < r_pt s := by
        have htr := dist_triangle τ s₀ s.1
        rw [Metric.mem_ball] at hs₀_ball
        linarith
      exact hr_sub s (Metric.mem_ball.mpr hdist_s)
    -- Both `τ ↦ Φ_N N₁ τ z` and `τ ↦ Φ_N N₂ τ z` are integral curves of `X_N N₂` on `Ioo loI hiI`!
    have hcurve1 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₁ τ z) (Set.Ioo loI hiI) := by
      refine ⟨((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
      intro τ hτ e he hsrc
      have hV : Φ_N N₁ τ z ∈ W_N N₁ ∩ W_N N₂ := hIoo_sub hτ
      have hvec_eq : (X_N N₂).toFun (Φ_N N₁ τ z) = (X_N N₁).toFun (Φ_N N₁ τ z) := by
        rw [hXN_col N₂ _ hV.2, hXN_col N₁ _ hV.1]
      have hch_eq : chartVec e (X_N N₂).toFun (e (Φ_N N₁ τ z)) =
          chartVec e (X_N N₁).toFun (e (Φ_N N₁ τ z)) := by
        unfold chartVec
        rw [e.left_inv hsrc, hvec_eq]
      rw [hch_eq]
      exact (hΦN_curve N₁ z).2 τ (Set.mem_univ τ) e he hsrc
    have hcurve2 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₂ τ z) (Set.Ioo loI hiI) :=
      ⟨((hΦN_cont N₂).comp (continuous_id.prodMk continuous_const)).continuousOn,
       fun τ _ e he hsrc => (hΦN_curve N₂ z).2 τ (Set.mem_univ τ) e he hsrc⟩
    have h0I : (0 : ℝ) ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    have htI : t ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_right (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_right (0 : ℝ) t]⟩
    exact SmoothVectorField.integralCurve_unique_of_Ioo (X_N N₂) h0I hcurve1 hcurve2
      (by rw [hΦN0 N₁, hΦN0 N₂]) t htI
  -- General agreement for arbitrary `N₁, N₂ : ℕ` by comparing both with `max N₁ N₂`!
  have hΦ_agree : ∀ (N₁ N₂ : ℕ) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 < S.slabCut (2 * N₁ + 2) → S.r_sm z.1 < S.slabCut (2 * N₂ + 2) →
      a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ z t hz1 hz2 hza hzb hta htb
    exact (hΦ_agree_le (le_max_left N₁ N₂) z t hz1 hza hzb hta htb).trans
      (hΦ_agree_le (le_max_right N₁ N₂) z t hz2 hza hzb hta htb).symm
  -- Global band flow `flowBand t z := Φ_N (N_of z) t z`!
  let N_of : CappedInterior U → ℕ := fun z => Nat.ceil (max 0 (S.r_sm z.1))
  have hN_of_lt : ∀ z : CappedInterior U, S.r_sm z.1 < S.slabCut (2 * N_of z + 2) := by
    intro z
    have h1 : S.r_sm z.1 ≤ (N_of z : ℝ) := (le_max_right 0 (S.r_sm z.1)).trans (Nat.le_ceil _)
    have h2 : ((2 * N_of z + 2 : ℕ) : ℝ) + 3 / 4 < S.slabCut (2 * N_of z + 2) :=
      (S.slabCut_Ioo (2 * N_of z + 2)).1
    push_cast at h2
    linarith [Nat.cast_nonneg (α := ℝ) (N_of z)]
  let flowBand : ℝ → CappedInterior U → CappedInterior U := fun t z => Φ_N (N_of z) t z
  have hflow_eq_N : ∀ (N : ℕ) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 < S.slabCut (2 * N + 2) → a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b →
      flowBand t z = Φ_N N t z := fun N z t hz hza hzb hta htb =>
    hΦ_agree (N_of z) N z t (hN_of_lt z) hz hza hzb hta htb
  have hflow_g : ∀ (z : CappedInterior U) (t : ℝ),
      a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b → g (flowBand t z) = g z + t :=
    fun z t hza hzb hta htb =>
      (htrap_N (N_of z) z t (hN_of_lt z) hza hzb hta htb t Set.right_mem_uIcc).2.1
  have hflow_inv : ∀ (z : CappedInterior U) (t : ℝ),
      a ≤ g z → g z ≤ b → a ≤ g z + t → g z + t ≤ b →
      flowBand (-t) (flowBand t z) = z := by
    intro z t hza hzb hta htb
    let N : ℕ := N_of z + 1
    have hzN : S.r_sm z.1 < S.slabCut (2 * N + 2) :=
      lt_trans (hN_of_lt z) (S.slabCut_strictMono (by omega))
    have htr := htrap_N (N_of z) z t (hN_of_lt z) hza hzb hta htb t Set.right_mem_uIcc
    have hftN : S.r_sm (flowBand t z).1 < S.slabCut (2 * N + 2) :=
      lt_trans htr.1 (S.slabCut_strictMono (by omega))
    have hgf : g (flowBand t z) = g z + t := htr.2.1
    rw [hflow_eq_N N (flowBand t z) (-t) hftN (by linarith) (by linarith) (by linarith) (by linarith)]
    rw [hflow_eq_N N z t hzN hza hzb hta htb, hΦN_add N (-t) t z, neg_add_cancel, hΦN0 N z]
  -- Assemble the `CobordismMiddleCollar` on `[a, b] = [k + 3/8, k + 5/8]`!
  let lowerSet : Set (CappedCylinder U) := {w | S.F_self w ≤ a}
  let collarSet : Set (CappedCylinder U) := {w | a ≤ S.F_self w ∧ S.F_self w ≤ b}
  let upperSet : Set (CappedCylinder U) := {w | b ≤ S.F_self w}
  have hcollar_int : ∀ w : collarSet, w.1 ∈ CappedInterior U := fun w => by
    have h1 : a ≤ S.F_self w.1 := w.2.1
    have h2 : S.F_self w.1 ≤ b := w.2.2
    exact hband_int w.1 (by dsimp only [a, a_pad, c] at h1 ⊢; linarith)
      (by dsimp only [b, b_pad, c] at h2 ⊢; linarith)
  let toInt : collarSet → CappedInterior U := fun w => ⟨w.1, hcollar_int w⟩
  have htoInt_cont : Continuous toInt :=
    continuous_induced_rng.mpr continuous_subtype_val
  let toFunCollar : collarSet → S.intermediateLevel k × unitInterval := fun w =>
    (⟨flowBand (c - g (toInt w)) (toInt w), by
        change g (flowBand (c - g (toInt w)) (toInt w)) = c
        rw [hflow_g (toInt w) (c - g (toInt w)) w.2.1 w.2.2
          (by dsimp only [a, c]; linarith) (by dsimp only [b, c]; linarith)]
        ring⟩,
     ⟨4 * (S.F_self w.1 - a),
        by have h1 : a ≤ S.F_self w.1 := w.2.1; dsimp only [a, b] at h1 ⊢; linarith,
        by have h2 : S.F_self w.1 ≤ b := w.2.2; dsimp only [a, b] at h2 ⊢; linarith⟩)
  let invFunCollar : S.intermediateLevel k × unitInterval → collarSet := fun p =>
    ⟨(flowBand ((p.2 : ℝ) / 4 - 1 / 8) p.1.1).1, by
      have hg1 : g p.1.1 = c := p.1.2
      have hgf : g (flowBand ((p.2 : ℝ) / 4 - 1 / 8) p.1.1) = c + ((p.2 : ℝ) / 4 - 1 / 8) := by
        rw [hflow_g p.1.1 ((p.2 : ℝ) / 4 - 1 / 8)
          (by rw [hg1]; dsimp only [a, c]; linarith) (by rw [hg1]; dsimp only [b, c]; linarith)
          (by rw [hg1]; dsimp only [a, c]; linarith [p.2.2.1])
          (by rw [hg1]; dsimp only [b, c]; linarith [p.2.2.2]), hg1]
      change a ≤ g _ ∧ g _ ≤ b
      rw [hgf]; dsimp only [a, b, c]
      exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩
  have htoFun_cont : Continuous toFunCollar := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_induced_rng.mpr ?_
      rw [continuous_iff_continuousAt]
      intro w
      let N : ℕ := N_of (toInt w)
      let O : Set collarSet := {w' | S.r_sm w'.1 < S.slabCut (2 * N + 2)}
      have hO_open : IsOpen O :=
        isOpen_lt (S.r_sm_continuous.comp continuous_subtype_val) continuous_const
      have hwO : w ∈ O := hN_of_lt (toInt w)
      have hev : (fun w' : collarSet => (toFunCollar w').1.1) =ᶠ[𝓝 w]
          fun w' : collarSet => Φ_N N (c - g (toInt w')) (toInt w') := by
        filter_upwards [hO_open.mem_nhds hwO] with w' hw'
        exact hflow_eq_N N (toInt w') (c - g (toInt w')) hw' w'.2.1 w'.2.2
          (by dsimp only [a, c]; linarith) (by dsimp only [b, c]; linarith)
      change ContinuousAt (fun w' : collarSet => (toFunCollar w').1.1) w
      rw [continuousAt_congr hev]
      exact ((hΦN_cont N).comp
        ((continuous_const.sub (hg_sm.continuous.comp htoInt_cont)).prodMk htoInt_cont)).continuousAt
    · exact continuous_induced_rng.mpr
        (continuous_const.mul ((S.F_self_continuous.comp continuous_subtype_val).sub continuous_const))
  have hinvFun_cont : Continuous invFunCollar := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro p
    let N : ℕ := N_of p.1.1
    let O : Set (S.intermediateLevel k × unitInterval) :=
      {p' | S.r_sm p'.1.1.1 < S.slabCut (2 * N + 2)}
    have hO_open : IsOpen O :=
      isOpen_lt (S.r_sm_continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))) continuous_const
    have hpO : p ∈ O := hN_of_lt p.1.1
    have hev : (fun p' : S.intermediateLevel k × unitInterval => (invFunCollar p').1) =ᶠ[𝓝 p]
        fun p' : S.intermediateLevel k × unitInterval =>
          (Φ_N N ((p'.2 : ℝ) / 4 - 1 / 8) p'.1.1).1 := by
      filter_upwards [hO_open.mem_nhds hpO] with p' hp'
      have hg1 : g p'.1.1 = c := p'.1.2
      exact congrArg Subtype.val
        (hflow_eq_N N p'.1.1 ((p'.2 : ℝ) / 4 - 1 / 8) hp'
          (by rw [hg1]; dsimp only [a, c]; linarith) (by rw [hg1]; dsimp only [b, c]; linarith)
          (by rw [hg1]; dsimp only [a, c]; linarith [p'.2.2.1])
          (by rw [hg1]; dsimp only [b, c]; linarith [p'.2.2.2]))
    change ContinuousAt (fun p' : S.intermediateLevel k × unitInterval => (invFunCollar p').1) p
    rw [continuousAt_congr hev]
    exact (continuous_subtype_val.comp ((hΦN_cont N).comp
      ((((continuous_subtype_val.comp continuous_snd).div_const 4).sub continuous_const).prodMk
        (continuous_subtype_val.comp continuous_fst)))).continuousAt
  let collarHomeo : collarSet ≃ₜ S.intermediateLevel k × unitInterval :=
    { toFun := toFunCollar
      invFun := invFunCollar
      left_inv := fun w => by
        apply Subtype.ext
        have ht_eq : ((toFunCollar w).2 : ℝ) / 4 - 1 / 8 = -(c - g (toInt w)) := by
          change (4 * (S.F_self w.1 - a)) / 4 - 1 / 8 = -(c - S.F_self w.1)
          dsimp only [a, c]; ring
        change (flowBand (((toFunCollar w).2 : ℝ) / 4 - 1 / 8)
          (flowBand (c - g (toInt w)) (toInt w))).1 = w.1
        rw [ht_eq, hflow_inv (toInt w) (c - g (toInt w)) w.2.1 w.2.2
          (by dsimp only [a, c]; linarith) (by dsimp only [b, c]; linarith)]
      right_inv := fun p => by
        have hg1 : g p.1.1 = c := p.1.2
        have hza : a ≤ g p.1.1 := by rw [hg1]; dsimp only [a, c]; linarith
        have hzb : g p.1.1 ≤ b := by rw [hg1]; dsimp only [b, c]; linarith
        have hta : a ≤ g p.1.1 + ((p.2 : ℝ) / 4 - 1 / 8) := by
          rw [hg1]; dsimp only [a, c]; linarith [p.2.2.1]
        have htb : g p.1.1 + ((p.2 : ℝ) / 4 - 1 / 8) ≤ b := by
          rw [hg1]; dsimp only [b, c]; linarith [p.2.2.2]
        have hgf : g (flowBand ((p.2 : ℝ) / 4 - 1 / 8) p.1.1) = c + ((p.2 : ℝ) / 4 - 1 / 8) := by
          rw [hflow_g p.1.1 _ hza hzb hta htb, hg1]
        have htoInt_inv : toInt (invFunCollar p) = flowBand ((p.2 : ℝ) / 4 - 1 / 8) p.1.1 :=
          Subtype.ext rfl
        apply Prod.ext
        · apply Subtype.ext
          change flowBand (c - g (toInt (invFunCollar p))) (toInt (invFunCollar p)) = p.1.1
          rw [htoInt_inv, hgf]
          have hneg : c - (c + ((p.2 : ℝ) / 4 - 1 / 8)) = -((p.2 : ℝ) / 4 - 1 / 8) := by ring
          rw [hneg, hflow_inv p.1.1 _ hza hzb hta htb]
        · apply Subtype.ext
          change 4 * (g (flowBand ((p.2 : ℝ) / 4 - 1 / 8) p.1.1) - a) = (p.2 : ℝ)
          rw [hgf]; dsimp only [a, c]; ring
      continuous_toFun := htoFun_cont
      continuous_invFun := hinvFun_cont }
  let C : CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel k) :=
    { lower := lowerSet
      collar := collarSet
      upper := upperSet
      isClosed_lower := isClosed_le S.F_self_continuous continuous_const
      isClosed_collar := (isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const)
      isClosed_upper := isClosed_le continuous_const S.F_self_continuous
      cover := by
        ext w; simp only [Set.mem_union, lowerSet, collarSet, upperSet, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]
        by_cases h1 : S.F_self w ≤ a
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : S.F_self w ≤ b
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (le_of_not_ge h2)
      disjoint_lower_upper := Set.disjoint_left.mpr fun w hlo hup => by
        have h1 : S.F_self w ≤ a := hlo
        have h2 : b ≤ S.F_self w := hup
        dsimp only [a, b] at h1 h2; linarith
      collarHomeo := collarHomeo
      inter_lower_collar := fun w => by
        change S.F_self w.1 ≤ a ↔ (toFunCollar w).2 = 0
        rw [Subtype.ext_iff]
        change S.F_self w.1 ≤ a ↔ 4 * (S.F_self w.1 - a) = 0
        have hw1 : a ≤ S.F_self w.1 := w.2.1
        constructor <;> intro h <;> linarith
      inter_upper_collar := fun w => by
        change b ≤ S.F_self w.1 ↔ (toFunCollar w).2 = 1
        rw [Subtype.ext_iff]
        change b ≤ S.F_self w.1 ↔ 4 * (S.F_self w.1 - a) = 1
        have hw2 : S.F_self w.1 ≤ b := w.2.2
        dsimp only [a, b] at hw2 ⊢
        constructor <;> intro h <;> linarith }
  refine ⟨C, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro x t
    have hg1 : g x.1 = c := x.2
    change g (flowBand ((t : ℝ) / 4 - 1 / 8) x.1) = a + (t : ℝ) / 4
    rw [hflow_g x.1 ((t : ℝ) / 4 - 1 / 8)
      (by rw [hg1]; dsimp only [a, c]; linarith) (by rw [hg1]; dsimp only [b, c]; linarith)
      (by rw [hg1]; dsimp only [a, c]; linarith [t.2.1])
      (by rw [hg1]; dsimp only [b, c]; linarith [t.2.2]), hg1]
    dsimp only [a, c]; ring
  · intro x
    change (flowBand ((1 / 2 : ℝ) / 4 - 1 / 8) x.1).1 = x.1.1
    have h0 : (1 / 2 : ℝ) / 4 - 1 / 8 = 0 := by norm_num
    rw [h0]; change (Φ_N (N_of x.1) 0 x.1).1 = x.1.1; rw [hΦN0]
  · intro N x t hxN
    have hg1 : g x.1 = c := x.2
    have hza : a ≤ g x.1 := by rw [hg1]; dsimp only [a, c]; linarith
    have hzb : g x.1 ≤ b := by rw [hg1]; dsimp only [b, c]; linarith
    have hta : a ≤ g x.1 + ((t : ℝ) / 4 - 1 / 8) := by
      rw [hg1]; dsimp only [a, c]; linarith [t.2.1]
    have htb : g x.1 + ((t : ℝ) / 4 - 1 / 8) ≤ b := by
      rw [hg1]; dsimp only [b, c]; linarith [t.2.2]
    change S.r_sm (flowBand ((t : ℝ) / 4 - 1 / 8) x.1).1 < S.slabCut (2 * N + 3)
    rw [hflow_eq_N N x.1 _ hxN hza hzb hta htb]
    exact (htrap_N N x.1 _ hxN hza hzb hta htb _ Set.right_mem_uIcc).1

omit [SecondCountableTopology P] in
/-- Unconditional `CobordismMiddleCollar` on EVERY intermediate level `S.intermediateLevel k`! -/
theorem exists_cobordismMiddleCollar_intermediateLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5) :
    Nonempty (CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel k)) :=
  let ⟨C, _⟩ := exists_cobordismMiddleCollar_intermediateLevel_explicit S k
  ⟨C⟩

omit [SecondCountableTopology P] in
/-- Unconditional `CobordismMiddleCollar` on the middle level `M_{5/2} = S.intermediateLevel 2`! -/
theorem exists_cobordismMiddleCollar_middleLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    Nonempty (CobordismMiddleCollar (CappedCylinder U) (S.intermediateLevel 2)) :=
  exists_cobordismMiddleCollar_intermediateLevel S 2

end UnconditionalMiddleCollar5D

/-! ## Part 2 — Unconditional 5D General-Position Avoidance of Smooth `≤ 2`-Dimensional Traces -/

section Smooth2DTraceAvoidance5D

/-- A subset `Z ⊆ X` of a smooth 5-manifold `X` is a **smooth `≤ 2`-dimensional trace**
(`IsSmooth2DTrace5D Z`) if it is covered by countably many `MDifferentiableOn` images of subsets of
`Euc 2`. This encompasses all ascending manifolds of index `3, 4, 5`, all descending manifolds of
index `0, 1, 2`, all countable unions of smooth `0`-, `1`-, and `2`-dimensional submanifolds/maps,
and all discrete/countable point sets. -/
def IsSmooth2DTrace5D {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] (Z : Set X) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (s : ι → Set (Euc 2)) (φ : ι → Euc 2 → X),
    (∀ i, MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) (φ i) (s i)) ∧
    Z ⊆ ⋃ i : ι, φ i '' s i

lemma isSmooth2DTrace5D_mono {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {Z₁ Z₂ : Set X} (hsub : Z₁ ⊆ Z₂) (h2 : IsSmooth2DTrace5D Z₂) :
    IsSmooth2DTrace5D Z₁ := by
  obtain ⟨ι, hcnt, s, φ, hφ, hcov⟩ := h2
  exact ⟨ι, hcnt, s, φ, hφ, hsub.trans hcov⟩

lemma isSmooth2DTrace5D_iUnion {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {κ : Type} [Countable κ] {Z : κ → Set X}
    (hZ : ∀ k, IsSmooth2DTrace5D (Z k)) :
    IsSmooth2DTrace5D (⋃ k : κ, Z k) := by
  classical
  choose ι hcnt s φ hφ hcov using hZ
  refine ⟨Σ k : κ, ι k, inferInstance, fun p => s p.1 p.2, fun p => φ p.1 p.2,
    fun p => hφ p.1 p.2, ?_⟩
  refine Set.iUnion_subset fun k => (hcov k).trans ?_
  exact Set.iUnion_subset fun i => Set.subset_iUnion (fun p : Σ k : κ, ι k => φ p.1 p.2 '' s p.1 p.2) ⟨k, i⟩

lemma isSmooth2DTrace5D_union {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {Z₁ Z₂ : Set X}
    (h1 : IsSmooth2DTrace5D Z₁) (h2 : IsSmooth2DTrace5D Z₂) :
    IsSmooth2DTrace5D (Z₁ ∪ Z₂) := by
  have hu : Z₁ ∪ Z₂ = ⋃ b : Bool, if b then Z₁ else Z₂ := by
    ext x; simp [or_comm]
  rw [hu]
  exact isSmooth2DTrace5D_iUnion fun b => by cases b <;> assumption

/-- Any `MDifferentiableOn` image from `Euc d` with `d ≤ 2` is automatically an `IsSmooth2DTrace5D`! -/
lemma isSmooth2DTrace5D_of_le_two {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {d : ℕ} (hd : d ≤ 2) {s : Set (Euc d)} {ψ : Euc d → X}
    (hψ : MDifferentiableOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc5)) ψ s) :
    IsSmooth2DTrace5D (ψ '' s) := by
  let π : Euc 2 →L[ℝ] Euc d := projEucOfLe hd
  have hπ_md : MDifferentiable (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc d)) π :=
    mdifferentiable_iff_differentiable.mpr π.differentiable
  refine ⟨Unit, inferInstance, fun _ => π ⁻¹' s, fun _ => ψ ∘ π, ?_, ?_⟩
  · intro _ x hx
    exact (hψ (π x) hx).comp x (hπ_md x).mdifferentiableWithinAt (fun _ hy => hy)
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := projEucOfLe_surjective hd u
    exact Set.mem_iUnion.mpr ⟨(), v, hu, rfl⟩

/-- Any countable subset of a smooth 5-manifold is `IsSmooth2DTrace5D`! -/
lemma isSmooth2DTrace5D_of_countable {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X]
    [IsManifold (𝓘(ℝ, Euc5)) ∞ X] {Z : Set X} (hZ : Z.Countable) :
    IsSmooth2DTrace5D Z := by
  by_cases hne : Z.Nonempty
  · obtain ⟨f, hf⟩ := hZ.exists_eq_range hne
    refine ⟨ℕ, inferInstance, fun _ => Set.univ, fun n _ => f n,
      fun n => (mdifferentiable_const (c := f n)).mdifferentiableOn, ?_⟩
    rw [hf]
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, 0, Set.mem_univ _, rfl⟩
  · have hZ0 : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hZ0
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => Empty.elim i, Set.empty_subset _⟩

/-- Composition of an `MDifferentiableOn` map `φ : Euc 2 → X` with ANY maximal-atlas chart `e` is
`DifferentiableOn ℝ (e ∘ φ) (s ∩ φ ⁻¹' e.source)`! -/
lemma differentiableOn_chart_comp_of_mdifferentiableOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {e : OpenPartialHomeomorph X Euc5} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X)
    {s : Set (Euc 2)} {φ : Euc 2 → X}
    (hφ : MDifferentiableOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) φ s) :
    DifferentiableOn ℝ (e ∘ φ) (s ∩ φ ⁻¹' e.source) := by
  intro x hx
  have h1 : MDifferentiableWithinAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) φ (s ∩ φ ⁻¹' e.source) x :=
    (hφ x hx.1).mono Set.inter_subset_left
  have h2 : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (φ x) :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx.2)).mdifferentiableAt
      (by simp)
  have hcomp : MDifferentiableWithinAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) (e ∘ φ)
      (s ∩ φ ⁻¹' e.source) x :=
    h2.comp_mdifferentiableWithinAt x h1
  exact mdifferentiableWithinAt_iff_differentiableWithinAt.mp hcomp

/-! ### Local Courant PL Triangulation Approximation `Euc 2 → Euc 5` -/

/-- Affine 2-plane in `Euc 5` spanned by three points `a, b, c : Euc 5`. -/
def affPlane5D (a b c : Euc5) : Set Euc5 :=
  {x : Euc5 | ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a)}

private def courantHat5D (x y : ℝ) : ℝ :=
  max 0 (min (min (1 - |x|) (1 - |y|)) (1 - |x - y|))

private lemma continuous_courantHat5D : Continuous (fun p : ℝ × ℝ => courantHat5D p.1 p.2) :=
  continuous_const.max
    (((continuous_const.sub continuous_fst.abs).min
      (continuous_const.sub continuous_snd.abs)).min
      (continuous_const.sub (continuous_fst.sub continuous_snd).abs))

private lemma courantHat5D_eq_zero_of_one_le_abs_x {x y : ℝ} (h : 1 ≤ |x|) :
    courantHat5D x y = 0 := by
  unfold courantHat5D
  exact max_eq_left ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))

private lemma courantHat5D_eq_zero_of_one_le_abs_y {x y : ℝ} (h : 1 ≤ |y|) :
    courantHat5D x y = 0 := by
  unfold courantHat5D
  exact max_eq_left ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))

private lemma courantHat5D_eq_zero_of_one_le_abs_sub {x y : ℝ} (h : 1 ≤ |x - y|) :
    courantHat5D x y = 0 := by
  unfold courantHat5D
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma courantHat5D_lower_triangle {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hα1 : α ≤ 1) :
    courantHat5D α β = 1 - α ∧
    courantHat5D (α - 1) β = α - β ∧
    courantHat5D (α - 1) (β - 1) = β ∧
    courantHat5D α (β - 1) = 0 := by
  have hα0 : 0 ≤ α := hβ0.trans hβα
  have hβ1 : β ≤ 1 := hβα.trans hα1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold courantHat5D
    rw [abs_of_nonneg hα0, abs_of_nonneg hβ0, abs_of_nonneg (sub_nonneg.mpr hβα)]
    have h1 : min (1 - α) (1 - β) = 1 - α := min_eq_left (by linarith)
    have h2 : min (1 - α) (1 - (α - β)) = 1 - α := min_eq_left (by linarith)
    rw [h1, h2, max_eq_right (by linarith)]
  · unfold courantHat5D
    rw [abs_of_nonpos (sub_nonpos.mpr hα1), abs_of_nonneg hβ0,
      abs_of_nonpos (by linarith : α - 1 - β ≤ 0)]
    have h1 : min (1 - -(α - 1)) (1 - β) = min α (1 - β) := by congr 1; ring
    have h2 : 1 - -(α - 1 - β) = α - β := by ring
    rw [h1, h2, min_eq_right (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]
  · unfold courantHat5D
    rw [abs_of_nonpos (sub_nonpos.mpr hα1), abs_of_nonpos (sub_nonpos.mpr hβ1),
      abs_of_nonneg (by linarith : 0 ≤ α - 1 - (β - 1))]
    have h1 : 1 - -(α - 1) = α := by ring
    have h2 : 1 - -(β - 1) = β := by ring
    have h3 : 1 - (α - 1 - (β - 1)) = 1 - (α - β) := by ring
    rw [h1, h2, h3, min_eq_right hβα, min_eq_left (by linarith), max_eq_right hβ0]
  · apply courantHat5D_eq_zero_of_one_le_abs_sub
    rw [abs_of_nonneg (by linarith : 0 ≤ α - (β - 1))]; linarith

private lemma courantHat5D_upper_triangle {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    courantHat5D α β = 1 - β ∧
    courantHat5D α (β - 1) = β - α ∧
    courantHat5D (α - 1) (β - 1) = α ∧
    courantHat5D (α - 1) β = 0 := by
  have hsym : ∀ x y : ℝ, courantHat5D x y = courantHat5D y x := fun x y => by
    unfold courantHat5D
    rw [min_comm (1 - |x|) (1 - |y|), abs_sub_comm]
  have hlow := courantHat5D_lower_triangle hα0 hαβ hβ1
  exact ⟨by rw [hsym]; exact hlow.1, by rw [hsym]; exact hlow.2.1,
    by rw [hsym]; exact hlow.2.2.1, by rw [hsym]; exact hlow.2.2.2⟩

private def gridPt5D (N : ℕ) (ij : ℤ × ℤ) : Euc2 :=
  WithLp.toLp 2 ![(ij.1 : ℝ) / (N : ℝ), (ij.2 : ℝ) / (N : ℝ)]

private def courantInterp5D (f : Euc2 → Euc5) (N : ℕ) (u : Euc2) : Euc5 :=
  ∑ ij ∈ (Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)),
    courantHat5D ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) • f (gridPt5D N ij)

private lemma continuous_courantInterp5D (f : Euc2 → Euc5) (N : ℕ) :
    Continuous (courantInterp5D f N) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_courantHat5D.comp
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).sub continuous_const).prodMk
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).sub continuous_const))).smul
      continuous_const

private lemma courantInterp5D_eq_triangle_bary {f : Euc2 → Euc5} {N : ℕ} (hN : 1 ≤ N)
    {u : Euc2} (hu0 : |u 0| ≤ 1) (hu1 : |u 1| ≤ 1) :
    let m : ℤ := ⌊(N : ℝ) * u 0⌋
    let n : ℤ := ⌊(N : ℝ) * u 1⌋
    let α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    let β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
    ((β ≤ α ∧ courantInterp5D f N u =
        (1 - α) • f (gridPt5D N (m, n)) + (α - β) • f (gridPt5D N (m + 1, n)) +
          β • f (gridPt5D N (m + 1, n + 1))) ∨
     (α ≤ β ∧ courantInterp5D f N u =
        (1 - β) • f (gridPt5D N (m, n)) + (β - α) • f (gridPt5D N (m, n + 1)) +
          α • f (gridPt5D N (m + 1, n + 1)))) := by
  intro m n α β
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNu0_lo : -(N : ℝ) ≤ (N : ℝ) * u 0 := by have := (abs_le.mp hu0).1; nlinarith
  have hNu0_hi : (N : ℝ) * u 0 ≤ (N : ℝ) := by have := (abs_le.mp hu0).2; nlinarith
  have hNu1_lo : -(N : ℝ) ≤ (N : ℝ) * u 1 := by have := (abs_le.mp hu1).1; nlinarith
  have hNu1_hi : (N : ℝ) * u 1 ≤ (N : ℝ) := by have := (abs_le.mp hu1).2; nlinarith
  have hm_lo : -(N : ℤ) ≤ m := Int.le_floor.mpr (by simpa using hNu0_lo)
  have hm_hi : m ≤ (N : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hn_lo : -(N : ℤ) ≤ n := Int.le_floor.mpr (by simpa using hNu1_lo)
  have hn_hi : n ≤ (N : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le _)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le _)
  have hβ1 : β < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  refine ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, Finset.mem_Icc.mpr ⟨hn_lo, hn_hi⟩,
    hα0, hα1.le, hβ0, hβ1.le, ?_⟩
  let S : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  let Q : Finset (ℤ × ℤ) := {(m, n), (m + 1, n), (m, n + 1), (m + 1, n + 1)}
  have hQ_sub : Q ⊆ S := by
    intro ij hij
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hij
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    rcases hij with rfl | rfl | rfl | rfl <;> omega
  have hout : ∀ ij ∈ S, ij ∉ Q →
      courantHat5D ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) • f (gridPt5D N ij) = 0 := by
    intro ij _ hijQ
    suffices h0 : courantHat5D ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) = 0 by
      rw [h0, zero_smul]
    by_cases hi : ij.1 = m ∨ ij.1 = m + 1
    · by_cases hj : ij.2 = n ∨ ij.2 = n + 1
      · exfalso; apply hijQ
        rcases ij with ⟨i, j⟩
        simp only [Q, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
      · apply courantHat5D_eq_zero_of_one_le_abs_y
        have hlt_or_gt : ij.2 ≤ n - 1 ∨ n + 2 ≤ ij.2 := by omega
        rcases hlt_or_gt with h1 | h2
        · have h1r : (ij.2 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h1
          have hge : 1 ≤ (N : ℝ) * u 1 - (ij.2 : ℝ) := by dsimp only [β] at hβ0; linarith
          exact hge.trans (le_abs_self _)
        · have h2r : (n : ℝ) + 2 ≤ (ij.2 : ℝ) := by exact_mod_cast h2
          have hle : (N : ℝ) * u 1 - (ij.2 : ℝ) ≤ -1 := by dsimp only [β] at hβ1; linarith
          have : 1 ≤ -((N : ℝ) * u 1 - (ij.2 : ℝ)) := by linarith
          exact this.trans (neg_le_abs _)
    · apply courantHat5D_eq_zero_of_one_le_abs_x
      have hlt_or_gt : ij.1 ≤ m - 1 ∨ m + 2 ≤ ij.1 := by omega
      rcases hlt_or_gt with h1 | h2
      · have h1r : (ij.1 : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h1
        have hge : 1 ≤ (N : ℝ) * u 0 - (ij.1 : ℝ) := by dsimp only [α] at hα0; linarith
        exact hge.trans (le_abs_self _)
      · have h2r : (m : ℝ) + 2 ≤ (ij.1 : ℝ) := by exact_mod_cast h2
        have hle : (N : ℝ) * u 0 - (ij.1 : ℝ) ≤ -1 := by dsimp only [α] at hα1; linarith
        have : 1 ≤ -((N : ℝ) * u 0 - (ij.1 : ℝ)) := by linarith
        exact this.trans (neg_le_abs _)
  have hsum_eq : courantInterp5D f N u =
      courantHat5D α β • f (gridPt5D N (m, n)) +
      courantHat5D (α - 1) β • f (gridPt5D N (m + 1, n)) +
      courantHat5D α (β - 1) • f (gridPt5D N (m, n + 1)) +
      courantHat5D (α - 1) (β - 1) • f (gridPt5D N (m + 1, n + 1)) := by
    change ∑ ij ∈ S, _ = _
    rw [← Finset.sum_subset hQ_sub hout]
    have h1 : (m, n) ∉ ({(m + 1, n), (m, n + 1), (m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    have h2 : (m + 1, n) ∉ ({(m, n + 1), (m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    have h3 : (m, n + 1) ∉ ({(m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    dsimp only [Q]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hα_sub : (N : ℝ) * u 0 - ((m + 1 : ℤ) : ℝ) = α - 1 := by push_cast; dsimp only [α]; ring
    have hβ_sub : (N : ℝ) * u 1 - ((n + 1 : ℤ) : ℝ) = β - 1 := by push_cast; dsimp only [β]; ring
    rw [hα_sub, hβ_sub]
    abel
  rcases le_total β α with hβα | hαβ
  · left
    refine ⟨hβα, ?_⟩
    have hval := courantHat5D_lower_triangle hβ0 hβα hα1.le
    rw [hsum_eq, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, zero_smul, add_zero]
  · right
    refine ⟨hαβ, ?_⟩
    have hval := courantHat5D_upper_triangle hα0 hαβ hβ1.le
    rw [hsum_eq, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, zero_smul, add_zero]

/-- Uniform Courant piecewise-linear approximation of ANY continuous `f : Euc2 → Euc5` on
`ClosedD2` within any `ε > 0`, with image contained in finitely many affine 2-planes in `Euc5`! -/
theorem exists_courant_pl_approx_5d (f : Euc2 → Euc5) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Euc2 → Euc5) (κ : Type) (_ : Fintype κ) (a b c : κ → Euc5),
      Continuous G ∧
      (∀ u ∈ ClosedD2, ‖G u - f u‖ < ε) ∧
      (∀ u ∈ ClosedD2, ∃ k : κ, G u ∈ affPlane5D (a k) (b k) (c k)) := by
  let Box : Set Euc2 := Metric.closedBall (0 : Euc2) 4
  have hBox_cpt : IsCompact Box := isCompact_closedBall 0 4
  have huc : UniformContinuousOn f Box := hBox_cpt.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h2_lt : 2 / (N : ℝ) < δ := by
    have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hgt : 2 / δ < (N : ℝ) := lt_of_lt_of_le hN0 hle
    exact (div_lt_iff₀ hN_pos).mpr (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hgt)
  let Idx := {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ×
             {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} × Bool
  let a : Idx → Euc5 := fun k => f (gridPt5D N (k.1.1, k.2.1.1))
  let b : Idx → Euc5 := fun k =>
    if k.2.2 then f (gridPt5D N (k.1.1 + 1, k.2.1.1)) else f (gridPt5D N (k.1.1, k.2.1.1 + 1))
  let c : Idx → Euc5 := fun k => f (gridPt5D N (k.1.1 + 1, k.2.1.1 + 1))
  refine ⟨courantInterp5D f N, Idx, inferInstance, a, b, c, continuous_courantInterp5D f N, ?_, ?_⟩
  · intro u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hu0 : |u 0| ≤ 1 := by
      have hsq : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 1)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have hu1 : |u 1| ≤ 1 := by
      have hsq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 0)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have htri := courantInterp5D_eq_triangle_bary (f := f) hN1 hu0 hu1
    set m : ℤ := ⌊(N : ℝ) * u 0⌋
    set n : ℤ := ⌊(N : ℝ) * u 1⌋
    set α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    set β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    obtain ⟨_, _, hα0, hα1, hβ0, hβ1, hcase⟩ := htri
    have hvert_dist : ∀ (di dj : ℤ), (di = 0 ∨ di = 1) → (dj = 0 ∨ dj = 1) →
        ‖gridPt5D N (m + di, n + dj) - u‖ < δ ∧ gridPt5D N (m + di, n + dj) ∈ Box := by
      intro di dj hdi hdj
      have hdx : |(gridPt5D N (m + di, n + dj)) 0 - u 0| ≤ 1 / (N : ℝ) := by
        change |((m + di : ℤ) : ℝ) / (N : ℝ) - u 0| ≤ 1 / (N : ℝ)
        have hEq : ((m + di : ℤ) : ℝ) / (N : ℝ) - u 0 = ((di : ℝ) - α) / (N : ℝ) := by
          push_cast; dsimp only [α]; field_simp [ne_of_gt hN_pos]; ring
        rw [hEq, abs_div, abs_of_pos hN_pos]
        apply div_le_div_of_nonneg_right _ hN_pos.le
        rcases hdi with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
      have hdy : |(gridPt5D N (m + di, n + dj)) 1 - u 1| ≤ 1 / (N : ℝ) := by
        change |((n + dj : ℤ) : ℝ) / (N : ℝ) - u 1| ≤ 1 / (N : ℝ)
        have hEq : ((n + dj : ℤ) : ℝ) / (N : ℝ) - u 1 = ((dj : ℝ) - β) / (N : ℝ) := by
          push_cast; dsimp only [β]; field_simp [ne_of_gt hN_pos]; ring
        rw [hEq, abs_div, abs_of_pos hN_pos]
        apply div_le_div_of_nonneg_right _ hN_pos.le
        rcases hdj with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
      have hnorm_sq : ‖gridPt5D N (m + di, n + dj) - u‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hx2 : ((gridPt5D N (m + di, n + dj)) 0 - u 0) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hy2 : ((gridPt5D N (m + di, n + dj)) 1 - u 1) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        have h2 : 2 * (1 / (N : ℝ)) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
          have : (2 / (N : ℝ)) ^ 2 = 4 * (1 / (N : ℝ)) ^ 2 := by ring
          nlinarith [sq_nonneg (1 / (N : ℝ))]
        linarith
      have hnorm_le : ‖gridPt5D N (m + di, n + dj) - u‖ ≤ 2 / (N : ℝ) := by
        nlinarith [norm_nonneg (gridPt5D N (m + di, n + dj) - u),
          div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le]
      have hlt : ‖gridPt5D N (m + di, n + dj) - u‖ < δ := lt_of_le_of_lt hnorm_le h2_lt
      have hmem : gridPt5D N (m + di, n + dj) ∈ Box := by
        rw [mem_closedBall_zero_iff]
        have hle1 : (2 : ℝ) / (N : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
        have htr : ‖gridPt5D N (m + di, n + dj)‖ ≤ ‖u‖ + ‖gridPt5D N (m + di, n + dj) - u‖ :=
          norm_le_insert' _ _
        linarith
      exact ⟨hlt, hmem⟩
    have huBox : u ∈ Box := mem_closedBall_zero_iff.mpr (hu_norm.trans (by norm_num))
    have hclose : ∀ (di dj : ℤ), (di = 0 ∨ di = 1) → (dj = 0 ∨ dj = 1) →
        ‖f (gridPt5D N (m + di, n + dj)) - f u‖ < ε := fun di dj hdi hdj => by
      obtain ⟨hlt, hmem⟩ := hvert_dist di dj hdi hdj
      simpa [dist_eq_norm] using hδ _ hmem u huBox (by simpa [dist_eq_norm] using hlt)
    have hconv_lt : ∀ {w₁ w₂ w₃ : ℝ} {x₁ x₂ x₃ : Euc5},
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        ‖x₁ - f u‖ < ε → ‖x₂ - f u‖ < ε → ‖x₃ - f u‖ < ε →
        ‖(w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - f u‖ < ε := by
      intro w₁ w₂ w₃ x₁ x₂ x₃ hw1 hw2 hw3 hsum h1 h2 h3
      have hrew : (w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - f u =
          w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u) := by
        have h1f : f u = (w₁ + w₂ + w₃) • f u := by rw [hsum, one_smul]
        conv_lhs => rw [h1f]
        simp only [smul_sub, add_smul]; abel
      rw [hrew]
      have htr : ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u)‖ ≤
          w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ := by
        calc ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u)‖
            ≤ ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u)‖ + ‖w₃ • (x₃ - f u)‖ := norm_add_le _ _
          _ ≤ ‖w₁ • (x₁ - f u)‖ + ‖w₂ • (x₂ - f u)‖ + ‖w₃ • (x₃ - f u)‖ := by
              linarith [norm_add_le (w₁ • (x₁ - f u)) (w₂ • (x₂ - f u))]
          _ = w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw1,
                Real.norm_of_nonneg hw2, Real.norm_of_nonneg hw3]
      have hlt_sum : w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ < (w₁ + w₂ + w₃) * ε := by
        by_cases h1p : 0 < w₁
        · nlinarith
        · by_cases h2p : 0 < w₂
          · nlinarith
          · have h3p : 0 < w₃ := by linarith
            nlinarith
      rw [hsum, one_mul] at hlt_sum
      linarith
    rcases hcase with ⟨hβα, heq⟩ | ⟨hαβ, heq⟩
    · rw [heq]
      refine hconv_lt (by linarith) (by linarith) hβ0 (by ring) ?_ ?_ ?_
      · simpa using hclose 0 0 (Or.inl rfl) (Or.inl rfl)
      · simpa using hclose 1 0 (Or.inr rfl) (Or.inl rfl)
      · simpa using hclose 1 1 (Or.inr rfl) (Or.inr rfl)
    · rw [heq]
      refine hconv_lt (by linarith) (by linarith) hα0 (by ring) ?_ ?_ ?_
      · simpa using hclose 0 0 (Or.inl rfl) (Or.inl rfl)
      · simpa using hclose 0 1 (Or.inl rfl) (Or.inr rfl)
      · simpa using hclose 1 1 (Or.inr rfl) (Or.inr rfl)
  · intro u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hu0 : |u 0| ≤ 1 := by
      have hsq : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 1)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have hu1 : |u 1| ≤ 1 := by
      have hsq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 0)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    obtain ⟨hm, hn, _, _, _, _, hcase⟩ := courantInterp5D_eq_triangle_bary (f := f) hN1 hu0 hu1
    set m : ℤ := ⌊(N : ℝ) * u 0⌋
    set n : ℤ := ⌊(N : ℝ) * u 1⌋
    set α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    set β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    rcases hcase with ⟨_, heq⟩ | ⟨_, heq⟩
    · refine ⟨(⟨m, hm⟩, ⟨n, hn⟩, true), α - β, β, ?_⟩
      rw [heq]; dsimp only [a, b, c]; simp only [↓reduceIte, smul_sub, sub_smul, one_smul]; abel
    · refine ⟨(⟨m, hm⟩, ⟨n, hn⟩, false), β - α, α, ?_⟩
      rw [heq]; dsimp only [a, b, c]
      simp only [Bool.false_eq_true, ↓reduceIte, smul_sub, sub_smul, one_smul]; abel

/-- **5D Sard Shift Lemma (`2 + 2 = 4 < 5`)**:
For ANY finite family of affine 2-planes `affPlane5D (a k) (b k) (c k)` and ANY countable family of
`DifferentiableOn` maps `ψ i : Euc 2 → Euc 5` on `U i ⊆ Euc 2`, EVERY ball `Metric.ball 0 r` (`r > 0`)
contains a shift vector `v` such that NO shifted plane `affPlane5D (a k) (b k) (c k) - v` meets ANY
image `ψ i '' U i`! -/
theorem exists_mem_ball_avoid_fin_affPlanes_and_smooth2DTrace_5d
    {κ : Type*} [Fintype κ] (a b c : κ → Euc5)
    {ι : Type*} [Countable ι] (U : ι → Set (Euc 2)) (ψ : ι → Euc 2 → Euc5)
    (hψ : ∀ i, DifferentiableOn ℝ (ψ i) (U i)) {r : ℝ} (hr : 0 < r) :
    ∃ v : Euc5, ‖v‖ < r ∧
      ∀ (k : κ) (x : Euc5), x ∈ affPlane5D (a k) (b k) (c k) →
      ∀ (i : ι) (y : Euc 2), y ∈ U i → x - v ≠ ψ i y := by
  let p0 : Euc 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 : Euc 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p23Lin : Euc 4 →ₗ[ℝ] Euc 2 :=
    { toFun := fun z => WithLp.toLp 2 ![z 2, z 3]
      map_add' := fun z₁ z₂ => by ext j; fin_cases j <;> rfl
      map_smul' := fun c z => by ext j; fin_cases j <;> rfl }
  let p23 : Euc 4 →L[ℝ] Euc 2 := p23Lin.toContinuousLinearMap
  let S : ι → Set (Euc 4) := fun i => p23 ⁻¹' (U i)
  let Φ : κ → ι → Euc 4 → Euc5 := fun k i z =>
    a k + (p0 z) • (b k - a k) + (p1 z) • (c k - a k) - ψ i (p23 z)
  have hnull : ∀ p : κ × ι, volume (Φ p.1 p.2 '' S p.2) = 0 := by
    rintro ⟨k, i⟩
    refine volume_image_eq_zero_of_lt (by norm_num : 4 < 5) ?_
    have haff : Differentiable ℝ (fun z : Euc 4 =>
        a k + (p0 z) • (b k - a k) + (p1 z) • (c k - a k)) :=
      ((differentiable_const (a k)).add (p0.differentiable.smul_const (b k - a k))).add
        (p1.differentiable.smul_const (c k - a k))
    have hψ_comp : DifferentiableOn ℝ (fun z : Euc 4 => ψ i (p23 z)) (S i) :=
      (hψ i).comp p23.differentiable.differentiableOn (fun _ hz => hz)
    exact haff.differentiableOn.sub hψ_comp
  let bad : Set Euc5 := ⋃ p : κ × ι, Φ p.1 p.2 '' S p.2
  have hbad_null : volume bad = 0 := by
    rw [measure_iUnion_null_iff]
    exact hnull
  have hball_ne : volume (Metric.ball (0 : Euc5) r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hr)
  have hnot_sub : ¬ Metric.ball (0 : Euc5) r ⊆ bad := fun hsub =>
    hball_ne (measure_mono_null hsub hbad_null)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨v, by simpa [Metric.mem_ball, dist_zero_right] using hv_ball, ?_⟩
  intro k x hx i y hy heq
  rcases hx with ⟨s, t, rfl⟩
  apply hv_not
  refine Set.mem_iUnion.mpr ⟨(k, i), WithLp.toLp 2 ![s, t, y 0, y 1], ?_, ?_⟩
  · change WithLp.toLp 2 ![y 0, y 1] ∈ U i
    have hy_eq : WithLp.toLp 2 ![y 0, y 1] = y := by ext j; fin_cases j <;> rfl
    rwa [hy_eq]
  · change a k + s • (b k - a k) + t • (c k - a k) - ψ i (WithLp.toLp 2 ![y 0, y 1]) = v
    have hy_eq : WithLp.toLp 2 ![y 0, y 1] = y := by ext j; fin_cases j <;> rfl
    rw [hy_eq, ← heq]; abel

/-- Single chart-ball induction step for 5D general-position avoidance of a closed `IsSmooth2DTrace5D`
obstacle `Z`: pushes `F_cur` off `Z` on `Metric.closedBall u₀ r` while preserving `F_cur ∉ Z` on
compact `K`, staying inside open `Ω'`, and leaving `F_cur` untouched outside `Metric.ball u₀ (2 * r)`! -/
private theorem exists_disc_avoid_smooth2DTrace_step_5d
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F_cur : C(ClosedD2, X)) {Z : Set X} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    {Ω' : Set (ClosedD2 × X)} (hΩ'_open : IsOpen Ω') (hF_Ω' : ∀ u : ClosedD2, (u, F_cur u) ∈ Ω')
    {K : Set ClosedD2} (hK_closed : IsClosed K) (hK_avoid : ∀ u ∈ K, F_cur u ∉ Z)
    {e : OpenPartialHomeomorph X Euc5} (he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X)
    {u₀ : ClosedD2} {r : ℝ} (hr : 0 < r) (h2r_lt : 2 * r < 1 - ‖u₀.1‖)
    {y₀ : Euc5} {R : ℝ} (hball_tgt : Metric.ball y₀ R ⊆ e.target)
    (hF_in_ball : ∀ u ∈ Metric.closedBall u₀ (2 * r), F_cur u ∈ e.symm '' Metric.ball y₀ R) :
    ∃ F_next : C(ClosedD2, X),
      (∀ u : ClosedD2, (u, F_next u) ∈ Ω') ∧
      (∀ u : ClosedD2, u ∉ Metric.ball u₀ (2 * r) → F_next u = F_cur u) ∧
      (∀ u ∈ K ∪ Metric.closedBall u₀ r, F_next u ∉ Z) := by
  classical
  let C : Set ClosedD2 := Metric.closedBall u₀ (2 * r)
  have hC_cpt : IsCompact C := isCompact_closedBall u₀ (2 * r)
  have hF_src : ∀ u ∈ C, F_cur u ∈ e.source ∧ e (F_cur u) ∈ Metric.ball y₀ R := fun u hu => by
    obtain ⟨y, hy, hyeq⟩ := hF_in_ball u hu
    have hsrc : F_cur u ∈ e.source := hyeq ▸ e.map_target (hball_tgt hy)
    have heeq : e (F_cur u) = y := by rw [← hyeq, e.right_inv (hball_tgt hy)]
    exact ⟨hsrc, heeq.symm ▸ hy⟩
  -- Open safety set `G_open ⊆ ClosedD2 × Euc5` capturing target ball, `Ω'`, and avoidance of `Z` on `K`!
  let G_open : Set (ClosedD2 × Euc5) :=
    {p | p.2 ∈ Metric.ball y₀ R ∧ (p.1, e.symm p.2) ∈ Ω' ∧ (p.1 ∈ K → e.symm p.2 ∉ Z)}
  have hG_open : IsOpen G_open := by
    have h1 : IsOpen {p : ClosedD2 × Euc5 | p.2 ∈ Metric.ball y₀ R} :=
      Metric.isOpen_ball.preimage continuous_snd
    have hmap_cont : ContinuousOn (fun p : ClosedD2 × Euc5 => (p.1, e.symm p.2))
        (Set.univ ×ˢ Metric.ball y₀ R) :=
      continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd
        (fun p hp => hball_tgt hp.2))
    have h2 : IsOpen ((Set.univ ×ˢ Metric.ball y₀ R) ∩
        (fun p : ClosedD2 × Euc5 => (p.1, e.symm p.2)) ⁻¹' Ω') :=
      hmap_cont.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hΩ'_open
    have h3 : IsOpen ((Set.univ ×ˢ Metric.ball y₀ R) ∩
        (fun p : ClosedD2 × Euc5 => (p.1, e.symm p.2)) ⁻¹' ((Kᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Zᶜ))) :=
      hmap_cont.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball)
        ((hK_closed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hZ_closed.isOpen_compl))
    have hEq : G_open =
        ((Set.univ ×ˢ Metric.ball y₀ R) ∩ (fun p : ClosedD2 × Euc5 => (p.1, e.symm p.2)) ⁻¹' Ω') ∩
        ((Set.univ ×ˢ Metric.ball y₀ R) ∩
          (fun p : ClosedD2 × Euc5 => (p.1, e.symm p.2)) ⁻¹' ((Kᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Zᶜ))) := by
      ext ⟨u, y⟩
      simp only [G_open, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage,
        Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, and_true, imp_iff_not_or]
      tauto
    rw [hEq]
    exact h2.inter h3
  have hF_in_G : ∀ u ∈ C, (u, e (F_cur u)) ∈ G_open := fun u hu => by
    obtain ⟨hsrc, hball⟩ := hF_src u hu
    refine ⟨hball, ?_, ?_⟩
    · simpa [e.left_inv hsrc] using hF_Ω' u
    · intro huK; simpa [e.left_inv hsrc] using hK_avoid u huK
  -- Extract a uniform perturbation radius `ε > 0` across compact `C`!
  have heF_contOn : ContinuousOn (fun u : ClosedD2 => e (F_cur u)) C :=
    e.continuousOn.comp F_cur.continuous.continuousOn (fun u hu => (hF_src u hu).1)
  have hex_loc : ∀ u : C, ∃ (δu ηu : ℝ), 0 < δu ∧ 0 < ηu ∧
      ∀ v ∈ C, dist v u.1 < δu → ∀ y : Euc5, ‖y - e (F_cur v)‖ < ηu → (v, y) ∈ G_open := by
    intro u
    have hnhds : G_open ∈ 𝓝 (u.1, e (F_cur u.1)) := hG_open.mem_nhds (hF_in_G u.1 u.2)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
    obtain ⟨δ1, hδ1, hball1⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨η, hη, hballB⟩ := Metric.mem_nhds_iff.mp hB
    have hcont_at := Metric.continuousWithinAt_iff.mp (heF_contOn u.1 u.2) (η / 2) (half_pos hη)
    obtain ⟨δ2, hδ2, hδ2_prop⟩ := hcont_at
    refine ⟨min δ1 δ2, η / 2, lt_min hδ1 hδ2, half_pos hη, fun v hv hdist y hy => ?_⟩
    have hvA : v ∈ A := hball1 (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hv2 : dist (e (F_cur v)) (e (F_cur u.1)) < η / 2 :=
      hδ2_prop hv (lt_of_lt_of_le hdist (min_le_right _ _))
    have hyB : y ∈ B := by
      apply hballB
      rw [Metric.mem_ball]
      have htr : dist y (e (F_cur u.1)) ≤ dist y (e (F_cur v)) + dist (e (F_cur v)) (e (F_cur u.1)) :=
        dist_triangle _ _ _
      rw [dist_eq_norm y (e (F_cur v))] at htr
      linarith
    exact hAB ⟨hvA, hyB⟩
  choose δu ηu hδu_pos hηu_pos hloc_prop using hex_loc
  obtain ⟨S_fin, hS_cov⟩ := hC_cpt.elim_finite_subcover
    (fun u : C => Metric.ball u.1 (δu u)) (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδu_pos ⟨u, hu⟩)⟩)
  have hS_ne : S_fin.Nonempty := by
    have hu0C : u₀ ∈ C := Metric.mem_closedBall_self (by positivity)
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (hS_cov hu0C)
    exact ⟨u, hu⟩
  let ε : ℝ := S_fin.inf' hS_ne ηu
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr fun u _ => hηu_pos u
  have hε_safe : ∀ u ∈ C, ∀ y : Euc5, ‖y - e (F_cur u)‖ < ε → (u, y) ∈ G_open := by
    intro u hu y hy
    obtain ⟨w, hwS, huw⟩ := Set.mem_iUnion₂.mp (hS_cov hu)
    have hε_le : ε ≤ ηu w := Finset.inf'_le ηu hwS
    exact hloc_prop w u hu (Metric.mem_ball.mp huw) y (lt_of_lt_of_le hy hε_le)
  -- Radial projection `projC : Euc2 → C` (`Metric.closedBall u₀.1 (2*r) ⊆ ClosedD2` since `2*r < 1 - ‖u₀‖`!)
  let projC_val : Euc2 → Euc2 := fun x =>
    u₀.1 + (max (1 : ℝ) (‖x - u₀.1‖ / (2 * r)))⁻¹ • (x - u₀.1)
  have hprojC_cont_val : Continuous projC_val :=
    continuous_const.add
      (((continuous_const.max ((continuous_id.sub continuous_const).norm.div_const (2 * r))).inv₀
        fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).smul
        (continuous_id.sub continuous_const))
  have hprojC_dist : ∀ x : Euc2, ‖projC_val x - u₀.1‖ ≤ 2 * r := fun x => by
    dsimp only [projC_val]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
    have h2r : 0 < 2 * r := by positivity
    by_cases h : ‖x - u₀.1‖ / (2 * r) ≤ 1
    · rw [max_eq_left h, inv_one, one_mul]
      exact (div_le_one h2r).mp h
    · push Not at h
      rw [max_eq_right h.le]
      have hne : ‖x - u₀.1‖ ≠ 0 := by
        have : 2 * r < ‖x - u₀.1‖ := (one_lt_div h2r).mp h
        linarith
      field_simp [ne_of_gt h2r, hne]
      exact le_rfl
  have hprojC_memD2 : ∀ x : Euc2, projC_val x ∈ ClosedD2 := fun x => by
    rw [mem_closedBall_zero_iff]
    have htr : ‖projC_val x‖ ≤ ‖u₀.1‖ + ‖projC_val x - u₀.1‖ := norm_le_insert' _ _
    linarith [hprojC_dist x]
  let projC : Euc2 → ClosedD2 := fun x => ⟨projC_val x, hprojC_memD2 x⟩
  have hprojC_cont : Continuous projC := continuous_induced_rng.mpr hprojC_cont_val
  have hprojC_in_C : ∀ x : Euc2, projC x ∈ C := fun x => by
    change dist (projC_val x) u₀.1 ≤ 2 * r
    rw [dist_eq_norm]; exact hprojC_dist x
  have hprojC_eq_self : ∀ u ∈ C, projC u.1 = u := fun u hu => by
    apply Subtype.ext
    dsimp only [projC, projC_val]
    have hle : ‖u.1 - u₀.1‖ / (2 * r) ≤ 1 := by
      have hd : ‖u.1 - u₀.1‖ ≤ 2 * r := by
        simpa [C, Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hu
      exact (div_le_one (by positivity)).mpr hd
    rw [max_eq_left hle, inv_one, one_smul, add_sub_cancel]
  -- Global continuous chart map `f := e ∘ F_cur ∘ projC : Euc2 → Euc5`, Courant PL approx `G`, & Sard shift `v`!
  let f : Euc2 → Euc5 := fun x => e (F_cur (projC x))
  have hf_cont : Continuous f :=
    heF_contOn.comp_continuous hprojC_cont hprojC_in_C
  obtain ⟨G, κ, _, a, b, c, hG_cont, hG_close, hG_planes⟩ :=
    exists_courant_pl_approx_5d f hf_cont (half_pos hε_pos)
  obtain ⟨ι, hcnt, s, φ, hφ_md, hZ_cov⟩ := hZ_trace
  obtain ⟨v, hv_lt, hv_miss⟩ := exists_mem_ball_avoid_fin_affPlanes_and_smooth2DTrace_5d a b c
    (fun i => s i ∩ φ i ⁻¹' e.source) (fun i => e ∘ φ i)
    (fun i => differentiableOn_chart_comp_of_mdifferentiableOn he_atlas (hφ_md i)) (half_pos hε_pos)
  -- Blending cutoff `ρ(u) = 1` on `closedBall u₀ r`, `0` outside `ball u₀ (3*r/2)`!
  let ρ : ClosedD2 → ℝ := fun u => max 0 (min 1 (3 - 2 * dist u u₀ / r))
  have hρ_cont : Continuous ρ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const r)))
  have hρ_bounds : ∀ u, 0 ≤ ρ u ∧ ρ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hρ_one : ∀ u ∈ Metric.closedBall u₀ r, ρ u = 1 := fun u hu => by
    dsimp only [ρ]
    have hd : dist u u₀ ≤ r := Metric.mem_closedBall.mp hu
    have hge : 1 ≤ 3 - 2 * dist u u₀ / r := by
      have : 2 * dist u u₀ / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
      linarith
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hρ_zero : ∀ u, 3 * r / 2 ≤ dist u u₀ → ρ u = 0 := fun u hu => by
    dsimp only [ρ]
    have hle : 3 - 2 * dist u u₀ / r ≤ 0 := by
      have : 3 ≤ 2 * dist u u₀ / r := by rw [le_div_iff₀ hr]; linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans hle)
  let y_blend : ClosedD2 → Euc5 := fun u => (1 - ρ u) • f u.1 + ρ u • (G u.1 - v)
  have hy_blend_cont : Continuous y_blend :=
    ((continuous_const.sub hρ_cont).smul (hf_cont.comp continuous_subtype_val)).add
      (hρ_cont.smul ((hG_cont.comp continuous_subtype_val).sub continuous_const))
  have hy_blend_safe : ∀ u ∈ C, (u, y_blend u) ∈ G_open := by
    intro u hu
    apply hε_safe u hu
    have hfu : f u.1 = e (F_cur u) := by dsimp only [f]; rw [hprojC_eq_self u hu]
    have hrew : y_blend u - e (F_cur u) = ρ u • ((G u.1 - f u.1) - v) := by
      dsimp only [y_blend]; rw [hfu]; module
    rw [hrew, norm_smul, Real.norm_of_nonneg (hρ_bounds u).1]
    have hGv : ‖(G u.1 - f u.1) - v‖ < ε := by
      have htr := norm_sub_le (G u.1 - f u.1) v
      linarith [hG_close u.1 u.2, hv_lt]
    nlinarith [(hρ_bounds u).2, norm_nonneg ((G u.1 - f u.1) - v)]
  -- Assemble `F_next` glued across the open cover `Metric.ball u₀ (2 * r)` and `(Metric.closedBall u₀ (3*r/2))ᶜ`!
  let F_next_fun : ClosedD2 → X := fun u =>
    if u ∈ Metric.ball u₀ (2 * r) then e.symm (y_blend u) else F_cur u
  have hF_next_cont : Continuous F_next_fun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ Metric.ball u₀ (2 * r)
    · have hev : F_next_fun =ᶠ[𝓝 u] fun w => e.symm (y_blend w) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
        simp only [F_next_fun, hw, ↓reduceIte]
      rw [continuousAt_congr hev]
      have hy_tgt : y_blend u ∈ e.target :=
        hball_tgt (hy_blend_safe u (Metric.ball_subset_closedBall hu)).1
      exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy_tgt)).comp
        hy_blend_cont.continuousAt
    · have hu_out : u ∈ (Metric.closedBall u₀ (3 * r / 2))ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        have hge : 2 * r ≤ dist u u₀ := not_lt.mp (by simpa [Metric.mem_ball] using hu)
        linarith
      have hev : F_next_fun =ᶠ[𝓝 u] F_cur := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu_out] with w hw
        by_cases hwb : w ∈ Metric.ball u₀ (2 * r)
        · simp only [F_next_fun, hwb, ↓reduceIte]
          have hwC : w ∈ C := Metric.ball_subset_closedBall hwb
          have hdist_gt : 3 * r / 2 < dist w u₀ := not_le.mp (by simpa [Metric.mem_closedBall] using hw)
          have hρ0 : ρ w = 0 := hρ_zero w hdist_gt.le
          have hy_eq : y_blend w = e (F_cur w) := by
            dsimp only [y_blend]; rw [hρ0, sub_zero, one_smul, zero_smul, add_zero]
            dsimp only [f]; rw [hprojC_eq_self w hwC]
          rw [hy_eq, e.left_inv (hF_src w hwC).1]
        · simp only [F_next_fun, hwb, ↓reduceIte]
      rw [continuousAt_congr hev]
      exact F_cur.continuous.continuousAt
  refine ⟨⟨F_next_fun, hF_next_cont⟩, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ Metric.ball u₀ (2 * r)
    · simp only [ContinuousMap.coe_mk, F_next_fun, hu, ↓reduceIte]
      exact (hy_blend_safe u (Metric.ball_subset_closedBall hu)).2.1
    · simp only [ContinuousMap.coe_mk, F_next_fun, hu, ↓reduceIte]
      exact hF_Ω' u
  · intro u hu
    simp only [ContinuousMap.coe_mk, F_next_fun, hu, ↓reduceIte]
  · intro u hu
    rcases hu with huK | huB
    · by_cases hbu : u ∈ Metric.ball u₀ (2 * r)
      · simp only [ContinuousMap.coe_mk, F_next_fun, hbu, ↓reduceIte]
        exact (hy_blend_safe u (Metric.ball_subset_closedBall hbu)).2.2 huK
      · simp only [ContinuousMap.coe_mk, F_next_fun, hbu, ↓reduceIte]
        exact hK_avoid u huK
    · have hbu : u ∈ Metric.ball u₀ (2 * r) := by
        rw [Metric.mem_ball]; have := Metric.mem_closedBall.mp huB; linarith
      simp only [ContinuousMap.coe_mk, F_next_fun, hbu, ↓reduceIte]
      have hy_tgt : y_blend u ∈ e.target :=
        hball_tgt (hy_blend_safe u (Metric.ball_subset_closedBall hbu)).1
      have hρ1 : ρ u = 1 := hρ_one u huB
      have hy_eq : y_blend u = G u.1 - v := by
        dsimp only [y_blend]; rw [hρ1, sub_self, zero_smul, one_smul, zero_add]
      intro hmemZ
      obtain ⟨i, y, hys, hyφ⟩ := Set.mem_iUnion.mp (hZ_cov hmemZ)
      have hsrc_φ : φ i y ∈ e.source := hyφ.symm ▸ e.map_target hy_tgt
      obtain ⟨k, hGk⟩ := hG_planes u.1 u.2
      have hcontra : G u.1 - v = e (φ i y) := by
        rw [← hy_eq, hyφ, e.right_inv hy_tgt]
      exact hv_miss k (G u.1) hGk i y ⟨hys, hsrc_φ⟩ hcontra

/-- **MAIN PART-2 THEOREM — UNCONDITIONAL 5D GENERAL-POSITION AVOIDANCE OF ANY CLOSED
`IsSmooth2DTrace5D` OBSTACLE**:
Given ANY continuous disc `F : C(ClosedD2, X)` in a smooth 5-manifold `X`, ANY closed
`IsSmooth2DTrace5D` obstacle `Z ⊆ X` disjoint from `F(BoundaryS1)`, and ANY open neighborhood
`Ω ⊆ ClosedD2 × X` of the graph `{(u, F u) | u ∈ ClosedD2}`, there exists a continuous disc
`F' : C(ClosedD2, X)` completely avoiding `Z`, agreeing with `F` on `BoundaryS1`, and staying
inside `Ω`! -/
theorem exists_disc_avoid_smooth2DTrace_5d
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F : C(ClosedD2, X)) {Z : Set X} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    (hbdry : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F u ∉ Z)
    {Ω : Set (ClosedD2 × X)} (hΩ_open : IsOpen Ω) (hF_Ω : ∀ u : ClosedD2, (u, F u) ∈ Ω) :
    ∃ F' : C(ClosedD2, X),
      (∀ u : ClosedD2, F' u ∉ Z) ∧
      (∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F' u = F u) ∧
      (∀ u : ClosedD2, (u, F' u) ∈ Ω) := by
  classical
  let K_bad : Set ClosedD2 := F ⁻¹' Z
  have hKbad_cpt : IsCompact K_bad := (hZ_closed.preimage F.continuous).isCompact
  -- Around each `u ∈ K_bad`, pick a chart ball and a domain ball `Metric.ball u (2 * r)` disjoint from `BoundaryS1`!
  have hcover_pt : ∀ u : K_bad,
      ∃ (r : ℝ) (e : OpenPartialHomeomorph X Euc5) (y₀ : Euc5) (R : ℝ),
        0 < r ∧ 2 * r < 1 - ‖u.1.1‖ ∧
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X ∧
        0 < R ∧ Metric.ball y₀ R ⊆ e.target ∧
        ∀ w ∈ Metric.closedBall u.1 (2 * r), F w ∈ e.symm '' Metric.ball y₀ R := by
    intro u
    have hu_lt1 : ‖u.1.1‖ < 1 := by
      have hle : ‖u.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.1.2
      refine lt_of_le_of_ne hle fun hEq => hbdry u.1 ?_ u.2
      exact mem_sphere_zero_iff_norm.mpr hEq
    let e := chartAt Euc5 (F u.1)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X :=
      IsManifold.chart_mem_maximalAtlas (F u.1)
    have hsrc : F u.1 ∈ e.source := mem_chart_source Euc5 (F u.1)
    obtain ⟨R, hR_pos, hball_tgt⟩ := Metric.isOpen_iff.mp e.open_target (e (F u.1)) (e.map_source hsrc)
    let V : Set X := e.symm '' Metric.ball (e (F u.1)) R
    have hV_open : IsOpen V := by
      have hEq : V = e.source ∩ e ⁻¹' Metric.ball (e (F u.1)) R := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨e.map_target (hball_tgt hy), by simpa [e.right_inv (hball_tgt hy)] using hy⟩
        · rintro ⟨hx, hball⟩
          exact ⟨e x, hball, e.left_inv hx⟩
      rw [hEq]
      exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hFu_V : F u.1 ∈ V := ⟨e (F u.1), Metric.mem_ball_self hR_pos, e.left_inv hsrc⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (hV_open.preimage F.continuous) u.1 hFu_V
    let r : ℝ := min (ρ / 4) ((1 - ‖u.1.1‖) / 4)
    have hr_pos : 0 < r := lt_min (by positivity) (by linarith)
    refine ⟨r, e, e (F u.1), R, hr_pos, by linarith [min_le_right (ρ / 4) ((1 - ‖u.1.1‖) / 4)],
      he, hR_pos, hball_tgt, fun w hw => hρ_sub ?_⟩
    rw [Metric.mem_ball]
    have hd : dist w u.1 ≤ 2 * r := Metric.mem_closedBall.mp hw
    have hr1 : r ≤ ρ / 4 := min_le_left _ _
    linarith
  choose r_pt e_pt y0_pt R_pt hr_pos h2r_lt he_atlas hR_pos hball_tgt hF_cball using hcover_pt
  obtain ⟨S_fin, hS_cov⟩ := hKbad_cpt.elim_finite_subcover
    (fun u : K_bad => Metric.ball u.1 (r_pt u)) (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_pos ⟨u, hu⟩)⟩)
  -- Enumerate `S_fin` by `Fin m`!
  let m : ℕ := S_fin.card
  let enum : Fin m ≃ S_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe S_fin)).symm
  let uJ : Fin m → ClosedD2 := fun j => (enum j).1.1
  let rJ : Fin m → ℝ := fun j => r_pt (enum j).1
  let eJ : Fin m → OpenPartialHomeomorph X Euc5 := fun j => e_pt (enum j).1
  let y0J : Fin m → Euc5 := fun j => y0_pt (enum j).1
  let RJ : Fin m → ℝ := fun j => R_pt (enum j).1
  -- Build ONE open graph neighborhood `Ω' ⊆ Ω` forcing every `u ∈ closedBall (uJ j) (2 * rJ j)` into `(eJ j).symm '' ball (y0J j) (RJ j)`!
  let V_open : Fin m → Set X := fun j => (eJ j).symm '' Metric.ball (y0J j) (RJ j)
  have hVJ_open : ∀ j, IsOpen (V_open j) := fun j => by
    have hEq : V_open j = (eJ j).source ∩ (eJ j) ⁻¹' Metric.ball (y0J j) (RJ j) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(eJ j).map_target (hball_tgt (enum j).1 hy),
          by simpa [(eJ j).right_inv (hball_tgt (enum j).1 hy)] using hy⟩
      · rintro ⟨hx, hball⟩
        exact ⟨(eJ j) x, hball, (eJ j).left_inv hx⟩
    rw [hEq]
    exact (eJ j).continuousOn.isOpen_inter_preimage (eJ j).open_source Metric.isOpen_ball
  let ΩJ : Fin m → Set (ClosedD2 × X) := fun j =>
    ((Metric.closedBall (uJ j) (2 * rJ j))ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ V_open j)
  let Ω' : Set (ClosedD2 × X) := Ω ∩ ⋂ j : Fin m, ΩJ j
  have hΩ'_open : IsOpen Ω' :=
    hΩ_open.inter (isOpen_iInter_of_finite fun j =>
      (isClosed_closedBall.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (hVJ_open j)))
  have hF_Ω' : ∀ w : ClosedD2, (w, F w) ∈ Ω' := fun w => by
    refine ⟨hF_Ω w, Set.mem_iInter.mpr fun j => ?_⟩
    by_cases hw : w ∈ Metric.closedBall (uJ j) (2 * rJ j)
    · exact Or.inr ⟨Set.mem_univ w, hF_cball (enum j).1 w hw⟩
    · exact Or.inl ⟨hw, Set.mem_univ (F w)⟩
  let K_0 : Set ClosedD2 := (⋃ j : Fin m, Metric.ball (uJ j) (rJ j))ᶜ
  have hK0_closed : IsClosed K_0 := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl
  have hK0_avoid : ∀ w ∈ K_0, F w ∉ Z := fun w hw hZ => by
    obtain ⟨u, huS, hwu⟩ := Set.mem_iUnion₂.mp (hS_cov hZ)
    apply hw
    exact Set.mem_iUnion.mpr ⟨enum.symm ⟨u, huS⟩, by simpa [uJ, rJ] using hwu⟩
  -- Inductively clear `Metric.closedBall (uJ j) (rJ j)` for `j = 0, ..., m - 1`!
  have hind : ∀ n : ℕ, n ≤ m →
      ∃ F_n : C(ClosedD2, X),
        (∀ w : ClosedD2, (w, F_n w) ∈ Ω') ∧
        (∀ w : ClosedD2, w.1 ∈ BoundaryS1 → F_n w = F w) ∧
        (∀ w ∈ K_0 ∪ ⋃ (j : Fin m) (_ : j.1 < n), Metric.closedBall (uJ j) (rJ j), F_n w ∉ Z) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨F, hF_Ω', fun _ _ => rfl, fun w hw => ?_⟩
      rcases hw with hw0 | hwU
      · exact hK0_avoid w hw0
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
        obtain ⟨hlt, _⟩ := Set.mem_iUnion.mp hj
        omega
    | succ n ih =>
      intro hle
      obtain ⟨F_n, hFn_Ω', hFn_bdry, hFn_avoid⟩ := ih (Nat.le_of_succ_le hle)
      let j : Fin m := ⟨n, hle⟩
      let K_n : Set ClosedD2 := K_0 ∪ ⋃ (l : Fin m) (_ : l.1 < n), Metric.closedBall (uJ l) (rJ l)
      have hKn_closed : IsClosed K_n :=
        hK0_closed.union (isClosed_iUnion_of_finite fun l =>
          isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
      have hFn_in_ball : ∀ w ∈ Metric.closedBall (uJ j) (2 * rJ j),
          F_n w ∈ (eJ j).symm '' Metric.ball (y0J j) (RJ j) := fun w hw => by
        have hmem := Set.mem_iInter.mp (hFn_Ω' w).2 j
        rcases hmem with hnot | hin
        · exact absurd hw hnot.1
        · exact hin.2
      obtain ⟨F_next, hnext_Ω', hnext_out, hnext_avoid⟩ :=
        exists_disc_avoid_smooth2DTrace_step_5d F_n hZ_closed hZ_trace hΩ'_open hFn_Ω'
          hKn_closed hFn_avoid (he_atlas (enum j).1) (hr_pos (enum j).1) (h2r_lt (enum j).1)
          (hball_tgt (enum j).1) hFn_in_ball
      refine ⟨F_next, hnext_Ω', ?_, ?_⟩
      · intro w hwS1
        have hw_out : w ∉ Metric.ball (uJ j) (2 * rJ j) := by
          intro hmem
          have hd : ‖w.1 - (uJ j).1‖ < 2 * rJ j := by
            simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hmem
          have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp hwS1
          have htr : ‖w.1‖ ≤ ‖(uJ j).1‖ + ‖w.1 - (uJ j).1‖ := norm_le_insert' _ _
          linarith [h2r_lt (enum j).1]
        rw [hnext_out w hw_out, hFn_bdry w hwS1]
      · intro w hw
        apply hnext_avoid w
        rcases hw with hw0 | hwU
        · exact Or.inl (Or.inl hw0)
        · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hwU
          obtain ⟨hlt, hwl⟩ := Set.mem_iUnion.mp hl
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hlt', hwl⟩⟩))
          · have hlj : l = j := Fin.ext heq
            exact Or.inr (hlj ▸ hwl)
  obtain ⟨F', hF'_Ω', hF'_bdry, hF'_avoid⟩ := hind m le_rfl
  refine ⟨F', ?_, hF'_bdry, fun u => (hF'_Ω' u).1⟩
  intro u
  apply hF'_avoid u
  by_cases hu : u ∈ K_0
  · exact Or.inl hu
  · right
    have huU : u ∈ ⋃ j : Fin m, Metric.ball (uJ j) (rJ j) := by
      simpa [K_0] using hu
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huU
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, Metric.ball_subset_closedBall hj⟩⟩

/-- **EXACT SAME-SCALE 5D AVOIDANCE (`exists_disc_avoid_smooth2DTrace_5d_same_scale`)**:
Perturbs ANY `< δ`-controlled continuous disc `F : C(ClosedD2, X)` rel `BoundaryS1` so that its
image completely avoids ANY closed `IsSmooth2DTrace5D` obstacle `Z` disjoint from `F(BoundaryS1)`,
preserving **`HasControlDiameter r δ` at the EXACT SAME SCALE `δ`**! -/
theorem exists_disc_avoid_smooth2DTrace_5d_same_scale
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {r : X → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    (F : C(ClosedD2, X)) (hF_ctrl : HasControlDiameter r δ (Set.range F))
    {Z : Set X} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    (hbdry : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F u ∉ Z) :
    ∃ F' : C(ClosedD2, X),
      (∀ u : ClosedD2, F' u ∉ Z) ∧
      (∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F' u = F u) ∧
      HasControlDiameter r δ (Set.range F') := by
  -- Extract strict positive control margin `m > 0` across compact `ClosedD2 × ClosedD2`!
  let margin : ClosedD2 × ClosedD2 → ℝ := fun p =>
    δ (r (F p.1)) - dist (r (F p.1)) (r (F p.2))
  have hmargin_cont : Continuous margin :=
    (δ.continuous_toFun.comp (hr.comp (F.continuous.comp continuous_fst))).sub
      ((hr.comp (F.continuous.comp continuous_fst)).dist
        (hr.comp (F.continuous.comp continuous_snd)))
  have hne : (Set.univ : Set (ClosedD2 × ClosedD2)).Nonempty :=
    ⟨(⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
      Set.mem_univ _⟩
  obtain ⟨p0, _, hp0_min⟩ := isCompact_univ.exists_isMinOn hne hmargin_cont.continuousOn
  let m : ℝ := margin p0
  have hm_pos : 0 < m := sub_pos.mpr (hF_ctrl (F p0.1) ⟨p0.1, rfl⟩ (F p0.2) ⟨p0.2, rfl⟩)
  let Ω : Set (ClosedD2 × X) :=
    {p | dist (r p.2) (r (F p.1)) < m / 4 ∧ |δ (r p.2) - δ (r (F p.1))| < m / 4}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt ((hr.comp continuous_snd).dist (hr.comp (F.continuous.comp continuous_fst)))
      continuous_const).inter
    (isOpen_lt ((δ.continuous_toFun.comp (hr.comp continuous_snd)).sub
      (δ.continuous_toFun.comp (hr.comp (F.continuous.comp continuous_fst)))).abs
      continuous_const)
  have hF_Ω : ∀ u : ClosedD2, (u, F u) ∈ Ω := fun u => by
    simp only [Ω, Set.mem_ofPred_eq, dist_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨F', hF'_avoid, hF'_bdry, hF'_Ω⟩ :=
    exists_disc_avoid_smooth2DTrace_5d F hZ_closed hZ_trace hbdry hΩ_open hF_Ω
  refine ⟨F', hF'_avoid, hF'_bdry, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  have hu := hF'_Ω u
  have hv := hF'_Ω v
  have hmin : m ≤ margin (u, v) := hp0_min (Set.mem_univ (u, v))
  have htr1 : dist (r (F' u)) (r (F' v)) ≤
      dist (r (F' u)) (r (F u)) + dist (r (F u)) (r (F v)) + dist (r (F v)) (r (F' v)) := by
    calc dist (r (F' u)) (r (F' v))
        ≤ dist (r (F' u)) (r (F u)) + dist (r (F u)) (r (F' v)) := dist_triangle _ _ _
      _ ≤ dist (r (F' u)) (r (F u)) + (dist (r (F u)) (r (F v)) + dist (r (F v)) (r (F' v))) := by
          linarith [dist_triangle (r (F u)) (r (F v)) (r (F' v))]
      _ = _ := by ring
  have hv_sym : dist (r (F v)) (r (F' v)) < m / 4 := by
    rw [dist_comm]; exact hv.1
  have hδ_diff : δ (r (F u)) - δ (r (F' u)) < m / 4 := by
    have := (abs_lt.mp hu.2).1; linarith
  dsimp only [margin] at hmin
  linarith [hu.1, hv_sym, hδ_diff, hmin]

end Smooth2DTraceAvoidance5D

/-! ## Part 3 — Interior Clamping, Control-Radius Rescaling, & Middle-Level Controlled `1`-Connectedness -/

section MiddleLevelOneConnected5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- **UNCONDITIONAL Interior Clamping on `CappedCylinder U`**:
Pushes ANY continuous disc `F : C(ClosedD2, CappedCylinder U)` whose boundary lies in
`CappedInterior U` strictly inside `CappedInterior U` rel `BoundaryS1` within ANY open graph
neighborhood `Ω ⊆ ClosedD2 × CappedCylinder U`! -/
theorem exists_interior_disc_of_cappedCylinder_disc {U : Set P}
    (F : C(ClosedD2, CappedCylinder U))
    (hbdry : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F u ∈ CappedInterior U)
    {Ω : Set (ClosedD2 × CappedCylinder U)} (hΩ_open : IsOpen Ω)
    (hF_Ω : ∀ u : ClosedD2, (u, F u) ∈ Ω) :
    ∃ F' : C(ClosedD2, CappedInterior U),
      (∀ u : ClosedD2, u.1 ∈ BoundaryS1 → (F' u).1 = F u) ∧
      (∀ u : ClosedD2, (u, (F' u).1) ∈ Ω) := by
  -- 1. Extract strict interior clearance `η₀ ∈ (0, 1/4]` along compact `BoundaryS1`!
  let bdMargin : BoundaryS1 → ℝ := fun z =>
    min ((F (boundaryS1ToD2 z)).1.2 : ℝ) (1 - ((F (boundaryS1ToD2 z)).1.2 : ℝ))
  have hbd_cont : Continuous bdMargin :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (F.continuous.comp continuous_boundaryS1ToD2)))).min
      (continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (F.continuous.comp continuous_boundaryS1ToD2)))))
  have hS1_ne : (Set.univ : Set BoundaryS1).Nonempty :=
    ⟨⟨WithLp.toLp 2 ![1, 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)]⟩, Set.mem_univ _⟩
  obtain ⟨z0, _, hz0_min⟩ := isCompact_univ.exists_isMinOn hS1_ne hbd_cont.continuousOn
  have hbd_pos : 0 < bdMargin z0 := by
    have hint := hbdry (boundaryS1ToD2 z0) z0.2
    exact lt_min hint.1 (sub_pos.mpr hint.2)
  let η₀ : ℝ := min (1 / 4) (bdMargin z0)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) hbd_pos
  -- 2. Continuous clamping homotopy `H : {ε // 0 ≤ ε ∧ ε ≤ 1/4} × ClosedD2 → ClosedD2 × CappedCylinder U`!
  let E := {ε : ℝ // 0 ≤ ε ∧ ε ≤ 1 / 4}
  let clampVal : E × ClosedD2 → CappedCylinder U := fun p =>
    ⟨((F p.2).1.1, ⟨max p.1.1 (min (1 - p.1.1) ((F p.2).1.2 : ℝ)),
        le_trans p.1.2.1 (le_max_left _ _),
        max_le (by linarith [p.1.2.2]) ((min_le_left _ _).trans (by linarith [p.1.2.1]))⟩),
      by
        by_cases hε0 : p.1.1 = 0
        · have hEq : (⟨max p.1.1 (min (1 - p.1.1) ((F p.2).1.2 : ℝ)),
              le_trans p.1.2.1 (le_max_left _ _),
              max_le (by linarith [p.1.2.2]) ((min_le_left _ _).trans (by linarith [p.1.2.1]))⟩ : unitInterval) =
              (F p.2).1.2 := by
            apply Subtype.ext
            change max p.1.1 (min (1 - p.1.1) ((F p.2).1.2 : ℝ)) = ((F p.2).1.2 : ℝ)
            rw [hε0, sub_zero, min_eq_right (F p.2).1.2.2.2, max_eq_right (F p.2).1.2.2.1]
          rw [hEq]; exact (F p.2).2
        · left
          change max p.1.1 (min (1 - p.1.1) ((F p.2).1.2 : ℝ)) < 1
          have hεp : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm hε0)
          exact max_lt (by linarith [p.1.2.2]) (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hclamp_cont : Continuous clampVal := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · exact continuous_fst.comp (continuous_subtype_val.comp (F.continuous.comp continuous_snd))
    · refine continuous_induced_rng.mpr ?_
      exact (continuous_subtype_val.comp continuous_fst).max
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).min
          (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_subtype_val.comp (F.continuous.comp continuous_snd)))))
  let H : E × ClosedD2 → ClosedD2 × CappedCylinder U := fun p => (p.2, clampVal p)
  have hH_cont : Continuous H := continuous_snd.prodMk hclamp_cont
  let e0 : E := ⟨0, le_rfl, by norm_num⟩
  have hH_zero : ∀ u : ClosedD2, H (e0, u) = (u, F u) := fun u => by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext
        change max (0 : ℝ) (min (1 - 0) ((F u).1.2 : ℝ)) = ((F u).1.2 : ℝ)
        rw [sub_zero, min_eq_right (F u).1.2.2.2, max_eq_right (F u).1.2.2.1]
  -- 3. By tube lemma on compact `ClosedD2`, find `η₁ > 0` so `H (ε, u) ∈ Ω` for all `ε ∈ [0, η₁]` and all `u`!
  have hopen_pre : IsOpen (H ⁻¹' Ω) := hΩ_open.preimage hH_cont
  have htube : ∀ u : ClosedD2, ∃ δu > 0, ∃ Uu : Set ClosedD2, IsOpen Uu ∧ u ∈ Uu ∧
      ∀ (e : E) (w : ClosedD2), e.1 < δu → w ∈ Uu → H (e, w) ∈ Ω := by
    intro u
    have hmem : (e0, u) ∈ H ⁻¹' Ω := by
      change H (e0, u) ∈ Ω; rw [hH_zero]; exact hF_Ω u
    have hnhds : H ⁻¹' Ω ∈ 𝓝 (e0, u) := hopen_pre.mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
    obtain ⟨δu, hδu, hballA⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨Uu, hUu_sub, hUu_open, hu_Uu⟩ := _root_.mem_nhds_iff.mp hB
    refine ⟨δu, hδu, Uu, hUu_open, hu_Uu, fun e w he hw => hAB ⟨hballA ?_, hUu_sub hw⟩⟩
    change dist e.1 (0 : ℝ) < δu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg e.2.1]
    exact he
  choose δu hδu_pos Uu hUu_open hu_Uu hUu_prop using htube
  obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover Uu hUu_open
    (fun u _ => Set.mem_iUnion.mpr ⟨u, hu_Uu u⟩)
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ (⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ : ClosedD2)))
    exact ⟨u, hu⟩
  let η₁ : ℝ := S_fin.inf' hS_ne δu
  have hη₁_pos : 0 < η₁ := (Finset.lt_inf'_iff hS_ne).mpr fun u _ => hδu_pos u
  let η : ℝ := min η₀ (η₁ / 2)
  have hη_pos : 0 < η := lt_min hη₀_pos (half_pos hη₁_pos)
  have hη_le4 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  let eη : E := ⟨η, hη_pos.le, hη_le4⟩
  have hclamp_int : ∀ u : ClosedD2, clampVal (eη, u) ∈ CappedInterior U := fun u => by
    change 0 < max η (min (1 - η) ((F u).1.2 : ℝ)) ∧ max η (min (1 - η) ((F u).1.2 : ℝ)) < 1
    exact ⟨lt_of_lt_of_le hη_pos (le_max_left _ _),
      max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  let F' : C(ClosedD2, CappedInterior U) :=
    ⟨fun u => ⟨clampVal (eη, u), hclamp_int u⟩,
     continuous_induced_rng.mpr (hclamp_cont.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨F', ?_, ?_⟩
  · intro u huS1
    let z : BoundaryS1 := ⟨u.1, huS1⟩
    have huz : boundaryS1ToD2 z = u := Subtype.ext rfl
    have hmin_z : bdMargin z0 ≤ bdMargin z := hz0_min (Set.mem_univ z)
    have hη_le_bd : η ≤ bdMargin z :=
      (min_le_left _ _).trans ((min_le_right _ _).trans hmin_z)
    have ht_lo : η ≤ ((F u).1.2 : ℝ) := by
      have := hη_le_bd.trans (min_le_left _ _); rwa [huz] at this
    have ht_hi : ((F u).1.2 : ℝ) ≤ 1 - η := by
      have := hη_le_bd.trans (min_le_right _ _); rw [huz] at this; linarith
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext
      change max η (min (1 - η) ((F u).1.2 : ℝ)) = ((F u).1.2 : ℝ)
      rw [min_eq_right ht_hi, max_eq_right ht_lo]
  · intro u
    obtain ⟨v, hvS, huv⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ u))
    have hη_lt : eη.1 < δu v := lt_of_le_of_lt (min_le_right _ _)
      (lt_of_lt_of_le (half_lt_self hη₁_pos) (Finset.inf'_le δu hvS))
    exact hUu_prop v eη u hη_lt huv

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL Controlled Loop Filling on `S.intermediateLevel 2` (`M_{5/2}`) From Any
Wall-Trapped Gradient Projection**:
Given ANY `S : WallTrappedSelfIndexedStructure hU D eU δ`, ANY closed `IsSmooth2DTrace5D` set
`Z ⊆ CappedInterior U` disjoint from `S.intermediateLevel 2`, and ANY continuous projection
`π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2` fixing `S.intermediateLevel 2`
pointwise with control displacement `≤ C_disp` (e.g. `C_disp = 4` from wall-trapping), fills EVERY
loop `γ : C(BoundaryS1, S.intermediateLevel 2)` by a continuous disc `G : C(ClosedD2, S.intermediateLevel 2)`
staying within `< δ (S.Wctrl.r ...) + C_disp` of `γ(BoundaryS1)`! -/
theorem exists_middleLevel_disc_of_projection_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    (hZ_disj : ∀ x : S.intermediateLevel 2, x.1 ∉ Z)
    (π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2)
    (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : S.intermediateLevel 2, π ⟨x.1, hZ_disj x⟩ = x)
    {C_disp : ℝ}
    (hπ_disp : ∀ w : {w : CappedInterior U // w ∉ Z},
      dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ C_disp)
    (γ : C(BoundaryS1, S.intermediateLevel 2)) :
    ∃ G : C(ClosedD2, S.intermediateLevel 2),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1, ∃ w_int : CappedInterior U,
        dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r (γ z).1.1) <
          δ (S.Wctrl.r w_int.1) + C_disp ∧
        dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r w_int.1) ≤ C_disp := by
  let γ_cyl : C(BoundaryS1, CappedCylinder U) :=
    ⟨fun z => (γ z).1.1, continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)⟩
  obtain ⟨F₀, hF₀_bdry, hF₀_ctrl⟩ := S.Wctrl.loop_fill γ_cyl
  -- Open neighborhood encoding `∃ z : BoundaryS1, dist (r x) (r (γ z)) < δ (r x)`!
  let Ω_cyl : Set (ClosedD2 × CappedCylinder U) :=
    ⋃ z : BoundaryS1, {p | dist (S.Wctrl.r p.2) (S.Wctrl.r (γ_cyl z)) < δ (S.Wctrl.r p.2)}
  have hΩcyl_open : IsOpen Ω_cyl :=
    isOpen_iUnion fun z =>
      isOpen_lt ((S.Wctrl.continuous_r.comp continuous_snd).dist continuous_const)
        (δ.continuous_toFun.comp (S.Wctrl.continuous_r.comp continuous_snd))
  have hF₀_Ω : ∀ u : ClosedD2, (u, F₀ u) ∈ Ω_cyl := fun u => by
    obtain ⟨z, hz⟩ := hF₀_ctrl u
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  have hF₀_bdry_int : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F₀ u ∈ CappedInterior U := fun u hu => by
    have hu_eq : boundaryS1ToD2 ⟨u.1, hu⟩ = u := Subtype.ext rfl
    rw [← hu_eq, hF₀_bdry ⟨u.1, hu⟩]
    exact (γ ⟨u.1, hu⟩).1.2
  -- Push `F₀` into `CappedInterior U` rel `BoundaryS1` keeping `Ω_cyl`!
  obtain ⟨F₁, hF₁_bdry, hF₁_Ω⟩ :=
    exists_interior_disc_of_cappedCylinder_disc F₀ hF₀_bdry_int hΩcyl_open hF₀_Ω
  -- Perturb `F₁` in `CappedInterior U` to completely avoid `Z` rel `BoundaryS1` keeping `Ω_cyl`!
  let Ω_int : Set (ClosedD2 × CappedInterior U) :=
    (fun p : ClosedD2 × CappedInterior U => (p.1, p.2.1)) ⁻¹' Ω_cyl
  have hΩint_open : IsOpen Ω_int :=
    hΩcyl_open.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hF₁_bdry_Z : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F₁ u ∉ Z := fun u hu => by
    have hval : (F₁ u).1 = (γ ⟨u.1, hu⟩).1.1 := by
      have h0 : F₀ u = (γ ⟨u.1, hu⟩).1.1 := by
        simpa [boundaryS1ToD2, γ_cyl] using hF₀_bdry ⟨u.1, hu⟩
      rw [hF₁_bdry u hu, h0]
    have hEq : F₁ u = (γ ⟨u.1, hu⟩).1 := Subtype.ext hval
    rw [hEq]; exact hZ_disj _
  obtain ⟨F₂, hF₂_avoid, hF₂_bdry, hF₂_Ω⟩ :=
    exists_disc_avoid_smooth2DTrace_5d F₁ hZ_closed hZ_trace hF₁_bdry_Z hΩint_open hF₁_Ω
  -- Project onto `S.intermediateLevel 2` via `π`!
  let G : C(ClosedD2, S.intermediateLevel 2) :=
    ⟨fun u => π ⟨F₂ u, hF₂_avoid u⟩,
     hπ_cont.comp (continuous_induced_rng.mpr F₂.continuous)⟩
  refine ⟨G, ?_, ?_⟩
  · intro z
    have hF₂z : F₂ (boundaryS1ToD2 z) = (γ z).1 := by
      apply Subtype.ext
      rw [hF₂_bdry (boundaryS1ToD2 z) z.2, hF₁_bdry (boundaryS1ToD2 z) z.2, hF₀_bdry z]
      rfl
    have hsub : (⟨F₂ (boundaryS1ToD2 z), hF₂_avoid (boundaryS1ToD2 z)⟩ :
        {w : CappedInterior U // w ∉ Z}) = ⟨(γ z).1, hZ_disj (γ z)⟩ :=
      Subtype.ext hF₂z
    change π ⟨F₂ (boundaryS1ToD2 z), hF₂_avoid (boundaryS1ToD2 z)⟩ = γ z
    rw [hsub, hπ_fix]
  · intro u
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hF₂_Ω u)
    have hz' : dist (S.Wctrl.r (F₂ u).1) (S.Wctrl.r (γ z).1.1) < δ (S.Wctrl.r (F₂ u).1) := hz
    refine ⟨z, F₂ u, ?_, hπ_disp ⟨F₂ u, hF₂_avoid u⟩⟩
    have htr := dist_triangle (S.Wctrl.r (G u).1.1) (S.Wctrl.r (F₂ u).1) (S.Wctrl.r (γ z).1.1)
    have hdisp : dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r (F₂ u).1) ≤ C_disp :=
      hπ_disp ⟨F₂ u, hF₂_avoid u⟩
    linarith [hz', htr, hdisp]

/-- **Control-Radius Compression Homeomorphism (`exists_controlRescale_of_radius`)**:
For ANY `δ_target : ControlRadius` and ANY constant `C > 0`, constructs an explicit proper strictly
increasing piecewise-linear homeomorphism `φ : HalfLine ≃ₜ HalfLine` such that whenever
`|φ t₁ - φ t₂| ≤ C`, we have **`dist t₁ t₂ < δ_target t₁`**! -/
theorem exists_controlRescale_of_radius (δ_target : ControlRadius) {C : ℝ} (hC : 0 < C) :
    ∃ φ : HalfLine ≃ₜ HalfLine,
      (∀ t₁ t₂ : HalfLine, dist (φ t₁) (φ t₂) ≤ C → dist t₁ t₂ < δ_target t₁) := by
  classical
  -- Step 1: On each unit interval `[n, n + 1]`, take the strict positive minimum `a n` of `δ_target`!
  have ha_ex : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧
      ∀ t : HalfLine, (n : ℝ) ≤ t.1 → t.1 ≤ (n : ℝ) + 1 → a ≤ δ_target t := by
    intro n
    let I_n : Set HalfLine := {t : HalfLine | (n : ℝ) ≤ t.1 ∧ t.1 ≤ (n : ℝ) + 1}
    have hIn_cpt : IsCompact I_n :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    have hIn_ne : I_n.Nonempty :=
      ⟨⟨(n : ℝ), Nat.cast_nonneg n⟩, le_rfl, by linarith⟩
    obtain ⟨t0, _, ht0_min⟩ := hIn_cpt.exists_isMinOn hIn_ne δ_target.continuous_toFun.continuousOn
    exact ⟨δ_target t0, δ_target.pos t0, fun t h1 h2 => ht0_min ⟨h1, h2⟩⟩
  choose a ha_pos ha_le using ha_ex
  -- Step 2: Neighbor-buffered minimum `b n ≤ min (a (n-1)) (a n) (a (n+1))`, and slope `K n ≥ max (2C) (2C / b n)`!
  let b : ℕ → ℝ := fun n => min (a n) (min (a (n + 1)) (if n = 0 then a 0 else a (n - 1)))
  have hb_pos : ∀ n, 0 < b n := fun n => by
    dsimp only [b]
    refine lt_min (ha_pos n) (lt_min (ha_pos (n + 1)) ?_)
    split_ifs <;> exact ha_pos _
  let K : ℕ → ℝ := fun n => max (2 * C) (2 * C / b n)
  have hK_ge_2C : ∀ n, 2 * C ≤ K n := fun n => le_max_left _ _
  have hK_pos : ∀ n, 0 < K n := fun n => lt_of_lt_of_le (by positivity) (hK_ge_2C n)
  have hK_ge_div_b : ∀ n, 2 * C / b n ≤ K n := fun n => le_max_right _ _
  have hK_ge_a_self : ∀ n, 2 * C / a n ≤ K n := fun n =>
    (div_le_div_of_nonneg_left (by positivity) (hb_pos n) (min_le_left _ _)).trans (hK_ge_div_b n)
  have hK_ge_a_succ : ∀ n, 2 * C / a n ≤ K (n + 1) := fun n => by
    have hbn : b (n + 1) ≤ a n := by
      dsimp only [b]
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact (div_le_div_of_nonneg_left (by positivity) (hb_pos (n + 1)) hbn).trans (hK_ge_div_b (n + 1))
  have hK_ge_a_pred : ∀ n, 1 ≤ n → 2 * C / a n ≤ K (n - 1) := fun n hn => by
    have hbn : b (n - 1) ≤ a n := by
      dsimp only [b]
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [h1]
      exact (min_le_right _ _).trans (min_le_left _ _)
    exact (div_le_div_of_nonneg_left (by positivity) (hb_pos (n - 1)) hbn).trans (hK_ge_div_b (n - 1))
  -- Step 3: Cumulative knot values `S n = ∑_{j < n} K j`!
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, K j
  have hS_zero : S 0 = 0 := by simp [S]
  have hS_succ : ∀ n, S (n + 1) = S n + K n := fun n => Finset.sum_range_succ K n
  have hS_nonneg : ∀ n, 0 ≤ S n := fun n =>
    Finset.sum_nonneg fun j _ => (hK_pos j).le
  have hS_strictMono : StrictMono S := strictMono_nat_of_lt_succ fun n => by
    rw [hS_succ]; linarith [hK_pos n]
  have hS_ge_mul : ∀ n : ℕ, (n : ℝ) * (2 * C) ≤ S n := by
    intro n
    induction n with
    | zero => simp [hS_zero]
    | succ n ih =>
      rw [hS_succ, Nat.cast_succ, add_mul, one_mul]
      linarith [hK_ge_2C n]
  -- Step 4: Piecewise-linear forward function `φ_real : ℝ → ℝ` on `[0, ∞)`!
  let φ_real : ℝ → ℝ := fun x =>
    let n : ℕ := Nat.floor x
    S n + K n * (x - (n : ℝ))
  have hφ_on_Icc : ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ x → x ≤ (n : ℝ) + 1 →
      φ_real x = S n + K n * (x - (n : ℝ)) := by
    intro n x h1 h2
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · have hfl : Nat.floor x = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) h1) |>.mpr ⟨h1, hlt⟩
      dsimp only [φ_real]; rw [hfl]
    · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
        rw [← hcast, Nat.floor_natCast]
      dsimp only [φ_real]
      rw [hfl, Nat.cast_succ, sub_self, mul_zero, add_zero, hS_succ]
      ring
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ_real x := fun x hx => by
    dsimp only [φ_real]
    have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
    nlinarith [hS_nonneg (Nat.floor x), hK_pos (Nat.floor x)]
  have hφ_strictMono : ∀ {x y : ℝ}, 0 ≤ x → x < y → φ_real x < φ_real y := by
    intro x y hx hxy
    set nx := Nat.floor x
    set ny := Nat.floor y
    have hnx_le : (nx : ℝ) ≤ x := Nat.floor_le hx
    have hnx_lt : x < (nx : ℝ) + 1 := Nat.lt_floor_add_one x
    have hny_le : (ny : ℝ) ≤ y := Nat.floor_le (hx.trans hxy.le)
    have hle_n : nx ≤ ny := Nat.floor_mono hxy.le
    rcases eq_or_lt_of_le hle_n with heq | hlt
    · dsimp only [φ_real]
      change S nx + K nx * (x - (nx : ℝ)) < S ny + K ny * (y - (ny : ℝ))
      rw [heq]; nlinarith [hK_pos ny]
    · have hsucc_le : nx + 1 ≤ ny := hlt
      have hS1 : S (nx + 1) ≤ S ny := hS_strictMono.monotone hsucc_le
      dsimp only [φ_real]
      change S nx + K nx * (x - (nx : ℝ)) < S ny + K ny * (y - (ny : ℝ))
      have h1 : S nx + K nx * (x - (nx : ℝ)) < S (nx + 1) := by
        rw [hS_succ]; nlinarith [hK_pos nx]
      have h2 : S ny ≤ S ny + K ny * (y - (ny : ℝ)) := by nlinarith [hK_pos ny]
      linarith
  -- Step 5: Piecewise-linear continuous `φ_hl : HalfLine → HalfLine` and its explicit inverse `ψ_hl`!
  let φ_hl : HalfLine → HalfLine := fun t => ⟨φ_real t.1, hφ_nonneg t.1 t.2⟩
  have hφ_hl_cont : Continuous φ_hl := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro t
    let n : ℕ := Nat.floor t.1
    have hn_le : (n : ℝ) ≤ t.1 := Nat.floor_le t.2
    have hn_lt : t.1 < (n : ℝ) + 1 := Nat.lt_floor_add_one t.1
    rcases lt_or_eq_of_le hn_le with hgt | heq
    · -- Strictly inside `(n, n + 1)`: affine on an open neighborhood!
      let O : Set HalfLine := {s | (n : ℝ) < s.1 ∧ s.1 < (n : ℝ) + 1}
      have hO_open : IsOpen O :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hev : (fun s : HalfLine => (φ_hl s).1) =ᶠ[𝓝 t] fun s => S n + K n * (s.1 - (n : ℝ)) := by
        filter_upwards [hO_open.mem_nhds ⟨hgt, hn_lt⟩] with s hs
        exact hφ_on_Icc n s.1 hs.1.le hs.2.le
      change ContinuousAt (fun s : HalfLine => (φ_hl s).1) t
      rw [continuousAt_congr hev]
      exact (continuous_const.add
        (continuous_const.mul (continuous_subtype_val.sub continuous_const))).continuousAt
    · -- At an integer knot `t.1 = n`: glue left/right affine pieces via `ContinuousWithinAt`!
      rw [Metric.continuousAt_iff]
      intro ε hε
      rcases n with _ | m
      · refine ⟨min 1 (ε / K 0), lt_min zero_lt_one (div_pos hε (hK_pos 0)), fun s hs => ?_⟩
        have hs_abs : |s.1 - t.1| < min 1 (ε / K 0) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hs
        have hs1 : s.1 < 1 := by
          have hd := lt_of_lt_of_le hs_abs (min_le_left _ _)
          rw [← heq] at hd; simp only [Nat.cast_zero, sub_zero, abs_of_nonneg s.2] at hd
          exact hd
        have hEqs : (φ_hl s).1 = S 0 + K 0 * (s.1 - 0) := by
          simpa using hφ_on_Icc 0 s.1 (by simpa using s.2) (by simpa using hs1.le)
        have hEqt : (φ_hl t).1 = S 0 + K 0 * (t.1 - 0) := by
          simpa using hφ_on_Icc 0 t.1 (by simpa using t.2) (by rw [← heq]; norm_num)
        change dist (φ_hl s).1 (φ_hl t).1 < ε
        rw [hEqs, hEqt, Real.dist_eq]
        have hrew : S 0 + K 0 * (s.1 - 0) - (S 0 + K 0 * (t.1 - 0)) = K 0 * (s.1 - t.1) := by ring
        rw [hrew, abs_mul, abs_of_pos (hK_pos 0)]
        have hd : |s.1 - t.1| < ε / K 0 := lt_of_lt_of_le hs_abs (min_le_right _ _)
        exact (lt_div_iff₀' (hK_pos 0)).mp hd
      · let M : ℝ := max (K m) (K (m + 1))
        have hM_pos : 0 < M := lt_of_lt_of_le (hK_pos m) (le_max_left _ _)
        refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun s hs => ?_⟩
        have hs_abs : |s.1 - t.1| < min 1 (ε / M) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hs
        have hd1 : |s.1 - t.1| < 1 := lt_of_lt_of_le hs_abs (min_le_left _ _)
        have hdM : |s.1 - t.1| < ε / M := lt_of_lt_of_le hs_abs (min_le_right _ _)
        have ht_val : t.1 = (m : ℝ) + 1 := by rw [← heq, Nat.cast_succ]
        change dist (φ_hl s).1 (φ_hl t).1 < ε
        rw [Real.dist_eq]
        rcases le_total s.1 t.1 with hle_st | hge_st
        · have hsm_lo : (m : ℝ) ≤ s.1 := by
            have := (abs_lt.mp hd1).1; linarith
          have hEqs := hφ_on_Icc m s.1 hsm_lo (by linarith)
          have hEqt := hφ_on_Icc m t.1 (by linarith) (by linarith)
          change |φ_real s.1 - φ_real t.1| < ε
          rw [hEqs, hEqt]
          have hrew : S m + K m * (s.1 - (m : ℝ)) - (S m + K m * (t.1 - (m : ℝ))) = K m * (s.1 - t.1) := by ring
          rw [hrew, abs_mul, abs_of_pos (hK_pos m)]
          have hKM : K m ≤ M := le_max_left _ _
          have hlt : M * |s.1 - t.1| < ε := (lt_div_iff₀' hM_pos).mp hdM
          nlinarith [abs_nonneg (s.1 - t.1)]
        · have hsm_hi : s.1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
            have := (abs_lt.mp hd1).2; push_cast; linarith
          have hEqs := hφ_on_Icc (m + 1) s.1 (by push_cast; linarith) hsm_hi
          have hEqt := hφ_on_Icc (m + 1) t.1 (by push_cast; linarith) (by push_cast; linarith)
          change |φ_real s.1 - φ_real t.1| < ε
          rw [hEqs, hEqt]
          have hrew : S (m + 1) + K (m + 1) * (s.1 - ((m + 1 : ℕ) : ℝ)) -
              (S (m + 1) + K (m + 1) * (t.1 - ((m + 1 : ℕ) : ℝ))) = K (m + 1) * (s.1 - t.1) := by ring
          rw [hrew, abs_mul, abs_of_pos (hK_pos (m + 1))]
          have hKM : K (m + 1) ≤ M := le_max_right _ _
          have hlt : M * |s.1 - t.1| < ε := (lt_div_iff₀' hM_pos).mp hdM
          nlinarith [abs_nonneg (s.1 - t.1)]
  -- Step 6: Surjectivity & explicit inverse via IVT / knot index!
  have hφ_surj : Function.Surjective φ_hl := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt (y.1 / (2 * C))
    have hSN : y.1 < S N := by
      have h1 : y.1 < (N : ℝ) * (2 * C) := (div_lt_iff₀ (by positivity)).mp hN
      linarith [hS_ge_mul N]
    have h0 : (φ_hl ⟨0, le_rfl⟩).1 ≤ y.1 := by
      change φ_real 0 ≤ y.1
      rw [hφ_on_Icc 0 0 (by norm_num) (by norm_num), hS_zero, Nat.cast_zero]; linarith [y.2]
    have h1 : y.1 ≤ (φ_hl ⟨(N : ℝ), Nat.cast_nonneg N⟩).1 := by
      change y.1 ≤ φ_real (N : ℝ)
      rw [hφ_on_Icc N (N : ℝ) le_rfl (by linarith), sub_self, mul_zero, add_zero]
      exact hSN.le
    have hcont_r : ContinuousOn (fun x : ℝ => φ_real x) (Set.Icc 0 (N : ℝ)) := by
      have hcomp : ContinuousOn (fun x : ℝ => (φ_hl ⟨max 0 x, le_max_left _ _⟩).1) (Set.Icc 0 (N : ℝ)) :=
        (continuous_subtype_val.comp (hφ_hl_cont.comp
          (continuous_induced_rng.mpr (continuous_const.max continuous_id)))).continuousOn
      refine hcomp.congr fun x hx => ?_
      change φ_real x = φ_real (max 0 x)
      rw [max_eq_right hx.1]
    have hmem : y.1 ∈ Set.Icc (φ_real 0) (φ_real (N : ℝ)) := ⟨h0, h1⟩
    obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc (Nat.cast_nonneg N) hcont_r hmem
    exact ⟨⟨x, hxIcc.1⟩, Subtype.ext hxeq⟩
  have hφ_strictMono_hl : StrictMono φ_hl := fun t₁ t₂ hlt => hφ_strictMono t₁.2 hlt
  have hφ_bij : Function.Bijective φ_hl := ⟨hφ_strictMono_hl.injective, hφ_surj⟩
  let e_order : HalfLine ≃o HalfLine :=
    { toEquiv := Equiv.ofBijective φ_hl hφ_bij
      map_rel_iff' := fun {t₁ t₂} => by
        change φ_hl t₁ ≤ φ_hl t₂ ↔ t₁ ≤ t₂
        exact hφ_strictMono_hl.le_iff_le }
  -- Continuity of inverse: `HalfLine` has `OrderTopology` (from `[0, ∞)` in `ℝ`)? Even simpler, direct `ε-δ` via `StrictMono`!
  let φ_inv : HalfLine → HalfLine := e_order.symm
  have hφ_inv_cont : Continuous φ_inv := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x : HalfLine := φ_inv y
    have hxy : φ_hl x = y := e_order.apply_symm_apply y
    let x_hi : HalfLine := ⟨x.1 + ε / 2, by linarith [x.2]⟩
    have hx_lt_hi : x < x_hi := by change x.1 < x.1 + ε / 2; linarith
    have hy_lt_hi : (φ_hl x).1 < (φ_hl x_hi).1 := hφ_strictMono_hl hx_lt_hi
    by_cases hx0 : x.1 = 0
    · refine ⟨(φ_hl x_hi).1 - y.1, by rw [← hxy]; linarith, fun z hz => ?_⟩
      have hz_abs : |z.1 - y.1| < (φ_hl x_hi).1 - y.1 := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hz
      have hz_lt : z.1 < (φ_hl x_hi).1 := by
        linarith [(abs_lt.mp hz_abs).2]
      have hinv_lt : φ_inv z < x_hi := by
        have hlt_ord : e_order (φ_inv z) < e_order x_hi := by
          rw [e_order.apply_symm_apply]; exact hz_lt
        exact e_order.lt_iff_lt.mp hlt_ord
      change dist (φ_inv z) x < ε
      rw [Subtype.dist_eq, Real.dist_eq, hx0, sub_zero, abs_of_nonneg (φ_inv z).2]
      have : (φ_inv z).1 < x.1 + ε / 2 := hinv_lt
      linarith
    · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2 (Ne.symm hx0)
      let x_lo : HalfLine := ⟨max 0 (x.1 - ε / 2), le_max_left _ _⟩
      have hx_lo_lt : x_lo < x := by
        change max 0 (x.1 - ε / 2) < x.1
        exact max_lt hx_pos (by linarith)
      have hlo_lt_y : (φ_hl x_lo).1 < (φ_hl x).1 := hφ_strictMono_hl hx_lo_lt
      let δy : ℝ := min ((φ_hl x_hi).1 - y.1) (y.1 - (φ_hl x_lo).1)
      have hδy_pos : 0 < δy := lt_min (by rw [← hxy]; linarith) (by rw [← hxy]; linarith)
      refine ⟨δy, hδy_pos, fun z hz => ?_⟩
      have habs : |z.1 - y.1| < δy := by simpa [Subtype.dist_eq, Real.dist_eq] using hz
      have hz_lt : z < φ_hl x_hi := by
        change z.1 < (φ_hl x_hi).1
        linarith [(abs_lt.mp habs).2, min_le_left ((φ_hl x_hi).1 - y.1) (y.1 - (φ_hl x_lo).1)]
      have hz_gt : φ_hl x_lo < z := by
        change (φ_hl x_lo).1 < z.1
        linarith [(abs_lt.mp habs).1, min_le_right ((φ_hl x_hi).1 - y.1) (y.1 - (φ_hl x_lo).1)]
      have hinv_lt : (φ_inv z).1 < x_hi.1 := by
        have hlt_ord : e_order (φ_inv z) < e_order x_hi := by
          rw [e_order.apply_symm_apply]; exact hz_lt
        exact e_order.lt_iff_lt.mp hlt_ord
      have hinv_gt : x_lo.1 < (φ_inv z).1 := by
        have hgt_ord : e_order x_lo < e_order (φ_inv z) := by
          rw [e_order.apply_symm_apply]; exact hz_gt
        exact e_order.lt_iff_lt.mp hgt_ord
      change dist (φ_inv z) x < ε
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hlo_ge : x.1 - ε / 2 ≤ x_lo.1 := le_max_right _ _
      have hhi_eq : x_hi.1 = x.1 + ε / 2 := rfl
      exact ⟨by linarith, by linarith⟩
  let φ_homeo : HalfLine ≃ₜ HalfLine :=
    { toEquiv := e_order.toEquiv
      continuous_toFun := hφ_hl_cont
      continuous_invFun := hφ_inv_cont }
  -- Step 7: Prove the sharp `≤ C ⇒ < δ_target` compression estimate!
  refine ⟨φ_homeo, ?_⟩
  intro t₁ t₂ hdist
  have habs : |φ_real t₁.1 - φ_real t₂.1| ≤ C := by
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    exact hdist
  set n : ℕ := Nat.floor t₁.1
  have hn_le : (n : ℝ) ≤ t₁.1 := Nat.floor_le t₁.2
  have hn_lt : t₁.1 < (n : ℝ) + 1 := Nat.lt_floor_add_one t₁.1
  have ha_t1 : a n ≤ δ_target t₁ := ha_le n t₁ hn_le hn_lt.le
  have h1_eq : φ_real t₁.1 = S n + K n * (t₁.1 - (n : ℝ)) := hφ_on_Icc n t₁.1 hn_le hn_lt.le
  -- Bound `t₂` within `[n - 1, n + 2]` because every integer interval increases `φ_real` by `≥ 2 * C > C`!
  have hupper_t2 : t₂.1 ≤ (n : ℝ) + 2 := by
    by_contra hgt; push Not at hgt
    have h2 : S (n + 2) ≤ φ_real t₂.1 := by
      have hsn2 : φ_real ((n + 2 : ℕ) : ℝ) = S (n + 2) := by
        rw [hφ_on_Icc (n + 2) _ le_rfl (by linarith), sub_self, mul_zero, add_zero]
      rw [← hsn2]
      exact (hφ_strictMono (Nat.cast_nonneg (n + 2)) (by push_cast; linarith)).le
    have h1 : φ_real t₁.1 < S (n + 1) := by
      rw [h1_eq, hS_succ]; nlinarith [hK_pos n]
    have hgap : S (n + 1) + 2 * C ≤ S (n + 2) := by
      rw [hS_succ (n + 1)]; linarith [hK_ge_2C (n + 1)]
    have hleC : φ_real t₂.1 - φ_real t₁.1 ≤ C := by linarith [(abs_le.mp habs).1]
    linarith
  have hlower_t2 : (n : ℝ) - 1 ≤ t₂.1 := by
    rcases n with _ | m
    · simp only [Nat.cast_zero]; linarith [t₂.2]
    · by_contra hlt; push Not at hlt
      have h2 : φ_real t₂.1 < S m := by
        have hsm : φ_real (m : ℝ) = S m := by
          rw [hφ_on_Icc m _ le_rfl (by linarith), sub_self, mul_zero, add_zero]
        rw [← hsm]
        exact hφ_strictMono t₂.2 (by push_cast at hlt; linarith)
      have h1 : S (m + 1) ≤ φ_real t₁.1 := by
        rw [h1_eq]; nlinarith [hK_pos (m + 1)]
      have hgap : S m + 2 * C ≤ S (m + 1) := by
        rw [hS_succ m]; linarith [hK_ge_2C m]
      have hleC : φ_real t₁.1 - φ_real t₂.1 ≤ C := (abs_le.mp habs).2
      linarith
  -- Compare `|t₁.1 - t₂.1|` against `a n / 2` in all three neighbor intervals!
  have hdist_le : |t₁.1 - t₂.1| ≤ a n / 2 := by
    by_cases hmid : (n : ℝ) ≤ t₂.1 ∧ t₂.1 ≤ (n : ℝ) + 1
    · have h2_eq := hφ_on_Icc n t₂.1 hmid.1 hmid.2
      have hdiff : |φ_real t₁.1 - φ_real t₂.1| = K n * |t₁.1 - t₂.1| := by
        rw [h1_eq, h2_eq]
        have hrew : S n + K n * (t₁.1 - (n : ℝ)) - (S n + K n * (t₂.1 - (n : ℝ))) =
            K n * (t₁.1 - t₂.1) := by ring
        rw [hrew, abs_mul, abs_of_pos (hK_pos n)]
      have hKa := hK_ge_a_self n
      have h1 : (2 * C / a n) * |t₁.1 - t₂.1| ≤ C := by
        nlinarith [abs_nonneg (t₁.1 - t₂.1)]
      have hmul : 2 * C * |t₁.1 - t₂.1| ≤ C * a n := by
        have := (div_mul_eq_mul_div (2 * C) (a n) |t₁.1 - t₂.1|).symm.trans_le h1
        exact (div_le_iff₀ (ha_pos n)).mp this
      nlinarith
    · by_cases hhi : (n : ℝ) + 1 ≤ t₂.1
      · have h2_eq := hφ_on_Icc (n + 1) t₂.1 (by push_cast; linarith) (by push_cast; linarith)
        have hdiff_le : φ_real t₂.1 - φ_real t₁.1 ≤ C := by linarith [(abs_le.mp habs).1]
        have hdiff_eq : φ_real t₂.1 - φ_real t₁.1 =
            K n * ((n : ℝ) + 1 - t₁.1) + K (n + 1) * (t₂.1 - ((n : ℝ) + 1)) := by
          rw [h1_eq, h2_eq, hS_succ n]; push_cast; ring
        have hKa1 := hK_ge_a_self n
        have hKa2 := hK_ge_a_succ n
        have hsum : (2 * C / a n) * (t₂.1 - t₁.1) ≤ C := by
          have h1 : (2 * C / a n) * ((n : ℝ) + 1 - t₁.1) ≤ K n * ((n : ℝ) + 1 - t₁.1) :=
            mul_le_mul_of_nonneg_right hKa1 (by linarith)
          have h2 : (2 * C / a n) * (t₂.1 - ((n : ℝ) + 1)) ≤ K (n + 1) * (t₂.1 - ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hKa2 (by linarith)
          linarith
        have hmul : 2 * C * (t₂.1 - t₁.1) ≤ C * a n := by
          have := (div_mul_eq_mul_div (2 * C) (a n) (t₂.1 - t₁.1)).symm.trans_le hsum
          exact (div_le_iff₀ (ha_pos n)).mp this
        rw [abs_of_nonpos (by linarith : t₁.1 - t₂.1 ≤ 0)]
        nlinarith
      · have hlo : t₂.1 ≤ (n : ℝ) := by
          by_contra hgt; exact hmid ⟨le_of_not_ge hgt, le_of_not_ge hhi⟩
        have hn_pos : 1 ≤ n := by
          by_contra h0; push Not at h0
          have hn0 : n = 0 := by omega
          rw [hn0] at hlo hmid
          have : t₂.1 = 0 := le_antisymm (by simpa using hlo) t₂.2
          exact hmid ⟨by simp [this], by simp [this]⟩
        have h2_eq := hφ_on_Icc (n - 1) t₂.1 (by rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith)
          (by rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith)
        have hdiff_le : φ_real t₁.1 - φ_real t₂.1 ≤ C := (abs_le.mp habs).2
        have hS_step : S n = S (n - 1) + K (n - 1) := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
          conv_lhs => rw [← h1, hS_succ]
        have hdiff_eq : φ_real t₁.1 - φ_real t₂.1 =
            K n * (t₁.1 - (n : ℝ)) + K (n - 1) * ((n : ℝ) - t₂.1) := by
          rw [h1_eq, h2_eq, hS_step, Nat.cast_sub hn_pos, Nat.cast_one]; ring
        have hKa1 := hK_ge_a_self n
        have hKa2 := hK_ge_a_pred n hn_pos
        have hsum : (2 * C / a n) * (t₁.1 - t₂.1) ≤ C := by
          have h1 : (2 * C / a n) * (t₁.1 - (n : ℝ)) ≤ K n * (t₁.1 - (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hKa1 (by linarith)
          have h2 : (2 * C / a n) * ((n : ℝ) - t₂.1) ≤ K (n - 1) * ((n : ℝ) - t₂.1) :=
            mul_le_mul_of_nonneg_right hKa2 (by linarith)
          linarith
        have hmul : 2 * C * (t₁.1 - t₂.1) ≤ C * a n := by
          have := (div_mul_eq_mul_div (2 * C) (a n) (t₁.1 - t₂.1)).symm.trans_le hsum
          exact (div_le_iff₀ (ha_pos n)).mp this
        rw [abs_of_nonneg (by linarith : 0 ≤ t₁.1 - t₂.1)]
        nlinarith
  change dist t₁.1 t₂.1 < δ_target t₁
  rw [Real.dist_eq]
  linarith [ha_pos n, ha_t1]

omit [SecondCountableTopology P] in
/-- **MAIN PART-3A THEOREM — UNCONDITIONAL `loop_fill` & SPHERE-DIAMETER COMPRESSION ON
`S.intermediateLevel 2` (`M_{5/2}`) AT ANY TARGET SCALE `ε_fill`**:
For ANY target radius `ε_fill : ControlRadius`, ANY `C_band > 0`, ANY `S : WallTrappedSelfIndexedStructure hU D eU δ_in`
with `δ_in ≤ C_in`, ANY closed `IsSmooth2DTrace5D` obstacle `Z ⊆ CappedInterior U` disjoint from `M_{5/2}`,
and ANY continuous wall-trapped projection `π : {w // w ∉ Z} → M_{5/2}` fixing `M_{5/2}` with
displacement `≤ C_disp`, produces a proper homeomorphism `φ : HalfLine ≃ₜ HalfLine` such that
`r_mid x := φ.symm (S.Wctrl.r x.1.1)` is continuous, compresses every `S.Wctrl.r`-diameter-`≤ C_band`
set into `HasControlDiameter r_mid ε_fill`, and satisfies literal `ProperControlMapWitness.loop_fill`
at scale `ε_fill` on `M_{5/2}`! -/
theorem exists_middleLevel_loopFill_of_wallTrapped_projection_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ_in : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ_in)
    {C_in : ℝ} (hδ_le : ∀ t : HalfLine, δ_in t ≤ C_in)
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    (hZ_disj : ∀ x : S.intermediateLevel 2, x.1 ∉ Z)
    (π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2)
    (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : S.intermediateLevel 2, π ⟨x.1, hZ_disj x⟩ = x)
    {C_disp : ℝ}
    (hπ_disp : ∀ w : {w : CappedInterior U // w ∉ Z},
      dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ C_disp)
    (ε_fill : ControlRadius) {C_band : ℝ} (hCband_pos : 0 < C_band) :
    ∃ φ : HalfLine ≃ₜ HalfLine,
      let r_mid : S.intermediateLevel 2 → HalfLine := fun x => φ.symm (S.Wctrl.r x.1.1)
      Continuous r_mid ∧
      (∀ A : Set (S.intermediateLevel 2),
        (∀ x ∈ A, ∀ y ∈ A, dist (S.Wctrl.r x.1.1) (S.Wctrl.r y.1.1) ≤ C_band) →
        HasControlDiameter r_mid ε_fill A) ∧
      (∀ γ : C(BoundaryS1, S.intermediateLevel 2),
        ∃ G : C(ClosedD2, S.intermediateLevel 2),
          (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
          ∀ u : ClosedD2, ∃ z : BoundaryS1,
            dist (r_mid (G u)) (r_mid (γ z)) < ε_fill (r_mid (G u))) := by
  let C_tot : ℝ := max C_band (C_in + C_disp + 1)
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le hCband_pos (le_max_left _ _)
  obtain ⟨φ, hφ_comp⟩ := exists_controlRescale_of_radius ε_fill hCtot_pos
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact φ.continuous_invFun.comp
      (S.Wctrl.continuous_r.comp (continuous_subtype_val.comp continuous_subtype_val))
  · intro A hA x hx y hy
    apply hφ_comp
    rw [φ.apply_symm_apply, φ.apply_symm_apply]
    exact (hA x hx y hy).trans (le_max_left _ _)
  · intro γ
    obtain ⟨G, hG_bdry, hG_near⟩ :=
      exists_middleLevel_disc_of_projection_5d S hZ_closed hZ_trace hZ_disj π hπ_cont hπ_fix
        hπ_disp γ
    refine ⟨G, hG_bdry, fun u => ?_⟩
    obtain ⟨z, w_int, hlt, _⟩ := hG_near u
    refine ⟨z, ?_⟩
    apply hφ_comp
    rw [φ.apply_symm_apply, φ.apply_symm_apply]
    have hδw : δ_in (S.Wctrl.r w_int.1) ≤ C_in := hδ_le _
    have hle1 : dist (S.Wctrl.r (G u).1.1) (S.Wctrl.r (γ z).1.1) ≤ C_in + C_disp + 1 := by
      linarith
    exact hle1.trans (le_max_right _ _)

omit [SecondCountableTopology P] in
/-- **MAIN PART-3B THEOREM — UNCONDITIONAL `(δ_in, ε_out)`-`1`-CONNECTEDNESS OF
`S.intermediateLevel 2` (`M_{5/2}`) AT ANY PRESCRIBED TARGET SCALE `ε_out`**:
Chains `exists_subControlRadius` with `exists_middleLevel_loopFill_of_wallTrapped_projection_5d`:
for ANY target `ε_out : ControlRadius` and ANY `C_band > 0`, produces `δ_mid : ControlRadius` and
`φ : HalfLine ≃ₜ HalfLine` such that `r_mid := φ.symm ∘ S.Wctrl.r` compresses all `≤ C_band` sets
below `δ_mid` AND fills EVERY `< δ_mid`-controlled loop on `S.intermediateLevel 2` by an
`< ε_out`-controlled disc INSIDE `S.intermediateLevel 2`! -/
theorem exists_middleLevel_deltaEtaOneConnected_of_wallTrapped_projection_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ_in : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ_in)
    {C_in : ℝ} (hδ_le : ∀ t : HalfLine, δ_in t ≤ C_in)
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    (hZ_disj : ∀ x : S.intermediateLevel 2, x.1 ∉ Z)
    (π : {w : CappedInterior U // w ∉ Z} → S.intermediateLevel 2)
    (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : S.intermediateLevel 2, π ⟨x.1, hZ_disj x⟩ = x)
    {C_disp : ℝ}
    (hπ_disp : ∀ w : {w : CappedInterior U // w ∉ Z},
      dist (S.Wctrl.r (π w).1.1) (S.Wctrl.r w.1.1) ≤ C_disp)
    (ε_out : ControlRadius) {C_band : ℝ} (hCband_pos : 0 < C_band) :
    ∃ (δ_mid : ControlRadius) (φ : HalfLine ≃ₜ HalfLine),
      let r_mid : S.intermediateLevel 2 → HalfLine := fun x => φ.symm (S.Wctrl.r x.1.1)
      Continuous r_mid ∧
      (∀ A : Set (S.intermediateLevel 2),
        (∀ x ∈ A, ∀ y ∈ A, dist (S.Wctrl.r x.1.1) (S.Wctrl.r y.1.1) ≤ C_band) →
        HasControlDiameter r_mid δ_mid A) ∧
      (∀ γ : C(BoundaryS1, S.intermediateLevel 2),
        HasControlDiameter r_mid δ_mid (Set.range γ) →
        ∃ G : C(ClosedD2, S.intermediateLevel 2),
          (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
          HasControlDiameter r_mid ε_out (Set.range G)) := by
  obtain ⟨δ_mid, hδ_le1, hδ_lt⟩ :=
    exists_subControlRadius ε_out (M := (3 : ℝ)) (R := (1 : ℝ)) (by norm_num) zero_lt_one
  obtain ⟨φ, hr_cont, hband, hfill⟩ :=
    exists_middleLevel_loopFill_of_wallTrapped_projection_5d S hδ_le hZ_closed hZ_trace
      hZ_disj π hπ_cont hπ_fix hπ_disp δ_mid hCband_pos
  refine ⟨δ_mid, φ, hr_cont, hband, fun γ hγ => ?_⟩
  obtain ⟨G, hG_bdry, hG_near⟩ := hfill γ
  refine ⟨G, hG_bdry, ?_⟩
  let r_mid : S.intermediateLevel 2 → HalfLine := fun x => φ.symm (S.Wctrl.r x.1.1)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨zx, hzx⟩ := hG_near x
  obtain ⟨zy, hzy⟩ := hG_near y
  have hγ_xy : dist (r_mid (γ zx)) (r_mid (γ zy)) < δ_mid (r_mid (γ zx)) :=
    hγ (γ zx) (Set.mem_range_self zx) (γ zy) (Set.mem_range_self zy)
  have h1 : δ_mid (r_mid (G x)) ≤ 1 / 3 := by linarith [hδ_le1 (r_mid (G x))]
  have h2 : δ_mid (r_mid (γ zx)) ≤ 1 / 3 := by linarith [hδ_le1 (r_mid (γ zx))]
  have h3 : δ_mid (r_mid (G y)) ≤ 1 / 3 := by linarith [hδ_le1 (r_mid (G y))]
  have hdx_zx : |(r_mid (G x)).1 - (r_mid (γ zx)).1| ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq] at hzx
    linarith
  have htri : dist (r_mid (G x)) (r_mid (G y)) ≤
      dist (r_mid (G x)) (r_mid (γ zx)) +
        dist (r_mid (γ zx)) (r_mid (γ zy)) +
        dist (r_mid (γ zy)) (r_mid (G y)) := by
    calc dist (r_mid (G x)) (r_mid (G y))
        ≤ dist (r_mid (G x)) (r_mid (γ zx)) + dist (r_mid (γ zx)) (r_mid (G y)) :=
          dist_triangle _ _ _
      _ ≤ dist (r_mid (G x)) (r_mid (γ zx)) +
            (dist (r_mid (γ zx)) (r_mid (γ zy)) + dist (r_mid (γ zy)) (r_mid (G y))) := by
          linarith [dist_triangle (r_mid (γ zx)) (r_mid (γ zy)) (r_mid (G y))]
      _ = _ := by ring
  rw [dist_comm (r_mid (γ zy)) (r_mid (G y))] at htri
  have hdx_y : |(r_mid (G x)).1 - (r_mid (G y)).1| ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq] at htri
    linarith
  have he1 : 3 * δ_mid (r_mid (G x)) < ε_out (r_mid (G x)) :=
    hδ_lt (r_mid (G x)) (r_mid (G x)) (by simp)
  have he2 : 3 * δ_mid (r_mid (γ zx)) < ε_out (r_mid (G x)) :=
    hδ_lt (r_mid (γ zx)) (r_mid (G x)) hdx_zx
  have he3 : 3 * δ_mid (r_mid (G y)) < ε_out (r_mid (G x)) :=
    hδ_lt (r_mid (G y)) (r_mid (G x)) hdx_y
  linarith

end MiddleLevelOneConnected5D

/-! ## Part 4 — Concrete Non-Vacuity Witness in `Euc 5` -/

section NonVacuity5D

/-- Concrete non-vacuity witness: perturbs the flat 2-disc `(u₀, u₁) ↦ (0, 0, u₀, u₁, 0)` in `Euc 5`
(which hits the coordinate 2-plane `Z = {(x₀, x₁, 0, 0, 0)}` at the origin!) rel `BoundaryS1` so
that it completely avoids `Z` while staying within `1/2` of the original disc! -/
theorem nonvacuity_avoid_2plane_euc5 :
    let Z : Set Euc5 := {x : Euc5 | x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0}
    let F : C(ClosedD2, Euc5) :=
      ⟨fun u => WithLp.toLp 2 ![0, 0, u.1 0, u.1 1, 0],
        (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val
          · exact continuous_const)⟩
    ∃ F' : C(ClosedD2, Euc5),
      (∀ u : ClosedD2, F' u ∉ Z) ∧
      (∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F' u = F u) ∧
      (∀ u : ClosedD2, dist (F' u) (F u) < 1 / 2) := by
  intro Z F
  have hZ_closed : IsClosed Z :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 2) continuous_const).inter
      ((isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 3) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 4) continuous_const))
  let ι2Lin : Euc 2 →ₗ[ℝ] Euc5 :=
    { toFun := fun v => WithLp.toLp 2 ![v 0, v 1, 0, 0, 0]
      map_add' := fun v₁ v₂ => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let ι2 : Euc 2 →L[ℝ] Euc5 := ι2Lin.toContinuousLinearMap
  have hZ_trace : IsSmooth2DTrace5D Z := by
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ι2,
      fun _ => (mdifferentiable_iff_differentiable.mpr ι2.differentiable).mdifferentiableOn, ?_⟩
    intro x hx
    refine Set.mem_iUnion.mpr ⟨(), WithLp.toLp 2 ![x 0, x 1], Set.mem_univ _, ?_⟩
    ext i; fin_cases i
    · rfl
    · rfl
    · exact hx.1.symm
    · exact hx.2.1.symm
    · exact hx.2.2.symm
  have hbdry : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F u ∉ Z := by
    intro u hu hZ
    have hnorm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hsq : ‖u.1‖ ^ 2 = (u.1 0) ^ 2 + (u.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    have h0 : u.1 0 = 0 := hZ.1
    have h1 : u.1 1 = 0 := hZ.2.1
    rw [hnorm, h0, h1] at hsq
    norm_num at hsq
  let Ω : Set (ClosedD2 × Euc5) := {p | dist p.2 (F p.1) < 1 / 2}
  have hΩ_open : IsOpen Ω :=
    isOpen_lt (continuous_snd.dist (F.continuous.comp continuous_fst)) continuous_const
  have hF_Ω : ∀ u : ClosedD2, (u, F u) ∈ Ω := fun u => by
    change dist (F u) (F u) < 1 / 2; rw [dist_self]; norm_num
  exact exists_disc_avoid_smooth2DTrace_5d F hZ_closed hZ_trace hbdry hΩ_open hF_Ω

end NonVacuity5D

end Poincare4DModern.Outer
