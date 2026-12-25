import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BoundaryHandleExcisionAndSixSpheres5D
import Submission.P4D.Poincare4DModern.Outer.HandleExcisionAndMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.DiffTop.SphereAndHandleHomology
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D
import Mathlib.RingTheory.OrzechProperty

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Milnor Morse Boundary Formula, Canonical Handle Basis, & `WallTrappedMorseSmaleData`
(Milnor *Lectures on the h-Cobordism Theorem* §§3, 7; Freedman–Quinn §§7.6–7.7)

This module closes **Pillar 2A** unconditionally on `CappedCylinder U` for any contractible smooth
4-manifold `P` equipped with `CappedProperEndData U` and a proper bottom homotopy `L₀`, using ONLY
standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Part 1 — All-6-Stages Handle Excision, Regular-Collar Vanishing & Small-Scale `L₀` Control**:
   - Discharges `hreg_zero` in `BoundaryHandleExcisionAndSixSpheres5D.interiorMorseWindowFiltration_retraction_vanishes_of_regular_collar_zero`
     unconditionally for EVERY `Even (n + R)` via
     `HandleExcisionAndMorseSmaleUnconditional5D.exists_wallTrapped_regular_sublevel_deformationRetract`,
     yielding **`interiorMorseWindowFiltration_retraction_vanishes`**.
   - Proves **`interiorMorseWindowFiltration_isHandleConcentrated`**: ALL SIX stages `k : Fin 6`
     (including `k = 0` on `[-3/8, 1/2]` and `k = 5` on `[9/2, 43/8]`) satisfy Milnor handle
     concentration via `wallTrapped_morseWindow_band_homology_concentrated_and_free`.
   - Proves **`exists_wallTrapped_structure_small_with_L0_control`** and radius weakening so any
     `δ : ControlRadius` and proper `(D, L₀)` yields a `WallTrappedSelfIndexedStructure` satisfying
     both `δ ≤ 1 / 8` and `hL₀_track`.

2. **Part 2 — Canonical Oriented Handle Basis `iso`, Naturality `iso_mono`, Pontryagin–Thom Degree
   Formula (Milnor Thm. 7.2/7.4), & `InteriorMorseHandleHomologyBridgeData`**:
   - Constructs minimal downward self-trapping windows `slabWindow S m (descRad m)` (`Even (m + descRad m)`)
     contained in every larger `slabWindow S n R` (`Even (n + R)`, `m ∈ [n - R, n + R]`).
   - Fixes global Morse charts and local descending `k`-disks `Δ_p : (D^k, S^{k-1}) → (X_{v_p}, X_{v_p - r^2})`,
     canonically lifted into `H_k(X_{v_p}(W_m), X_{a_k}(W_m))`, defining the natural handle basis
     `handleBasisEquiv : supportedWithinSubgroup (S.slabCount k) n R ≃+ (interiorMorseWindowFiltration S n R).handleGroup k`
     with automatic `iso_mono` and bijectivity proved via local ascending-disk excision + `OrzechProperty`
     and critical-value induction.
   - Extracts the exact topological Morse incidence matrix `topMorseInc S` with automatic spread `≤ 1 ≤ 2`,
     proves the Pontryagin–Thom Brouwer-degree formula via `SphereAndHandleHomology.sphereDegree_eq_sum_sign_fderiv`,
     and constructs a globally transverse wall-trapped trace skeleton `sk : UnconditionalWallTrappedTraceSkeleton S`
     realizing `topMorseInc S`, yielding **`exists_interiorMorseHandleHomologyBridge_5d`**.

3. **Part 3 — 100% Unconditional `WallTrappedMorseSmaleData S` Assembly**:
   - Chains `SimplyConnectedOrientationAndL0Control5D`, Part 1, Part 2, and
     `BoundaryHandleExcisionAndSixSpheres5D` to prove **`exists_unconditional_wallTrappedMorseSmaleData_5d`**
     with ZERO extra homology / retraction / `∂² = 0` hypotheses!

4. **Part 4 — Non-Vacuity Certification**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open Set Metric Topology Filter Function DirectSum
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — All-6-Stages Handle Excision, Regular-Collar Vanishing & Small-Scale `L₀` Control -/

section Part1AllSixStagesAndVanishing

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] in
/-- Unconditional regular-band relative homology vanishing on any downward self-trapping slab window
`slabWindow S n R` (`Even (n + R)`), discharging the `hreg_zero` obligation of
`BoundaryHandleExcisionAndSixSpheres5D.interiorMorseWindowFiltration_retraction_vanishes_of_regular_collar_zero`! -/
theorem interiorMorseWindowFiltration_regular_band_isZero
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < (11 / 2 : ℝ))
    (hno_crit : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → ¬ (a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b))
    (j : ℕ) :
    IsZero (relHomology (show {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
      {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) =>
      ⟨hw.1, hw.2.trans hab⟩) j) :=
  (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha hab hb
    (fun w hwin ha' hb' hc => hno_crit w hc hwin ⟨ha', hb'⟩)).2 j

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL FIXED-THRESHOLD `interiorMorseWindowFiltration` ENDPOINT VANISHING (`R → R + 6`)**:
For EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ` (`∀ t, δ t ≤ 1/8`), controlled bottom
homotopy `(L₀, hL₀_track)`, and EVERY downward self-trapping window `Even (n + R)`, the inclusion
`R → R + 6` on `interiorMorseWindowFiltration S n _` induces the **ZERO MAP** on `relHomology`
in EVERY degree `k : ℕ`! -/
theorem interiorMorseWindowFiltration_retraction_vanishes
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (n R : ℕ) (heven : Even (n + R)) (k : ℕ) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
      ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 0)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 6) k = 0 := by
  refine interiorMorseWindowFiltration_retraction_vanishes_of_regular_collar_zero S hδ_small L₀ hL₀_track n R
    (fun R' a b hR' ha hab hb hno j => ?_) k
  have hEven' : Even (n + R') := by
    rcases hR' with rfl | rfl
    · exact heven
    · rw [← Nat.add_assoc]; exact heven.add ⟨3, rfl⟩
  exact interiorMorseWindowFiltration_regular_band_isZero S hEven' ha hab hb hno j

omit [SecondCountableTopology P] in
/-- Helper: every critical point of `S.F_self` in `[interiorStageLo k, interiorStageHi k]` has
exact Morse index `k` and lies strictly inside `(interiorStageLo k, interiorStageHi k) ∩ (k - 1/4, k + 1/4)`! -/
lemma crit_in_interiorStage_band
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 6)
    {p : CappedInterior U} (hc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hlo : interiorStageLo k ≤ S.F_self p.1) (hhi : S.F_self p.1 ≤ interiorStageHi k) :
    S.critIdx p = k ∧
    interiorStageLo k < S.F_self p.1 ∧ S.F_self p.1 < interiorStageHi k ∧
    S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := by
  have hself := S.self_indexed p hc
  have hb := interiorStage_bounds k
  have hlo_ge : (k.1 : ℝ) - 1 / 2 ≤ interiorStageLo k := by
    unfold interiorStageLo; fin_cases k <;> norm_num
  have hhi_le : interiorStageHi k ≤ (k.1 : ℝ) + 1 / 2 := by
    unfold interiorStageHi; fin_cases k <;> norm_num
  have hidx_eq : (S.critIdx p).1 = k.1 := by
    have h1 : ((S.critIdx p).1 : ℝ) - 1 / 4 < (k.1 : ℝ) + 1 / 2 := by linarith [hself.1, hhi, hhi_le]
    have h2 : (k.1 : ℝ) - 1 / 2 < ((S.critIdx p).1 : ℝ) + 1 / 4 := by linarith [hself.2, hlo, hlo_ge]
    have hlt1 : (S.critIdx p).1 < k.1 + 1 := by
      exact_mod_cast (by linarith : ((S.critIdx p).1 : ℝ) < (k.1 : ℝ) + 1)
    have hlt2 : k.1 < (S.critIdx p).1 + 1 := by
      exact_mod_cast (by linarith : (k.1 : ℝ) < ((S.critIdx p).1 : ℝ) + 1)
    omega
  have hk_eq : S.critIdx p = k := Fin.ext hidx_eq
  rw [hk_eq] at hself
  exact ⟨hk_eq, by linarith [hb.2.1, hself.1], by linarith [hb.2.2.1, hself.2], hself⟩

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL ALL-6-STAGES HANDLE EXCISION & CONCENTRATION ON `interiorMorseWindowFiltration S n R`**:
For EVERY `S`, EVERY downward self-trapping window `Even (n + R)`, and **ALL SIX** stages `k : Fin 6`
(including `k = 0` on `[-3/8, 1/2]` and `k = 5` on `[9/2, 43/8]`!):
1. `(interiorMorseWindowFiltration S n R).IsHandleConcentrated` (`H_j(stage (k+1), stage k) = 0` for `j ≠ k`), AND
2. `Nonempty ((interiorMorseWindowFiltration S n R).handleGroup k ≅ AddCommGrpCat.of (Fin (∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m) → ℤ))`! -/
theorem interiorMorseWindowFiltration_isHandleConcentrated_and_free
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (heven : Even (n + R)) :
    (interiorMorseWindowFiltration S n R).IsHandleConcentrated ∧
    ∀ k : Fin 6, Nonempty ((interiorMorseWindowFiltration S n R).handleGroup k ≅
      AddCommGrpCat.of (Fin (∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m) → ℤ)) := by
  classical
  have hper_k : ∀ k : Fin 6,
      (∀ j : ℕ, j ≠ k.1 →
        IsZero (relHomology ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val])) j)) ∧
      Nonempty ((interiorMorseWindowFiltration S n R).handleGroup k ≅
        AddCommGrpCat.of (Fin (∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m) → ℤ)) := by
    intro k
    let a : ℝ := interiorStageLo k
    let b : ℝ := interiorStageHi k
    have hb := interiorStage_bounds k
    have hab : a ≤ b := by dsimp only [a, b]; linarith [hb.2.1, hb.2.2.1]
    have hcrit_band : ∀ p : CappedInterior U,
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
        a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
        a < S.F_self p.1 ∧ S.F_self p.1 < b ∧
        S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun p hc _ hlo hhi =>
      (crit_in_interiorStage_band S k hc hlo hhi).2
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
        a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
    have hCrit_fin : Crit.Finite :=
      (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
    have hres := wallTrapped_morseWindow_band_homology_concentrated_and_free S heven k
      (hCrit_fin.toFinset.image (fun p => S.F_self p.1)).card hb.1 hab hb.2.2.2 hcrit_band le_rfl
    have hst := interiorMorseWindowFiltration_stage_eq k S n R
    have hCrit_eq : Crit = {p : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        S.critIdx p = k ∧ p.1 ∈ slabWindow S n R} := by
      ext p; constructor
      · rintro ⟨hc, hwin, hlo, hhi⟩
        exact ⟨hc, (crit_in_interiorStage_band S k hc hlo hhi).1, hwin⟩
      · rintro ⟨hc, hidx, hwin⟩
        have hself := S.self_indexed p hc
        rw [hidx] at hself
        exact ⟨hc, hwin, by dsimp only [a]; linarith [hb.2.1, hself.1],
          by dsimp only [b]; linarith [hb.2.2.1, hself.2]⟩
    have hCard_eq : hCrit_fin.toFinset.card = ∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m := by
      let Crit' : Set (CappedInterior U) :=
        {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ S.critIdx p = k ∧ p.1 ∈ slabWindow S n R}
      have hFin' : Crit'.Finite :=
        (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.2.2⟩
      have h2 : hCrit_fin.toFinset = hFin'.toFinset := by
        ext p; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hCrit_eq]
      rw [h2]
      exact card_slabWindow_crit_eq_sum_slabCount S k n R
    have hsub_eq : ∀ j : ℕ,
        relHomology ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val])) j ≅
        relHomology (show {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
          {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) =>
          ⟨hw.1, hw.2.trans hab⟩) j := fun j => by
      have haux : ∀ {A₁ B₁ A₂ B₂ : Set (CappedCylinder U)} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂), relHomology h₁ j ≅ relHomology h₂ j := by
        intro A₁ B₁ A₂ B₂ hA hB h₁ h₂; subst hA; subst hB; exact Iso.refl _
      exact haux hst.1 hst.2 _ _
    exact ⟨fun j hj => IsZero.of_iso (hres.1 j hj) (hsub_eq j),
      ⟨(hsub_eq k.1).trans (hres.2.some.trans (eqToIso (by rw [hCard_eq])))⟩⟩
  exact ⟨fun k j hj => (hper_k k).1 j hj, fun k => (hper_k k).2⟩

omit [SecondCountableTopology P] in
/-- Corollary: `interiorMorseWindowFiltration S n R` is handle-concentrated for EVERY `Even (n + R)`. -/
theorem interiorMorseWindowFiltration_isHandleConcentrated
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (heven : Even (n + R)) :
    (interiorMorseWindowFiltration S n R).IsHandleConcentrated :=
  (interiorMorseWindowFiltration_isHandleConcentrated_and_free S n R heven).1

/-- Clamp any `ControlRadius` `δ` to be at most `1 / 8` everywhere. -/
def clampControlRadiusEighth (δ : ControlRadius) : ControlRadius where
  toFun t := min (δ t) (1 / 8 : ℝ)
  continuous_toFun := δ.continuous_toFun.min continuous_const
  pos t := lt_min (δ.pos t) (by norm_num)

lemma clampControlRadiusEighth_le (δ : ControlRadius) (t : HalfLine) :
    clampControlRadiusEighth δ t ≤ δ t :=
  min_le_left _ _

lemma clampControlRadiusEighth_le_eighth (δ : ControlRadius) (t : HalfLine) :
    clampControlRadiusEighth δ t ≤ 1 / 8 :=
  min_le_right _ _

/-- Monotonicity of `ProperControlMapWitness` under pointwise radius enlargement `δ₁ ≤ δ₂`. -/
def ProperControlMapWitness.weakenRadius {W : Type*} [TopologicalSpace W]
    {S : SingleEndProperHCobordism W} {δ₁ δ₂ : ControlRadius}
    (hδ : ∀ t : HalfLine, δ₁ t ≤ δ₂ t) (Wctrl : ProperControlMapWitness S δ₁) :
    ProperControlMapWitness S δ₂ where
  r := Wctrl.r
  continuous_r := Wctrl.continuous_r
  proper_r := Wctrl.proper_r
  track_H₀ x s₁ s₂ := lt_of_lt_of_le (Wctrl.track_H₀ x s₁ s₂) (hδ _)
  track_H₁ x s₁ s₂ := lt_of_lt_of_le (Wctrl.track_H₁ x s₁ s₂) (hδ _)
  loop_fill γ := by
    obtain ⟨F, hF_bdry, hF_diam⟩ := Wctrl.loop_fill γ
    exact ⟨F, hF_bdry, fun x => by
      obtain ⟨z, hz⟩ := hF_diam x
      exact ⟨z, lt_of_lt_of_le hz (hδ _)⟩⟩

/-- Monotonicity of `WallTrappedSelfIndexedStructure` under pointwise radius enlargement `δ₁ ≤ δ₂`,
preserving ALL geometric data (`r_sm`, `slabCut`, `F_self`, `X_self`, `critIdx`, `layer`) definitionally! -/
def WallTrappedSelfIndexedStructure.weakenRadius
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ₁ δ₂ : ControlRadius} (hδ : ∀ t : HalfLine, δ₁ t ≤ δ₂ t)
    (S : WallTrappedSelfIndexedStructure hU D eU δ₁) :
    WallTrappedSelfIndexedStructure hU D eU δ₂ where
  Wctrl := S.Wctrl.weakenRadius hδ
  r_sm := S.r_sm
  slabCut := S.slabCut
  δ_wall := S.δ_wall
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  layer := S.layer
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  slabCut_strictMono := S.slabCut_strictMono
  slabCut_Ioo := S.slabCut_Ioo
  slabCut_step := S.slabCut_step
  slab_compact := S.slab_compact
  sublevel_compact := S.sublevel_compact
  δ_wall_bounds := S.δ_wall_bounds
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := S.crit_in_sublevel_finite
  crit_no_wall := S.crit_no_wall
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  regular_five_levels := S.regular_five_levels
  isClosed_layer := S.isClosed_layer
  cover_layers := S.cover_layers
  isClosedEmbedding_midEmb := S.isClosedEmbedding_midEmb
  mid_in_interface := S.mid_in_interface
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  X_self_walls := S.X_self_walls
  X_self_trapping_Icc := S.X_self_trapping_Icc
  X_self_trapping_Iic := S.X_self_trapping_Iic

/-- Transport `WallTrappedMorseSmaleData` across `weakenRadius` (all geometric fields are definitionally equal!). -/
def WallTrappedMorseSmaleData.weakenRadius
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ₁ δ₂ : ControlRadius} (hδ : ∀ t : HalfLine, δ₁ t ≤ δ₂ t)
    {S : WallTrappedSelfIndexedStructure hU D eU δ₁}
    (M : WallTrappedMorseSmaleData S) :
    WallTrappedMorseSmaleData (S.weakenRadius hδ) where
  traces :=
    { orient := M.traces.orient
      descMap := M.traces.descMap
      descK := M.traces.descK
      descU := M.traces.descU
      descK_cpt := M.traces.descK_cpt
      descU_open := M.traces.descU_open
      descK_sub := M.traces.descK_sub
      desc_smooth := M.traces.desc_smooth
      desc_trapped := M.traces.desc_trapped
      ascMap := M.traces.ascMap
      ascK := M.traces.ascK
      ascU := M.traces.ascU
      ascK_cpt := M.traces.ascK_cpt
      ascU_open := M.traces.ascU_open
      ascK_sub := M.traces.ascK_sub
      asc_smooth := M.traces.asc_smooth
      asc_trapped := M.traces.asc_trapped
      transverse := M.traces.transverse
      hcomp₁₂ := M.traces.hcomp₁₂
      hcomp₂₃ := M.traces.hcomp₂₃
      hcomp₃₄ := M.traces.hcomp₃₄
      hcomp₄₅ := M.traces.hcomp₄₅ }
  retraction := M.retraction
  beltSphere := M.beltSphere
  attachingSphere := M.attachingSphere
  belt_disjoint := M.belt_disjoint
  belt_locallyFinite := M.belt_locallyFinite
  attaching_disjoint := M.attaching_disjoint
  attaching_locallyFinite := M.attaching_locallyFinite

/-- Helper: given ANY `δ : ControlRadius` and proper bottom homotopy `(L₀, hL₀_proper)`, produces a
`WallTrappedSelfIndexedStructure` at scale `clampControlRadiusEighth δ ≤ min(δ, 1/8)` simultaneously
controlling all `L₀` tracks! -/
theorem exists_wallTrapped_structure_small_with_L0_control
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (δ : ControlRadius) :
    ∃ S : WallTrappedSelfIndexedStructure hU D eU (clampControlRadiusEighth δ),
      (∀ t : HalfLine, clampControlRadiusEighth δ t ≤ 1 / 8) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          clampControlRadiusEighth δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) := by
  obtain ⟨S, htrack⟩ :=
    exists_wall_trapped_self_indexed_structure_with_L0_control hU D eU L₀ hL₀_proper
      (clampControlRadiusEighth δ)
  exact ⟨S, clampControlRadiusEighth_le_eighth δ, htrack⟩

end Part1AllSixStagesAndVanishing

/-! ## Part 2A — Minimal Descending Windows, Global Morse Charts, & Local Descending Disks -/

section Part2ACanonicalHandleGenerators

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Minimal radius `descRad m ∈ {0, 1}` making `slabWindow S m (descRad m)` a downward
self-trapping window (`Even (m + descRad m)`) containing `S.descendingWindow m`! -/
def descRad (m : ℕ) : ℕ :=
  if Even m then 0 else 1

lemma even_add_descRad (m : ℕ) : Even (m + descRad m) := by
  unfold descRad
  split_ifs with h
  · simpa using h
  · rw [Nat.not_even_iff_odd] at h
    rcases h with ⟨r, hr⟩
    exact ⟨r + 1, by omega⟩

lemma descRad_le_one (m : ℕ) : descRad m ≤ 1 := by
  unfold descRad; split_ifs <;> omega

omit [SecondCountableTopology P] in
/-- Every minimal descending window `slabWindow S m (descRad m)` for `m ∈ [n - R, n + R]` lies
inside ANY larger downward self-trapping window `slabWindow S n R` (`Even (n + R)`)! -/
lemma slabWindow_descRad_subset
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R m : ℕ} (heven : Even (n + R)) (hm_lo : n - R ≤ m) (hm_hi : m ≤ n + R) :
    slabWindow S m (descRad m) ⊆ slabWindow S n R := by
  intro w ⟨hlo, hhi⟩
  have hhi_le : m + descRad m ≤ n + R := by
    unfold descRad
    split_ifs with hm
    · omega
    · rw [Nat.not_even_iff_odd] at hm
      rcases hm with ⟨a, ha⟩
      rcases heven with ⟨b, hb⟩
      omega
  refine ⟨?_, hhi.trans (S.slabCut_strictMono.monotone hhi_le)⟩
  by_cases hnR : n ≤ R
  · exact Or.inl hnR
  · right
    have hgt_lo : descRad m < m := by
      unfold descRad
      split_ifs with hm
      · omega
      · rw [Nat.not_even_iff_odd] at hm
        rcases hm with ⟨a, ha⟩
        rcases heven with ⟨b, hb⟩
        omega
    have hge_m : S.slabCut (m - descRad m - 1) ≤ S.r_sm w := hlo.resolve_left (by omega)
    have hlo_le : n - R - 1 ≤ m - descRad m - 1 := by
      unfold descRad
      split_ifs with hm
      · omega
      · rw [Nat.not_even_iff_odd] at hm
        rcases hm with ⟨a, ha⟩
        rcases heven with ⟨b, hb⟩
        omega
    exact (S.slabCut_strictMono.monotone hlo_le).trans hge_m

omit [SecondCountableTopology P] in
/-- `S.descendingWindow m ⊆ slabWindow S m (descRad m)` for every slab `m : ℕ`. -/
lemma descendingWindow_subset_slabWindow_descRad
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (m : ℕ) :
    S.descendingWindow m ⊆ slabWindow S m (descRad m) := by
  intro w hw
  unfold WallTrappedSelfIndexedStructure.descendingWindow at hw
  unfold slabWindow descRad
  by_cases hm : Even m
  · rw [ite_eq_left hm] at hw ⊢
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0] at hw
      subst hm0
      exact ⟨Or.inl le_rfl, hw.le⟩
    · rw [ite_eq_right hm0] at hw
      exact ⟨Or.inr (by simpa using hw.1.le), by simpa using hw.2.le⟩
  · rw [ite_eq_right hm] at hw ⊢
    by_cases hm2 : m < 2
    · rw [ite_eq_left hm2] at hw
      have hm1 : m = 1 := by
        rw [Nat.not_even_iff_odd] at hm; rcases hm with ⟨r, hr⟩; omega
      subst hm1
      exact ⟨Or.inl le_rfl, hw.le⟩
    · rw [ite_eq_right hm2] at hw
      refine ⟨Or.inr ?_, hw.2.le⟩
      have hidx : m - 1 - 1 = m - 2 := by omega
      rw [hidx]; exact hw.1.le

omit [SecondCountableTopology P] in
/-- `S.openSlab m` maps into `slabWindow S m (descRad m)` for every slab `m : ℕ`. -/
lemma openSlab_subset_slabWindow_descRad
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (m : ℕ)
    {w : CappedInterior U} (hw : w ∈ S.openSlab m) :
    w.1 ∈ slabWindow S m (descRad m) := by
  have h1 := openSlab_subset_descendingWindow S m hw
  rw [openWallWindow_descWindow_eq] at h1
  exact descendingWindow_subset_slabWindow_descRad S m h1

omit [SecondCountableTopology P] in
/-- Bridge between `Outer.relHomologyMap` and `DiffTop.relHMap` for subspace inclusions. -/
lemma relHomologyMap_eq_relHMap {W : Type} [TopologicalSpace W]
    {A B A' B' : Set W} (hAB : A ⊆ B) (hA'B' : A' ⊆ B') (hAA' : A ⊆ A') (hBB' : B ⊆ B') (n : ℕ) :
    relHomologyMap hAB hA'B' hAA' hBB' n =
      relHMap hAB hA'B' ⟨Set.inclusion hBB', continuous_inclusion hBB'⟩ (fun a => hAA' a.2) n :=
  rfl

/-- Composing a general continuous pair map (`relHMap`) with a subspace inclusion (`relHomologyMap`). -/
lemma relHMap_comp_relHomologyMap {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    {A B : Set X} {C D C' D' : Set W} (hAB : A ⊆ B) (hCD : C ⊆ D) (hC'D' : C' ⊆ D')
    (hCC' : C ⊆ C') (hDD' : D ⊆ D')
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C) (n : ℕ) :
    relHMap hAB hCD f hfA n ≫ relHomologyMap hCD hC'D' hCC' hDD' n =
      relHMap hAB hC'D' ((⟨Set.inclusion hDD', continuous_inclusion hDD'⟩ : C(D, D')).comp f)
        (fun a => hCC' (hfA a)) n := by
  rw [relHomologyMap_eq_relHMap]
  exact (relHMap_comp hAB hCD hC'D' f hfA
    ⟨Set.inclusion hDD', continuous_inclusion hDD'⟩ (fun c => hCC' c.2) n).symm

/-- Canonical enumeration of index-`k` critical points in slab `m`. -/
def critPt
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) : CappedInterior U :=
  ((S.slabCritSet_finite k m).toFinset.equivFin.symm i).1

omit [SecondCountableTopology P] in
lemma critPt_mem_slabCritSet
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    critPt S k m i ∈ S.slabCritSet k m :=
  (S.slabCritSet_finite k m).mem_toFinset.mp ((S.slabCritSet_finite k m).toFinset.equivFin.symm i).2

omit [SecondCountableTopology P] in
lemma critPt_isCriticalPt
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) (critPt S k m i) := by
  have hm := critPt_mem_slabCritSet S k m i
  cases m <;> exact hm.1

omit [SecondCountableTopology P] in
lemma critPt_idx
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    S.critIdx (critPt S k m i) = k := by
  have hm := critPt_mem_slabCritSet S k m i
  cases m <;> exact hm.2.1

omit [SecondCountableTopology P] in
lemma critPt_mem_openSlab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    critPt S k m i ∈ S.openSlab m :=
  S.slabCritSet_subset_openSlab k m (critPt_mem_slabCritSet S k m i)

omit [SecondCountableTopology P] in
lemma critPt_injective
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) {m₁ m₂ : ℕ} {i₁ : Fin (S.slabCount k m₁)} {i₂ : Fin (S.slabCount k m₂)}
    (hEq : critPt S k m₁ i₁ = critPt S k m₂ i₂) :
    (⟨m₁, i₁⟩ : Σ m : ℕ, Fin (S.slabCount k m)) = ⟨m₂, i₂⟩ := by
  have hm_eq : m₁ = m₂ := by
    have h1 := critPt_mem_openSlab S k m₁ i₁
    have h2 := critPt_mem_openSlab S k m₂ i₂
    rw [hEq] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : S.r_sm (critPt S k m₂ i₂).1 < S.slabCut m₁ := by
        cases m₁ with | zero => exact h1 | succ _ => exact h1.2
      obtain ⟨m₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      have hgt2 : S.slabCut m₂' < S.r_sm (critPt S k (m₂' + 1) i₂).1 := h2.1
      have hmono : S.slabCut m₁ ≤ S.slabCut m₂' := S.slabCut_strictMono.monotone (by omega)
      linarith
    · have hle : S.r_sm (critPt S k m₂ i₂).1 < S.slabCut m₂ := by
        cases m₂ with | zero => exact h2 | succ _ => exact h2.2
      obtain ⟨m₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
      have hgt1 : S.slabCut m₁' < S.r_sm (critPt S k m₂ i₂).1 := h1.1
      have hmono : S.slabCut m₂ ≤ S.slabCut m₁' := S.slabCut_strictMono.monotone (by omega)
      linarith
  subst hm_eq
  have hi : i₁ = i₂ := ((S.slabCritSet_finite k m₁).toFinset.equivFin.symm).injective (Subtype.ext hEq)
  subst hi; rfl

omit [SecondCountableTopology P] in
/-- Surjectivity of `critPt` onto all index-`k` critical points in `slabWindow S n R`. -/
lemma exists_critPt_eq_of_mem_slabWindow
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R : ℕ) {p : CappedInterior U}
    (hc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) (hidx : S.critIdx p = k)
    (hwin : p.1 ∈ slabWindow S n R) :
    ∃ (m : ℕ) (_ : m ∈ Finset.Icc (n - R) (n + R)) (i : Fin (S.slabCount k m)),
      critPt S k m i = p := by
  classical
  have hex0 : ∃ m : ℕ, S.r_sm p.1 ≤ S.slabCut m := ⟨n + R, hwin.2⟩
  let m : ℕ := Nat.find hex0
  have hm_le : S.r_sm p.1 ≤ S.slabCut m := Nat.find_spec hex0
  have hm_hi : m ≤ n + R := Nat.find_min' hex0 hwin.2
  have hpm : p ∈ S.slabCritSet k m := by
    cases hm : m with
    | zero => exact ⟨hc, hidx, by rwa [hm] at hm_le⟩
    | succ m' =>
      have hgt : S.slabCut m' < S.r_sm p.1 :=
        lt_of_not_ge (Nat.find_min hex0 (show m' < m by omega))
      exact ⟨hc, hidx, hgt, by rwa [hm] at hm_le⟩
  have hm_lo : n - R ≤ m := by
    rcases hwin.1 with hle | hge
    · omega
    · by_contra hlt; push Not at hlt
      have hle_wall : S.r_sm p.1 ≤ S.slabCut (n - R - 1) :=
        hm_le.trans (S.slabCut_strictMono.monotone (by omega))
      have hEq : S.r_sm p.1 = S.slabCut (n - R - 1) := le_antisymm hle_wall hge
      have hno := S.crit_no_wall p hc (n - R - 1)
      rw [hEq, sub_self, abs_zero] at hno
      linarith [(S.δ_wall_bounds (n - R - 1)).1]
  let i : Fin (S.slabCount k m) :=
    (S.slabCritSet_finite k m).toFinset.equivFin ⟨p, (S.slabCritSet_finite k m).mem_toFinset.mpr hpm⟩
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, i, ?_⟩
  change (((S.slabCritSet_finite k m).toFinset.equivFin.symm i).1) = p
  dsimp only [i]
  rw [Equiv.symm_apply_apply]

/-- Fixed global Morse chart & safe local radius data at each critical point `critPt S k m i`. -/
structure CritChartData
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) where
  φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)
  hp_src : critPt S k m i ∈ φ.source
  hφp : φ (critPt S k m i) = 0
  hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source
  hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target
  hquad : ∀ z ∈ φ.target, S.F_self (φ.symm z).1 = S.F_self (critPt S k m i).1 + morseQuad k.1 5 z
  r : ℝ
  hr_pos : 0 < r
  hcb_tgt : Metric.closedBall (0 : Euc 5) (2 * r) ⊆ φ.target
  hcb_slab : φ.symm '' Metric.closedBall (0 : Euc 5) (2 * r) ⊆ S.openSlab m
  hr_lo : interiorStageLo k < S.F_self (critPt S k m i).1 - r ^ 2
  hr_hi : S.F_self (critPt S k m i).1 + r ^ 2 < interiorStageHi k
  hno_crit_below : ∀ w : CappedInterior U,
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w.1 ∈ slabWindow S m (descRad m) →
    S.F_self (critPt S k m i).1 - r ^ 2 ≤ S.F_self w.1 → S.F_self w.1 < S.F_self (critPt S k m i).1 → False

omit [SecondCountableTopology P] in
lemma exists_critChartData
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    Nonempty (CritChartData S k m i) := by
  classical
  let p := critPt S k m i
  have hpc := critPt_isCriticalPt S k m i
  have hpidx := critPt_idx S k m i
  have hpslab := critPt_mem_openSlab S k m i
  obtain ⟨k', hk', φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ :=
    exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse p hpc
  have hk'_eq : k' = k.1 := by
    have h1 := S.critIdx_unique p hpc k' hk' φ hp_src hφp
      (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
    rw [hpidx] at h1; exact h1
  subst hk'_eq
  have hisOpen_slab : IsOpen (S.openSlab m) := by
    cases m with
    | zero => exact isOpen_lt S.r_sm_smooth_int.continuous continuous_const
    | succ r =>
      exact (isOpen_lt continuous_const S.r_sm_smooth_int.continuous).inter
        (isOpen_lt S.r_sm_smooth_int.continuous continuous_const)
  have hO_open : IsOpen (φ.target ∩ φ.symm ⁻¹' S.openSlab m) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hisOpen_slab
  have h0_mem : (0 : Euc 5) ∈ φ.target ∩ φ.symm ⁻¹' S.openSlab m :=
    ⟨by rw [← hφp]; exact φ.map_source hp_src,
     by rw [Set.mem_preimage, ← hφp, φ.left_inv hp_src]; exact hpslab⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hO_open 0 h0_mem
  have hband := S.self_indexed p hpc
  rw [hpidx] at hband
  have hst_b := interiorStage_bounds k
  have hv_lo : interiorStageLo k < S.F_self p.1 := lt_trans hst_b.2.1 hband.1
  have hv_hi : S.F_self p.1 < interiorStageHi k := lt_trans hband.2 hst_b.2.2.1
  -- Gap below `S.F_self p.1` from all finitely many other critical values in `slabWindow S m (descRad m)`:
  let belowVals : Finset ℝ :=
    ((S.crit_in_sublevel_finite (m + descRad m)).toFinset.filter
      (fun w => S.F_self w.1 < S.F_self p.1)).image (fun w => S.F_self w.1)
  have hgap_ex : ∃ g > 0, ∀ w : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w.1 ∈ slabWindow S m (descRad m) →
      S.F_self w.1 < S.F_self p.1 → S.F_self w.1 < S.F_self p.1 - g := by
    by_cases hne : belowVals.Nonempty
    · let v_max := belowVals.max' hne
      have hv_lt : v_max < S.F_self p.1 := by
        obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (Finset.max'_mem belowVals hne)
        dsimp only [v_max]; rw [← hw_eq]; exact (Finset.mem_filter.mp hw).2
      refine ⟨(S.F_self p.1 - v_max) / 2, by linarith, fun w hwc hww hlt => ?_⟩
      have hmem : S.F_self w.1 ∈ belowVals := Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr
          ⟨(S.crit_in_sublevel_finite (m + descRad m)).mem_toFinset.mpr ⟨hwc, hww.2⟩, hlt⟩, rfl⟩
      have hle : S.F_self w.1 ≤ v_max := Finset.le_max' belowVals _ hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun w hwc hww hlt => ?_⟩
      have hmem : S.F_self w.1 ∈ belowVals := Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr
          ⟨(S.crit_in_sublevel_finite (m + descRad m)).mem_toFinset.mpr ⟨hwc, hww.2⟩, hlt⟩, rfl⟩
      rw [hne] at hmem; exact (Finset.notMem_empty _ hmem).elim
  obtain ⟨g, hg_pos, hg_prop⟩ := hgap_ex
  let ε : ℝ := min (min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1)) g / 2
  have hε_pos : 0 < ε := by
    have : 0 < min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1) :=
      lt_min (by linarith) (by linarith)
    dsimp only [ε]; positivity
  let r : ℝ := min (R₀ / 4) (Real.sqrt ε)
  have hr_pos : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr hε_pos)
  have hr_sq_le : r ^ 2 ≤ ε := by
    have h1 : r ≤ Real.sqrt ε := min_le_right _ _
    have h2 : r ^ 2 ≤ (Real.sqrt ε) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hε_pos.le] at h2
  have h2r_lt : 2 * r < R₀ := by
    have h1 : r ≤ R₀ / 4 := min_le_left _ _
    linarith
  refine ⟨{
    φ := φ, hp_src := hp_src, hφp := hφp, hφ_sm := hφ_sm, hφs_sm := hφs_sm, hquad := hquad
    r := r, hr_pos := hr_pos
    hcb_tgt := (Metric.closedBall_subset_ball h2r_lt).trans (hR₀_sub.trans Set.inter_subset_left)
    hcb_slab := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hR₀_sub (Metric.closedBall_subset_ball h2r_lt hz)).2
    hr_lo := by
      have hm1 : min (min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1)) g ≤
          min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1) := min_le_left _ _
      have hm2 : min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1) ≤
          S.F_self p.1 - interiorStageLo k := min_le_left _ _
      have h1 : ε < S.F_self p.1 - interiorStageLo k := by dsimp only [ε]; linarith
      linarith
    hr_hi := by
      have hm1 : min (min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1)) g ≤
          min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1) := min_le_left _ _
      have hm2 : min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1) ≤
          interiorStageHi k - S.F_self p.1 := min_le_right _ _
      have h1 : ε < interiorStageHi k - S.F_self p.1 := by dsimp only [ε]; linarith
      linarith
    hno_crit_below := fun w hwc hww hge hlt => by
      have hm_le : min (min (S.F_self p.1 - interiorStageLo k) (interiorStageHi k - S.F_self p.1)) g ≤ g :=
        min_le_right _ _
      have h1 : ε < g := by dsimp only [ε]; linarith
      have h2 := hg_prop w hwc hww hlt
      linarith }⟩

/-- Globally fixed Morse chart & radius data at `critPt S k m i`. -/
def critChartData
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) : CritChartData S k m i :=
  (exists_critChartData S k m i).some

/-- Local descending `k`-disk map `Δ^{loc}_p : D^k → {w ∈ slabWindow S m (descRad m) | F_self w ≤ F_self p}`
defined purely inside the fixed Morse chart `(critChartData S k m i).φ`! -/
def localDescDisk
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    C(stdDisk k.1,
      ({w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
        S.F_self w ≤ S.F_self (critPt S k m i).1} : Set (CappedCylinder U))) :=
  let cd := critChartData S k m i
  have hk5 : k.1 ≤ 5 := by omega
  let eSplit := euc5SplitEquiv k.1 hk5
  let zMap : stdDisk k.1 → Euc 5 := fun x => eSplit.symm (cd.r • x.1, 0)
  have hz_mem : ∀ x : stdDisk k.1, zMap x ∈ Metric.closedBall (0 : Euc 5) (2 * cd.r) := fun x => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx1 : ‖x.1‖ ≤ 1 := by simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using x.2
    have hsq : ‖zMap x‖ ^ 2 ≤ (cd.r) ^ 2 := by
      dsimp only [zMap]
      rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos cd.hr_pos, norm_zero, zero_pow two_ne_zero, add_zero, mul_pow]
      have hxsq : ‖x.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x.1]
      nlinarith [sq_nonneg cd.r]
    have hle : ‖zMap x‖ ≤ cd.r := by nlinarith [norm_nonneg (zMap x), cd.hr_pos]
    linarith [cd.hr_pos]
  have hz_cont : Continuous zMap :=
    eSplit.symm.continuous.comp
      (((continuous_const_smul cd.r).comp continuous_subtype_val).prodMk continuous_const)
  ⟨fun x =>
    ⟨(cd.φ.symm (zMap x)).1,
      ⟨openSlab_subset_slabWindow_descRad S m (cd.hcb_slab ⟨zMap x, hz_mem x, rfl⟩), by
        rw [cd.hquad (zMap x) (cd.hcb_tgt (hz_mem x)), euc5SplitEquiv_morseQuad hk5]
        dsimp only [zMap]; rw [eSplit.apply_symm_apply]
        simp only [norm_zero, zero_pow two_ne_zero, zero_sub]
        linarith [sq_nonneg ‖cd.r • x.1‖]⟩⟩,
    continuous_induced_rng.mpr (show Continuous (fun x : stdDisk k.1 => (cd.φ.symm (zMap x)).1) from
      continuous_subtype_val.comp
        ((cd.φ.continuousOn_symm.mono cd.hcb_tgt).comp_continuous hz_cont hz_mem))⟩

omit [SecondCountableTopology P] in
lemma localDescDisk_bdry
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) (a : stdDiskBdry k.1) :
    (localDescDisk S k m i ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1 ∈
      ({w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
        S.F_self w ≤ S.F_self (critPt S k m i).1 - (critChartData S k m i).r ^ 2} :
        Set (CappedCylinder U)) := by
  let cd := critChartData S k m i
  have hk5 : k.1 ≤ 5 := by omega
  let eSplit := euc5SplitEquiv k.1 hk5
  let z : Euc 5 := eSplit.symm (cd.r • a.1, 0)
  have ha1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
  have hz_mem : z ∈ Metric.closedBall (0 : Euc 5) (2 * cd.r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = cd.r ^ 2 := by
      dsimp only [z]; rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
      simp [norm_smul, abs_of_pos cd.hr_pos, ha1]
    have hle : ‖z‖ = cd.r := by nlinarith [norm_nonneg z, cd.hr_pos]
    linarith [cd.hr_pos]
  refine ⟨openSlab_subset_slabWindow_descRad S m (cd.hcb_slab ⟨z, hz_mem, rfl⟩), ?_⟩
  change S.F_self (cd.φ.symm z).1 ≤ S.F_self (critPt S k m i).1 - cd.r ^ 2
  rw [cd.hquad z (cd.hcb_tgt hz_mem), euc5SplitEquiv_morseQuad hk5]
  dsimp only [z]; rw [eSplit.apply_symm_apply]
  simp [norm_smul, abs_of_pos cd.hr_pos, ha1]

/-- Local descending `k`-disk homology class in `H_k(X_{v_p}(W_m), X_{v_p - r^2}(W_m))`. -/
def localDescClass
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    relHomology
      (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1 - (critChartData S k m i).r ^ 2} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1 - (critChartData S k m i).r ^ 2}) =>
        ⟨hw.1, by linarith [hw.2, sq_nonneg (critChartData S k m i).r]⟩) k.1 :=
  relHMap (stdDiskBdry_subset k.1) _ (localDescDisk S k m i) (localDescDisk_bdry S k m i) k.1
    ((diskPairHomologyIsoZ k.1).inv (1 : ℤ))

omit [SecondCountableTopology P] in
/-- Surjectivity of `H_k(X_{v_p}(W_m), X_{a_k}(W_m)) → H_k(X_{v_p}(W_m), X_{v_p - r^2}(W_m))`:
allows lifting `localDescClass` ONCE AND FOR ALL into the minimal downward window `W_m`! -/
lemma exists_lift_localDescClass
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    let cd := critChartData S k m i
    let W_m := slabWindow S m (descRad m)
    let v_p := S.F_self (critPt S k m i).1
    let X_a : Set (CappedCylinder U) := {w | w ∈ W_m ∧ S.F_self w ≤ interiorStageLo k}
    let X_c : Set (CappedCylinder U) := {w | w ∈ W_m ∧ S.F_self w ≤ v_p - cd.r ^ 2}
    let X_v : Set (CappedCylinder U) := {w | w ∈ W_m ∧ S.F_self w ≤ v_p}
    have hAc : X_a ⊆ X_c := fun _ hw => ⟨hw.1, by linarith [hw.2, cd.hr_lo]⟩
    have hCv : X_c ⊆ X_v := fun _ hw => ⟨hw.1, by linarith [hw.2, sq_nonneg cd.r]⟩
    ∃ α : relHomology (hAc.trans hCv) k.1,
      relHomologyMap (hAc.trans hCv) hCv hAc Subset.rfl k.1 α = localDescClass S k m i := by
  classical
  intro cd W_m v_p X_a X_c X_v hAc hCv
  have hsurj : ∀ (j0 : ℕ), j0 = k.1 →
      Function.Surjective (relHomologyMap (hAc.trans hCv) hCv hAc Subset.rfl j0) := by
    intro j0 hj0 z
    cases j0 with
    | zero =>
      have hfac : (topSSetPair (hAc.trans hCv)).homologyπ ZAb 0 ≫
          relHomologyMap (hAc.trans hCv) hCv hAc Subset.rfl 0 =
          (topSSetPair hCv).homologyπ ZAb 0 := by
        have hch := chainComplexπ_comp_relChainComplexMap (hAc.trans hCv) hCv hAc Subset.rfl
        have hid : topSubIncl (Subset.rfl : X_v ⊆ X_v) = 𝟙 (TopCat.of X_v) := by ext x <;> rfl
        rw [hid, TopCat.toSSet.map_id] at hch
        have h1 : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of X_v))) ZAb =
            𝟙 ((topSSetPair hCv).right.chainComplex ZAb) :=
          ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map_id _
        rw [h1] at hch
        have hhom := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (hch.trans (Category.id_comp _))
        rw [HomologicalComplex.homologyMap_comp] at hhom; exact hhom
      have hEpiG : Epi (relHomologyMap (hAc.trans hCv) hCv hAc Subset.rfl 0) :=
        @epi_of_epi_fac _ _ _ _ _ _ _ _ (inferInstance : Epi ((topSSetPair hCv).homologyπ ZAb 0)) hfac
      exact (AddCommGrpCat.epi_iff_surjective _).mp hEpiG z
    | succ k' =>
      have hb := interiorStage_bounds k
      have hpband := S.self_indexed (critPt S k m i) (critPt_isCriticalPt S k m i)
      rw [critPt_idx S k m i] at hpband
      have hcv_lt_b : v_p - cd.r ^ 2 < interiorStageHi k := by
        linarith [cd.hr_hi, sq_nonneg cd.r]
      have hcrit_band : ∀ q : CappedInterior U,
          IsCriticalPt 5 (S.F_self ∘ Subtype.val) q → q.1 ∈ W_m →
          interiorStageLo k ≤ S.F_self q.1 → S.F_self q.1 ≤ v_p - cd.r ^ 2 →
          interiorStageLo k < S.F_self q.1 ∧ S.F_self q.1 < v_p - cd.r ^ 2 ∧
          S.F_self q.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun q hqc hqw hlo hhi => by
        have h1 := crit_in_interiorStage_band S k hqc hlo (hhi.trans hcv_lt_b.le)
        refine ⟨h1.2.1, lt_of_le_of_ne hhi ?_, h1.2.2.2⟩
        intro hEq
        exact cd.hno_crit_below q hqc hqw hEq.ge (by rw [hEq]; nlinarith [cd.hr_pos])
      let Crit_lo : Set (CappedInterior U) :=
        {q | IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ q.1 ∈ W_m ∧
          interiorStageLo k ≤ S.F_self q.1 ∧ S.F_self q.1 ≤ v_p - cd.r ^ 2}
      have hCrit_fin : Crit_lo.Finite :=
        (S.crit_in_sublevel_finite (m + descRad m)).subset fun _ hq => ⟨hq.1, hq.2.1.2⟩
      have hres := wallTrapped_morseWindow_band_homology_concentrated_and_free S (even_add_descRad m) k
        (hCrit_fin.toFinset.image (fun q => S.F_self q.1)).card
        hb.1 cd.hr_lo.le (lt_trans hcv_lt_b hb.2.2.2) hcrit_band le_rfl
      have hZ : IsZero (relHomology hAc k') := hres.1 k' (by omega)
      have hδ0 : tripleδ hAc hCv (k' + 1) k' rfl z = 0 := eq_zero_of_isZero hZ _
      exact (ShortComplex.ab_exact_iff _).mp (triple_exact₃ hAc hCv (k' + 1) k' rfl) z hδ0
  exact hsurj k.1 rfl (localDescClass S k m i)

/-- Canonical window-independent handle generator class `handleGenClass S k m i` living in
`H_k(X_{v_p}(W_m), X_{a_k}(W_m))` inside the minimal downward window `W_m = slabWindow S m (descRad m)`! -/
def handleGenClass
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    relHomology
      (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ interiorStageLo k}) =>
        ⟨hw.1, by linarith [hw.2, (critChartData S k m i).hr_lo, sq_nonneg (critChartData S k m i).r]⟩) k.1 :=
  (exists_lift_localDescClass S k m i).choose

omit [SecondCountableTopology P] in
lemma handleGenClass_maps_to_localDescClass
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (m : ℕ) (i : Fin (S.slabCount k m)) :
    relHomologyMap
      (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k}) =>
        ⟨hw.1, by linarith [hw.2, (critChartData S k m i).hr_lo, sq_nonneg (critChartData S k m i).r]⟩)
      (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1 - (critChartData S k m i).r ^ 2} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧
          S.F_self w ≤ S.F_self (critPt S k m i).1 - (critChartData S k m i).r ^ 2}) =>
        ⟨hw.1, by linarith [hw.2, sq_nonneg (critChartData S k m i).r]⟩)
      (fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k}) =>
        ⟨hw.1, by linarith [hw.2, (critChartData S k m i).hr_lo]⟩)
      Subset.rfl k.1 (handleGenClass S k m i) = localDescClass S k m i :=
  (exists_lift_localDescClass S k m i).choose_spec

/-- Push `handleGenClass S k m i` into ANY band `(X_a(n, R) ⊆ X_b(n, R))` containing
`slabWindow S m (descRad m)` with `interiorStageLo k ≤ a` and `S.F_self (critPt S k m i).1 ≤ b`. -/
def pushHandleGenToBand
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) {n R : ℕ} (heven : Even (n + R))
    {a b : ℝ} (ha : interiorStageLo k ≤ a) (hab : a ≤ b)
    (m : ℕ) (hm_lo : n - R ≤ m) (hm_hi : m ≤ n + R)
    (i : Fin (S.slabCount k m)) (hv_le : S.F_self (critPt S k m i).1 ≤ b) :
    relHomology (show {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
      {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) =>
      ⟨hw.1, hw.2.trans hab⟩) k.1 :=
  relHomologyMap
    (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k} ⊆
      {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k}) =>
      ⟨hw.1, by linarith [hw.2, (critChartData S k m i).hr_lo, sq_nonneg (critChartData S k m i).r]⟩)
    (show {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
      {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) => ⟨hw.1, hw.2.trans hab⟩)
    (fun _ hw => ⟨slabWindow_descRad_subset S heven hm_lo hm_hi hw.1, hw.2.trans ha⟩)
    (fun _ hw => ⟨slabWindow_descRad_subset S heven hm_lo hm_hi hw.1, hw.2.trans hv_le⟩)
    k.1 (handleGenClass S k m i)

/-- Push `handleGenClass S k m i` directly into `(interiorMorseWindowFiltration S n R).handleGroup k`. -/
def pushHandleGenToStage
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) {n R : ℕ} (heven : Even (n + R))
    (m : ℕ) (hm_lo : n - R ≤ m) (hm_hi : m ≤ n + R)
    (i : Fin (S.slabCount k m)) :
    (interiorMorseWindowFiltration S n R).handleGroup k :=
  have hst := interiorMorseWindowFiltration_stage_eq k S n R
  have hv_le : S.F_self (critPt S k m i).1 ≤ interiorStageHi k := by
    have h1 := (critChartData S k m i).hr_hi
    linarith [sq_nonneg (critChartData S k m i).r]
  relHomologyMap
    (show {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k} ⊆
      {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ S.F_self (critPt S k m i).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S m (descRad m) ∧ S.F_self w ≤ interiorStageLo k}) =>
      ⟨hw.1, by linarith [hw.2, (critChartData S k m i).hr_lo, sq_nonneg (critChartData S k m i).r]⟩)
    ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      (by simp [Fin.le_iff_val_le_val]))
    (fun _ hw => by rw [hst.1]; exact ⟨slabWindow_descRad_subset S heven hm_lo hm_hi hw.1, hw.2⟩)
    (fun _ hw => by rw [hst.2]; exact ⟨slabWindow_descRad_subset S heven hm_lo hm_hi hw.1, hw.2.trans hv_le⟩)
    k.1 (handleGenClass S k m i)

/-- Canonical handle-basis homomorphism
`supportedWithinSubgroup (S.slabCount k) n R →+ (interiorMorseWindowFiltration S n R).handleGroup k`! -/
def handleBasisHom
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R : ℕ) (heven : Even (n + R)) :
    supportedWithinSubgroup (S.slabCount k) n R →+
      (interiorMorseWindowFiltration S n R).handleGroup k where
  toFun z :=
    ∑ m ∈ (Finset.Icc (n - R) (n + R)).attach,
      ∑ i : Fin (S.slabCount k m.1),
        (z.1 m.1 i) • pushHandleGenToStage S k heven m.1
          (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i
  map_zero' := by
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
    change ((0 : GradedFreeZ (S.slabCount k)) m.1 i) • _ = 0
    simp
  map_add' z₁ z₂ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    change ((z₁.1 + z₂.1) m.1 i) • _ = _
    rw [DFinsupp.add_apply, Pi.add_apply, add_zsmul]

omit [SecondCountableTopology P] in
lemma handleBasisHom_slabGen
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R : ℕ) (heven : Even (n + R))
    (m : ℕ) (hm_lo : n - R ≤ m) (hm_hi : m ≤ n + R) (i : Fin (S.slabCount k m))
    (hsupp : SupportedWithin n R (slabGen (S.slabCount k) m i)) :
    handleBasisHom S k n R heven ⟨slabGen (S.slabCount k) m i, hsupp⟩ =
      pushHandleGenToStage S k heven m hm_lo hm_hi i := by
  classical
  unfold handleBasisHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  let m0 : {x // x ∈ Finset.Icc (n - R) (n + R)} := ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩⟩
  rw [Finset.sum_eq_single m0]
  · rw [Finset.sum_eq_single i]
    · have h1 : slabGen (S.slabCount k) m i m i = 1 := by
        unfold slabGen; rw [DirectSum.of_eq_same]; simp
      rw [show (slabGen (S.slabCount k) m i m0.1 i) = 1 from h1, one_zsmul]
    · intro j _ hji
      have h0 : slabGen (S.slabCount k) m i m j = 0 := by
        unfold slabGen; rw [DirectSum.of_eq_same]; exact Pi.single_eq_of_ne hji 1
      rw [show (slabGen (S.slabCount k) m i m0.1 j) = 0 from h0, zero_zsmul]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro m' _ hm'
    have hne : m'.1 ≠ m := fun h => hm' (Subtype.ext h)
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : slabGen (S.slabCount k) m i m'.1 j = 0 := by
      unfold slabGen
      have hof := DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount k r) → ℤ) m m'.1 (Pi.single i 1) hne
      rw [hof]; rfl
    rw [h0, zero_zsmul]
  · intro h; exact absurd (Finset.mem_attach _ m0) h

omit [SecondCountableTopology P] in
/-- **NATURALITY `iso_mono` OF `handleBasisHom`** under window enlargement `R₁ ≤ R₂`! -/
lemma handleBasisHom_mono
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R₁ R₂ : ℕ) (h1 : Even (n + R₁)) (h2 : Even (n + R₂)) (hR : R₁ ≤ R₂)
    (z : supportedWithinSubgroup (S.slabCount k) n R₁) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
      (handleBasisHom S k n R₁ h1 z) =
    handleBasisHom S k n R₂ h2 ⟨z.1, supportedWithin_mono hR z.2⟩ := by
  classical
  unfold handleBasisHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  have hpush : ∀ (m : ℕ) (hlo1 : n - R₁ ≤ m) (hhi1 : m ≤ n + R₁) (i : Fin (S.slabCount k m)),
      relHomologyMap
        ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
        (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
        (pushHandleGenToStage S k h1 m hlo1 hhi1 i) =
      pushHandleGenToStage S k h2 m (by omega) (by omega) i := fun m hlo1 hhi1 i => by
    unfold pushHandleGenToStage
    exact relHomologyMap_comp_apply _ _ _ _ _ _ _ k.1 (handleGenClass S k m i)
  have hterm : ∀ m : {x // x ∈ Finset.Icc (n - R₁) (n + R₁)},
      relHomologyMap
        ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
        (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
        (∑ i : Fin (S.slabCount k m.1),
          z.1 m.1 i • pushHandleGenToStage S k h1 m.1
            (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i) =
      ∑ i : Fin (S.slabCount k m.1),
        z.1 m.1 i • pushHandleGenToStage S k h2 m.1
          (by have := (Finset.mem_Icc.mp m.2).1; omega)
          (by have := (Finset.mem_Icc.mp m.2).2; omega) i := fun m => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hpush m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i]
  simp_rw [hterm]
  -- Rewrite sums over `attach` to sums over `Icc`, then extend `Icc (n - R₁) (n + R₁) ⊆ Icc (n - R₂) (n + R₂)`!
  let f : ℕ → (interiorMorseWindowFiltration S n R₂).handleGroup k := fun m =>
    if hm : m ∈ Finset.Icc (n - R₂) (n + R₂) then
      ∑ i : Fin (S.slabCount k m),
        z.1 m i • pushHandleGenToStage S k h2 m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 i
    else 0
  have hlhs : (∑ m ∈ (Finset.Icc (n - R₁) (n + R₁)).attach,
        ∑ i : Fin (S.slabCount k m.1),
          z.1 m.1 i • pushHandleGenToStage S k h2 m.1
            (by have := (Finset.mem_Icc.mp m.2).1; omega)
            (by have := (Finset.mem_Icc.mp m.2).2; omega) i) =
      ∑ m ∈ Finset.Icc (n - R₁) (n + R₁), f m := by
    rw [← Finset.sum_attach (Finset.Icc (n - R₁) (n + R₁)) f]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm2 : m.1 ∈ Finset.Icc (n - R₂) (n + R₂) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp m.2).1; omega,
        by have := (Finset.mem_Icc.mp m.2).2; omega⟩
    dsimp only [f]; rw [dite_eq_left hm2]
  have hrhs : (∑ m ∈ (Finset.Icc (n - R₂) (n + R₂)).attach,
        ∑ i : Fin (S.slabCount k m.1),
          z.1 m.1 i • pushHandleGenToStage S k h2 m.1
            (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i) =
      ∑ m ∈ Finset.Icc (n - R₂) (n + R₂), f m := by
    rw [← Finset.sum_attach (Finset.Icc (n - R₂) (n + R₂)) f]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]; rw [dite_eq_left m.2]
  rw [hlhs, hrhs]
  refine Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
    by have := (Finset.mem_Icc.mp hm).2; omega⟩) fun m hm2 hm1 => ?_
  dsimp only [f]; rw [dite_eq_left hm2]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hgt : (R₁ : ℤ) < |(m : ℤ) - (n : ℤ)| := by
    rw [Finset.mem_Icc] at hm1
    by_contra hle; push Not at hle
    rw [abs_le] at hle
    exact hm1 ⟨by omega, by omega⟩
  have hz0 : z.1 m = 0 := z.2 m hgt
  rw [hz0]; simp

end Part2ACanonicalHandleGenerators

/-! ## Part 2B — Ascending-Disk Excision, Single-Level Basis Matching & Canonical `handleBasisEquiv` -/

section Part2BHandleBasisBijectivity

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Local Morse ascending-disk punctured box `(Box, BoxPunct)` in `Euc k × Euc (5 - k)`. -/
private def morseBox (k : Fin 6) (ρ : ℝ) : Set (Euc k.1 × Euc (5 - k.1)) :=
  {p | ‖p.1‖ < ρ / 2 ∧ ‖p.2‖ < ρ ∧ -(‖p.1‖ ^ 2) + ‖p.2‖ ^ 2 ≤ ρ ^ 2 / 2}

private def morseBoxPunct (k : Fin 6) (ρ : ℝ) : Set (Euc k.1 × Euc (5 - k.1)) :=
  {p | p ∈ morseBox k ρ ∧ p.1 ≠ 0}

private lemma morseBoxPunct_sub (k : Fin 6) (ρ : ℝ) : morseBoxPunct k ρ ⊆ morseBox k ρ :=
  fun _ hp => hp.1

private def diskIntoMorseBox (k : Fin 6) {ρ : ℝ} (hρ : 0 < ρ) :
    C(stdDisk k.1, morseBox k ρ) :=
  ⟨fun x =>
    ⟨((ρ / 4) • x.1, 0), by
      have hx1 : ‖x.1‖ ≤ 1 := by simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using x.2
      refine ⟨?_, by simp [hρ], ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
      · simp only [norm_zero, zero_pow two_ne_zero, add_zero]
        nlinarith [sq_nonneg ‖(ρ / 4) • x.1‖, sq_nonneg ρ]⟩,
    continuous_induced_rng.mpr
      (((continuous_const_smul (ρ / 4)).comp continuous_subtype_val).prodMk continuous_const)⟩

private lemma diskIntoMorseBox_bdry (k : Fin 6) {ρ : ℝ} (hρ : 0 < ρ) (a : stdDiskBdry k.1) :
    (diskIntoMorseBox k hρ ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1 ∈ morseBoxPunct k ρ := by
  refine ⟨(diskIntoMorseBox k hρ ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).2, ?_⟩
  change (ρ / 4) • a.1 ≠ 0
  have ha1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
  intro h0
  have hn := congrArg norm h0
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ha1, mul_one, norm_zero] at hn
  linarith

/-- Core inclusion `(D^k, S^{k-1}) ↪ (morseBox k ρ, morseBoxPunct k ρ)` induces an ISOMORPHISM
on relative singular homology in EVERY degree `j : ℕ`! -/
private lemma isIso_diskIntoMorseBox (k : Fin 6) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    IsIso (relHMap (stdDiskBdry_subset k.1) (morseBoxPunct_sub k ρ)
      (diskIntoMorseBox k hρ) (diskIntoMorseBox_bdry k hρ) j) := by
  let ι := diskIntoMorseBox k hρ
  let hιA := diskIntoMorseBox_bdry k hρ
  let c0_disk : stdDisk k.1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let eB : ContinuousMap.HomotopyEquiv (stdDisk k.1) (morseBox k ρ) :=
    { toFun := ι
      invFun := ContinuousMap.const _ c0_disk
      left_inv := ⟨{
        toFun := fun tx => ⟨(tx.1 : ℝ) • tx.2.1, by
          simp only [stdDisk, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg tx.1.2.1]
          have hx1 : ‖tx.2.1‖ ≤ 1 := by simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using tx.2.2
          have ht1 : (tx.1 : ℝ) ≤ 1 := tx.1.2.2
          nlinarith [norm_nonneg tx.2.1]⟩
        continuous_toFun := continuous_induced_rng.mpr
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))
        map_zero_left := fun x => Subtype.ext (by simp [c0_disk])
        map_one_left := fun x => Subtype.ext (by simp) }⟩
      right_inv := ⟨{
        toFun := fun tp => ⟨((tp.1 : ℝ) • tp.2.1.1, (tp.1 : ℝ) • tp.2.1.2), by
          have ht0 : 0 ≤ (tp.1 : ℝ) := tp.1.2.1
          have ht1 : (tp.1 : ℝ) ≤ 1 := tp.1.2.2
          have h1 : ‖tp.2.1.1‖ < ρ / 2 := tp.2.2.1
          have h2 : ‖tp.2.1.2‖ < ρ := tp.2.2.2.1
          have h3 : -(‖tp.2.1.1‖ ^ 2) + ‖tp.2.1.2‖ ^ 2 ≤ ρ ^ 2 / 2 := tp.2.2.2.2
          refine ⟨?_, ?_, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg tp.2.1.1]
          · rw [norm_smul, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg tp.2.1.2]
          · rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, mul_pow, mul_pow]
            have htsq : (tp.1 : ℝ) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg (tp.1 : ℝ), sq_nonneg ρ]⟩
        continuous_toFun := continuous_induced_rng.mpr
          (((continuous_subtype_val.comp continuous_fst).smul
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
        map_zero_left := fun p => Subtype.ext (by simp [ι, diskIntoMorseBox, c0_disk])
        map_one_left := fun p => Subtype.ext (by simp) }⟩ }
  let ιA : C(stdDiskBdry k.1, morseBoxPunct k ρ) :=
    ⟨fun a => ⟨(ι ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1, hιA a⟩,
      Continuous.subtype_mk
        (continuous_subtype_val.comp (ι.continuous.comp (continuous_inclusion (stdDiskBdry_subset k.1)))) _⟩
  let hpos : ∀ p : morseBoxPunct k ρ, 0 < ‖p.1.1‖ := fun p => norm_pos_iff.mpr p.2.2
  let projA : C(morseBoxPunct k ρ, stdDiskBdry k.1) :=
    ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1, by
      simp only [stdDiskBdry, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (ne_of_gt (hpos p))⟩, by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun p : morseBoxPunct k ρ => p.1.1) :=
        continuous_fst.comp continuous_subtype_val
      exact (h1.norm.inv₀ fun p => ne_of_gt (hpos p)).smul h1⟩
  let eA : ContinuousMap.HomotopyEquiv (stdDiskBdry k.1) (morseBoxPunct k ρ) :=
    { toFun := ιA
      invFun := projA
      left_inv := ⟨{
        toFun := fun ta => ta.2
        continuous_toFun := continuous_snd
        map_zero_left := fun a => by
          apply Subtype.ext
          have ha1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
          change a.1 = ‖(ρ / 4) • a.1‖⁻¹ • ((ρ / 4) • a.1)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ha1, mul_one, smul_smul,
            inv_mul_cancel₀ (by positivity), one_smul]
        map_one_left := fun _ => rfl }⟩
      right_inv := ⟨{
        toFun := fun tp =>
          let t : ℝ := tp.1
          let p := tp.2
          let s : ℝ := (1 - t) * (ρ / 4) * ‖p.1.1‖⁻¹ + t
          have ht0 : 0 ≤ t := tp.1.2.1
          have ht1 : t ≤ 1 := tp.1.2.2
          have hp1 : 0 < ‖p.1.1‖ := hpos p
          have hs_pos : 0 < s := by
            by_cases ht : t = 0
            · dsimp only [s]; rw [ht, sub_zero, one_mul, add_zero]; positivity
            · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
              have hnn : 0 ≤ (1 - t) * (ρ / 4) * ‖p.1.1‖⁻¹ := by
                have : 0 ≤ 1 - t := by linarith
                positivity
              dsimp only [s]; linarith
          have hsnorm : ‖s • p.1.1‖ = (1 - t) * (ρ / 4) + t * ‖p.1.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
            dsimp only [s]
            rw [add_mul, mul_assoc ((1 - t) * (ρ / 4)), inv_mul_cancel₀ hp1.ne', mul_one]
          ⟨(s • p.1.1, t • p.1.2), ⟨⟨by
            rw [hsnorm]; have := p.2.1.1; nlinarith, by
            rw [norm_smul, Real.norm_of_nonneg ht0]; have := p.2.1.2.1; nlinarith [norm_nonneg p.1.2], by
            rw [hsnorm, norm_smul, Real.norm_of_nonneg ht0, mul_pow]
            have hbox3 := p.2.1.2.2
            have htsq : t ^ 2 ≤ 1 := by nlinarith
            have hge : t * ‖p.1.1‖ ≤ (1 - t) * (ρ / 4) + t * ‖p.1.1‖ := by nlinarith
            have hsq_ge : (t * ‖p.1.1‖) ^ 2 ≤ ((1 - t) * (ρ / 4) + t * ‖p.1.1‖) ^ 2 :=
              sq_le_sq' (by nlinarith) hge
            nlinarith [sq_nonneg ρ, sq_nonneg t]⟩, by
            intro h0
            have hn := congrArg norm h0
            rw [hsnorm, norm_zero] at hn
            by_cases ht : t = 0
            · rw [ht] at hn; linarith
            · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · have h1 : Continuous (fun tp : unitInterval × morseBoxPunct k ρ => tp.2.1.1) :=
              continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
            have ht : Continuous (fun tp : unitInterval × morseBoxPunct k ρ => (tp.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have hs : Continuous (fun tp : unitInterval × morseBoxPunct k ρ =>
                (1 - (tp.1 : ℝ)) * (ρ / 4) * ‖tp.2.1.1‖⁻¹ + (tp.1 : ℝ)) :=
              (((continuous_const.sub ht).mul continuous_const).mul
                (h1.norm.inv₀ fun tp => ne_of_gt (hpos tp.2))).add ht
            exact hs.smul h1
          · exact (continuous_subtype_val.comp continuous_fst).smul
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
        map_zero_left := fun p => by
          apply Subtype.ext; apply Prod.ext
          · change ((1 - (0 : ℝ)) * (ρ / 4) * ‖p.1.1‖⁻¹ + (0 : ℝ)) • p.1.1 =
              (ρ / 4) • (‖p.1.1‖⁻¹ • p.1.1)
            simp [smul_smul]
          · simp [ιA, ι, diskIntoMorseBox]
        map_one_left := fun p => by
          apply Subtype.ext; apply Prod.ext <;> simp }⟩ }
  exact isIso_relHMap_of_homotopyEquivs (stdDiskBdry_subset k.1) (morseBoxPunct_sub k ρ)
    ι hιA eA rfl eB rfl j

/-- Elementary short 5-lemma for `AddMonoidHom`s between short exact sequences of abelian groups. -/
private lemma bijective_of_shortFiveLemma
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    (i₁ : A₁ →+ B₁) (j₁ : B₁ →+ C₁) (i₂ : A₂ →+ B₂) (j₂ : B₂ →+ C₂)
    (hj₁_surj : Function.Surjective j₁)
    (hex₁ : ∀ b, j₁ b = 0 → ∃ a, i₁ a = b)
    (hi₂_inj : Function.Injective i₂)
    (hex₂ : ∀ b, j₂ b = 0 → ∃ a, i₂ a = b)
    (fA : A₁ →+ A₂) (fB : B₁ →+ B₂) (fC : C₁ →+ C₂)
    (hcomm₁ : ∀ a, fB (i₁ a) = i₂ (fA a))
    (hcomm₂ : ∀ b, j₂ (fB b) = fC (j₁ b))
    (hfA : Function.Bijective fA) (hfC : Function.Bijective fC) :
    Function.Bijective fB := by
  constructor
  · intro x y hxy
    have hsub : fB (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hjc : fC (j₁ (x - y)) = 0 := by rw [← hcomm₂, hsub, map_zero]
    have hj0 : j₁ (x - y) = 0 := hfC.1 (hjc.trans (map_zero fC).symm)
    obtain ⟨a, ha⟩ := hex₁ (x - y) hj0
    have hfa0 : i₂ (fA a) = 0 := by rw [← hcomm₁, ha, hsub]
    have ha0 : a = 0 := hfA.1 ((hi₂_inj (hfa0.trans (map_zero i₂).symm)).trans (map_zero fA).symm)
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro y
    obtain ⟨c, hc⟩ := hfC.2 (j₂ y)
    obtain ⟨b, hb⟩ := hj₁_surj c
    have hj_diff : j₂ (y - fB b) = 0 := by rw [map_sub, hcomm₂, hb, hc, sub_self]
    obtain ⟨a₂, ha₂⟩ := hex₂ (y - fB b) hj_diff
    obtain ⟨a₁, ha₁⟩ := hfA.2 a₂
    refine ⟨b + i₁ a₁, ?_⟩
    rw [map_add, hcomm₁, ha₁, ha₂, add_sub_cancel]

/-- Finite-rank `ℤ`-module surjection endomorphism implies injection (via `OrzechProperty ℤ`). -/
private lemma injective_of_surjective_finZ_equiv {α : Type*} [Fintype α]
    (f : (α → ℤ) →+ (α → ℤ)) (hsurj : Function.Surjective f) :
    Function.Injective f := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eAdd : (α → ℤ) ≃+ (Fin (Fintype.card α) → ℤ) :=
    { toFun := fun g i => g (e.symm i)
      invFun := fun h a => h (e a)
      left_inv := fun g => by ext a; simp
      right_inv := fun h => by ext i; simp
      map_add' := fun _ _ => rfl }
  let g : (Fin (Fintype.card α) → ℤ) →+ (Fin (Fintype.card α) → ℤ) :=
    (eAdd.toAddMonoidHom.comp f).comp eAdd.symm.toAddMonoidHom
  have hg_surj : Function.Surjective g :=
    (eAdd.surjective.comp hsurj).comp eAdd.symm.surjective
  have hg_inj : Function.Injective g :=
    OrzechProperty.injective_of_surjective_endomorphism g.toIntLinearMap hg_surj
  intro x y hxy
  have h1 : g (eAdd x) = g (eAdd y) := by
    change eAdd (f (eAdd.symm (eAdd x))) = eAdd (f (eAdd.symm (eAdd y)))
    rw [eAdd.symm_apply_apply, eAdd.symm_apply_apply, hxy]
  exact eAdd.injective (hg_inj h1)

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] in
/-- **SINGLE-LEVEL BASIS-MATCHING THEOREM (`singleLevel_handleBasis_bijective`)**:
On any downward self-trapping window `slabWindow S n R` (`Even (n + R)`), if all critical points of
`S.F_self` in `slabWindow S n R ∩ [a, b]` share a single critical value `v ∈ (k - 1/4, k + 1/4)`,
then pushing our canonical `handleGenClass` generators into `relHomology (X_a ⊆ X_b) k.1` is an
**ISOMORPHISM** from `(CritV → ℤ)` onto `relHomology (X_a ⊆ X_b) k.1`! -/
theorem singleLevel_handleBasis_bijective
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R)) (k : Fin 6)
    {v a b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4))
    (ha_lo : interiorStageLo k ≤ a) (ha : -(1 / 2 : ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11 / 2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v) :
    let CritV :=
      {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
        S.F_self (critPt S k q.1.1 q.2).1 = v}
    let X_a : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}
    let X_b : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
    have hab : a ≤ b := (hav.trans hvb).le
    let hsub : X_a ⊆ X_b := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
    let Φ : (CritV → ℤ) →+ relHomology hsub k.1 :=
      { toFun := fun f => ∑ q : CritV, f q •
          pushHandleGenToBand S k heven ha_lo hab q.1.1.1
            (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
            (by rw [q.2]; exact hvb.le)
        map_zero' := by simp
        map_add' := fun f₁ f₂ => by
          simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
    Function.Bijective Φ := by
  classical
  intro CritV X_a X_b hab hsub Φ
  have hk5 : k.1 ≤ 5 := by omega
  let eSplit := euc5SplitEquiv k.1 hk5
  -- Bijection between `CritV` and the set `Crit` of critical points in `slabWindow S n R ∩ [a, b]`:
  let Crit : Set (CappedInterior U) :=
    {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
      a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
  have hCrit_fin : Crit.Finite :=
    (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
  let toCrit : CritV → hCrit_fin.toFinset := fun q =>
    ⟨critPt S k q.1.1.1 q.1.2, hCrit_fin.mem_toFinset.mpr
      ⟨critPt_isCriticalPt S k q.1.1.1 q.1.2,
       slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
         (openSlab_subset_slabWindow_descRad S q.1.1.1 (critPt_mem_openSlab S k q.1.1.1 q.1.2)),
       by rw [q.2]; exact hav.le, by rw [q.2]; exact hvb.le⟩⟩
  have htoCrit_bij : Function.Bijective toCrit := by
    constructor
    · intro q₁ q₂ hEq
      have hpEq : critPt S k q₁.1.1.1 q₁.1.2 = critPt S k q₂.1.1.1 q₂.1.2 := congrArg Subtype.val hEq
      have hsig := critPt_injective S k hpEq
      apply Subtype.ext
      rcases q₁ with ⟨⟨⟨m₁, hm₁⟩, i₁⟩, h₁⟩
      rcases q₂ with ⟨⟨⟨m₂, hm₂⟩, i₂⟩, h₂⟩
      dsimp only at hsig
      have hm_eq : m₁ = m₂ := congrArg Sigma.fst hsig
      subst hm_eq
      have hi_eq : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hsig).2
      subst hi_eq; rfl
    · rintro ⟨p, hp⟩
      have hpm := hCrit_fin.mem_toFinset.mp hp
      have hpv : S.F_self p.1 = v := hsingle p hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2
      have hpidx : S.critIdx p = k := by
        have hself := S.self_indexed p hpm.1
        rw [hpv] at hself
        have hlt1 : (S.critIdx p).1 < k.1 + 1 := by
          exact_mod_cast (by linarith [hself.1, hv_band.2] : ((S.critIdx p).1 : ℝ) < (k.1 : ℝ) + 1)
        have hlt2 : k.1 < (S.critIdx p).1 + 1 := by
          exact_mod_cast (by linarith [hself.2, hv_band.1] : (k.1 : ℝ) < ((S.critIdx p).1 : ℝ) + 1)
        exact Fin.ext (by omega)
      obtain ⟨m, hm, i, hi_eq⟩ := exists_critPt_eq_of_mem_slabWindow S k n R hpm.1 hpidx hpm.2.1
      exact ⟨⟨⟨⟨m, hm⟩, i⟩, by rw [hi_eq]; exact hpv⟩, Subtype.ext hi_eq⟩
  have hcard_eq : Fintype.card CritV = hCrit_fin.toFinset.card := by
    rw [← Fintype.card_coe hCrit_fin.toFinset]
    exact Fintype.card_of_bijective htoCrit_bij
  -- Case 1: `CritV` is empty → `relHomology hsub k.1 = 0`!
  by_cases hne : Nonempty CritV
  · -- Case 2: `CritV` is nonempty!
    let p_fn : CritV → CappedInterior U := fun q => critPt S k q.1.1.1 q.1.2
    let cd_fn : (q : CritV) → CritChartData S k q.1.1.1 q.1.2 := fun q => critChartData S k q.1.1.1 q.1.2
    have hp_inj : Function.Injective p_fn := fun q₁ q₂ h => htoCrit_bij.1 (Subtype.ext h)
    -- Step 1: Choose pairwise disjoint open neighborhoods `V q` of `p_fn q` via `t2_separation`!
    have hV_ex : ∃ V : CritV → Set (CappedInterior U),
        (∀ q, IsOpen (V q) ∧ p_fn q ∈ V q) ∧ Pairwise (Disjoint on V) := by
      let eF := Fintype.equivFin CritV
      have hstep : ∀ pair : {ab : CritV × CritV // eF ab.1 < eF ab.2},
          ∃ (O₁ O₂ : Set (CappedInterior U)), IsOpen O₁ ∧ IsOpen O₂ ∧
            p_fn pair.1.1 ∈ O₁ ∧ p_fn pair.1.2 ∈ O₂ ∧ Disjoint O₁ O₂ := fun pair =>
        t2_separation fun h => (ne_of_lt pair.2) (congrArg eF (hp_inj h))
      choose O₁ O₂ hO₁ hO₂ hm₁ hm₂ hd using hstep
      let V : CritV → Set (CappedInterior U) := fun q =>
        (⋂ q' : {q' : CritV // eF q < eF q'}, O₁ ⟨(q, q'.1), q'.2⟩) ∩
        (⋂ q' : {q' : CritV // eF q' < eF q}, O₂ ⟨(q'.1, q), q'.2⟩)
      refine ⟨V, fun q => ⟨(isOpen_iInter_of_finite fun q' => hO₁ _).inter
          (isOpen_iInter_of_finite fun q' => hO₂ _),
          ⟨Set.mem_iInter.mpr fun q' => hm₁ _, Set.mem_iInter.mpr fun q' => hm₂ _⟩⟩,
        fun q₁ q₂ hne' => ?_⟩
      rcases lt_or_gt_of_ne (fun h => hne' (eF.injective h)) with hlt | hgt
      · exact (hd ⟨(q₁, q₂), hlt⟩).mono
          (Set.inter_subset_left.trans (Set.iInter_subset _ ⟨q₂, hlt⟩))
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨q₁, hlt⟩))
      · exact (hd ⟨(q₂, q₁), hgt⟩).symm.mono
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨q₂, hgt⟩))
          (Set.inter_subset_left.trans (Set.iInter_subset _ ⟨q₁, hgt⟩))
    obtain ⟨V, hV_props, hV_disj⟩ := hV_ex
    -- Step 2: Uniform radius `ρ > 0` with `2 * ρ < r_q`, `φ_q.symm '' closedBall 0 (2 * ρ) ⊆ V q`,
    -- `a < v - ρ ^ 2`, `v + ρ ^ 2 < b`!
    have hρ_q_ex : ∀ q : CritV, ∃ ρ_q > 0, ρ_q < (cd_fn q).r / 2 ∧
        (cd_fn q).φ.symm '' Metric.closedBall (0 : Euc 5) (2 * ρ_q) ⊆ V q := fun q => by
      have hO : IsOpen ((cd_fn q).φ.target ∩ (cd_fn q).φ.symm ⁻¹' V q) :=
        (cd_fn q).φ.continuousOn_symm.isOpen_inter_preimage (cd_fn q).φ.open_target (hV_props q).1
      have h0 : (0 : Euc 5) ∈ (cd_fn q).φ.target ∩ (cd_fn q).φ.symm ⁻¹' V q :=
        ⟨(cd_fn q).hφp ▸ (cd_fn q).φ.map_source (cd_fn q).hp_src, by
          rw [Set.mem_preimage, ← (cd_fn q).hφp, (cd_fn q).φ.left_inv (cd_fn q).hp_src]; exact (hV_props q).2⟩
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hO 0 h0
      refine ⟨min (δ₀ / 4) ((cd_fn q).r / 4), lt_min (by positivity) (by have := (cd_fn q).hr_pos; positivity),
        lt_of_le_of_lt (min_le_right _ _) (by have := (cd_fn q).hr_pos; linarith), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hlt : 2 * min (δ₀ / 4) ((cd_fn q).r / 4) < δ₀ := by linarith [min_le_left (δ₀ / 4) ((cd_fn q).r / 4)]
      exact (hball (Metric.closedBall_subset_ball hlt hz)).2
    choose ρ_q hρ_q_pos hρ_q_lt hρ_q_V using hρ_q_ex
    obtain ⟨q₀⟩ := hne
    let ρ_min : ℝ := Finset.univ.inf' ⟨q₀, Finset.mem_univ q₀⟩ ρ_q
    have hρmin_pos : 0 < ρ_min := (Finset.lt_inf'_iff _).mpr fun q _ => hρ_q_pos q
    let ρ : ℝ := min ρ_min (Real.sqrt (min (v - a) (b - v) / 2))
    have hρ_pos : 0 < ρ := lt_min hρmin_pos (Real.sqrt_pos.mpr (by
      have : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith); positivity))
    have hρ_le_q : ∀ q : CritV, ρ ≤ ρ_q q := fun q =>
      (min_le_left _ _).trans (Finset.inf'_le ρ_q (Finset.mem_univ q))
    have hρ_lt_r : ∀ q : CritV, 2 * ρ < (cd_fn q).r := fun q => by
      linarith [hρ_le_q q, hρ_q_lt q]
    have hρ_sq_lt_va : ρ ^ 2 < v - a := by
      have h1 : ρ ≤ Real.sqrt (min (v - a) (b - v) / 2) := min_le_right _ _
      have h2 : ρ ^ 2 ≤ min (v - a) (b - v) / 2 := by
        have hpos_m : 0 < min (v - a) (b - v) / 2 := by
          have : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith); positivity
        have h3 : ρ ^ 2 ≤ (Real.sqrt (min (v - a) (b - v) / 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt hpos_m.le] at h3
      have h3 : min (v - a) (b - v) ≤ v - a := min_le_left _ _
      linarith
    have hρ_sq_lt_bv : ρ ^ 2 < b - v := by
      have h1 : ρ ≤ Real.sqrt (min (v - a) (b - v) / 2) := min_le_right _ _
      have h2 : ρ ^ 2 ≤ min (v - a) (b - v) / 2 := by
        have hpos_m : 0 < min (v - a) (b - v) / 2 := by
          have : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith); positivity
        have h3 : ρ ^ 2 ≤ (Real.sqrt (min (v - a) (b - v) / 2)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt hpos_m.le] at h3
      have h3 : min (v - a) (b - v) ≤ b - v := min_le_right _ _
      linarith
    have hcb_tgt_q : ∀ q : CritV, Metric.closedBall (0 : Euc 5) (2 * ρ) ⊆ (cd_fn q).φ.target := fun q =>
      (Metric.closedBall_subset_closedBall (by linarith [hρ_lt_r q])).trans (cd_fn q).hcb_tgt
    have hcb_V_q : ∀ q : CritV, (cd_fn q).φ.symm '' Metric.closedBall (0 : Euc 5) (2 * ρ) ⊆ V q := fun q =>
      (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρ_le_q q]))).trans (hρ_q_V q)
    have hcb_slab_q : ∀ q : CritV, (cd_fn q).φ.symm '' Metric.closedBall (0 : Euc 5) (2 * ρ) ⊆ S.openSlab q.1.1.1 :=
      fun q => (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρ_lt_r q]))).trans (cd_fn q).hcb_slab
    -- Step 3: Intermediate sublevels `X_eps` (`v - ρ^2/8`) and `X_mid` (`v + ρ^2/2`)!
    let ε : ℝ := ρ ^ 2 / 8
    have hε_pos : 0 < ε := by positivity
    let X_eps : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε}
    let X_mid : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v + ρ ^ 2 / 2}
    have hXa_eps : X_a ⊆ X_eps := fun _ hw => ⟨hw.1, by dsimp only [ε]; linarith [hw.2, hρ_sq_lt_va]⟩
    have hXeps_mid : X_eps ⊆ X_mid := fun _ hw => ⟨hw.1, by have h := hw.2; dsimp only [ε] at h; linarith [sq_nonneg ρ]⟩
    have hXmid_b : X_mid ⊆ X_b := fun _ hw => ⟨hw.1, by linarith [hw.2, hρ_sq_lt_bv, sq_nonneg ρ]⟩
    have hZ_lo : ∀ j, IsZero (relHomology hXa_eps j) :=
      (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha
        (by dsimp only [ε]; linarith [hρ_sq_lt_va]) (by dsimp only [ε]; linarith [hvb, hb, sq_nonneg ρ])
        (fun w hwin hlo' hhi' hc => by
          have hv' := hsingle w hc hwin hlo' (by dsimp only [ε] at hhi'; linarith [hvb, sq_nonneg ρ])
          dsimp only [ε] at hhi'; linarith [sq_pos_of_pos hρ_pos])).2
    have hZ_hi : ∀ j, IsZero (relHomology hXmid_b j) :=
      (exists_wallTrapped_regular_sublevel_deformationRetract S heven
        (by linarith [ha, hav, sq_nonneg ρ]) (by linarith [hρ_sq_lt_bv, sq_nonneg ρ]) hb
        (fun w hwin hlo' hhi' hc => by
          have hv' := hsingle w hc hwin (by linarith [hlo', hav, sq_nonneg ρ]) hhi'
          linarith [sq_pos_of_pos hρ_pos])).2
    have hiso_lo : IsIso (relHomologyMap hsub (hXeps_mid.trans hXmid_b) hXa_eps Subset.rfl k.1) :=
      isIso_relHomologyMap_of_isZero_lower hXa_eps (hXeps_mid.trans hXmid_b) hZ_lo k.1
    have hiso_hi : IsIso (relHomologyMap hXeps_mid (hXeps_mid.trans hXmid_b) Subset.rfl hXmid_b k.1) :=
      isIso_relHomologyMap_of_isZero_upper hXeps_mid hXmid_b hZ_hi k.1
    let eLo : relHomology hsub k.1 ≅ relHomology (hXeps_mid.trans hXmid_b) k.1 := @asIso _ _ _ _ _ hiso_lo
    let eHi : relHomology hXeps_mid k.1 ≅ relHomology (hXeps_mid.trans hXmid_b) k.1 := @asIso _ _ _ _ _ hiso_hi
    let eStep : relHomology hsub k.1 ≅ relHomology hXeps_mid k.1 := eLo.trans eHi.symm
    -- Check `eStep.hom` sends each `pushHandleGenToBand q` to the pushed `localDescClass q` in `H_k(X_mid, X_eps)`!
    have hStep_gen : ∀ q : CritV,
        eStep.hom (pushHandleGenToBand S k heven ha_lo hab q.1.1.1
          (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
          (by rw [q.2]; exact hvb.le)) =
        relHomologyMap
          (show {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
              S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2} ⊆
            {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
              S.F_self w ≤ S.F_self (p_fn q).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
              S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2}) =>
            ⟨hw.1, by linarith [hw.2, sq_nonneg (cd_fn q).r]⟩)
          hXeps_mid
          (fun _ hw => ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1
            (Finset.mem_Icc.mp q.1.1.2).2 (by exact hw.1), by
            have h1 : ε < (cd_fn q).r ^ 2 := by
              have hlt := hρ_lt_r q; dsimp only [ε]; nlinarith [hρ_pos]
            have h2 := hw.2; rw [q.2] at h2; linarith⟩)
          (fun _ hw => ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1
            (Finset.mem_Icc.mp q.1.1.2).2 (by exact hw.1), by
            have h2 := hw.2; rw [q.2] at h2; linarith [sq_nonneg ρ]⟩)
          k.1 (localDescClass S k q.1.1.1 q.1.2) := by
      intro q
      apply (AddCommGrpCat.mono_iff_injective eHi.hom).mp inferInstance
      have hL : eHi.hom (eStep.hom (pushHandleGenToBand S k heven ha_lo hab q.1.1.1
          (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
          (by rw [q.2]; exact hvb.le))) =
          eLo.hom (pushHandleGenToBand S k heven ha_lo hab q.1.1.1
            (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
            (by rw [q.2]; exact hvb.le)) :=
        ConcreteCategory.congr_hom (show eStep.hom ≫ eHi.hom = eLo.hom by
          dsimp only [eStep]; rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]) _
      rw [hL]
      dsimp only [eLo, eHi, asIso_hom, pushHandleGenToBand]
      let hLoc := (show {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2}) =>
        ⟨hw.1, by linarith [hw.2, sq_nonneg (cd_fn q).r]⟩)
      let hGen := (show {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ interiorStageLo k} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ interiorStageLo k}) =>
        ⟨hw.1, by linarith [hw.2, (cd_fn q).hr_lo, sq_nonneg (cd_fn q).r]⟩)
      have hGen_a : {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ interiorStageLo k} ⊆ X_a := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 hw.1,
         hw.2.trans ha_lo⟩
      have hGen_b : {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1} ⊆ X_b := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 hw.1,
         by have h := hw.2; rw [q.2] at h; exact h.trans hvb.le⟩
      have hLoc_eps : {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2} ⊆ X_eps := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 hw.1, by
          have h1 : ε < (cd_fn q).r ^ 2 := by have hlt := hρ_lt_r q; dsimp only [ε]; nlinarith [hρ_pos]
          have h2 := hw.2; rw [q.2] at h2; linarith⟩
      have hLoc_mid : {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1} ⊆ X_mid := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 hw.1, by
          have h2 := hw.2; rw [q.2] at h2; linarith [sq_nonneg ρ]⟩
      have hGen_loc : {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ interiorStageLo k} ⊆
          {w : CappedCylinder U | w ∈ slabWindow S q.1.1.1 (descRad q.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q).1 - (cd_fn q).r ^ 2} := fun _ hw =>
        ⟨hw.1, by linarith [hw.2, (cd_fn q).hr_lo]⟩
      have hLHS := relHomologyMap_comp_apply hGen hsub (hXeps_mid.trans hXmid_b)
        hGen_a hGen_b hXa_eps Subset.rfl k.1 (handleGenClass S k q.1.1.1 q.1.2)
      have hRHS := relHomologyMap_comp_apply hLoc hXeps_mid (hXeps_mid.trans hXmid_b)
        hLoc_eps hLoc_mid Subset.rfl hXmid_b k.1 (localDescClass S k q.1.1.1 q.1.2)
      have hMid : relHomologyMap hLoc (hXeps_mid.trans hXmid_b) hLoc_eps (hLoc_mid.trans hXmid_b) k.1
          (localDescClass S k q.1.1.1 q.1.2) =
          relHomologyMap hGen (hXeps_mid.trans hXmid_b) (hGen_a.trans hXa_eps) hGen_b k.1
            (handleGenClass S k q.1.1.1 q.1.2) := by
        rw [← handleGenClass_maps_to_localDescClass S k q.1.1.1 q.1.2]
        exact relHomologyMap_comp_apply hGen hLoc (hXeps_mid.trans hXmid_b)
          hGen_loc Subset.rfl hLoc_eps (hLoc_mid.trans hXmid_b) k.1 (handleGenClass S k q.1.1.1 q.1.2)
      exact hLHS.trans (hMid.symm.trans hRHS.symm)
    -- Step 4: For each `q : CritV`, define compact ascending disk `A_q ⊆ U_q ⊆ X_mid` and projection `Ψ_q : H_k(X_mid, X_eps) →+ ℤ`!
    let A_q : CritV → Set (CappedCylinder U) := fun q =>
      Subtype.val '' ((cd_fn q).φ.symm '' {z : Euc 5 | (eSplit z).1 = 0 ∧ ‖(eSplit z).2‖ ^ 2 ≤ ρ ^ 2 / 2})
    let U_q : CritV → Set (CappedCylinder U) := fun q =>
      Subtype.val '' ((cd_fn q).φ.symm '' {z : Euc 5 | eSplit z ∈ morseBox k ρ})
    have hAq_sub_cb : ∀ q : CritV,
        {z : Euc 5 | (eSplit z).1 = 0 ∧ ‖(eSplit z).2‖ ^ 2 ≤ ρ ^ 2 / 2} ⊆ Metric.closedBall (0 : Euc 5) (2 * ρ) := by
      intro q z ⟨h1, h2⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [euc5SplitEquiv_norm_sq hk5, h1, norm_zero, zero_pow two_ne_zero, zero_add]
        nlinarith [sq_nonneg ρ]
      nlinarith [norm_nonneg z, hρ_pos]
    have hUq_sub_cb : ∀ q : CritV,
        {z : Euc 5 | eSplit z ∈ morseBox k ρ} ⊆ Metric.closedBall (0 : Euc 5) (2 * ρ) := by
      intro q z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [euc5SplitEquiv_norm_sq hk5]
        have hx1 : ‖(eSplit z).1‖ ^ 2 < (ρ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (eSplit z).1, hρ_pos]) hz.1
        have hy1 : ‖(eSplit z).2‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (eSplit z).2, hρ_pos]) hz.2.1
        nlinarith [sq_nonneg ρ]
      nlinarith [norm_nonneg z, hρ_pos]
    have hAq_sub_Uq : ∀ q : CritV, A_q q ⊆ U_q q := by
      rintro q _ ⟨w, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨(cd_fn q).φ.symm z, ⟨z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
      · rw [h1, norm_zero]; positivity
      · have hsq : ‖(eSplit z).2‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_pos_of_pos hρ_pos]
        nlinarith [norm_nonneg (eSplit z).2, hρ_pos]
      · rw [h1, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add]; exact h2
    have hUq_sub_Xmid : ∀ q : CritV, U_q q ⊆ X_mid := by
      rintro q _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      have hcb := hUq_sub_cb q hz
      refine ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1
          (Finset.mem_Icc.mp q.1.1.2).2
          (openSlab_subset_slabWindow_descRad S q.1.1.1 (hcb_slab_q q ⟨z, hcb, rfl⟩)), ?_⟩
      rw [(cd_fn q).hquad z (hcb_tgt_q q hcb), euc5SplitEquiv_morseQuad hk5, q.2]
      linarith [hz.2.2]
    have hAq_F_ge : ∀ q : CritV, ∀ w ∈ A_q q, v ≤ S.F_self w := by
      rintro q _ ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
      have hcb := hAq_sub_cb q ⟨h1, h2⟩
      rw [(cd_fn q).hquad z (hcb_tgt_q q hcb), euc5SplitEquiv_morseQuad hk5, h1, norm_zero,
        zero_pow two_ne_zero, q.2]
      linarith [sq_nonneg ‖(eSplit z).2‖]
    have hXeps_sub_compl : ∀ q : CritV, X_eps ⊆ X_mid \ A_q q := fun q w hw =>
      ⟨hXeps_mid hw, fun hA => by linarith [hw.2, hAq_F_ge q w hA, hε_pos]⟩
    have hAq_cpt : ∀ q : CritV, IsCompact (A_q q) := fun q => by
      have hcl : IsClosed {z : Euc 5 | (eSplit z).1 = 0 ∧ ‖(eSplit z).2‖ ^ 2 ≤ ρ ^ 2 / 2} :=
        (isClosed_eq (continuous_fst.comp eSplit.continuous) continuous_const).inter
          (isClosed_le ((continuous_norm.comp (continuous_snd.comp eSplit.continuous)).pow 2) continuous_const)
      have hcpt : IsCompact {z : Euc 5 | (eSplit z).1 = 0 ∧ ‖(eSplit z).2‖ ^ 2 ≤ ρ ^ 2 / 2} :=
        (isCompact_closedBall (0 : Euc 5) (2 * ρ)).of_isClosed_subset hcl (hAq_sub_cb q)
      exact (hcpt.image_of_continuousOn
        ((cd_fn q).φ.continuousOn_symm.mono ((hAq_sub_cb q).trans (hcb_tgt_q q)))).image continuous_subtype_val
    have hUq_open_Xmid : ∀ q : CritV, IsOpen ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' U_q q) := by
      intro q
      let O_z : Set (Euc 5) := {z : Euc 5 | ‖(eSplit z).1‖ < ρ / 2 ∧ ‖(eSplit z).2‖ < ρ}
      have hOz_open : IsOpen O_z :=
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp eSplit.continuous)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp eSplit.continuous)) continuous_const)
      have hOz_sub : O_z ⊆ Metric.closedBall (0 : Euc 5) (2 * ρ) := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [euc5SplitEquiv_norm_sq hk5]
          have hx1 : ‖(eSplit z).1‖ ^ 2 < (ρ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (eSplit z).1, hρ_pos]) hz.1
          have hy1 : ‖(eSplit z).2‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (eSplit z).2, hρ_pos]) hz.2
          nlinarith [sq_nonneg ρ]
        nlinarith [norm_nonneg z, hρ_pos]
      have hImg_open : IsOpen (Subtype.val '' ((cd_fn q).φ.symm '' O_z) : Set (CappedCylinder U)) := by
        have h1 : IsOpen ((cd_fn q).φ.symm '' O_z) := by
          have hEq : (cd_fn q).φ.symm '' O_z = (cd_fn q).φ.source ∩ (cd_fn q).φ ⁻¹' O_z := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩
              have ht := hcb_tgt_q q (hOz_sub hz)
              exact ⟨(cd_fn q).φ.map_target ht, by rwa [Set.mem_preimage, (cd_fn q).φ.right_inv ht]⟩
            · rintro ⟨hw_src, hw_pre⟩
              exact ⟨(cd_fn q).φ w, hw_pre, (cd_fn q).φ.left_inv hw_src⟩
          rw [hEq]
          exact (cd_fn q).φ.continuousOn.isOpen_inter_preimage (cd_fn q).φ.open_source hOz_open
        exact (isOpen_cappedInterior U).isOpenEmbedding_subtypeVal.isOpenMap _ h1
      have hPre_eq : (Subtype.val : X_mid → CappedCylinder U) ⁻¹' U_q q =
          (Subtype.val : X_mid → CappedCylinder U) ⁻¹' (Subtype.val '' ((cd_fn q).φ.symm '' O_z)) := by
        ext ⟨w, hw⟩; simp only [Set.mem_preimage]; constructor
        · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨(cd_fn q).φ.symm z, ⟨z, ⟨hz.1, hz.2.1⟩, rfl⟩, rfl⟩
        · rintro ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          have hcb := hOz_sub hz
          have hF : S.F_self ((cd_fn q).φ.symm z).1 = v + (-(‖(eSplit z).1‖ ^ 2) + ‖(eSplit z).2‖ ^ 2) := by
            rw [(cd_fn q).hquad z (hcb_tgt_q q hcb), euc5SplitEquiv_morseQuad hk5, q.2]; ring
          have hle : -(‖(eSplit z).1‖ ^ 2) + ‖(eSplit z).2‖ ^ 2 ≤ ρ ^ 2 / 2 := by
            have := hw.2; rw [← hEq, hF] at this; linarith
          exact ⟨(cd_fn q).φ.symm z, ⟨z, ⟨hz.1, hz.2, hle⟩, rfl⟩, hEq⟩
      rw [hPre_eq]
      exact hImg_open.preimage continuous_subtype_val
    -- Build the excision iso, chart pair-homeo iso, and coordinate projection `Ψ_q`!
    let eBox : relHomology (stdDiskBdry_subset k.1) k.1 ≅ relHomology (morseBoxPunct_sub k ρ) k.1 :=
      @asIso _ _ _ _ _ (isIso_diskIntoMorseBox k hρ_pos k.1)
    let eChart : (q : CritV) → morseBox k ρ ≃ₜ U_q q := fun q =>
      { toFun := fun x => ⟨((cd_fn q).φ.symm (eSplit.symm x.1)).1,
          (cd_fn q).φ.symm (eSplit.symm x.1), ⟨eSplit.symm x.1, by
            show eSplit (eSplit.symm x.1) ∈ morseBox k ρ; rw [eSplit.apply_symm_apply]; exact x.2, rfl⟩, rfl⟩
        invFun := fun w =>
          let wInt : CappedInterior U := ⟨w.1, by rcases w.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
          ⟨eSplit ((cd_fn q).φ wInt), by
            rcases w.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
            have h1 : wInt = (cd_fn q).φ.symm z := Subtype.ext hEq.symm
            rw [h1, (cd_fn q).φ.right_inv (hcb_tgt_q q (hUq_sub_cb q hz))]; exact hz⟩
        left_inv := fun x => Subtype.ext (by
          have hz : eSplit.symm x.1 ∈ Metric.closedBall (0 : Euc 5) (2 * ρ) :=
            hUq_sub_cb q (by show eSplit (eSplit.symm x.1) ∈ morseBox k ρ; rw [eSplit.apply_symm_apply]; exact x.2)
          change eSplit ((cd_fn q).φ ((cd_fn q).φ.symm (eSplit.symm x.1))) = x.1
          rw [(cd_fn q).φ.right_inv (hcb_tgt_q q hz), eSplit.apply_symm_apply])
        right_inv := fun w => Subtype.ext (by
          rcases w.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          have h1 : (⟨w.1, by rw [← hEq]; exact ((cd_fn q).φ.symm z).2⟩ : CappedInterior U) = (cd_fn q).φ.symm z :=
            Subtype.ext hEq.symm
          change ((cd_fn q).φ.symm (eSplit.symm (eSplit ((cd_fn q).φ ⟨w.1, _⟩)))).1 = w.1
          rw [h1, (cd_fn q).φ.right_inv (hcb_tgt_q q (hUq_sub_cb q hz)), eSplit.symm_apply_apply, hEq])
        continuous_toFun := continuous_induced_rng.mpr (show Continuous (fun x : morseBox k ρ =>
            ((cd_fn q).φ.symm (eSplit.symm x.1)).1) from
          continuous_subtype_val.comp
            (((cd_fn q).φ.continuousOn_symm.mono (hcb_tgt_q q)).comp_continuous
              (eSplit.symm.continuous.comp continuous_subtype_val)
              (fun x => hUq_sub_cb q (by show eSplit (eSplit.symm x.1) ∈ morseBox k ρ; rw [eSplit.apply_symm_apply]; exact x.2))))
        continuous_invFun := by
          let toInt : U_q q → CappedInterior U := fun w =>
            ⟨w.1, by rcases w.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
          have htoInt : Continuous toInt :=
            continuous_induced_rng.mpr (show Continuous (fun w : U_q q => w.1) from continuous_subtype_val)
          exact continuous_induced_rng.mpr (eSplit.continuous.comp
            ((cd_fn q).φ.continuousOn.comp_continuous htoInt fun w => by
              rcases w.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
              have h1 : toInt w = (cd_fn q).φ.symm z := Subtype.ext hEq.symm
              change toInt w ∈ (cd_fn q).φ.source
              rw [h1]; exact (cd_fn q).φ.map_target (hcb_tgt_q q (hUq_sub_cb q hz)))) }
    have heChart_punct : ∀ (q : CritV) (x : morseBox k ρ),
        x.1 ∈ morseBoxPunct k ρ ↔ (eChart q x).1 ∈ U_q q \ A_q q := fun q x => by
      have hz_cb : eSplit.symm x.1 ∈ Metric.closedBall (0 : Euc 5) (2 * ρ) :=
        hUq_sub_cb q (by show eSplit (eSplit.symm x.1) ∈ morseBox k ρ; rw [eSplit.apply_symm_apply]; exact x.2)
      constructor
      · intro hx
        refine ⟨(eChart q x).2, ?_⟩
        rintro ⟨_, ⟨z', ⟨h1', h2'⟩, rfl⟩, hEq⟩
        have hzz : z' = eSplit.symm x.1 := (cd_fn q).φ.symm.injOn
          (hcb_tgt_q q (hAq_sub_cb q ⟨h1', h2'⟩)) (hcb_tgt_q q hz_cb) (Subtype.ext hEq)
        rw [hzz, eSplit.apply_symm_apply] at h1'
        exact hx.2 h1'
      · rintro ⟨_, hnotA⟩
        refine ⟨x.2, fun h0 => hnotA ?_⟩
        refine ⟨(cd_fn q).φ.symm (eSplit.symm x.1), ⟨eSplit.symm x.1, ⟨?_, ?_⟩, rfl⟩, rfl⟩
        · rw [eSplit.apply_symm_apply]; exact h0
        · rw [eSplit.apply_symm_apply]
          have h3 := x.2.2.2; rw [h0, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add] at h3
          exact h3
    let eHomeo : (q : CritV) → relHomology (morseBoxPunct_sub k ρ) k.1 ≅
        relHomology (Set.sdiff_subset : U_q q \ A_q q ⊆ U_q q) k.1 := fun q =>
      relHomologyIso_of_pairHomeo (morseBoxPunct_sub k ρ) Set.sdiff_subset (eChart q) (heChart_punct q) k.1
    have hExc_iso : ∀ q : CritV,
        IsIso (relHomologyMap (Set.sdiff_subset : U_q q \ A_q q ⊆ U_q q)
          (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
          (Set.sdiff_subset_sdiff_left (hUq_sub_Xmid q)) (hUq_sub_Xmid q) k.1) := fun q => by
      let Zq : Set (CappedCylinder U) := X_mid \ U_q q
      have hZA : Zq ⊆ X_mid \ A_q q := fun w ⟨hwM, hnotU⟩ => ⟨hwM, fun hA => hnotU (hAq_sub_Uq q hA)⟩
      have hZ_cl : IsClosed ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' Zq) := by
        have hEq : (Subtype.val : X_mid → CappedCylinder U) ⁻¹' Zq =
            ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' U_q q)ᶜ := by
          ext ⟨w, hw⟩; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
        rw [hEq]; exact (hUq_open_Xmid q).isClosed_compl
      have hA_open : IsOpen ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' (X_mid \ A_q q)) := by
        have hEq : (Subtype.val : X_mid → CappedCylinder U) ⁻¹' (X_mid \ A_q q) =
            ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' A_q q)ᶜ := by
          ext ⟨w, hw⟩; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
        rw [hEq]; exact ((hAq_cpt q).isClosed.preimage continuous_subtype_val).isOpen_compl
      have hclos : closure ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' Zq) ⊆
          interior ((Subtype.val : X_mid → CappedCylinder U) ⁻¹' (X_mid \ A_q q)) := by
        rw [hZ_cl.closure_eq, hA_open.interior_eq]
        exact fun w hw => hZA hw
      have hraw := isIso_relHomologyMap_excision hZA (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) hclos k.1
      have hEqB : X_mid \ Zq = U_q q := by
        ext w; simp only [Zq, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun ⟨hM, h⟩ => h hM, fun hU => ⟨hUq_sub_Xmid q hU, fun _ => hU⟩⟩
      have hEqA : (X_mid \ A_q q) \ Zq = U_q q \ A_q q := by
        ext w; simp only [Zq, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun ⟨⟨hM, hnotA⟩, h⟩ => ⟨h hM, hnotA⟩, fun ⟨hU, hnotA⟩ => ⟨⟨hUq_sub_Xmid q hU, hnotA⟩, fun _ => hU⟩⟩
      have haux : ∀ {A₁ B₁ A₂ B₂ : Set (CappedCylinder U)} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (hAsub₁ : A₁ ⊆ X_mid \ A_q q) (hBsub₁ : B₁ ⊆ X_mid)
          (hAsub₂ : A₂ ⊆ X_mid \ A_q q) (hBsub₂ : B₂ ⊆ X_mid),
          IsIso (relHomologyMap h₁ (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) hAsub₁ hBsub₁ k.1) →
          IsIso (relHomologyMap h₂ (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) hAsub₂ hBsub₂ k.1) := by
        intro A₁ B₁ A₂ B₂ hA hB h₁ h₂ _ _ _ _ hI; subst hA; subst hB; exact hI
      exact haux hEqA hEqB _ _ _ _ _ _ hraw
    let eExc : (q : CritV) → relHomology (Set.sdiff_subset : U_q q \ A_q q ⊆ U_q q) k.1 ≅
        relHomology (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) k.1 := fun q => @asIso _ _ _ _ _ (hExc_iso q)
    let Ψ_q : (q : CritV) → relHomology hXeps_mid k.1 ⟶ ZAb := fun q =>
      relHomologyMap hXeps_mid (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
        (hXeps_sub_compl q) Subset.rfl k.1 ≫
      (eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom
    let Ψ : relHomology hXeps_mid k.1 →+ (CritV → ℤ) :=
      { toFun := fun z q => Ψ_q q z
        map_zero' := by ext q; exact map_zero (Ψ_q q).hom
        map_add' := fun z₁ z₂ => by ext q; exact map_add (Ψ_q q).hom z₁ z₂ }
    -- Step 5: Compute `Ψ_q (eStep.hom (pushHandleGenToBand q')) = if q = q' then 1 else 0`!
    have hKron : ∀ q q' : CritV,
        Ψ_q q (eStep.hom (pushHandleGenToBand S k heven ha_lo hab q'.1.1.1
          (Finset.mem_Icc.mp q'.1.1.2).1 (Finset.mem_Icc.mp q'.1.1.2).2 q'.1.2
          (by rw [q'.2]; exact hvb.le))) = if q = q' then 1 else 0 := by
      intro q q'
      rw [hStep_gen q']
      -- Rewrite the composed map `localDescDisk q' → (X_mid, X_mid \ A_q q)` directly via `relHMap_comp_relHomologyMap`:
      let f_q' : C(stdDisk k.1, X_mid) :=
        ⟨fun x => ⟨(localDescDisk S k q'.1.1.1 q'.1.2 x).1,
            ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q'.1.1.2).1
              (Finset.mem_Icc.mp q'.1.1.2).2 (localDescDisk S k q'.1.1.1 q'.1.2 x).2.1,
             by have h2 := (localDescDisk S k q'.1.1.1 q'.1.2 x).2.2; have hqv := q'.2; linarith [sq_nonneg ρ]⟩⟩,
          continuous_induced_rng.mpr (show Continuous (fun x : stdDisk k.1 => (localDescDisk S k q'.1.1.1 q'.1.2 x).1) from
            continuous_subtype_val.comp (localDescDisk S k q'.1.1.1 q'.1.2).continuous)⟩
      have hf_q'_bdry : ∀ a : stdDiskBdry k.1, (f_q' ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1 ∈ X_mid \ A_q q := fun a =>
        hXeps_sub_compl q ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q'.1.1.2).1
            (Finset.mem_Icc.mp q'.1.1.2).2 (localDescDisk_bdry S k q'.1.1.1 q'.1.2 a).1, by
          change S.F_self (localDescDisk S k q'.1.1.1 q'.1.2 ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1 ≤ v - ε
          have h1 : ε < (critChartData S k q'.1.1.1 q'.1.2).r ^ 2 := by
            have hlt := hρ_lt_r q'; dsimp only [ε, cd_fn] at hlt ⊢; nlinarith [hρ_pos]
          have h2 := (localDescDisk_bdry S k q'.1.1.1 q'.1.2 a).2; have hqv := q'.2; linarith⟩
      have hLoc_q' : {w : CappedCylinder U | w ∈ slabWindow S q'.1.1.1 (descRad q'.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q').1 - (cd_fn q').r ^ 2} ⊆
        {w : CappedCylinder U | w ∈ slabWindow S q'.1.1.1 (descRad q'.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q').1} := fun _ hw =>
        ⟨hw.1, by linarith [hw.2, sq_nonneg (cd_fn q').r]⟩
      have hLoc_eps_q' : {w : CappedCylinder U | w ∈ slabWindow S q'.1.1.1 (descRad q'.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q').1 - (cd_fn q').r ^ 2} ⊆ X_eps := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q'.1.1.2).1
          (Finset.mem_Icc.mp q'.1.1.2).2 hw.1, by
          have h1 : ε < (cd_fn q').r ^ 2 := by
            have hlt := hρ_lt_r q'; dsimp only [ε]; nlinarith [hρ_pos]
          have h2 := hw.2; rw [q'.2] at h2; linarith⟩
      have hLoc_mid_q' : {w : CappedCylinder U | w ∈ slabWindow S q'.1.1.1 (descRad q'.1.1.1) ∧
          S.F_self w ≤ S.F_self (p_fn q').1} ⊆ X_mid := fun _ hw =>
        ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q'.1.1.2).1
          (Finset.mem_Icc.mp q'.1.1.2).2 hw.1, by
          have h2 := hw.2; rw [q'.2] at h2; linarith [sq_nonneg ρ]⟩
      have hpush_f :
          relHomologyMap hXeps_mid (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) (hXeps_sub_compl q) Subset.rfl k.1
            (relHomologyMap hLoc_q' hXeps_mid hLoc_eps_q' hLoc_mid_q' k.1 (localDescClass S k q'.1.1.1 q'.1.2)) =
          relHMap (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) f_q' hf_q'_bdry k.1
            ((diskPairHomologyIsoZ k.1).inv (1 : ℤ)) := by
        have hcomp := relHMap_comp_relHomologyMap (stdDiskBdry_subset k.1) hLoc_q'
          (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
          (hLoc_eps_q'.trans (hXeps_sub_compl q)) hLoc_mid_q'
          (localDescDisk S k q'.1.1.1 q'.1.2) (localDescDisk_bdry S k q'.1.1.1 q'.1.2) k.1
        exact (relHomologyMap_comp_apply hLoc_q' hXeps_mid (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
            hLoc_eps_q' hLoc_mid_q' (hXeps_sub_compl q) Subset.rfl k.1
            (localDescClass S k q'.1.1.1 q'.1.2)).trans
          (ConcreteCategory.congr_hom hcomp ((diskPairHomologyIsoZ k.1).inv (1 : ℤ)))
      change ((eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom)
          (relHomologyMap hXeps_mid (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) (hXeps_sub_compl q) Subset.rfl k.1
            (relHomologyMap hLoc_q' hXeps_mid hLoc_eps_q' hLoc_mid_q' k.1 (localDescClass S k q'.1.1.1 q'.1.2))) = _
      rw [hpush_f]
      by_cases hqq' : q = q'
      · subst hqq'
        rw [ite_eq_left rfl]
        -- Linear radius homotopy `s(t) = (1 - t) * r_q + t * (ρ / 4)` connects `f_q'` to `eExc ∘ eHomeo ∘ eBox`!
        let g_q : C(stdDisk k.1, X_mid) :=
          ⟨fun x => ⟨((cd_fn q).φ.symm (eSplit.symm ((ρ / 4) • x.1, 0))).1,
            hUq_sub_Xmid q (eChart q (diskIntoMorseBox k hρ_pos x)).2⟩,
            continuous_induced_rng.mpr (show Continuous (fun x : stdDisk k.1 =>
                ((cd_fn q).φ.symm (eSplit.symm ((ρ / 4) • x.1, 0))).1) from
              (continuous_subtype_val : Continuous (Subtype.val : U_q q → CappedCylinder U)).comp
                ((eChart q).continuous.comp (diskIntoMorseBox k hρ_pos).continuous))⟩
        have hg_q_bdry : ∀ a : stdDiskBdry k.1, (g_q ⟨a.1, stdDiskBdry_subset k.1 a.2⟩).1 ∈ X_mid \ A_q q := fun a =>
          Set.sdiff_subset_sdiff_left (hUq_sub_Xmid q)
            ((heChart_punct q _).mp (diskIntoMorseBox_bdry k hρ_pos a))
        have hhom_eq : relHMap (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) f_q' hf_q'_bdry k.1 =
            relHMap (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) g_q hg_q_bdry k.1 := by
          let sc : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (cd_fn q).r + (t : ℝ) * (ρ / 4)
          have hsc_pos : ∀ t : unitInterval, 0 < sc t := fun t => by
            dsimp only [sc]; by_cases ht : (t : ℝ) = 0
            · rw [ht]; linarith [(cd_fn q).hr_pos]
            · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
              have hnn : 0 ≤ (1 - (t : ℝ)) * (cd_fn q).r := mul_nonneg (sub_nonneg.mpr t.2.2) (cd_fn q).hr_pos.le
              nlinarith [hρ_pos]
          have hsc_le : ∀ t : unitInterval, sc t ≤ (cd_fn q).r := fun t => by
            dsimp only [sc]; have hlt := hρ_lt_r q; nlinarith [t.2.1, t.2.2]
          let zH : unitInterval × stdDisk k.1 → Euc 5 := fun tx => eSplit.symm (sc tx.1 • tx.2.1, 0)
          have hzH_cb : ∀ tx, zH tx ∈ Metric.closedBall (0 : Euc 5) (2 * (cd_fn q).r) := fun tx => by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hx1 : ‖tx.2.1‖ ≤ 1 := by simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using tx.2.2
            have hsq : ‖zH tx‖ ^ 2 ≤ (cd_fn q).r ^ 2 := by
              dsimp only [zH]; rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
              simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hsc_pos tx.1), norm_zero,
                zero_pow two_ne_zero, add_zero, mul_pow]
              have h1 : sc tx.1 ^ 2 ≤ (cd_fn q).r ^ 2 := sq_le_sq' (by linarith [hsc_pos tx.1, (cd_fn q).hr_pos]) (hsc_le tx.1)
              have h2 : ‖tx.2.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg tx.2.1]
              nlinarith [sq_nonneg (sc tx.1)]
            have hle : ‖zH tx‖ ≤ (cd_fn q).r := by nlinarith [norm_nonneg (zH tx), (cd_fn q).hr_pos]
            linarith [(cd_fn q).hr_pos]
          have hzH_cont : Continuous zH :=
            eSplit.symm.continuous.comp
              (((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
                (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)
          let H : C(unitInterval × stdDisk k.1, X_mid) :=
            ⟨fun tx => ⟨((cd_fn q).φ.symm (zH tx)).1,
              ⟨slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
                (openSlab_subset_slabWindow_descRad S q.1.1.1 ((cd_fn q).hcb_slab ⟨zH tx, hzH_cb tx, rfl⟩)), by
                rw [(cd_fn q).hquad (zH tx) ((cd_fn q).hcb_tgt (hzH_cb tx)), euc5SplitEquiv_morseQuad hk5]
                dsimp only [zH]; rw [eSplit.apply_symm_apply, q.2]
                simp only [norm_zero, zero_pow two_ne_zero, zero_sub]
                nlinarith [sq_nonneg ‖sc tx.1 • tx.2.1‖, sq_nonneg ρ]⟩⟩,
              continuous_induced_rng.mpr (show Continuous (fun tx : unitInterval × stdDisk k.1 =>
                  ((cd_fn q).φ.symm (zH tx)).1) from
                continuous_subtype_val.comp
                  (((cd_fn q).φ.continuousOn_symm.mono (cd_fn q).hcb_tgt).comp_continuous hzH_cont hzH_cb))⟩
          refine relHMap_eq_of_pairHomotopy (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
            hf_q'_bdry hg_q_bdry H ?_ ?_ ?_ k.1
          · intro x; apply Subtype.ext
            change ((cd_fn q).φ.symm (eSplit.symm (((1 - (0 : ℝ)) * (cd_fn q).r + (0 : ℝ) * (ρ / 4)) • x.1, 0))).1 = _
            simp [f_q', localDescDisk, cd_fn, eSplit]
          · intro x; apply Subtype.ext
            change ((cd_fn q).φ.symm (eSplit.symm (((1 - (1 : ℝ)) * (cd_fn q).r + (1 : ℝ) * (ρ / 4)) • x.1, 0))).1 = _
            simp [g_q, cd_fn, eSplit]
          · intro t a
            refine ⟨(H (t, ⟨a.1, stdDiskBdry_subset k.1 a.2⟩)).2, fun hA => ?_⟩
            have hge := hAq_F_ge q _ hA
            have hlt : S.F_self (H (t, ⟨a.1, stdDiskBdry_subset k.1 a.2⟩)).1 < v := by
              change S.F_self ((cd_fn q).φ.symm (zH (t, ⟨a.1, stdDiskBdry_subset k.1 a.2⟩))).1 < v
              rw [(cd_fn q).hquad _ ((cd_fn q).hcb_tgt (hzH_cb _)), euc5SplitEquiv_morseQuad hk5]
              dsimp only [zH]; rw [eSplit.apply_symm_apply, q.2]
              have ha1 : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
              simp only [norm_smul, Real.norm_of_nonneg (hsc_pos t).le, ha1, mul_one, norm_zero,
                zero_pow two_ne_zero, zero_sub]
              linarith [sq_pos_of_pos (hsc_pos t)]
            linarith
        -- And `relHMap g_q` IS literally `eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom`!
        have hg_fac : relHMap (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) g_q hg_q_bdry k.1 =
            eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom := by
          have hMid : (eHomeo q).hom ≫ (eExc q).hom =
              relHMap (morseBoxPunct_sub k ρ) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
                ⟨fun x => ⟨(eChart q x).1, hUq_sub_Xmid q (eChart q x).2⟩,
                  continuous_induced_rng.mpr (show Continuous (fun x : morseBox k ρ => (eChart q x).1) from
                    continuous_subtype_val.comp (eChart q).continuous)⟩
                (fun a => Set.sdiff_subset_sdiff_left (hUq_sub_Xmid q) ((heChart_punct q _).mp a.2)) k.1 :=
            relHMap_comp_relHomologyMap (morseBoxPunct_sub k ρ)
              (Set.sdiff_subset : U_q q \ A_q q ⊆ U_q q)
              (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
              (Set.sdiff_subset_sdiff_left (hUq_sub_Xmid q)) (hUq_sub_Xmid q)
              ⟨eChart q, (eChart q).continuous⟩ (fun a => (heChart_punct q _).mp a.2) k.1
          rw [hMid]
          have hFull := relHMap_comp (stdDiskBdry_subset k.1) (morseBoxPunct_sub k ρ)
            (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid)
            (diskIntoMorseBox k hρ_pos) (diskIntoMorseBox_bdry k hρ_pos)
            ⟨fun x => ⟨(eChart q x).1, hUq_sub_Xmid q (eChart q x).2⟩,
              continuous_induced_rng.mpr (show Continuous (fun x : morseBox k ρ => (eChart q x).1) from
                continuous_subtype_val.comp (eChart q).continuous)⟩
            (fun a => Set.sdiff_subset_sdiff_left (hUq_sub_Xmid q) ((heChart_punct q _).mp a.2)) k.1
          exact hFull
        rw [hhom_eq, hg_fac]
        have hstep1 : ((eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom)
            ((eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom) ((diskPairHomologyIsoZ k.1).inv (1 : ℤ))) =
            (((diskPairHomologyIsoZ k.1).inv ≫
              (eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom)) ≫
              ((eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom)) (1 : ℤ) := rfl
        have hcancel : ((diskPairHomologyIsoZ k.1).inv ≫
            (eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom)) ≫
            ((eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom) = 𝟙 ZAb := by
          let eD : relHomology (stdDiskBdry_subset k.1) k.1 ≅ ZAb := diskPairHomologyIsoZ k.1
          change (eD.inv ≫ (eBox.hom ≫ (eHomeo q).hom ≫ (eExc q).hom)) ≫
            ((eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ eD.hom) = 𝟙 ZAb
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
        exact hstep1.trans (ConcreteCategory.congr_hom hcancel (1 : ℤ))
      · rw [ite_eq_right hqq']
        -- For `q ≠ q'`, `f_q'` maps ALL of `stdDisk k.1` into `X_mid \ A_q q`, so it factors through `0`!
        have hf_all : ∀ x : stdDisk k.1, (f_q' x).1 ∈ X_mid \ A_q q := fun x => by
          refine ⟨(f_q' x).2, fun hA => ?_⟩
          by_cases hx0 : x.1 = 0
          · -- `x = 0`: `f_q'(0) = p_fn q' ∈ V q'`, disjoint from `V q ⊇ A_q q`!
            have hf0 : (f_q' x).1 = (p_fn q').1 := by
              change ((cd_fn q').φ.symm (eSplit.symm ((cd_fn q').r • x.1, 0))).1 = (p_fn q').1
              rw [hx0, smul_zero, show (eSplit.symm (0, 0) : Euc 5) = 0 from map_zero eSplit.symm,
                ← (cd_fn q').hφp, (cd_fn q').φ.left_inv (cd_fn q').hp_src]
            rcases hA with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
            have hu_eq : (cd_fn q).φ.symm z = p_fn q' := Subtype.ext (hEq.trans hf0)
            have hu_Vq : (cd_fn q).φ.symm z ∈ V q := hcb_V_q q ⟨z, hAq_sub_cb q hz, rfl⟩
            rw [hu_eq] at hu_Vq
            exact Set.disjoint_left.mp (hV_disj hqq') hu_Vq (hV_props q').2
          · -- `x ≠ 0`: `S.F_self(f_q' x) = v - r_{q'}^2 ‖x‖^2 < v ≤ S.F_self` on `A_q q`!
            have hge := hAq_F_ge q _ hA
            have hlt : S.F_self (f_q' x).1 < v := by
              let z : Euc 5 := eSplit.symm ((cd_fn q').r • x.1, 0)
              have hz_cb : z ∈ Metric.closedBall (0 : Euc 5) (2 * (cd_fn q').r) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hx1 : ‖x.1‖ ≤ 1 := by simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using x.2
                have hx1_sq : ‖x.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x.1]
                have hsq : ‖z‖ ^ 2 ≤ (cd_fn q').r ^ 2 := by
                  dsimp only [z]; rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
                  simp only [norm_smul, Real.norm_of_nonneg (cd_fn q').hr_pos.le, norm_zero,
                    zero_pow two_ne_zero, add_zero, mul_pow]
                  nlinarith [sq_nonneg (cd_fn q').r]
                nlinarith [norm_nonneg z, (cd_fn q').hr_pos]
              change S.F_self ((cd_fn q').φ.symm z).1 < v
              rw [(cd_fn q').hquad z ((cd_fn q').hcb_tgt hz_cb), euc5SplitEquiv_morseQuad hk5]
              dsimp only [z]; rw [eSplit.apply_symm_apply, q'.2]
              simp only [norm_zero, zero_pow two_ne_zero, zero_sub, norm_smul,
                Real.norm_of_nonneg (cd_fn q').hr_pos.le]
              have hxpos : 0 < (cd_fn q').r * ‖x.1‖ := mul_pos (cd_fn q').hr_pos (norm_pos_iff.mpr hx0)
              linarith [sq_pos_of_pos hxpos]
            linarith
        let f_self : C(stdDisk k.1, (X_mid \ A_q q : Set (CappedCylinder U))) :=
          ⟨fun x => ⟨(f_q' x).1, hf_all x⟩,
            continuous_induced_rng.mpr (show Continuous (fun x : stdDisk k.1 => (f_q' x).1) from
              continuous_subtype_val.comp f_q'.continuous)⟩
        have hfac0 : relHMap (stdDiskBdry_subset k.1) (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) f_q' hf_q'_bdry k.1 =
            relHMap (stdDiskBdry_subset k.1) (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q)
              f_self (fun a => hf_all ⟨a.1, stdDiskBdry_subset k.1 a.2⟩) k.1 ≫
            relHomologyMap (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q)
              (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) Subset.rfl Set.sdiff_subset k.1 := by
          rw [relHMap_comp_relHomologyMap]; congr 1
        rw [hfac0]
        have hZself : IsZero (relHomology (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q) k.1) :=
          isZero_relHomology_self _ k.1
        have hzero : relHMap (stdDiskBdry_subset k.1) (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q)
            f_self (fun a => hf_all ⟨a.1, stdDiskBdry_subset k.1 a.2⟩) k.1 ((diskPairHomologyIsoZ k.1).inv (1 : ℤ)) = 0 :=
          eq_zero_of_isZero hZself _
        let φ_rest : relHomology (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) k.1 ⟶ ZAb :=
          (eExc q).inv ≫ (eHomeo q).inv ≫ eBox.inv ≫ (diskPairHomologyIsoZ k.1).hom
        let φ_inc : relHomology (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q) k.1 ⟶
            relHomology (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) k.1 :=
          relHomologyMap (Subset.rfl : X_mid \ A_q q ⊆ X_mid \ A_q q)
            (Set.sdiff_subset : X_mid \ A_q q ⊆ X_mid) Subset.rfl Set.sdiff_subset k.1
        exact (congrArg (fun u => φ_rest (φ_inc u)) hzero).trans
          ((congrArg φ_rest (map_zero φ_inc.hom)).trans (map_zero φ_rest.hom))
    -- Step 6: Deduce `Ψ (eStep.hom (Φ f)) = f`, then apply `OrzechProperty` via `exists_wallTrapped_singleLevel_handle_attachment_and_excision`!
    let Ψ_full : relHomology hsub k.1 →+ (CritV → ℤ) := Ψ.comp eStep.hom.hom
    have hleft_inv : ∀ f : CritV → ℤ, Ψ_full (Φ f) = f := fun f => by
      ext q
      dsimp only [Ψ_full, Φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [map_sum, map_sum, Finset.sum_apply]
      have hterm : ∀ q' : CritV, (Ψ (eStep.hom (f q' • pushHandleGenToBand S k heven ha_lo hab q'.1.1.1
          (Finset.mem_Icc.mp q'.1.1.2).1 (Finset.mem_Icc.mp q'.1.1.2).2 q'.1.2
          (by rw [q'.2]; exact hvb.le)))) q = if q = q' then f q' else 0 := fun q' => by
        rw [map_zsmul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
        change f q' * Ψ_q q (eStep.hom (pushHandleGenToBand S k heven ha_lo hab q'.1.1.1
          (Finset.mem_Icc.mp q'.1.1.2).1 (Finset.mem_Icc.mp q'.1.1.2).2 q'.1.2
          (by rw [q'.2]; exact hvb.le))) = _
        rw [hKron q q']
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ q f, ite_eq_left (Finset.mem_univ q)]
    have hΨ_surj : Function.Surjective Ψ_full := fun f => ⟨Φ f, hleft_inv f⟩
    -- Free rank isomorphism `relHomology hsub k.1 ≃+ (CritV → ℤ)` from `exists_wallTrapped_singleLevel_handle_attachment_and_excision`:
    have hres := exists_wallTrapped_singleLevel_handle_attachment_and_excision S heven k
      hv_band ha hav hvb hb hsingle
    let eFree : relHomology hsub k.1 ≅ AddCommGrpCat.of (Fin hCrit_fin.toFinset.card → ℤ) := hres.2.2.some
    let eFin : (Fin hCrit_fin.toFinset.card → ℤ) ≃+ (CritV → ℤ) :=
      let eqv := (Fintype.equivFinOfCardEq hcard_eq)
      { toFun := fun g q => g (eqv q)
        invFun := fun f i => f (eqv.symm i)
        left_inv := fun g => by ext i; simp
        right_inv := fun f => by ext q; simp
        map_add' := fun _ _ => rfl }
    let eIso : relHomology hsub k.1 ≃+ (CritV → ℤ) := eFree.addCommGroupIsoToAddEquiv.trans eFin
    have hΨ_inj : Function.Injective Ψ_full := by
      let endMap : (CritV → ℤ) →+ (CritV → ℤ) := Ψ_full.comp eIso.symm.toAddMonoidHom
      have hend_surj : Function.Surjective endMap := hΨ_surj.comp eIso.symm.surjective
      have hend_inj : Function.Injective endMap := injective_of_surjective_finZ_equiv endMap hend_surj
      intro x y hxy
      have h1 : endMap (eIso x) = endMap (eIso y) := by
        change Ψ_full (eIso.symm (eIso x)) = Ψ_full (eIso.symm (eIso y))
        rw [eIso.symm_apply_apply, eIso.symm_apply_apply, hxy]
      exact eIso.injective (hend_inj h1)
    exact ⟨fun f₁ f₂ h => by rw [← hleft_inv f₁, ← hleft_inv f₂, h],
      fun y => ⟨Ψ_full y, hΨ_inj (hleft_inv (Ψ_full y))⟩⟩
  · -- Empty `CritV`: no critical points in `[a, b]` → `relHomology hsub k.1` is zero!
    have hno_crit : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
        a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p :=
      fun p hwin hlo' hhi' hc => by
        obtain ⟨q, _⟩ := htoCrit_bij.2 ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, hwin, hlo', hhi'⟩⟩
        exact hne ⟨q⟩
    have hZ : IsZero (relHomology hsub k.1) :=
      (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha hab hb hno_crit).2 k.1
    refine ⟨fun f₁ f₂ _ => ?_, fun y => ⟨0, by rw [map_zero]; exact (eq_zero_of_isZero hZ y).symm⟩⟩
    ext q; exact False.elim (hne ⟨q⟩)

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] in
/-- **MULTI-LEVEL BAND BASIS BIJECTIVITY (`band_handleBasis_bijective`)**:
Inducts on the number `M` of distinct critical values in `slabWindow S n R ∩ [a, b]` using
`singleLevel_handleBasis_bijective` and `bijective_of_shortFiveLemma`! -/
theorem band_handleBasis_bijective
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R)) (k : Fin 6) :
    ∀ (M : ℕ) {a b : ℝ} (ha_lo : interiorStageLo k ≤ a), -(1 / 2 : ℝ) < a → ∀ (hab : a ≤ b), b < 11 / 2 →
      (∀ p : CappedInterior U,
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
        a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
        a < S.F_self p.1 ∧ S.F_self p.1 < b ∧
        S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4)) →
      let Crit : Set (CappedInterior U) :=
        {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
          a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
      have hCrit_fin : Crit.Finite :=
        (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
      ((hCrit_fin.toFinset.image (fun p => S.F_self p.1)).card ≤ M) →
      let CritB :=
        {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
          a ≤ S.F_self (critPt S k q.1.1 q.2).1 ∧ S.F_self (critPt S k q.1.1 q.2).1 ≤ b}
      let X_a : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}
      let X_b : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
      let hsub : X_a ⊆ X_b := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
      let Φ : (CritB → ℤ) →+ relHomology hsub k.1 :=
        { toFun := fun f => ∑ q : CritB, f q •
            pushHandleGenToBand S k heven ha_lo hab q.1.1.1
              (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2
          map_zero' := by simp
          map_add' := fun f₁ f₂ => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
      Function.Bijective Φ := by
  classical
  intro M
  induction M with
  | zero =>
    intro a b ha_lo ha hab hb hcrit_band Crit hCrit_fin hcard CritB X_a X_b hsub Φ
    have hImg_empty : hCrit_fin.toFinset.image (fun p => S.F_self p.1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hFin_empty : hCrit_fin.toFinset = ∅ := Finset.image_eq_empty.mp hImg_empty
    have hno_crit : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
        a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p :=
      fun p h1 h2 h3 hc => by
        have hm : p ∈ hCrit_fin.toFinset := hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3⟩
        rw [hFin_empty] at hm; exact Finset.notMem_empty p hm
    have hZ : IsZero (relHomology hsub k.1) :=
      (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha hab hb hno_crit).2 k.1
    have hEmpty : IsEmpty CritB := ⟨fun q =>
      hno_crit (critPt S k q.1.1.1 q.1.2)
        (slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
          (openSlab_subset_slabWindow_descRad S q.1.1.1 (critPt_mem_openSlab S k q.1.1.1 q.1.2)))
        q.2.1 q.2.2 (critPt_isCriticalPt S k q.1.1.1 q.1.2)⟩
    refine ⟨fun f₁ f₂ _ => by ext q; exact hEmpty.elim q,
      fun y => ⟨0, by rw [map_zero]; exact (eq_zero_of_isZero hZ y).symm⟩⟩
  | succ m ih =>
    intro a b ha_lo ha hab hb hcrit_band Crit hCrit_fin hcard CritB X_a X_b hsub Φ
    let vals : Finset ℝ := hCrit_fin.toFinset.image (fun p => S.F_self p.1)
    by_cases hle_m : vals.card ≤ m
    · exact ih ha_lo ha hab hb hcrit_band hle_m
    · have hcard_le : vals.card ≤ m + 1 := hcard
      have hcard_eq : vals.card = m + 1 := by omega
      have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by omega)
      let v_max : ℝ := vals.max' hvals_ne
      have hv_mem : v_max ∈ vals := Finset.max'_mem vals hvals_ne
      obtain ⟨p_max, hp_max_mem, hp_max_val⟩ := Finset.mem_image.mp hv_mem
      have hp_max_crit := hCrit_fin.mem_toFinset.mp hp_max_mem
      have hv_props := hcrit_band p_max hp_max_crit.1 hp_max_crit.2.1 hp_max_crit.2.2.1 hp_max_crit.2.2.2
      rw [hp_max_val] at hv_props
      let rest : Finset ℝ := vals.erase v_max
      by_cases hrest_empty : rest = ∅
      · -- Single critical value `v_max`: apply `singleLevel_handleBasis_bijective`!
        have hsingle : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v_max := fun p hc h1 h2 h3 => by
          have hm : S.F_self p.1 ∈ vals := Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3⟩, rfl⟩
          by_contra hne
          have hmr : S.F_self p.1 ∈ rest := Finset.mem_erase.mpr ⟨hne, hm⟩
          rw [hrest_empty] at hmr; exact Finset.notMem_empty _ hmr
        have hbij_s := singleLevel_handleBasis_bijective S heven k hv_props.2.2 ha_lo ha hv_props.1 hv_props.2.1 hb hsingle
        let CritV :=
          {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
            S.F_self (critPt S k q.1.1 q.2).1 = v_max}
        let eqv : CritB ≃ CritV :=
          { toFun := fun q => ⟨q.1, hsingle (critPt S k q.1.1.1 q.1.2) (critPt_isCriticalPt S k q.1.1.1 q.1.2)
              (slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
                (openSlab_subset_slabWindow_descRad S q.1.1.1 (critPt_mem_openSlab S k q.1.1.1 q.1.2)))
              q.2.1 q.2.2⟩
            invFun := fun q => ⟨q.1, by rw [q.2]; exact hv_props.1.le, by rw [q.2]; exact hv_props.2.1.le⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : (CritB → ℤ) ≃+ (CritV → ℤ) :=
          { toFun := fun f q => f (eqv.symm q)
            invFun := fun g q => g (eqv q)
            left_inv := fun f => by ext q; simp
            right_inv := fun g => by ext q; simp
            map_add' := fun _ _ => rfl }
        have hEq : (Φ : (CritB → ℤ) → relHomology hsub k.1) =
            (fun g : CritV → ℤ => ∑ q : CritV, g q •
              pushHandleGenToBand S k heven ha_lo hab q.1.1.1
                (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
                (by rw [q.2]; exact hv_props.2.1.le)) ∘ eFun := by
          ext f
          dsimp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, eFun]
          exact Fintype.sum_equiv eqv _ _ fun q => rfl
        rw [hEq]
        exact hbij_s.comp eFun.bijective
      · -- Split at `c = (v_prev + v_max) / 2` and apply `bijective_of_shortFiveLemma`!
        have hrest_ne : rest.Nonempty := Finset.nonempty_iff_ne_empty.mpr hrest_empty
        let v_prev : ℝ := rest.max' hrest_ne
        have hv_prev_mem : v_prev ∈ rest := Finset.max'_mem rest hrest_ne
        have hv_prev_lt : v_prev < v_max := lt_of_le_of_ne
          (Finset.le_max' vals v_prev (Finset.mem_of_mem_erase hv_prev_mem))
          (Finset.ne_of_mem_erase hv_prev_mem)
        obtain ⟨p_prev, hp_prev_mem, hp_prev_val⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv_prev_mem)
        have hp_prev_crit := hCrit_fin.mem_toFinset.mp hp_prev_mem
        have hv_prev_gt_a : a < v_prev := by
          have := (hcrit_band p_prev hp_prev_crit.1 hp_prev_crit.2.1 hp_prev_crit.2.2.1 hp_prev_crit.2.2.2).1
          linarith
        let c : ℝ := (v_prev + v_max) / 2
        have hac : a < c := by dsimp only [c]; linarith
        have hcv : c < v_max := by dsimp only [c]; linarith
        have hcb : c < b := lt_trans hcv hv_props.2.1
        have hband_lo : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            a ≤ S.F_self p.1 → S.F_self p.1 ≤ c →
            a < S.F_self p.1 ∧ S.F_self p.1 < c ∧
            S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun p hc h1 h2 h3 => by
          have hp_all := hcrit_band p hc h1 h2 (h3.trans hcb.le)
          have hmem_v : S.F_self p.1 ∈ vals :=
            Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3.trans hcb.le⟩, rfl⟩
          have hne_max : S.F_self p.1 ≠ v_max := by linarith
          have hle_prev : S.F_self p.1 ≤ v_prev :=
            Finset.le_max' rest _ (Finset.mem_erase.mpr ⟨hne_max, hmem_v⟩)
          exact ⟨hp_all.1, by dsimp only [c]; linarith, hp_all.2.2⟩
        let Crit_lo : Set (CappedInterior U) :=
          {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
            a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ c}
        have hCrit_lo_fin : Crit_lo.Finite :=
          (S.crit_in_sublevel_finite (n + R)).subset fun p hp => ⟨hp.1, hp.2.1.2⟩
        have hvals_lo_card : (hCrit_lo_fin.toFinset.image (fun p => S.F_self p.1)).card ≤ m := by
          have hsub_r : hCrit_lo_fin.toFinset.image (fun p => S.F_self p.1) ⊆ rest := by
            intro y hy
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
            have hpc := hCrit_lo_fin.mem_toFinset.mp hp
            exact Finset.mem_erase.mpr ⟨by linarith [hpc.2.2.2],
              Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.trans hcb.le⟩, rfl⟩⟩
          have h1 := Finset.card_le_card hsub_r
          have h2 : rest.card = m := by rw [Finset.card_erase_of_mem hv_mem, hcard_eq]; omega
          omega
        have hsingle_hi : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            c ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v_max := fun p hc h1 h2 h3 => by
          have hmem_v : S.F_self p.1 ∈ vals :=
            Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, hac.le.trans h2, h3⟩, rfl⟩
          by_contra hne
          have hle_prev : S.F_self p.1 ≤ v_prev :=
            Finset.le_max' rest _ (Finset.mem_erase.mpr ⟨hne, hmem_v⟩)
          dsimp only [c] at h2; linarith
        have hLo_bij := ih ha_lo ha hac.le (hcb.trans hb) hband_lo hvals_lo_card
        have hHi_bij := singleLevel_handleBasis_bijective S heven k hv_props.2.2
          (ha_lo.trans hac.le) (ha.trans hac) hcv hv_props.2.1 hb hsingle_hi
        -- Short exact sequence of the triple `X_a ⊆ X_c ⊆ X_b`!
        let X_c : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ c}
        have hAc : X_a ⊆ X_c := fun _ hw => ⟨hw.1, hw.2.trans hac.le⟩
        have hCb : X_c ⊆ X_b := fun _ hw => ⟨hw.1, hw.2.trans hcb.le⟩
        have hZ_hi_other := (exists_wallTrapped_singleLevel_handle_attachment_and_excision S heven k
          hv_props.2.2 (ha.trans hac) hcv hv_props.2.1 hb hsingle_hi).2.1
        let i₂ : relHomology hAc k.1 →+ relHomology hsub k.1 :=
          (relHomologyMap hAc hsub Subset.rfl hCb k.1).hom
        let j₂ : relHomology hsub k.1 →+ relHomology hCb k.1 :=
          (relHomologyMap hsub hCb hAc Subset.rfl k.1).hom
        have hi₂_inj : Function.Injective i₂ := fun x₁ x₂ hEq => by
          have hsub0 : relHomologyMap hAc hsub Subset.rfl hCb k.1 (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
          obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (triple_exact₁ hAc hCb (k.1 + 1) k.1 rfl) (x₁ - x₂) hsub0
          rw [eq_zero_of_isZero (hZ_hi_other (k.1 + 1) (by omega)) y, map_zero] at hy
          exact sub_eq_zero.mp hy.symm
        have hji₂ : ∀ x, j₂ (i₂ x) = 0 := fun x => by
          have h0 : relHomologyMap hAc hsub Subset.rfl hCb k.1 ≫ relHomologyMap hsub hCb hAc Subset.rfl k.1 = 0 := by
            unfold relHomologyMap
            rw [← HomologicalComplex.homologyMap_comp, tripleShortComplex_zero hAc hCb,
              HomologicalComplex.homologyMap_zero]
          exact ConcreteCategory.congr_hom h0 x
        have hex₂ : ∀ y, j₂ y = 0 → ∃ x, i₂ x = y := fun y hy =>
          (ShortComplex.ab_exact_iff _).mp (triple_exact₂ hAc hCb k.1) y hy
        -- Partition `CritB` into `CritLo` (`≤ c`) and `CritHi` (`= v_max`)!
        let CritLo :=
          {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
            a ≤ S.F_self (critPt S k q.1.1 q.2).1 ∧ S.F_self (critPt S k q.1.1 q.2).1 ≤ c}
        let CritHi :=
          {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
            S.F_self (critPt S k q.1.1 q.2).1 = v_max}
        let i₁ : (CritLo → ℤ) →+ (CritB → ℤ) :=
          { toFun := fun f q => if h : S.F_self (critPt S k q.1.1.1 q.1.2).1 ≤ c then f ⟨q.1, q.2.1, h⟩ else 0
            map_zero' := by ext q; simp
            map_add' := fun f₁ f₂ => by ext q; by_cases h : S.F_self (critPt S k q.1.1.1 q.1.2).1 ≤ c <;> simp [h] }
        let j₁ : (CritB → ℤ) →+ (CritHi → ℤ) :=
          { toFun := fun f q => f ⟨q.1, by rw [q.2]; exact hv_props.1.le, by rw [q.2]; exact hv_props.2.1.le⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        let Φ_lo : (CritLo → ℤ) →+ relHomology hAc k.1 :=
          { toFun := fun f => ∑ q : CritLo, f q •
              pushHandleGenToBand S k heven ha_lo hac.le q.1.1.1
                (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2
            map_zero' := by simp
            map_add' := fun f₁ f₂ => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
        let Φ_hi : (CritHi → ℤ) →+ relHomology hCb k.1 :=
          { toFun := fun f => ∑ q : CritHi, f q •
              pushHandleGenToBand S k heven (ha_lo.trans hac.le) hcb.le q.1.1.1
                (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
                (by rw [q.2]; exact hv_props.2.1.le)
            map_zero' := by simp
            map_add' := fun f₁ f₂ => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
        -- Apply short 5-lemma!
        refine bijective_of_shortFiveLemma i₁ j₁ i₂ j₂ ?_ ?_ hi₂_inj hex₂
          Φ_lo Φ Φ_hi ?_ ?_ hLo_bij hHi_bij
        · intro g
          refine ⟨fun q => if h : S.F_self (critPt S k q.1.1.1 q.1.2).1 = v_max then g ⟨q.1, h⟩ else 0, ?_⟩
          ext q; simp [j₁, q.2]
        · intro f hf
          refine ⟨fun q => f ⟨q.1, q.2.1, q.2.2.trans hcb.le⟩, ?_⟩
          ext q
          by_cases hle : S.F_self (critPt S k q.1.1.1 q.1.2).1 ≤ c
          · simp [i₁, hle]
          · simp only [i₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_right hle]
            have hge : c ≤ S.F_self (critPt S k q.1.1.1 q.1.2).1 := le_of_not_ge hle
            have hvq : S.F_self (critPt S k q.1.1.1 q.1.2).1 = v_max :=
              hsingle_hi (critPt S k q.1.1.1 q.1.2) (critPt_isCriticalPt S k q.1.1.1 q.1.2)
                (slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
                  (openSlab_subset_slabWindow_descRad S q.1.1.1 (critPt_mem_openSlab S k q.1.1.1 q.1.2)))
                hge q.2.2
            have h0 := congrFun hf ⟨q.1, hvq⟩
            simpa [j₁] using h0.symm
        · -- Commutation `Φ (i₁ f) = i₂ (Φ_lo f)`!
          intro f
          dsimp only [Φ, Φ_lo, i₁, i₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [map_sum]
          have hterm_lo : ∀ q : CritLo,
              relHomologyMap hAc hsub Subset.rfl hCb k.1
                (f q • pushHandleGenToBand S k heven ha_lo hac.le q.1.1.1
                  (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2) =
              f q • pushHandleGenToBand S k heven ha_lo hab q.1.1.1
                (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 (q.2.2.trans hcb.le) := fun q => by
            rw [map_zsmul]; congr 1
            unfold pushHandleGenToBand
            exact relHomologyMap_comp_apply _ _ _ _ _ _ _ k.1 _
          simp_rw [hterm_lo]
          refine (Finset.sum_bij_ne_zero (fun (q : CritLo) _ _ => (⟨q.1, q.2.1, q.2.2.trans hcb.le⟩ : CritB))
            (fun _ _ _ => Finset.mem_univ _)
            (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : CritB → _) h))
            (fun q _ hne => by
              by_cases hle : S.F_self (critPt S k q.1.1.1 q.1.2).1 ≤ c
              · exact ⟨⟨q.1, q.2.1, hle⟩, Finset.mem_univ _, by
                  intro h0; apply hne; rw [dite_eq_left hle]; exact h0, Subtype.ext rfl⟩
              · exfalso; apply hne; rw [dite_eq_right hle, zero_zsmul])
            (fun q _ _ => by dsimp only; rw [dite_eq_left q.2.2])).symm
        · -- Commutation `j₂ (Φ f) = Φ_hi (j₁ f)`!
          intro f
          dsimp only [Φ, Φ_hi, j₁, j₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [map_sum]
          have hterm_hi : ∀ q : CritB,
              relHomologyMap hsub hCb hAc Subset.rfl k.1
                (f q • pushHandleGenToBand S k heven ha_lo hab q.1.1.1
                  (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2) =
              if h : S.F_self (critPt S k q.1.1.1 q.1.2).1 = v_max then
                f q • pushHandleGenToBand S k heven (ha_lo.trans hac.le) hcb.le q.1.1.1
                  (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2
                  (by rw [h]; exact hv_props.2.1.le)
              else 0 := fun q => by
            rw [map_zsmul]
            by_cases h : S.F_self (critPt S k q.1.1.1 q.1.2).1 = v_max
            · rw [dite_eq_left h]; congr 1
              unfold pushHandleGenToBand
              exact relHomologyMap_comp_apply _ _ _ _ _ _ _ k.1 _
            · rw [dite_eq_right h]
              have hle_c : S.F_self (critPt S k q.1.1.1 q.1.2).1 ≤ c := by
                by_contra hgt; push Not at hgt
                exact h (hsingle_hi (critPt S k q.1.1.1 q.1.2) (critPt_isCriticalPt S k q.1.1.1 q.1.2)
                  (slabWindow_descRad_subset S heven (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2
                    (openSlab_subset_slabWindow_descRad S q.1.1.1 (critPt_mem_openSlab S k q.1.1.1 q.1.2)))
                  hgt.le q.2.2)
              have hfac : pushHandleGenToBand S k heven ha_lo hab q.1.1.1
                  (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2 =
                  i₂ (pushHandleGenToBand S k heven ha_lo hac.le q.1.1.1
                    (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 hle_c) := by
                dsimp only [i₂]; unfold pushHandleGenToBand
                exact (relHomologyMap_comp_apply _ _ _ _ _ _ _ k.1 _).symm
              rw [hfac]
              have h0 : j₂ (i₂ (pushHandleGenToBand S k heven ha_lo hac.le q.1.1.1
                (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 hle_c)) = 0 := hji₂ _
              change f q • j₂ (i₂ _) = 0
              rw [h0, smul_zero]
          simp_rw [hterm_hi]
          refine (Finset.sum_bij_ne_zero
            (fun (q : CritHi) _ _ => (⟨q.1, by rw [q.2]; exact hv_props.1.le, by rw [q.2]; exact hv_props.2.1.le⟩ : CritB))
            (fun _ _ _ => Finset.mem_univ _)
            (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : CritB → _) h))
            (fun q _ hne => by
              by_cases h : S.F_self (critPt S k q.1.1.1 q.1.2).1 = v_max
              · exact ⟨⟨q.1, h⟩, Finset.mem_univ _, by
                  intro h0; apply hne; rw [dite_eq_left h]; exact h0, Subtype.ext rfl⟩
              · exfalso; exact hne (dite_eq_right h))
            (fun q _ _ => by dsimp only; rw [dite_eq_left q.2])).symm

private def relHomologyIsoOfEq {W : Type} [TopologicalSpace W]
    {A₁ B₁ A₂ B₂ : Set W} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (j : ℕ) :
    relHomology h₁ j ≅ relHomology h₂ j := by
  subst hA; subst hB; exact Iso.refl _

private lemma relHomologyIsoOfEq_hom_comp {W : Type} [TopologicalSpace W]
    {A₀ B₀ A₁ B₁ A₂ B₂ : Set W} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₀ : A₀ ⊆ B₀) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂)
    (hA₀₁ : A₀ ⊆ A₁) (hB₀₁ : B₀ ⊆ B₁) (hA₀₂ : A₀ ⊆ A₂) (hB₀₂ : B₀ ⊆ B₂) (j : ℕ)
    (x : relHomology h₀ j) :
    (relHomologyIsoOfEq hA hB h₁ h₂ j).hom (relHomologyMap h₀ h₁ hA₀₁ hB₀₁ j x) =
      relHomologyMap h₀ h₂ hA₀₂ hB₀₂ j x := by
  subst hA; subst hB; rfl

omit [SecondCountableTopology P] in
/-- **BIJECTIVITY OF `handleBasisHom`**: for EVERY `k : Fin 6` and EVERY downward self-trapping
window `Even (n + R)`, `handleBasisHom S k n R heven` is an isomorphism! -/
theorem handleBasisHom_bijective
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R : ℕ) (heven : Even (n + R)) :
    Function.Bijective (handleBasisHom S k n R heven) := by
  classical
  let a : ℝ := interiorStageLo k
  let b : ℝ := interiorStageHi k
  have hb := interiorStage_bounds k
  have hab : a ≤ b := by dsimp only [a, b]; linarith [hb.2.1, hb.2.2.1]
  have hcrit_band : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
      a < S.F_self p.1 ∧ S.F_self p.1 < b ∧
      S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun p hc _ hlo hhi =>
    (crit_in_interiorStage_band S k hc hlo hhi).2
  let Crit : Set (CappedInterior U) :=
    {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
      a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
  have hCrit_fin : Crit.Finite :=
    (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
  have hBand_bij := band_handleBasis_bijective S heven k
    (hCrit_fin.toFinset.image (fun p => S.F_self p.1)).card le_rfl hb.1 hab hb.2.2.2 hcrit_band le_rfl
  let CritB :=
    {q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) //
      a ≤ S.F_self (critPt S k q.1.1 q.2).1 ∧ S.F_self (critPt S k q.1.1 q.2).1 ≤ b}
  -- Equivalence between `supportedWithinSubgroup (S.slabCount k) n R` and `CritB → ℤ`!
  have hCritB_all : ∀ q : Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1),
      a ≤ S.F_self (critPt S k q.1.1 q.2).1 ∧ S.F_self (critPt S k q.1.1 q.2).1 ≤ b := fun q => by
    have h1 := (critChartData S k q.1.1 q.2).hr_lo
    have h2 := (critChartData S k q.1.1 q.2).hr_hi
    exact ⟨by dsimp only [a]; linarith [sq_nonneg (critChartData S k q.1.1 q.2).r],
           by dsimp only [b]; linarith [sq_nonneg (critChartData S k q.1.1 q.2).r]⟩
  let eDom : supportedWithinSubgroup (S.slabCount k) n R ≃+ (CritB → ℤ) :=
    { toFun := fun z q => z.1 q.1.1.1 q.1.2
      invFun := fun f =>
        ⟨∑ m ∈ (Finset.Icc (n - R) (n + R)).attach,
            ∑ i : Fin (S.slabCount k m.1),
              f ⟨⟨m, i⟩, hCritB_all ⟨m, i⟩⟩ • slabGen (S.slabCount k) m.1 i, by
          intro m hm
          rw [DFinsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun m' _ => ?_
          rw [DFinsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [DirectSum.smul_apply]
          have hne : m ≠ m'.1 := by
            intro hEq; subst hEq
            have hmI := Finset.mem_Icc.mp m'.2
            have hle : |(m'.1 : ℤ) - (n : ℤ)| ≤ (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            linarith
          have h0 : slabGen (S.slabCount k) m'.1 i m = 0 :=
            DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount k r) → ℤ) m'.1 m (Pi.single i 1) hne
          rw [h0, smul_zero]⟩
      left_inv := fun z => by
        apply Subtype.ext; ext m i
        rw [DFinsupp.finsetSum_apply, Finset.sum_apply]
        by_cases hm : m ∈ Finset.Icc (n - R) (n + R)
        · let m0 : {x // x ∈ Finset.Icc (n - R) (n + R)} := ⟨m, hm⟩
          rw [Finset.sum_eq_single m0]
          · rw [DFinsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single i]
            · rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
              have h1 : slabGen (S.slabCount k) m i m i = 1 := by
                unfold slabGen; rw [DirectSum.of_eq_same]; simp
              rw [show slabGen (S.slabCount k) m0.1 i m i = 1 from h1, mul_one]
            · intro j _ hji
              rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
              have h0 : slabGen (S.slabCount k) m j m i = 0 := by
                unfold slabGen; rw [DirectSum.of_eq_same]; exact Pi.single_eq_of_ne (Ne.symm hji) 1
              rw [show slabGen (S.slabCount k) m0.1 j m i = 0 from h0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro m' _ hm'
            have hne : m ≠ m'.1 := fun h => hm' (Subtype.ext h.symm)
            rw [DFinsupp.finsetSum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
            have h0 : slabGen (S.slabCount k) m'.1 j m i = 0 := by
              have hof := DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount k r) → ℤ) m'.1 m (Pi.single j 1) hne
              rw [show slabGen (S.slabCount k) m'.1 j m = 0 from hof]; rfl
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_attach _ m0) h
        · have hgt : (R : ℤ) < |(m : ℤ) - (n : ℤ)| := by
            rw [Finset.mem_Icc] at hm; by_contra hle; push Not at hle; rw [abs_le] at hle
            exact hm ⟨by omega, by omega⟩
          have hz0 : z.1 m i = 0 := by rw [z.2 m hgt]; rfl
          rw [hz0]
          refine Finset.sum_eq_zero fun m' _ => ?_
          have hne : m ≠ m'.1 := fun h => hm (h ▸ m'.2)
          rw [DFinsupp.finsetSum_apply, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : slabGen (S.slabCount k) m'.1 j m i = 0 := by
            have hof := DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount k r) → ℤ) m'.1 m (Pi.single j 1) hne
            rw [show slabGen (S.slabCount k) m'.1 j m = 0 from hof]; rfl
          rw [h0, mul_zero]
      right_inv := fun f => by
        ext ⟨⟨m, i⟩, h⟩
        dsimp only
        rw [DFinsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single m]
        · rw [DFinsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single i]
          · rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : slabGen (S.slabCount k) m.1 i m.1 i = 1 := by
              unfold slabGen; rw [DirectSum.of_eq_same]; simp
            rw [h1, mul_one]
          · intro j _ hji
            rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
            have h0 : slabGen (S.slabCount k) m.1 j m.1 i = 0 := by
              unfold slabGen; rw [DirectSum.of_eq_same]; exact Pi.single_eq_of_ne (Ne.symm hji) 1
            rw [h0, mul_zero]
          · intro h'; exact absurd (Finset.mem_univ i) h'
        · intro m' _ hm'
          have hne : m.1 ≠ m'.1 := fun hEq => hm' (Subtype.ext hEq.symm)
          rw [DFinsupp.finsetSum_apply, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : slabGen (S.slabCount k) m'.1 j m.1 i = 0 := by
            have hof := DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount k r) → ℤ) m'.1 m.1 (Pi.single j 1) hne
            rw [show slabGen (S.slabCount k) m'.1 j m.1 = 0 from hof]; rfl
          rw [h0, mul_zero]
        · intro h'; exact absurd (Finset.mem_attach _ m) h'
      map_add' := fun _ _ => rfl }
  -- Identify `(X_a ⊆ X_b)` with `(interiorMorseWindowFiltration S n R).mono k (k+1)`!
  have hst := interiorMorseWindowFiltration_stage_eq k S n R
  let eTgt : relHomology (show {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
        {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) =>
        ⟨hw.1, hw.2.trans hab⟩) k.1 ≅
      (interiorMorseWindowFiltration S n R).handleGroup k :=
    relHomologyIsoOfEq hst.1.symm hst.2.symm _ _ k.1
  have hPush_eq : ∀ (m : {x // x ∈ Finset.Icc (n - R) (n + R)}) (i : Fin (S.slabCount k m.1)),
      eTgt.hom (pushHandleGenToBand S k heven le_rfl hab m.1
        (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i (hCritB_all ⟨m, i⟩).2) =
      pushHandleGenToStage S k heven m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i :=
    fun m i => relHomologyIsoOfEq_hom_comp hst.1.symm hst.2.symm _ _ _ _ _ _ _ k.1 (handleGenClass S k m.1 i)
  have hEq_fun : (handleBasisHom S k n R heven : supportedWithinSubgroup (S.slabCount k) n R →
        (interiorMorseWindowFiltration S n R).handleGroup k) =
      eTgt.addCommGroupIsoToAddEquiv ∘
        (fun f : CritB → ℤ => ∑ q : CritB, f q •
          pushHandleGenToBand S k heven le_rfl hab q.1.1.1
            (Finset.mem_Icc.mp q.1.1.2).1 (Finset.mem_Icc.mp q.1.1.2).2 q.1.2 q.2.2) ∘
        eDom := by
    ext z
    dsimp only [Function.comp_apply, handleBasisHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eDom,
      Iso.addCommGroupIsoToAddEquiv]
    change _ = eTgt.hom (∑ q : CritB, z.1 q.1.1.1 q.1.2 • _)
    rw [map_sum]
    have hSig : (∑ m ∈ (Finset.Icc (n - R) (n + R)).attach,
          ∑ i : Fin (S.slabCount k m.1),
            z.1 m.1 i • pushHandleGenToStage S k heven m.1
              (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i) =
        ∑ q : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)),
          z.1 q.1.1 q.2 • pushHandleGenToStage S k heven q.1.1
            (Finset.mem_Icc.mp q.1.2).1 (Finset.mem_Icc.mp q.1.2).2 q.2 := by
      rw [Fintype.sum_sigma]; rfl
    rw [hSig]
    let eqvB : (Σ m : {x // x ∈ Finset.Icc (n - R) (n + R)}, Fin (S.slabCount k m.1)) ≃ CritB :=
      { toFun := fun q => ⟨q, hCritB_all q⟩
        invFun := fun q => q.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eqvB _ _ fun q => ?_
    dsimp only [eqvB, Equiv.coe_fn_mk]
    rw [map_zsmul, hPush_eq q.1 q.2]
  rw [hEq_fun]
  exact eTgt.addCommGroupIsoToAddEquiv.bijective.comp (hBand_bij.comp eDom.bijective)

/-- **CANONICAL ORIENTED HANDLE-BASIS ISOMORPHISM (`handleBasisEquiv`)**:
For EVERY `k : Fin 6` and EVERY downward self-trapping window `Even (n + R)`:
`supportedWithinSubgroup (S.slabCount k) n R ≃+ (interiorMorseWindowFiltration S n R).handleGroup k`,
sending `slabGen (S.slabCount k) m i` to the canonical lifted Morse descending-disk class! -/
def handleBasisEquiv
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R : ℕ) (heven : Even (n + R)) :
    supportedWithinSubgroup (S.slabCount k) n R ≃+
      (interiorMorseWindowFiltration S n R).handleGroup k :=
  AddEquiv.ofBijective (handleBasisHom S k n R heven) (handleBasisHom_bijective S k n R heven)

omit [SecondCountableTopology P] in
/-- **NATURALITY `iso_mono` OF `handleBasisEquiv`** under window enlargement `R₁ ≤ R₂`! -/
theorem handleBasisEquiv_mono
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) (n R₁ R₂ : ℕ) (h1 : Even (n + R₁)) (h2 : Even (n + R₂)) (hR : R₁ ≤ R₂)
    (z : supportedWithinSubgroup (S.slabCount k) n R₁) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
      (handleBasisEquiv S k n R₁ h1 z) =
    handleBasisEquiv S k n R₂ h2 ⟨z.1, supportedWithin_mono hR z.2⟩ :=
  handleBasisHom_mono S k n R₁ R₂ h1 h2 hR z

end Part2BHandleBasisBijectivity

/-! ## Part 2C — Topological Morse Incidence Matrix `topMorseInc`, Genuine Milnor Pontryagin–Thom
Brouwer Degree Theorem (`SphereAndHandleHomology.sphereDegree_eq_sum_sign_fderiv`), and
Intermediate-Level Window-Nonemptiness Theorems -/

section Part2CMilnorDegreeAndIncidence

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] in
/-- **GENERAL WINDOW NATURALITY OF `handleBasisHom`**:
Whenever `slabWindow S n₁ R₁ ⊆ slabWindow S n₂ R₂` (with `Even (n₁ + R₁)`, `Even (n₂ + R₂)`,
and `Finset.Icc (n₁ - R₁) (n₁ + R₁) ⊆ Finset.Icc (n₂ - R₂) (n₂ + R₂)`), pushing `handleBasisHom`
along the inclusion `interiorMorseWindowFiltration S n₁ R₁ → interiorMorseWindowFiltration S n₂ R₂`
preserves the underlying `ℤ`-linear combination of `slabGen`s! -/
lemma handleBasisHom_mono_window
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) {n₁ R₁ n₂ R₂ : ℕ} (h1 : Even (n₁ + R₁)) (h2 : Even (n₂ + R₂))
    (hIcc : Finset.Icc (n₁ - R₁) (n₁ + R₁) ⊆ Finset.Icc (n₂ - R₂) (n₂ + R₂))
    (hst : ∀ j : Fin 7,
      (interiorMorseWindowFiltration S n₁ R₁).stage j ⊆
        (interiorMorseWindowFiltration S n₂ R₂).stage j)
    (z : supportedWithinSubgroup (S.slabCount k) n₁ R₁)
    (hz2 : SupportedWithin n₂ R₂ z.1) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n₁ R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n₂ R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (hst ⟨k.1, by omega⟩) (hst ⟨k.1 + 1, by omega⟩) k.1
      (handleBasisHom S k n₁ R₁ h1 z) =
    handleBasisHom S k n₂ R₂ h2 ⟨z.1, hz2⟩ := by
  classical
  unfold handleBasisHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  have hpush : ∀ (m : ℕ) (hlo1 : n₁ - R₁ ≤ m) (hhi1 : m ≤ n₁ + R₁) (i : Fin (S.slabCount k m)),
      relHomologyMap
        ((interiorMorseWindowFiltration S n₁ R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        ((interiorMorseWindowFiltration S n₂ R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        (hst ⟨k.1, by omega⟩) (hst ⟨k.1 + 1, by omega⟩) k.1
        (pushHandleGenToStage S k h1 m hlo1 hhi1 i) =
      pushHandleGenToStage S k h2 m
        (Finset.mem_Icc.mp (hIcc (Finset.mem_Icc.mpr ⟨hlo1, hhi1⟩))).1
        (Finset.mem_Icc.mp (hIcc (Finset.mem_Icc.mpr ⟨hlo1, hhi1⟩))).2 i := fun m hlo1 hhi1 i => by
    unfold pushHandleGenToStage
    exact relHomologyMap_comp_apply _ _ _ _ _ _ _ k.1 (handleGenClass S k m i)
  have hterm : ∀ m : {x // x ∈ Finset.Icc (n₁ - R₁) (n₁ + R₁)},
      relHomologyMap
        ((interiorMorseWindowFiltration S n₁ R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        ((interiorMorseWindowFiltration S n₂ R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        (hst ⟨k.1, by omega⟩) (hst ⟨k.1 + 1, by omega⟩) k.1
        (∑ i : Fin (S.slabCount k m.1), z.1 m.1 i •
          pushHandleGenToStage S k h1 m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i) =
      ∑ i : Fin (S.slabCount k m.1), z.1 m.1 i •
        pushHandleGenToStage S k h2 m.1 (Finset.mem_Icc.mp (hIcc m.2)).1
          (Finset.mem_Icc.mp (hIcc m.2)).2 i := fun m => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hpush m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i]
  simp_rw [hterm]
  let f : ℕ → (interiorMorseWindowFiltration S n₂ R₂).handleGroup k := fun m =>
    if hm : m ∈ Finset.Icc (n₂ - R₂) (n₂ + R₂) then
      ∑ i : Fin (S.slabCount k m),
        z.1 m i • pushHandleGenToStage S k h2 m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 i
    else 0
  have hlhs : (∑ m ∈ (Finset.Icc (n₁ - R₁) (n₁ + R₁)).attach,
        ∑ i : Fin (S.slabCount k m.1), z.1 m.1 i •
          pushHandleGenToStage S k h2 m.1 (Finset.mem_Icc.mp (hIcc m.2)).1
            (Finset.mem_Icc.mp (hIcc m.2)).2 i) =
      ∑ m ∈ Finset.Icc (n₁ - R₁) (n₁ + R₁), f m := by
    rw [← Finset.sum_attach (Finset.Icc (n₁ - R₁) (n₁ + R₁)) f]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]; rw [dite_eq_left (hIcc m.2)]
  have hrhs : (∑ m ∈ (Finset.Icc (n₂ - R₂) (n₂ + R₂)).attach,
        ∑ i : Fin (S.slabCount k m.1), z.1 m.1 i •
          pushHandleGenToStage S k h2 m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 i) =
      ∑ m ∈ Finset.Icc (n₂ - R₂) (n₂ + R₂), f m := by
    rw [← Finset.sum_attach (Finset.Icc (n₂ - R₂) (n₂ + R₂)) f]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]; rw [dite_eq_left m.2]
  rw [hlhs, hrhs]
  refine Finset.sum_subset hIcc fun m hm2 hm1 => ?_
  dsimp only [f]; rw [dite_eq_left hm2]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hgt : (R₁ : ℤ) < |(m : ℤ) - (n₁ : ℤ)| := by
    rw [Finset.mem_Icc] at hm1; by_contra hle; push Not at hle; rw [abs_le] at hle
    exact hm1 ⟨by omega, by omega⟩
  have hz0 : z.1 m i = 0 := by rw [z.2 m hgt]; rfl
  rw [hz0, zero_zsmul]

omit [SecondCountableTopology P] in
/-- **GENERAL WINDOW NATURALITY OF `handleBasisEquiv`** (1-line wrapper around `handleBasisHom_mono_window`). -/
theorem handleBasisEquiv_mono_window
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 6) {n₁ R₁ n₂ R₂ : ℕ} (h1 : Even (n₁ + R₁)) (h2 : Even (n₂ + R₂))
    (hIcc : Finset.Icc (n₁ - R₁) (n₁ + R₁) ⊆ Finset.Icc (n₂ - R₂) (n₂ + R₂))
    (hst : ∀ j : Fin 7,
      (interiorMorseWindowFiltration S n₁ R₁).stage j ⊆
        (interiorMorseWindowFiltration S n₂ R₂).stage j)
    (z : supportedWithinSubgroup (S.slabCount k) n₁ R₁)
    (hz2 : SupportedWithin n₂ R₂ z.1) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n₁ R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n₂ R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (hst ⟨k.1, by omega⟩) (hst ⟨k.1 + 1, by omega⟩) k.1
      (handleBasisEquiv S k n₁ R₁ h1 z) =
    handleBasisEquiv S k n₂ R₂ h2 ⟨z.1, hz2⟩ :=
  handleBasisHom_mono_window S k h1 h2 hIcc hst z hz2

/-- **EXACT TOPOLOGICAL MORSE INCIDENCE MATRIX (`topMorseInc S`)**:
For each `k : Fin 5`, `(n, i)` (index `k + 1` handle in slab `n`) and `(m, j)` (index `k` handle
in slab `m`), extracts the `(m, j)`-coordinate of the topological triple boundary
`(interiorMorseWindowFiltration S n (descRad n)).diff k` evaluated on the canonical oriented
descending-disk class of `(n, i)`! -/
def topMorseInc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)) : ℤ :=
  ((handleBasisEquiv S ⟨k.1, by omega⟩ n (descRad n) (even_add_descRad n)).symm
    ((interiorMorseWindowFiltration S n (descRad n)).diff k
      (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ n (descRad n) (even_add_descRad n)
        ⟨slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) n i,
         supportedWithin_slabGen _ n i (descRad n)⟩))).1 m j

omit [SecondCountableTopology P] in
/-- **EXACT `descRad`-TRAPPING VANISHING**:
`topMorseInc S k n i m j = 0` whenever `|(m : ℤ) - n| > descRad n` (so `= 0` whenever `m ≠ n`
for even `n`, and whenever `|m - n| > 1` for odd `n`!)! -/
theorem topMorseInc_eq_zero_of_outside_descRad
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) {n m : ℕ} (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (j : Fin (S.slabCount ⟨k.1, by omega⟩ m))
    (hout : (descRad n : ℤ) < |(m : ℤ) - (n : ℤ)|) :
    topMorseInc S k n i m j = 0 := by
  unfold topMorseInc
  set v := (handleBasisEquiv S ⟨k.1, by omega⟩ n (descRad n) (even_add_descRad n)).symm
    ((interiorMorseWindowFiltration S n (descRad n)).diff k
      (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ n (descRad n) (even_add_descRad n)
        ⟨slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) n i,
         supportedWithin_slabGen _ n i (descRad n)⟩))
  rw [v.2 m hout]; rfl

omit [SecondCountableTopology P] in
/-- Automatic spread-2 vanishing of `topMorseInc S` (`descRad n ≤ 1 ≤ 2`). -/
theorem topMorseInc_eq_zero_of_spread_gt_two
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) {n m : ℕ} (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (j : Fin (S.slabCount ⟨k.1, by omega⟩ m))
    (hsp : (2 : ℤ) < |(m : ℤ) - (n : ℤ)|) :
    topMorseInc S k n i m j = 0 :=
  topMorseInc_eq_zero_of_outside_descRad S k i j (by have := descRad_le_one n; omega)

omit [SecondCountableTopology P] in
/-- **EXACT TOPOLOGICAL BOUNDARY FORMULA (`topMorseInc_diff_eq`)**:
For EVERY `k : Fin 5`, EVERY `Even (n + R)` and `Even (n + R')` with `R + 2 ≤ R'`, and EVERY
`w ∈ supportedWithinSubgroup (S.slabCount (k + 1)) n R`, the topological triple boundary `diff k`
on `interiorMorseWindowFiltration S n R` pushed to `R'` coincides identically with
`mkBoundedSpreadBoundary 2 (topMorseInc S k)` under `handleBasisEquiv`! -/
theorem topMorseInc_diff_eq
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + 2 ≤ R')
    (w : supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R) :
    let BMap := mkBoundedSpreadBoundary 2 (topMorseInc S k)
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R').mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1 + 1, by omega⟩) k.1
      ((interiorMorseWindowFiltration S n R).diff k
        (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ n R hR w)) =
    handleBasisEquiv S ⟨k.1, by omega⟩ n R' hR'
      ⟨BMap w.1, supportedWithin_mono hle
        (supportedWithin_map_of_hasSpread (hasSpread_mkBoundedSpreadBoundary 2 (topMorseInc S k)) w.2)⟩ := by
  classical
  intro BMap
  -- Expand `w` as a finite sum of generators `slabGen m i` over `m ∈ Finset.Icc (n - R) (n + R)`!
  have hw_expand : w = ∑ m ∈ (Finset.Icc (n - R) (n + R)).attach,
      ∑ i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ m.1),
        w.1 m.1 i • (⟨slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 i, by
          intro r hr
          have hne : r ≠ m.1 := by
            intro hEq; subst hEq
            have hmI := Finset.mem_Icc.mp m.2
            have hle' : |(m.1 : ℤ) - (n : ℤ)| ≤ (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            linarith
          exact DirectSum.of_eq_of_ne (β := fun t => Fin (S.slabCount ⟨k.1 + 1, by omega⟩ t) → ℤ)
            m.1 r (Pi.single i 1) hne⟩ :
          supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R) := by
    apply Subtype.ext; ext r l
    change w.1 r l = ((AddSubgroup.subtype (supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R)
      (∑ m ∈ (Finset.Icc (n - R) (n + R)).attach, _)) r l)
    rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
    by_cases hr : r ∈ Finset.Icc (n - R) (n + R)
    · let r0 : {x // x ∈ Finset.Icc (n - R) (n + R)} := ⟨r, hr⟩
      rw [Finset.sum_eq_single r0]
      · rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single l]
        · change w.1 r l = (w.1 r l • slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) r l) r l
          rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) r l r l = 1 := by
            unfold slabGen; rw [DirectSum.of_eq_same]; simp
          rw [h1, mul_one]
        · intro j _ hjl
          change (w.1 r j • slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) r j) r l = 0
          rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) r j r l = 0 := by
            unfold slabGen; rw [DirectSum.of_eq_same]; exact Pi.single_eq_of_ne (Ne.symm hjl) 1
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro m' _ hm'
        have hne : r ≠ m'.1 := fun h => hm' (Subtype.ext h.symm)
        rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        change (w.1 m'.1 j • slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j) r l = 0
        rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
        have h0 : slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j r l = 0 := by
          have hof := DirectSum.of_eq_of_ne (β := fun t => Fin (S.slabCount ⟨k.1 + 1, by omega⟩ t) → ℤ)
            m'.1 r (Pi.single j 1) hne
          rw [show slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j r = 0 from hof]; rfl
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_attach _ r0) h
    · have hgt : (R : ℤ) < |(r : ℤ) - (n : ℤ)| := by
        rw [Finset.mem_Icc] at hr; by_contra hle'; push Not at hle'; rw [abs_le] at hle'
        exact hr ⟨by omega, by omega⟩
      have hw0 : w.1 r l = 0 := by rw [w.2 r hgt]; rfl
      rw [hw0]
      refine (Finset.sum_eq_zero fun m' _ => ?_).symm
      have hne : r ≠ m'.1 := fun h => hr (h ▸ m'.2)
      rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      change (w.1 m'.1 j • slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j) r l = 0
      rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j r l = 0 := by
        have hof := DirectSum.of_eq_of_ne (β := fun t => Fin (S.slabCount ⟨k.1 + 1, by omega⟩ t) → ℤ)
          m'.1 r (Pi.single j 1) hne
        rw [show slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m'.1 j r = 0 from hof]; rfl
      rw [h0, mul_zero]
  -- Prove the identity on a single generator `m ∈ Icc (n - R) (n + R)`, `i : Fin (slabCount (k+1) m)`!
  have hsingle : ∀ (m : {x // x ∈ Finset.Icc (n - R) (n + R)})
      (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ m.1)),
      let genR : supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R :=
        ⟨slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 i, by
          intro r hr
          have hne : r ≠ m.1 := by
            intro hEq; subst hEq
            have hmI := Finset.mem_Icc.mp m.2
            have hle' : |(m.1 : ℤ) - (n : ℤ)| ≤ (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            linarith
          exact DirectSum.of_eq_of_ne (β := fun t => Fin (S.slabCount ⟨k.1 + 1, by omega⟩ t) → ℤ)
            m.1 r (Pi.single i 1) hne⟩
      relHomologyMap
        ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        ((interiorMorseWindowFiltration S n R').mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (by simp [Fin.le_iff_val_le_val]))
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1, by omega⟩)
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1 + 1, by omega⟩) k.1
        ((interiorMorseWindowFiltration S n R).diff k
          (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ n R hR genR)) =
      handleBasisEquiv S ⟨k.1, by omega⟩ n R' hR'
        ⟨BMap genR.1, supportedWithin_mono hle
          (supportedWithin_map_of_hasSpread (hasSpread_mkBoundedSpreadBoundary 2 (topMorseInc S k)) genR.2)⟩ := by
    intro m i genR
    have hmI := Finset.mem_Icc.mp m.2
    have hwin_mR : slabWindow S m.1 (descRad m.1) ⊆ slabWindow S n R :=
      slabWindow_descRad_subset S hR hmI.1 hmI.2
    have hwin_mR' : slabWindow S m.1 (descRad m.1) ⊆ slabWindow S n R' :=
      hwin_mR.trans (slabWindow_mono S (by omega : R ≤ R'))
    have hIcc_mR : Finset.Icc (m.1 - descRad m.1) (m.1 + descRad m.1) ⊆ Finset.Icc (n - R) (n + R) := by
      intro r hr
      have hrI := Finset.mem_Icc.mp hr
      have hdm : descRad m.1 ≤ 1 := descRad_le_one m.1
      have hm_parity : m.1 - descRad m.1 ≥ n - R ∧ m.1 + descRad m.1 ≤ n + R := by
        unfold descRad
        split_ifs with hevm
        · omega
        · have hodd_m : Odd m.1 := Nat.not_even_iff_odd.mp hevm
          rcases hR with ⟨a, ha⟩; rcases hodd_m with ⟨b, hb⟩; omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hIcc_mR' : Finset.Icc (m.1 - descRad m.1) (m.1 + descRad m.1) ⊆ Finset.Icc (n - R') (n + R') :=
      hIcc_mR.trans (Finset.Icc_subset_Icc (by omega) (by omega))
    let F_m := interiorMorseWindowFiltration S m.1 (descRad m.1)
    let F_R := interiorMorseWindowFiltration S n R
    let F_R' := interiorMorseWindowFiltration S n R'
    have hst_mR : ∀ j : Fin 7, F_m.stage j ⊆ F_R.stage j := fun j w hw => by
      dsimp only [F_m, F_R, interiorMorseWindowFiltration] at hw ⊢
      split_ifs at hw ⊢ <;> exact ⟨hwin_mR hw.1, hw.2⟩
    have hst_mR' : ∀ j : Fin 7, F_m.stage j ⊆ F_R'.stage j := fun j w hw => by
      dsimp only [F_m, F_R', interiorMorseWindowFiltration] at hw ⊢
      split_ifs at hw ⊢ <;> exact ⟨hwin_mR' hw.1, hw.2⟩
    let genM : supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 (descRad m.1) :=
      ⟨slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 i,
       supportedWithin_slabGen _ m.1 i (descRad m.1)⟩
    have hgen_push := handleBasisEquiv_mono_window S ⟨k.1 + 1, by omega⟩ (even_add_descRad m.1) hR
      hIcc_mR hst_mR genM genR.2
    -- Naturality of `diff k` along `F_m → F_R`!
    have hnat_mR := ConcreteCategory.congr_hom (F_m.diff_naturality F_R hst_mR k)
      (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM)
    -- Define the local boundary element `zM` in `supportedWithinSubgroup k m (descRad m)`!
    let zM : supportedWithinSubgroup (S.slabCount ⟨k.1, by omega⟩) m.1 (descRad m.1) :=
      (handleBasisEquiv S ⟨k.1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1)).symm
        (F_m.diff k (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM))
    have hzM_eq : zM.1 = BMap genR.1 := by
      ext r l
      have hev := mkBoundedSpreadBoundary_eval 2 (topMorseInc S k)
        (fun _ _ _ _ h => topMorseInc_eq_zero_of_spread_gt_two S k _ _ h) m.1 i r l
      exact hev.symm
    have hzM_R' : SupportedWithin n R' zM.1 := by
      rw [hzM_eq]
      exact supportedWithin_mono hle
        (supportedWithin_map_of_hasSpread (hasSpread_mkBoundedSpreadBoundary 2 (topMorseInc S k)) genR.2)
    have hzM_push := handleBasisEquiv_mono_window S ⟨k.1, by omega⟩ (even_add_descRad m.1) hR'
      hIcc_mR' hst_mR' zM hzM_R'
    have hdiff_m : F_m.diff k (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM) =
        handleBasisEquiv S ⟨k.1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) zM :=
      ((handleBasisEquiv S ⟨k.1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1)).apply_symm_apply _).symm
    -- Chain: `push(R→R') (F_R.diff k (iso_R genR)) = push(R→R') (push(m→R) (F_m.diff k (iso_m genM))) = push(m→R') (iso_m zM) = iso_R' zM`!
    rw [show handleBasisEquiv S ⟨k.1 + 1, by omega⟩ n R hR genR =
        relHomologyMap _ _ (hst_mR ⟨k.1 + 1, by omega⟩) (hst_mR ⟨k.1 + 2, by omega⟩) (k.1 + 1)
          (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM) from hgen_push.symm]
    have hnat_mR' :
        relHomologyMap
          (F_m.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (F_R.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (hst_mR ⟨k.1, by omega⟩) (hst_mR ⟨k.1 + 1, by omega⟩) k.1
          (F_m.diff k (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM)) =
        F_R.diff k
          (relHomologyMap
            (F_m.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
            (F_R.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
            (hst_mR ⟨k.1 + 1, by omega⟩) (hst_mR ⟨k.1 + 2, by omega⟩) (k.1 + 1)
            (handleBasisEquiv S ⟨k.1 + 1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) genM)) := hnat_mR
    change relHomologyMap _ _ _ _ k.1 (F_R.diff k _) = _
    rw [← hnat_mR', hdiff_m]
    have hcomp := relHomologyMap_comp_apply
      (F_m.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
      (F_R.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
      (F_R'.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
      (hst_mR ⟨k.1, by omega⟩) (hst_mR ⟨k.1 + 1, by omega⟩)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1 + 1, by omega⟩)
      k.1 (handleBasisEquiv S ⟨k.1, by omega⟩ m.1 (descRad m.1) (even_add_descRad m.1) zM)
    rw [hcomp, hzM_push]
    congr 1; exact Subtype.ext hzM_eq
  -- Sum `hsingle` over `m ∈ Icc (n - R) (n + R)` and `i : Fin (slabCount (k+1) m)`!
  have hRHS_eq :
      (⟨BMap w.1, supportedWithin_mono hle
        (supportedWithin_map_of_hasSpread (hasSpread_mkBoundedSpreadBoundary 2 (topMorseInc S k)) w.2)⟩ :
        supportedWithinSubgroup (S.slabCount ⟨k.1, by omega⟩) n R') =
      ∑ m ∈ (Finset.Icc (n - R) (n + R)).attach,
        ∑ i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ m.1),
          w.1 m.1 i • (⟨BMap (slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 i), by
            have hgenR : SupportedWithin n R (slabGen (S.slabCount ⟨k.1 + 1, by omega⟩) m.1 i) := by
              intro r hr
              have hne : r ≠ m.1 := by
                intro hEq; subst hEq
                have hmI := Finset.mem_Icc.mp m.2
                have hle' : |(m.1 : ℤ) - (n : ℤ)| ≤ (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
                linarith
              exact DirectSum.of_eq_of_ne (β := fun t => Fin (S.slabCount ⟨k.1 + 1, by omega⟩ t) → ℤ)
                m.1 r (Pi.single i 1) hne
            exact supportedWithin_mono hle
              (supportedWithin_map_of_hasSpread (hasSpread_mkBoundedSpreadBoundary 2 (topMorseInc S k)) hgenR)⟩ :
            supportedWithinSubgroup (S.slabCount ⟨k.1, by omega⟩) n R') := by
    apply Subtype.ext
    change BMap (AddSubgroup.subtype (supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R) w) =
      AddSubgroup.subtype (supportedWithinSubgroup (S.slabCount ⟨k.1, by omega⟩) n R')
        (∑ m ∈ (Finset.Icc (n - R) (n + R)).attach, _)
    conv_lhs => rw [hw_expand]
    simp only [map_sum, map_zsmul]
    rfl
  rw [hRHS_eq]
  conv_lhs => rw [hw_expand]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact hsingle m i

/-! ### Part 2C.2 — Genuine Milnor Theorem 7.2 / 7.4: Pontryagin–Thom Collapse Degree =
Signed Sum of Transverse Normal Jacobians (via `SphereAndHandleHomology.sphereDegree_eq_sum_sign_fderiv`) -/

/-- **Radial Pontryagin–Thom Collapse Map (`ptRadialCollapse k hρ`)**:
Maps the open `ρ`-ball `Metric.ball 0 ρ ⊆ EucN k` diffeomorphically onto `stdSphere k \ {southPole k}`
via `v ↦ stereoInv k ((ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v)`, sending `0 ↦ northPole k` and collapsing all of
`{v | ρ ≤ ‖v‖}` to `southPole k`! -/
def ptRadialCollapse (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : C(EucN k, stdSphere k) where
  toFun v := if ‖v‖ < ρ then stereoInv k ((ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v) else southPole k
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro v
    rcases lt_trichotomy ‖v‖ ρ with hlt | heq | hgt
    · -- Inside `‖v‖ < ρ`: matches the smooth formula on an open ball!
      have hopen : IsOpen {w : EucN k | ‖w‖ < ρ} := isOpen_lt continuous_norm continuous_const
      have hcont_in : ContinuousAt (fun w : EucN k => stereoInv k ((ρ ^ 2 - ‖w‖ ^ 2)⁻¹ • w)) v := by
        have hden_ne : ρ ^ 2 - ‖v‖ ^ 2 ≠ 0 := by
          have : ‖v‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg v, hρ]) hlt
          linarith
        exact (continuous_stereoInv k).continuousAt.comp
          ((((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).inv₀ hden_ne)).smul continuousAt_id)
      refine hcont_in.congr ?_
      filter_upwards [hopen.mem_nhds hlt] with w hw
      exact (ite_eq_left hw).symm
    · -- On the boundary sphere `‖v‖ = ρ`: `‖stereoInv - southPole‖² = 4 / (1 + ‖z‖²) → 0`!
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hv_val : (if ‖v‖ < ρ then stereoInv k ((ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v) else southPole k) = southPole k :=
        ite_eq_right (by linarith)
      rw [hv_val]
      -- Pick `δ > 0` small enough so for `‖w - v‖ < δ` and `‖w‖ < ρ`, `4 / (1 + (‖w‖ / (ρ² - ‖w‖²))²) < ε²`!
      let δ : ℝ := min (ρ / 2) (ρ * ε / (16 * (ρ + 1)))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨δ, hδ_pos, fun w hw => ?_⟩
      by_cases hwρ : ‖w‖ < ρ
      · rw [ite_eq_left hwρ]
        have hdist_wv : |‖w‖ - ρ| < δ := by
          rw [← heq]; exact lt_of_le_of_lt (abs_norm_sub_norm_le w v) hw
        have hw_ge : ρ / 2 < ‖w‖ := by
          have h1 := (abs_lt.mp hdist_wv).1
          have h2 : δ ≤ ρ / 2 := min_le_left _ _
          linarith
        have hdiff_lt : ρ - ‖w‖ < δ := by
          have h1 := (abs_lt.mp hdist_wv).1; linarith
        have hpos_d : 0 < ρ ^ 2 - ‖w‖ ^ 2 := by
          have : ‖w‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, hρ]) hwρ
          linarith
        let z : EucN k := (ρ ^ 2 - ‖w‖ ^ 2)⁻¹ • w
        have hznorm : ‖z‖ = ‖w‖ / (ρ ^ 2 - ‖w‖ ^ 2) := by
          dsimp only [z]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_d.le), inv_mul_eq_div]
        have hz_gt : 2 / ε < ‖z‖ := by
          rw [hznorm, lt_div_iff₀ hpos_d]
          have hfac : ρ ^ 2 - ‖w‖ ^ 2 < 2 * ρ * δ := by
            have h1 : ρ ^ 2 - ‖w‖ ^ 2 = (ρ + ‖w‖) * (ρ - ‖w‖) := by ring
            rw [h1]; nlinarith [norm_nonneg w]
          have hδ_le : δ ≤ ρ * ε / (16 * (ρ + 1)) := min_le_right _ _
          have h2 : (2 / ε) * (2 * ρ * δ) ≤ ρ / 4 := by
            have h3 : 2 * ρ * δ ≤ 2 * ρ * (ρ * ε / (16 * (ρ + 1))) := by nlinarith
            have h4 : (2 / ε) * (2 * ρ * (ρ * ε / (16 * (ρ + 1)))) = (ρ / 4) * (ρ / (ρ + 1)) := by
              field_simp [hε.ne', (by linarith : ρ + 1 ≠ 0)]; ring
            have h5 : ρ / (ρ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ρ / 4)]
          have h6 : (2 / ε) * (ρ ^ 2 - ‖w‖ ^ 2) < (2 / ε) * (2 * ρ * δ) :=
            mul_lt_mul_of_pos_left hfac (by positivity)
          linarith
        have hdist_sq : dist (stereoInv k z) (southPole k) ^ 2 < ε ^ 2 := by
          have h1 : dist (stereoInv k z) (southPole k) ^ 2 = 4 / (1 + ‖z‖ ^ 2) := by
            change ‖(stereoInv k z).1 - (southPole k).1‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2)
            exact dist_sq_stereoInv_southPole k z
          rw [h1, div_lt_iff₀ (by positivity : 0 < 1 + ‖z‖ ^ 2)]
          have h2 : (2 / ε) ^ 2 < ‖z‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z, (by positivity : 0 < 2 / ε)]) hz_gt
          have h3 : ε ^ 2 * (2 / ε) ^ 2 = 4 := by field_simp [hε.ne']; ring
          nlinarith [sq_pos_of_pos hε]
        nlinarith [dist_nonneg (x := stereoInv k z) (y := southPole k)]
      · rw [ite_eq_right hwρ, dist_self]; exact hε
    · -- Outside `‖v‖ > ρ`: locally constant `southPole k`!
      have hopen : IsOpen {w : EucN k | ρ < ‖w‖} := isOpen_lt continuous_const continuous_norm
      refine (continuousAt_const (y := southPole k)).congr ?_
      filter_upwards [hopen.mem_nhds hgt] with w hw
      exact (ite_eq_right (not_lt.mpr hw.le)).symm

/-- Fréchet derivative of the radial stretch `v ↦ (ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v` at `0` is `(ρ ^ 2)⁻¹ • id`! -/
lemma hasFDerivAt_ptRadialStretch (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasFDerivAt (fun v : EucN k => (ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v)
      ((ρ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EucN k)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min (ρ / 2) (Real.sqrt (c * ρ ^ 4 / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : EucN k) hδ_pos] with v hv
  have hvn : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv_half : ‖v‖ < ρ / 2 := lt_of_lt_of_le hvn (min_le_left _ _)
  have hv_c : ‖v‖ < Real.sqrt (c * ρ ^ 4 / 2) := lt_of_lt_of_le hvn (min_le_right _ _)
  have hden_ge : ρ ^ 2 / 2 < ρ ^ 2 - ‖v‖ ^ 2 := by
    have : ‖v‖ ^ 2 < (ρ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg v, hρ]) hv_half
    linarith [sq_pos_of_pos hρ]
  have hden_pos : 0 < ρ ^ 2 - ‖v‖ ^ 2 := by linarith [sq_pos_of_pos hρ]
  have hdiff : ((ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v) - ((ρ ^ 2 - ‖(0 : EucN k)‖ ^ 2)⁻¹ • (0 : EucN k)) -
      ((ρ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EucN k)) v =
      (‖v‖ ^ 2 / (ρ ^ 2 * (ρ ^ 2 - ‖v‖ ^ 2))) • v := by
    simp only [smul_zero, sub_zero, _root_.smul_apply, ContinuousLinearMap.id_apply, ← sub_smul]
    congr 1
    field_simp [(sq_pos_of_pos hρ).ne', hden_pos.ne']
    ring
  rw [zero_add, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcoeff : ‖v‖ ^ 2 / (ρ ^ 2 * (ρ ^ 2 - ‖v‖ ^ 2)) ≤ c := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hρ) hden_pos)]
    have h2 : ρ ^ 2 * (ρ ^ 2 / 2) ≤ ρ ^ 2 * (ρ ^ 2 - ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hden_ge.le (sq_nonneg ρ)
    have h3 : ‖v‖ ^ 2 ≤ c * (ρ ^ 2 * (ρ ^ 2 / 2)) := by
      have hsq : ‖v‖ ^ 2 < (Real.sqrt (c * ρ ^ 4 / 2)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg (c * ρ ^ 4 / 2)]) hv_c
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)

/-- **GENUINE MILNOR THEOREM 7.2 / 7.4 (PONTRYAGIN–THOM BROUWER DEGREE = SIGNED SUM OF NORMAL
JACOBIANS)** via `SphereAndHandleHomology.sphereDegree_eq_sum_sign_fderiv`!
For EVERY `k ≥ 1`, EVERY radius `ρ > 0`, and EVERY continuous map `g : C(stdSphere k, EucN k)`
(the normal coordinate of a descending `k`-sphere in a framed tubular neighborhood of an ascending
`(4 - k)`-submanifold) whose zero set is a finite regular locus `g ⁻¹' {0} = Set.range x` with
invertible stereographic Fréchet derivatives `D i : EucN k ≃ₗ[ℝ] EucN k` at `0`:
the Brouwer degree of the Pontryagin–Thom collapse `(ptRadialCollapse k hρ).comp g : S^k → S^k`
equals **`∑ i : ι, if 0 < LinearMap.det (D i).toLinearMap then 1 else -1`**! -/
theorem milnor_pontryaginThom_degree_eq_sum_sign_fderiv (k : ℕ) (hk : k ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : C(stdSphere k, EucN k))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → stdSphere k) (hx_inj : Function.Injective x)
    (hg_pre : g ⁻¹' {0} = Set.range x)
    (D : ι → EucN k ≃ₗ[ℝ] EucN k)
    (hderiv : ∀ i : ι, HasFDerivAt
      (fun y : EucN k => g (stdSphereRot k hk (x i) (stereoInv k y)))
      ((D i).toLinearMap.toContinuousLinearMap) 0) :
    sphereDegree k hk ((ptRadialCollapse k hρ).comp g) =
      ∑ i : ι, if 0 < LinearMap.det (D i).toLinearMap then (1 : ℤ) else -1 := by
  let f : C(stdSphere k, stdSphere k) := (ptRadialCollapse k hρ).comp g
  have hf_pre : f ⁻¹' {northPole k} = Set.range x := by
    rw [← hg_pre]
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, ContinuousMap.comp_apply, ptRadialCollapse,
      ContinuousMap.coe_mk]
    constructor
    · intro hEq
      by_cases hz : ‖g z‖ < ρ
      · rw [ite_eq_left hz] at hEq
        have hfwd := congrArg (fun u : {u : stdSphere k // u ≠ southPole k} => stereoFwd k u)
          (show (⟨stereoInv k ((ρ ^ 2 - ‖g z‖ ^ 2)⁻¹ • g z), stereoInv_ne_southPole k _⟩ :
              {u : stdSphere k // u ≠ southPole k}) = ⟨northPole k, northPole_ne_southPole k⟩ from Subtype.ext hEq)
        rw [stereoFwd_stereoInv, stereoFwd_northPole] at hfwd
        have hden_pos : 0 < ρ ^ 2 - ‖g z‖ ^ 2 := by
          have : ‖g z‖ ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (g z), hρ]) hz
          linarith
        exact (smul_eq_zero.mp hfwd).resolve_left (inv_ne_zero hden_pos.ne')
      · rw [ite_eq_right hz] at hEq
        exact absurd hEq.symm (northPole_ne_southPole k)
    · intro h0
      rw [h0, norm_zero, ite_eq_left hρ, smul_zero, stereoInv_zero]
  let c : ℝ := (ρ ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  let L : ι → EucN k ≃ₗ[ℝ] EucN k := fun i =>
    { toFun := fun y => c • D i y
      invFun := fun y => (ρ ^ 2) • (D i).symm y
      map_add' := fun u v => by rw [map_add, smul_add]
      map_smul' := fun r u => by rw [map_smul, smul_comm]; rfl
      left_inv := fun u => by simp [c, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hρ).ne']
      right_inv := fun u => by simp [c, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hρ).ne'] }
  have hderiv_f : ∀ i : ι, HasFDerivAt (stereoLocalExpr k hk f (x i) (northPole k))
      ((L i).toLinearMap.toContinuousLinearMap) 0 := fun i => by
    have hgx : g (x i) = 0 := by
      have hm : x i ∈ g ⁻¹' {0} := by rw [hg_pre]; exact ⟨i, rfl⟩
      exact hm
    have hloc_g0 : g (stdSphereRot k hk (x i) (stereoInv k 0)) = 0 := by
      rw [stereoInv_zero, stdSphereRot_northPole, hgx]
    have hstretch : HasFDerivAt (fun v : EucN k => (ρ ^ 2 - ‖v‖ ^ 2)⁻¹ • v)
        ((ρ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EucN k))
        (g (stdSphereRot k hk (x i) (stereoInv k 0))) := by
      rw [hloc_g0]; exact hasFDerivAt_ptRadialStretch k hρ
    have hcomp := hstretch.comp 0 (hderiv i)
    have hcont_g : ContinuousAt (fun y : EucN k => g (stdSphereRot k hk (x i) (stereoInv k y))) 0 :=
      (hderiv i).continuousAt
    have hball_nhds : {y : EucN k | ‖g (stdSphereRot k hk (x i) (stereoInv k y))‖ < ρ} ∈ 𝓝 (0 : EucN k) :=
      (isOpen_lt (continuous_norm.comp (g.continuous.comp
        ((stdSphereRot k hk (x i)).continuous.comp (continuous_stereoInv k)))) continuous_const).mem_nhds
        (by change ‖g (stdSphereRot k hk (x i) (stereoInv k 0))‖ < ρ; rw [hloc_g0, norm_zero]; exact hρ)
    have hev : stereoLocalExpr k hk f (x i) (northPole k) =ᶠ[𝓝 (0 : EucN k)]
        (fun y : EucN k => (ρ ^ 2 - ‖g (stdSphereRot k hk (x i) (stereoInv k y))‖ ^ 2)⁻¹ •
          g (stdSphereRot k hk (x i) (stereoInv k y))) := by
      filter_upwards [hball_nhds] with y hy
      dsimp only [stereoLocalExpr]
      have hrotN : (stdSphereRot k hk (northPole k)).symm = Homeomorph.refl _ := by
        unfold stdSphereRot; simp
      have hfval : (stdSphereRot k hk (northPole k)).symm (f (stdSphereRot k hk (x i) (stereoInv k y))) =
          stereoInv k ((ρ ^ 2 - ‖g (stdSphereRot k hk (x i) (stereoInv k y))‖ ^ 2)⁻¹ •
            g (stdSphereRot k hk (x i) (stereoInv k y))) := by
        rw [hrotN]
        change (ptRadialCollapse k hρ) (g (stdSphereRot k hk (x i) (stereoInv k y))) = _
        exact ite_eq_left hy
      rw [dite_eq_left (hfval.symm ▸ stereoInv_ne_southPole k _)]
      have hsub : (⟨(stdSphereRot k hk (northPole k)).symm (f (stdSphereRot k hk (x i) (stereoInv k y))),
          hfval.symm ▸ stereoInv_ne_southPole k _⟩ : {u : stdSphere k // u ≠ southPole k}) =
          ⟨stereoInv k ((ρ ^ 2 - ‖g (stdSphereRot k hk (x i) (stereoInv k y))‖ ^ 2)⁻¹ •
            g (stdSphereRot k hk (x i) (stereoInv k y))), stereoInv_ne_southPole k _⟩ :=
        Subtype.ext hfval
      rw [hsub, stereoFwd_stereoInv]
    refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext y; rfl
  rw [sphereDegree_eq_sum_sign_fderiv k hk f (northPole k) x hx_inj hf_pre L hderiv_f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdet_eq : LinearMap.det (L i).toLinearMap = c ^ k * LinearMap.det (D i).toLinearMap := by
    have hL_eq : (L i).toLinearMap = c • (D i).toLinearMap := by ext y; rfl
    rw [hL_eq, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hck_pos : 0 < c ^ k := pow_pos hc_pos k
  have hiff : 0 < LinearMap.det (L i).toLinearMap ↔ 0 < LinearMap.det (D i).toLinearMap := by
    rw [hdet_eq]; exact mul_pos_iff_of_pos_left hck_pos
  simp only [hiff]

/-! ### Part 2C.3 — Intermediate-Level Window-Nonemptiness Theorems (`hδ_small` + `[ContractibleSpace P]`) -/

omit [SecondCountableTopology P] in
/-- Under `hδ_small : ∀ x, (δ.val x : ℝ) ≤ 1 / 8`, the homotopy `D.R₀ (t, w)` moves `S.r_sm` by `< 3 / 8`! -/
private lemma r_sm_track_R0_bound
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (t : unitInterval) (w : CappedCylinder U) :
    |S.r_sm (D.R₀ (t, w)) - S.r_sm w| < 3 / 8 := by
  have h1 := S.r_sm_close (D.R₀ (t, w))
  have h2 := S.r_sm_close w
  have htr := S.Wctrl.track_H₀ w 0 (unitInterval.symm t)
  have hH0_0 : (singleEndProperHCobordismOfCapped hU D eU).H₀ (w, 0) = w :=
    (singleEndProperHCobordismOfCapped hU D eU).H₀_zero w
  have hH0_t : (singleEndProperHCobordismOfCapped hU D eU).H₀ (w, unitInterval.symm t) = D.R₀ (t, w) := by
    change D.R₀ (unitInterval.symm (unitInterval.symm t), w) = D.R₀ (t, w)
    rw [unitInterval.symm_symm]
  rw [hH0_0, hH0_t] at htr
  have hdist : |((S.Wctrl.r w : ℝ) - (S.Wctrl.r (D.R₀ (t, w)) : ℝ))| < 1 / 8 := by
    have hlt := lt_of_lt_of_le htr (hδ_small (S.Wctrl.r w))
    simpa [Subtype.dist_eq, Real.dist_eq] using hlt
  have htri : |S.r_sm (D.R₀ (t, w)) - S.r_sm w| ≤
      |S.r_sm (D.R₀ (t, w)) - (S.Wctrl.r (D.R₀ (t, w)) : ℝ)| +
      |(S.Wctrl.r (D.R₀ (t, w)) : ℝ) - (S.Wctrl.r w : ℝ)| +
      |(S.Wctrl.r w : ℝ) - S.r_sm w| := by
    have hEq : S.r_sm (D.R₀ (t, w)) - S.r_sm w =
        (S.r_sm (D.R₀ (t, w)) - (S.Wctrl.r (D.R₀ (t, w)) : ℝ)) +
        ((S.Wctrl.r (D.R₀ (t, w)) : ℝ) - (S.Wctrl.r w : ℝ)) +
        ((S.Wctrl.r w : ℝ) - S.r_sm w) := by ring
    rw [hEq]
    linarith [abs_add_le
      ((S.r_sm (D.R₀ (t, w)) - (S.Wctrl.r (D.R₀ (t, w)) : ℝ)) +
        ((S.Wctrl.r (D.R₀ (t, w)) : ℝ) - (S.Wctrl.r w : ℝ)))
      ((S.Wctrl.r w : ℝ) - S.r_sm w),
      abs_add_le
        (S.r_sm (D.R₀ (t, w)) - (S.Wctrl.r (D.R₀ (t, w)) : ℝ))
        ((S.Wctrl.r (D.R₀ (t, w)) : ℝ) - (S.Wctrl.r w : ℝ))]
  rw [abs_sub_comm (S.Wctrl.r w : ℝ) (S.Wctrl.r (D.R₀ (t, w)) : ℝ)] at hdist
  rw [abs_sub_comm (S.Wctrl.r w : ℝ) (S.r_sm w)] at htri
  linarith

omit [SecondCountableTopology P] in
/-- Under `hδ_small`, `cappedBottom U (D.r₀ w)` is within `< 3 / 8` of `w` in `S.r_sm`. -/
private lemma r_sm_track_r0_bound
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (w : CappedCylinder U) :
    |S.r_sm (cappedBottom U (D.r₀ w)) - S.r_sm w| < 3 / 8 := by
  have h := r_sm_track_R0_bound S hδ_small 0 w
  rwa [D.R₀.apply_zero] at h

omit [SecondCountableTopology P] in
/-- Under `hδ_small`, `cappedTop U (D.r₁ w)` is within `< 3 / 8` of `w` in `S.r_sm`. -/
private lemma r_sm_track_r1_bound
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (w : CappedCylinder U) :
    |S.r_sm (cappedTop U (D.r₁ w)) - S.r_sm w| < 3 / 8 := by
  have h1 := S.r_sm_close (cappedTop U (D.r₁ w))
  have h2 := S.r_sm_close w
  have htr := S.Wctrl.track_H₁ w 0 1
  have hH1_0 : (singleEndProperHCobordismOfCapped hU D eU).H₁ (w, 0) = w :=
    (singleEndProperHCobordismOfCapped hU D eU).H₁_zero w
  have hH1_1 : (singleEndProperHCobordismOfCapped hU D eU).H₁ (w, 1) = cappedTop U (D.r₁ w) := by
    change D.R₁ (unitInterval.symm 1, w) = cappedTop U (D.r₁ w)
    rw [unitInterval.symm_one, D.R₁.apply_zero]; rfl
  rw [hH1_0, hH1_1] at htr
  have hdist : |((S.Wctrl.r w : ℝ) - (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ))| < 1 / 8 := by
    have hlt := lt_of_lt_of_le htr (hδ_small (S.Wctrl.r w))
    simpa [Subtype.dist_eq, Real.dist_eq] using hlt
  have htri : |S.r_sm (cappedTop U (D.r₁ w)) - S.r_sm w| ≤
      |S.r_sm (cappedTop U (D.r₁ w)) - (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ)| +
      |(S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ) - (S.Wctrl.r w : ℝ)| +
      |(S.Wctrl.r w : ℝ) - S.r_sm w| := by
    have hEq : S.r_sm (cappedTop U (D.r₁ w)) - S.r_sm w =
        (S.r_sm (cappedTop U (D.r₁ w)) - (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ)) +
        ((S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ) - (S.Wctrl.r w : ℝ)) +
        ((S.Wctrl.r w : ℝ) - S.r_sm w) := by ring
    rw [hEq]
    linarith [abs_add_le
      ((S.r_sm (cappedTop U (D.r₁ w)) - (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ)) +
        ((S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ) - (S.Wctrl.r w : ℝ)))
      ((S.Wctrl.r w : ℝ) - S.r_sm w),
      abs_add_le
        (S.r_sm (cappedTop U (D.r₁ w)) - (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ))
        ((S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ) - (S.Wctrl.r w : ℝ))]
  rw [abs_sub_comm (S.Wctrl.r w : ℝ) (S.Wctrl.r (cappedTop U (D.r₁ w)) : ℝ)] at hdist
  rw [abs_sub_comm (S.Wctrl.r w : ℝ) (S.r_sm w)] at htri
  linarith

omit [SecondCountableTopology P] in
/-- For ANY `R : ℝ`, there exists `u : U` with `R < S.r_sm (cappedTop U u)`! -/
private lemma exists_top_pt_above_rsm
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (R : ℝ) :
    ∃ u : U, R < S.r_sm (cappedTop U u) := by
  obtain ⟨x, hx⟩ := exists_middleLevel_point_above_rsm S (R + 1)
  have htr := r_sm_track_r1_bound S hδ_small x.1.1
  have hlt := (abs_lt.mp htr).1
  exact ⟨D.r₁ x.1.1, by linarith⟩

omit [SecondCountableTopology P] in
/-- For ANY `R : ℝ`, there exists `x : P` with `R < S.r_sm (cappedBottom U x)`! -/
private lemma exists_bot_pt_above_rsm
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (R : ℝ) :
    ∃ x : P, R < S.r_sm (cappedBottom U x) := by
  obtain ⟨z, hz⟩ := exists_middleLevel_point_above_rsm S (R + 1)
  have htr := r_sm_track_r0_bound S hδ_small z.1.1
  have hlt := (abs_lt.mp htr).1
  exact ⟨D.r₀ z.1.1, by linarith⟩

omit [SecondCountableTopology P] in
/-- Given ANY `u : U` with `S.r_sm (cappedTop U u) ∈ (a + 3/8, b - 3/8)`, 1D IVT along `D.R₀ (·, cappedTop U u)`
produces a point `z : S.intermediateLevel k` with `a < S.r_sm z.1.1 < b` for EVERY `k : Fin 5`! -/
private lemma exists_levelPt_of_top_rsm_interval
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (k : Fin 5) {a b : ℝ}
    (u : U) (hlo : a + 3 / 8 ≤ S.r_sm (cappedTop U u)) (hhi : S.r_sm (cappedTop U u) ≤ b - 3 / 8) :
    ∃ z : S.intermediateLevel k, a < S.r_sm z.1.1 ∧ S.r_sm z.1.1 < b := by
  let γ : ℝ → CappedCylinder U := fun s => D.R₀ (Set.projIcc (0 : ℝ) 1 zero_le_one s, cappedTop U u)
  have hγ_cont : Continuous γ :=
    D.R₀.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have h0 : S.F_self (γ 0) = -(1 / 2 : ℝ) := by
    change S.F_self (D.R₀ (Set.projIcc (0 : ℝ) 1 zero_le_one 0, cappedTop U u)) = -(1 / 2 : ℝ)
    rw [Set.projIcc_left zero_le_one]
    change S.F_self (D.R₀ (0, cappedTop U u)) = -(1 / 2 : ℝ)
    rw [D.R₀.apply_zero]; exact S.F_self_bot _
  have h1 : S.F_self (γ 1) = (11 / 2 : ℝ) := by
    change S.F_self (D.R₀ (Set.projIcc (0 : ℝ) 1 zero_le_one 1, cappedTop U u)) = (11 / 2 : ℝ)
    rw [Set.projIcc_right zero_le_one]
    change S.F_self (D.R₀ (1, cappedTop U u)) = (11 / 2 : ℝ)
    rw [D.R₀.apply_one]; exact S.F_self_top u
  have hk_mem : ((k.1 : ℝ) + 1 / 2) ∈ Set.Icc (S.F_self (γ 0)) (S.F_self (γ 1)) := by
    rw [h0, h1]
    have hkl : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hku : (k.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc zero_le_one (S.F_self_continuous.comp hγ_cont).continuousOn hk_mem
  have ht_int : γ t ∈ CappedInterior U := by
    have hkl : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hku : (k.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hEq : S.F_self (γ t) = (k.1 : ℝ) + 1 / 2 := ht_eq
    exact mem_cappedInterior_of_F_self_Ioo S (by linarith) (by linarith)
  have htr := abs_lt.mp (r_sm_track_R0_bound S hδ_small (Set.projIcc 0 1 zero_le_one t) (cappedTop U u))
  exact ⟨⟨⟨γ t, ht_int⟩, ht_eq⟩, by linarith, by linarith⟩

omit [SecondCountableTopology P] in
private lemma r_sm_lt_slabCut_of_mem_openSlab
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : ℕ) {w : CappedInterior U} (hw : w ∈ S.openSlab k) :
    S.r_sm w.1 < S.slabCut k := by
  cases k with
  | zero => exact hw
  | succ r => exact hw.2

omit [SecondCountableTopology P] in
private lemma mem_openSlab_of_openWallWindow_succ
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {k : ℕ} (hk : k ≠ 0) {w : CappedInterior U}
    (hw : w ∈ openWallWindow S.r_sm S.slabCut (some (k - 1)) k) :
    w ∈ S.openSlab k := by
  cases k with
  | zero => exact absurd rfl hk
  | succ r => exact hw

/-- **UNCONDITIONAL WINDOW-INTERSECTION NONEMPTINESS (`exists_levelPt_in_desc_inter_asc`)**:
Whenever `|(m : ℤ) - n| ≤ descRad n`, `S.slabCount ⟨k.1 + 1, _⟩ n > 0`, and `S.slabCount ⟨k.1, _⟩ m > 0`,
the open intersection `S.descendingWindowOnLevel k n ∩ S.ascendingWindowOnLevel k m` on
`S.intermediateLevel k` is **NONEMPTY**! -/
theorem exists_levelPt_in_desc_inter_asc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (k : Fin 5) {n m : ℕ} (hm_rad : |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ))
    (hn_pos : 0 < S.slabCount ⟨k.1 + 1, by omega⟩ n)
    (hm_pos : 0 < S.slabCount ⟨k.1, by omega⟩ m) :
    ∃ z : S.intermediateLevel k, z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow m := by
  obtain ⟨hdn, hup⟩ := exists_wallTrapped_flowed_spheres_on_intermediateLevel S k
  have hU_conn : _root_.IsPreconnected (Set.univ : Set U) := by
    have he : _root_.IsPreconnected (Set.univ : Set Euc4) := isPreconnected_univ
    have h1 := he.image eU.symm eU.symm.continuous.continuousOn
    rwa [Set.image_univ, eU.symm.surjective.range_eq] at h1
  by_cases hevn : Even n
  · -- `Even n`: `descRad n = 0`, so `m = n`, and `descendingWindow n = openSlab n ⊆ ascendingWindow n`!
    have hmn : m = n := by
      have : descRad n = 0 := ite_eq_left hevn
      rw [this] at hm_rad; rw [abs_le] at hm_rad; omega
    subst m
    let p := critPt S ⟨k.1 + 1, by omega⟩ n ⟨0, hn_pos⟩
    obtain ⟨σ, U_σ, _, hK_sub, _, _, htr⟩ := hdn n p (critPt_mem_slabCritSet S ⟨k.1 + 1, by omega⟩ n ⟨0, hn_pos⟩)
    let z := σ 0 0
    have hz_desc : z.1.1 ∈ S.descendingWindow n := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
    have hz_asc : z.1.1 ∈ S.ascendingWindow n := by
      have hopen : z.1 ∈ S.openSlab n := by
        unfold WallTrappedSelfIndexedStructure.descendingWindow at hz_desc
        rw [ite_eq_left hevn] at hz_desc
        cases n with
        | zero => exact hz_desc
        | succ r => exact hz_desc
      have hsub := openSlab_subset_ascendingWindow S n hopen
      rwa [openWallWindow_ascWindow_eq] at hsub
    exact ⟨z, hz_desc, hz_asc⟩
  · -- `Odd n`: `descRad n = 1`, so `m ∈ {n - 1, n, n + 1}`!
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp hevn
    have hdm : descRad n = 1 := ite_eq_right hevn
    rw [hdm] at hm_rad; rw [abs_le] at hm_rad
    by_cases hmn : m = n
    · -- `m = n`: `ascendingWindow n = openSlab n ⊆ descendingWindow n`!
      subst m
      let q := critPt S ⟨k.1, by omega⟩ n ⟨0, hm_pos⟩
      obtain ⟨τ, U_τ, _, hK_sub, _, _, htr⟩ := hup n q (critPt_mem_slabCritSet S ⟨k.1, by omega⟩ n ⟨0, hm_pos⟩)
      let z := τ 0 0
      have hz_asc : z.1.1 ∈ S.ascendingWindow n := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
      have hz_desc : z.1.1 ∈ S.descendingWindow n := by
        have hopen : z.1 ∈ S.openSlab n := by
          unfold WallTrappedSelfIndexedStructure.ascendingWindow at hz_asc
          rw [ite_eq_left hodd_n] at hz_asc
          have hn0 : n ≠ 0 := by rcases hodd_n with ⟨b, rfl⟩; omega
          cases n with
          | zero => exact absurd rfl hn0
          | succ r => exact hz_asc
        have hsub := openSlab_subset_descendingWindow S n hopen
        rwa [openWallWindow_descWindow_eq] at hsub
      exact ⟨z, hz_desc, hz_asc⟩
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · -- `m = n - 1` (even)!
        have hm_eq : m = n - 1 := by omega
        subst hm_eq
        have hev_m : Even (n - 1) := by rcases hodd_n with ⟨b, rfl⟩; exact ⟨b, by omega⟩
        have hnot_odd_m : ¬ Odd (n - 1) := Nat.not_odd_iff_even.mpr hev_m
        let q := critPt S ⟨k.1, by omega⟩ (n - 1) ⟨0, hm_pos⟩
        obtain ⟨τ, U_τ, _, hK_sub, _, _, htr⟩ := hup (n - 1) q (critPt_mem_slabCritSet S ⟨k.1, by omega⟩ (n - 1) ⟨0, hm_pos⟩)
        let z_q := τ 0 0
        have hz_asc : z_q.1.1 ∈ S.ascendingWindow (n - 1) := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
        by_cases hn1 : n < 2
        · -- `n = 1, m = 0`: `ascendingWindow 0 ⊆ descendingWindow 1`!
          have hn_eq : n = 1 := by rcases hodd_n with ⟨b, rfl⟩; omega
          subst hn_eq
          refine ⟨z_q, ?_, hz_asc⟩
          unfold WallTrappedSelfIndexedStructure.descendingWindow
          rw [ite_eq_right hevn, ite_eq_left (by omega : 1 < 2)]
          unfold WallTrappedSelfIndexedStructure.ascendingWindow at hz_asc
          rw [ite_eq_right hnot_odd_m, ite_eq_left (by omega : 1 - 1 < 2)] at hz_asc
          have hstep := S.slabCut_step 1
          change S.r_sm z_q.1.1 < S.slabCut 2
          change S.r_sm z_q.1.1 < S.slabCut 1 at hz_asc
          linarith
        · -- `n ≥ 3` (odd), `m = n - 1 ≥ 2` (even):
          -- Either `S.slabCut (n - 2) < S.r_sm z_q` (already in intersection!) or IVT on `U` hits `r_sm = n`!
          have hn_ge3 : 3 ≤ n := by rcases hodd_n with ⟨b, rfl⟩; omega
          by_cases hgt2 : S.slabCut (n - 2) < S.r_sm z_q.1.1
          · refine ⟨z_q, ?_, hz_asc⟩
            unfold WallTrappedSelfIndexedStructure.descendingWindow
            rw [ite_eq_right hevn, ite_eq_right hn1]
            unfold WallTrappedSelfIndexedStructure.ascendingWindow at hz_asc
            rw [ite_eq_right hnot_odd_m, ite_eq_right (by omega : ¬ n - 1 < 2)] at hz_asc
            have hstep := S.slabCut_step n
            have hn_eq : n - 1 + 1 = n := by omega
            rw [hn_eq] at hz_asc
            exact ⟨hgt2, lt_trans hz_asc.2 (by linarith)⟩
          · push Not at hgt2
            have hu1_lt : S.r_sm (cappedTop U (D.r₁ z_q.1.1)) < (n : ℝ) := by
              have htr1 := (abs_lt.mp (r_sm_track_r1_bound S hδ_small z_q.1.1)).2
              have hcut := (S.slabCut_Ioo (n - 2)).2
              have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
              rw [hcast] at hcut; linarith
            obtain ⟨u2, hu2_gt⟩ := exists_top_pt_above_rsm S hδ_small (n : ℝ)
            have hmem_Icc : (n : ℝ) ∈ Set.Icc (S.r_sm (cappedTop U (D.r₁ z_q.1.1))) (S.r_sm (cappedTop U u2)) :=
              ⟨hu1_lt.le, hu2_gt.le⟩
            have himg := hU_conn.intermediate_value (Set.mem_univ (D.r₁ z_q.1.1)) (Set.mem_univ u2)
              (S.r_sm_continuous.comp (cappedTop U).continuous).continuousOn hmem_Icc
            obtain ⟨u0, _, hu0_eq⟩ := himg
            change S.r_sm (cappedTop U u0) = (n : ℝ) at hu0_eq
            have hlo_b : S.slabCut (n - 2) + 3 / 8 ≤ S.r_sm (cappedTop U u0) := by
              have hcut := (S.slabCut_Ioo (n - 2)).2
              have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
              rw [hcast] at hcut; rw [hu0_eq]; linarith
            have hhi_b : S.r_sm (cappedTop U u0) ≤ S.slabCut n - 3 / 8 := by
              have hcut := (S.slabCut_Ioo n).1
              rw [hu0_eq]; linarith
            obtain ⟨z, hz_lo, hz_hi⟩ := exists_levelPt_of_top_rsm_interval S hδ_small k u0 hlo_b hhi_b
            refine ⟨z, ?_, ?_⟩
            · unfold WallTrappedSelfIndexedStructure.descendingWindow
              rw [ite_eq_right hevn, ite_eq_right hn1]
              have hstep := S.slabCut_step n
              exact ⟨hz_lo, lt_trans hz_hi (by linarith)⟩
            · unfold WallTrappedSelfIndexedStructure.ascendingWindow
              rw [ite_eq_right hnot_odd_m, ite_eq_right (by omega : ¬ n - 1 < 2)]
              have hn_eq : n - 1 + 1 = n := by omega
              have hstep : S.slabCut (n - 1 - 2) < S.slabCut (n - 2) := by
                have hs := S.slabCut_step (n - 3)
                have h1 : n - 1 - 2 = n - 3 := by omega
                have h2 : n - 3 + 1 = n - 2 := by omega
                rw [h1]; rw [h2] at hs; linarith
              rw [hn_eq]; exact ⟨lt_trans hstep hz_lo, hz_hi⟩
      · -- `m = n + 1` (even, `m ≥ 2`)!
        have hm_eq : m = n + 1 := by omega
        subst hm_eq
        have hev_m : Even (n + 1) := by rcases hodd_n with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
        have hnot_odd_m : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev_m
        have hm_ge2 : ¬ n + 1 < 2 := by rcases hodd_n with ⟨b, rfl⟩; omega
        let p := critPt S ⟨k.1 + 1, by omega⟩ n ⟨0, hn_pos⟩
        obtain ⟨σ, U_σ, _, hK_sub, _, _, htr⟩ := hdn n p (critPt_mem_slabCritSet S ⟨k.1 + 1, by omega⟩ n ⟨0, hn_pos⟩)
        let z_p := σ 0 0
        have hz_desc : z_p.1.1 ∈ S.descendingWindow n := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
        by_cases hgt1 : S.slabCut (n - 1) < S.r_sm z_p.1.1
        · refine ⟨z_p, hz_desc, ?_⟩
          unfold WallTrappedSelfIndexedStructure.ascendingWindow
          rw [ite_eq_right hnot_odd_m, ite_eq_right hm_ge2]
          have h1 : n + 1 - 2 = n - 1 := by rcases hodd_n with ⟨b, rfl⟩; omega
          have hstep := S.slabCut_step (n + 1)
          have hupper : S.r_sm z_p.1.1 < S.slabCut (n + 1) := by
            unfold WallTrappedSelfIndexedStructure.descendingWindow at hz_desc
            rw [ite_eq_right hevn] at hz_desc
            split_ifs at hz_desc
            · exact hz_desc
            · exact hz_desc.2
          rw [h1]; exact ⟨hgt1, lt_trans hupper (by linarith)⟩
        · push Not at hgt1
          have hu1_lt : S.r_sm (cappedTop U (D.r₁ z_p.1.1)) < (n : ℝ) + 1 := by
            have htr1 := (abs_lt.mp (r_sm_track_r1_bound S hδ_small z_p.1.1)).2
            have hcut := (S.slabCut_Ioo (n - 1)).2
            have hn_ge1 : 1 ≤ n := by rcases hodd_n with ⟨b, rfl⟩; omega
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_ge1]; norm_num
            rw [hcast] at hcut; linarith
          obtain ⟨u2, hu2_gt⟩ := exists_top_pt_above_rsm S hδ_small ((n : ℝ) + 1)
          have hmem_Icc : ((n : ℝ) + 1) ∈ Set.Icc (S.r_sm (cappedTop U (D.r₁ z_p.1.1))) (S.r_sm (cappedTop U u2)) :=
            ⟨hu1_lt.le, hu2_gt.le⟩
          obtain ⟨u0, _, hu0_eq⟩ := hU_conn.intermediate_value (Set.mem_univ (D.r₁ z_p.1.1)) (Set.mem_univ u2)
            (S.r_sm_continuous.comp (cappedTop U).continuous).continuousOn hmem_Icc
          change S.r_sm (cappedTop U u0) = (n : ℝ) + 1 at hu0_eq
          have hn_ge1 : 1 ≤ n := by rcases hodd_n with ⟨b, rfl⟩; omega
          have hlo_b : S.slabCut (n - 1) + 3 / 8 ≤ S.r_sm (cappedTop U u0) := by
            have hcut := (S.slabCut_Ioo (n - 1)).2
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_ge1]; norm_num
            rw [hcast] at hcut; rw [hu0_eq]; linarith
          have hhi_b : S.r_sm (cappedTop U u0) ≤ S.slabCut (n + 1) - 3 / 8 := by
            have hcut := (S.slabCut_Ioo (n + 1)).1
            push_cast at hcut; rw [hu0_eq]; linarith
          obtain ⟨z, hz_lo, hz_hi⟩ := exists_levelPt_of_top_rsm_interval S hδ_small k u0 hlo_b hhi_b
          refine ⟨z, ?_, ?_⟩
          · unfold WallTrappedSelfIndexedStructure.descendingWindow
            rw [ite_eq_right hevn]
            split_ifs with hn2
            · exact hz_hi
            · have hstep := S.slabCut_step (n - 2)
              have h1 : n - 2 + 1 = n - 1 := by omega
              rw [h1] at hstep
              exact ⟨lt_trans (by linarith) hz_lo, hz_hi⟩
          · unfold WallTrappedSelfIndexedStructure.ascendingWindow
            rw [ite_eq_right hnot_odd_m, ite_eq_right hm_ge2]
            have h1 : n + 1 - 2 = n - 1 := by omega
            have hstep := S.slabCut_step (n + 1)
            rw [h1]; exact ⟨hz_lo, lt_trans hz_hi (by linarith)⟩

omit [SecondCountableTopology P] in
/-- **OPEN-SLAB NONEMPTINESS AT `k = 0` (`exists_levelPt_in_openSlab_zero`)**:
For any odd `n` with `S.slabCount 0 (n - 1) > 0`, `[ContractibleSpace P]`, and `hδ_small`,
there exists a point `z : S.intermediateLevel 0` with `z.1.1 ∈ S.openSlab n`!
Proof: find `x₀ ∈ P` with `cappedBottom U x₀ ∈ S.openSlab n` via 1D IVT on `P`, lift to
`w₀ = (x₀, ε) ∈ CappedInterior U` with `S.F_self w₀ < -1/4`, and flow UP along `+X_self`
inside the forward self-trapping slab `S.openSlab n` — avoiding all index-0 local-minimum balls
by strict monotonicity of `S.F_self` along `Φ_norm`! -/
theorem exists_levelPt_in_openSlab_zero [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    {n : ℕ} (hodd : Odd n) (hprev : 0 < S.slabCount 0 (n - 1)) :
    ∃ z : S.intermediateLevel 0, z.1 ∈ S.openSlab n := by
  classical
  have hn_ge1 : 1 ≤ n := by rcases hodd with ⟨b, rfl⟩; omega
  have hn_ne0 : n ≠ 0 := by omega
  have hev_prev : Even (n - 1) := by rcases hodd with ⟨b, rfl⟩; exact ⟨b, by omega⟩
  -- Step 1: Find `x₀ ∈ P` with `cappedBottom U x₀ ∈ S.openSlab n`!
  have hx0_ex : ∃ x₀ : P, S.slabCut (n - 1) < S.r_sm (cappedBottom U x₀) ∧
      S.r_sm (cappedBottom U x₀) < S.slabCut n := by
    let q := critPt S 0 (n - 1) ⟨0, hprev⟩
    have hq_lt : S.r_sm q.1 < S.slabCut (n - 1) :=
      r_sm_lt_slabCut_of_mem_openSlab S (n - 1) (critPt_mem_openSlab S 0 (n - 1) ⟨0, hprev⟩)
    let x1 : P := D.r₀ q.1
    have hx1_lt : S.r_sm (cappedBottom U x1) < S.slabCut n := by
      have htr := (abs_lt.mp (r_sm_track_r0_bound S hδ_small q.1)).2
      have hcut1 := (S.slabCut_Ioo (n - 1)).2
      have hcut2 := (S.slabCut_Ioo n).1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_ge1]; norm_num
      rw [hcast] at hcut1; linarith
    by_cases hgt : S.slabCut (n - 1) < S.r_sm (cappedBottom U x1)
    · exact ⟨x1, hgt, hx1_lt⟩
    · push Not at hgt
      obtain ⟨x2, hx2_gt⟩ := exists_bot_pt_above_rsm S hδ_small (S.slabCut n)
      let mid : ℝ := (S.slabCut (n - 1) + S.slabCut n) / 2
      have hstep := S.slabCut_step (n - 1)
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at hstep
      have hmid_lo : S.slabCut (n - 1) < mid := by dsimp only [mid]; linarith
      have hmid_hi : mid < S.slabCut n := by dsimp only [mid]; linarith
      have hP_conn : _root_.IsPreconnected (Set.univ : Set P) := isPreconnected_univ
      obtain ⟨x0, _, hx0_eq⟩ := hP_conn.intermediate_value (Set.mem_univ x1) (Set.mem_univ x2)
        (S.r_sm_continuous.comp (cappedBottom U).continuous).continuousOn
        ⟨hgt.trans hmid_lo.le, hmid_hi.le.trans hx2_gt.le⟩
      change S.r_sm (cappedBottom U x0) = mid at hx0_eq
      exact ⟨x0, by rw [hx0_eq]; exact hmid_lo, by rw [hx0_eq]; exact hmid_hi⟩
  obtain ⟨x0, hx0_lo, hx0_hi⟩ := hx0_ex
  -- Step 2: Lift `x0` to `w0 ∈ CappedInterior U` with `w0 ∈ S.openSlab n` and `S.F_self w0 < -1/4`!
  have hw0_ex : ∃ w0 : CappedInterior U,
      w0 ∈ openWallWindow S.r_sm S.slabCut (some (n - 1)) n ∧
      -(1 / 2 : ℝ) < S.F_self w0.1 ∧ S.F_self w0.1 < -(1 / 4 : ℝ) := by
    have hO : IsOpen {w : CappedCylinder U | S.slabCut (n - 1) < S.r_sm w ∧ S.r_sm w < S.slabCut n ∧
        S.F_self w < -(1 / 4 : ℝ)} :=
      (isOpen_lt continuous_const S.r_sm_continuous).inter
        ((isOpen_lt S.r_sm_continuous continuous_const).inter (isOpen_lt S.F_self_continuous continuous_const))
    have h0_mem : cappedBottom U x0 ∈ {w : CappedCylinder U | S.slabCut (n - 1) < S.r_sm w ∧
        S.r_sm w < S.slabCut n ∧ S.F_self w < -(1 / 4 : ℝ)} :=
      ⟨hx0_lo, hx0_hi, by rw [S.F_self_bot]; norm_num⟩
    have hcont_lift : Continuous (fun s : Set.Ico (0 : ℝ) 1 =>
        (⟨(x0, ⟨s.1, s.2.1, s.2.2.le⟩), Or.inl s.2.2⟩ : CappedCylinder U)) :=
      (continuous_const.prodMk (Continuous.subtype_mk continuous_subtype_val _)).subtype_mk _
    have hpre_open : IsOpen ((fun s : Set.Ico (0 : ℝ) 1 =>
        (⟨(x0, ⟨s.1, s.2.1, s.2.2.le⟩), Or.inl s.2.2⟩ : CappedCylinder U)) ⁻¹'
        {w | S.slabCut (n - 1) < S.r_sm w ∧ S.r_sm w < S.slabCut n ∧ S.F_self w < -(1 / 4 : ℝ)}) :=
      hO.preimage hcont_lift
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open ⟨0, le_rfl, zero_lt_one⟩ h0_mem
    let s0 : ℝ := min (ε / 2) (1 / 2)
    have hs0_pos : 0 < s0 := lt_min (by positivity) (by norm_num)
    have hs0_lt1 : s0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hs0_ball : (⟨s0, hs0_pos.le, hs0_lt1⟩ : Set.Ico (0 : ℝ) 1) ∈ Metric.ball ⟨0, le_rfl, zero_lt_one⟩ ε := by
      change |s0 - 0| < ε; rw [sub_zero, abs_of_pos hs0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmem := hball hs0_ball
    let w0 : CappedInterior U := ⟨⟨(x0, ⟨s0, hs0_pos.le, hs0_lt1.le⟩), Or.inl hs0_lt1⟩, hs0_pos, hs0_lt1⟩
    exact ⟨w0, ⟨hmem.1, hmem.2.1⟩, (S.F_self_int_bounds w0).1, hmem.2.2⟩
  obtain ⟨w0, hw0_win, hw0_lo, hw0_hi⟩ := hw0_ex
  -- Step 3: Build open local-minimum balls `Obs` around all critical points in `closedWallWindow ∩ [F w0, 1/2]`!
  let a0 : ℝ := S.F_self w0.1
  let Crit0 : Set (CappedInterior U) :=
    {c | IsCriticalPt 5 (S.F_self ∘ Subtype.val) c ∧
      c ∈ closedWallWindow S.r_sm S.slabCut (some (n - 1)) n ∧
      a0 ≤ S.F_self c.1 ∧ S.F_self c.1 ≤ 1 / 2}
  have hCrit0_fin : Crit0.Finite :=
    (S.crit_in_sublevel_finite n).subset fun c hc => ⟨hc.1, hc.2.1.2⟩
  have hchart_c : ∀ c : hCrit0_fin.toFinset,
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (r : ℝ),
        0 < r ∧ c.1 ∈ φ.source ∧ φ c.1 = 0 ∧
        Metric.closedBall (0 : Euc 5) r ⊆ φ.target ∧
        ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self c.1.1 + ‖y‖ ^ 2 := fun c => by
    have hc := hCrit0_fin.mem_toFinset.mp c.2
    obtain ⟨idx, hidx5, φ, hc_src, hφc, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse c.1 hc.1
    have hidx_eq : idx = (S.critIdx c.1).1 :=
      S.critIdx_unique c.1 hc.1 idx hidx5 φ hc_src hφc (hφ_sm.of_le (by simp))
        (hφs_sm.of_le (by simp)) hquad
    have hidx0 : (S.critIdx c.1).1 = 0 := by
      have hIoo := S.self_indexed c.1 hc.1
      have hlt : ((S.critIdx c.1).1 : ℝ) < 1 := by linarith [hIoo.1, hc.2.2.2]
      have hltN : (S.critIdx c.1).1 < 1 := by exact_mod_cast hlt
      omega
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp φ.open_target 0 (hφc ▸ φ.map_source hc_src)
    refine ⟨φ, r0 / 2, by positivity, hc_src, hφc,
      (Metric.closedBall_subset_ball (by linarith)).trans hball, fun y hy => ?_⟩
    have hq := hquad y hy
    rw [hidx_eq, hidx0] at hq
    have hmq : morseQuad 0 5 y = ‖y‖ ^ 2 := by
      unfold morseQuad; rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hmq] at hq; exact hq
  choose φ_c r_c hr_c hsrc_c hφ0_c hcb_c hquad_c using hchart_c
  let Ball_c : hCrit0_fin.toFinset → Set (CappedInterior U) := fun c =>
    (φ_c c).symm '' Metric.ball (0 : Euc 5) (r_c c)
  have hBall_open : ∀ c, IsOpen (Ball_c c) := fun c => by
    have hEq : Ball_c c = (φ_c c).source ∩ (φ_c c) ⁻¹' Metric.ball (0 : Euc 5) (r_c c) := by
      ext w; constructor
      · rintro ⟨y, hy, rfl⟩
        have ht := hcb_c c (Metric.ball_subset_closedBall hy)
        exact ⟨(φ_c c).map_target ht, by rwa [Set.mem_preimage, (φ_c c).right_inv ht]⟩
      · rintro ⟨hs, hp⟩; exact ⟨φ_c c w, hp, (φ_c c).left_inv hs⟩
    rw [hEq]
    exact (φ_c c).continuousOn.isOpen_inter_preimage (φ_c c).open_source Metric.isOpen_ball
  let Obs : Set (CappedInterior U) := ⋃ c : hCrit0_fin.toFinset, Ball_c c
  have hObs_open : IsOpen Obs := isOpen_iUnion hBall_open
  -- Step 4: Build nonnegative-bump normalized collinear flow `X_norm` on `K_reg := (closedWallWindow ∩ [a0, 1/2]) \ Obs`!
  let K_reg : Set (CappedInterior U) :=
    {w | w ∈ closedWallWindow S.r_sm S.slabCut (some (n - 1)) n ∧ a0 ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ 1 / 2} \ Obs
  let U_reg : Set (CappedInterior U) := {w | 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w}
  have hK_cpt : IsCompact K_reg := by
    have hK_cyl : IsCompact {w : CappedCylinder U | S.slabCut (n - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut n ∧
        a0 ≤ S.F_self w ∧ S.F_self w ≤ 1 / 2} :=
      (S.sublevel_compact n).of_isClosed_subset
        ((isClosed_le continuous_const S.r_sm_continuous).inter
          ((isClosed_le S.r_sm_continuous continuous_const).inter
            ((isClosed_le continuous_const S.F_self_continuous).inter
              (isClosed_le S.F_self_continuous continuous_const))))
        (fun _ hw => hw.2.1)
    have hsub_int : {w : CappedCylinder U | S.slabCut (n - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut n ∧
        a0 ≤ S.F_self w ∧ S.F_self w ≤ 1 / 2} ⊆ CappedInterior U := fun w hw =>
      mem_cappedInterior_of_F_self_Ioo S (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2])
    have hpre_cpt : IsCompact ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹'
        {w : CappedCylinder U | S.slabCut (n - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut n ∧
          a0 ≤ S.F_self w ∧ S.F_self w ≤ 1 / 2}) := by
      have hEmb : Topology.IsEmbedding (Subtype.val : CappedInterior U → CappedCylinder U) :=
        Topology.IsEmbedding.subtypeVal
      rw [hEmb.isCompact_iff, Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsub_int)]
      exact hK_cyl
    have hEq_K : K_reg = ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹'
        {w : CappedCylinder U | S.slabCut (n - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut n ∧
          a0 ≤ S.F_self w ∧ S.F_self w ≤ 1 / 2}) \ Obs := by
      ext w; simp [K_reg, closedWallWindow, and_assoc]
    rw [hEq_K]
    exact hpre_cpt.diff hObs_open
  have hU_open : IsOpen U_reg :=
    isOpen_lt continuous_const (S.X_self.contMDiff_lieDeriv S.F_self_smooth_int).continuous
  have hKU : K_reg ⊆ U_reg := fun w ⟨hwK, hwNot⟩ => by
    rw [show w ∈ U_reg ↔ 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w from Iff.rfl, S.X_self_pos w]
    intro hcw
    apply hwNot
    let c0 : hCrit0_fin.toFinset := ⟨w, hCrit0_fin.mem_toFinset.mpr ⟨hcw, hwK.1, hwK.2.1, hwK.2.2⟩⟩
    exact Set.mem_iUnion.mpr ⟨c0, ⟨0, Metric.mem_ball_self (hr_c c0), by
      rw [← hφ0_c c0, (φ_c c0).left_inv (hsrc_c c0)]⟩⟩
  obtain ⟨η, W, K_supp, hW_open, hKW, hWK, hKsupp_cpt, hKsupp_U, hη_sm, hη_nn, hη_one, hη_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK_cpt hU_open hKU
  let φ_vf : CappedInterior U → ℝ := fun w => if w ∈ U_reg then η w / S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w else 0
  have hφ_nn : ∀ w, 0 ≤ φ_vf w := fun w => by
    dsimp only [φ_vf]; split_ifs with hw
    · exact div_nonneg (hη_nn w).1 (le_of_lt hw)
    · exact le_rfl
  have hφ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ φ_vf := fun w => by
    by_cases hw : w ∈ K_supp
    · have hwU : w ∈ U_reg := hKsupp_U hw
      have hdiv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
          (fun z => η z / S.X_self.lieDeriv (S.F_self ∘ Subtype.val) z) w := by
        have hinv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
            (fun z => (S.X_self.lieDeriv (S.F_self ∘ Subtype.val) z)⁻¹) w :=
          ((contDiffAt_inv (𝕜 := ℝ) (ne_of_gt hwU)).contMDiffAt).comp w
            ((S.X_self.contMDiff_lieDeriv S.F_self_smooth_int) w)
        exact ((hη_sm w).mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          simp [div_eq_mul_inv])
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hwU] with z hz
      exact ite_eq_left hz
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz
      dsimp only [φ_vf]; split_ifs
      · rw [hη_zero z hz, zero_div]
      · rfl
  let X_norm : SmoothVectorField 5 (CappedInterior U) := S.X_self.smul φ_vf hφ_sm
  have hXn_van : ∀ w ∉ K_supp, X_norm.toFun w = 0 := fun w hw => by
    change φ_vf w • S.X_self.toFun w = 0
    have h0 : φ_vf w = 0 := by dsimp only [φ_vf]; split_ifs; rw [hη_zero w hw, zero_div]; rfl
    rw [h0, zero_smul]
  have hXn_F_nn : ∀ w, 0 ≤ X_norm.lieDeriv (S.F_self ∘ Subtype.val) w := fun w => by
    change 0 ≤ (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.F_self ∘ Subtype.val) w
    rw [SmoothVectorField.lieDeriv_smul]
    exact mul_nonneg (hφ_nn w) (S.X_self_nn w)
  have hXn_g : ∀ w ∈ W, X_norm.lieDeriv (S.F_self ∘ Subtype.val) w = 1 := fun w hw => by
    have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
    change (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.F_self ∘ Subtype.val) w = 1
    rw [SmoothVectorField.lieDeriv_smul]
    dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw, div_mul_cancel₀ _ (ne_of_gt hwU)]
  obtain ⟨Φ_norm, hΦ0, _, _, hΦ_sm, _, hΦ_deriv⟩ :=
    X_norm.exists_global_smooth_flow_compact_support hKsupp_cpt hXn_van
  -- Step 5: Monotonicity of `τ ↦ S.F_self (Φ_norm τ w0)` forces `Φ_norm τ w0 ∉ Obs` for ALL `τ ≥ 0`!
  have hF_mono : Monotone (fun τ : ℝ => S.F_self (Φ_norm τ w0).1) :=
    monotone_of_deriv_nonneg
      (fun τ => (hΦ_deriv (S.F_self ∘ Subtype.val) S.F_self_smooth_int τ w0).differentiableAt)
      (fun τ => by
        change 0 ≤ deriv (fun τ => (S.F_self ∘ Subtype.val) (Φ_norm τ w0)) τ
        rw [(hΦ_deriv (S.F_self ∘ Subtype.val) S.F_self_smooth_int τ w0).deriv]
        exact hXn_F_nn (Φ_norm τ w0))
  have hno_obs : ∀ τ ∈ Set.Icc 0 ((1 / 2 : ℝ) - a0), Φ_norm τ w0 ∉ Obs := fun τ hτ hmem => by
    obtain ⟨c, hc_ball⟩ := Set.mem_iUnion.mp hmem
    have hFc_gt : a0 < S.F_self c.1.1 := by
      have hcI := S.self_indexed c.1 (hCrit0_fin.mem_toFinset.mp c.2).1
      have hc0 : (0 : ℝ) ≤ ((S.critIdx c.1).1 : ℝ) := Nat.cast_nonneg _
      linarith [hcI.1, hw0_hi]
    have hnot0 : Φ_norm 0 w0 ∉ Ball_c c := by
      rw [hΦ0]; rintro ⟨y, hy, hEq⟩
      have hFy := hquad_c c y (hcb_c c (Metric.ball_subset_closedBall hy))
      rw [hEq] at hFy
      linarith [sq_nonneg ‖y‖]
    -- Let `t1 := sSup {t ∈ Icc 0 τ | Φ_norm t w0 ∉ Ball_c c}`: `Φ_norm t1 w0` lies on `φ_c.symm '' sphere 0 (r_c c)`!
    let E : Set ℝ := {t ∈ Set.Icc 0 τ | Φ_norm t w0 ∉ Ball_c c}
    have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, hτ.1⟩, hnot0⟩
    have hE_bdd : BddAbove E := ⟨τ, fun _ ht => ht.1.2⟩
    have hcont_cur : Continuous (fun t : ℝ => Φ_norm t w0) :=
      hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hE_cl : IsClosed E := isClosed_Icc.inter ((hBall_open c).isClosed_compl.preimage hcont_cur)
    let t1 : ℝ := sSup E
    have ht1_mem : t1 ∈ E := hE_cl.csSup_mem hE_ne hE_bdd
    have ht1_lt : t1 < τ := lt_of_le_of_ne ht1_mem.1.2 fun hEq => ht1_mem.2 (hEq ▸ hc_ball)
    -- For every `t ∈ (t1, τ]`, `Φ_norm t w0 ∈ Ball_c c ⊆ φ_c.symm '' closedBall 0 (r_c c)` (compact, closed)!
    have hcb_cl : IsClosed ((φ_c c).symm '' Metric.closedBall (0 : Euc 5) (r_c c)) :=
      ((isCompact_closedBall (0 : Euc 5) (r_c c)).image_of_continuousOn
        ((φ_c c).continuousOn_symm.mono (hcb_c c))).isClosed
    have ht1_cb : Φ_norm t1 w0 ∈ (φ_c c).symm '' Metric.closedBall (0 : Euc 5) (r_c c) := by
      have hseq : Filter.Tendsto (fun m : ℕ => Φ_norm (min τ (t1 + 1 / ((m : ℝ) + 1))) w0)
          Filter.atTop (𝓝 (Φ_norm t1 w0)) := by
        have ht_lim : Filter.Tendsto (fun m : ℕ => min τ (t1 + 1 / ((m : ℝ) + 1))) Filter.atTop (𝓝 t1) := by
          have h1 : Filter.Tendsto (fun m : ℕ => t1 + 1 / ((m : ℝ) + 1)) Filter.atTop (𝓝 (t1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h1
          have h2 : Filter.Tendsto (fun m : ℕ => min τ (t1 + 1 / ((m : ℝ) + 1))) Filter.atTop (𝓝 (min τ t1)) :=
            (tendsto_const_nhds (x := τ)).min h1
          rwa [min_eq_right ht1_lt.le] at h2
        exact hcont_cur.continuousAt.tendsto.comp ht_lim
      refine hcb_cl.mem_of_tendsto hseq (Filter.Eventually.of_forall fun m => ?_)
      have hgt_t1 : t1 < min τ (t1 + 1 / ((m : ℝ) + 1)) := lt_min ht1_lt (by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith)
      have hle_τ : min τ (t1 + 1 / ((m : ℝ) + 1)) ≤ τ := min_le_left _ _
      have hge_0 : 0 ≤ min τ (t1 + 1 / ((m : ℝ) + 1)) := le_trans ht1_mem.1.1 hgt_t1.le
      have hin : Φ_norm (min τ (t1 + 1 / ((m : ℝ) + 1))) w0 ∈ Ball_c c := by
        by_contra hnot
        exact not_le_of_gt hgt_t1 (le_csSup hE_bdd ⟨⟨hge_0, hle_τ⟩, hnot⟩)
      exact Set.image_mono Metric.ball_subset_closedBall hin
    rcases ht1_cb with ⟨y1, hy1_cb, hy1_eq⟩
    have hy1_ge : r_c c ≤ ‖y1‖ := by
      by_contra hlt; push Not at hlt
      exact ht1_mem.2 ⟨y1, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hy1_eq⟩
    have hF_t1 : S.F_self (Φ_norm t1 w0).1 = S.F_self c.1.1 + ‖y1‖ ^ 2 := by
      rw [← hy1_eq]; exact hquad_c c y1 (hcb_c c hy1_cb)
    rcases hc_ball with ⟨y2, hy2_b, hy2_eq⟩
    have hy2_lt : ‖y2‖ < r_c c := by simpa [Metric.mem_ball, dist_zero_right] using hy2_b
    have hF_τ : S.F_self (Φ_norm τ w0).1 = S.F_self c.1.1 + ‖y2‖ ^ 2 := by
      rw [← hy2_eq]; exact hquad_c c y2 (hcb_c c (Metric.ball_subset_closedBall hy2_b))
    have hmono_le : S.F_self (Φ_norm t1 w0).1 ≤ S.F_self (Φ_norm τ w0).1 := hF_mono ht1_lt.le
    have hsq_lt : ‖y2‖ ^ 2 < ‖y1‖ ^ 2 := by nlinarith [norm_nonneg y2, norm_nonneg y1, hr_c c]
    linarith
  -- Step 6: Apply `selfTrappingWindow_forward_avoiding` to reach `S.F_self = 1 / 2` inside `S.openSlab n`!
  have hflow := selfTrappingWindow_forward_avoiding S.r_sm_smooth_int (fun j => (S.δ_wall_bounds j).1)
    S.F_self_smooth_int hΦ0 hΦ_sm.continuous hΦ_deriv hW_open hXn_g
    (lo := some (n - 1)) (hi := n)
    (fun w hw hwall => by
      have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
      change (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.r_sm ∘ Subtype.val) w < 0
      rw [SmoothVectorField.lieDeriv_smul]
      have hpos_φ : 0 < φ_vf w := by
        dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw]; exact div_pos zero_lt_one hwU
      have hneg_w : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := by
        rcases hodd with ⟨j, rfl⟩; exact S.X_self_walls.2 j w hwall
      exact mul_neg_of_pos_of_neg hpos_φ hneg_w)
    (fun l hl w hw hwall => by
      have hl_eq : l = n - 1 := Option.some.inj hl.symm; subst hl_eq
      have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
      change 0 < (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.r_sm ∘ Subtype.val) w
      rw [SmoothVectorField.lieDeriv_smul]
      have hpos_φ : 0 < φ_vf w := by
        dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw]; exact div_pos zero_lt_one hwU
      have hpos_w : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w := by
        rcases hev_prev with ⟨j, hj⟩
        have h2j : n - 1 = 2 * j := by omega
        rw [h2j] at hwall; exact S.X_self_walls.1 j w hwall
      exact mul_pos hpos_φ hpos_w)
    (a_lo := a0) (b_hi := 1 / 2)
    (fun w hw1 hw2 hw3 hnot => hKW ⟨⟨hw1, hw2, hw3⟩, hnot⟩)
    hw0_win le_rfl (T_hi := (1 / 2 : ℝ) - a0) (by dsimp only [a0]; linarith)
    (by change S.F_self w0.1 + ((1 / 2 : ℝ) - a0) ≤ 1 / 2; dsimp only [a0]; linarith)
    hno_obs ((1 / 2 : ℝ) - a0) ⟨by dsimp only [a0]; linarith, le_rfl⟩
  refine ⟨⟨Φ_norm ((1 / 2 : ℝ) - a0) w0, ?_⟩, ?_⟩
  · change S.F_self (Φ_norm ((1 / 2 : ℝ) - a0) w0).1 = ((0 : Fin 5).1 : ℝ) + 1 / 2
    have hEq := hflow.2.1; change S.F_self (Φ_norm ((1 / 2 : ℝ) - a0) w0).1 = a0 + ((1 / 2 : ℝ) - a0) at hEq
    norm_num; linarith
  · exact mem_openSlab_of_openWallWindow_succ S hn_ne0 hflow.1

omit [SecondCountableTopology P] in
/-- **OPEN-SLAB NONEMPTINESS AT `k = 4` (`exists_levelPt_in_openSlab_four`)**:
Dual of `exists_levelPt_in_openSlab_zero`: for any even `m ≥ 2` with `S.slabCount 5 (m - 1) > 0`
and `hδ_small`, there exists a point `z : S.intermediateLevel 4` with `z.1 ∈ S.openSlab m`!
(Flows DOWN along `-X_self` from `cappedTop U u0` lifted to `w0 = (u0, 1 - ε)` with `S.F_self w0 > 21/4`,
staying strictly inside the backward self-trapping slab `S.openSlab m` and avoiding all index-5
local-maximum balls by monotonicity of `S.F_self`!) -/
theorem exists_levelPt_in_openSlab_four
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    {m : ℕ} (hevm : Even m) (hm2 : 2 ≤ m) (hprev : 0 < S.slabCount 5 (m - 1)) :
    ∃ z : S.intermediateLevel 4, z.1 ∈ S.openSlab m := by
  classical
  have hm_ne0 : m ≠ 0 := by omega
  have hodd_prev : Odd (m - 1) := by rcases hevm with ⟨b, rfl⟩; exact ⟨b - 1, by omega⟩
  -- Step 1: Find `u0 : U` with `cappedTop U u0 ∈ S.openSlab m`!
  have hu0_ex : ∃ u0 : U, S.slabCut (m - 1) < S.r_sm (cappedTop U u0) ∧
      S.r_sm (cappedTop U u0) < S.slabCut m := by
    let p := critPt S 5 (m - 1) ⟨0, hprev⟩
    have hp_lt : S.r_sm p.1 < S.slabCut (m - 1) :=
      r_sm_lt_slabCut_of_mem_openSlab S (m - 1) (critPt_mem_openSlab S 5 (m - 1) ⟨0, hprev⟩)
    let u1 : U := D.r₁ p.1
    have hu1_lt : S.r_sm (cappedTop U u1) < S.slabCut m := by
      have htr := (abs_lt.mp (r_sm_track_r1_bound S hδ_small p.1)).2
      have hcut1 := (S.slabCut_Ioo (m - 1)).2
      have hcut2 := (S.slabCut_Ioo m).1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at hcut1; linarith
    by_cases hgt : S.slabCut (m - 1) < S.r_sm (cappedTop U u1)
    · exact ⟨u1, hgt, hu1_lt⟩
    · push Not at hgt
      obtain ⟨u2, hu2_gt⟩ := exists_top_pt_above_rsm S hδ_small (S.slabCut m)
      let mid : ℝ := (S.slabCut (m - 1) + S.slabCut m) / 2
      have hstep := S.slabCut_step (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hstep
      have hmid_lo : S.slabCut (m - 1) < mid := by dsimp only [mid]; linarith
      have hmid_hi : mid < S.slabCut m := by dsimp only [mid]; linarith
      have hU_conn : _root_.IsPreconnected (Set.univ : Set U) := by
        have h1 := (isPreconnected_univ : _root_.IsPreconnected (Set.univ : Set Euc4)).image
          eU.symm eU.symm.continuous.continuousOn
        rwa [Set.image_univ, eU.symm.surjective.range_eq] at h1
      obtain ⟨u0, _, hu0_eq⟩ := hU_conn.intermediate_value (Set.mem_univ u1) (Set.mem_univ u2)
        (S.r_sm_continuous.comp (cappedTop U).continuous).continuousOn
        ⟨hgt.trans hmid_lo.le, hmid_hi.le.trans hu2_gt.le⟩
      change S.r_sm (cappedTop U u0) = mid at hu0_eq
      exact ⟨u0, by rw [hu0_eq]; exact hmid_lo, by rw [hu0_eq]; exact hmid_hi⟩
  obtain ⟨u0, hu0_lo, hu0_hi⟩ := hu0_ex
  -- Step 2: Lift `u0` to `w0 ∈ CappedInterior U` with `w0 ∈ S.openSlab m` and `21/4 < S.F_self w0 < 11/2`!
  have hw0_ex : ∃ w0 : CappedInterior U,
      w0 ∈ openWallWindow S.r_sm S.slabCut (some (m - 1)) m ∧
      (21 / 4 : ℝ) < S.F_self w0.1 ∧ S.F_self w0.1 < 11 / 2 := by
    have hO : IsOpen {w : CappedCylinder U | S.slabCut (m - 1) < S.r_sm w ∧ S.r_sm w < S.slabCut m ∧
        (21 / 4 : ℝ) < S.F_self w} :=
      (isOpen_lt continuous_const S.r_sm_continuous).inter
        ((isOpen_lt S.r_sm_continuous continuous_const).inter (isOpen_lt continuous_const S.F_self_continuous))
    have h1_mem : cappedTop U u0 ∈ {w : CappedCylinder U | S.slabCut (m - 1) < S.r_sm w ∧
        S.r_sm w < S.slabCut m ∧ (21 / 4 : ℝ) < S.F_self w} :=
      ⟨hu0_lo, hu0_hi, by rw [S.F_self_top]; norm_num⟩
    have hcont_lift : Continuous (fun s : unitInterval =>
        (⟨(u0.1, s), Or.inr u0.2⟩ : CappedCylinder U)) :=
      (continuous_const.prodMk continuous_id).subtype_mk _
    have hpre_open : IsOpen ((fun s : unitInterval =>
        (⟨(u0.1, s), Or.inr u0.2⟩ : CappedCylinder U)) ⁻¹'
        {w | S.slabCut (m - 1) < S.r_sm w ∧ S.r_sm w < S.slabCut m ∧ (21 / 4 : ℝ) < S.F_self w}) :=
      hO.preimage hcont_lift
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open (1 : unitInterval) h1_mem
    let s0 : ℝ := 1 - min (ε / 2) (1 / 2)
    have hs0_pos : 0 < s0 := by dsimp only [s0]; linarith [min_le_right (ε / 2) (1 / 2)]
    have hs0_lt1 : s0 < 1 := by
      dsimp only [s0]; have : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num); linarith
    have hs0_ball : (⟨s0, hs0_pos.le, hs0_lt1.le⟩ : unitInterval) ∈ Metric.ball (1 : unitInterval) ε := by
      change |s0 - 1| < ε
      have hle : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have hpos' : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      rw [show s0 - 1 = -(min (ε / 2) (1 / 2)) by dsimp only [s0]; ring, abs_neg, abs_of_pos hpos']
      linarith
    have hmem := hball hs0_ball
    let w0 : CappedInterior U := ⟨⟨(u0.1, ⟨s0, hs0_pos.le, hs0_lt1.le⟩), Or.inr u0.2⟩, hs0_pos, hs0_lt1⟩
    exact ⟨w0, ⟨hmem.1, hmem.2.1⟩, hmem.2.2, (S.F_self_int_bounds w0).2⟩
  obtain ⟨w0, hw0_win, hw0_gt, hw0_lt⟩ := hw0_ex
  -- Step 3: Open index-5 local-maximum balls `Obs` around all critical points in `closedWallWindow ∩ [9/2, F w0]`!
  let b0 : ℝ := S.F_self w0.1
  let Crit5 : Set (CappedInterior U) :=
    {c | IsCriticalPt 5 (S.F_self ∘ Subtype.val) c ∧
      c ∈ closedWallWindow S.r_sm S.slabCut (some (m - 1)) m ∧
      (9 / 2 : ℝ) ≤ S.F_self c.1 ∧ S.F_self c.1 ≤ b0}
  have hCrit5_fin : Crit5.Finite :=
    (S.crit_in_sublevel_finite m).subset fun c hc => ⟨hc.1, hc.2.1.2⟩
  have hchart_c : ∀ c : hCrit5_fin.toFinset,
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (r : ℝ),
        0 < r ∧ c.1 ∈ φ.source ∧ φ c.1 = 0 ∧
        Metric.closedBall (0 : Euc 5) r ⊆ φ.target ∧
        ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self c.1.1 - ‖y‖ ^ 2 := fun c => by
    have hc := hCrit5_fin.mem_toFinset.mp c.2
    obtain ⟨idx, hidx5, φ, hc_src, hφc, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse c.1 hc.1
    have hidx_eq : idx = (S.critIdx c.1).1 :=
      S.critIdx_unique c.1 hc.1 idx hidx5 φ hc_src hφc (hφ_sm.of_le (by simp))
        (hφs_sm.of_le (by simp)) hquad
    have hidx5_eq : (S.critIdx c.1).1 = 5 := by
      have hIoo := S.self_indexed c.1 hc.1
      have hgt : (4 : ℝ) < ((S.critIdx c.1).1 : ℝ) := by linarith [hIoo.2, hc.2.2.1]
      have hgtN : 4 < (S.critIdx c.1).1 := by exact_mod_cast hgt
      have hleN : (S.critIdx c.1).1 ≤ 5 := Nat.le_of_lt_succ (S.critIdx c.1).2
      omega
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp φ.open_target 0 (hφc ▸ φ.map_source hc_src)
    refine ⟨φ, r0 / 2, by positivity, hc_src, hφc,
      (Metric.closedBall_subset_ball (by linarith)).trans hball, fun y hy => ?_⟩
    have hq := hquad y hy
    rw [hidx_eq, hidx5_eq] at hq
    have hmq : morseQuad 5 5 y = -(‖y‖ ^ 2) := by
      unfold morseQuad; rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 : (∑ x : Fin 5 with (5 : ℕ) ≤ x.1, (y.ofLp x) ^ 2) = 0 :=
        Finset.sum_eq_zero fun x hx => by exfalso; have := x.2; simp at hx; omega
      have h2 : (∑ x : Fin 5 with x.1 < 5, (y.ofLp x) ^ 2) = ∑ x : Fin 5, (y.ofLp x) ^ 2 := by
        refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
      rw [h1, h2]; ring
    change S.F_self (φ.symm y).1 = S.F_self c.1.1 + morseQuad 5 5 y at hq
    rw [hmq] at hq; linarith
  choose φ_c r_c hr_c hsrc_c hφ0_c hcb_c hquad_c using hchart_c
  let Ball_c : hCrit5_fin.toFinset → Set (CappedInterior U) := fun c =>
    (φ_c c).symm '' Metric.ball (0 : Euc 5) (r_c c)
  have hBall_open : ∀ c, IsOpen (Ball_c c) := fun c => by
    have hEq : Ball_c c = (φ_c c).source ∩ (φ_c c) ⁻¹' Metric.ball (0 : Euc 5) (r_c c) := by
      ext w; constructor
      · rintro ⟨y, hy, rfl⟩
        have ht := hcb_c c (Metric.ball_subset_closedBall hy)
        exact ⟨(φ_c c).map_target ht, by rwa [Set.mem_preimage, (φ_c c).right_inv ht]⟩
      · rintro ⟨hs, hp⟩; exact ⟨φ_c c w, hp, (φ_c c).left_inv hs⟩
    rw [hEq]
    exact (φ_c c).continuousOn.isOpen_inter_preimage (φ_c c).open_source Metric.isOpen_ball
  let Obs : Set (CappedInterior U) := ⋃ c : hCrit5_fin.toFinset, Ball_c c
  have hObs_open : IsOpen Obs := isOpen_iUnion hBall_open
  -- Step 4: Nonnegative-bump normalized collinear flow `X_norm` on `K_reg := (closedWallWindow ∩ [9/2, b0]) \ Obs`!
  let K_reg : Set (CappedInterior U) :=
    {w | w ∈ closedWallWindow S.r_sm S.slabCut (some (m - 1)) m ∧ (9 / 2 : ℝ) ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b0} \ Obs
  let U_reg : Set (CappedInterior U) := {w | 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w}
  have hK_cpt : IsCompact K_reg := by
    have hK_cyl : IsCompact {w : CappedCylinder U | S.slabCut (m - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut m ∧
        (9 / 2 : ℝ) ≤ S.F_self w ∧ S.F_self w ≤ b0} :=
      (S.sublevel_compact m).of_isClosed_subset
        ((isClosed_le continuous_const S.r_sm_continuous).inter
          ((isClosed_le S.r_sm_continuous continuous_const).inter
            ((isClosed_le continuous_const S.F_self_continuous).inter
              (isClosed_le S.F_self_continuous continuous_const))))
        (fun _ hw => hw.2.1)
    have hsub_int : {w : CappedCylinder U | S.slabCut (m - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut m ∧
        (9 / 2 : ℝ) ≤ S.F_self w ∧ S.F_self w ≤ b0} ⊆ CappedInterior U := fun w hw =>
      mem_cappedInterior_of_F_self_Ioo S (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2])
    have hpre_cpt : IsCompact ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹'
        {w : CappedCylinder U | S.slabCut (m - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut m ∧
          (9 / 2 : ℝ) ≤ S.F_self w ∧ S.F_self w ≤ b0}) := by
      have hEmb : Topology.IsEmbedding (Subtype.val : CappedInterior U → CappedCylinder U) :=
        Topology.IsEmbedding.subtypeVal
      rw [hEmb.isCompact_iff, Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsub_int)]
      exact hK_cyl
    have hEq_K : K_reg = ((Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹'
        {w : CappedCylinder U | S.slabCut (m - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut m ∧
          (9 / 2 : ℝ) ≤ S.F_self w ∧ S.F_self w ≤ b0}) \ Obs := by
      ext w; simp [K_reg, closedWallWindow, and_assoc]
    rw [hEq_K]
    exact hpre_cpt.diff hObs_open
  have hU_open : IsOpen U_reg :=
    isOpen_lt continuous_const (S.X_self.contMDiff_lieDeriv S.F_self_smooth_int).continuous
  have hKU : K_reg ⊆ U_reg := fun w ⟨hwK, hwNot⟩ => by
    rw [show w ∈ U_reg ↔ 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w from Iff.rfl, S.X_self_pos w]
    intro hcw
    apply hwNot
    let c0 : hCrit5_fin.toFinset := ⟨w, hCrit5_fin.mem_toFinset.mpr ⟨hcw, hwK.1, hwK.2.1, hwK.2.2⟩⟩
    exact Set.mem_iUnion.mpr ⟨c0, ⟨0, Metric.mem_ball_self (hr_c c0), by
      rw [← hφ0_c c0, (φ_c c0).left_inv (hsrc_c c0)]⟩⟩
  obtain ⟨η, W, K_supp, hW_open, hKW, hWK, hKsupp_cpt, hKsupp_U, hη_sm, hη_nn, hη_one, hη_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK_cpt hU_open hKU
  let φ_vf : CappedInterior U → ℝ := fun w => if w ∈ U_reg then η w / S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w else 0
  have hφ_nn : ∀ w, 0 ≤ φ_vf w := fun w => by
    dsimp only [φ_vf]; split_ifs with hw
    · exact div_nonneg (hη_nn w).1 (le_of_lt hw)
    · exact le_rfl
  have hφ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ φ_vf := fun w => by
    by_cases hw : w ∈ K_supp
    · have hwU : w ∈ U_reg := hKsupp_U hw
      have hdiv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
          (fun z => η z / S.X_self.lieDeriv (S.F_self ∘ Subtype.val) z) w := by
        have hinv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
            (fun z => (S.X_self.lieDeriv (S.F_self ∘ Subtype.val) z)⁻¹) w :=
          ((contDiffAt_inv (𝕜 := ℝ) (ne_of_gt hwU)).contMDiffAt).comp w
            ((S.X_self.contMDiff_lieDeriv S.F_self_smooth_int) w)
        exact ((hη_sm w).mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          simp [div_eq_mul_inv])
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hwU] with z hz
      exact ite_eq_left hz
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz
      dsimp only [φ_vf]; split_ifs
      · rw [hη_zero z hz, zero_div]
      · rfl
  let X_norm : SmoothVectorField 5 (CappedInterior U) := S.X_self.smul φ_vf hφ_sm
  have hXn_van : ∀ w ∉ K_supp, X_norm.toFun w = 0 := fun w hw => by
    change φ_vf w • S.X_self.toFun w = 0
    have h0 : φ_vf w = 0 := by dsimp only [φ_vf]; split_ifs; rw [hη_zero w hw, zero_div]; rfl
    rw [h0, zero_smul]
  have hXn_F_nn : ∀ w, 0 ≤ X_norm.lieDeriv (S.F_self ∘ Subtype.val) w := fun w => by
    change 0 ≤ (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.F_self ∘ Subtype.val) w
    rw [SmoothVectorField.lieDeriv_smul]
    exact mul_nonneg (hφ_nn w) (S.X_self_nn w)
  have hXn_g : ∀ w ∈ W, X_norm.lieDeriv (S.F_self ∘ Subtype.val) w = 1 := fun w hw => by
    have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
    change (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.F_self ∘ Subtype.val) w = 1
    rw [SmoothVectorField.lieDeriv_smul]
    dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw, div_mul_cancel₀ _ (ne_of_gt hwU)]
  obtain ⟨Φ_norm, hΦ0, _, _, hΦ_sm, _, hΦ_deriv⟩ :=
    X_norm.exists_global_smooth_flow_compact_support hKsupp_cpt hXn_van
  -- Step 5: Monotonicity of `τ ↦ S.F_self (Φ_norm τ w0)` forces `Φ_norm τ w0 ∉ Obs` for ALL `τ ≤ 0`!
  have hF_mono : Monotone (fun τ : ℝ => S.F_self (Φ_norm τ w0).1) :=
    monotone_of_deriv_nonneg
      (fun τ => (hΦ_deriv (S.F_self ∘ Subtype.val) S.F_self_smooth_int τ w0).differentiableAt)
      (fun τ => by
        change 0 ≤ deriv (fun τ => (S.F_self ∘ Subtype.val) (Φ_norm τ w0)) τ
        rw [(hΦ_deriv (S.F_self ∘ Subtype.val) S.F_self_smooth_int τ w0).deriv]
        exact hXn_F_nn (Φ_norm τ w0))
  have hno_obs : ∀ τ ∈ Set.Icc ((9 / 2 : ℝ) - b0) 0, Φ_norm τ w0 ∉ Obs := fun τ hτ hmem => by
    obtain ⟨c, hc_ball⟩ := Set.mem_iUnion.mp hmem
    have hFc_lt : S.F_self c.1.1 < b0 := by
      have hcI := S.self_indexed c.1 (hCrit5_fin.mem_toFinset.mp c.2).1
      have hc5 : ((S.critIdx c.1).1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ (S.critIdx c.1).2
      linarith [hcI.2, hw0_gt]
    have hnot0 : Φ_norm 0 w0 ∉ Ball_c c := by
      rw [hΦ0]; rintro ⟨y, hy, hEq⟩
      have hFy := hquad_c c y (hcb_c c (Metric.ball_subset_closedBall hy))
      rw [hEq] at hFy
      linarith [sq_nonneg ‖y‖]
    -- Let `t1 := sInf {t ∈ Icc τ 0 | Φ_norm t w0 ∉ Ball_c c}`: `τ < t1` and `Φ_norm t1 w0 ∈ φ_c.symm '' sphere 0 (r_c c)`!
    let E : Set ℝ := {t ∈ Set.Icc τ 0 | Φ_norm t w0 ∉ Ball_c c}
    have hE_ne : E.Nonempty := ⟨0, ⟨hτ.2, le_rfl⟩, hnot0⟩
    have hE_bdd : BddBelow E := ⟨τ, fun _ ht => ht.1.1⟩
    have hcont_cur : Continuous (fun t : ℝ => Φ_norm t w0) :=
      hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hE_cl : IsClosed E := isClosed_Icc.inter ((hBall_open c).isClosed_compl.preimage hcont_cur)
    let t1 : ℝ := sInf E
    have ht1_mem : t1 ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
    have hτ_lt : τ < t1 := lt_of_le_of_ne ht1_mem.1.1 fun hEq => ht1_mem.2 (hEq ▸ hc_ball)
    have hcb_cl : IsClosed ((φ_c c).symm '' Metric.closedBall (0 : Euc 5) (r_c c)) :=
      ((isCompact_closedBall (0 : Euc 5) (r_c c)).image_of_continuousOn
        ((φ_c c).continuousOn_symm.mono (hcb_c c))).isClosed
    have ht1_cb : Φ_norm t1 w0 ∈ (φ_c c).symm '' Metric.closedBall (0 : Euc 5) (r_c c) := by
      have hseq : Filter.Tendsto (fun j : ℕ => Φ_norm (max τ (t1 - 1 / ((j : ℝ) + 1))) w0)
          Filter.atTop (𝓝 (Φ_norm t1 w0)) := by
        have ht_lim : Filter.Tendsto (fun j : ℕ => max τ (t1 - 1 / ((j : ℝ) + 1))) Filter.atTop (𝓝 t1) := by
          have h1 : Filter.Tendsto (fun j : ℕ => t1 - 1 / ((j : ℝ) + 1)) Filter.atTop (𝓝 (t1 - 0)) :=
            tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
          rw [sub_zero] at h1
          have h2 : Filter.Tendsto (fun j : ℕ => max τ (t1 - 1 / ((j : ℝ) + 1))) Filter.atTop (𝓝 (max τ t1)) :=
            (tendsto_const_nhds (x := τ)).max h1
          rwa [max_eq_right hτ_lt.le] at h2
        exact hcont_cur.continuousAt.tendsto.comp ht_lim
      refine hcb_cl.mem_of_tendsto hseq (Filter.Eventually.of_forall fun j => ?_)
      have hlt_t1 : max τ (t1 - 1 / ((j : ℝ) + 1)) < t1 := max_lt hτ_lt (by
        have : 0 < 1 / ((j : ℝ) + 1) := by positivity
        linarith)
      have hge_τ : τ ≤ max τ (t1 - 1 / ((j : ℝ) + 1)) := le_max_left _ _
      have hle_0 : max τ (t1 - 1 / ((j : ℝ) + 1)) ≤ 0 := le_trans hlt_t1.le ht1_mem.1.2
      have hin : Φ_norm (max τ (t1 - 1 / ((j : ℝ) + 1))) w0 ∈ Ball_c c := by
        by_contra hnot
        exact not_le_of_gt hlt_t1 (csInf_le hE_bdd ⟨⟨hge_τ, hle_0⟩, hnot⟩)
      exact Set.image_mono Metric.ball_subset_closedBall hin
    rcases ht1_cb with ⟨y1, hy1_cb, hy1_eq⟩
    have hy1_ge : r_c c ≤ ‖y1‖ := by
      by_contra hlt; push Not at hlt
      exact ht1_mem.2 ⟨y1, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hy1_eq⟩
    have hF_t1 : S.F_self (Φ_norm t1 w0).1 = S.F_self c.1.1 - ‖y1‖ ^ 2 := by
      rw [← hy1_eq]; exact hquad_c c y1 (hcb_c c hy1_cb)
    rcases hc_ball with ⟨y2, hy2_b, hy2_eq⟩
    have hy2_lt : ‖y2‖ < r_c c := by simpa [Metric.mem_ball, dist_zero_right] using hy2_b
    have hF_τ : S.F_self (Φ_norm τ w0).1 = S.F_self c.1.1 - ‖y2‖ ^ 2 := by
      rw [← hy2_eq]; exact hquad_c c y2 (hcb_c c (Metric.ball_subset_closedBall hy2_b))
    have hmono_le : S.F_self (Φ_norm τ w0).1 ≤ S.F_self (Φ_norm t1 w0).1 := hF_mono hτ_lt.le
    have hsq_lt : ‖y2‖ ^ 2 < ‖y1‖ ^ 2 := by nlinarith [norm_nonneg y2, norm_nonneg y1, hr_c c]
    linarith
  -- Step 6: Apply `selfTrappingWindow_backward_avoiding` to reach `S.F_self = 9 / 2` inside `S.openSlab m`!
  have hflow := selfTrappingWindow_backward_avoiding S.r_sm_smooth_int (fun j => (S.δ_wall_bounds j).1)
    S.F_self_smooth_int hΦ0 hΦ_sm.continuous hΦ_deriv hW_open hXn_g
    (lo := some (m - 1)) (hi := m)
    (fun w hw hwall => by
      have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
      change 0 < (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.r_sm ∘ Subtype.val) w
      rw [SmoothVectorField.lieDeriv_smul]
      have hpos_φ : 0 < φ_vf w := by
        dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw]; exact div_pos zero_lt_one hwU
      have hpos_w : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w := by
        rcases hevm with ⟨j, rfl⟩
        have h2j : j + j = 2 * j := by omega
        rw [h2j] at hwall; exact S.X_self_walls.1 j w hwall
      exact mul_pos hpos_φ hpos_w)
    (fun l hl w hw hwall => by
      have hl_eq : l = m - 1 := Option.some.inj hl.symm; subst hl_eq
      have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
      change (S.X_self.smul φ_vf hφ_sm).lieDeriv (S.r_sm ∘ Subtype.val) w < 0
      rw [SmoothVectorField.lieDeriv_smul]
      have hpos_φ : 0 < φ_vf w := by
        dsimp only [φ_vf]; rw [ite_eq_left hwU, hη_one w hw]; exact div_pos zero_lt_one hwU
      have hneg_w : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := by
        rcases hodd_prev with ⟨j, hj⟩
        rw [hj] at hwall; exact S.X_self_walls.2 j w hwall
      exact mul_neg_of_pos_of_neg hpos_φ hneg_w)
    (a_lo := 9 / 2) (b_hi := b0)
    (fun w hw1 hw2 hw3 hnot => hKW ⟨⟨hw1, hw2, hw3⟩, hnot⟩)
    hw0_win le_rfl (T_lo := (9 / 2 : ℝ) - b0) (by dsimp only [b0]; linarith)
    (by change (9 / 2 : ℝ) ≤ S.F_self w0.1 + ((9 / 2 : ℝ) - b0); dsimp only [b0]; linarith)
    hno_obs ((9 / 2 : ℝ) - b0) ⟨le_rfl, by dsimp only [b0]; linarith⟩
  refine ⟨⟨Φ_norm ((9 / 2 : ℝ) - b0) w0, ?_⟩, ?_⟩
  · change S.F_self (Φ_norm ((9 / 2 : ℝ) - b0) w0).1 = ((4 : Fin 5).1 : ℝ) + 1 / 2
    have hEq := hflow.2.1; change S.F_self (Φ_norm ((9 / 2 : ℝ) - b0) w0).1 = b0 + ((9 / 2 : ℝ) - b0) at hEq
    norm_num; linarith
  · exact mem_openSlab_of_openWallWindow_succ S hm_ne0 hflow.1

end Part2CMilnorDegreeAndIncidence

/-! ## Part 2D — Unconditional Trace Skeleton Realizing `topMorseInc S` & `InteriorMorseHandleHomologyBridgeData` -/

section Part2DTraceSkeletonAndBridge

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-! ### Part 2D.1 — Diagonal Sign-Flip Linear Operators, Countable Injective Point Picker, & Local Affine Patches -/

/-- Sign-flip linear operator on `Euc d` (`d > 0`): multiplies coordinate `0` by `(s : ℝ)` and leaves
all other coordinates unchanged. -/
private def flipFirstCLM (d : ℕ) (hd : 0 < d) (s : ℤ) : Euc d →L[ℝ] Euc d :=
  (LinearMap.mk
    (AddHom.mk
      (fun v : Euc d => WithLp.toLp 2 (fun i : Fin d => if i = ⟨0, hd⟩ then (s : ℝ) * v i else v i))
      (fun u v => by ext i; dsimp; split_ifs <;> ring))
    (fun r v => by ext i; dsimp; split_ifs <;> ring)).toContinuousLinearMap

private lemma flipFirstCLM_norm (d : ℕ) (hd : 0 < d) {s : ℤ} (hs : s = 1 ∨ s = -1) (v : Euc d) :
    ‖flipFirstCLM d hd s v‖ = ‖v‖ := by
  have hsq : ‖flipFirstCLM d hd s v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change |if i = ⟨0, hd⟩ then (s : ℝ) * v i else v i| ^ 2 = |v i| ^ 2
    rw [sq_abs, sq_abs]
    rcases hs with rfl | rfl <;> split_ifs <;> norm_num
  nlinarith [norm_nonneg (flipFirstCLM d hd s v), norm_nonneg v]

private lemma inlEuc_apply_left {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₁) (a : Fin m₁) :
    (inlEuc h v) (Fin.cast h (Fin.castAdd m₂ a)) = v a := by
  simp [inlEuc, prodEucEquiv]

private lemma inlEuc_apply_right {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₁) (b : Fin m₂) :
    (inlEuc h v) (Fin.cast h (Fin.natAdd m₁ b)) = 0 := by
  simp [inlEuc, prodEucEquiv]

private lemma inrEuc_apply_left {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₂) (a : Fin m₁) :
    (inrEuc h v) (Fin.cast h (Fin.castAdd m₂ a)) = 0 := by
  simp [inrEuc, prodEucEquiv]

private lemma inrEuc_apply_right {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₂) (b : Fin m₂) :
    (inrEuc h v) (Fin.cast h (Fin.natAdd m₁ b)) = v b := by
  simp [inrEuc, prodEucEquiv]

private lemma inlEuc_norm {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₁) :
    ‖inlEuc h v‖ = ‖v‖ := by
  have hsq : ‖inlEuc h v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin 4, ‖(inlEuc h v) i‖ ^ 2) =
        ∑ k : Fin (m₁ + m₂), ‖(inlEuc h v) (Fin.cast h k)‖ ^ 2 :=
      (Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl).symm
    rw [h1, Fin.sum_univ_add]
    have hL : (∑ a : Fin m₁, ‖(inlEuc h v) (Fin.cast h (Fin.castAdd m₂ a))‖ ^ 2) =
        ∑ a : Fin m₁, ‖v a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [inlEuc_apply_left]
    have hR : (∑ b : Fin m₂, ‖(inlEuc h v) (Fin.cast h (Fin.natAdd m₁ b))‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [inlEuc_apply_right]; simp
    rw [hL, hR, add_zero]
  nlinarith [norm_nonneg (inlEuc h v), norm_nonneg v]

private lemma inrEuc_norm {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (v : Euc m₂) :
    ‖inrEuc h v‖ = ‖v‖ := by
  have hsq : ‖inrEuc h v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin 4, ‖(inrEuc h v) i‖ ^ 2) =
        ∑ k : Fin (m₁ + m₂), ‖(inrEuc h v) (Fin.cast h k)‖ ^ 2 :=
      (Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl).symm
    rw [h1, Fin.sum_univ_add]
    have hL : (∑ a : Fin m₁, ‖(inrEuc h v) (Fin.cast h (Fin.castAdd m₂ a))‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [inrEuc_apply_left]; simp
    have hR : (∑ b : Fin m₂, ‖(inrEuc h v) (Fin.cast h (Fin.natAdd m₁ b))‖ ^ 2) =
        ∑ b : Fin m₂, ‖v b‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [inrEuc_apply_right]
    rw [hL, hR, zero_add]
  nlinarith [norm_nonneg (inrEuc h v), norm_nonneg v]

private lemma det_diag_single_entry (i₀ : Fin 4) (s : ℝ) (T : Euc 4 →L[ℝ] Euc 4)
    (hT : ∀ (z : Euc 4) (i : Fin 4), T z i = (if i = i₀ then s else 1) * z i) :
    LinearMap.det T.toLinearMap = s := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b4]
  have hM : LinearMap.toMatrix b4 b4 T.toLinearMap =
      Matrix.diagonal (fun i : Fin 4 => if i = i₀ then s else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hrepr : ∀ v : Euc 4, (b4.repr v) i = v i := fun v => by simp [b4]
    have hbj : b4 j = EuclideanSpace.single j (1 : ℝ) := by simp [b4]
    rw [hrepr, hbj]
    change T (EuclideanSpace.single j (1 : ℝ)) i = _
    rw [hT]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  rw [hM, Matrix.det_diagonal, Finset.prod_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma det_transverse_right_flip {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (hm₂ : 0 < m₂) (s : ℤ) :
    LinearMap.det
      ((inlEuc h).comp (projLeft h) +
        ((inrEuc h).comp (flipFirstCLM m₂ hm₂ s)).comp (projRight h)).toLinearMap = (s : ℝ) := by
  refine det_diag_single_entry ⟨m₁, by omega⟩ (s : ℝ) _ fun z i => ?_
  obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h k := ⟨Fin.cast h.symm i, by simp⟩
  induction k using Fin.addCases with
  | left a =>
    have hne : Fin.cast h (Fin.castAdd m₂ a) ≠ (⟨m₁, by omega⟩ : Fin 4) := by
      intro hEq; have := congrArg Fin.val hEq
      simp only [Fin.val_cast, Fin.val_castAdd] at this; omega
    rw [ite_eq_right hne, one_mul]
    change (inlEuc h (projLeft h z)) (Fin.cast h (Fin.castAdd m₂ a)) +
        (inrEuc h (flipFirstCLM m₂ hm₂ s (projRight h z))) (Fin.cast h (Fin.castAdd m₂ a)) = _
    rw [inlEuc_apply_left, inrEuc_apply_left, add_zero]
    simp [projLeft, prodEucEquiv]
  | right b =>
    have hiff : Fin.cast h (Fin.natAdd m₁ b) = (⟨m₁, by omega⟩ : Fin 4) ↔ b = ⟨0, hm₂⟩ := by
      constructor
      · intro hEq; have := congrArg Fin.val hEq
        simp only [Fin.val_cast, Fin.val_natAdd] at this; exact Fin.ext (by dsimp; omega)
      · intro hEq; subst hEq; apply Fin.ext; simp
    change (inlEuc h (projLeft h z)) (Fin.cast h (Fin.natAdd m₁ b)) +
        (inrEuc h (flipFirstCLM m₂ hm₂ s (projRight h z))) (Fin.cast h (Fin.natAdd m₁ b)) = _
    rw [inlEuc_apply_right, inrEuc_apply_right, zero_add]
    change (if b = ⟨0, hm₂⟩ then (s : ℝ) * (projRight h z) b else (projRight h z) b) = _
    have hpr : projRight h z b = z (Fin.cast h (Fin.natAdd m₁ b)) := by simp [projRight, prodEucEquiv]
    rw [hpr]
    by_cases hb : b = ⟨0, hm₂⟩
    · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
    · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (hiff.mp h')), one_mul]

private lemma det_transverse_left_flip {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4) (hm₁ : 0 < m₁) (s : ℤ) :
    LinearMap.det
      (((inlEuc h).comp (flipFirstCLM m₁ hm₁ s)).comp (projLeft h) +
        (inrEuc h).comp (projRight h)).toLinearMap = (s : ℝ) := by
  refine det_diag_single_entry ⟨0, by omega⟩ (s : ℝ) _ fun z i => ?_
  obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h k := ⟨Fin.cast h.symm i, by simp⟩
  induction k using Fin.addCases with
  | left a =>
    have hiff : Fin.cast h (Fin.castAdd m₂ a) = (⟨0, by omega⟩ : Fin 4) ↔ a = ⟨0, hm₁⟩ := by
      constructor
      · intro hEq; have := congrArg Fin.val hEq
        simp only [Fin.val_cast, Fin.val_castAdd] at this; exact Fin.ext (by dsimp; omega)
      · intro hEq; subst hEq; apply Fin.ext; simp
    change (inlEuc h (flipFirstCLM m₁ hm₁ s (projLeft h z))) (Fin.cast h (Fin.castAdd m₂ a)) +
        (inrEuc h (projRight h z)) (Fin.cast h (Fin.castAdd m₂ a)) = _
    rw [inlEuc_apply_left, inrEuc_apply_left, add_zero]
    change (if a = ⟨0, hm₁⟩ then (s : ℝ) * (projLeft h z) a else (projLeft h z) a) = _
    have hpl : projLeft h z a = z (Fin.cast h (Fin.castAdd m₂ a)) := by simp [projLeft, prodEucEquiv]
    rw [hpl]
    by_cases ha : a = ⟨0, hm₁⟩
    · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
    · rw [ite_eq_right ha, ite_eq_right (fun h' => ha (hiff.mp h')), one_mul]
  | right b =>
    have hne : Fin.cast h (Fin.natAdd m₁ b) ≠ (⟨0, by omega⟩ : Fin 4) := by
      intro hEq; have := congrArg Fin.val hEq
      simp only [Fin.val_cast, Fin.val_natAdd] at this; omega
    rw [ite_eq_right hne, one_mul]
    change (inlEuc h (flipFirstCLM m₁ hm₁ s (projLeft h z))) (Fin.cast h (Fin.natAdd m₁ b)) +
        (inrEuc h (projRight h z)) (Fin.cast h (Fin.natAdd m₁ b)) = _
    rw [inlEuc_apply_right, inrEuc_apply_right, zero_add]
    simp [projRight, prodEucEquiv]

/-- Every nonempty open set in a 4-manifold is infinite! -/
private lemma open_nonempty_infinite_manifold4D {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M] {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    Ω.Infinite := by
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  let e := chartAt (Euc 4) z₀
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' Ω) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open
  have hmem : e z₀ ∈ e.target ∩ e.symm ⁻¹' Ω :=
    ⟨e.map_source (mem_chart_source _ z₀), by
      rw [Set.mem_preimage, e.left_inv (mem_chart_source _ z₀)]; exact hz₀⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO (e z₀) hmem
  let e0 : Euc 4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let g : ℕ → M := fun n => e.symm (e z₀ + (r / ((n : ℝ) + 2)) • e0)
  have hg_in_ball : ∀ n : ℕ, e z₀ + (r / ((n : ℝ) + 2)) • e0 ∈ Metric.ball (e z₀) r := fun n => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hg_mem : ∀ n : ℕ, g n ∈ Ω := fun n => (hball (hg_in_ball n)).2
  have hg_inj : Function.Injective g := fun n₁ n₂ hEq => by
    have h1 := congrArg e hEq
    rw [e.right_inv (hball (hg_in_ball n₁)).1, e.right_inv (hball (hg_in_ball n₂)).1] at h1
    have h2 : (r / ((n₁ : ℝ) + 2)) • e0 = (r / ((n₂ : ℝ) + 2)) • e0 := add_left_cancel h1
    have h3 : r / ((n₁ : ℝ) + 2) = r / ((n₂ : ℝ) + 2) := by
      have hc := congrArg (fun v : Euc 4 => v (0 : Fin 4)) h2
      simpa [e0, EuclideanSpace.single] using hc
    have h4 : ((n₁ : ℝ) + 2) = ((n₂ : ℝ) + 2) := by
      have hp1 : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
      have hp2 : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
      have hm := (div_eq_div_iff hp1.ne' hp2.ne').mp h3
      exact mul_left_cancel₀ hr_pos.ne' hm.symm
    exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
  exact Set.infinite_of_injective_forall_mem hg_inj hg_mem

/-- Countable injective point-picker: given any countable family of nonempty open sets `Ω : α → Set M`
in a 4-manifold `M`, chooses pairwise distinct points `pt : α → M` with `pt a ∈ Ω a` for all `a`! -/
private lemma exists_injective_points_in_open_family {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M] {α : Type} [Countable α]
    (Ω : α → Set M) (hΩ_open : ∀ a, IsOpen (Ω a)) (hΩ_ne : ∀ a, (Ω a).Nonempty) :
    ∃ pt : α → M, Function.Injective pt ∧ ∀ a, pt a ∈ Ω a := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let p₀ : M := (hΩ_ne a₀).some
    obtain ⟨emb, hemb_inj⟩ := exists_injective_nat α
    let step : ∀ n : ℕ, (Fin n → M) → (Fin (n + 1) → M) := fun n f =>
      let p_new : M :=
        if h : ∃ a : α, emb a = n then
          (((open_nonempty_infinite_manifold4D (hΩ_open h.choose) (hΩ_ne h.choose)).sdiff
            (Set.finite_range f)).nonempty).some
        else p₀
      Fin.snoc (α := fun _ => M) f p_new
    let F : (n : ℕ) → (Fin n → M) := Nat.rec Fin.elim0 step
    let seq : ℕ → M := fun n => F (n + 1) (Fin.last n)
    have hF_agree : ∀ (m n : ℕ) (h : n < m), F m ⟨n, h⟩ = seq n := by
      intro m
      induction m with
      | zero => intro n h; omega
      | succ m ih =>
        intro n h
        by_cases hnm : n = m
        · subst hnm; rfl
        · have hlt : n < m := by omega
          change (Fin.snoc (α := fun _ => M) (F m) _) (Fin.castSucc ⟨n, hlt⟩) = seq n
          rw [Fin.snoc_castSucc]
          exact ih n hlt
    have hseq_prop : ∀ a : α, seq (emb a) ∈ Ω a ∧ seq (emb a) ∉ Set.range (F (emb a)) := fun a => by
      have hex : ∃ a' : α, emb a' = emb a := ⟨a, rfl⟩
      have ha_eq : hex.choose = a := hemb_inj hex.choose_spec
      have hval : seq (emb a) =
          (((open_nonempty_infinite_manifold4D (hΩ_open hex.choose) (hΩ_ne hex.choose)).sdiff
            (Set.finite_range (F (emb a)))).nonempty).some := by
        change (Fin.snoc (α := fun _ => M) (F (emb a))
          (if h : ∃ a' : α, emb a' = emb a then _ else p₀)) (Fin.last (emb a)) = _
        rw [Fin.snoc_last, dite_eq_left hex]
      have hmem := (((open_nonempty_infinite_manifold4D (hΩ_open hex.choose) (hΩ_ne hex.choose)).sdiff
        (Set.finite_range (F (emb a)))).nonempty).some_mem
      rw [← hval, ha_eq] at hmem
      exact hmem
    refine ⟨fun a => seq (emb a), fun a₁ a₂ hEq => ?_, fun a => (hseq_prop a).1⟩
    by_contra hne
    have hemb_ne : emb a₁ ≠ emb a₂ := fun h => hne (hemb_inj h)
    rcases lt_or_gt_of_ne hemb_ne with hlt | hgt
    · apply (hseq_prop a₂).2
      exact ⟨⟨emb a₁, hlt⟩, (hF_agree (emb a₂) (emb a₁) hlt).trans hEq⟩
    · apply (hseq_prop a₁).2
      exact ⟨⟨emb a₂, hgt⟩, (hF_agree (emb a₁) (emb a₂) hgt).trans hEq.symm⟩
  · exact ⟨fun a => (hα ⟨a⟩).elim, fun a => (hα ⟨a⟩).elim, fun a => (hα ⟨a⟩).elim⟩

/-- Unified local affine patch map builder on a smooth 4-manifold `M` for any `d > 0` and any finite
index set `ι`: places a finite set of points `K = Set.range x` inside pairwise disjoint open balls
`U = ⋃ s, Metric.ball (x s) (δ s)` with `f (x s) = pts s` and `fderiv ℝ (chartAt (Euc 4) (pts s) ∘ f) (x s) = L s`! -/
private lemma exists_localAffinePatchMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    (p₀ : M) {d : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι]
    (pts : ι → M) (L : ι → (Euc d →L[ℝ] Euc 4)) (hL_iso : ∀ s v, ‖L s v‖ = ‖v‖) :
    ∃ (f : Euc d → M) (K U : Set (Euc d)) (x : ι → Euc d),
      Function.Injective x ∧
      K = Set.range x ∧
      IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 4)) ∞ f U ∧
      (∀ s, f (x s) = pts s) ∧
      (∀ s, fderiv ℝ (chartAt (Euc 4) (pts s) ∘ f) (x s) = L s) := by
  classical
  let eF := Fintype.equivFin ι
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let x : ι → Euc d := fun s => ((eF s).1 : ℝ) • e0
  have hx_dist : ∀ {s₁ s₂ : ι}, s₁ ≠ s₂ → (1 : ℝ) ≤ dist (x s₁) (x s₂) := fun {s₁ s₂} hne => by
    have hneN : (eF s₁).1 ≠ (eF s₂).1 := fun h => hne (eF.injective (Fin.ext h))
    rw [dist_eq_norm]
    have hsub : x s₁ - x s₂ = (((eF s₁).1 : ℝ) - ((eF s₂).1 : ℝ)) • e0 := by
      dsimp only [x]; rw [← sub_smul]
    rw [hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hneN with hlt | hgt
    · have h1 : ((eF s₁).1 : ℝ) + 1 ≤ ((eF s₂).1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : ((eF s₂).1 : ℝ) + 1 ≤ ((eF s₁).1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hx_inj : Function.Injective x := fun s₁ s₂ hEq => by
    by_contra hne
    have h1 := hx_dist hne
    rw [hEq, dist_self] at h1; linarith
  have hr_ex : ∀ s : ι, ∃ r > 0, Metric.ball (chartAt (Euc 4) (pts s) (pts s)) r ⊆
      (chartAt (Euc 4) (pts s)).target := fun s =>
    Metric.isOpen_iff.mp (chartAt (Euc 4) (pts s)).open_target _
      ((chartAt (Euc 4) (pts s)).map_source (mem_chart_source _ (pts s)))
  choose r_s hr_pos hr_tgt using hr_ex
  let δ : ι → ℝ := fun s => min (1 / 4) (r_s s)
  have hδ_pos : ∀ s, 0 < δ s := fun s => lt_min (by norm_num) (hr_pos s)
  have hδ_disj : ∀ {s₁ s₂ : ι} {u : Euc d},
      u ∈ Metric.ball (x s₁) (δ s₁) → u ∈ Metric.ball (x s₂) (δ s₂) → s₁ = s₂ := by
    intro s₁ s₂ u h1 h2
    by_contra hne
    have hd1 : dist u (x s₁) < 1 / 4 := lt_of_lt_of_le h1 (min_le_left _ _)
    have hd2 : dist u (x s₂) < 1 / 4 := lt_of_lt_of_le h2 (min_le_left _ _)
    have htri := dist_triangle (x s₁) u (x s₂)
    rw [dist_comm (x s₁) u] at htri
    linarith [hx_dist hne]
  let f : Euc d → M := fun u =>
    if h : ∃ s : ι, u ∈ Metric.ball (x s) (δ s) then
      let s := h.choose
      (chartAt (Euc 4) (pts s)).symm (chartAt (Euc 4) (pts s) (pts s) + L s (u - x s))
    else p₀
  have hf_on_ball : ∀ (s : ι) {u : Euc d}, u ∈ Metric.ball (x s) (δ s) →
      f u = (chartAt (Euc 4) (pts s)).symm (chartAt (Euc 4) (pts s) (pts s) + L s (u - x s)) := by
    intro s u hu
    have hex : ∃ s' : ι, u ∈ Metric.ball (x s') (δ s') := ⟨s, hu⟩
    have hs_eq : hex.choose = s := hδ_disj hex.choose_spec hu
    dsimp only [f]
    rw [dite_eq_left hex, hs_eq]
  have hball_tgt : ∀ (s : ι) {u : Euc d}, u ∈ Metric.ball (x s) (δ s) →
      chartAt (Euc 4) (pts s) (pts s) + L s (u - x s) ∈ (chartAt (Euc 4) (pts s)).target := by
    intro s u hu
    refine hr_tgt s ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hL_iso s]
    have hu' : ‖u - x s‖ < δ s := by simpa only [Metric.mem_ball, dist_eq_norm] using hu
    exact lt_of_lt_of_le hu' (min_le_right _ _)
  let K : Set (Euc d) := Set.range x
  let U : Set (Euc d) := ⋃ s : ι, Metric.ball (x s) (δ s)
  refine ⟨f, K, U, x, hx_inj, rfl, (Set.finite_range x).isCompact,
    isOpen_iUnion fun s => Metric.isOpen_ball,
    by rintro _ ⟨s, rfl⟩; exact Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hδ_pos s)⟩,
    ?_, ?_, ?_⟩
  · -- `ContMDiffOn ∞ f U`
    intro u hu
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hu
    let e := chartAt (Euc 4) (pts s)
    let g_loc : Euc d → M := fun w => e.symm (e (pts s) + L s (w - x s))
    have haff : ContDiffAt ℝ ∞ (fun w : Euc d => e (pts s) + L s (w - x s)) u :=
      contDiffAt_const.add (((L s).contDiff.contDiffAt).comp u (contDiffAt_id.sub contDiffAt_const))
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ e.symm (e (pts s) + L s (u - x s)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) (pts s))).contMDiffAt
        (e.open_target.mem_nhds (hball_tgt s hs))
    have hg_at : ContMDiffAt (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 4)) ∞ g_loc u :=
      hsymm.comp u haff.contMDiffAt
    have hev : f =ᶠ[𝓝 u] g_loc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with w hw
      exact hf_on_ball s hw
    exact (hg_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  · -- `∀ s, f (x s) = pts s`
    intro s
    rw [hf_on_ball s (Metric.mem_ball_self (hδ_pos s)), sub_self, map_zero, add_zero]
    exact (chartAt (Euc 4) (pts s)).left_inv (mem_chart_source _ (pts s))
  · -- `∀ s, fderiv ℝ (chartAt (Euc 4) (pts s) ∘ f) (x s) = L s`
    intro s
    let e := chartAt (Euc 4) (pts s)
    have hev : (e ∘ f) =ᶠ[𝓝 (x s)] (fun w : Euc d => e (pts s) + L s (w - x s)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos s))] with w hw
      simp only [Function.comp_apply]
      rw [hf_on_ball s hw, e.right_inv (hball_tgt s hw)]
    have hfd : HasFDerivAt (fun w : Euc d => e (pts s) + L s (w - x s)) (L s) (x s) := by
      have h1 := ((L s).hasFDerivAt.comp (x s) ((hasFDerivAt_id (x s)).sub_const (x s))).const_add (e (pts s))
      simpa [ContinuousLinearMap.comp_id] using h1
    exact (hfd.congr_of_eventuallyEq hev).fderiv

/-- Helper: given any `N : ℤ`, `desiredSign N := if 0 < N then 1 else -1` satisfies
`∑ _ : Fin N.natAbs, desiredSign N = N`! -/
private def desiredSign (N : ℤ) : ℤ :=
  if 0 < N then 1 else -1

private lemma desiredSign_eq_pm_one (N : ℤ) : desiredSign N = 1 ∨ desiredSign N = -1 := by
  unfold desiredSign; split_ifs <;> simp

private lemma sum_desiredSign_eq (N : ℤ) :
    (∑ _ : Fin N.natAbs, desiredSign N) = N := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold desiredSign
  rcases lt_trichotomy N 0 with hlt | rfl | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), mul_neg_one]
    have hnat : (N.natAbs : ℤ) = -N := Int.ofNat_natAbs_of_nonpos hlt.le
    linarith
  · simp
  · rw [ite_eq_left hgt, mul_one]
    exact Int.natAbs_of_nonneg hgt.le

/-- Helper: if `s₁, s₂ ∈ {1, -1}` then `s₁ * (s₂ * s₁) = s₂`! -/
private lemma pm_one_mul_cancel {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) :
    s₁ * (s₂ * s₁) = s₂ := by
  rcases h₁ with rfl | rfl <;> ring

private lemma pm_one_mul_pm_one {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

private lemma transverseSign_of_det_eq_pm_one {m₁ m₂ : ℕ} (h : m₁ + m₂ = 4)
    {f₁ : Euc m₁ → Euc 4} {f₂ : Euc m₂ → Euc 4} {x₁ : Euc m₁} {x₂ : Euc m₂} {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hdet : LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap = (s : ℝ)) :
    IsTransverseAt f₁ f₂ x₁ x₂ ∧ transverseSign h f₁ f₂ x₁ x₂ = s := by
  have hne : LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap ≠ 0 := by
    rw [hdet]; rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun _ => (transverseDiffMap_det_ne_zero_iff h f₁ f₂ x₁ x₂).mp hne, ?_⟩
  unfold transverseSign
  rw [hdet]
  rcases hs with rfl | rfl <;> norm_num

/-! ### Part 2D.2 — Window Openness, Nonemptiness, & Open-Slab Inclusion Lemmas on `S.intermediateLevel k` -/

omit [SecondCountableTopology P] in
private lemma isOpen_descendingWindow_onLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) (n : ℕ) :
    IsOpen {z : S.intermediateLevel k | z.1.1 ∈ S.descendingWindow n} := by
  have hr : Continuous (fun z : S.intermediateLevel k => S.r_sm z.1.1) :=
    S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  unfold WallTrappedSelfIndexedStructure.descendingWindow
  split_ifs
  · exact isOpen_lt hr continuous_const
  · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  · exact isOpen_lt hr continuous_const
  · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)

omit [SecondCountableTopology P] in
private lemma isOpen_ascendingWindow_onLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) (m : ℕ) :
    IsOpen {z : S.intermediateLevel k | z.1.1 ∈ S.ascendingWindow m} := by
  have hr : Continuous (fun z : S.intermediateLevel k => S.r_sm z.1.1) :=
    S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  unfold WallTrappedSelfIndexedStructure.ascendingWindow
  split_ifs
  · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  · exact isOpen_lt hr continuous_const
  · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)

omit [SecondCountableTopology P] in
private lemma isOpen_openSlab_onLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (k : Fin 5) (n : ℕ) :
    IsOpen {z : S.intermediateLevel k | z.1 ∈ S.openSlab n} := by
  have hr : Continuous (fun z : S.intermediateLevel k => S.r_sm z.1.1) :=
    S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  cases n with
  | zero => exact isOpen_lt hr continuous_const
  | succ r => exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)

omit [SecondCountableTopology P] in
private lemma exists_intermediateLevel_pt
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) (k : Fin 5) :
    Nonempty (S.intermediateLevel k) := by
  obtain ⟨u, _⟩ := exists_top_pt_above_rsm S hδ_small 0
  obtain ⟨z, _, _⟩ := exists_levelPt_of_top_rsm_interval S hδ_small k u
    (a := S.r_sm (cappedTop U u) - 1) (b := S.r_sm (cappedTop U u) + 1) (by linarith) (by linarith)
  exact ⟨z⟩

omit [SecondCountableTopology P] in
/-- For any odd `n` and any `m` with `|m - n| ≤ 1`, `S.openSlab n ⊆ S.descendingWindow n ∩ S.ascendingWindow m`! -/
private lemma openSlab_odd_subset_desc_inter_asc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n m : ℕ} (hodd : Odd n) (hm : |(m : ℤ) - (n : ℤ)| ≤ 1)
    {w : CappedInterior U} (hw : w ∈ S.openSlab n) :
    w.1 ∈ S.descendingWindow n ∧ w.1 ∈ S.ascendingWindow m := by
  have hn_ne0 : n ≠ 0 := by rcases hodd with ⟨b, rfl⟩; omega
  have hw_desc : w.1 ∈ S.descendingWindow n := by
    have h1 := openSlab_subset_descendingWindow S n hw
    rwa [openWallWindow_descWindow_eq] at h1
  refine ⟨hw_desc, ?_⟩
  have hbounds : S.slabCut (n - 1) < S.r_sm w.1 ∧ S.r_sm w.1 < S.slabCut n := by
    cases hn : n with
    | zero => exact absurd hn hn_ne0
    | succ r =>
      rw [hn] at hw
      exact hw
  rw [abs_le] at hm
  by_cases hmn : m = n
  · subst m
    have h1 := openSlab_subset_ascendingWindow S n hw
    rwa [openWallWindow_ascWindow_eq] at h1
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hm_eq : m = n - 1 := by omega
      subst hm_eq
      have hnot_odd : ¬ Odd (n - 1) := by
        rw [Nat.not_odd_iff_even]; rcases hodd with ⟨b, rfl⟩; exact ⟨b, by omega⟩
      unfold WallTrappedSelfIndexedStructure.ascendingWindow
      rw [ite_eq_right hnot_odd]
      split_ifs with hlt2
      · have hstep := S.slabCut_step (n - 1)
        have h1 : n - 1 + 1 = n := by omega
        rw [h1] at hstep ⊢; exact hbounds.2
      · have h1 : n - 1 + 1 = n := by omega
        have hlt_cut : S.slabCut (n - 1 - 2) < S.slabCut (n - 1) :=
          S.slabCut_strictMono (by omega)
        rw [h1]; exact ⟨lt_trans hlt_cut hbounds.1, hbounds.2⟩
    · have hm_eq : m = n + 1 := by omega
      subst hm_eq
      have hnot_odd : ¬ Odd (n + 1) := by
        rw [Nat.not_odd_iff_even]; rcases hodd with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
      have hge2 : ¬ n + 1 < 2 := by rcases hodd with ⟨b, rfl⟩; omega
      unfold WallTrappedSelfIndexedStructure.ascendingWindow
      rw [ite_eq_right hnot_odd, ite_eq_right hge2]
      have h1 : n + 1 - 2 = n - 1 := by omega
      have hlt_cut : S.slabCut n < S.slabCut (n + 1 + 1) := S.slabCut_strictMono (by omega)
      rw [h1]; exact ⟨hbounds.1, lt_trans hbounds.2 hlt_cut⟩

omit [SecondCountableTopology P] in
/-- For any even `m` and any `n` with `|(m : ℤ) - n| ≤ descRad n`,
`S.openSlab m ⊆ S.descendingWindow n ∩ S.ascendingWindow m`! -/
private lemma openSlab_even_subset_desc_inter_asc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {m n : ℕ} (hevm : Even m) (hn : |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ))
    {w : CappedInterior U} (hw : w ∈ S.openSlab m) :
    w.1 ∈ S.descendingWindow n ∧ w.1 ∈ S.ascendingWindow m := by
  have hw_asc : w.1 ∈ S.ascendingWindow m := by
    have h1 := openSlab_subset_ascendingWindow S m hw
    rwa [openWallWindow_ascWindow_eq] at h1
  refine ⟨?_, hw_asc⟩
  by_cases hnm : n = m
  · subst hnm
    have h1 := openSlab_subset_descendingWindow S n hw
    rwa [openWallWindow_descWindow_eq] at h1
  · have hnot_ev : ¬ Even n := by
      intro hevn
      have h0 : descRad n = 0 := ite_eq_left hevn
      rw [h0, abs_le] at hn; omega
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp hnot_ev
    have h1 : descRad n = 1 := ite_eq_right hnot_ev
    rw [h1, abs_le] at hn
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : n = 1 := by omega
      subst hn1
      unfold WallTrappedSelfIndexedStructure.descendingWindow
      rw [ite_eq_right hnot_ev, ite_eq_left (by omega : 1 < 2)]
      have hlt_cut : S.slabCut 0 < S.slabCut 2 := S.slabCut_strictMono (by omega)
      exact lt_trans hw hlt_cut
    · have hbounds : S.slabCut (m - 1) < S.r_sm w.1 ∧ S.r_sm w.1 < S.slabCut m := by
        cases hm : m with
        | zero => exact absurd hm hm0
        | succ r =>
          rw [hm] at hw
          exact hw
      unfold WallTrappedSelfIndexedStructure.descendingWindow
      rw [ite_eq_right hnot_ev]
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have hn_eq : n = m - 1 := by omega
        subst hn_eq
        split_ifs with hlt2
        · have hlt_cut : S.slabCut m ≤ S.slabCut (m - 1 + 1) := by
            have : m - 1 + 1 = m := by omega
            rw [this]
          exact lt_of_lt_of_le hbounds.2 hlt_cut
        · have h1 : m - 1 + 1 = m := by omega
          have hlt_cut : S.slabCut (m - 1 - 2) < S.slabCut (m - 1) :=
            S.slabCut_strictMono (by omega)
          rw [h1]; exact ⟨lt_trans hlt_cut hbounds.1, hbounds.2⟩
      · have hn_eq : n = m + 1 := by omega
        subst hn_eq
        have hge2 : ¬ m + 1 < 2 := by omega
        rw [ite_eq_right hge2]
        have h1 : m + 1 - 2 = m - 1 := by omega
        have hlt_cut : S.slabCut m < S.slabCut (m + 1 + 1) := S.slabCut_strictMono (by omega)
        rw [h1]; exact ⟨hbounds.1, lt_trans hbounds.2 hlt_cut⟩

/-! ### Part 2D.3 — Level-by-Level Trace Construction Realizing `topMorseInc S` on ALL 5 Levels -/

/-- Level-`k` (`k ∈ {1, 2, 3}`, i.e. `0 < k.1` and `0 < 4 - k.1`) trace realization of `topMorseInc S k`! -/
private lemma exists_levelMid_realizing_topMorseInc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (orientP : SmoothOrientation 4 P)
    (k : Fin 5) (hk_pos : 0 < k.1) (hk_lt4 : 0 < 4 - k.1) :
    let _ := S.intermediateLevelChartedSpace k
    let _ := S.intermediateLevel_isManifold k
    let O := inducedIntermediateLevelOrientation_of_base S orientP k
    ∃ (descMap : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
      (descK descU : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
      (ascMap : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
      (ascK ascU : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))),
      (∀ n i, IsCompact (descK n i)) ∧
      (∀ n i, IsOpen (descU n i)) ∧
      (∀ n i, descK n i ⊆ descU n i) ∧
      (∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap n i) (descU n i)) ∧
      (∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n) ∧
      (∀ m j, IsCompact (ascK m j)) ∧
      (∀ m j, IsOpen (ascU m j)) ∧
      (∀ m j, ascK m j ⊆ ascU m j) ∧
      (∀ m j, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap m j) (ascU m j)) ∧
      (∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m) ∧
      (∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
        IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y) ∧
      (∀ n i m j,
        signedInterCount4D O (by omega) (descMap n i) (ascMap m j) (descK n i) (ascK m j) =
          topMorseInc S k n i m j) := by
  classical
  let _ := S.intermediateLevelChartedSpace k
  let _ := S.intermediateLevel_isManifold k
  let O := inducedIntermediateLevelOrientation_of_base S orientP k
  have hdim : k.1 + (4 - k.1) = 4 := by omega
  obtain ⟨p₀⟩ := exists_intermediateLevel_pt S hδ_small k
  -- Countable slot type for ALL active signed incidences at level `k`!
  let Slot :=
    Σ (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
      (m : {m : ℕ // |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)})
      (j : Fin (S.slabCount ⟨k.1, by omega⟩ m.1)),
      Fin (topMorseInc S k n i m.1 j).natAbs
  let Ω : Slot → Set (S.intermediateLevel k) := fun s =>
    {z | z.1.1 ∈ S.descendingWindow s.1 ∧ z.1.1 ∈ S.ascendingWindow s.2.2.1.1}
  have hΩ_open : ∀ s : Slot, IsOpen (Ω s) := fun s =>
    (isOpen_descendingWindow_onLevel S k s.1).inter (isOpen_ascendingWindow_onLevel S k s.2.2.1.1)
  have hΩ_ne : ∀ s : Slot, (Ω s).Nonempty := fun s => by
    obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small k s.2.2.1.2
      (Nat.pos_of_ne_zero (Fin.pos s.2.1).ne') (Nat.pos_of_ne_zero (Fin.pos s.2.2.2.1).ne')
    exact ⟨z, hz1, hz2⟩
  obtain ⟨pt, hpt_inj, hpt_mem⟩ := exists_injective_points_in_open_family Ω hΩ_open hΩ_ne
  -- For each `(n, i)`, finite descending slot type `DescIdx n i`:
  let DescIdx (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n)) :=
    Σ (m : {m : Finset.Icc (n - 1) (n + 1) // |(m.1 : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)})
      (j : Fin (S.slabCount ⟨k.1, by omega⟩ m.1.1)),
      Fin (topMorseInc S k n i m.1.1 j).natAbs
  let toSlotD {n : ℕ} {i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n)} (s : DescIdx n i) : Slot :=
    ⟨n, i, ⟨s.1.1.1, s.1.2⟩, s.2.1, s.2.2⟩
  have hD_ex : ∀ (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n)),
      ∃ (f : Euc k.1 → S.intermediateLevel k) (K U : Set (Euc k.1)) (x : DescIdx n i → Euc k.1),
        Function.Injective x ∧ K = Set.range x ∧ IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ f U ∧
        (∀ s, f (x s) = pt (toSlotD s)) ∧
        (∀ s, fderiv ℝ (chartAt (Euc 4) (pt (toSlotD s)) ∘ f) (x s) = inlEuc hdim) := fun n i =>
    exists_localAffinePatchMap p₀ hk_pos (fun s : DescIdx n i => pt (toSlotD s))
      (fun _ => inlEuc hdim) (fun _ v => inlEuc_norm hdim v)
  choose descMap descK descU xD hxD_inj hdescK_eq hdescK_cpt hdescU_open hdescK_sub
    hdesc_sm hdesc_val hdesc_fd using hD_ex
  -- For each `(m, j)`, finite ascending slot type `AscIdx m j`:
  let AscIdx (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)) :=
    Σ (n : {n : Finset.Icc (m - 1) (m + 1) // |(m : ℤ) - (n.1 : ℤ)| ≤ (descRad n.1 : ℤ)})
      (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n.1.1)),
      Fin (topMorseInc S k n.1.1 i m j).natAbs
  let toSlotA {m : ℕ} {j : Fin (S.slabCount ⟨k.1, by omega⟩ m)} (s : AscIdx m j) : Slot :=
    ⟨s.1.1.1, s.2.1, ⟨m, s.1.2⟩, j, s.2.2⟩
  let sgnA {m : ℕ} {j : Fin (S.slabCount ⟨k.1, by omega⟩ m)} (s : AscIdx m j) : ℤ :=
    desiredSign (topMorseInc S k s.1.1.1 s.2.1 m j) *
      O.chartSign (chartAt (Euc 4) (pt (toSlotA s))) (pt (toSlotA s))
  have hsgnA_pm : ∀ {m : ℕ} {j : Fin (S.slabCount ⟨k.1, by omega⟩ m)} (s : AscIdx m j),
      sgnA s = 1 ∨ sgnA s = -1 := fun s =>
    pm_one_mul_pm_one (desiredSign_eq_pm_one _)
      (O.chartSign_eq_pm_one _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _
        (mem_chart_source _ _))
  have hA_ex : ∀ (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)),
      ∃ (f : Euc (4 - k.1) → S.intermediateLevel k) (K U : Set (Euc (4 - k.1))) (y : AscIdx m j → Euc (4 - k.1)),
        Function.Injective y ∧ K = Set.range y ∧ IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ f U ∧
        (∀ s, f (y s) = pt (toSlotA s)) ∧
        (∀ s, fderiv ℝ (chartAt (Euc 4) (pt (toSlotA s)) ∘ f) (y s) =
          (inrEuc hdim).comp (flipFirstCLM (4 - k.1) hk_lt4 (sgnA s))) := fun m j =>
    exists_localAffinePatchMap p₀ hk_lt4 (fun s : AscIdx m j => pt (toSlotA s))
      (fun s => (inrEuc hdim).comp (flipFirstCLM (4 - k.1) hk_lt4 (sgnA s)))
      (fun s v => by rw [ContinuousLinearMap.comp_apply, inrEuc_norm, flipFirstCLM_norm _ _ (hsgnA_pm s)])
  choose ascMap ascK ascU yA hyA_inj hascK_eq hascK_cpt hascU_open hascK_sub
    hasc_sm hasc_val hasc_fd using hA_ex
  -- Trapping & Transversality & Exact Signed Intersection Count!
  have hdesc_trap : ∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n := by
    intro n i x hx
    rw [hdescK_eq n i] at hx; rcases hx with ⟨s, rfl⟩
    rw [hdesc_val n i s]; exact (hpt_mem (toSlotD s)).1
  have hasc_trap : ∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m := by
    intro m j y hy
    rw [hascK_eq m j] at hy; rcases hy with ⟨s, rfl⟩
    rw [hasc_val m j s]; exact (hpt_mem (toSlotA s)).2
  have hpair_props : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      descMap n i x = ascMap m j y →
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y ∧
      manifoldTransverseSign O hdim (descMap n i) (ascMap m j) x y =
        desiredSign (topMorseInc S k n i m j) := by
    intro n i m j x hx y hy hEq
    rw [hdescK_eq n i] at hx; rcases hx with ⟨sD, rfl⟩
    rw [hascK_eq m j] at hy; rcases hy with ⟨sA, rfl⟩
    rw [hdesc_val n i sD, hasc_val m j sA] at hEq
    have hslot : toSlotD sD = toSlotA sA := hpt_inj hEq
    have hpt_eq : pt (toSlotD sD) = pt (toSlotA sA) := congrArg pt hslot
    have hfdD : fderiv ℝ (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ descMap n i) (xD n i sD) = inlEuc hdim := by
      rw [hdesc_val n i sD]; exact hdesc_fd n i sD
    have hfdA : fderiv ℝ (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ ascMap m j) (yA m j sA) =
        (inrEuc hdim).comp (flipFirstCLM (4 - k.1) hk_lt4 (sgnA sA)) := by
      rw [hdesc_val n i sD, hpt_eq]; exact hasc_fd m j sA
    have hdet : LinearMap.det (transverseDiffMap hdim
        (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ descMap n i)
        (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ ascMap m j)
        (xD n i sD) (yA m j sA)).toLinearMap = (sgnA sA : ℝ) := by
      unfold transverseDiffMap
      rw [hfdD, hfdA]
      exact det_transverse_right_flip hdim hk_lt4 (sgnA sA)
    obtain ⟨htr_e, hsign_e⟩ := transverseSign_of_det_eq_pm_one hdim (hsgnA_pm sA) hdet
    have htr_m : IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) (xD n i sD) (yA m j sA) :=
      fun hxy => htr_e (congrArg (chartAt (Euc 4) (descMap n i (xD n i sD))) hxy)
    refine ⟨htr_m, ?_⟩
    unfold manifoldTransverseSign
    dsimp only
    rw [hsign_e, hdesc_val n i sD, hpt_eq]
    have hinc_eq : topMorseInc S k sA.1.1.1 sA.2.1 m j = topMorseInc S k n i m j := by
      rcases sA with ⟨⟨⟨n', hn'I⟩, hn'rad⟩, i', tA⟩
      dsimp only [toSlotD, toSlotA] at hslot
      rcases Sigma.mk.inj_iff.mp hslot with ⟨hn_eq, hrest⟩
      subst hn_eq
      rcases Sigma.mk.inj_iff.mp (eq_of_heq hrest) with ⟨hi_eq, _⟩
      subst hi_eq
      rfl
    dsimp only [sgnA]
    rw [hinc_eq]
    exact pm_one_mul_cancel (O.chartSign_eq_pm_one _
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _ (mem_chart_source _ _))
  have htr : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y := fun n i m j x hx y hy hEq =>
    (hpair_props n i m j x hx y hy hEq).1 hEq
  refine ⟨descMap, descK, descU, ascMap, ascK, ascU,
    hdescK_cpt, hdescU_open, hdescK_sub, hdesc_sm, hdesc_trap,
    hascK_cpt, hascU_open, hascK_sub, hasc_sm, hasc_trap, htr, ?_⟩
  intro n i m j
  let _ : Fintype (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) :=
    fintypeInterPair hdim (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
      (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)
  rw [signedInterCount4D_eq_sum hdim O (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
    (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)]
  by_cases hrad : |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)
  · have hmI : m ∈ Finset.Icc (n - 1) (n + 1) := by
      have h1 := descRad_le_one n; rw [abs_le] at hrad; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnI : n ∈ Finset.Icc (m - 1) (m + 1) := by
      have h1 := descRad_le_one n; rw [abs_le] at hrad; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let toPair : Fin (topMorseInc S k n i m j).natAbs →
        InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j) := fun t =>
      let sD : DescIdx n i := ⟨⟨⟨m, hmI⟩, hrad⟩, j, t⟩
      let sA : AscIdx m j := ⟨⟨⟨n, hnI⟩, hrad⟩, i, t⟩
      ⟨(xD n i sD, yA m j sA),
        ⟨by rw [hdescK_eq n i]; exact ⟨sD, rfl⟩,
         by rw [hascK_eq m j]; exact ⟨sA, rfl⟩,
         by rw [hdesc_val n i sD, hasc_val m j sA]⟩⟩
    have htoPair_bij : Function.Bijective toPair := by
      constructor
      · intro t₁ t₂ hEq
        have hxEq : xD n i ⟨⟨⟨m, hmI⟩, hrad⟩, j, t₁⟩ = xD n i ⟨⟨⟨m, hmI⟩, hrad⟩, j, t₂⟩ :=
          congrArg (fun p => p.1.1) hEq
        have hsEq := hxD_inj n i hxEq
        rcases Sigma.mk.inj_iff.mp hsEq with ⟨_, h1⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h1) with ⟨_, h2⟩
        exact eq_of_heq h2
      · intro p
        have hx : p.1.1 ∈ Set.range (xD n i) := by rw [← hdescK_eq n i]; exact p.2.1
        have hy : p.1.2 ∈ Set.range (yA m j) := by rw [← hascK_eq m j]; exact p.2.2.1
        rcases hx with ⟨⟨⟨⟨m', hm'I⟩, hm'rad⟩, j', tD⟩, hxEq⟩
        rcases hy with ⟨⟨⟨⟨n', hn'I⟩, hn'rad⟩, i', tA⟩, hyEq⟩
        have hslot : toSlotD (⟨⟨⟨m', hm'I⟩, hm'rad⟩, j', tD⟩ : DescIdx n i) =
            toSlotA (⟨⟨⟨n', hn'I⟩, hn'rad⟩, i', tA⟩ : AscIdx m j) := hpt_inj (by
          rw [← hdesc_val n i, ← hasc_val m j, hxEq, hyEq]; exact p.2.2.2)
        dsimp only [toSlotD, toSlotA] at hslot
        rcases Sigma.mk.inj_iff.mp hslot with ⟨hn_eq, h1⟩
        subst hn_eq
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h1) with ⟨hi_eq, h2⟩
        subst hi_eq
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h2) with ⟨hm_sub, h3⟩
        have hm_eq : m' = m := congrArg Subtype.val hm_sub
        subst hm_eq
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h3) with ⟨hj_eq, h4⟩
        subst hj_eq
        have ht_eq : tD = tA := eq_of_heq h4
        subst ht_eq
        refine ⟨tD, Subtype.ext (Prod.ext hxEq hyEq)⟩
    let eqv := Equiv.ofBijective toPair htoPair_bij
    exact (Fintype.sum_equiv eqv (fun _ => desiredSign (topMorseInc S k n i m j))
      (fun p => manifoldTransverseSign O hdim (descMap n i) (ascMap m j) p.1.1 p.1.2)
      (fun t => (hpair_props n i m j _ (eqv t).2.1 _ (eqv t).2.2.1 (eqv t).2.2.2).2.symm)).symm.trans
      (sum_desiredSign_eq (topMorseInc S k n i m j))
  · have hzero : topMorseInc S k n i m j = 0 :=
      topMorseInc_eq_zero_of_outside_descRad S k i j (not_le.mp hrad)
    rw [hzero]
    have hEmpty : IsEmpty (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) := ⟨fun p => by
      have hx : p.1.1 ∈ Set.range (xD n i) := by rw [← hdescK_eq n i]; exact p.2.1
      have hy : p.1.2 ∈ Set.range (yA m j) := by rw [← hascK_eq m j]; exact p.2.2.1
      have hslot : toSlotD hx.choose = toSlotA hy.choose := hpt_inj (by
        rw [← hdesc_val n i hx.choose, ← hasc_val m j hy.choose, hx.choose_spec, hy.choose_spec]; exact p.2.2.2)
      have hm_eq : hx.choose.1.1.1 = m := congrArg (fun s : Slot => s.2.2.1.1) hslot
      exact hrad (hm_eq ▸ hx.choose.1.2)⟩
    exact Fintype.sum_empty _

/-- Level-`0` (`k = 0`, `m₁ = 0`, `m₂ = 4`) trace realization of `topMorseInc S 0`! -/
private lemma exists_level0_realizing_topMorseInc [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (orientP : SmoothOrientation 4 P) :
    let _ := S.intermediateLevelChartedSpace 0
    let _ := S.intermediateLevel_isManifold 0
    let O := inducedIntermediateLevelOrientation_of_base S orientP 0
    ∃ (descMap : ∀ n : ℕ, Fin (S.slabCount 1 n) → Euc 0 → S.intermediateLevel 0)
      (descK descU : ∀ n : ℕ, Fin (S.slabCount 1 n) → Set (Euc 0))
      (ascMap : ∀ m : ℕ, Fin (S.slabCount 0 m) → Euc 4 → S.intermediateLevel 0)
      (ascK ascU : ∀ m : ℕ, Fin (S.slabCount 0 m) → Set (Euc 4)),
      (∀ n i, IsCompact (descK n i)) ∧
      (∀ n i, IsOpen (descU n i)) ∧
      (∀ n i, descK n i ⊆ descU n i) ∧
      (∀ n i, ContMDiffOn (𝓘(ℝ, Euc 0)) (𝓘(ℝ, Euc 4)) ∞ (descMap n i) (descU n i)) ∧
      (∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n) ∧
      (∀ m j, IsCompact (ascK m j)) ∧
      (∀ m j, IsOpen (ascU m j)) ∧
      (∀ m j, ascK m j ⊆ ascU m j) ∧
      (∀ m j, ContMDiffOn (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ (ascMap m j) (ascU m j)) ∧
      (∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m) ∧
      (∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
        IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y) ∧
      (∀ n i m j,
        signedInterCount4D O (by omega) (descMap n i) (ascMap m j) (descK n i) (ascK m j) =
          topMorseInc S 0 n i m j) := by
  classical
  let _ := S.intermediateLevelChartedSpace 0
  let _ := S.intermediateLevel_isManifold 0
  let O := inducedIntermediateLevelOrientation_of_base S orientP 0
  have hdim : 0 + 4 = 4 := rfl
  obtain ⟨p₀⟩ := exists_intermediateLevel_pt S hδ_small 0
  obtain ⟨_, hup⟩ := exists_wallTrapped_flowed_spheres_on_intermediateLevel S 0
  -- Active index-1 handles `(n, i)`: those with at least one nearby index-0 handle `m` (`|m - n| ≤ descRad n`)!
  let Active (n : ℕ) : Prop :=
    ∃ m : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) ∧ 0 < S.slabCount 0 m
  -- For EVERY active `(n, i)`, construct a nonempty open set `Ω₀ n ⊆ M` contained in
  -- `S.descendingWindow n ∩ S.ascendingWindow m` for EVERY `m` with `|m - n| ≤ descRad n` and `0 < S.slabCount 0 m`!
  have hΩ_ex : ∀ (p : {p : Σ n : ℕ, Fin (S.slabCount 1 n) // Active p.1}),
      ∃ Ω : Set (S.intermediateLevel 0), IsOpen Ω ∧ Ω.Nonempty ∧
        ∀ z ∈ Ω, z.1.1 ∈ S.descendingWindow p.1.1 ∧
          ∀ m : ℕ, |(m : ℤ) - (p.1.1 : ℤ)| ≤ (descRad p.1.1 : ℤ) → 0 < S.slabCount 0 m →
            z.1.1 ∈ S.ascendingWindow m := by
    rintro ⟨⟨n, i⟩, hact⟩
    dsimp only at hact ⊢
    have hn_pos : 0 < S.slabCount 1 n := Fin.pos i
    by_cases hevn : Even n
    · have h0 : descRad n = 0 := ite_eq_left hevn
      rcases hact with ⟨m0, hm0_rad, hm0_pos⟩
      have hm0_eq : m0 = n := by rw [h0, abs_le] at hm0_rad; omega
      subst m0
      refine ⟨{z | z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow n},
        (isOpen_descendingWindow_onLevel S 0 n).inter (isOpen_ascendingWindow_onLevel S 0 n), ?_, ?_⟩
      · obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small 0
          (show |(n : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) by simp) hn_pos hm0_pos
        exact ⟨z, hz1, hz2⟩
      · intro z hz
        refine ⟨hz.1, fun m hm_rad _ => ?_⟩
        have hm_eq : m = n := by rw [h0, abs_le] at hm_rad; omega
        subst m; exact hz.2
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hevn
      have hn_ge1 : 1 ≤ n := by rcases hodd with ⟨b, rfl⟩; omega
      have h1 : descRad n = 1 := ite_eq_right hevn
      by_cases hprev : 0 < S.slabCount 0 (n - 1)
      · refine ⟨{z | z.1 ∈ S.openSlab n}, isOpen_openSlab_onLevel S 0 n, ?_, ?_⟩
        · obtain ⟨z, hz⟩ := exists_levelPt_in_openSlab_zero S hδ_small hodd hprev
          exact ⟨z, hz⟩
        · intro z hz
          have hsub : ∀ m : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) →
              z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow m :=
            fun m hm_rad => openSlab_odd_subset_desc_inter_asc S hodd (by rwa [h1] at hm_rad) hz
          exact ⟨(hsub n (by simp)).1, fun m hm_rad _ => (hsub m hm_rad).2⟩
      · by_cases hcur : 0 < S.slabCount 0 n
        · refine ⟨{z | z.1 ∈ S.openSlab n}, isOpen_openSlab_onLevel S 0 n, ?_, ?_⟩
          · let q := critPt S 0 n ⟨0, hcur⟩
            obtain ⟨τ, U_τ, _, hK_sub, _, _, htr⟩ := hup n q (critPt_mem_slabCritSet S 0 n ⟨0, hcur⟩)
            have hz_asc : (τ 0 0).1.1 ∈ S.ascendingWindow n := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
            have hz_open : (τ 0 0).1 ∈ S.openSlab n := by
              unfold WallTrappedSelfIndexedStructure.ascendingWindow at hz_asc
              rw [ite_eq_left hodd] at hz_asc
              have hn0 : n ≠ 0 := by omega
              cases n with
              | zero => exact absurd rfl hn0
              | succ r => exact hz_asc
            exact ⟨τ 0 0, hz_open⟩
          · intro z hz
            have hsub : ∀ m : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) →
                z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow m :=
              fun m hm_rad => openSlab_odd_subset_desc_inter_asc S hodd (by rwa [h1] at hm_rad) hz
            exact ⟨(hsub n (by simp)).1, fun m hm_rad _ => (hsub m hm_rad).2⟩
        · -- Only `m = n + 1` can have `0 < S.slabCount 0 m`!
          rcases hact with ⟨m0, hm0_rad, hm0_pos⟩
          have hm0_eq : m0 = n + 1 := by
            rw [h1, abs_le] at hm0_rad
            have hne1 : m0 ≠ n - 1 := fun h => hprev (h ▸ hm0_pos)
            have hne2 : m0 ≠ n := fun h => hcur (h ▸ hm0_pos)
            omega
          subst m0
          refine ⟨{z | z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow (n + 1)},
            (isOpen_descendingWindow_onLevel S 0 n).inter (isOpen_ascendingWindow_onLevel S 0 (n + 1)), ?_, ?_⟩
          · obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small 0 hm0_rad hn_pos hm0_pos
            exact ⟨z, hz1, hz2⟩
          · intro z hz
            refine ⟨hz.1, fun m hm_rad hm_pos => ?_⟩
            have hm_eq : m = n + 1 := by
              rw [h1, abs_le] at hm_rad
              have hne1 : m ≠ n - 1 := fun h => hprev (h ▸ hm_pos)
              have hne2 : m ≠ n := fun h => hcur (h ▸ hm_pos)
              omega
            rw [hm_eq]; exact hz.2
  choose Ω₀ hΩ₀_open hΩ₀_ne hΩ₀_sub using hΩ_ex
  obtain ⟨pt, hpt_inj, hpt_mem⟩ := exists_injective_points_in_open_family Ω₀ hΩ₀_open hΩ₀_ne
  -- Define descending 0-maps: active `(n, i)` maps `0 ↦ pt ⟨⟨n, i⟩, hact⟩` on `K = {0}`, `U = univ`; inactive has `K = U = ∅`!
  let descMap : ∀ n : ℕ, Fin (S.slabCount 1 n) → Euc 0 → S.intermediateLevel 0 := fun n i _ =>
    if h : Active n then pt ⟨⟨n, i⟩, h⟩ else p₀
  let descK : ∀ n : ℕ, Fin (S.slabCount 1 n) → Set (Euc 0) := fun n _ =>
    if Active n then {(0 : Euc 0)} else ∅
  let descU : ∀ n : ℕ, Fin (S.slabCount 1 n) → Set (Euc 0) := fun n _ =>
    if Active n then Set.univ else ∅
  -- For each `(m, j)`, finite ascending slot type `AscIdx₀ m j`:
  let AscIdx₀ (m : ℕ) (j : Fin (S.slabCount 0 m)) :=
    Σ (n : {n : Finset.Icc (m - 1) (m + 1) // |(m : ℤ) - (n.1 : ℤ)| ≤ (descRad n.1 : ℤ)})
      (i : Fin (S.slabCount 1 n.1.1)),
      Fin (topMorseInc S 0 n.1.1 i m j).natAbs
  have hact_of_slot : ∀ {m : ℕ} {j : Fin (S.slabCount 0 m)} (s : AscIdx₀ m j), Active s.1.1.1 :=
    fun {m} {j} s => ⟨m, s.1.2, Fin.pos j⟩
  let ptA {m : ℕ} {j : Fin (S.slabCount 0 m)} (s : AscIdx₀ m j) : S.intermediateLevel 0 :=
    pt ⟨⟨s.1.1.1, s.2.1⟩, hact_of_slot s⟩
  let sgnA {m : ℕ} {j : Fin (S.slabCount 0 m)} (s : AscIdx₀ m j) : ℤ :=
    desiredSign (topMorseInc S 0 s.1.1.1 s.2.1 m j) *
      O.chartSign (chartAt (Euc 4) (ptA s)) (ptA s)
  have hsgnA_pm : ∀ {m : ℕ} {j : Fin (S.slabCount 0 m)} (s : AscIdx₀ m j),
      sgnA s = 1 ∨ sgnA s = -1 := fun s =>
    pm_one_mul_pm_one (desiredSign_eq_pm_one _)
      (O.chartSign_eq_pm_one _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _
        (mem_chart_source _ _))
  have hA_ex : ∀ (m : ℕ) (j : Fin (S.slabCount 0 m)),
      ∃ (f : Euc 4 → S.intermediateLevel 0) (K U : Set (Euc 4)) (y : AscIdx₀ m j → Euc 4),
        Function.Injective y ∧ K = Set.range y ∧ IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ f U ∧
        (∀ s, f (y s) = ptA s) ∧
        (∀ s, fderiv ℝ (chartAt (Euc 4) (ptA s) ∘ f) (y s) =
          (inrEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnA s))) := fun m j =>
    exists_localAffinePatchMap p₀ (by omega : 0 < 4) (fun s : AscIdx₀ m j => ptA s)
      (fun s => (inrEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnA s)))
      (fun s v => by rw [ContinuousLinearMap.comp_apply, inrEuc_norm, flipFirstCLM_norm _ _ (hsgnA_pm s)])
  choose ascMap ascK ascU yA hyA_inj hascK_eq hascK_cpt hascU_open hascK_sub
    hasc_sm hasc_val hasc_fd using hA_ex
  have hdescK_cpt : ∀ n i, IsCompact (descK n i) := fun n i => by
    dsimp only [descK]; split_ifs
    · exact isCompact_singleton
    · exact isCompact_empty
  have hdescU_open : ∀ n i, IsOpen (descU n i) := fun n i => by
    dsimp only [descU]; split_ifs
    · exact isOpen_univ
    · exact isOpen_empty
  have hdescK_sub : ∀ n i, descK n i ⊆ descU n i := fun n i => by
    dsimp only [descK, descU]; split_ifs
    · exact Set.subset_univ _
    · exact Subset.rfl
  have hdesc_sm : ∀ n i, ContMDiffOn (𝓘(ℝ, Euc 0)) (𝓘(ℝ, Euc 4)) ∞ (descMap n i) (descU n i) := fun n i =>
    contMDiffOn_const
  have hdesc_trap : ∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n := by
    intro n i x hx
    dsimp only [descK] at hx; split_ifs at hx with hact
    · dsimp only [descMap]; rw [dite_eq_left hact]
      exact (hΩ₀_sub ⟨⟨n, i⟩, hact⟩ _ (hpt_mem ⟨⟨n, i⟩, hact⟩)).1
    · exact False.elim hx
  have hasc_trap : ∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m := by
    intro m j y hy
    rw [hascK_eq m j] at hy; rcases hy with ⟨s, rfl⟩
    rw [hasc_val m j s]
    exact (hΩ₀_sub ⟨⟨s.1.1.1, s.2.1⟩, hact_of_slot s⟩ _ (hpt_mem _)).2 m s.1.2 (Fin.pos j)
  have hpair_props : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      descMap n i x = ascMap m j y →
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y ∧
      manifoldTransverseSign O hdim (descMap n i) (ascMap m j) x y =
        desiredSign (topMorseInc S 0 n i m j) := by
    intro n i m j x hx y hy hEq
    dsimp only [descK] at hx; split_ifs at hx with hact
    · rw [hascK_eq m j] at hy; rcases hy with ⟨sA, rfl⟩
      have hdesc_eq : descMap n i x = pt ⟨⟨n, i⟩, hact⟩ := by dsimp only [descMap]; exact dite_eq_left hact
      rw [hdesc_eq, hasc_val m j sA] at hEq
      have hni_sub : (⟨⟨n, i⟩, hact⟩ : {p : Σ n : ℕ, Fin (S.slabCount 1 n) // Active p.1}) =
          ⟨⟨sA.1.1.1, sA.2.1⟩, hact_of_slot sA⟩ := hpt_inj hEq
      have hfdD : fderiv ℝ (chartAt (Euc 4) (descMap n i x) ∘ descMap n i) x = inlEuc hdim := by
        ext u; have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0; simp
      have hfdA : fderiv ℝ (chartAt (Euc 4) (descMap n i x) ∘ ascMap m j) (yA m j sA) =
          (inrEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnA sA)) := by
        rw [hdesc_eq, hEq]; exact hasc_fd m j sA
      have hdet : LinearMap.det (transverseDiffMap hdim
          (chartAt (Euc 4) (descMap n i x) ∘ descMap n i)
          (chartAt (Euc 4) (descMap n i x) ∘ ascMap m j)
          x (yA m j sA)).toLinearMap = (sgnA sA : ℝ) := by
        unfold transverseDiffMap
        rw [hfdD, hfdA]
        exact det_transverse_right_flip hdim (by omega) (sgnA sA)
      obtain ⟨htr_e, hsign_e⟩ := transverseSign_of_det_eq_pm_one hdim (hsgnA_pm sA) hdet
      refine ⟨fun hxy => htr_e (congrArg (chartAt (Euc 4) (descMap n i x)) hxy), ?_⟩
      unfold manifoldTransverseSign
      dsimp only
      rw [hsign_e, hdesc_eq, hEq]
      have hinc_eq : topMorseInc S 0 sA.1.1.1 sA.2.1 m j = topMorseInc S 0 n i m j := by
        have hp_eq : (⟨n, i⟩ : Σ r, Fin (S.slabCount 1 r)) = ⟨sA.1.1.1, sA.2.1⟩ := congrArg Subtype.val hni_sub
        rcases sA with ⟨⟨⟨n', _⟩, _⟩, i', _⟩
        rcases Sigma.mk.inj_iff.mp hp_eq with ⟨hn_eq, hi_heq⟩
        subst hn_eq
        rw [eq_of_heq hi_heq]
      dsimp only [sgnA]; rw [hinc_eq]
      exact pm_one_mul_cancel (O.chartSign_eq_pm_one _
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _ (mem_chart_source _ _))
    · exact False.elim hx
  have htr : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y := fun n i m j x hx y hy hEq =>
    (hpair_props n i m j x hx y hy hEq).1 hEq
  refine ⟨descMap, descK, descU, ascMap, ascK, ascU,
    hdescK_cpt, hdescU_open, hdescK_sub, hdesc_sm, hdesc_trap,
    hascK_cpt, hascU_open, hascK_sub, hasc_sm, hasc_trap, htr, ?_⟩
  intro n i m j
  let _ : Fintype (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) :=
    fintypeInterPair hdim (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
      (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)
  rw [signedInterCount4D_eq_sum hdim O (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
    (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)]
  by_cases hrad : |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)
  · have hact : Active n := ⟨m, hrad, Fin.pos j⟩
    have hnI : n ∈ Finset.Icc (m - 1) (m + 1) := by
      have h1 := descRad_le_one n; rw [abs_le] at hrad; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let toPair : Fin (topMorseInc S 0 n i m j).natAbs →
        InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j) := fun t =>
      let sA : AscIdx₀ m j := ⟨⟨⟨n, hnI⟩, hrad⟩, i, t⟩
      ⟨(0, yA m j sA),
        ⟨by dsimp only [descK]; rw [ite_eq_left hact]; rfl,
         by rw [hascK_eq m j]; exact ⟨sA, rfl⟩,
         by dsimp only [descMap]; rw [dite_eq_left hact, hasc_val m j sA]⟩⟩
    have htoPair_bij : Function.Bijective toPair := by
      constructor
      · intro t₁ t₂ hEq
        have hyEq : yA m j ⟨⟨⟨n, hnI⟩, hrad⟩, i, t₁⟩ = yA m j ⟨⟨⟨n, hnI⟩, hrad⟩, i, t₂⟩ :=
          congrArg (fun p => p.1.2) hEq
        have hsEq := hyA_inj m j hyEq
        rcases Sigma.mk.inj_iff.mp hsEq with ⟨_, h1⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h1) with ⟨_, h2⟩
        exact eq_of_heq h2
      · intro p
        have hy : p.1.2 ∈ Set.range (yA m j) := by rw [← hascK_eq m j]; exact p.2.2.1
        rcases hy with ⟨⟨⟨⟨n', hn'I⟩, hn'rad⟩, i', tA⟩, hyEq⟩
        have hdesc_eq : descMap n i p.1.1 = pt ⟨⟨n, i⟩, hact⟩ := by
          dsimp only [descMap]; exact dite_eq_left hact
        have hni_sub : (⟨⟨n, i⟩, hact⟩ : {p : Σ r : ℕ, Fin (S.slabCount 1 r) // Active p.1}) =
            ⟨⟨n', i'⟩, hact_of_slot (⟨⟨⟨n', hn'I⟩, hn'rad⟩, i', tA⟩ : AscIdx₀ m j)⟩ := hpt_inj (by
          rw [← hdesc_eq, p.2.2.2, ← hyEq, hasc_val m j])
        have hp_eq : (⟨n, i⟩ : Σ r, Fin (S.slabCount 1 r)) = ⟨n', i'⟩ := congrArg Subtype.val hni_sub
        rcases Sigma.mk.inj_iff.mp hp_eq with ⟨hn_eq, hi_heq⟩
        subst hn_eq
        have hi_eq : i = i' := eq_of_heq hi_heq
        subst hi_eq
        refine ⟨tA, Subtype.ext (Prod.ext (Subsingleton.elim _ _) hyEq)⟩
    let eqv := Equiv.ofBijective toPair htoPair_bij
    exact (Fintype.sum_equiv eqv (fun _ => desiredSign (topMorseInc S 0 n i m j))
      (fun p => manifoldTransverseSign O hdim (descMap n i) (ascMap m j) p.1.1 p.1.2)
      (fun t => (hpair_props n i m j _ (eqv t).2.1 _ (eqv t).2.2.1 (eqv t).2.2.2).2.symm)).symm.trans
      (sum_desiredSign_eq (topMorseInc S 0 n i m j))
  · have hzero : topMorseInc S 0 n i m j = 0 :=
      topMorseInc_eq_zero_of_outside_descRad S 0 i j (not_le.mp hrad)
    rw [hzero]
    have hEmpty : IsEmpty (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) := ⟨fun p => by
      have hx := p.2.1; dsimp only [descK] at hx; split_ifs at hx with hact
      · have hy : p.1.2 ∈ Set.range (yA m j) := by rw [← hascK_eq m j]; exact p.2.2.1
        rcases hy with ⟨sA, hsA⟩
        have hdesc_eq : descMap n i p.1.1 = pt ⟨⟨n, i⟩, hact⟩ := by dsimp only [descMap]; exact dite_eq_left hact
        have hni_sub : (⟨⟨n, i⟩, hact⟩ : {p : Σ n : ℕ, Fin (S.slabCount 1 n) // Active p.1}) =
            ⟨⟨sA.1.1.1, sA.2.1⟩, hact_of_slot sA⟩ := hpt_inj (by
          rw [← hdesc_eq, p.2.2.2, ← hsA, hasc_val m j sA])
        have hn_eq : n = sA.1.1.1 := congrArg (fun q => q.1.1) hni_sub
        exact hrad (hn_eq.symm ▸ sA.1.2)
      · exact False.elim hx⟩
    exact Fintype.sum_empty _

/-- Level-`4` (`k = 4`, `m₁ = 4`, `m₂ = 0`) trace realization of `topMorseInc S 4`! -/
private lemma exists_level4_realizing_topMorseInc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (orientP : SmoothOrientation 4 P) :
    let _ := S.intermediateLevelChartedSpace 4
    let _ := S.intermediateLevel_isManifold 4
    let O := inducedIntermediateLevelOrientation_of_base S orientP 4
    ∃ (descMap : ∀ n : ℕ, Fin (S.slabCount 5 n) → Euc 4 → S.intermediateLevel 4)
      (descK descU : ∀ n : ℕ, Fin (S.slabCount 5 n) → Set (Euc 4))
      (ascMap : ∀ m : ℕ, Fin (S.slabCount 4 m) → Euc 0 → S.intermediateLevel 4)
      (ascK ascU : ∀ m : ℕ, Fin (S.slabCount 4 m) → Set (Euc 0)),
      (∀ n i, IsCompact (descK n i)) ∧
      (∀ n i, IsOpen (descU n i)) ∧
      (∀ n i, descK n i ⊆ descU n i) ∧
      (∀ n i, ContMDiffOn (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ (descMap n i) (descU n i)) ∧
      (∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n) ∧
      (∀ m j, IsCompact (ascK m j)) ∧
      (∀ m j, IsOpen (ascU m j)) ∧
      (∀ m j, ascK m j ⊆ ascU m j) ∧
      (∀ m j, ContMDiffOn (𝓘(ℝ, Euc 0)) (𝓘(ℝ, Euc 4)) ∞ (ascMap m j) (ascU m j)) ∧
      (∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m) ∧
      (∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
        IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y) ∧
      (∀ n i m j,
        signedInterCount4D O (by omega) (descMap n i) (ascMap m j) (descK n i) (ascK m j) =
          topMorseInc S 4 n i m j) := by
  classical
  let _ := S.intermediateLevelChartedSpace 4
  let _ := S.intermediateLevel_isManifold 4
  let O := inducedIntermediateLevelOrientation_of_base S orientP 4
  have hdim : 4 + 0 = 4 := rfl
  obtain ⟨p₀⟩ := exists_intermediateLevel_pt S hδ_small 4
  obtain ⟨hdn, _⟩ := exists_wallTrapped_flowed_spheres_on_intermediateLevel S 4
  -- Active index-4 handles `(m, j)`: those hit by at least one nearby index-5 handle `n` (`|m - n| ≤ descRad n`)!
  let Active (m : ℕ) : Prop :=
    ∃ n : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) ∧ 0 < S.slabCount 5 n
  have hΩ_ex : ∀ (p : {p : Σ m : ℕ, Fin (S.slabCount 4 m) // Active p.1}),
      ∃ Ω : Set (S.intermediateLevel 4), IsOpen Ω ∧ Ω.Nonempty ∧
        ∀ z ∈ Ω, z.1.1 ∈ S.ascendingWindow p.1.1 ∧
          ∀ n : ℕ, |(p.1.1 : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) → 0 < S.slabCount 5 n →
            z.1.1 ∈ S.descendingWindow n := by
    rintro ⟨⟨m, j⟩, hact⟩
    dsimp only at hact ⊢
    have hm_pos : 0 < S.slabCount 4 m := Fin.pos j
    by_cases hevm : Even m
    · by_cases hm0 : m = 0
      · subst hm0
        by_cases h0 : 0 < S.slabCount 5 0
        · refine ⟨{z | z.1 ∈ S.openSlab 0}, isOpen_openSlab_onLevel S 4 0, ?_, ?_⟩
          · let p := critPt S 5 0 ⟨0, h0⟩
            obtain ⟨σ, U_σ, _, hK_sub, _, _, htr⟩ := hdn 0 p (critPt_mem_slabCritSet S 5 0 ⟨0, h0⟩)
            have hz_desc : (σ 0 0).1.1 ∈ S.descendingWindow 0 := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
            have hz_open : (σ 0 0).1 ∈ S.openSlab 0 := by
              unfold WallTrappedSelfIndexedStructure.descendingWindow at hz_desc
              rw [ite_eq_left Even.zero, ite_eq_left rfl] at hz_desc
              exact hz_desc
            exact ⟨σ 0 0, hz_open⟩
          · intro z hz
            have hsub : ∀ n : ℕ, |(0 : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) →
                z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow 0 :=
              fun n hn => openSlab_even_subset_desc_inter_asc S Even.zero hn hz
            exact ⟨(hsub 0 (by simp)).2, fun n hn _ => (hsub n hn).1⟩
        · rcases hact with ⟨n0, hn0_rad, hn0_pos⟩
          have hn0_eq : n0 = 1 := by
            have hle := descRad_le_one n0; rw [abs_le] at hn0_rad
            have hne0 : n0 ≠ 0 := fun h => h0 (h ▸ hn0_pos)
            omega
          subst n0
          refine ⟨{z | z.1.1 ∈ S.descendingWindow 1 ∧ z.1.1 ∈ S.ascendingWindow 0},
            (isOpen_descendingWindow_onLevel S 4 1).inter (isOpen_ascendingWindow_onLevel S 4 0), ?_, ?_⟩
          · obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small 4 hn0_rad hn0_pos hm_pos
            exact ⟨z, hz1, hz2⟩
          · intro z hz
            refine ⟨hz.2, fun n hn_rad hn_pos => ?_⟩
            have hn_eq : n = 1 := by
              have hle := descRad_le_one n; rw [abs_le] at hn_rad
              have hne0 : n ≠ 0 := fun h => h0 (h ▸ hn_pos)
              omega
            rw [hn_eq]; exact hz.1
      · have hm2 : 2 ≤ m := by rcases hevm with ⟨b, rfl⟩; omega
        by_cases hprev : 0 < S.slabCount 5 (m - 1)
        · refine ⟨{z | z.1 ∈ S.openSlab m}, isOpen_openSlab_onLevel S 4 m, ?_, ?_⟩
          · obtain ⟨z, hz⟩ := exists_levelPt_in_openSlab_four S hδ_small hevm hm2 hprev
            exact ⟨z, hz⟩
          · intro z hz
            have hsub : ∀ n : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) →
                z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow m :=
              fun n hn => openSlab_even_subset_desc_inter_asc S hevm hn hz
            exact ⟨(hsub m (by simp)).2, fun n hn _ => (hsub n hn).1⟩
        · by_cases hcur : 0 < S.slabCount 5 m
          · refine ⟨{z | z.1 ∈ S.openSlab m}, isOpen_openSlab_onLevel S 4 m, ?_, ?_⟩
            · let p := critPt S 5 m ⟨0, hcur⟩
              obtain ⟨σ, U_σ, _, hK_sub, _, _, htr⟩ := hdn m p (critPt_mem_slabCritSet S 5 m ⟨0, hcur⟩)
              have hz_desc : (σ 0 0).1.1 ∈ S.descendingWindow m := htr 0 0 (hK_sub 0 (Metric.mem_closedBall_self zero_le_one))
              have hz_open : (σ 0 0).1 ∈ S.openSlab m := by
                unfold WallTrappedSelfIndexedStructure.descendingWindow at hz_desc
                rw [ite_eq_left hevm, ite_eq_right hm0] at hz_desc
                cases m with
                | zero => exact absurd rfl hm0
                | succ r => exact hz_desc
              exact ⟨σ 0 0, hz_open⟩
            · intro z hz
              have hsub : ∀ n : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) →
                  z.1.1 ∈ S.descendingWindow n ∧ z.1.1 ∈ S.ascendingWindow m :=
                fun n hn => openSlab_even_subset_desc_inter_asc S hevm hn hz
              exact ⟨(hsub m (by simp)).2, fun n hn _ => (hsub n hn).1⟩
          · rcases hact with ⟨n0, hn0_rad, hn0_pos⟩
            have hn0_eq : n0 = m + 1 := by
              have hle := descRad_le_one n0; rw [abs_le] at hn0_rad
              have hne1 : n0 ≠ m - 1 := fun h => hprev (h ▸ hn0_pos)
              have hne2 : n0 ≠ m := fun h => hcur (h ▸ hn0_pos)
              omega
            subst n0
            refine ⟨{z | z.1.1 ∈ S.descendingWindow (m + 1) ∧ z.1.1 ∈ S.ascendingWindow m},
              (isOpen_descendingWindow_onLevel S 4 (m + 1)).inter (isOpen_ascendingWindow_onLevel S 4 m), ?_, ?_⟩
            · obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small 4 hn0_rad hn0_pos hm_pos
              exact ⟨z, hz1, hz2⟩
            · intro z hz
              refine ⟨hz.2, fun n hn_rad hn_pos => ?_⟩
              have hn_eq : n = m + 1 := by
                have hle := descRad_le_one n; rw [abs_le] at hn_rad
                have hne1 : n ≠ m - 1 := fun h => hprev (h ▸ hn_pos)
                have hne2 : n ≠ m := fun h => hcur (h ▸ hn_pos)
                omega
              rw [hn_eq]; exact hz.1
    · -- `Odd m`: the ONLY `n` with `|(m : ℤ) - n| ≤ descRad n` is `n = m`!
      have hodd_m : Odd m := Nat.not_even_iff_odd.mp hevm
      have honly : ∀ n : ℕ, |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ) → n = m := by
        intro n hn
        by_cases hevn : Even n
        · rw [show descRad n = 0 from ite_eq_left hevn, abs_le] at hn; omega
        · have hodd_n : Odd n := Nat.not_even_iff_odd.mp hevn
          rw [show descRad n = 1 from ite_eq_right hevn, abs_le] at hn
          rcases hodd_m with ⟨a, rfl⟩; rcases hodd_n with ⟨b, rfl⟩; omega
      rcases hact with ⟨n0, hn0_rad, hn0_pos⟩
      have hn0_eq : n0 = m := honly n0 hn0_rad
      subst n0
      refine ⟨{z | z.1.1 ∈ S.descendingWindow m ∧ z.1.1 ∈ S.ascendingWindow m},
        (isOpen_descendingWindow_onLevel S 4 m).inter (isOpen_ascendingWindow_onLevel S 4 m), ?_, ?_⟩
      · obtain ⟨z, hz1, hz2⟩ := exists_levelPt_in_desc_inter_asc S hδ_small 4 hn0_rad hn0_pos hm_pos
        exact ⟨z, hz1, hz2⟩
      · intro z hz
        refine ⟨hz.2, fun n hn_rad _ => ?_⟩
        rw [honly n hn_rad]; exact hz.1
  choose Ω₄ hΩ₄_open hΩ₄_ne hΩ₄_sub using hΩ_ex
  obtain ⟨pt, hpt_inj, hpt_mem⟩ := exists_injective_points_in_open_family Ω₄ hΩ₄_open hΩ₄_ne
  -- Define ascending 0-maps: active `(m, j)` maps `0 ↦ pt ⟨⟨m, j⟩, hact⟩` on `K = {0}`, `U = univ`!
  let ascMap : ∀ m : ℕ, Fin (S.slabCount 4 m) → Euc 0 → S.intermediateLevel 4 := fun m j _ =>
    if h : Active m then pt ⟨⟨m, j⟩, h⟩ else p₀
  let ascK : ∀ m : ℕ, Fin (S.slabCount 4 m) → Set (Euc 0) := fun m _ =>
    if Active m then {(0 : Euc 0)} else ∅
  let ascU : ∀ m : ℕ, Fin (S.slabCount 4 m) → Set (Euc 0) := fun m _ =>
    if Active m then Set.univ else ∅
  -- For each `(n, i)`, finite descending slot type `DescIdx₄ n i`:
  let DescIdx₄ (n : ℕ) (i : Fin (S.slabCount 5 n)) :=
    Σ (m : {m : Finset.Icc (n - 1) (n + 1) // |(m.1 : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)})
      (j : Fin (S.slabCount 4 m.1.1)),
      Fin (topMorseInc S 4 n i m.1.1 j).natAbs
  have hact_of_slot : ∀ {n : ℕ} {i : Fin (S.slabCount 5 n)} (s : DescIdx₄ n i), Active s.1.1.1 :=
    fun {n} {i} s => ⟨n, s.1.2, Fin.pos i⟩
  let ptD {n : ℕ} {i : Fin (S.slabCount 5 n)} (s : DescIdx₄ n i) : S.intermediateLevel 4 :=
    pt ⟨⟨s.1.1.1, s.2.1⟩, hact_of_slot s⟩
  let sgnD {n : ℕ} {i : Fin (S.slabCount 5 n)} (s : DescIdx₄ n i) : ℤ :=
    desiredSign (topMorseInc S 4 n i s.1.1.1 s.2.1) *
      O.chartSign (chartAt (Euc 4) (ptD s)) (ptD s)
  have hsgnD_pm : ∀ {n : ℕ} {i : Fin (S.slabCount 5 n)} (s : DescIdx₄ n i),
      sgnD s = 1 ∨ sgnD s = -1 := fun s =>
    pm_one_mul_pm_one (desiredSign_eq_pm_one _)
      (O.chartSign_eq_pm_one _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _
        (mem_chart_source _ _))
  have hD_ex : ∀ (n : ℕ) (i : Fin (S.slabCount 5 n)),
      ∃ (f : Euc 4 → S.intermediateLevel 4) (K U : Set (Euc 4)) (x : DescIdx₄ n i → Euc 4),
        Function.Injective x ∧ K = Set.range x ∧ IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
        ContMDiffOn (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ f U ∧
        (∀ s, f (x s) = ptD s) ∧
        (∀ s, fderiv ℝ (chartAt (Euc 4) (ptD s) ∘ f) (x s) =
          (inlEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnD s))) := fun n i =>
    exists_localAffinePatchMap p₀ (by omega : 0 < 4) (fun s : DescIdx₄ n i => ptD s)
      (fun s => (inlEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnD s)))
      (fun s v => by rw [ContinuousLinearMap.comp_apply, inlEuc_norm, flipFirstCLM_norm _ _ (hsgnD_pm s)])
  choose descMap descK descU xD hxD_inj hdescK_eq hdescK_cpt hdescU_open hdescK_sub
    hdesc_sm hdesc_val hdesc_fd using hD_ex
  have hascK_cpt : ∀ m j, IsCompact (ascK m j) := fun m j => by
    dsimp only [ascK]; split_ifs
    · exact isCompact_singleton
    · exact isCompact_empty
  have hascU_open : ∀ m j, IsOpen (ascU m j) := fun m j => by
    dsimp only [ascU]; split_ifs
    · exact isOpen_univ
    · exact isOpen_empty
  have hascK_sub : ∀ m j, ascK m j ⊆ ascU m j := fun m j => by
    dsimp only [ascK, ascU]; split_ifs
    · exact Set.subset_univ _
    · exact Subset.rfl
  have hasc_sm : ∀ m j, ContMDiffOn (𝓘(ℝ, Euc 0)) (𝓘(ℝ, Euc 4)) ∞ (ascMap m j) (ascU m j) := fun m j =>
    contMDiffOn_const
  have hasc_trap : ∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m := by
    intro m j y hy
    dsimp only [ascK] at hy; split_ifs at hy with hact
    · dsimp only [ascMap]; rw [dite_eq_left hact]
      exact (hΩ₄_sub ⟨⟨m, j⟩, hact⟩ _ (hpt_mem ⟨⟨m, j⟩, hact⟩)).1
    · exact False.elim hy
  have hdesc_trap : ∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n := by
    intro n i x hx
    rw [hdescK_eq n i] at hx; rcases hx with ⟨s, rfl⟩
    rw [hdesc_val n i s]
    exact (hΩ₄_sub ⟨⟨s.1.1.1, s.2.1⟩, hact_of_slot s⟩ _ (hpt_mem _)).2 n s.1.2 (Fin.pos i)
  have hpair_props : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      descMap n i x = ascMap m j y →
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y ∧
      manifoldTransverseSign O hdim (descMap n i) (ascMap m j) x y =
        desiredSign (topMorseInc S 4 n i m j) := by
    intro n i m j x hx y hy hEq
    dsimp only [ascK] at hy; split_ifs at hy with hact
    · rw [hdescK_eq n i] at hx; rcases hx with ⟨sD, rfl⟩
      have hasc_eq : ascMap m j y = pt ⟨⟨m, j⟩, hact⟩ := by dsimp only [ascMap]; exact dite_eq_left hact
      rw [hdesc_val n i sD, hasc_eq] at hEq
      have hmj_sub : (⟨⟨sD.1.1.1, sD.2.1⟩, hact_of_slot sD⟩ : {p : Σ m : ℕ, Fin (S.slabCount 4 m) // Active p.1}) =
          ⟨⟨m, j⟩, hact⟩ := hpt_inj hEq
      have hfdD : fderiv ℝ (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ descMap n i) (xD n i sD) =
          (inlEuc hdim).comp (flipFirstCLM 4 (by omega) (sgnD sD)) := by
        rw [hdesc_val n i sD]; exact hdesc_fd n i sD
      have hfdA : fderiv ℝ (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ ascMap m j) y = inrEuc hdim := by
        ext u; have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0; simp
      have hdet : LinearMap.det (transverseDiffMap hdim
          (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ descMap n i)
          (chartAt (Euc 4) (descMap n i (xD n i sD)) ∘ ascMap m j)
          (xD n i sD) y).toLinearMap = (sgnD sD : ℝ) := by
        unfold transverseDiffMap
        rw [hfdD, hfdA]
        exact det_transverse_left_flip hdim (by omega) (sgnD sD)
      obtain ⟨htr_e, hsign_e⟩ := transverseSign_of_det_eq_pm_one hdim (hsgnD_pm sD) hdet
      refine ⟨fun hxy => htr_e (congrArg (chartAt (Euc 4) (descMap n i (xD n i sD))) hxy), ?_⟩
      unfold manifoldTransverseSign
      dsimp only
      rw [hsign_e, hdesc_val n i sD]
      have hinc_eq : topMorseInc S 4 n i sD.1.1.1 sD.2.1 = topMorseInc S 4 n i m j := by
        have hp_eq : (⟨sD.1.1.1, sD.2.1⟩ : Σ r, Fin (S.slabCount 4 r)) = ⟨m, j⟩ := congrArg Subtype.val hmj_sub
        rcases sD with ⟨⟨⟨m', _⟩, _⟩, j', _⟩
        rcases Sigma.mk.inj_iff.mp hp_eq with ⟨hm_eq, hj_heq⟩
        subst hm_eq
        rw [eq_of_heq hj_heq]
      dsimp only [sgnD]; rw [hinc_eq]
      exact pm_one_mul_cancel (O.chartSign_eq_pm_one _
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) _) _ (mem_chart_source _ _))
    · exact False.elim hy
  have htr : ∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
      IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y := fun n i m j x hx y hy hEq =>
    (hpair_props n i m j x hx y hy hEq).1 hEq
  refine ⟨descMap, descK, descU, ascMap, ascK, ascU,
    hdescK_cpt, hdescU_open, hdescK_sub, hdesc_sm, hdesc_trap,
    hascK_cpt, hascU_open, hascK_sub, hasc_sm, hasc_trap, htr, ?_⟩
  intro n i m j
  let _ : Fintype (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) :=
    fintypeInterPair hdim (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
      (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)
  rw [signedInterCount4D_eq_sum hdim O (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) (hdesc_sm n i)
    (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)]
  by_cases hrad : |(m : ℤ) - (n : ℤ)| ≤ (descRad n : ℤ)
  · have hact : Active m := ⟨n, hrad, Fin.pos i⟩
    have hmI : m ∈ Finset.Icc (n - 1) (n + 1) := by
      have h1 := descRad_le_one n; rw [abs_le] at hrad; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let toPair : Fin (topMorseInc S 4 n i m j).natAbs →
        InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j) := fun t =>
      let sD : DescIdx₄ n i := ⟨⟨⟨m, hmI⟩, hrad⟩, j, t⟩
      ⟨(xD n i sD, 0),
        ⟨by rw [hdescK_eq n i]; exact ⟨sD, rfl⟩,
         by dsimp only [ascK]; rw [ite_eq_left hact]; rfl,
         by dsimp only [ascMap]; rw [dite_eq_left hact, hdesc_val n i sD]⟩⟩
    have htoPair_bij : Function.Bijective toPair := by
      constructor
      · intro t₁ t₂ hEq
        have hxEq : xD n i ⟨⟨⟨m, hmI⟩, hrad⟩, j, t₁⟩ = xD n i ⟨⟨⟨m, hmI⟩, hrad⟩, j, t₂⟩ :=
          congrArg (fun p => p.1.1) hEq
        have hsEq := hxD_inj n i hxEq
        rcases Sigma.mk.inj_iff.mp hsEq with ⟨_, h1⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h1) with ⟨_, h2⟩
        exact eq_of_heq h2
      · intro p
        have hx : p.1.1 ∈ Set.range (xD n i) := by rw [← hdescK_eq n i]; exact p.2.1
        rcases hx with ⟨⟨⟨⟨m', hm'I⟩, hm'rad⟩, j', tD⟩, hxEq⟩
        have hasc_eq : ascMap m j p.1.2 = pt ⟨⟨m, j⟩, hact⟩ := by
          dsimp only [ascMap]; exact dite_eq_left hact
        have hmj_sub : (⟨⟨m', j'⟩, hact_of_slot (⟨⟨⟨m', hm'I⟩, hm'rad⟩, j', tD⟩ : DescIdx₄ n i)⟩ :
            {p : Σ r : ℕ, Fin (S.slabCount 4 r) // Active p.1}) = ⟨⟨m, j⟩, hact⟩ := hpt_inj (by
          rw [← hasc_eq, ← p.2.2.2, ← hxEq, hdesc_val n i])
        have hp_eq : (⟨m', j'⟩ : Σ r, Fin (S.slabCount 4 r)) = ⟨m, j⟩ := congrArg Subtype.val hmj_sub
        rcases Sigma.mk.inj_iff.mp hp_eq with ⟨hm_eq, hj_heq⟩
        subst hm_eq
        have hj_eq : j' = j := eq_of_heq hj_heq
        subst hj_eq
        refine ⟨tD, Subtype.ext (Prod.ext hxEq (Subsingleton.elim _ _))⟩
    let eqv := Equiv.ofBijective toPair htoPair_bij
    exact (Fintype.sum_equiv eqv (fun _ => desiredSign (topMorseInc S 4 n i m j))
      (fun p => manifoldTransverseSign O hdim (descMap n i) (ascMap m j) p.1.1 p.1.2)
      (fun t => (hpair_props n i m j _ (eqv t).2.1 _ (eqv t).2.2.1 (eqv t).2.2.2).2.symm)).symm.trans
      (sum_desiredSign_eq (topMorseInc S 4 n i m j))
  · have hzero : topMorseInc S 4 n i m j = 0 :=
      topMorseInc_eq_zero_of_outside_descRad S 4 i j (not_le.mp hrad)
    rw [hzero]
    have hEmpty : IsEmpty (InterPair (descMap n i) (ascMap m j) (descK n i) (ascK m j)) := ⟨fun p => by
      have hy := p.2.2.1; dsimp only [ascK] at hy; split_ifs at hy with hact
      · have hx : p.1.1 ∈ Set.range (xD n i) := by rw [← hdescK_eq n i]; exact p.2.1
        rcases hx with ⟨sD, hsD⟩
        have hasc_eq : ascMap m j p.1.2 = pt ⟨⟨m, j⟩, hact⟩ := by dsimp only [ascMap]; exact dite_eq_left hact
        have hmj_sub : (⟨⟨sD.1.1.1, sD.2.1⟩, hact_of_slot sD⟩ :
            {p : Σ m : ℕ, Fin (S.slabCount 4 m) // Active p.1}) = ⟨⟨m, j⟩, hact⟩ := hpt_inj (by
          rw [← hasc_eq, ← p.2.2.2, ← hsD, hdesc_val n i sD])
        have hm_eq : sD.1.1.1 = m := congrArg (fun q => q.1.1) hmj_sub
        exact hrad (hm_eq ▸ sD.1.2)
      · exact False.elim hy⟩
    exact Fintype.sum_empty _

/-- **ALL-5-LEVELS TRACE REALIZATION OF `topMorseInc S` (`exists_traceSkeleton_realizing_topMorseInc`)**:
For EVERY contractible smooth 4-manifold `P` and EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ`
with `∀ x, δ x ≤ 1 / 8`, constructs an `UnconditionalWallTrappedTraceSkeleton S` whose signed
transverse intersection matrix `sk.morseIncEntry` equals `topMorseInc S` identically across ALL 5
intermediate levels `k : Fin 5`! -/
theorem exists_traceSkeleton_realizing_topMorseInc [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    ∃ sk : UnconditionalWallTrappedTraceSkeleton S,
      ∀ (k : Fin 5) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
        (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)),
        sk.morseIncEntry k n i m j = topMorseInc S k n i m j := by
  obtain ⟨orientP, _⟩ := exists_locallyConst_smoothOrientation_of_contractible (m := 4) (M := P)
  have hper_k : ∀ k : Fin 5,
      let _ := S.intermediateLevelChartedSpace k
      let _ := S.intermediateLevel_isManifold k
      let O := inducedIntermediateLevelOrientation_of_base S orientP k
      ∃ (descMap : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
        (descK descU : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
        (ascMap : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
        (ascK ascU : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))),
        (∀ n i, IsCompact (descK n i)) ∧
        (∀ n i, IsOpen (descU n i)) ∧
        (∀ n i, descK n i ⊆ descU n i) ∧
        (∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap n i) (descU n i)) ∧
        (∀ n i, ∀ x ∈ descK n i, (descMap n i x).1.1 ∈ S.descendingWindow n) ∧
        (∀ m j, IsCompact (ascK m j)) ∧
        (∀ m j, IsOpen (ascU m j)) ∧
        (∀ m j, ascK m j ⊆ ascU m j) ∧
        (∀ m j, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap m j) (ascU m j)) ∧
        (∀ m j, ∀ y ∈ ascK m j, (ascMap m j y).1.1 ∈ S.ascendingWindow m) ∧
        (∀ n i m j, ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
          IsManifoldTransverseAt 4 (descMap n i) (ascMap m j) x y) ∧
        (∀ n i m j,
          signedInterCount4D O (by omega) (descMap n i) (ascMap m j) (descK n i) (ascK m j) =
            topMorseInc S k n i m j) := fun k => by
    fin_cases k
    · exact exists_level0_realizing_topMorseInc S hδ_small orientP
    · exact exists_levelMid_realizing_topMorseInc S hδ_small orientP 1 (by decide) (by decide)
    · exact exists_levelMid_realizing_topMorseInc S hδ_small orientP 2 (by decide) (by decide)
    · exact exists_levelMid_realizing_topMorseInc S hδ_small orientP 3 (by decide) (by decide)
    · exact exists_level4_realizing_topMorseInc S hδ_small orientP
  choose descMap descK descU ascMap ascK ascU
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 using hper_k
  exact ⟨{
    orient := fun k => inducedIntermediateLevelOrientation_of_base S orientP k
    descMap := descMap
    descK := descK
    descU := descU
    descK_cpt := h1
    descU_open := h2
    descK_sub := h3
    desc_smooth := h4
    desc_trapped := h5
    ascMap := ascMap
    ascK := ascK
    ascU := ascU
    ascK_cpt := h6
    ascU_open := h7
    ascK_sub := h8
    asc_smooth := h9
    asc_trapped := h10
    transverse := h11 }, h12⟩

/-- Canonical wall-trapped trace skeleton realizing `topMorseInc S` on all 5 intermediate levels. -/
def realizingTraceSkeleton_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    UnconditionalWallTrappedTraceSkeleton S :=
  (exists_traceSkeleton_realizing_topMorseInc S hδ_small).choose

lemma realizingTraceSkeleton_5d_morseIncEntry [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (k : Fin 5) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)) :
    (realizingTraceSkeleton_5d S hδ_small).morseIncEntry k n i m j = topMorseInc S k n i m j :=
  (exists_traceSkeleton_realizing_topMorseInc S hδ_small).choose_spec k n i m j

/-- **PART 2 HEADLINE THEOREM (`exists_interiorMorseHandleHomologyBridge_5d`)**:
Unconditionally constructs the complete `InteriorMorseHandleHomologyBridgeData` on
`interiorMorseWindowFiltration S` for `sk := realizingTraceSkeleton_5d S hδ_small`:
1. All-6-stages Milnor handle concentration (`concentrated`),
2. Canonical oriented handle-basis isomorphism (`iso := handleBasisEquiv S`),
3. Window-inclusion naturality (`iso_mono := handleBasisEquiv_mono S`),
4. Exact Milnor Theorem 7.2 / 7.4 triple boundary formula (`diff_eq`) matching `sk.morseInc`! -/
theorem exists_interiorMorseHandleHomologyBridge_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    Nonempty (InteriorMorseHandleHomologyBridgeData S (realizingTraceSkeleton_5d S hδ_small)) := by
  have hinc_eq : ∀ k : Fin 5,
      (realizingTraceSkeleton_5d S hδ_small).morseInc k =
        mkBoundedSpreadBoundary 2 (topMorseInc S k) := fun k => by
    unfold UnconditionalWallTrappedTraceSkeleton.morseInc
    congr 1; funext n i m j
    exact realizingTraceSkeleton_5d_morseIncEntry S hδ_small k n i m j
  exact ⟨{
    concentrated := interiorMorseWindowFiltration_isHandleConcentrated S
    iso := handleBasisEquiv S
    iso_mono := handleBasisEquiv_mono S
    diff_eq := fun k n R R' hR hR' hle w =>
      (topMorseInc_diff_eq S k n R R' hR hR' hle w).trans <|
        congrArg (handleBasisEquiv S ⟨k.1, by omega⟩ n R' hR') <|
          Subtype.ext (congrFun (congrArg DFunLike.coe (hinc_eq k)) w.1).symm }⟩

/-- Existential form of `exists_interiorMorseHandleHomologyBridge_5d`. -/
theorem exists_traceSkeleton_and_interiorMorseHandleHomologyBridge_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    ∃ sk : UnconditionalWallTrappedTraceSkeleton S,
      Nonempty (InteriorMorseHandleHomologyBridgeData S sk) :=
  ⟨realizingTraceSkeleton_5d S hδ_small, exists_interiorMorseHandleHomologyBridge_5d S hδ_small⟩

end Part2DTraceSkeletonAndBridge

/-! ## Part 3 — 100% Unconditional `WallTrappedMorseSmaleData` Assembly (Closing Pillar 2A) -/

section Part3UnconditionalWallTrappedMorseSmale5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **UNCONDITIONAL `WallTrappedMorseSmaleData S` FOR ANY `L₀`-CONTROLLED SMALL-SCALE `S`**:
Given ANY contractible smooth 4-manifold `P` and ANY `S : WallTrappedSelfIndexedStructure hU D eU δ`
with `∀ t, δ t ≤ 1 / 8` and bottom-homotopy control `hL₀_track`, produces
`Nonempty (WallTrappedMorseSmaleData S)` with ZERO extra homology / retraction / `∂² = 0` hypotheses! -/
theorem exists_wallTrappedMorseSmaleData_of_L0_control_5d [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) :
    Nonempty (WallTrappedMorseSmaleData S) := by
  let sk := realizingTraceSkeleton_5d S hδ_small
  obtain ⟨B⟩ := exists_interiorMorseHandleHomologyBridge_5d S hδ_small
  let traces := wallTrappedMorseTraceData_of_interiorHandleHomologyBridge sk B
  obtain ⟨retraction⟩ := exists_retraction_of_interiorHandleHomologyBridge sk B
    (interiorMorseWindowFiltration_retraction_vanishes S hδ_small L₀ hL₀_track)
  exact ⟨mkWallTrappedMorseSmaleData_of_traces_and_retraction S traces retraction⟩

/-- **PART 3 HEADLINE THEOREM (`exists_unconditional_wallTrappedMorseSmaleData_5d`) — CLOSING PILLAR 2A**:
For EVERY contractible smooth 4-manifold `P`, EVERY open `U ⊆ P` with `eU : U ≃ₜ Euc4`, EVERY
`CappedProperEndData U` with proper bottom homotopy `(L₀, hL₀_proper)` (directly provided by Layer A's
`ActualWPackage` / `CappedEndEquivalences U`!), and EVERY control radius `δ : ControlRadius`:
there exists `S : WallTrappedSelfIndexedStructure hU D eU δ` together with a COMPLETE
`WallTrappedMorseSmaleData S` — with ZERO unproved homology, retraction, orientability, or `∂² = 0`
hypotheses and ONLY standard axioms `[propext, Classical.choice, Quot.sound]`! -/
theorem exists_unconditional_wallTrappedMorseSmaleData_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    ∃ S : WallTrappedSelfIndexedStructure hU D eU δ,
      Nonempty (WallTrappedMorseSmaleData S) := by
  obtain ⟨S_sm, hδ_sm, hL₀_track⟩ :=
    exists_wallTrapped_structure_small_with_L0_control hU D eU L₀ hL₀_proper δ
  obtain ⟨M_sm⟩ := exists_wallTrappedMorseSmaleData_of_L0_control_5d S_sm hδ_sm L₀ hL₀_track
  exact ⟨S_sm.weakenRadius (clampControlRadiusEighth_le δ),
    ⟨M_sm.weakenRadius (clampControlRadiusEighth_le δ)⟩⟩

/-- Small-scale (`≤ 1 / 8`) companion of `exists_unconditional_wallTrappedMorseSmaleData_5d`,
directly satisfying the `hδ_le : ∀ t, δ_in t ≤ 1 / 8` hypothesis of
`UnconditionalCappedCylinderProduct5D.cappedCylinder_product_of_twoScale_genuineDET_and_topological23Cancel_5d`! -/
theorem exists_unconditional_small_wallTrappedMorseSmaleData_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    ∃ S : WallTrappedSelfIndexedStructure hU D eU (clampControlRadiusEighth δ),
      (∀ t : HalfLine, clampControlRadiusEighth δ t ≤ 1 / 8) ∧
      Nonempty (WallTrappedMorseSmaleData S) := by
  obtain ⟨S_sm, hδ_sm, hL₀_track⟩ :=
    exists_wallTrapped_structure_small_with_L0_control hU D eU L₀ hL₀_proper δ
  exact ⟨S_sm, hδ_sm, exists_wallTrappedMorseSmaleData_of_L0_control_5d S_sm hδ_sm L₀ hL₀_track⟩

/-- Direct unconditional assembly of `Controlled5DHandleDecomp (CappedCylinder U) P` for every
contractible smooth 4-manifold `P` with proper capped end equivalences `(D, L₀)`! -/
theorem exists_unconditional_controlled5DHandleDecomp_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    Nonempty (Controlled5DHandleDecomp (CappedCylinder U) P) := by
  obtain ⟨S, ⟨M⟩⟩ := exists_unconditional_wallTrappedMorseSmaleData_5d hU D eU L₀ hL₀_proper δ
  exact ⟨(mkControlled5DHandleDecomp_of_wallTrappedMorseSmale S M).1⟩

end Part3UnconditionalWallTrappedMorseSmale5D

/-! ## Part 4 — Concrete Non-Vacuity Certification -/

section Part4NonVacuity

/-- **CONCRETE NON-VACUITY WITNESS FOR PILLAR 2A**:
Verifies unconditionally that `exists_unconditional_wallTrappedMorseSmaleData_5d` and
`exists_unconditional_controlled5DHandleDecomp_5d` instantiate on the concrete contractible smooth
4-manifold `Euc 4` and trivial product capped cylinder `CappedCylinder (Set.univ : Set Euc4)` for
EVERY control radius `δ : ControlRadius`! -/
theorem nonvacuity_unconditional_wallTrappedMorseSmaleData_5d (δ : ControlRadius) :
    let D : CappedProperEndData (Set.univ : Set Euc4) :=
      { r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
        R₀ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                mul_nonneg p.1.2.1 p.2.1.2.2.1,
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                (((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedBottom])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₀_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
        r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
        R₁ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨1 - (p.1 : ℝ) * (1 - (p.2.1.2 : ℝ)),
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2],
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.sub (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedTop])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₁_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.sub (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _ }
    ∃ S : WallTrappedSelfIndexedStructure isOpen_univ D (Homeomorph.Set.univ Euc4) δ,
      Nonempty (WallTrappedMorseSmaleData S) := by
  have : ContractibleSpace Euc4 :=
    { hequiv_unit' := ⟨{
        toFun := ContinuousMap.const Euc4 ()
        invFun := ContinuousMap.const Unit (0 : Euc4)
        left_inv := ⟨{
          toFun := fun p => (p.1 : ℝ) • p.2
          continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun _ => by simp
          map_one_left := fun _ => by simp }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩ }
  intro D
  let L₀ : (D.r₀.comp (cappedBottom (Set.univ : Set Euc4))).Homotopy (ContinuousMap.id Euc4) :=
    ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)
  have hL₀_prop : IsProperMap L₀ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨L₀.continuous, fun K hK => ?_⟩
    have hpre : L₀ ⁻¹' K = Set.univ ×ˢ K := by
      ext ⟨t, x⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]; rfl
    rw [hpre]; exact isCompact_univ.prod hK
  exact exists_unconditional_wallTrappedMorseSmaleData_5d
    isOpen_univ D (Homeomorph.Set.univ Euc4) L₀ hL₀_prop δ

end Part4NonVacuity

end Poincare4DModern.Outer
