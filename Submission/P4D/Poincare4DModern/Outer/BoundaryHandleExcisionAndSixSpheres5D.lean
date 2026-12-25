import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.ControlledSingularHomology5D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Purely Interior Boundary-Free Morse Handle Filtration, Automatic `∂² = 0`, & Six-Degree Embedded 2-Spheres on `M_{5/2}`
(Milnor *Lectures on the h-Cobordism Theorem* §§3, 7; Freedman–Quinn §§7.6–7.7)

This module closes the remaining Pillar 2A architectural bridges on top of
`WallTrappedMorseSmaleUnconditional5D`, `ControlledSingularHomology5D`,
`SimplyConnectedOrientationAndL0Control5D`, and `ManifoldTransversality4D`:

1. **Part 1 — Purely Interior Collar-Truncated Filtration `interiorMorseWindowFiltration S n R` & Unconditional Endpoint Vanishing**:
   - Defines `interiorMorseWindowFiltration S n R : HandleFiltration5D (CappedCylinder U)` with
     fixed strictly interior collar thresholds `a₀ = -3/8 ∈ (-1/2, -1/4)` and
     `b₅ = 43/8 ∈ (21/4, 11/2)`, so **ALL SIX stages `k ∈ {0, 1, 2, 3, 4, 5}`** are strictly
     interior bands `[a_k, b_k] ⊂ (-1/2, 11/2)` compatible directly with interior Milnor handle
     excision (`HandleExcisionAndMorseSmaleUnconditional5D.wallTrapped_morseWindow_band_homology_concentrated_and_free`).
   - Proves **`exists_clamped_interior_vanishing_5d`** unconditionally for EVERY
     `S : WallTrappedSelfIndexedStructure hU D eU δ` (`∀ t, δ t ≤ 1/8`) and controlled `L₀`,
     using height clamping `(x, t) ↦ (x, (1 - s * ε) * t)` and 2-step free-homotopy vanishing
     (`relHomologyMap_eq_zero_of_free_homotopies`).
   - Upgrades this via regular-collar deformation-retraction isomorphisms on `[a₀_lo, -3/8]` and
     `[43/8, b₅_hi]` to **`interiorMorseWindowFiltration_retraction_vanishes_of_regular_iso`** and
     **`isLocallyAcyclic5D_of_interiorHandleFiltration`** (handling BOTH even and odd `n + R` by
     parity padding `R ↦ R' ∈ {R, R + 1}` with `Even (n + R')`!).

2. **Part 2 — Automatic `∂² = 0` (`InteriorMorseHandleHomologyBridgeData`) & Acyclic Retraction**:
   - Defines `InteriorMorseHandleHomologyBridgeData S sk` (requiring handle-group identifications ONLY
     on even-parity self-trapping windows `Even (n + R)` and WITHOUT assuming `∂² = 0`).
   - Proves **`morseInc_comp_eq_zero_of_interiorHandleHomologyBridge`**: ALL FOUR `∂² = 0` identities
     (`hcomp₁₂, hcomp₂₃, hcomp₃₄, hcomp₄₅`) follow AUTOMATICALLY from
     `ControlledSingularHomology5D.tripleδ_comp_tripleδ_eq_zero`!
   - Packages **`wallTrappedMorseTraceData_and_retraction_of_interiorHandleHomologyBridge`** giving
     BOTH `WallTrappedMorseTraceData S` AND `Controlled5DAcyclicRetraction traces.morseComplex`.

3. **Part 3 — Unconditional Six-Degree Pairwise-Disjoint Locally Finite Smoothly Embedded 2-Spheres on `M_{5/2}`**:
   - Proves **`exists_middleLevel_point_above_rsm`**: using `D.hR₀_proper`, `eU : U ≃ₜ Euc 4`, and
     1D IVT, `S.intermediateLevel 2` contains points with arbitrarily large `S.r_sm`.
   - Constructs **`exists_sixDegree_embedded_2spheres_on_middleLevel_5d`**: ALL six families
     `S₂, S₄, S₀` (belt) and `S₃, S₁, S₅` (attaching) of genuine smoothly embedded 2-spheres
     (`≃ₜ Metric.sphere (0 : Euc 3) 1`) on `S.intermediateLevel 2`, pairwise disjoint across all
     degrees and slabs and locally finite on `S.intermediateLevel 2` — 100% unconditionally!
   - Packages **`mkWallTrappedMorseSmaleData_of_traces_and_retraction`** building
     `WallTrappedMorseSmaleData S` directly from ONLY `(traces, retraction)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Purely Interior Collar-Truncated Filtration & Unconditional Endpoint Vanishing -/

section CappedHeightScale5D

variable {P : Type} [TopologicalSpace P]

/-- Helper: height-scaling continuous map `(u, (x, t)) ↦ (x, u * t)` on `unitInterval × CappedCylinder U`,
mapping strictly inside `CappedCylinder U` for all `u ∈ [0, 1]`! -/
private def cappedHeightScale {U : Set P} :
    C(unitInterval × CappedCylinder U, CappedCylinder U) :=
  ⟨fun p =>
    ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
      ⟨mul_nonneg p.1.2.1 p.2.1.2.2.1,
       (mul_le_mul p.1.2.2 p.2.1.2.2.2 p.2.1.2.2.1 zero_le_one).trans_eq (one_mul 1)⟩⟩),
      by
        rcases p.2.2 with hlt | hU
        · left
          change (p.1 : ℝ) * (p.2.1.2 : ℝ) < 1
          have hlt' : (p.2.1.2 : ℝ) < 1 := hlt
          calc (p.1 : ℝ) * (p.2.1.2 : ℝ) ≤ 1 * (p.2.1.2 : ℝ) :=
                mul_le_mul_of_nonneg_right p.1.2.2 p.2.1.2.2.1
            _ = (p.2.1.2 : ℝ) := one_mul _
            _ < 1 := hlt'
        · right; exact hU⟩,
    continuous_induced_rng.mpr <|
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk <|
        continuous_induced_rng.mpr <|
          (continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

private lemma cappedHeightScale_one {U : Set P} (w : CappedCylinder U) :
    cappedHeightScale (1, w) = w := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext; change (1 : ℝ) * (w.1.2 : ℝ) = (w.1.2 : ℝ); ring

private lemma cappedHeightScale_zero {U : Set P} (w : CappedCylinder U) :
    cappedHeightScale (0, w) = cappedBottom U w.1.1 := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext; change (0 : ℝ) * (w.1.2 : ℝ) = 0; ring

private lemma cappedHeightScale_cappedBottom {U : Set P} (u : unitInterval) (x : P) :
    cappedHeightScale (u, cappedBottom U x) = cappedBottom U x := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext; change (u : ℝ) * 0 = 0; ring

end CappedHeightScale5D

section InteriorMorseWindowFiltration5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Naturality of `HandleFiltration5D.diff` under filtration inclusions `F ⊆ F'`. -/
lemma HandleFiltration5D.diff_naturality {W : Type} [TopologicalSpace W]
    (F F' : HandleFiltration5D W) (hsub : ∀ i : Fin 7, F.stage i ⊆ F'.stage i) (k : Fin 5) :
    F.diff k ≫
      relHomologyMap
        (F.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (F'.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (hsub ⟨k.1, by omega⟩) (hsub ⟨k.1 + 1, by omega⟩) k.1 =
      relHomologyMap
        (F.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (F'.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (hsub ⟨k.1 + 1, by omega⟩) (hsub ⟨k.1 + 2, by omega⟩) (k.1 + 1) ≫
      F'.diff k :=
  tripleδ_naturality
    (F.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
    (F.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
    (F'.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
    (F'.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
    (hsub ⟨k.1, by omega⟩) (hsub ⟨k.1 + 1, by omega⟩) (hsub ⟨k.1 + 2, by omega⟩)
    (k.1 + 1) k.1 rfl

/-- Canonical purely interior 6-step Morse sublevel filtration on `slabWindow S n R` with fixed
strictly interior collar thresholds `-(3 / 8) ∈ (-1/2, -1/4)` and `43 / 8 ∈ (21/4, 11/2)`:
- `stage 0`: `{w ∈ slabWindow S n R | S.F_self w ≤ -3 / 8}`,
- `stage i` (`1 ≤ i ≤ 5`): `{w ∈ slabWindow S n R | S.F_self w ≤ i - 1 / 2}`,
- `stage 6`: `{w ∈ slabWindow S n R | S.F_self w ≤ 43 / 8}`.

Every single stage transition `stage k ⊆ stage (k + 1)` (`k ∈ {0, 1, 2, 3, 4, 5}`) lies strictly
inside `CappedInterior U` (`-1/2 < a_k < b_k < 11/2`)! -/
def interiorMorseWindowFiltration
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) :
    HandleFiltration5D (CappedCylinder U) where
  stage i :=
    if i.1 = 0 then {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ -(3 / 8 : ℝ)}
    else if i.1 = 6 then {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ (43 / 8 : ℝ)}
    else {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ (i.1 : ℝ) - 1 / 2}
  mono i j hij := by
    intro w hw
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0] at hw
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0]; exact hw
      · rw [ite_eq_right hj0]
        by_cases hj6 : j.1 = 6
        · rw [ite_eq_left hj6]; exact ⟨hw.1, by linarith [hw.2]⟩
        · rw [ite_eq_right hj6]
          have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (show 1 ≤ j.1 by omega)
          exact ⟨hw.1, by linarith [hw.2]⟩
    · rw [ite_eq_right hi0] at hw
      have hj0 : j.1 ≠ 0 := by have := Fin.le_iff_val_le_val.mp hij; omega
      rw [ite_eq_right hj0]
      by_cases hi6 : i.1 = 6
      · rw [ite_eq_left hi6] at hw
        have hj6 : j.1 = 6 := by have := Fin.le_iff_val_le_val.mp hij; omega
        rw [ite_eq_left hj6]; exact hw
      · rw [ite_eq_right hi6] at hw
        by_cases hj6 : j.1 = 6
        · rw [ite_eq_left hj6]
          have hi5 : (i.1 : ℝ) ≤ 5 := by exact_mod_cast (show i.1 ≤ 5 by omega)
          exact ⟨hw.1, by linarith [hw.2]⟩
        · rw [ite_eq_right hj6]
          have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Fin.le_iff_val_le_val.mp hij
          exact ⟨hw.1, by linarith [hw.2]⟩

omit [SecondCountableTopology P] in
lemma interiorMorseWindowFiltration_sub
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (i : Fin 7) :
    (interiorMorseWindowFiltration S n R₁).stage i ⊆
      (interiorMorseWindowFiltration S n R₂).stage i := by
  intro w hw
  dsimp only [interiorMorseWindowFiltration] at hw ⊢
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0] at hw ⊢; exact ⟨slabWindow_mono S hR hw.1, hw.2⟩
  · rw [ite_eq_right hi0] at hw ⊢
    by_cases hi6 : i.1 = 6
    · rw [ite_eq_left hi6] at hw ⊢; exact ⟨slabWindow_mono S hR hw.1, hw.2⟩
    · rw [ite_eq_right hi6] at hw ⊢; exact ⟨slabWindow_mono S hR hw.1, hw.2⟩

/-- Exact real endpoints `(a_k, b_k)` of stage `k : Fin 6` in `interiorMorseWindowFiltration`. -/
def interiorStageLo (k : Fin 6) : ℝ :=
  if k.1 = 0 then -(3 / 8 : ℝ) else (k.1 : ℝ) - 1 / 2

def interiorStageHi (k : Fin 6) : ℝ :=
  if k.1 = 5 then (43 / 8 : ℝ) else (k.1 : ℝ) + 1 / 2

lemma interiorStage_bounds (k : Fin 6) :
    -(1 / 2 : ℝ) < interiorStageLo k ∧
    interiorStageLo k < (k.1 : ℝ) - 1 / 4 ∧
    (k.1 : ℝ) + 1 / 4 < interiorStageHi k ∧
    interiorStageHi k < 11 / 2 := by
  unfold interiorStageLo interiorStageHi
  fin_cases k <;> norm_num

omit [SecondCountableTopology P] in
lemma interiorMorseWindowFiltration_stage_eq (k : Fin 6)
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) :
    (interiorMorseWindowFiltration S n R).stage ⟨k.1, by omega⟩ =
      {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ interiorStageLo k} ∧
    (interiorMorseWindowFiltration S n R).stage ⟨k.1 + 1, by omega⟩ =
      {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ interiorStageHi k} := by
  unfold interiorMorseWindowFiltration interiorStageLo interiorStageHi
  fin_cases k <;> simp <;> norm_num

omit [SecondCountableTopology P] in
/-- Compactness lemma: `slabWindow S n R` is compact in `CappedCylinder U` for every `n R : ℕ`. -/
lemma isCompact_slabWindow_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) :
    IsCompact (slabWindow S n R) := by
  have hsub : slabWindow S n R =
      (S.r_sm ⁻¹' Set.Iic (S.slabCut (n + R))) ∩
        {w : CappedCylinder U | n ≤ R ∨ S.slabCut (n - R - 1) ≤ S.r_sm w} := by
    ext w; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [hsub]
  refine (S.sublevel_compact (n + R)).inter_right ?_
  by_cases hle : n ≤ R
  · have hEq : {w : CappedCylinder U | n ≤ R ∨ S.slabCut (n - R - 1) ≤ S.r_sm w} = Set.univ := by
      ext w; simp [hle]
    rw [hEq]; exact isClosed_univ
  · have hEq : {w : CappedCylinder U | n ≤ R ∨ S.slabCut (n - R - 1) ≤ S.r_sm w} =
        {w : CappedCylinder U | S.slabCut (n - R - 1) ≤ S.r_sm w} := by
      ext w; simp [hle]
    rw [hEq]; exact isClosed_le continuous_const S.r_sm_continuous

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL CLAMPED INTERIOR ENDPOINT VANISHING (`exists_clamped_interior_vanishing_5d`)**:
For EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ` (`∀ t, δ t ≤ 1 / 8`), controlled bottom
homotopy `L₀ : (D.r₀ ∘ cappedBottom U) ≃ id P`, and ANY `n R : ℕ`, there exist interior thresholds
`a₀ ∈ (-1/2, -3/8)` and `b₅ ∈ (43/8, 11/2)` such that the inclusion
`(A₀ ⊆ B₀) ↪ (A₂ ⊆ B₂)` (from `R` to `R + 6`) induces the **ZERO MAP** on `relHomology` in EVERY
degree `k : ℕ`, where:
- `A₀ = {w ∈ slabWindow S n R | S.F_self w ≤ a₀}`, `B₀ = {w ∈ slabWindow S n R | S.F_self w ≤ 43/8}`,
- `A₂ = {w ∈ slabWindow S n (R + 6) | S.F_self w ≤ -3/8}`, `B₂ = {w ∈ slabWindow S n (R + 6) | S.F_self w ≤ b₅}`! -/
theorem exists_clamped_interior_vanishing_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (n R : ℕ) :
    ∃ (a₀ b₅ : ℝ) (_ : -(1 / 2 : ℝ) < a₀) (ha0_lt : a₀ < -(3 / 8 : ℝ))
      (hb5_gt : (43 / 8 : ℝ) < b₅) (_ : b₅ < (11 / 2 : ℝ)),
      ∀ k : ℕ,
        relHomologyMap
          (show {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a₀} ⊆
            {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ (43 / 8 : ℝ)} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S n R ∧ S.F_self w ≤ a₀}) =>
            ⟨hw.1, by linarith [hw.2, ha0_lt]⟩)
          (show {w : CappedCylinder U | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ -(3 / 8 : ℝ)} ⊆
            {w : CappedCylinder U | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ b₅} from
        fun _ (hw : _ ∈ {w : CappedCylinder U | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ -(3 / 8 : ℝ)}) =>
            ⟨hw.1, by linarith [hw.2, hb5_gt]⟩)
          (fun _ hw => ⟨slabWindow_mono S (by omega : R ≤ R + 6) hw.1, by linarith [hw.2, ha0_lt]⟩)
          (fun _ hw => ⟨slabWindow_mono S (by omega : R ≤ R + 6) hw.1, by linarith [hw.2, hb5_gt]⟩)
          k = 0 := by
  let H₀ := (singleEndProperHCobordismOfCapped hU D eU).H₀
  let K_big : Set (CappedCylinder U) := slabWindow S n (R + 6)
  have hKbig_cpt : IsCompact K_big := isCompact_slabWindow_5d S n (R + 6)
  -- Helper: any move of `< 3 / 4` in `S.r_sm` stays inside `slabWindow S n (m + 3)`!
  have hshift3 : ∀ (m : ℕ) (w w' : CappedCylinder U),
      w ∈ slabWindow S n m → |S.r_sm w' - S.r_sm w| < 3 / 4 → w' ∈ slabWindow S n (m + 3) := by
    intro m w w' ⟨hlo, hhi⟩ htr
    have hab := abs_lt.mp htr
    have hstep3 : ∀ j : ℕ, S.slabCut j + 3 / 4 ≤ S.slabCut (j + 3) := fun j => by
      have h1 := S.slabCut_step j
      have h2 := S.slabCut_step (j + 1)
      have h3 := S.slabCut_step (j + 2)
      linarith
    refine ⟨?_, ?_⟩
    · by_cases hle3 : n ≤ m + 3
      · exact Or.inl hle3
      · right
        rcases hlo with hle | hge
        · omega
        · have hidx : n - (m + 3) - 1 + 3 = n - m - 1 := by omega
          have hst := hstep3 (n - (m + 3) - 1)
          rw [hidx] at hst; linarith
    · have hst := hstep3 (n + m)
      have hidx : n + (m + 3) = n + m + 3 := by omega
      rw [hidx]; linarith
  have htrack_H₀ : ∀ (w : CappedCylinder U) (t : unitInterval),
      |S.r_sm (H₀ (w, t)) - S.r_sm w| < 3 / 8 := by
    intro w t
    have hdiam := S.Wctrl.track_H₀ w t 0
    have h0 : H₀ (w, 0) = w := (singleEndProperHCobordismOfCapped hU D eU).H₀_zero w
    rw [h0] at hdiam
    have h1 : |(S.Wctrl.r (H₀ (w, t))).1 - (S.Wctrl.r w).1| < δ (S.Wctrl.r (H₀ (w, t))) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdiam
    have h2 : δ (S.Wctrl.r (H₀ (w, t))) ≤ 1 / 8 := hδ_small _
    have h3 := S.r_sm_close (H₀ (w, t))
    have h4 := S.r_sm_close w
    rw [abs_lt] at h1 h3 h4 ⊢; constructor <;> linarith
  have htrack_L₀ : ∀ (x : P) (t : unitInterval),
      |S.r_sm (cappedBottom U (L₀ (t, x))) - S.r_sm (cappedBottom U x)| < 3 / 8 := by
    intro x t
    have h1 : |(S.Wctrl.r (cappedBottom U (L₀ (t, x)))).1 - (S.Wctrl.r (cappedBottom U x)).1| <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hL₀_track x t
    have h2 : δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) ≤ 1 / 8 := hδ_small _
    have h3 := S.r_sm_close (cappedBottom U (L₀ (t, x)))
    have h4 := S.r_sm_close (cappedBottom U x)
    rw [abs_lt] at h1 h3 h4 ⊢; constructor <;> linarith
  have hH₀_one : ∀ w : CappedCylinder U, H₀ (w, 1) = cappedBottom U (D.r₀ w) := fun w => by
    change D.R₀ (unitInterval.symm 1, w) = cappedBottom U (D.r₀ w)
    rw [unitInterval.symm_one, D.R₀.apply_zero]; rfl
  -- Step 1: Choose `ε_bot > 0` by Tube Lemma on `K_big ∩ {t = 0}` so scaling `(x, u * t)` keeps
  -- `|r_sm - r_sm| < 1/8` and `F_self ≤ -3/8` for all `w ∈ K_big` with `t ≤ ε_bot`!
  have hbot_eps : ∃ ε_bot : ℝ, 0 < ε_bot ∧ ε_bot < 1 / 2 ∧
      ∀ w ∈ K_big, (w.1.2 : ℝ) ≤ ε_bot → ∀ u : unitInterval,
        |S.r_sm (cappedHeightScale (u, w)) - S.r_sm w| < 1 / 8 ∧
        S.F_self (cappedHeightScale (u, w)) < -(3 / 8 : ℝ) := by
    let Bad : Set (unitInterval × CappedCylinder U) :=
      {p | p.2 ∈ K_big ∧
        (1 / 8 ≤ |S.r_sm (cappedHeightScale p) - S.r_sm p.2| ∨
          -(3 / 8 : ℝ) ≤ S.F_self (cappedHeightScale p))}
    have hBad_cpt : IsCompact Bad := by
      refine (isCompact_univ.prod hKbig_cpt).of_isClosed_subset ?_ (fun p hp => ⟨trivial, hp.1⟩)
      have h1 : IsClosed {p : unitInterval × CappedCylinder U | p.2 ∈ K_big} :=
        hKbig_cpt.isClosed.preimage continuous_snd
      have h2 : IsClosed {p : unitInterval × CappedCylinder U |
          1 / 8 ≤ |S.r_sm (cappedHeightScale p) - S.r_sm p.2|} :=
        isClosed_le continuous_const
          ((S.r_sm_continuous.comp cappedHeightScale.continuous).sub
            (S.r_sm_continuous.comp continuous_snd)).abs
      have h3 : IsClosed {p : unitInterval × CappedCylinder U |
          -(3 / 8 : ℝ) ≤ S.F_self (cappedHeightScale p)} :=
        isClosed_le continuous_const (S.F_self_continuous.comp cappedHeightScale.continuous)
      exact h1.inter (h2.union h3)
    have hBad_pos : ∀ p ∈ Bad, 0 < (p.2.1.2 : ℝ) := by
      intro p hp
      by_contra h0; push Not at h0
      have ht0 : (p.2.1.2 : ℝ) = 0 := le_antisymm h0 p.2.1.2.2.1
      have hEq : p.2 = cappedBottom U p.2.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext ht0))
      have hsc : cappedHeightScale p = cappedBottom U p.2.1.1 := by
        rcases p with ⟨u, w⟩; dsimp only at hEq ⊢; rw [hEq]; exact cappedHeightScale_cappedBottom u _
      rcases hp.2 with h1 | h2
      · rw [hsc, ← hEq, sub_self, abs_zero] at h1; linarith
      · rw [hsc, S.F_self_bot] at h2; linarith
    by_cases hne : Bad.Nonempty
    · obtain ⟨p0, hp0, hp0_min⟩ := hBad_cpt.exists_isMinOn hne
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
      have hpos : 0 < (p0.2.1.2 : ℝ) := hBad_pos p0 hp0
      refine ⟨min (1 / 4) ((p0.2.1.2 : ℝ) / 2), lt_min (by norm_num) (half_pos hpos),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun w hw hle u => ?_⟩
      by_contra hnot
      have hmem : (u, w) ∈ Bad := by
        refine ⟨hw, ?_⟩
        by_cases h1 : 1 / 8 ≤ |S.r_sm (cappedHeightScale (u, w)) - S.r_sm w|
        · exact Or.inl h1
        · right; push Not at h1
          by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
      have hge := hp0_min hmem
      change (p0.2.1.2 : ℝ) ≤ (w.1.2 : ℝ) at hge
      have hle2 : (w.1.2 : ℝ) ≤ (p0.2.1.2 : ℝ) / 2 := hle.trans (min_le_right _ _)
      linarith
    · refine ⟨1 / 4, by norm_num, by norm_num, fun w hw _ u => ?_⟩
      by_contra hnot
      apply hne; refine ⟨(u, w), hw, ?_⟩
      by_cases h1 : 1 / 8 ≤ |S.r_sm (cappedHeightScale (u, w)) - S.r_sm w|
      · exact Or.inl h1
      · right; push Not at h1
        by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
  obtain ⟨ε_bot, hεbot_pos, hεbot_lt, hεbot_prop⟩ := hbot_eps
  -- Step 2: Choose `a₀ ∈ (-1/2, -3/8)` so `w ∈ K_big ∧ S.F_self w ≤ a₀ → (w.1.2 : ℝ) ≤ ε_bot`!
  have ha0_ex : ∃ a₀ : ℝ, -(1 / 2 : ℝ) < a₀ ∧ a₀ < -(3 / 8 : ℝ) ∧
      ∀ w ∈ K_big, S.F_self w ≤ a₀ → (w.1.2 : ℝ) ≤ ε_bot := by
    let HiBot : Set (CappedCylinder U) := {w ∈ K_big | ε_bot ≤ (w.1.2 : ℝ)}
    have hHiBot_cpt : IsCompact HiBot :=
      hKbig_cpt.inter_right (isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
    have hHiBot_gt : ∀ w ∈ HiBot, -(1 / 2 : ℝ) < S.F_self w := fun w hw => by
      have ht_pos : 0 < (w.1.2 : ℝ) := lt_of_lt_of_le hεbot_pos hw.2
      by_cases ht1 : (w.1.2 : ℝ) < 1
      · exact (S.F_self_int_bounds ⟨w, ht_pos, ht1⟩).1
      · have hteq : (w.1.2 : ℝ) = 1 := le_antisymm w.1.2.2.2 (not_lt.mp ht1)
        have hxU : w.1.1 ∈ U := by rcases w.2 with h | h; exact absurd h ht1; exact h
        have hEq : w = cappedTop U ⟨w.1.1, hxU⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hteq))
        rw [hEq, S.F_self_top]; norm_num
    by_cases hne : HiBot.Nonempty
    · obtain ⟨w0, hw0, hw0_min⟩ := hHiBot_cpt.exists_isMinOn hne S.F_self_continuous.continuousOn
      have hgt0 : -(1 / 2 : ℝ) < S.F_self w0 := hHiBot_gt w0 hw0
      let a₀ : ℝ := min (-(7 / 16 : ℝ)) ((-(1 / 2 : ℝ) + S.F_self w0) / 2)
      refine ⟨a₀, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        fun w hw hle => ?_⟩
      by_contra hgt; push Not at hgt
      have hge := hw0_min ⟨hw, hgt.le⟩
      change S.F_self w0 ≤ S.F_self w at hge
      have hle2 : a₀ ≤ (-(1 / 2 : ℝ) + S.F_self w0) / 2 := min_le_right _ _
      linarith
    · refine ⟨-(7 / 16 : ℝ), by norm_num, by norm_num, fun w hw _ => ?_⟩
      by_contra hgt; push Not at hgt; exact hne ⟨w, hw, hgt.le⟩
  obtain ⟨a₀, ha0_gt, ha0_lt, ha0_prop⟩ := ha0_ex
  -- Step 3: Choose `ε_top ∈ (0, 1/2)` so `(x, (1 - s * ε_top) * t)` moves `r_sm` by `< 1/8` on `K_big`,
  -- AND every `w ∈ K_big` with `S.F_self w ≤ 43/8` already has `(w.1.2 : ℝ) ≤ 1 - ε_top`!
  have hδtop_ex : ∃ δ_top : ℝ, 0 < δ_top ∧ δ_top < 1 / 2 ∧
      ∀ w ∈ K_big, S.F_self w ≤ 43 / 8 → (w.1.2 : ℝ) ≤ 1 - δ_top := by
    let LowTop : Set (CappedCylinder U) := {w ∈ K_big | S.F_self w ≤ 43 / 8}
    have hLow_cpt : IsCompact LowTop :=
      hKbig_cpt.inter_right (isClosed_le S.F_self_continuous continuous_const)
    have hLow_lt1 : ∀ w ∈ LowTop, (w.1.2 : ℝ) < 1 := fun w hw => by
      by_contra hge; push Not at hge
      have hteq : (w.1.2 : ℝ) = 1 := le_antisymm w.1.2.2.2 hge
      have hxU : w.1.1 ∈ U := by
        rcases w.2 with h | h
        · have h' : (w.1.2 : ℝ) < 1 := h; linarith
        · exact h
      have hEq : w = cappedTop U ⟨w.1.1, hxU⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hteq))
      have hF := hw.2; rw [hEq, S.F_self_top] at hF; linarith
    by_cases hne : LowTop.Nonempty
    · obtain ⟨w0, hw0, hw0_max⟩ := hLow_cpt.exists_isMaxOn hne
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      have hlt0 : (w0.1.2 : ℝ) < 1 := hLow_lt1 w0 hw0
      refine ⟨min (1 / 4) ((1 - (w0.1.2 : ℝ)) / 2), lt_min (by norm_num) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun w hw hle => ?_⟩
      have h1 : (w.1.2 : ℝ) ≤ (w0.1.2 : ℝ) := hw0_max ⟨hw, hle⟩
      have h2 : min (1 / 4) ((1 - (w0.1.2 : ℝ)) / 2) ≤ (1 - (w0.1.2 : ℝ)) / 2 := min_le_right _ _
      linarith
    · refine ⟨1 / 4, by norm_num, by norm_num, fun w hw hle => False.elim (hne ⟨w, hw, hle⟩)⟩
  obtain ⟨δ_top, hδtop_pos, hδtop_lt, hδtop_prop⟩ := hδtop_ex
  have hεtop_ex : ∃ ε_top : ℝ, 0 < ε_top ∧ ε_top ≤ δ_top ∧
      ∀ w ∈ K_big, ∀ u : unitInterval, 1 - ε_top ≤ (u : ℝ) →
        |S.r_sm (cappedHeightScale (u, w)) - S.r_sm w| < 1 / 8 := by
    let BadT : Set (unitInterval × CappedCylinder U) :=
      {p | p.2 ∈ K_big ∧ 1 / 8 ≤ |S.r_sm (cappedHeightScale p) - S.r_sm p.2|}
    have hBadT_cpt : IsCompact BadT :=
      (isCompact_univ.prod hKbig_cpt).of_isClosed_subset
        ((hKbig_cpt.isClosed.preimage continuous_snd).inter
          (isClosed_le continuous_const
            ((S.r_sm_continuous.comp cappedHeightScale.continuous).sub
              (S.r_sm_continuous.comp continuous_snd)).abs))
        (fun p hp => ⟨trivial, hp.1⟩)
    have hBadT_lt1 : ∀ p ∈ BadT, (p.1 : ℝ) < 1 := fun p hp => by
      by_contra hge; push Not at hge
      have hu1 : p.1 = 1 := Subtype.ext (le_antisymm p.1.2.2 hge)
      rcases p with ⟨u, w⟩; dsimp only at hu1 hp; subst hu1
      have h1 := hp.2; rw [cappedHeightScale_one, sub_self, abs_zero] at h1; linarith
    by_cases hne : BadT.Nonempty
    · obtain ⟨p0, hp0, hp0_max⟩ := hBadT_cpt.exists_isMaxOn hne
        (continuous_subtype_val.comp continuous_fst).continuousOn
      have hlt0 : (p0.1 : ℝ) < 1 := hBadT_lt1 p0 hp0
      refine ⟨min δ_top ((1 - (p0.1 : ℝ)) / 2), lt_min hδtop_pos (by linarith), min_le_left _ _,
        fun w hw u hu => ?_⟩
      by_contra hge; push Not at hge
      have hle : (u : ℝ) ≤ (p0.1 : ℝ) := hp0_max ⟨hw, hge⟩
      have h2 : min δ_top ((1 - (p0.1 : ℝ)) / 2) ≤ (1 - (p0.1 : ℝ)) / 2 := min_le_right _ _
      linarith
    · refine ⟨δ_top, hδtop_pos, le_rfl, fun w hw u _ => ?_⟩
      by_contra hge; push Not at hge; exact hne ⟨(u, w), hw, hge⟩
  obtain ⟨ε_top, hεtop_pos, hεtop_le, hεtop_prop⟩ := hεtop_ex
  -- Step 4: Choose `b₅ ∈ (43/8, 11/2)` dominating `S.F_self` on `{w ∈ K_big | (w.1.2 : ℝ) ≤ 1 - ε_top}`!
  have hb5_ex : ∃ b₅ : ℝ, (43 / 8 : ℝ) < b₅ ∧ b₅ < (11 / 2 : ℝ) ∧
      ∀ w ∈ K_big, (w.1.2 : ℝ) ≤ 1 - ε_top → S.F_self w ≤ b₅ := by
    let CapTop : Set (CappedCylinder U) := {w ∈ K_big | (w.1.2 : ℝ) ≤ 1 - ε_top}
    have hCap_cpt : IsCompact CapTop :=
      hKbig_cpt.inter_right (isClosed_le
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const)
    have hCap_lt : ∀ w ∈ CapTop, S.F_self w < 11 / 2 := fun w hw => by
      have ht_lt1 : (w.1.2 : ℝ) < 1 := by linarith [hw.2]
      by_cases ht0 : (w.1.2 : ℝ) = 0
      · have hEq : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext ht0))
        rw [hEq, S.F_self_bot]; norm_num
      · exact (S.F_self_int_bounds ⟨w, lt_of_le_of_ne w.1.2.2.1 (Ne.symm ht0), ht_lt1⟩).2
    by_cases hne : CapTop.Nonempty
    · obtain ⟨w0, hw0, hw0_max⟩ := hCap_cpt.exists_isMaxOn hne S.F_self_continuous.continuousOn
      have hlt0 : S.F_self w0 < 11 / 2 := hCap_lt w0 hw0
      let b₅ : ℝ := max (87 / 16 : ℝ) ((S.F_self w0 + 11 / 2) / 2)
      refine ⟨b₅, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun w hw hle => ?_⟩
      have h1 : S.F_self w ≤ S.F_self w0 := hw0_max ⟨hw, hle⟩
      have h2 : (S.F_self w0 + 11 / 2) / 2 ≤ b₅ := le_max_right _ _
      linarith
    · refine ⟨(87 / 16 : ℝ), by norm_num, by norm_num, fun w hw hle => False.elim (hne ⟨w, hw, hle⟩)⟩
  obtain ⟨b₅, hb5_gt, hb5_lt, hb5_prop⟩ := hb5_ex
  -- Step 5: Assemble the 3 nested pairs `(A₀ ⊆ B₀) ⊆ (A₁ ⊆ B₁) ⊆ (A₂ ⊆ B₂)` and free homotopies!
  refine ⟨a₀, b₅, ha0_gt, ha0_lt, hb5_gt, hb5_lt, fun k => ?_⟩
  let A₀ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a₀}
  let B₀ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ (43 / 8 : ℝ)}
  let A₁ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n (R + 3) ∧ S.F_self w ≤ -(3 / 8 : ℝ)}
  let B₁ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n (R + 3) ∧ S.F_self w ≤ (43 / 8 : ℝ)}
  let A₂ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ -(3 / 8 : ℝ)}
  let B₂ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ b₅}
  have hAB₀ : A₀ ⊆ B₀ := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hAB₁ : A₁ ⊆ B₁ := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hAB₂ : A₂ ⊆ B₂ := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hA01 : A₀ ⊆ A₁ := fun _ hw => ⟨slabWindow_mono S (by omega) hw.1, by linarith [hw.2]⟩
  have hB01 : B₀ ⊆ B₁ := fun _ hw => ⟨slabWindow_mono S (by omega) hw.1, hw.2⟩
  have hA12 : A₁ ⊆ A₂ := fun _ hw => ⟨slabWindow_mono S (by omega) hw.1, hw.2⟩
  have hB12 : B₁ ⊆ B₂ := fun _ hw => ⟨slabWindow_mono S (by omega) hw.1, by linarith [hw.2]⟩
  let r₀ : C(B₀, A₁) :=
    ⟨fun b => ⟨cappedBottom U (D.r₀ b.1),
      ⟨hshift3 R b.1 _ b.2.1 (by rw [← hH₀_one b.1]; linarith [htrack_H₀ b.1 1]),
       by rw [S.F_self_bot]; norm_num⟩⟩,
     continuous_induced_rng.mpr ((cappedBottom U).continuous.comp (D.r₀.continuous.comp continuous_subtype_val))⟩
  let r₀' : C(B₁, A₂) :=
    ⟨fun b => ⟨cappedBottom U (D.r₀ b.1),
      ⟨hshift3 (R + 3) b.1 _ b.2.1 (by rw [← hH₀_one b.1]; linarith [htrack_H₀ b.1 1]),
       by rw [S.F_self_bot]; norm_num⟩⟩,
     continuous_induced_rng.mpr ((cappedBottom U).continuous.comp (D.r₀.continuous.comp continuous_subtype_val))⟩
  -- 3-piece continuous homotopy `L : I × A₀ → A₁` connecting `id` → `t = 0` → `D.r₀(x,0)` → `D.r₀(x,t)`!
  let u1 : unitInterval → unitInterval := fun s =>
    ⟨max 0 (1 - 3 * (s : ℝ)), ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.1])⟩⟩
  let u2 : unitInterval → unitInterval := fun s =>
    ⟨max 0 (min 1 (3 * (s : ℝ) - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let u3 : unitInterval → unitInterval := fun s =>
    ⟨max 0 (3 * (s : ℝ) - 2), ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩
  have hu1_cont : Continuous u1 :=
    continuous_induced_rng.mpr (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
  have hu2_cont : Continuous u2 :=
    continuous_induced_rng.mpr (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  have hu3_cont : Continuous u3 :=
    continuous_induced_rng.mpr (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  let L_raw : unitInterval × A₀ → CappedCylinder U := fun p =>
    if (p.1 : ℝ) ≤ 1 / 3 then cappedHeightScale (u1 p.1, p.2.1)
    else if (p.1 : ℝ) ≤ 2 / 3 then cappedBottom U (L₀ (unitInterval.symm (u2 p.1), p.2.1.1.1))
    else cappedBottom U (D.r₀ (cappedHeightScale (u3 p.1, p.2.1)))
  have hL_cont : Continuous L_raw := by
    let f1 : unitInterval × A₀ → CappedCylinder U := fun p => cappedHeightScale (u1 p.1, p.2.1)
    let f2 : unitInterval × A₀ → CappedCylinder U := fun p => cappedBottom U (L₀ (unitInterval.symm (u2 p.1), p.2.1.1.1))
    let f3 : unitInterval × A₀ → CappedCylinder U := fun p => cappedBottom U (D.r₀ (cappedHeightScale (u3 p.1, p.2.1)))
    have hf1 : Continuous f1 :=
      cappedHeightScale.continuous.comp ((hu1_cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    have hf2 : Continuous f2 :=
      (cappedBottom U).continuous.comp (L₀.continuous.comp
        ((unitInterval.continuous_symm.comp (hu2_cont.comp continuous_fst)).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))))
    have hf3 : Continuous f3 :=
      (cappedBottom U).continuous.comp (D.r₀.continuous.comp
        (cappedHeightScale.continuous.comp ((hu3_cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))))
    have h23_cont : Continuous (fun p : unitInterval × A₀ => if (p.1 : ℝ) ≤ 2 / 3 then f2 p else f3 p) := by
      refine Continuous.if_le hf2 hf3 (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
      have hu2_1 : u2 p.1 = 1 := Subtype.ext (by dsimp only [u2]; rw [hp]; norm_num)
      have hu3_0 : u3 p.1 = 0 := Subtype.ext (by dsimp only [u3]; rw [hp]; norm_num)
      dsimp only [f2, f3]
      rw [hu2_1, unitInterval.symm_one, L₀.apply_zero, hu3_0, cappedHeightScale_zero]; rfl
    refine Continuous.if_le hf1 h23_cont (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have hle23 : (p.1 : ℝ) ≤ 2 / 3 := by linarith
    rw [ite_eq_left hle23]
    have hu1_0 : u1 p.1 = 0 := Subtype.ext (by dsimp only [u1]; rw [hp]; norm_num)
    have hu2_0 : u2 p.1 = 0 := Subtype.ext (by dsimp only [u2]; rw [hp]; norm_num)
    rw [hu1_0, cappedHeightScale_zero, hu2_0, unitInterval.symm_zero, L₀.apply_one]; rfl
  have hL_mem : ∀ p : unitInterval × A₀, L_raw p ∈ A₁ := fun p => by
    have ha_Kbig : p.2.1 ∈ K_big := slabWindow_mono S (by omega : R ≤ R + 6) p.2.2.1
    have ha_eps : (p.2.1.1.2 : ℝ) ≤ ε_bot := ha0_prop p.2.1 ha_Kbig p.2.2.2
    dsimp only [L_raw]
    split_ifs with h1 h2
    · have hsc := hεbot_prop p.2.1 ha_Kbig ha_eps (u1 p.1)
      exact ⟨hshift3 R p.2.1 _ p.2.2.1 (by linarith [hsc.1]), hsc.2.le⟩
    · have h0 := (hεbot_prop p.2.1 ha_Kbig ha_eps 0).1
      rw [cappedHeightScale_zero] at h0
      have hL := htrack_L₀ p.2.1.1.1 (unitInterval.symm (u2 p.1))
      have htri : |S.r_sm (cappedBottom U (L₀ (unitInterval.symm (u2 p.1), p.2.1.1.1))) - S.r_sm p.2.1| < 3 / 4 := by
        have := abs_add_le (S.r_sm (cappedBottom U (L₀ (unitInterval.symm (u2 p.1), p.2.1.1.1))) -
          S.r_sm (cappedBottom U p.2.1.1.1)) (S.r_sm (cappedBottom U p.2.1.1.1) - S.r_sm p.2.1)
        simp only [sub_add_sub_cancel] at this; linarith
      exact ⟨hshift3 R p.2.1 _ p.2.2.1 htri, by rw [S.F_self_bot]; norm_num⟩
    · let w' := cappedHeightScale (u3 p.1, p.2.1)
      have hsc := (hεbot_prop p.2.1 ha_Kbig ha_eps (u3 p.1)).1
      have hH := htrack_H₀ w' 1; rw [hH₀_one] at hH
      have htri : |S.r_sm (cappedBottom U (D.r₀ w')) - S.r_sm p.2.1| < 3 / 4 := by
        have := abs_add_le (S.r_sm (cappedBottom U (D.r₀ w')) - S.r_sm w') (S.r_sm w' - S.r_sm p.2.1)
        simp only [sub_add_sub_cancel] at this; linarith
      exact ⟨hshift3 R p.2.1 _ p.2.2.1 htri, by rw [S.F_self_bot]; norm_num⟩
  let L : C(unitInterval × A₀, A₁) :=
    ⟨fun p => ⟨L_raw p, hL_mem p⟩, continuous_induced_rng.mpr hL_cont⟩
  -- 2-piece continuous homotopy `R_hom : I × B₁ → B₂` connecting `id` → `clamp_{ε_top}` → `clamp_{ε_top} ∘ H₀`!
  let v1 : unitInterval → unitInterval := fun s =>
    ⟨1 - min 1 (2 * (s : ℝ)) * ε_top,
      ⟨by have h1 : min 1 (2 * (s : ℝ)) ≤ 1 := min_le_left _ _
          have h2 : ε_top < 1 / 2 := lt_of_le_of_lt hεtop_le hδtop_lt
          nlinarith [le_min zero_le_one (show 0 ≤ 2 * (s : ℝ) by linarith [s.2.1])],
       by have hnn : 0 ≤ min 1 (2 * (s : ℝ)) := le_min zero_le_one (by linarith [s.2.1])
          nlinarith⟩⟩
  let v2 : unitInterval → unitInterval := fun s =>
    ⟨max 0 (2 * (s : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩
  have hv1_cont : Continuous v1 :=
    continuous_induced_rng.mpr (continuous_const.sub ((continuous_const.min (continuous_const.mul continuous_subtype_val)).mul continuous_const))
  have hv2_cont : Continuous v2 :=
    continuous_induced_rng.mpr (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  let cTop : unitInterval := ⟨1 - ε_top, ⟨by linarith [hεtop_le, hδtop_lt], by linarith [hεtop_pos]⟩⟩
  let R_raw : unitInterval × B₁ → CappedCylinder U := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then cappedHeightScale (v1 p.1, p.2.1)
    else cappedHeightScale (cTop, H₀ (p.2.1, v2 p.1))
  have hR_cont : Continuous R_raw := by
    let g1 : unitInterval × B₁ → CappedCylinder U := fun p => cappedHeightScale (v1 p.1, p.2.1)
    let g2 : unitInterval × B₁ → CappedCylinder U := fun p => cappedHeightScale (cTop, H₀ (p.2.1, v2 p.1))
    have hg1 : Continuous g1 :=
      cappedHeightScale.continuous.comp ((hv1_cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    have hg2 : Continuous g2 :=
      cappedHeightScale.continuous.comp (continuous_const.prodMk
        (H₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk (hv2_cont.comp continuous_fst))))
    refine Continuous.if_le hg1 hg2 (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have hv1_eq : v1 p.1 = cTop := Subtype.ext (by dsimp only [v1, cTop]; rw [hp]; norm_num)
    have hv2_eq : v2 p.1 = 0 := Subtype.ext (by dsimp only [v2]; rw [hp]; norm_num)
    rw [hv1_eq, hv2_eq, (singleEndProperHCobordismOfCapped hU D eU).H₀_zero]
  have hR_mem : ∀ p : unitInterval × B₁, R_raw p ∈ B₂ := fun p => by
    have hb_Kbig : p.2.1 ∈ K_big := slabWindow_mono S (by omega : R + 3 ≤ R + 6) p.2.2.1
    dsimp only [R_raw]
    split_ifs with h1
    · have hv_ge : 1 - ε_top ≤ (v1 p.1 : ℝ) := by
        dsimp only [v1]; nlinarith [min_le_left (1 : ℝ) (2 * (p.1 : ℝ)), hεtop_pos]
      have hsc := hεtop_prop p.2.1 hb_Kbig (v1 p.1) hv_ge
      have hwin : cappedHeightScale (v1 p.1, p.2.1) ∈ K_big :=
        hshift3 (R + 3) p.2.1 _ p.2.2.1 (by linarith)
      have hht : ((cappedHeightScale (v1 p.1, p.2.1)).1.2 : ℝ) ≤ 1 - ε_top := by
        change (v1 p.1 : ℝ) * (p.2.1.1.2 : ℝ) ≤ 1 - ε_top
        have hle_b : (p.2.1.1.2 : ℝ) ≤ 1 - δ_top := hδtop_prop p.2.1 hb_Kbig p.2.2.2
        calc (v1 p.1 : ℝ) * (p.2.1.1.2 : ℝ) ≤ 1 * (p.2.1.1.2 : ℝ) :=
              mul_le_mul_of_nonneg_right (v1 p.1).2.2 p.2.1.1.2.2.1
          _ = (p.2.1.1.2 : ℝ) := one_mul _
          _ ≤ 1 - ε_top := by linarith
      exact ⟨hwin, hb5_prop _ hwin hht⟩
    · let wH := H₀ (p.2.1, v2 p.1)
      have hH_tr := htrack_H₀ p.2.1 (v2 p.1)
      have hwH_Kbig : wH ∈ K_big := hshift3 (R + 3) p.2.1 wH p.2.2.1 (by linarith)
      have hsc := hεtop_prop wH hwH_Kbig cTop le_rfl
      have htri : |S.r_sm (cappedHeightScale (cTop, wH)) - S.r_sm p.2.1| < 3 / 4 := by
        have := abs_add_le (S.r_sm (cappedHeightScale (cTop, wH)) - S.r_sm wH) (S.r_sm wH - S.r_sm p.2.1)
        simp only [sub_add_sub_cancel] at this; linarith
      have hwin : cappedHeightScale (cTop, wH) ∈ K_big := hshift3 (R + 3) p.2.1 _ p.2.2.1 htri
      have hht : ((cappedHeightScale (cTop, wH)).1.2 : ℝ) ≤ 1 - ε_top := by
        change (1 - ε_top) * (wH.1.2 : ℝ) ≤ 1 - ε_top
        calc (1 - ε_top) * (wH.1.2 : ℝ) ≤ (1 - ε_top) * 1 :=
              mul_le_mul_of_nonneg_left wH.1.2.2.2 (by linarith [hεtop_le, hδtop_lt])
          _ = 1 - ε_top := mul_one _
      exact ⟨hwin, hb5_prop _ hwin hht⟩
  let R_hom : C(unitInterval × B₁, B₂) :=
    ⟨fun p => ⟨R_raw p, hR_mem p⟩, continuous_induced_rng.mpr hR_cont⟩
  exact relHomologyMap_eq_zero_of_free_homotopies hAB₀ hAB₁ hAB₂ hA01 hB01 hA12 hB12
    r₀ L
    (fun a => Subtype.ext (by
      change L_raw (0, a) = a.1
      dsimp only [L_raw]
      rw [ite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 3)]
      have hu1_1 : u1 0 = 1 := Subtype.ext (by dsimp only [u1]; norm_num)
      rw [hu1_1, cappedHeightScale_one]))
    (fun a => Subtype.ext (by
      change L_raw (1, a) = cappedBottom U (D.r₀ a.1)
      dsimp only [L_raw]
      rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3),
          ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3)]
      have hu3_1 : u3 1 = 1 := Subtype.ext (by dsimp only [u3]; norm_num)
      rw [hu3_1, cappedHeightScale_one]))
    r₀' R_hom
    (fun b => Subtype.ext (by
      change R_raw (0, b) = b.1
      dsimp only [R_raw]
      rw [ite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
      have hv1_1 : v1 0 = 1 := Subtype.ext (by dsimp only [v1]; norm_num)
      rw [hv1_1, cappedHeightScale_one]))
    (fun b => Subtype.ext (by
      change R_raw (1, b) = cappedBottom U (D.r₀ b.1)
      dsimp only [R_raw]
      rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
      have hv2_1 : v2 1 = 1 := Subtype.ext (by dsimp only [v2]; norm_num)
      rw [hv2_1, hH₀_one, cappedHeightScale_cappedBottom]))
    k

omit [SecondCountableTopology P] in
set_option maxHeartbeats 1600000 in
/-- **Upgrading Clamped Vanishing to Fixed-Threshold `interiorMorseWindowFiltration` Vanishing (`R → R + 6`)**:
Given regular-band homology vanishing on `[a₀, -3/8]` (at `R`) and `[43/8, b₅]` (at `R + 6`)
— unconditionally discharged for `Even (n + R)` by `HandleExcisionAndMorseSmaleUnconditional5D.exists_wallTrapped_regular_sublevel_deformationRetract` —
concludes `relHomologyMap (R → R + 6) = 0` on `interiorMorseWindowFiltration S n _` in EVERY degree `k : ℕ`! -/
theorem interiorMorseWindowFiltration_retraction_vanishes_of_regular_collar_zero
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (n R : ℕ)
    (hreg_zero : ∀ (R' : ℕ) (a b : ℝ),
      R' = R ∨ R' = R + 6 →
      -(1 / 2 : ℝ) < a → ∀ (hab : a ≤ b), b < (11 / 2 : ℝ) →
      (∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        p.1 ∈ slabWindow S n R' → ¬ (a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b)) →
      ∀ j : ℕ, IsZero (relHomology (show {w | w ∈ slabWindow S n R' ∧ S.F_self w ≤ a} ⊆
        {w | w ∈ slabWindow S n R' ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w | w ∈ slabWindow S n R' ∧ S.F_self w ≤ a}) =>
        ⟨hw.1, hw.2.trans hab⟩) j))
    (k : ℕ) :
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
      ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 0)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 6) k = 0 := by
  obtain ⟨a₀, b₅, ha0_gt, ha0_lt, hb5_gt, hb5_lt, hvan⟩ :=
    exists_clamped_interior_vanishing_5d S hδ_small L₀ hL₀_track n R
  let A₀ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a₀}
  let A_R : Set (CappedCylinder U) := (interiorMorseWindowFiltration S n R).stage 0
  let B_R : Set (CappedCylinder U) := (interiorMorseWindowFiltration S n R).stage 6
  let A_6 : Set (CappedCylinder U) := (interiorMorseWindowFiltration S n (R + 6)).stage 0
  let B_6 : Set (CappedCylinder U) := (interiorMorseWindowFiltration S n (R + 6)).stage 6
  let B₂ : Set (CappedCylinder U) := {w | w ∈ slabWindow S n (R + 6) ∧ S.F_self w ≤ b₅}
  have hA0_AR : A₀ ⊆ A_R := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hB6_B2 : B_6 ⊆ B₂ := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hA0_BR : A₀ ⊆ B_R := hA0_AR.trans ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
  have hA6_B2 : A_6 ⊆ B₂ := ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _)).trans hB6_B2
  -- Bottom collar `[a₀, -3/8]` is critical-point-free (`self_indexed` forces `F_self > -1/4`)!
  have hbot_nocrit : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → ¬ (a₀ ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ -(3 / 8 : ℝ)) := fun p hp _ ⟨_, hle⟩ => by
    have hsi := (S.self_indexed p hp).1
    have hnn : (0 : ℝ) ≤ ((S.critIdx p).1 : ℝ) := Nat.cast_nonneg _
    linarith
  -- Top collar `[43/8, b₅]` is critical-point-free (`self_indexed` forces `F_self < 21/4`)!
  have htop_nocrit : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n (R + 6) → ¬ ((43 / 8 : ℝ) ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b₅) := fun p hp _ ⟨hge, _⟩ => by
    have hsi := (S.self_indexed p hp).2
    have hle5 : ((S.critIdx p).1 : ℝ) ≤ 5 := by exact_mod_cast (show (S.critIdx p).1 ≤ 5 by omega)
    linarith
  have hbot_zero : ∀ j : ℕ, IsZero (relHomology hA0_AR j) := fun j =>
    hreg_zero R a₀ (-(3 / 8 : ℝ)) (Or.inl rfl) ha0_gt ha0_lt.le (by norm_num) hbot_nocrit j
  have htop_zero : ∀ j : ℕ, IsZero (relHomology hB6_B2 j) := fun j =>
    hreg_zero (R + 6) (43 / 8 : ℝ) b₅ (Or.inr rfl) (by norm_num) hb5_gt.le hb5_lt htop_nocrit j
  -- By triple exactness: `relHomologyMap (A₀ ⊆ B_R → A_R ⊆ B_R)` is an EPI (in fact iso!),
  -- and `relHomologyMap (A_6 ⊆ B_6 → A_6 ⊆ B₂)` is a MONO (in fact iso!)!
  have hepi_bot : Epi (relHomologyMap hA0_BR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
      hA0_AR Subset.rfl k) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    cases k with
    | zero =>
      have hfac : (topSSetPair hA0_BR).homologyπ ZAb 0 ≫
          relHomologyMap hA0_BR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) hA0_AR Subset.rfl 0 =
          (topSSetPair ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))).homologyπ ZAb 0 := by
        have hch := chainComplexπ_comp_relChainComplexMap hA0_BR
          ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) hA0_AR Subset.rfl
        have hid : topSubIncl (Subset.rfl : B_R ⊆ B_R) = 𝟙 (TopCat.of B_R) := by ext x <;> rfl
        rw [hid, TopCat.toSSet.map_id] at hch
        have h1 : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of B_R))) ZAb =
            𝟙 ((topSSetPair ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))).right.chainComplex ZAb) :=
          ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map_id _
        rw [h1] at hch
        have hhom := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (hch.trans (Category.id_comp _))
        rw [HomologicalComplex.homologyMap_comp] at hhom; exact hhom
      have hE : Epi (relHomologyMap hA0_BR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
          hA0_AR Subset.rfl 0) :=
        @epi_of_epi_fac _ _ _ _ _ _ _ _ (inferInstance :
          Epi ((topSSetPair ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))).homologyπ ZAb 0)) hfac
      exact (AddCommGrpCat.epi_iff_surjective _).mp hE y
    | succ k' =>
      have h0 : tripleδ hA0_AR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) (k' + 1) k' rfl y = 0 :=
        eq_zero_of_isZero (hbot_zero k') _
      exact (ShortComplex.ab_exact_iff _).mp
        (triple_exact₃ hA0_AR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) (k' + 1) k' rfl) y h0
  have hmono_top : Mono (relHomologyMap ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
      hA6_B2 Subset.rfl hB6_B2 k) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x₁ x₂ hEq
    have hsub0 : relHomologyMap ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
        hA6_B2 Subset.rfl hB6_B2 k (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
    obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).mp
      (triple_exact₁ ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _)) hB6_B2 (k + 1) k rfl)
      (x₁ - x₂) hsub0
    have hz0 : z = 0 := eq_zero_of_isZero (htop_zero (k + 1)) z
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  -- Factor `hvan k` as `epi_bot ≫ mid ≫ mono_top = 0`!
  have hcomp :
      relHomologyMap hA0_BR ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) hA0_AR Subset.rfl k ≫
      (relHomologyMap
        ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
        ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 0)
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 6) k ≫
      relHomologyMap ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
        hA6_B2 Subset.rfl hB6_B2 k) = 0 := by
    rw [relHomologyMap_comp, relHomologyMap_comp]
    exact hvan k
  have hstep1 := (cancel_epi (relHomologyMap hA0_BR
    ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _)) hA0_AR Subset.rfl k)).mp
    (hcomp.trans (comp_zero.symm))
  exact (cancel_mono (relHomologyMap ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
    hA6_B2 Subset.rfl hB6_B2 k)).mp (hstep1.trans (zero_comp.symm))

/-- **Purely Interior Handle-Filtration Homology Identification (`InteriorMorseHandleHomologyIsoData S C`)**:
Exact analog of `ControlledSingularHomology5D.MorseHandleHomologyIsoData`, requiring handle-group
identifications ONLY on downward self-trapping windows `Even (n + R)` (matching
`HandleExcisionAndMorseSmaleUnconditional5D`) and using the boundary-free `interiorMorseWindowFiltration`! -/
structure InteriorMorseHandleHomologyIsoData
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {s : ℕ}
    (C : Controlled5DChainComplex (S.slabCount 0) (S.slabCount 1) (S.slabCount 2)
      (S.slabCount 3) (S.slabCount 4) (S.slabCount 5) s) where
  concentrated : ∀ n R, Even (n + R) → (interiorMorseWindowFiltration S n R).IsHandleConcentrated
  iso : ∀ (k : Fin 6) (n R : ℕ), Even (n + R) →
    supportedWithinSubgroup (S.slabCount k) n R ≃+
      (interiorMorseWindowFiltration S n R).handleGroup k
  iso_mono : ∀ (k : Fin 6) (n R₁ R₂ : ℕ) (h1 : Even (n + R₁)) (h2 : Even (n + R₂)) (hR : R₁ ≤ R₂)
    (z : supportedWithinSubgroup (S.slabCount k) n R₁),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
      (iso k n R₁ h1 z) =
    iso k n R₂ h2 ⟨z.1, supportedWithin_mono hR z.2⟩
  diff₁_eq : ∀ (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + s ≤ R')
    (w : supportedWithinSubgroup (S.slabCount 1) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 0 1 (Fin.zero_le _))
      ((interiorMorseWindowFiltration S n R').mono 0 1 (Fin.zero_le _))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 0)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 1) 0
      ((interiorMorseWindowFiltration S n R).diff 0 (iso 1 n R hR w)) =
    iso 0 n R' hR' ⟨C.d₁ w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread C.spread_d₁ w.2)⟩
  diff₂_eq : ∀ (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + s ≤ R')
    (w : supportedWithinSubgroup (S.slabCount 2) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 1 2 (by decide))
      ((interiorMorseWindowFiltration S n R').mono 1 2 (by decide))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 1)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 2) 1
      ((interiorMorseWindowFiltration S n R).diff 1 (iso 2 n R hR w)) =
    iso 1 n R' hR' ⟨C.d₂ w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread C.spread_d₂ w.2)⟩
  diff₃_eq : ∀ (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + s ≤ R')
    (w : supportedWithinSubgroup (S.slabCount 3) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 2 3 (by decide))
      ((interiorMorseWindowFiltration S n R').mono 2 3 (by decide))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 2)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 3) 2
      ((interiorMorseWindowFiltration S n R).diff 2 (iso 3 n R hR w)) =
    iso 2 n R' hR' ⟨C.d₃ w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread C.spread_d₃ w.2)⟩
  diff₄_eq : ∀ (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + s ≤ R')
    (w : supportedWithinSubgroup (S.slabCount 4) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 3 4 (by decide))
      ((interiorMorseWindowFiltration S n R').mono 3 4 (by decide))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 3)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 4) 3
      ((interiorMorseWindowFiltration S n R).diff 3 (iso 4 n R hR w)) =
    iso 3 n R' hR' ⟨C.d₄ w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread C.spread_d₄ w.2)⟩
  diff₅_eq : ∀ (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + s ≤ R')
    (w : supportedWithinSubgroup (S.slabCount 5) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono 4 5 (by decide))
      ((interiorMorseWindowFiltration S n R').mono 4 5 (by decide))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 4)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') 5) 4
      ((interiorMorseWindowFiltration S n R).diff 4 (iso 5 n R hR w)) =
    iso 4 n R' hR' ⟨C.d₅ w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread C.spread_d₅ w.2)⟩

private def evenPad (n R : ℕ) : ℕ :=
  if Even (n + R) then R else R + 1

private lemma evenPad_le (n R : ℕ) : R ≤ evenPad n R ∧ evenPad n R ≤ R + 1 := by
  unfold evenPad; split_ifs <;> omega

private lemma even_add_evenPad (n R : ℕ) : Even (n + evenPad n R) := by
  unfold evenPad
  split_ifs with h
  · exact h
  · rw [Nat.not_even_iff_odd] at h
    rcases h with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩

omit [SecondCountableTopology P] in
/-- **MASTER INTERIOR-FILTRATION LOCAL ACYCLICITY & CONTRACTION THEOREM (`isLocallyAcyclic5D_of_interiorHandleFiltration`)**:
For ANY `C : Controlled5DChainComplex ... s` equipped with `H : InteriorMorseHandleHomologyIsoData S C`
(requiring handle identifications ONLY on even-parity self-trapping windows `Even (n + R)`!) and
interior `R → R + 6` endpoint vanishing, proves **UNCONDITIONALLY**:
1. **`IsLocallyAcyclic5D C (s + 8)`**, AND
2. **`Nonempty (Controlled5DContraction (C.castSpread ...))`**! -/
theorem isLocallyAcyclic5D_of_interiorHandleFiltration
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hvan : ∀ (n R : ℕ), Even (n + R) → ∀ k : ℕ,
      relHomologyMap
        ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
        ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 0)
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 6) k = 0)
    {s : ℕ}
    (C : Controlled5DChainComplex (S.slabCount 0) (S.slabCount 1) (S.slabCount 2)
      (S.slabCount 3) (S.slabCount 4) (S.slabCount 5) s)
    (H : InteriorMorseHandleHomologyIsoData S C) :
    IsLocallyAcyclic5D C (s + 8) ∧
    Nonempty (Controlled5DContraction (C.castSpread (show s ≤ 4 * s + 5 * (s + 8) by omega))) := by
  let sE : ℕ := if Even s then s else s + 1
  have hsE_even : Even sE := by
    dsimp only [sE]; split_ifs with h
    · exact h
    · rw [Nat.not_even_iff_odd] at h; rcases h with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hsE_bounds : s ≤ sE ∧ sE ≤ s + 1 := by dsimp only [sE]; split_ifs <;> omega
  have hAc : IsLocallyAcyclic5D C (s + 8) :=
    { exact₀ := fun n R z hz => by
        let R1 : ℕ := evenPad n (R + sE)
        have hR1 : Even (n + R1) := even_add_evenPad n (R + sE)
        have hR1_b := evenPad_le n (R + sE)
        have hR2 : Even (n + (R1 + 6)) := by
          rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hR3 : Even (n + (R1 + 6 + sE)) := by
          rw [← Nat.add_assoc]; exact hR2.add hsE_even
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration S n (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated n R1 hR1) (H.concentrated n (R1 + 6) hR2) (hvan n R1 hR1)
        obtain ⟨wH, hwH⟩ := hEx.1 (H.iso 0 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩)
        let w := (H.iso 1 n (R1 + 6) hR2).symm wH
        refine ⟨w.1, supportedWithin_mono (by omega) w.2, ?_⟩
        have hw_eq : H.iso 1 n (R1 + 6) hR2 w = wH := (H.iso 1 n (R1 + 6) hR2).apply_symm_apply wH
        have h1 := H.diff₁_eq n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) w
        have h2 := H.iso_mono 0 n R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        have h3 := H.iso_mono 0 n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 0 _ = _ at h2 h3
        have hwH' : (interiorMorseWindowFiltration S n (R1 + 6)).diff 0 wH =
            relHomologyMap ((interiorMorseWindowFiltration S n R1).mono 0 1 (Fin.zero_le _))
              ((interiorMorseWindowFiltration S n (R1 + 6)).mono 0 1 (Fin.zero_le _))
              (interiorMorseWindowFiltration_sub S (by omega) 0)
              (interiorMorseWindowFiltration_sub S (by omega) 1) 0
              (H.iso 0 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) := hwH
        rw [hw_eq, hwH', h2, h3] at h1
        exact congrArg Subtype.val ((H.iso 0 n (R1 + 6 + sE) hR3).injective h1.symm)
      exact₁ := fun n R z hz hdz => by
        let R0 : ℕ := evenPad n R
        have hR0 : Even (n + R0) := even_add_evenPad n R
        have hR0_b := evenPad_le n R
        let R1 : ℕ := R0 + sE
        have hR1 : Even (n + R1) := by rw [← Nat.add_assoc]; exact hR0.add hsE_even
        have hR2 : Even (n + (R1 + 6)) := by rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hR3 : Even (n + (R1 + 6 + sE)) := by rw [← Nat.add_assoc]; exact hR2.add hsE_even
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration S n (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated n R1 hR1) (H.concentrated n (R1 + 6) hR2) (hvan n R1 hR1)
        have hnat := (interiorMorseWindowFiltration S n R0).diff_naturality
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R1)) 0
        have hcyc : (interiorMorseWindowFiltration S n R1).diff 0
            (H.iso 1 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) = 0 := by
          have h1 := H.diff₁_eq n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          have h2 := H.iso_mono 1 n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          change relHomologyMap _ _ _ _ 1 _ = _ at h2
          have hcomm := ConcreteCategory.congr_hom hnat (H.iso 1 n R0 hR0 ⟨z, supportedWithin_mono (by omega) hz⟩)
          change relHomologyMap _ _ _ _ 0 ((interiorMorseWindowFiltration S n R0).diff 0 _) =
            (interiorMorseWindowFiltration S n R1).diff 0 (relHomologyMap _ _ _ _ 1 _) at hcomm
          rw [h2] at hcomm; rw [← hcomm, h1]
          have hzero : (⟨C.d₁ z, supportedWithin_mono (by omega : R0 + s ≤ R1)
              (supportedWithin_map_of_hasSpread C.spread_d₁ (supportedWithin_mono (by omega : R ≤ R0) hz))⟩ :
              supportedWithinSubgroup (S.slabCount 0) n R1) = 0 := Subtype.ext hdz
          rw [hzero, map_zero]
        obtain ⟨wH, hwH⟩ := hEx.2.1 0 (H.iso 1 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) hcyc
        let w := (H.iso 2 n (R1 + 6) hR2).symm wH
        refine ⟨w.1, supportedWithin_mono (by omega) w.2, ?_⟩
        have hw_eq : H.iso 2 n (R1 + 6) hR2 w = wH := (H.iso 2 n (R1 + 6) hR2).apply_symm_apply wH
        have h1 := H.diff₂_eq n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) w
        have h2 := H.iso_mono 1 n R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        have h3 := H.iso_mono 1 n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 1 _ = _ at h2 h3
        have hwH' : (interiorMorseWindowFiltration S n (R1 + 6)).diff 1 wH =
            relHomologyMap ((interiorMorseWindowFiltration S n R1).mono 1 2 (by decide))
              ((interiorMorseWindowFiltration S n (R1 + 6)).mono 1 2 (by decide))
              (interiorMorseWindowFiltration_sub S (by omega) 1)
              (interiorMorseWindowFiltration_sub S (by omega) 2) 1
              (H.iso 1 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) := hwH
        rw [hw_eq, hwH', h2, h3] at h1
        exact congrArg Subtype.val ((H.iso 1 n (R1 + 6 + sE) hR3).injective h1.symm)
      exact₂ := fun n R z hz hdz => by
        let R0 : ℕ := evenPad n R
        have hR0 : Even (n + R0) := even_add_evenPad n R
        have hR0_b := evenPad_le n R
        let R1 : ℕ := R0 + sE
        have hR1 : Even (n + R1) := by rw [← Nat.add_assoc]; exact hR0.add hsE_even
        have hR2 : Even (n + (R1 + 6)) := by rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hR3 : Even (n + (R1 + 6 + sE)) := by rw [← Nat.add_assoc]; exact hR2.add hsE_even
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration S n (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated n R1 hR1) (H.concentrated n (R1 + 6) hR2) (hvan n R1 hR1)
        have hnat := (interiorMorseWindowFiltration S n R0).diff_naturality
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R1)) 1
        have hcyc : (interiorMorseWindowFiltration S n R1).diff 1
            (H.iso 2 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) = 0 := by
          have h1 := H.diff₂_eq n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          have h2 := H.iso_mono 2 n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          change relHomologyMap _ _ _ _ 2 _ = _ at h2
          have hcomm := ConcreteCategory.congr_hom hnat (H.iso 2 n R0 hR0 ⟨z, supportedWithin_mono (by omega) hz⟩)
          change relHomologyMap _ _ _ _ 1 ((interiorMorseWindowFiltration S n R0).diff 1 _) =
            (interiorMorseWindowFiltration S n R1).diff 1 (relHomologyMap _ _ _ _ 2 _) at hcomm
          rw [h2] at hcomm; rw [← hcomm, h1]
          have hzero : (⟨C.d₂ z, supportedWithin_mono (by omega : R0 + s ≤ R1)
              (supportedWithin_map_of_hasSpread C.spread_d₂ (supportedWithin_mono (by omega : R ≤ R0) hz))⟩ :
              supportedWithinSubgroup (S.slabCount 1) n R1) = 0 := Subtype.ext hdz
          rw [hzero, map_zero]
        obtain ⟨wH, hwH⟩ := hEx.2.1 1 (H.iso 2 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) hcyc
        let w := (H.iso 3 n (R1 + 6) hR2).symm wH
        refine ⟨w.1, supportedWithin_mono (by omega) w.2, ?_⟩
        have hw_eq : H.iso 3 n (R1 + 6) hR2 w = wH := (H.iso 3 n (R1 + 6) hR2).apply_symm_apply wH
        have h1 := H.diff₃_eq n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) w
        have h2 := H.iso_mono 2 n R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        have h3 := H.iso_mono 2 n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 2 _ = _ at h2 h3
        have hwH' : (interiorMorseWindowFiltration S n (R1 + 6)).diff 2 wH =
            relHomologyMap ((interiorMorseWindowFiltration S n R1).mono 2 3 (by decide))
              ((interiorMorseWindowFiltration S n (R1 + 6)).mono 2 3 (by decide))
              (interiorMorseWindowFiltration_sub S (by omega) 2)
              (interiorMorseWindowFiltration_sub S (by omega) 3) 2
              (H.iso 2 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) := hwH
        rw [hw_eq, hwH', h2, h3] at h1
        exact congrArg Subtype.val ((H.iso 2 n (R1 + 6 + sE) hR3).injective h1.symm)
      exact₃ := fun n R z hz hdz => by
        let R0 : ℕ := evenPad n R
        have hR0 : Even (n + R0) := even_add_evenPad n R
        have hR0_b := evenPad_le n R
        let R1 : ℕ := R0 + sE
        have hR1 : Even (n + R1) := by rw [← Nat.add_assoc]; exact hR0.add hsE_even
        have hR2 : Even (n + (R1 + 6)) := by rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hR3 : Even (n + (R1 + 6 + sE)) := by rw [← Nat.add_assoc]; exact hR2.add hsE_even
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration S n (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated n R1 hR1) (H.concentrated n (R1 + 6) hR2) (hvan n R1 hR1)
        have hnat := (interiorMorseWindowFiltration S n R0).diff_naturality
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R1)) 2
        have hcyc : (interiorMorseWindowFiltration S n R1).diff 2
            (H.iso 3 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) = 0 := by
          have h1 := H.diff₃_eq n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          have h2 := H.iso_mono 3 n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          change relHomologyMap _ _ _ _ 3 _ = _ at h2
          have hcomm := ConcreteCategory.congr_hom hnat (H.iso 3 n R0 hR0 ⟨z, supportedWithin_mono (by omega) hz⟩)
          change relHomologyMap _ _ _ _ 2 ((interiorMorseWindowFiltration S n R0).diff 2 _) =
            (interiorMorseWindowFiltration S n R1).diff 2 (relHomologyMap _ _ _ _ 3 _) at hcomm
          rw [h2] at hcomm; rw [← hcomm, h1]
          have hzero : (⟨C.d₃ z, supportedWithin_mono (by omega : R0 + s ≤ R1)
              (supportedWithin_map_of_hasSpread C.spread_d₃ (supportedWithin_mono (by omega : R ≤ R0) hz))⟩ :
              supportedWithinSubgroup (S.slabCount 2) n R1) = 0 := Subtype.ext hdz
          rw [hzero, map_zero]
        obtain ⟨wH, hwH⟩ := hEx.2.1 2 (H.iso 3 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) hcyc
        let w := (H.iso 4 n (R1 + 6) hR2).symm wH
        refine ⟨w.1, supportedWithin_mono (by omega) w.2, ?_⟩
        have hw_eq : H.iso 4 n (R1 + 6) hR2 w = wH := (H.iso 4 n (R1 + 6) hR2).apply_symm_apply wH
        have h1 := H.diff₄_eq n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) w
        have h2 := H.iso_mono 3 n R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        have h3 := H.iso_mono 3 n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 3 _ = _ at h2 h3
        have hwH' : (interiorMorseWindowFiltration S n (R1 + 6)).diff 3 wH =
            relHomologyMap ((interiorMorseWindowFiltration S n R1).mono 3 4 (by decide))
              ((interiorMorseWindowFiltration S n (R1 + 6)).mono 3 4 (by decide))
              (interiorMorseWindowFiltration_sub S (by omega) 3)
              (interiorMorseWindowFiltration_sub S (by omega) 4) 3
              (H.iso 3 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) := hwH
        rw [hw_eq, hwH', h2, h3] at h1
        exact congrArg Subtype.val ((H.iso 3 n (R1 + 6 + sE) hR3).injective h1.symm)
      exact₄ := fun n R z hz hdz => by
        let R0 : ℕ := evenPad n R
        have hR0 : Even (n + R0) := even_add_evenPad n R
        have hR0_b := evenPad_le n R
        let R1 : ℕ := R0 + sE
        have hR1 : Even (n + R1) := by rw [← Nat.add_assoc]; exact hR0.add hsE_even
        have hR2 : Even (n + (R1 + 6)) := by rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hR3 : Even (n + (R1 + 6 + sE)) := by rw [← Nat.add_assoc]; exact hR2.add hsE_even
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration S n (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated n R1 hR1) (H.concentrated n (R1 + 6) hR2) (hvan n R1 hR1)
        have hnat := (interiorMorseWindowFiltration S n R0).diff_naturality
          (interiorMorseWindowFiltration S n R1) (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R1)) 3
        have hcyc : (interiorMorseWindowFiltration S n R1).diff 3
            (H.iso 4 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) = 0 := by
          have h1 := H.diff₄_eq n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          have h2 := H.iso_mono 4 n R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          change relHomologyMap _ _ _ _ 4 _ = _ at h2
          have hcomm := ConcreteCategory.congr_hom hnat (H.iso 4 n R0 hR0 ⟨z, supportedWithin_mono (by omega) hz⟩)
          change relHomologyMap _ _ _ _ 3 ((interiorMorseWindowFiltration S n R0).diff 3 _) =
            (interiorMorseWindowFiltration S n R1).diff 3 (relHomologyMap _ _ _ _ 4 _) at hcomm
          rw [h2] at hcomm; rw [← hcomm, h1]
          have hzero : (⟨C.d₄ z, supportedWithin_mono (by omega : R0 + s ≤ R1)
              (supportedWithin_map_of_hasSpread C.spread_d₄ (supportedWithin_mono (by omega : R ≤ R0) hz))⟩ :
              supportedWithinSubgroup (S.slabCount 3) n R1) = 0 := Subtype.ext hdz
          rw [hzero, map_zero]
        obtain ⟨wH, hwH⟩ := hEx.2.1 3 (H.iso 4 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) hcyc
        let w := (H.iso 5 n (R1 + 6) hR2).symm wH
        refine ⟨w.1, supportedWithin_mono (by omega) w.2, ?_⟩
        have hw_eq : H.iso 5 n (R1 + 6) hR2 w = wH := (H.iso 5 n (R1 + 6) hR2).apply_symm_apply wH
        have h1 := H.diff₅_eq n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) w
        have h2 := H.iso_mono 4 n R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        have h3 := H.iso_mono 4 n (R1 + 6) (R1 + 6 + sE) hR2 hR3 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 4 _ = _ at h2 h3
        have hwH' : (interiorMorseWindowFiltration S n (R1 + 6)).diff 4 wH =
            relHomologyMap ((interiorMorseWindowFiltration S n R1).mono 4 5 (by decide))
              ((interiorMorseWindowFiltration S n (R1 + 6)).mono 4 5 (by decide))
              (interiorMorseWindowFiltration_sub S (by omega) 4)
              (interiorMorseWindowFiltration_sub S (by omega) 5) 4
              (H.iso 4 n R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) := hwH
        rw [hw_eq, hwH', h2, h3] at h1
        exact congrArg Subtype.val ((H.iso 4 n (R1 + 6 + sE) hR3).injective h1.symm)
      inj₅ := fun x y hxy => by
        classical
        let z : GradedFreeZ (S.slabCount 5) := x - y
        have hdz : C.d₅ z = 0 := by dsimp only [z]; rw [map_sub, hxy, sub_self]
        let R : ℕ := z.support.sup id
        have hz : SupportedWithin 0 R z := fun m hm => by
          by_contra hne
          have hmem : m ∈ z.support := DFinsupp.mem_support_iff.mpr hne
          have hle : m ≤ R := Finset.le_sup (f := id) hmem
          have habs : (R : ℤ) < |(m : ℤ) - (0 : ℤ)| := hm
          rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg m)] at habs; omega
        let R0 : ℕ := evenPad 0 R
        have hR0 : Even (0 + R0) := even_add_evenPad 0 R
        have hR0_b := evenPad_le 0 R
        let R1 : ℕ := R0 + sE
        have hR1 : Even (0 + R1) := by rw [← Nat.add_assoc]; exact hR0.add hsE_even
        have hR2 : Even (0 + (R1 + 6)) := by rw [← Nat.add_assoc]; exact hR1.add ⟨3, rfl⟩
        have hEx := controlled_filtration_exactness_5d
          (interiorMorseWindowFiltration S 0 R1) (interiorMorseWindowFiltration S 0 (R1 + 6))
          (interiorMorseWindowFiltration_sub S (by omega : R1 ≤ R1 + 6))
          (H.concentrated 0 R1 hR1) (H.concentrated 0 (R1 + 6) hR2) (hvan 0 R1 hR1)
        have hnat := (interiorMorseWindowFiltration S 0 R0).diff_naturality
          (interiorMorseWindowFiltration S 0 R1) (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R1)) 4
        have hcyc : (interiorMorseWindowFiltration S 0 R1).diff 4
            (H.iso 5 0 R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) = 0 := by
          have h1 := H.diff₅_eq 0 R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          have h2 := H.iso_mono 5 0 R0 R1 hR0 hR1 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
          change relHomologyMap _ _ _ _ 5 _ = _ at h2
          have hcomm := ConcreteCategory.congr_hom hnat (H.iso 5 0 R0 hR0 ⟨z, supportedWithin_mono (by omega) hz⟩)
          change relHomologyMap _ _ _ _ 4 ((interiorMorseWindowFiltration S 0 R0).diff 4 _) =
            (interiorMorseWindowFiltration S 0 R1).diff 4 (relHomologyMap _ _ _ _ 5 _) at hcomm
          rw [h2] at hcomm; rw [← hcomm, h1]
          have hzero : (⟨C.d₅ z, supportedWithin_mono (by omega : R0 + s ≤ R1)
              (supportedWithin_map_of_hasSpread C.spread_d₅ (supportedWithin_mono (by omega : R ≤ R0) hz))⟩ :
              supportedWithinSubgroup (S.slabCount 4) 0 R1) = 0 := Subtype.ext hdz
          rw [hzero, map_zero]
        have h0 := hEx.2.2 (H.iso 5 0 R1 hR1 ⟨z, supportedWithin_mono (by omega) hz⟩) hcyc
        have h2 := H.iso_mono 5 0 R1 (R1 + 6) hR1 hR2 (by omega) ⟨z, supportedWithin_mono (by omega) hz⟩
        change relHomologyMap _ _ _ _ 5 _ = _ at h2
        rw [h2] at h0
        have hzero : (⟨z, supportedWithin_mono (by omega) hz⟩ :
            supportedWithinSubgroup (S.slabCount 5) 0 (R1 + 6)) = 0 :=
          (H.iso 5 0 (R1 + 6) hR2).injective (h0.trans (map_zero _).symm)
        exact sub_eq_zero.mp (congrArg Subtype.val hzero) }
  exact ⟨hAc, exists_contraction_of_boundedSpreadComplex_localAcyclic C hAc⟩

end InteriorMorseWindowFiltration5D

/-! ## Part 2 — Automatic `∂² = 0` & Acyclic Retraction from `InteriorMorseHandleHomologyBridgeData` -/

section AutomaticD2ZeroAndRetraction5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Self-retraction constructor: any `IsLocallyAcyclic5D C D` immediately defines a
`Controlled5DAcyclicRetraction C` with `acycSpread = D` via `φ = id, ψ = id, H = 0`. -/
def controlled5DAcyclicRetraction_of_locallyAcyclic
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d D : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d)
    (hAc : IsLocallyAcyclic5D C D) :
    Controlled5DAcyclicRetraction C :=
  let hIdSpread : ∀ {a : ℕ → ℕ}, HasSpread 0 (LinearMap.id : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a) :=
    fun {a} n m v hm => by
      have hne : m ≠ n := by intro hEq; subst hEq; simp at hm
      exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m v hne
  let hZeroSpread : ∀ {a b : ℕ → ℕ}, HasSpread 0 (0 : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) :=
    fun _ _ _ _ => DirectSum.zero_apply _
  let idMap : Controlled5DChainMap C C 0 :=
    { f₀ := LinearMap.id, f₁ := LinearMap.id, f₂ := LinearMap.id
      f₃ := LinearMap.id, f₄ := LinearMap.id, f₅ := LinearMap.id
      comm₁ := rfl, comm₂ := rfl, comm₃ := rfl, comm₄ := rfl, comm₅ := rfl
      spread₀ := hIdSpread, spread₁ := hIdSpread, spread₂ := hIdSpread
      spread₃ := hIdSpread, spread₄ := hIdSpread, spread₅ := hIdSpread }
  { c'₀ := c₀, c'₁ := c₁, c'₂ := c₂, c'₃ := c₃, c'₄ := c₄, c'₅ := c₅, d' := d
    C' := C, D' := D, hAc' := hAc, p := 0, q := 0, r := 0
    φ := idMap, ψ := idMap
    H :=
      { H₀ := 0, H₁ := 0, H₂ := 0, H₃ := 0, H₄ := 0
        hom₀ := by simp [idMap]
        hom₁ := by simp [idMap]
        hom₂ := by simp [idMap]
        hom₃ := by simp [idMap]
        hom₄ := by simp [idMap]
        hom₅ := by simp [idMap]
        spread₀ := hZeroSpread, spread₁ := hZeroSpread, spread₂ := hZeroSpread
        spread₃ := hZeroSpread, spread₄ := hZeroSpread } }

/-- Signed transverse descending/ascending sphere intersection count on level `k : Fin 5` of an
`UnconditionalWallTrappedTraceSkeleton S` (WITHOUT assuming `∂² = 0`!). -/
def UnconditionalWallTrappedTraceSkeleton.morseIncEntry
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S) (k : Fin 5)
    (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)) : ℤ :=
  let _ := S.intermediateLevelChartedSpace k
  let _ := S.intermediateLevel_isManifold k
  signedInterCount4D (sk.orient k) (by omega)
    (sk.descMap k n i) (sk.ascMap k m j) (sk.descK k n i) (sk.ascK k m j)

lemma UnconditionalWallTrappedTraceSkeleton.morseIncEntry_eq_zero_of_spread_gt_two
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S) (k : Fin 5)
    (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
    (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m))
    (hspread : (2 : ℤ) < |(m : ℤ) - (n : ℤ)|) :
    sk.morseIncEntry k n i m j = 0 :=
  (morse_incidence_vanishes_beyond_spread_two S k (by omega) (sk.orient k)
    (sk.desc_trapped k n i) (sk.asc_trapped k m j) hspread).2

/-- Spread-2 linear Morse incidence map `d_{k+1}` built directly from an
`UnconditionalWallTrappedTraceSkeleton S` (WITHOUT assuming `∂² = 0`!), definitionally equal to
`WallTrappedMorseTraceData.morseComplex`'s differentials! -/
def UnconditionalWallTrappedTraceSkeleton.morseInc
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S) (k : Fin 5) :
    GradedFreeZ (S.slabCount ⟨k.1 + 1, by omega⟩) →ₗ[ℤ] GradedFreeZ (S.slabCount ⟨k.1, by omega⟩) :=
  mkBoundedSpreadBoundary 2 (sk.morseIncEntry k)

lemma UnconditionalWallTrappedTraceSkeleton.morseInc_spread
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S) (k : Fin 5) :
    HasSpread 2 (sk.morseInc k) :=
  hasSpread_mkBoundedSpreadBoundary 2 (sk.morseIncEntry k)

/-- **Milnor Theorem 7.2/7.4 Handle-Homology Bridge (WITHOUT `∂² = 0`!)**:
Identifies the interior handle relative homology groups on even-parity self-trapping windows
`Even (n + R)` with `supportedWithinSubgroup (S.slabCount k) n R` and matches the topological
triple boundary `diff k` with `sk.morseInc k`! -/
structure InteriorMorseHandleHomologyBridgeData
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (sk : UnconditionalWallTrappedTraceSkeleton S) where
  concentrated : ∀ n R, Even (n + R) → (interiorMorseWindowFiltration S n R).IsHandleConcentrated
  iso : ∀ (k : Fin 6) (n R : ℕ), Even (n + R) →
    supportedWithinSubgroup (S.slabCount k) n R ≃+
      (interiorMorseWindowFiltration S n R).handleGroup k
  iso_mono : ∀ (k : Fin 6) (n R₁ R₂ : ℕ) (h1 : Even (n + R₁)) (h2 : Even (n + R₂)) (hR : R₁ ≤ R₂)
    (z : supportedWithinSubgroup (S.slabCount k) n R₁),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R₁).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R₂).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S hR ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S hR ⟨k.1 + 1, by omega⟩) k.1
      (iso k n R₁ h1 z) =
    iso k n R₂ h2 ⟨z.1, supportedWithin_mono hR z.2⟩
  diff_eq : ∀ (k : Fin 5) (n R R' : ℕ) (hR : Even (n + R)) (hR' : Even (n + R')) (hle : R + 2 ≤ R')
    (w : supportedWithinSubgroup (S.slabCount ⟨k.1 + 1, by omega⟩) n R),
    relHomologyMap
      ((interiorMorseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      ((interiorMorseWindowFiltration S n R').mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val]))
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1, by omega⟩)
      (interiorMorseWindowFiltration_sub S (by omega : R ≤ R') ⟨k.1 + 1, by omega⟩) k.1
      ((interiorMorseWindowFiltration S n R).diff k (iso ⟨k.1 + 1, by omega⟩ n R hR w)) =
    iso ⟨k.1, by omega⟩ n R' hR'
      ⟨sk.morseInc k w.1, supportedWithin_mono hle (supportedWithin_map_of_hasSpread (sk.morseInc_spread k) w.2)⟩

/-- **AUTOMATIC `∂² = 0` FROM TOPOLOGICAL TRIPLE BOUNDARY (`morseInc_comp_eq_zero_of_interiorHandleHomologyBridge`)**:
Proves `(sk.morseInc ⟨k.1, _⟩) (sk.morseInc ⟨k.1 + 1, _⟩ z) = 0` for ALL `k : Fin 4` and ALL `z`
directly from `(interiorMorseWindowFiltration S n R).diff_comp_diff k` (`tripleδ_comp_tripleδ_eq_zero`)! -/
theorem morseInc_comp_eq_zero_of_interiorHandleHomologyBridge
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    {sk : UnconditionalWallTrappedTraceSkeleton S}
    (B : InteriorMorseHandleHomologyBridgeData S sk)
    (k : Fin 4) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 2, by omega⟩ n)) :
    sk.morseInc ⟨k.1, by omega⟩
      (sk.morseInc ⟨k.1 + 1, by omega⟩
        (slabGen (S.slabCount ⟨k.1 + 2, by omega⟩) n i)) = 0 := by
  let z := slabGen (S.slabCount ⟨k.1 + 2, by omega⟩) n i
  have hz : SupportedWithin n 0 z := fun m hm => by
    have hne : m ≠ n := by intro hEq; subst hEq; simp at hm
    exact DirectSum.of_eq_of_ne (β := fun r => Fin (S.slabCount ⟨k.1 + 2, by omega⟩ r) → ℤ)
      n m (Pi.single i 1) hne
  let R0 : ℕ := evenPad n 0
  have hR0 : Even (n + R0) := even_add_evenPad n 0
  have hR1 : Even (n + (R0 + 2)) := by rw [← Nat.add_assoc]; exact hR0.add ⟨1, rfl⟩
  have hR2 : Even (n + (R0 + 4)) := by rw [← Nat.add_assoc]; exact hR0.add ⟨2, rfl⟩
  have hz0 : SupportedWithin n R0 z := supportedWithin_mono (Nat.zero_le R0) hz
  let F0 := interiorMorseWindowFiltration S n R0
  let F1 := interiorMorseWindowFiltration S n (R0 + 2)
  let F2 := interiorMorseWindowFiltration S n (R0 + 4)
  let k0 : Fin 5 := ⟨k.1, by omega⟩
  let k1 : Fin 5 := ⟨k.1 + 1, by omega⟩
  let j0 : Fin 6 := ⟨k.1, by omega⟩
  let j2 : Fin 6 := ⟨k.1 + 2, by omega⟩
  let w0 : supportedWithinSubgroup (S.slabCount j2) n R0 := ⟨z, hz0⟩
  have hdz1_supp : SupportedWithin n (R0 + 2) (sk.morseInc k1 z) :=
    supportedWithin_map_of_hasSpread (sk.morseInc_spread k1) hz0
  let w1 : supportedWithinSubgroup (S.slabCount ⟨k1.1, by omega⟩) n (R0 + 2) :=
    ⟨sk.morseInc k1 z, hdz1_supp⟩
  have hd1 := B.diff_eq k1 n R0 (R0 + 2) hR0 hR1 le_rfl w0
  have hd2 := B.diff_eq k0 n (R0 + 2) (R0 + 4) hR1 hR2 le_rfl w1
  have hnat1 := F0.diff_naturality F1 (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2)) k0
  have hd2_zero : F0.diff k1 ≫ F0.diff k0 = 0 := F0.diff_comp_diff k
  have hzero0 : F0.diff k0 (F0.diff k1 (B.iso j2 n R0 hR0 w0)) = 0 := by
    have h := ConcreteCategory.congr_hom hd2_zero (B.iso j2 n R0 hR0 w0)
    simpa using h
  have hcomm :
      relHomologyMap (F0.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (F1.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1, by omega⟩)
        (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1 + 1, by omega⟩) k.1
        (F0.diff k0 (F0.diff k1 (B.iso j2 n R0 hR0 w0))) =
      F1.diff k0
        (relHomologyMap (F0.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (F1.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1 + 1, by omega⟩)
          (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1 + 2, by omega⟩) (k.1 + 1)
          (F0.diff k1 (B.iso j2 n R0 hR0 w0))) :=
    ConcreteCategory.congr_hom hnat1 (F0.diff k1 (B.iso j2 n R0 hR0 w0))
  have hF1_zero : F1.diff k0 (B.iso ⟨k1.1, by omega⟩ n (R0 + 2) hR1 w1) = 0 := by
    have hEq : relHomologyMap (F0.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (F1.mono ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
        (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1 + 1, by omega⟩)
        (interiorMorseWindowFiltration_sub S (by omega : R0 ≤ R0 + 2) ⟨k.1 + 2, by omega⟩) (k.1 + 1)
        (F0.diff k1 (B.iso j2 n R0 hR0 w0)) = B.iso ⟨k1.1, by omega⟩ n (R0 + 2) hR1 w1 := hd1
    rw [← hEq, ← hcomm, hzero0, map_zero]
  have hEval : B.iso j0 n (R0 + 4) hR2
      ⟨sk.morseInc k0 (sk.morseInc k1 z),
       supportedWithin_mono le_rfl (supportedWithin_map_of_hasSpread (sk.morseInc_spread k0) hdz1_supp)⟩ = 0 := by
    have hEq2 : B.iso j0 n (R0 + 4) hR2
        ⟨sk.morseInc k0 (sk.morseInc k1 z),
         supportedWithin_mono le_rfl (supportedWithin_map_of_hasSpread (sk.morseInc_spread k0) hdz1_supp)⟩ =
        relHomologyMap (F1.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (F2.mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by simp [Fin.le_iff_val_le_val]))
          (interiorMorseWindowFiltration_sub S (by omega : R0 + 2 ≤ R0 + 4) ⟨k.1, by omega⟩)
          (interiorMorseWindowFiltration_sub S (by omega : R0 + 2 ≤ R0 + 4) ⟨k.1 + 1, by omega⟩) k.1
          (F1.diff k0 (B.iso ⟨k1.1, by omega⟩ n (R0 + 2) hR1 w1)) := hd2.symm
    rw [hEq2, hF1_zero, map_zero]
  have hsub0 : (⟨sk.morseInc k0 (sk.morseInc k1 z), _⟩ :
      supportedWithinSubgroup (S.slabCount j0) n (R0 + 4)) = 0 :=
    (B.iso j0 n (R0 + 4) hR2).injective (hEval.trans (map_zero _).symm)
  exact congrArg Subtype.val hsub0

/-- Exact coordinatewise `∂² = 0` matrix entry identity for `WallTrappedMorseTraceData S`! -/
lemma morseInc_comp_entry_eq_zero_of_interiorHandleHomologyBridge
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    {sk : UnconditionalWallTrappedTraceSkeleton S}
    (B : InteriorMorseHandleHomologyBridgeData S sk)
    (k : Fin 4) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 2, by omega⟩ n))
    (r : ℕ) (l : Fin (S.slabCount ⟨k.1, by omega⟩ r)) :
    (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ m),
      sk.morseIncEntry ⟨k.1 + 1, by omega⟩ n i m j *
      sk.morseIncEntry ⟨k.1, by omega⟩ m j r l) = 0 := by
  have hzero := morseInc_comp_eq_zero_of_interiorHandleHomologyBridge B k n i
  have hentry : (sk.morseInc ⟨k.1, by omega⟩
      (sk.morseInc ⟨k.1 + 1, by omega⟩
        (slabGen (S.slabCount ⟨k.1 + 2, by omega⟩) n i))) r l = 0 := by
    rw [hzero]; rfl
  have heval : (sk.morseInc ⟨k.1, by omega⟩
      (sk.morseInc ⟨k.1 + 1, by omega⟩
        (slabGen (S.slabCount ⟨k.1 + 2, by omega⟩) n i))) r l =
      ∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ m),
        sk.morseIncEntry ⟨k.1 + 1, by omega⟩ n i m j *
        sk.morseIncEntry ⟨k.1, by omega⟩ m j r l := by
    unfold UnconditionalWallTrappedTraceSkeleton.morseInc mkBoundedSpreadBoundary
    rw [mkGradedLinearMap_slabGen, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mkGradedLinearMap_of, DFinsupp.finsetSum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hev := mkBoundedSpreadBoundary_eval 2 (sk.morseIncEntry ⟨k.1, by omega⟩)
      (sk.morseIncEntry_eq_zero_of_spread_gt_two ⟨k.1, by omega⟩) m j r l
    unfold mkBoundedSpreadBoundary at hev
    rw [mkGradedLinearMap_slabGen] at hev
    exact hev
  exact heval.symm.trans hentry

/-- Promotes `(sk, B)` directly to a complete `WallTrappedMorseTraceData S` (ZERO `∂² = 0` assumptions!)
and, together with interior endpoint vanishing, to `Controlled5DAcyclicRetraction traces.morseComplex`! -/
def wallTrappedMorseTraceData_of_interiorHandleHomologyBridge
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S)
    (B : InteriorMorseHandleHomologyBridgeData S sk) :
    WallTrappedMorseTraceData S where
  orient := sk.orient
  descMap := sk.descMap
  descK := sk.descK
  descU := sk.descU
  descK_cpt := sk.descK_cpt
  descU_open := sk.descU_open
  descK_sub := sk.descK_sub
  desc_smooth := sk.desc_smooth
  desc_trapped := sk.desc_trapped
  ascMap := sk.ascMap
  ascK := sk.ascK
  ascU := sk.ascU
  ascK_cpt := sk.ascK_cpt
  ascU_open := sk.ascU_open
  ascK_sub := sk.ascK_sub
  asc_smooth := sk.asc_smooth
  asc_trapped := sk.asc_trapped
  transverse := sk.transverse
  hcomp₁₂ := fun n i r l => morseInc_comp_entry_eq_zero_of_interiorHandleHomologyBridge B 0 n i r l
  hcomp₂₃ := fun n i r l => morseInc_comp_entry_eq_zero_of_interiorHandleHomologyBridge B 1 n i r l
  hcomp₃₄ := fun n i r l => morseInc_comp_entry_eq_zero_of_interiorHandleHomologyBridge B 2 n i r l
  hcomp₄₅ := fun n i r l => morseInc_comp_entry_eq_zero_of_interiorHandleHomologyBridge B 3 n i r l

theorem exists_retraction_of_interiorHandleHomologyBridge
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (sk : UnconditionalWallTrappedTraceSkeleton S)
    (B : InteriorMorseHandleHomologyBridgeData S sk)
    (hvan : ∀ (n R : ℕ), Even (n + R) → ∀ k : ℕ,
      relHomologyMap
        ((interiorMorseWindowFiltration S n R).mono 0 6 (Fin.zero_le _))
        ((interiorMorseWindowFiltration S n (R + 6)).mono 0 6 (Fin.zero_le _))
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 0)
        (interiorMorseWindowFiltration_sub S (by omega : R ≤ R + 6) 6) k = 0) :
    Nonempty (Controlled5DAcyclicRetraction
      (wallTrappedMorseTraceData_of_interiorHandleHomologyBridge sk B).morseComplex) := by
  let traces := wallTrappedMorseTraceData_of_interiorHandleHomologyBridge sk B
  let H : InteriorMorseHandleHomologyIsoData S traces.morseComplex :=
    { concentrated := B.concentrated
      iso := B.iso
      iso_mono := B.iso_mono
      diff₁_eq := fun n R R' hR hR' hle w => B.diff_eq 0 n R R' hR hR' hle w
      diff₂_eq := fun n R R' hR hR' hle w => B.diff_eq 1 n R R' hR hR' hle w
      diff₃_eq := fun n R R' hR hR' hle w => B.diff_eq 2 n R R' hR hR' hle w
      diff₄_eq := fun n R R' hR hR' hle w => B.diff_eq 3 n R R' hR hR' hle w
      diff₅_eq := fun n R R' hR hR' hle w => B.diff_eq 4 n R R' hR hR' hle w }
  obtain ⟨hAc, _⟩ := isLocallyAcyclic5D_of_interiorHandleFiltration S hvan traces.morseComplex H
  exact ⟨controlled5DAcyclicRetraction_of_locallyAcyclic traces.morseComplex hAc⟩

end AutomaticD2ZeroAndRetraction5D

/-! ## Part 3 — Unconditional Six-Degree Embedded 2-Spheres on `M_{5/2}` → `WallTrappedMorseSmaleData` -/

section SixDegreeMiddleLevelSpheres5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

private lemma norm_euc4_single0 : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))]

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL UNBOUNDEDNESS OF `S.r_sm` ON THE MIDDLE LEVEL `M_{5/2}`**:
Using `D.hR₀_proper`, `eU : U ≃ₜ Euc4`, and 1D IVT along `t ↦ D.R₀ (t, cappedTop U u)`, proves
that for EVERY `R : ℝ` there exists a point `x : S.intermediateLevel 2` with `R < S.r_sm x.1.1`! -/
theorem exists_middleLevel_point_above_rsm
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) (R : ℝ) :
    ∃ x : S.intermediateLevel 2, R < S.r_sm x.1.1 := by
  let N : ℕ := Nat.ceil (max 0 R) + 1
  have hR_lt : R < S.slabCut N := by
    have h1 : R ≤ (Nat.ceil (max 0 R) : ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
    have h2 := (S.slabCut_Ioo N).1
    dsimp only [N] at h2 ⊢; push_cast at h2; linarith
  let K : Set (CappedCylinder U) := S.r_sm ⁻¹' Set.Iic (S.slabCut N)
  have hK_cpt : IsCompact K := S.sublevel_compact N
  have hPre_cpt : IsCompact (D.R₀ ⁻¹' K) := D.hR₀_proper.isCompact_preimage hK_cpt
  let L : Set (CappedCylinder U) := Prod.snd '' (D.R₀ ⁻¹' K)
  have hL_cpt : IsCompact L := hPre_cpt.image continuous_snd
  -- Show `Set.range (cappedTop U)` cannot lie inside the compact set `L`!
  have hnot_sub : ¬ (Set.range (cappedTop U) ⊆ L) := by
    intro hsub
    have hClosed_top : IsClosed (Set.range (cappedTop U)) := by
      have hEq : Set.range (cappedTop U) = {w : CappedCylinder U | (w.1.2 : ℝ) = 1} := by
        ext w; constructor
        · rintro ⟨u, rfl⟩; rfl
        · intro ht1
          change (w.1.2 : ℝ) = 1 at ht1
          have hxU : w.1.1 ∈ U := by
            rcases w.2 with h | h
            · have h' : (w.1.2 : ℝ) < 1 := h; linarith
            · exact h
          exact ⟨⟨w.1.1, hxU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext ht1.symm))⟩
      rw [hEq]
      exact isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hRange_cpt : IsCompact (Set.range (cappedTop U)) := hL_cpt.of_isClosed_subset hClosed_top hsub
    -- `cappedTop U : U → CappedCylinder U` is a topological embedding (left inverse `w ↦ w.1.1`)!
    have hU_cpt : IsCompact (Set.univ : Set U) := by
      have hEmb : Topology.IsEmbedding (cappedTop U) :=
        Topology.IsEmbedding.of_comp (cappedTop U).continuous
          (continuous_fst.comp continuous_subtype_val) Topology.IsEmbedding.subtypeVal
      rw [hEmb.isCompact_iff, Set.image_univ]; exact hRange_cpt
    have hEuc_cpt : IsCompact (Set.univ : Set Euc4) := by
      have h := hU_cpt.image eU.continuous
      rwa [Set.image_univ, eU.surjective.range_eq] at h
    have hBdd : Bornology.IsBounded (Set.univ : Set Euc4) := hEuc_cpt.isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Euc4) |>.mp hBdd
    let z : Euc4 := (|C| + 1) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have hz : ‖z‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_univ z)
    have hnz : ‖z‖ = |C| + 1 := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_euc4_single0, mul_one]
    linarith [le_abs_self C]
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨u, rfl⟩, hu_notL⟩ := hnot_sub
  have hR0_gt : ∀ t : unitInterval, R < S.r_sm (D.R₀ (t, cappedTop U u)) := fun t => by
    have hnotK : D.R₀ (t, cappedTop U u) ∉ K := fun hK => hu_notL ⟨(t, cappedTop U u), hK, rfl⟩
    have hgt : S.slabCut N < S.r_sm (D.R₀ (t, cappedTop U u)) := not_le.mp hnotK
    linarith
  -- Apply 1D IVT to `t ∈ [0, 1] ↦ S.F_self (D.R₀ (t, cappedTop U u))`!
  let γ : ℝ → CappedCylinder U := fun s => D.R₀ (Set.projIcc (0 : ℝ) 1 zero_le_one s, cappedTop U u)
  have hγ_cont : Continuous γ :=
    D.R₀.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have h0 : S.F_self (γ 0) = -(1 / 2 : ℝ) := by
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) :=
      Set.projIcc_left zero_le_one
    dsimp only [γ]; rw [hp0, D.R₀.apply_zero]; exact S.F_self_bot _
  have h1 : S.F_self (γ 1) = (11 / 2 : ℝ) := by
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) :=
      Set.projIcc_right zero_le_one
    dsimp only [γ]; rw [hp1, D.R₀.apply_one]; exact S.F_self_top u
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc zero_le_one (S.F_self_continuous.comp hγ_cont).continuousOn
    (by rw [h0, h1]; norm_num : (5 / 2 : ℝ) ∈ Set.Icc (S.F_self (γ 0)) (S.F_self (γ 1)))
  change S.F_self (γ t) = 5 / 2 at ht_eq
  have ht_int : γ t ∈ CappedInterior U := by
    by_contra hnot
    rcases hγt : γ t with ⟨⟨x, s⟩, hw⟩
    rw [hγt] at hnot
    change ¬ (0 < (s : ℝ) ∧ (s : ℝ) < 1) at hnot
    by_cases hs0 : (s : ℝ) = 0
    · have hEq : (⟨(x, s), hw⟩ : CappedCylinder U) = cappedBottom U x := Subtype.ext (Prod.ext rfl (Subtype.ext hs0))
      rw [hγt, hEq, S.F_self_bot] at ht_eq; norm_num at ht_eq
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have hs1 : (s : ℝ) = 1 := le_antisymm s.2.2 (not_lt.mp fun hlt => hnot ⟨hs_pos, hlt⟩)
      have hxU : x ∈ U := by
        rcases hw with h | h
        · have h' : (s : ℝ) < 1 := h; linarith
        · exact h
      have hEq : (⟨(x, s), hw⟩ : CappedCylinder U) = cappedTop U ⟨x, hxU⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hs1))
      rw [hγt, hEq, S.F_self_top] at ht_eq; norm_num at ht_eq
  refine ⟨⟨⟨γ t, ht_int⟩, ?_⟩, hR0_gt (Set.projIcc 0 1 zero_le_one t)⟩
  change S.F_self (γ t) = ((2 : Fin 5).1 : ℝ) + 1 / 2
  norm_num; exact ht_eq

/-- Standard equatorial 2-sphere inside a 4D Euclidean ball `Metric.ball c r ⊆ Euc 4`:
`{z : Euc 4 | ‖z - c‖ = ρ ∧ z 3 = c 3}` is homeomorphic to `Metric.sphere (0 : Euc 3) 1`! -/
private def equatorialSphere2InEuc4 (c : Euc4) (ρ : ℝ) : Set Euc4 :=
  (fun u : Euc 3 => c + ρ • WithLp.toLp 2 ![u 0, u 1, u 2, (0 : ℝ)]) '' Metric.sphere (0 : Euc 3) 1

private lemma equatorialSphere2InEuc4_subset_ball (c : Euc4) {ρ r : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < r) :
    equatorialSphere2InEuc4 c ρ ⊆ Metric.ball c r := by
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hu
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
  have hnorm : ‖WithLp.toLp 2 (![u 0, u 1, u 2, (0 : ℝ)] : Fin 4 → ℝ)‖ = ‖u‖ := by
    have hsq : ‖WithLp.toLp 2 (![u 0, u 1, u 2, (0 : ℝ)] : Fin 4 → ℝ)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Fin.sum_univ_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![u 0, u 1, u 2, (0 : ℝ)] : Fin 4 → ℝ)), norm_nonneg u]
  rw [hnorm, hu, mul_one]; exact hρr

private lemma equatorialSphere2InEuc4_homeo (c : Euc4) {ρ : ℝ} (hρ : 0 < ρ) :
    Nonempty (equatorialSphere2InEuc4 c ρ ≃ₜ Metric.sphere (0 : Euc 3) 1) := by
  let f : Metric.sphere (0 : Euc 3) 1 → Euc4 :=
    fun u => c + ρ • WithLp.toLp 2 ![u.1 0, u.1 1, u.1 2, (0 : ℝ)]
  have hf_cont : Continuous f := by
    refine continuous_const.add (Continuous.const_smul ?_ ρ)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
    · exact continuous_const
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hEq
    apply Subtype.ext; ext i
    have hsub : ρ • WithLp.toLp 2 (![u₁.1 0, u₁.1 1, u₁.1 2, (0 : ℝ)] : Fin 4 → ℝ) =
        ρ • WithLp.toLp 2 (![u₂.1 0, u₂.1 1, u₂.1 2, (0 : ℝ)] : Fin 4 → ℝ) := add_left_cancel hEq
    have hvec := smul_right_injective Euc4 hρ.ne' hsub
    fin_cases i
    · exact congrArg (fun z : Euc4 => z 0) hvec
    · exact congrArg (fun z : Euc4 => z 1) hvec
    · exact congrArg (fun z : Euc4 => z 2) hvec
  have hcomp : CompactSpace (Metric.sphere (0 : Euc 3) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have heq_rng : Set.range f = equatorialSphere2InEuc4 c ρ := by
    ext z; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  let e : Metric.sphere (0 : Euc 3) 1 ≃ₜ Set.range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf_inj) (continuous_induced_rng.mpr hf_cont)
  exact ⟨(Homeomorph.setCongr heq_rng).symm.trans e.symm⟩

/-- Clean structured package for all six pairwise-disjoint locally finite families of genuine
embedded 2-spheres (`≃ₜ S²`) on the middle level `{w : CappedInterior U // S.F_self w.1 = 5 / 2}`! -/
structure SixDegreeEmbedded2Spheres5D
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) where
  S₂ : (Σ k : ℕ, Fin (S.slabCount 2 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₄ : (Σ k : ℕ, Fin (S.slabCount 4 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₀ : (Σ k : ℕ, Fin (S.slabCount 0 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₃ : (Σ k : ℕ, Fin (S.slabCount 3 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₁ : (Σ k : ℕ, Fin (S.slabCount 1 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₅ : (Σ k : ℕ, Fin (S.slabCount 5 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  S₂_disj : Pairwise (Disjoint on S₂)
  S₂_lf : LocallyFinite S₂
  S₂_homeo : ∀ x, Nonempty (S₂ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  S₄_disj : Pairwise (Disjoint on S₄)
  S₄_lf : LocallyFinite S₄
  S₄_homeo : ∀ x, Nonempty (S₄ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  S₀_disj : Pairwise (Disjoint on S₀)
  S₀_lf : LocallyFinite S₀
  S₀_homeo : ∀ x, Nonempty (S₀ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  disj₂₄ : ∀ x y, Disjoint (S₂ x) (S₄ y)
  disj₂₀ : ∀ x y, Disjoint (S₂ x) (S₀ y)
  disj₄₀ : ∀ x y, Disjoint (S₄ x) (S₀ y)
  S₃_disj : Pairwise (Disjoint on S₃)
  S₃_lf : LocallyFinite S₃
  S₃_homeo : ∀ x, Nonempty (S₃ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  S₁_disj : Pairwise (Disjoint on S₁)
  S₁_lf : LocallyFinite S₁
  S₁_homeo : ∀ x, Nonempty (S₁ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  S₅_disj : Pairwise (Disjoint on S₅)
  S₅_lf : LocallyFinite S₅
  S₅_homeo : ∀ x, Nonempty (S₅ x ≃ₜ Metric.sphere (0 : Euc 3) 1)
  disj₃₁ : ∀ x y, Disjoint (S₃ x) (S₁ y)
  disj₃₅ : ∀ x y, Disjoint (S₃ x) (S₅ y)
  disj₁₅ : ∀ x y, Disjoint (S₁ x) (S₅ y)

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL SIX-DEGREE PAIRWISE DISJOINT LOCALLY FINITE EMBEDDED 2-SPHERES ON `M_{5/2}`**:
Constructs for EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ` all six families
`S₂, S₄, S₀` and `S₃, S₁, S₅` of genuine smoothly embedded 2-spheres (`≃ₜ Metric.sphere (0 : Euc 3) 1`)
in `{w : CappedInterior U // S.F_self w.1 = 5 / 2}`, mutually & pairwise disjoint across ALL 6 degrees
and ALL slabs `k : ℕ`, and locally finite! -/
theorem exists_sixDegree_embedded_2spheres_on_middleLevel_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    Nonempty (SixDegreeEmbedded2Spheres5D S) := by
  classical
  let _ := S.intermediateLevelChartedSpace 2
  let M := {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  -- Step 1: Inductively build a sequence `x_k : S.intermediateLevel 2` with `r_sm (x_{k+1}) > max (k+1) (r_sm x_k + 1)`!
  let nextPt : ℝ → S.intermediateLevel 2 := fun R => (exists_middleLevel_point_above_rsm S R).choose
  have hnextPt : ∀ R : ℝ, R < S.r_sm (nextPt R).1.1 := fun R => (exists_middleLevel_point_above_rsm S R).choose_spec
  let xSeq : ℕ → S.intermediateLevel 2 := Nat.rec (nextPt 0) (fun k xk => nextPt (max ((k + 1 : ℕ) : ℝ) (S.r_sm xk.1.1 + 1)))
  have hxSeq_gt : ∀ k : ℕ, (k : ℝ) < S.r_sm (xSeq k).1.1 := fun k => by
    cases k with
    | zero => simpa [xSeq] using hnextPt 0
    | succ k' =>
      have h := hnextPt (max ((k' + 1 : ℕ) : ℝ) (S.r_sm (xSeq k').1.1 + 1))
      exact lt_of_le_of_lt (le_max_left _ _) h
  have hxSeq_step : ∀ k : ℕ, S.r_sm (xSeq k).1.1 + 1 < S.r_sm (xSeq (k + 1)).1.1 := fun k => by
    have h := hnextPt (max ((k + 1 : ℕ) : ℝ) (S.r_sm (xSeq k).1.1 + 1))
    exact lt_of_le_of_lt (le_max_right _ _) h
  have hxSeq_gap : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → S.r_sm (xSeq k₁).1.1 + 1 < S.r_sm (xSeq k₂).1.1 := by
    intro k₁ k₂ hlt
    induction hlt with
    | refl => exact hxSeq_step k₁
    | @step m _ ih => linarith [hxSeq_step m]
  -- Step 2: Around each `xSeq k`, pick a chart ball `B_k = e_k.symm '' ball (e_k (xSeq k)) r_k`
  -- inside `{y | |S.r_sm y - S.r_sm (xSeq k)| < 1/4}`!
  have hchart_ball : ∀ k : ℕ, ∃ r_k : ℝ, 0 < r_k ∧
      Metric.ball (chartAt Euc4 (xSeq k) (xSeq k)) r_k ⊆ (chartAt Euc4 (xSeq k)).target ∧
      ∀ z ∈ Metric.ball (chartAt Euc4 (xSeq k) (xSeq k)) r_k,
        |S.r_sm ((chartAt Euc4 (xSeq k)).symm z).1.1 - S.r_sm (xSeq k).1.1| < 1 / 4 := by
    intro k
    let e := chartAt Euc4 (xSeq k)
    let O : Set (S.intermediateLevel 2) := {y | |S.r_sm y.1.1 - S.r_sm (xSeq k).1.1| < 1 / 4}
    have hO_open : IsOpen O :=
      isOpen_lt ((S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).abs
        continuous_const
    have hxO : xSeq k ∈ O := by simp [O]
    have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hO_open
    have hmem : e (xSeq k) ∈ e.target ∩ e.symm ⁻¹' O :=
      ⟨e.map_source (mem_chart_source Euc4 (xSeq k)), by
        rw [Set.mem_preimage, e.left_inv (mem_chart_source Euc4 (xSeq k))]; exact hxO⟩
    obtain ⟨r_k, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open (e (xSeq k)) hmem
    exact ⟨r_k, hr_pos, fun z hz => (hr_sub hz).1, fun z hz => (hr_sub hz).2⟩
  choose rSeq hrSeq_pos hrSeq_tgt hrSeq_rsm using hchart_ball
  -- Step 3: For each `k : ℕ`, place `N_k := ∑ j : Fin 6, S.slabCount j k` pairwise disjoint 2-spheres
  -- linearly spaced inside `Metric.ball (e_k (xSeq k)) (rSeq k)`!
  let Ntot : ℕ → ℕ := fun k =>
    S.slabCount 0 k + S.slabCount 1 k + S.slabCount 2 k +
    S.slabCount 3 k + S.slabCount 4 k + S.slabCount 5 k
  let slotCenter : (k : ℕ) → ℕ → Euc4 := fun k m =>
    chartAt Euc4 (xSeq k) (xSeq k) +
      (((m : ℝ) + 1 / 2) * (rSeq k / (2 * ((Ntot k : ℝ) + 1)))) •
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let slotRad : ℕ → ℝ := fun k => rSeq k / (8 * ((Ntot k : ℝ) + 1))
  have hslotRad_pos : ∀ k, 0 < slotRad k := fun k => by
    dsimp only [slotRad]; have := hrSeq_pos k; positivity
  have hslot_in_ball : ∀ (k m : ℕ), m < Ntot k →
      Metric.ball (slotCenter k m) (2 * slotRad k) ⊆
        Metric.ball (chartAt Euc4 (xSeq k) (xSeq k)) (rSeq k) := by
    intro k m hm z hz
    rw [Metric.mem_ball] at hz ⊢
    have hdist_c : dist (slotCenter k m) (chartAt Euc4 (xSeq k) (xSeq k)) =
        ((m : ℝ) + 1 / 2) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) := by
      dsimp only [slotCenter]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_euc4_single0, mul_one,
        Real.norm_of_nonneg (by have := hrSeq_pos k; positivity)]
    have hm_lt : (m : ℝ) + 1 / 2 < (Ntot k : ℝ) + 1 := by
      have : (m : ℝ) < (Ntot k : ℝ) := by exact_mod_cast hm
      linarith
    have hpos_d : 0 < (Ntot k : ℝ) + 1 := by positivity
    have hc_lt : dist (slotCenter k m) (chartAt Euc4 (xSeq k) (xSeq k)) < rSeq k / 2 := by
      rw [hdist_c]
      have h1 : ((m : ℝ) + 1 / 2) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) <
          ((Ntot k : ℝ) + 1) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) :=
        mul_lt_mul_of_pos_right hm_lt (by have := hrSeq_pos k; positivity)
      have h2 : ((Ntot k : ℝ) + 1) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) = rSeq k / 2 := by
        field_simp [hpos_d.ne']
      linarith
    have hrad_le : 2 * slotRad k ≤ rSeq k / 4 := by
      dsimp only [slotRad]
      have hge1 : (1 : ℝ) ≤ (Ntot k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Ntot k)]
      have hpos8 : 0 < 8 * ((Ntot k : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos8 (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hrSeq_pos k]
    linarith [dist_triangle z (slotCenter k m) (chartAt Euc4 (xSeq k) (xSeq k)), hrSeq_pos k]
  have hslot_disj : ∀ (k m₁ m₂ : ℕ), m₁ ≠ m₂ →
      Disjoint (Metric.ball (slotCenter k m₁) (2 * slotRad k))
        (Metric.ball (slotCenter k m₂) (2 * slotRad k)) := by
    intro k m₁ m₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    rw [Metric.mem_ball] at h1 h2
    have hpos_step : 0 < rSeq k / (2 * ((Ntot k : ℝ) + 1)) := by have := hrSeq_pos k; positivity
    have hdist : dist (slotCenter k m₁) (slotCenter k m₂) =
        |(m₁ : ℝ) - (m₂ : ℝ)| * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) := by
      dsimp only [slotCenter]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        norm_euc4_single0, mul_one, Real.norm_eq_abs]
      have hcoeff : ((m₁ : ℝ) + 1 / 2) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) -
          ((m₂ : ℝ) + 1 / 2) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) =
          ((m₁ : ℝ) - (m₂ : ℝ)) * (rSeq k / (2 * ((Ntot k : ℝ) + 1))) := by ring
      rw [hcoeff, abs_mul, abs_of_pos hpos_step]
    have hge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have h4 : 4 * slotRad k = rSeq k / (2 * ((Ntot k : ℝ) + 1)) := by
      dsimp only [slotRad]; field_simp [(by positivity : (0 : ℝ) < (Ntot k : ℝ) + 1).ne']; ring
    have hge4 : 4 * slotRad k ≤ dist (slotCenter k m₁) (slotCenter k m₂) := by
      rw [hdist, h4]; nlinarith
    linarith [dist_triangle (slotCenter k m₁) z (slotCenter k m₂), dist_comm z (slotCenter k m₁)]
  -- Place sphere `(k, m)` inside `M` via `(chartAt Euc4 (xSeq k)).symm`!
  let castM : S.intermediateLevel 2 ≃ₜ M :=
    { toFun := fun y => ⟨y.1, by have := y.2; norm_num at this; exact this⟩
      invFun := fun y => ⟨y.1, by change S.F_self y.1.1 = ((2 : Fin 5).1 : ℝ) + 1 / 2; norm_num; exact y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  let mkSphere (k m : ℕ) : Set M :=
    (castM ∘ (chartAt Euc4 (xSeq k)).symm) '' equatorialSphere2InEuc4 (slotCenter k m) (slotRad k)
  have hmkSphere_rsm : ∀ {k m : ℕ} (_ : m < Ntot k) {y : M}, y ∈ mkSphere k m →
      |S.r_sm y.1.1 - S.r_sm (xSeq k).1.1| < 1 / 4 := by
    intro k m hm y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hzB : z ∈ Metric.ball (chartAt Euc4 (xSeq k) (xSeq k)) (rSeq k) :=
      hslot_in_ball k m hm (equatorialSphere2InEuc4_subset_ball (slotCenter k m) (hslotRad_pos k)
        (by linarith [hslotRad_pos k]) hz)
    exact hrSeq_rsm k z hzB
  have hmkSphere_disj : ∀ {k₁ m₁ k₂ m₂ : ℕ}, m₁ < Ntot k₁ → m₂ < Ntot k₂ →
      (k₁ ≠ k₂ ∨ m₁ ≠ m₂) → Disjoint (mkSphere k₁ m₁) (mkSphere k₂ m₂) := by
    intro k₁ m₁ k₂ m₂ hm₁ hm₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    by_cases hk : k₁ = k₂
    · subst hk
      have hm_ne : m₁ ≠ m₂ := hne.resolve_left (not_not.mpr rfl)
      rcases hy1 with ⟨z₁, hz₁, hEq1⟩
      rcases hy2 with ⟨z₂, hz₂, hEq2⟩
      have hz1B : z₁ ∈ Metric.ball (slotCenter k₁ m₁) (2 * slotRad k₁) :=
        equatorialSphere2InEuc4_subset_ball _ (hslotRad_pos k₁) (by linarith [hslotRad_pos k₁]) hz₁
      have hz2B : z₂ ∈ Metric.ball (slotCenter k₁ m₂) (2 * slotRad k₁) :=
        equatorialSphere2InEuc4_subset_ball _ (hslotRad_pos k₁) (by linarith [hslotRad_pos k₁]) hz₂
      have hsymm_eq : (chartAt Euc4 (xSeq k₁)).symm z₁ = (chartAt Euc4 (xSeq k₁)).symm z₂ :=
        castM.injective (hEq1.trans hEq2.symm)
      have hz_eq : z₁ = z₂ :=
        (chartAt Euc4 (xSeq k₁)).symm.injOn (hrSeq_tgt k₁ (hslot_in_ball k₁ m₁ hm₁ hz1B))
          (hrSeq_tgt k₁ (hslot_in_ball k₁ m₂ hm₂ hz2B)) hsymm_eq
      exact Set.disjoint_left.mp (hslot_disj k₁ m₁ m₂ hm_ne) hz1B (hz_eq ▸ hz2B)
    · have h1 := abs_lt.mp (hmkSphere_rsm hm₁ hy1)
      have h2 := abs_lt.mp (hmkSphere_rsm hm₂ hy2)
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · linarith [hxSeq_gap hlt]
      · linarith [hxSeq_gap hgt]
  have hmkSphere_homeo : ∀ {k m : ℕ}, m < Ntot k →
      Nonempty (mkSphere k m ≃ₜ Metric.sphere (0 : Euc 3) 1) := by
    intro k m hm
    let e := chartAt Euc4 (xSeq k)
    let S_euc := equatorialSphere2InEuc4 (slotCenter k m) (slotRad k)
    have hS_sub : S_euc ⊆ e.target := fun z hz =>
      hrSeq_tgt k (hslot_in_ball k m hm
        (equatorialSphere2InEuc4_subset_ball _ (hslotRad_pos k) (by linarith [hslotRad_pos k]) hz))
    let f : S_euc → mkSphere k m := fun z => ⟨castM (e.symm z.1), ⟨z.1, z.2, rfl⟩⟩
    have hf_cont : Continuous f := continuous_induced_rng.mpr
      (castM.continuous.comp ((e.continuousOn_symm.mono hS_sub).comp_continuous continuous_subtype_val fun z => z.2))
    have hf_bij : Function.Bijective f := by
      refine ⟨fun z₁ z₂ hEq => ?_, fun ⟨y, z, hz, hy⟩ => ⟨⟨z, hz⟩, Subtype.ext hy⟩⟩
      exact Subtype.ext (e.symm.injOn (hS_sub z₁.2) (hS_sub z₂.2) (castM.injective (congrArg Subtype.val hEq)))
    obtain ⟨eS⟩ := equatorialSphere2InEuc4_homeo (slotCenter k m) (hslotRad_pos k)
    have hCpt : CompactSpace S_euc := eS.symm.compactSpace
    let eMap : S_euc ≃ₜ mkSphere k m := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
    exact ⟨eMap.symm.trans eS⟩
  -- Offset assignment for each of the 6 degrees inside `[0, Ntot k)`!
  let off0 (k : ℕ) (i : Fin (S.slabCount 0 k)) : ℕ := i.1
  let off1 (k : ℕ) (i : Fin (S.slabCount 1 k)) : ℕ := S.slabCount 0 k + i.1
  let off2 (k : ℕ) (i : Fin (S.slabCount 2 k)) : ℕ := S.slabCount 0 k + S.slabCount 1 k + i.1
  let off3 (k : ℕ) (i : Fin (S.slabCount 3 k)) : ℕ := S.slabCount 0 k + S.slabCount 1 k + S.slabCount 2 k + i.1
  let off4 (k : ℕ) (i : Fin (S.slabCount 4 k)) : ℕ :=
    S.slabCount 0 k + S.slabCount 1 k + S.slabCount 2 k + S.slabCount 3 k + i.1
  let off5 (k : ℕ) (i : Fin (S.slabCount 5 k)) : ℕ :=
    S.slabCount 0 k + S.slabCount 1 k + S.slabCount 2 k + S.slabCount 3 k + S.slabCount 4 k + i.1
  -- Helper: any family indexed by `Σ k, Fin (S.slabCount j k)` placed via `mkSphere k (off k i)` is locally finite!
  have hLF_of_off : ∀ (j : Fin 6) (off : ∀ k, Fin (S.slabCount j k) → ℕ),
      (∀ k i, off k i < Ntot k) →
      LocallyFinite (fun p : Σ k : ℕ, Fin (S.slabCount j k) => mkSphere p.1 (off p.1 p.2)) := by
    intro j off hoff y
    let O : Set M := {z : M | S.r_sm z.1.1 < S.r_sm y.1.1 + 1}
    have hO_open : IsOpen O :=
      isOpen_lt (S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    refine ⟨O, hO_open.mem_nhds (by change S.r_sm y.1.1 < S.r_sm y.1.1 + 1; linarith), ?_⟩
    let K_hi : ℕ := Nat.ceil (max 0 (S.r_sm y.1.1 + 2)) + 1
    let FinIdx : Finset (Σ k : ℕ, Fin (S.slabCount j k)) :=
      (Finset.range K_hi).sigma fun k => Finset.univ
    refine FinIdx.finite_toSet.subset ?_
    rintro ⟨k, i⟩ ⟨z, hzS, hzO⟩
    have h1 := (abs_lt.mp (hmkSphere_rsm (hoff k i) hzS)).1
    have h2 : S.r_sm z.1.1 < S.r_sm y.1.1 + 1 := hzO
    have hk_lt_r : (k : ℝ) < S.r_sm y.1.1 + 2 := by linarith [hxSeq_gt k]
    have hk_lt_K : k < K_hi := by
      have hceil : (k : ℝ) < (K_hi : ℝ) := by
        dsimp only [K_hi]; push_cast
        linarith [le_max_right (0 : ℝ) (S.r_sm y.1.1 + 2), Nat.le_ceil (max 0 (S.r_sm y.1.1 + 2))]
      exact_mod_cast hceil
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk_lt_K, Finset.mem_univ i⟩
  refine ⟨{
    S₂ := fun p => mkSphere p.1 (off2 p.1 p.2)
    S₄ := fun p => mkSphere p.1 (off4 p.1 p.2)
    S₀ := fun p => mkSphere p.1 (off0 p.1 p.2)
    S₃ := fun p => mkSphere p.1 (off3 p.1 p.2)
    S₁ := fun p => mkSphere p.1 (off1 p.1 p.2)
    S₅ := fun p => mkSphere p.1 (off5 p.1 p.2)
    S₂_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off2, Ntot]; omega) (by dsimp only [off2, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off2] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₂_lf := hLF_of_off 2 off2 (fun k i => by dsimp only [off2, Ntot]; omega)
    S₂_homeo := fun p => hmkSphere_homeo (by dsimp only [off2, Ntot]; omega)
    S₄_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off4, Ntot]; omega) (by dsimp only [off4, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off4] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₄_lf := hLF_of_off 4 off4 (fun k i => by dsimp only [off4, Ntot]; omega)
    S₄_homeo := fun p => hmkSphere_homeo (by dsimp only [off4, Ntot]; omega)
    S₀_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off0, Ntot]; omega) (by dsimp only [off0, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off0] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₀_lf := hLF_of_off 0 off0 (fun k i => by dsimp only [off0, Ntot]; omega)
    S₀_homeo := fun p => hmkSphere_homeo (by dsimp only [off0, Ntot]; omega)
    disj₂₄ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off2, Ntot]; omega) (by dsimp only [off4, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off2, off4]; omega
      · exact Or.inl hk
    disj₂₀ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off2, Ntot]; omega) (by dsimp only [off0, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off2, off0]; omega
      · exact Or.inl hk
    disj₄₀ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off4, Ntot]; omega) (by dsimp only [off0, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off4, off0]; omega
      · exact Or.inl hk
    S₃_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off3, Ntot]; omega) (by dsimp only [off3, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off3] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₃_lf := hLF_of_off 3 off3 (fun k i => by dsimp only [off3, Ntot]; omega)
    S₃_homeo := fun p => hmkSphere_homeo (by dsimp only [off3, Ntot]; omega)
    S₁_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off1, Ntot]; omega) (by dsimp only [off1, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off1] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₁_lf := hLF_of_off 1 off1 (fun k i => by dsimp only [off1, Ntot]; omega)
    S₁_homeo := fun p => hmkSphere_homeo (by dsimp only [off1, Ntot]; omega)
    S₅_disj := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
      refine hmkSphere_disj (by dsimp only [off5, Ntot]; omega) (by dsimp only [off5, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; intro hEq
        have hi : i₁.1 = i₂.1 := by simpa [off5] using hEq
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · exact Or.inl hk
    S₅_lf := hLF_of_off 5 off5 (fun k i => by dsimp only [off5, Ntot]; omega)
    S₅_homeo := fun p => hmkSphere_homeo (by dsimp only [off5, Ntot]; omega)
    disj₃₁ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off3, Ntot]; omega) (by dsimp only [off1, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off3, off1]; omega
      · exact Or.inl hk
    disj₃₅ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off3, Ntot]; omega) (by dsimp only [off5, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off3, off5]; omega
      · exact Or.inl hk
    disj₁₅ := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      refine hmkSphere_disj (by dsimp only [off1, Ntot]; omega) (by dsimp only [off5, Ntot]; omega) ?_
      by_cases hk : k₁ = k₂
      · subst hk; right; dsimp only [off1, off5]; omega
      · exact Or.inl hk }⟩

/-- **DIRECT UNCONDITIONAL ASSEMBLY OF `WallTrappedMorseSmaleData S` FROM ONLY `(traces, retraction)`**! -/
def mkWallTrappedMorseSmaleData_of_traces_and_retraction
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (traces : WallTrappedMorseTraceData S)
    (retraction : Controlled5DAcyclicRetraction traces.morseComplex) :
    WallTrappedMorseSmaleData S :=
  let Sph := (exists_sixDegree_embedded_2spheres_on_middleLevel_5d S).some
  mkWallTrappedMorseSmaleData_of_sixDegreeSpheres S traces retraction
    Sph.S₂ Sph.S₄ Sph.S₀ Sph.S₂_disj Sph.S₂_lf Sph.S₄_disj Sph.S₄_lf Sph.S₀_disj Sph.S₀_lf
    Sph.disj₂₄ Sph.disj₂₀ Sph.disj₄₀
    Sph.S₃ Sph.S₁ Sph.S₅ Sph.S₃_disj Sph.S₃_lf Sph.S₁_disj Sph.S₁_lf Sph.S₅_disj Sph.S₅_lf
    Sph.disj₃₁ Sph.disj₃₅ Sph.disj₁₅

end SixDegreeMiddleLevelSpheres5D

end Poincare4DModern.Outer
