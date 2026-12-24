import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleDETInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_1GeometricCasson4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_28UnconditionalLocalTowerToDET

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Shared Multi-Scale Prop. 16.1–16.2 / Ch. 17–28 Interface (`TwoScaleProp16Interface4D`)

Provides the paradox-free, 100% mathematically faithful bridge between Pillar 1A
(`BKKPR15_16GlobalProp16Unconditional4D`) and Pillar 1B
(`BKKPR17_18UnconditionalHeightRaisingAndSqueezing4D`) over the upgraded multi-scale,
immersion-regular `TwoScaleGenuineSmoothCInfDETInput` / `TwoScaleGenuineSmoothCInfDETStatement`:

1. **`OuterWhitneyCollar4D` & `FlatFramedDiskEmbedding.glueOuterCollar`**:
   Glues ANY topological interior flat disc `W_int : FlatFramedDiskEmbedding b_int` to a smooth
   outer annular collar `C : OuterWhitneyCollar4D b_int b_full` on `{1/4 ≤ ‖u‖ ≤ 1} × D²` with
   **ZERO pointwise `overlap_eq`** and **ZERO Invariance of Domain**: openness at seam points
   `{‖u‖ = 1/2} × OpenD2` follows directly from the set inclusion of the open inner collar
   `{1/4 < ‖u‖ < 1/2} × OpenD2 ⊆ W_int.map '' handleInterior`!
2. **`TwoScaleWhitneyCollarExtension`**:
   Standalone (non-circular) Whitney collar extension record linking `disc'` and `W_int` to
   pairwise disjoint flat Whitney move charts `W_full`.
3. **`TwoScaleProp16_1Output P δ_out η_fill`**:
   All 25 BKKPR Prop. 16.1 fields at geometric scale `δ_out` and complement filling scale
   `(δ_out, η_fill)`, PLUS the outer smooth Whitney collar `outerCollar k` and
   `collar_extension_of_flat_interior` faithfully connecting `OG.b_W` to all double points of
   `OG.disc'`.
4. **`flatFramedDiskFamilyOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`**,
   **`exists_twoScale_union_of_discs_one_storey_capped_towers`**, and
   **`flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_union_towers`**:
   Complete paradox-free scale ladder `ε → ε_W → ε_int → ε_T → ε₁ → η_fill → η₀ → δ_out`.
5. **`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`**:
   Master glue theorem proving `TwoScaleGenuineSmoothCInfDETStatement` directly from Pillar 1A +
   Pillar 1B.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Overlap-Free Outer Collar Gluing (`OuterWhitneyCollar4D` & `glueOuterCollar`) -/

section OverlapFreeOuterCollarGluing

private lemma isOpen_handleInterior_ts : IsOpen handleInterior :=
  (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))

private lemma compactSpace_standardHandle_ts : CompactSpace StandardHandle := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

/-- **Smooth/Topological Outer Whitney Collar (`OuterWhitneyCollar4D b_int b_full`)**:
Independent of any interior flat disc `W_int`! Embeds `outerCollarAnnulus = {1/4 ≤ ‖u‖ ≤ 1} × D²`
into `M \ K` with:
- inner seam `{‖u‖ = 1/2} × D²` agreeing with `b_int`,
- outer boundary `{‖u‖ = 1} × D²` agreeing with `b_full`,
- open 4D collar interior `{1/4 < ‖u‖ < 1} × OpenD2`. -/
structure OuterWhitneyCollar4D
    {M : Type} [MetricSpace M] {K K_int : Set M}
    (b_int : FramedDiskBoundary M K_int)
    (b_full : FramedDiskBoundary M K) where
  hK_sub : K ⊆ K_int
  collarMap : outerCollarAnnulus → M
  isEmbedding : Topology.IsEmbedding collarMap
  isOpen_collarInt :
    IsOpen (collarMap '' {p : outerCollarAnnulus |
      (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧ ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1})
  seam_eq : ∀ (p : attachingRegion),
    collarMap ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num⟩ = b_int.map p
  outer_eq : ∀ (p : attachingRegion),
    collarMap ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
      have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      linarith⟩ = b_full.map p
  disjoint_K : Disjoint (Set.range collarMap) K

/-- Outer half of `outerCollarAnnulus`: `{1/2 < ‖u‖ ≤ 1} × D²`. -/
def outerCollarOuterHalf : Set outerCollarAnnulus :=
  {p : outerCollarAnnulus | (1 / 2 : ℝ) < ‖(p.1.1 : Euc 2)‖}

/-- Closed outer half of `outerCollarAnnulus`: `{1/2 ≤ ‖u‖ ≤ 1} × D²` (compact!). -/
def outerCollarClosedHalf : Set outerCollarAnnulus :=
  {p : outerCollarAnnulus | (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖}

lemma isCompact_outerCollarClosedHalf : IsCompact outerCollarClosedHalf := by
  have hcpt : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have : CompactSpace StandardHandle := compactSpace_standardHandle_ts
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hcl : IsClosed outerCollarClosedHalf :=
    isClosed_le continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
  exact hcl.isCompact

/-- Open inner half of `outerCollarAnnulus`: `{1/4 < ‖u‖ < 1/2} × OpenD2`. -/
def outerCollarInnerOpen : Set outerCollarAnnulus :=
  {p : outerCollarAnnulus |
    (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧ ‖(p.1.1 : Euc 2)‖ < 1 / 2 ∧ ‖(p.1.2 : Euc 2)‖ < 1}

/-- **Overlap-Free Collar Gluing (`FlatFramedDiskEmbedding.glueOuterCollar`)**:
Glues ANY `W_int : FlatFramedDiskEmbedding b_int` (on `{‖u‖ ≤ 1/2} × D²`, rescaled radially by `2`)
with `C : OuterWhitneyCollar4D b_int b_full` (on `{1/2 ≤ ‖u‖ ≤ 1} × D²`) along `{‖u‖ = 1/2} × D²`
requiring ONLY set disjointness of the outer half and set inclusion of the open inner collar into
`W_int.map '' handleInterior` (ZERO pointwise `overlap_eq`!). -/
def FlatFramedDiskEmbedding.glueOuterCollar
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int)
    (C : OuterWhitneyCollar4D b_int b_full)
    (hOuter_disj : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W_int.map))
    (hInner_sub : C.collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior) :
    FlatFramedDiskEmbedding b_full := by
  classical
  let f : StandardHandle → M := fun p =>
    if h : ‖(p.1 : Euc 2)‖ ≤ 1 / 2 then
      W_int.map (⟨(2 : ℝ) • (p.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩, p.2)
    else
      C.collarMap ⟨p, by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖; linarith⟩
  have hf_le : ∀ (p : StandardHandle) (h : ‖(p.1 : Euc 2)‖ ≤ 1 / 2),
      f p = W_int.map (⟨(2 : ℝ) • (p.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩, p.2) := fun p h => dite_eq_left h
  have hf_ge : ∀ (p : StandardHandle) (h : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖),
      f p = C.collarMap ⟨p, by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖; linarith⟩ := by
    intro p h
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · have heq : ‖(p.1 : Euc 2)‖ = 1 / 2 := le_antisymm hle h
      rw [hf_le p hle]
      let u2 : ClosedD2 := ⟨(2 : ℝ) • (p.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]
        norm_num⟩
      let q_att : attachingRegion := ⟨(u2, p.2),
        mem_sphere_zero_iff_norm.mpr (by
          change ‖(2 : ℝ) • (p.1 : Euc 2)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]; norm_num)⟩
      have hw : W_int.map q_att.1 = b_int.map q_att := W_int.agrees_boundary q_att
      have hs := C.seam_eq q_att
      have harg : (⟨(⟨(1 / 2 : ℝ) • (q_att.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp q_att.2]; norm_num⟩, q_att.1.2), by
          change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q_att.1.1 : Euc 2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp q_att.2]
          norm_num⟩ : outerCollarAnnulus) = ⟨p, by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖; linarith⟩ := by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          change (1 / 2 : ℝ) • ((2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
          rw [smul_smul]; norm_num
        · rfl
      rw [harg] at hs
      exact hw.trans hs.symm
    · exact dite_eq_right hle
  -- 1. Continuity by closed cover `S₁ ∪ S₂ = univ`
  let S₁ : Set StandardHandle := {p | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}
  let S₂ : Set StandardHandle := {p | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hS₁_cl : IsClosed S₁ :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).norm) continuous_const
  have hS₂_cl : IsClosed S₂ :=
    isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).norm)
  have hcont₁ : ContinuousOn f S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g₁ : S₁ → StandardHandle := fun p =>
      (⟨(2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := p.2; linarith⟩, p.1.2)
    have hg₁ : Continuous g₁ := by
      have h1 : Continuous (fun p : S₁ => (2 : ℝ) • (p.1.1 : Euc 2)) :=
        (continuous_const_smul (2 : ℝ)).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      have h2 : Continuous (fun p : S₁ => p.1.2) :=
        continuous_snd.comp continuous_subtype_val
      exact (Continuous.subtype_mk h1 _).prodMk h2
    have hEq : S₁.domRestrict f = W_int.map ∘ g₁ := funext fun p => hf_le p.1 p.2
    rw [hEq]
    exact W_int.isEmbedding.continuous.comp hg₁
  have hcont₂ : ContinuousOn f S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g₂ : S₂ → outerCollarAnnulus := fun p =>
      ⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; have hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith⟩
    have hg₂ : Continuous g₂ := Continuous.subtype_mk continuous_subtype_val _
    have hEq : S₂.domRestrict f = C.collarMap ∘ g₂ := funext fun p => hf_ge p.1 p.2
    rw [hEq]
    exact C.isEmbedding.continuous.comp hg₂
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ]
    have hcov : S₁ ∪ S₂ = Set.univ := by ext p; simp [S₁, S₂, le_total]
    rw [← hcov]
    exact hcont₁.union_of_isClosed hcont₂ hS₁_cl hS₂_cl
  -- 2. Injectivity
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    by_cases h1 : ‖(p₁.1 : Euc 2)‖ ≤ 1 / 2 <;> by_cases h2 : ‖(p₂.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hf_le p₁ h1, hf_le p₂ h2] at hEq
      have harg := W_int.isEmbedding.injective hEq
      apply Prod.ext
      · apply Subtype.ext
        have hu : (2 : ℝ) • (p₁.1 : Euc 2) = (2 : ℝ) • (p₂.1 : Euc 2) :=
          congrArg (fun q : StandardHandle => (q.1 : Euc 2)) harg
        exact smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) hu
      · exact (Prod.mk.inj harg).2
    · exfalso
      have hgt : (1 / 2 : ℝ) < ‖(p₂.1 : Euc 2)‖ := not_le.mp h2
      rw [hf_le p₁ h1, hf_ge p₂ hgt.le] at hEq
      exact Set.disjoint_left.mp hOuter_disj
        ⟨⟨p₂, by change (1 / 4 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖; linarith⟩, hgt, rfl⟩
        ⟨_, hEq⟩
    · exfalso
      have hgt : (1 / 2 : ℝ) < ‖(p₁.1 : Euc 2)‖ := not_le.mp h1
      rw [hf_ge p₁ hgt.le, hf_le p₂ h2] at hEq
      exact Set.disjoint_left.mp hOuter_disj
        ⟨⟨p₁, by change (1 / 4 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖; linarith⟩, hgt, rfl⟩
        ⟨_, hEq.symm⟩
    · rw [hf_ge p₁ (not_le.mp h1).le, hf_ge p₂ (not_le.mp h2).le] at hEq
      exact congrArg Subtype.val (C.isEmbedding.injective hEq)
  have : CompactSpace StandardHandle := compactSpace_standardHandle_ts
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  -- Helper: `W_int.map '' handleInterior ⊆ f '' handleInterior`
  have hWint_sub_fint : W_int.map '' handleInterior ⊆ f '' handleInterior := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq1_lt : ‖(q.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hq1
    let p : StandardHandle := (⟨(1 / 2 : ℝ) • (q.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith⟩, q.2)
    have hp_norm : ‖(p.1 : Euc 2)‖ < 1 / 2 := by
      change ‖(1 / 2 : ℝ) • (q.1 : Euc 2)‖ < 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    refine ⟨p, ⟨mem_ball_zero_iff.mpr (by linarith), hq2⟩, ?_⟩
    rw [hf_le p hp_norm.le]
    congr 1; apply Prod.ext
    · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (q.1 : Euc 2)) = (q.1 : Euc 2)
      rw [smul_smul]; norm_num
    · rfl
  -- 3. Openness of `f '' handleInterior` (including seam points `{‖u‖ = 1/2} × OpenD2`!)
  have hf_open_int : IsOpen (f '' handleInterior) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hp1_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp1
    have hp2_lt : ‖(p.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp2
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1 / 2
    · have hmem : f p ∈ W_int.map '' handleInterior := by
        rw [hf_le p hlt.le]
        let q_sc : StandardHandle := (⟨(2 : ℝ) • (p.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          linarith⟩, p.2)
        refine ⟨q_sc, ⟨mem_ball_zero_iff.mpr ?_, hp2⟩, rfl⟩
        change ‖(2 : ℝ) • (p.1 : Euc 2)‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      exact Filter.mem_of_superset (W_int.isOpen_interior.mem_nhds hmem) hWint_sub_fint
    · have hge : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := not_lt.mp hlt
      let U_col : Set M := C.collarMap '' {q : outerCollarAnnulus |
        (1 / 4 : ℝ) < ‖(q.1.1 : Euc 2)‖ ∧ ‖(q.1.1 : Euc 2)‖ < 1 ∧ ‖(q.1.2 : Euc 2)‖ < 1}
      have hfp_U : f p ∈ U_col := by
        rw [hf_ge p hge]
        exact ⟨⟨p, by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖; linarith⟩, ⟨by linarith, hp1_lt, hp2_lt⟩, rfl⟩
      refine Filter.mem_of_superset (C.isOpen_collarInt.mem_nhds hfp_U) ?_
      rintro _ ⟨q, ⟨hq_lo, hq_hi, hq_v⟩, rfl⟩
      by_cases hq_lt : ‖(q.1.1 : Euc 2)‖ < 1 / 2
      · exact hWint_sub_fint (hInner_sub ⟨q, ⟨hq_lo, hq_lt, hq_v⟩, rfl⟩)
      · have hq_ge : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := not_lt.mp hq_lt
        refine ⟨q.1, ⟨mem_ball_zero_iff.mpr hq_hi, mem_ball_zero_iff.mpr hq_v⟩, ?_⟩
        exact hf_ge q.1 hq_ge
  -- 4. Boundary agreement and obstacle avoidance
  have hf_bdy : ∀ p : attachingRegion, f p.1 = b_full.map p := fun p => by
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hf_ge p.1 (by linarith)]
    exact C.outer_eq p
  have hf_disjK : Disjoint (Set.range f) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hyK
    by_cases h : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hf_le p h] at hyK
      exact Set.disjoint_left.mp (W_int.disjoint_obstacle.mono_right C.hK_sub) ⟨_, rfl⟩ hyK
    · rw [hf_ge p (not_le.mp h).le] at hyK
      exact Set.disjoint_left.mp C.disjoint_K ⟨_, rfl⟩ hyK
  exact
    { map := f
      isEmbedding := hf_emb
      isOpen_interior := hf_open_int
      agrees_boundary := hf_bdy
      disjoint_obstacle := hf_disjK }

lemma FlatFramedDiskEmbedding.glueOuterCollar_range_subset
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int) (C : OuterWhitneyCollar4D b_int b_full)
    (hOuter_disj : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W_int.map))
    (hInner_sub : C.collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior) :
    Set.range (W_int.glueOuterCollar C hOuter_disj hInner_sub).map ⊆
      Set.range W_int.map ∪ Set.range C.collarMap := by
  rintro _ ⟨p, rfl⟩
  dsimp only [FlatFramedDiskEmbedding.glueOuterCollar]
  by_cases h : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
  · rw [dite_eq_left h]; exact Or.inl ⟨_, rfl⟩
  · rw [dite_eq_right h]; exact Or.inr ⟨_, rfl⟩

lemma FlatFramedDiskEmbedding.glueOuterCollar_seam_nonempty
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int) (C : OuterWhitneyCollar4D b_int b_full) :
    (Set.range W_int.map ∩ Set.range C.collarMap).Nonempty := by
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  refine ⟨b_int.map p₀, ⟨p₀.1, W_int.agrees_boundary p₀⟩, ?_⟩
  exact ⟨_, C.seam_eq p₀⟩

end OverlapFreeOuterCollarGluing

/-! ## Part 2 — Standalone `TwoScaleWhitneyCollarExtension` & `TwoScaleProp16_1Output` -/

section TwoScaleProp16Definitions

/-- **Standalone Faithful Whitney Collar Extension (`TwoScaleWhitneyCollarExtension`)**:
Decoupled from `TwoScaleProp16_1Output` (zero circularity!), specifying the pairwise disjoint
flat Whitney move embeddings `W_full` eliminating ALL self- and mutual intersections of `disc'`. -/
structure TwoScaleWhitneyCollarExtension
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (K : Set M) {ι κ : Type}
    (boundary : ι → FramedDiskBoundary M K)
    (disc' : ∀ i : ι, CInfFramedDisc (boundary i))
    (b_W : κ → FramedDiskBoundary M (K ∪ (⋃ i : ι, Set.range (boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core))
    (W_int : ∀ k : κ, FlatFramedDiskEmbedding (b_W k))
    (ε : ControlRadius) where
  b_W_K : κ → FramedDiskBoundary M K
  W_full : ∀ k : κ, FlatFramedDiskEmbedding (b_W_K k)
  W_full_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_full k₁).map) (Set.range (W_full k₂).map))
  W_full_lf : LocallyFinite (fun k => Set.range (W_full k).map)
  W_full_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega))
    (Set.range (W_full k).map)
  W_full_avoid_bdy : ∀ k i, Disjoint (Set.range (W_full k).map) (Set.range (boundary i).map)
  movingDisc : κ → ι
  movingPatch : κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  movingPatch_maps : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
    Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4
  movingPatch_fr : ∀ k (p : StandardHandle),
    p ∈ closure (movingPatch k) \ movingPatch k →
    (disc' (movingDisc k)).framing p ∉
      Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4
  outside_emb : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
    (disc' i₁).framing p₁ ∉
      (⋃ k, Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4) →
    (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂
  moving_inj : ∀ k, Set.InjOn (disc' (movingDisc k)).framing (movingPatch k)
  moving_A' : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
    Outer.flatChartOfEmbedding (W_full k) '' thickModelSheetA'
  stationary_B : ∀ k i (p : StandardHandle),
    (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4 →
    ¬ (movingDisc k = i ∧ p ∈ movingPatch k) →
    (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W_full k) '' thickModelSheetB
  stationary_inj : ∀ k i₁ i₂ (p₁ p₂ : StandardHandle),
    (disc' i₁).framing p₁ ∈ Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4 →
    ¬ (movingDisc k = i₁ ∧ p₁ ∈ movingPatch k) →
    ¬ (movingDisc k = i₂ ∧ p₂ ∈ movingPatch k) →
    (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂

/-- Radius `1 / (16 * g)` of the `g` pairwise disjoint interior puncture discs inside `{‖u‖ < 1/4}`. -/
def punctureRadius (g : ℕ) : ℝ := 1 / (16 * (g : ℝ))

lemma punctureRadius_pos {g : ℕ} (hg : 1 ≤ g) : 0 < punctureRadius g := by
  unfold punctureRadius
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Horizontal centers `x_j = -1/8 + (2j + 1)/(8g) ∈ (-1/8, 1/8)` of the `g` interior punctures. -/
def punctureCenter (g : ℕ) (j : Fin g) : Euc 2 :=
  WithLp.toLp 2 ![-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)), (0 : ℝ)]

lemma punctureBall_norm_lt_quarter {g : ℕ} (hg : 1 ≤ g) (j : Fin g) {u : Euc 2}
    (hu : ‖u - punctureCenter g j‖ ≤ punctureRadius g) : ‖u‖ < 1 / 4 := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j.1 : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.2
  have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hcx : |-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))| ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    rw [abs_le]
    have hlo : 1 / (8 * (g : ℝ)) ≤ (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hhi : (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) ≤ (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1 : (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) = 1 / 4 - 1 / (8 * (g : ℝ)) := by
      field_simp [hg'.ne']; ring
    constructor <;> linarith
  have hc_norm : ‖punctureCenter g j‖ ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    have hsq : ‖punctureCenter g j‖ ^ 2 = (-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [punctureCenter, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have : 1 / (8 * (g : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsq_le : ‖punctureCenter g j‖ ^ 2 ≤ (1 / 8 - 1 / (8 * (g : ℝ))) ^ 2 := by
      rw [hsq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcx 2
    nlinarith [norm_nonneg (punctureCenter g j)]
  have htri : ‖u‖ ≤ ‖u - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
    have := norm_add_le (u - punctureCenter g j) (punctureCenter g j)
    simpa [sub_add_cancel] using this
  have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
  have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
  have hcmp : 1 / (16 * (g : ℝ)) ≤ 1 / (8 * (g : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-- **Genuinely Punctured Base 2-Disc Thickening (`puncturedDiscBase g hg ⊆ StandardHandle`)**:
Removes `g ≥ 1` pairwise disjoint open 4D tubes `B°(center j, ρ_g) × D²` piercing ALL THE WAY
through `D² × {0}` (inside `{‖u‖ < 1/4}`, keeping the entire outer collar `{1/4 ≤ ‖u‖ ≤ 1} × D²`
intact!). Purely non-contractible (`π₁ = F_g`) — ZERO smooth 2-handle! -/
def puncturedDiscBase (g : ℕ) (_hg : 1 ≤ g) : Set StandardHandle :=
  {p : StandardHandle | ∀ j : Fin g, punctureRadius g ≤ ‖(p.1 : Euc 2) - punctureCenter g j‖}

lemma isClosed_puncturedDiscBase (g : ℕ) (hg : 1 ≤ g) : IsClosed (puncturedDiscBase g hg) := by
  have hEq : puncturedDiscBase g hg =
      ⋂ j : Fin g, {p : StandardHandle | punctureRadius g ≤ ‖(p.1 : Euc 2) - punctureCenter g j‖} := by
    ext p; simp [puncturedDiscBase]
  rw [hEq]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm

lemma isCompact_puncturedDiscBase (g : ℕ) (hg : 1 ≤ g) : IsCompact (puncturedDiscBase g hg) := by
  have : CompactSpace StandardHandle := compactSpace_standardHandle_ts
  exact (isClosed_puncturedDiscBase g hg).isCompact

lemma outerAnnulus_subset_puncturedDiscBase (g : ℕ) (hg : 1 ≤ g) :
    {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ puncturedDiscBase g hg := by
  intro p hp j
  by_contra hlt
  have h1 := punctureBall_norm_lt_quarter hg j (le_of_not_ge hlt)
  have h2 : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
  linarith

/-- The `j`-th puncture seam `S¹(center j, ρ_g) × D² ⊆ puncturedDiscBase g hg`. -/
def punctureSeam (g : ℕ) (j : Fin g) : Set StandardHandle :=
  {p : StandardHandle | ‖(p.1 : Euc 2) - punctureCenter g j‖ = punctureRadius g}

/-- Explicit seam parametrization `attachingRegion → StandardHandle` onto `punctureSeam g j`. -/
def punctureSeamMap (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (p : attachingRegion) : StandardHandle :=
  (⟨punctureCenter g j + punctureRadius g • (p.1.1 : Euc 2), by
    have hnorm : ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Euc 2)) - punctureCenter g j‖ ≤
        punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    exact mem_closedBall_zero_iff.mpr (by linarith [punctureBall_norm_lt_quarter hg j hnorm])⟩,
   p.1.2)

/-- Base point `(1, 0)` and antipodal point `(-1, 0)` on `S¹ ⊂ Euc 2`. -/
def torusBaseE0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
def torusAntiE0 : Euc 2 := WithLp.toLp 2 ![(-1 : ℝ), 0]

/-- **Genuine Smooth Punctured 2-Torus (`torusPunctured2D ⊂ S¹ × S¹`)**:
Compact oriented genus-1 surface with a smooth round `L²` boundary circle
(`‖q.1 - e₀‖² + ‖q.2 - e₀‖² = 1/16`, `π₁ = F₂`, `∂ = [a, b] ≠ 1`, zero corners!). -/
def torusPunctured2D : Set (BoundaryS1 × BoundaryS1) :=
  {q : BoundaryS1 × BoundaryS1 |
    (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2}

/-- Smooth round `L²` boundary circle `∂(T² \ B°) ⊂ S¹ × S¹`. -/
def torusPuncturedBdry : Set (BoundaryS1 × BoundaryS1) :=
  {q : BoundaryS1 × BoundaryS1 |
    ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16}

/-- Open interior of the punctured 2-torus `int(T² \ B°)`. -/
def torusPuncturedInt2D : Set (BoundaryS1 × BoundaryS1) :=
  {q : BoundaryS1 × BoundaryS1 |
    (1 / 16 : ℝ) < ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2}

/-- Explicit global `C^∞` normal-bundle parametrization of `T² × D²` inside `Euc 4 = Euc 2 × Euc 2`:
`(θ, φ; v) ↦ ((1 + (1/4) v₀) • θ, (1 + (1/4) v₁) • φ)`. -/
def torusThickMap (θ φ v : Euc 2) : Euc4 :=
  euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ, (1 + (1 / 4 : ℝ) * v 1) • φ)

/-- Planar rotation by angle `t` in `Euc 2`. -/
def rotAngle2D (t : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos t * u 0 - Real.sin t * u 1, Real.sin t * u 0 + Real.cos t * u 1]

lemma rotAngle2D_zero (u : Euc 2) : rotAngle2D 0 u = u := by
  ext i; fin_cases i <;> simp [rotAngle2D]

lemma norm_rotAngle2D (t : ℝ) (u : Euc 2) : ‖rotAngle2D t u‖ = ‖u‖ := by
  have hsq : ‖rotAngle2D t u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rotAngle2D, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), hcs]
  nlinarith [norm_nonneg (rotAngle2D t u), norm_nonneg u]

/-- Canonical 0-framed (surface/product-framed) `A`-basis attaching region `S¹ × D² → ∂(modelPuncturedTorus4D)`.
The `w₀` direction pushes tangentially along the punctured torus (`φ` around `torusAntiE0`), and
the `w₁` direction pushes along `∂D² = S¹` around `torusBaseE0 = (1, 0)` (Seifert/product 0-framing). -/
def torusBasisAMap (p : attachingRegion) : Euc4 :=
  torusThickMap
    p.1.1.1
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)

/-- Canonical 0-framed (surface/product-framed) `B`-basis attaching region `S¹ × D² → ∂(modelPuncturedTorus4D)`.
The `w₀` direction pushes tangentially along the punctured torus (`θ` around `torusAntiE0`), and
the `w₁` direction pushes along `∂D² = S¹` around `torusAntiE0 = (-1, 0)` (disjoint from `basisA`!). -/
def torusBasisBMap (p : attachingRegion) : Euc4 :=
  torusThickMap
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
    p.1.1.1
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)

/-- Compact thickened punctured torus `(T² \ B°) × D² ⊂ Euc 4` (`π₁ = F₂`, `∂ = [a, b] ≠ 1`!). -/
def modelPuncturedTorus4D : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
    (torusPunctured2D ×ˢ Set.univ)

/-- Open interior `int(T² \ B°) × OpenD2 ⊂ modelPuncturedTorus4D`. -/
def modelPuncturedTorus4DInt : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
    (torusPuncturedInt2D ×ˢ {v : ClosedD2 | (v : Euc 2) ∈ OpenD2})

/-- Core 2D punctured torus `(T² \ B°) × {0} ⊂ modelPuncturedTorus4D`. -/
def modelPuncturedTorusCore : Set Euc4 :=
  (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D

/-- **Genuine Smooth Embedded Positive-Genus Thickened Surface Stage (`SmoothModelSurfaceStage4D b`)**:
Faithfully models `Σ_g × D² ≅ ♮_{2g}(S¹ × D³)` (`1 ≤ g`, `π₁ = F_{2g}`, `∂Σ_g = ∏ [a_j, b_j] ≠ 1` —
**100% Donaldson-safe, ZERO smooth 2-handle!**) inside `M \ K` as:
- a `C^∞` embedded `g`-punctured base disc `puncturedDiscBase g hg` (with all `g ≥ 1` punctures
  piercing `D² × {0}` strictly inside `{‖u‖ < 1/4}`, keeping `{1/4 ≤ ‖u‖ ≤ 1} × D²` unpunctured!),
- glued smoothly along the `g` smooth round `L²` puncture seams `punctureSeam g j` (preserving the
  normal `D²` fiber!) to `g` pairwise disjoint `C^∞` embedded thickened punctured tori
  `modelPuncturedTorus4D`,
- with symplectic basis attaching regions `basisA j, basisB j` explicitly carrying the canonical
  0-framed (surface/product) `D²` framing `torusBasisAMap` / `torusBasisBMap` on the `j`-th
  punctured torus boundary at antipodal normal fibers `torusBaseE0 = (1, 0)` and `torusAntiE0 = (-1, 0)`! -/
structure SmoothModelSurfaceStage4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) where
  toThickened : ThickenedSurface4D b
  genus_pos : 1 ≤ toThickened.genus
  baseMap : Euc4 → M
  baseOpenDom : Set Euc4
  isOpen_baseOpenDom : IsOpen baseOpenDom
  contMDiffOn_baseMap : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap baseOpenDom
  bij_fderiv_baseMap : ∀ x ∈ baseOpenDom,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap x) ∘ baseMap) x)
  base_subset_dom :
    handleToEuc4 '' puncturedDiscBase toThickened.genus genus_pos ⊆ baseOpenDom
  injOn_base :
    Set.InjOn baseMap (handleToEuc4 '' puncturedDiscBase toThickened.genus genus_pos)
  agrees_b : ∀ p : attachingRegion, baseMap (handleToEuc4 p.1) = b.map p
  torusMap : Fin toThickened.genus → Euc4 → M
  torusOpenDom : Fin toThickened.genus → Set Euc4
  isOpen_torusOpenDom : ∀ j, IsOpen (torusOpenDom j)
  contMDiffOn_torusMap : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j)
  bij_fderiv_torusMap : ∀ j, ∀ x ∈ torusOpenDom j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x)
  torus_subset_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  injOn_torus : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D
  torus_pw_disjoint : Pairwise fun j₁ j₂ : Fin toThickened.genus =>
    Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D)
  seamParam : Fin toThickened.genus → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  seam_glue : ∀ (j : Fin toThickened.genus) (p : attachingRegion),
    baseMap (handleToEuc4 (punctureSeamMap toThickened.genus genus_pos j p)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  base_inter_torus : ∀ j : Fin toThickened.genus,
    (baseMap '' (handleToEuc4 '' puncturedDiscBase toThickened.genus genus_pos)) ∩
      (torusMap j '' modelPuncturedTorus4D) =
      baseMap '' (handleToEuc4 '' punctureSeam toThickened.genus j)
  thickening_eq :
    toThickened.thickening =
      baseMap '' (handleToEuc4 '' puncturedDiscBase toThickened.genus genus_pos) ∪
        ⋃ j : Fin toThickened.genus, torusMap j '' modelPuncturedTorus4D
  intSet_eq :
    toThickened.intSet =
      baseMap '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin toThickened.genus,
          punctureRadius toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter toThickened.genus j‖})) ∪
      (⋃ j : Fin toThickened.genus, torusMap j '' modelPuncturedTorus4DInt) ∪
      (⋃ j : Fin toThickened.genus, baseMap '' (handleToEuc4 ''
        (punctureSeam toThickened.genus j ∩ {p : StandardHandle | (p.2 : Euc 2) ∈ OpenD2})))
  coreSurface_eq :
    toThickened.coreSurface =
      baseMap '' (handleToEuc4 '' (puncturedDiscBase toThickened.genus genus_pos ∩
        {p : StandardHandle | (p.2 : Euc 2) = 0})) ∪
      ⋃ j : Fin toThickened.genus, torusMap j '' modelPuncturedTorusCore
  basisA_subset_bdry : ∀ j : Fin toThickened.genus,
    Set.range (toThickened.basisA j).map ⊆
      torusMap j '' modelPuncturedTorus4D \ toThickened.intSet
  basisB_subset_bdry : ∀ j : Fin toThickened.genus,
    Set.range (toThickened.basisB j).map ⊆
      torusMap j '' modelPuncturedTorus4D \ toThickened.intSet
  basisA_eq : ∀ (j : Fin toThickened.genus) (p : attachingRegion),
    (toThickened.basisA j).map p = torusMap j (torusBasisAMap p)
  basisB_eq : ∀ (j : Fin toThickened.genus) (p : attachingRegion),
    (toThickened.basisB j).map p = torusMap j (torusBasisBMap p)

lemma SmoothModelSurfaceStage4D.basisA_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (θ : BoundaryS1) :
    (S.toThickened.basisA j).map ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ =
      S.torusMap j (torusThickMap θ.1 torusAntiE0 torusBaseE0) := by
  rw [S.basisA_eq j]
  simp [torusBasisAMap, boundaryS1ToD2, rotAngle2D_zero]

lemma SmoothModelSurfaceStage4D.basisB_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) (φ : BoundaryS1) :
    (S.toThickened.basisB j).map ⟨(boundaryS1ToD2 φ, ⟨0, mem_closedBall_self zero_le_one⟩), φ.2⟩ =
      S.torusMap j (torusThickMap torusAntiE0 φ.1 torusAntiE0) := by
  rw [S.basisB_eq j]
  simp [torusBasisBMap, boundaryS1ToD2, rotAngle2D_zero]

/-- **Genuine Smooth Embedded Height-2 Capped Grope (`SmoothModelHeight2Grope4D b`)**:
Faithful smooth hand-off between Pillar 1A (BKKPR Prop. 16.2) and Pillar 1B (BKKPR Ch. 13.2 +
Ch. 17–18):
- Stage 1 is a genuine `SmoothModelSurfaceStage4D b` (`1 ≤ g₁`, 1-handlebody `♮_{2g₁} S¹ × D³`),
- Every Stage-2 piece on `basisA j` and `basisB j` is a genuine `SmoothModelSurfaceStage4D`
  (`1 ≤ g₂`), pairwise disjoint across all `2g₁` basis curves and meeting Stage 1 strictly along
  its attaching region `Set.range (stage1.toThickened.basis{A,B} j).map`,
- Top caps are immersed `CInfFramedDisc`s with smooth immersion regularity (`bijective fderiv`,
  open double points, finite double points) whose open framed interiors
  `cap.framing '' {p | p.1 ∈ OpenD2}` are completely disjoint from the entire grope body
  (matching BKKPR Def. 12.1 verbatim — ZERO smooth 2-handle assumption on caps!). -/
structure SmoothModelHeight2Grope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) where
  stage1 : SmoothModelSurfaceStage4D b
  stage2A : ∀ j : Fin stage1.toThickened.genus,
    SmoothModelSurfaceStage4D (stage1.toThickened.basisA j)
  stage2B : ∀ j : Fin stage1.toThickened.genus,
    SmoothModelSurfaceStage4D (stage1.toThickened.basisB j)
  stage2A_inter_stage1 : ∀ j,
    (stage2A j).toThickened.thickening ∩ stage1.toThickened.thickening =
      Set.range (stage1.toThickened.basisA j).map
  stage2B_inter_stage1 : ∀ j,
    (stage2B j).toThickened.thickening ∩ stage1.toThickened.thickening =
      Set.range (stage1.toThickened.basisB j).map
  stage2_pw_disjoint :
    Pairwise fun (x y : Fin stage1.toThickened.genus ⊕ Fin stage1.toThickened.genus) =>
      Disjoint
        (Sum.elim (fun j => (stage2A j).toThickened.thickening)
          (fun j => (stage2B j).toThickened.thickening) x)
        (Sum.elim (fun j => (stage2A j).toThickened.thickening)
          (fun j => (stage2B j).toThickened.thickening) y)
  capAA : ∀ (j : Fin stage1.toThickened.genus) (l : Fin (stage2A j).toThickened.genus),
    CInfFramedDisc ((stage2A j).toThickened.basisA l)
  capAB : ∀ (j : Fin stage1.toThickened.genus) (l : Fin (stage2A j).toThickened.genus),
    CInfFramedDisc ((stage2A j).toThickened.basisB l)
  capBA : ∀ (j : Fin stage1.toThickened.genus) (l : Fin (stage2B j).toThickened.genus),
    CInfFramedDisc ((stage2B j).toThickened.basisA l)
  capBB : ∀ (j : Fin stage1.toThickened.genus) (l : Fin (stage2B j).toThickened.genus),
    CInfFramedDisc ((stage2B j).toThickened.basisB l)
  cap_open_disjoint_body :
    let bodySet :=
      stage1.toThickened.thickening ∪
      (⋃ j' : Fin stage1.toThickened.genus, (stage2A j').toThickened.thickening) ∪
      (⋃ j' : Fin stage1.toThickened.genus, (stage2B j').toThickened.thickening)
    (∀ j l, Disjoint ((capAA j l).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) bodySet) ∧
    (∀ j l, Disjoint ((capAB j l).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) bodySet) ∧
    (∀ j l, Disjoint ((capBA j l).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) bodySet) ∧
    (∀ j l, Disjoint ((capBB j l).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) bodySet)
  cap_bij_fderiv :
    (∀ j l (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((capAA j l).extMap (handleToEuc4 p)) ∘ (capAA j l).extMap)
        (handleToEuc4 p))) ∧
    (∀ j l (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((capAB j l).extMap (handleToEuc4 p)) ∘ (capAB j l).extMap)
        (handleToEuc4 p))) ∧
    (∀ j l (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((capBA j l).extMap (handleToEuc4 p)) ∘ (capBA j l).extMap)
        (handleToEuc4 p))) ∧
    (∀ j l (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((capBB j l).extMap (handleToEuc4 p)) ∘ (capBB j l).extMap)
        (handleToEuc4 p)))
  cap_dp_open :
    (∀ j l (x y : ClosedD2), x ≠ y → (capAA j l).core x = (capAA j l).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
    (∀ j l (x y : ClosedD2), x ≠ y → (capAB j l).core x = (capAB j l).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
    (∀ j l (x y : ClosedD2), x ≠ y → (capBA j l).core x = (capBA j l).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
    (∀ j l (x y : ClosedD2), x ≠ y → (capBB j l).core x = (capBB j l).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
  cap_finite_dp :
    (∀ j l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (capAA j l).core p.1 = (capAA j l).core p.2}.Finite) ∧
    (∀ j l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (capAB j l).core p.1 = (capAB j l).core p.2}.Finite) ∧
    (∀ j l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (capBA j l).core p.1 = (capBA j l).core p.2}.Finite) ∧
    (∀ j l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (capBB j l).core p.1 = (capBB j l).core p.2}.Finite)

lemma SmoothModelHeight2Grope4D.stage2_disjoint_stage1_int
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    (∀ j, Disjoint (G.stage2A j).toThickened.thickening G.stage1.toThickened.intSet) ∧
    (∀ j, Disjoint (G.stage2B j).toThickened.thickening G.stage1.toThickened.intSet) := by
  constructor
  · intro j
    rw [Set.disjoint_left]
    intro x hx2 hxint
    have hmem : x ∈ (G.stage2A j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.intSet_subset hxint⟩
    rw [G.stage2A_inter_stage1 j] at hmem
    exact (G.stage1.basisA_subset_bdry j hmem).2 hxint
  · intro j
    rw [Set.disjoint_left]
    intro x hx2 hxint
    have hmem : x ∈ (G.stage2B j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.intSet_subset hxint⟩
    rw [G.stage2B_inter_stage1 j] at hmem
    exact (G.stage1.basisB_subset_bdry j hmem).2 hxint

/-- Underlying `EmbeddedCappedGrope4D b 1` (height-2 = 2 surface stages + caps) of a
`SmoothModelHeight2Grope4D b`. -/
def SmoothModelHeight2Grope4D.toEmbeddedCappedGrope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    EmbeddedCappedGrope4D b 1 :=
  .step G.stage1.toThickened
    (fun j => .base
      { body := (G.stage2A j).toThickened
        capA := G.capAA j
        capB := G.capAB j
        capA_int_disjoint_core := fun l => by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hcore
          exact Set.disjoint_left.mp (G.cap_open_disjoint_body.1 j l)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx, rfl⟩
            (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, (G.stage2A j).toThickened.coreSurface_subset hcore⟩)))
        capB_int_disjoint_core := fun l => by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hcore
          exact Set.disjoint_left.mp (G.cap_open_disjoint_body.2.1 j l)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx, rfl⟩
            (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, (G.stage2A j).toThickened.coreSurface_subset hcore⟩))) })
    (fun j => .base
      { body := (G.stage2B j).toThickened
        capA := G.capBA j
        capB := G.capBB j
        capA_int_disjoint_core := fun l => by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hcore
          exact Set.disjoint_left.mp (G.cap_open_disjoint_body.2.2.1 j l)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx, rfl⟩
            (Or.inr (mem_iUnion.mpr ⟨j, (G.stage2B j).toThickened.coreSurface_subset hcore⟩))
        capB_int_disjoint_core := fun l => by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hcore
          exact Set.disjoint_left.mp (G.cap_open_disjoint_body.2.2.2 j l)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx, rfl⟩
            (Or.inr (mem_iUnion.mpr ⟨j, (G.stage2B j).toThickened.coreSurface_subset hcore⟩)) })

/-- **Paradox-Free, Cross-Index-Safe Multi-Scale BKKPR Proposition 16.1 Output
(`TwoScaleProp16_1Output P δ_out η_fill`)**:
Parameterizes over `P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι` with geometric output radius
`δ_out` and complement filling radius `η_fill` (`δ_out ≤ η_fill`), including:
- All BKKPR Prop. 16.1 fields with smooth immersion regularity on `whitney`, positive-genus
  Clifford-torus transverse capped surfaces `transverseCapSurf`, `λ = 0` & `μ = 0` on caps,
- Smooth outer Whitney collars `outerCollar k : OuterWhitneyCollar4D (b_W k) (b_W_K k)`
  (locally finite & pairwise disjoint),
- `one_connected_compl_eta` holding on the **OPEN** exterior
  `M \ (K ∪ ⋃ i, Set.range (P.boundary i).map ∪ ⋃ i, Set.range (disc' i).core ∪ ⋃ l, (outerCollar l).collarMap '' outerCollarClosedHalf)`
  so tower filling discs AUTOMATICALLY avoid ALL outer collar halves across ALL indices `l`, AND
- Cross-index `collar_extension_of_flat_interior` ensuring `W_full` is pairwise disjoint! -/
structure TwoScaleProp16_1Output
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ₀ : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι) (δ_out η_fill : ControlRadius) where
  disc' : ∀ i : ι, CInfFramedDisc (P.boundary i)
  disc'_small : ∀ i, HasControlDiameter r δ_out (Set.range (disc' i).framing)
  disc'_lf : LocallyFinite (fun i => Set.range (disc' i).framing)
  framing_open_on_interior : ∀ (i : ι) (U : Set StandardHandle),
    U ⊆ handleInterior → IsOpen U → IsOpen ((disc' i).framing '' U)
  dual' : ι → CInfFramedSphere M K
  dual'_small : ∀ i, HasControlDiameter r δ_out (Set.range (dual' i).framing)
  geom_dual_diag : ∀ i, ∃ (x : ClosedD2) (u : SphereS2), (disc' i).core x = (dual' i).core u
  geom_dual_diag_unique : ∀ i x₁ x₂ u₁ u₂,
    (disc' i).core x₁ = (dual' i).core u₁ →
    (disc' i).core x₂ = (dual' i).core u₂ → x₁ = x₂ ∧ u₁ = u₂
  geom_dual_off_diag : ∀ i j, i ≠ j →
    Disjoint (Set.range (disc' i).core) (Set.range (dual' j).core)
  κ : Type
  b_W : κ → FramedDiskBoundary M (K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core)
  b_W_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (b_W k₁).map) (Set.range (b_W k₂).map))
  whitney : ∀ k : κ, CInfFramedDisc (b_W k)
  whitney_small : ∀ k, HasControlDiameter r δ_out (Set.range (whitney k).framing)
  whitney_lf : LocallyFinite (fun k => Set.range (whitney k).framing)
  whitney_bij_fderiv : ∀ (k : κ) (p : StandardHandle),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((whitney k).extMap (handleToEuc4 p)) ∘ (whitney k).extMap)
        (handleToEuc4 p))
  whitney_dp_open : ∀ (k : κ) (x y : ClosedD2), x ≠ y →
    (whitney k).core x = (whitney k).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  whitney_finite_dp : ∀ k : κ,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (whitney k).core p.1 = (whitney k).core p.2}.Finite
  b_Sigma : κ → FramedDiskBoundary M (K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core)
  transverseCapSurf : ∀ k : κ, EmbeddedCappedSurface4D (b_Sigma k)
  transverse_pos_genus : ∀ k : κ, 1 ≤ (transverseCapSurf k).body.genus
  transverseCapSurf_small : ∀ k, HasControlDiameter r δ_out (transverseCapSurf k).carrier
  transverseCapSurf_lf : LocallyFinite (fun k => (transverseCapSurf k).carrier)
  transverseBody_pw : Pairwise (fun k₁ k₂ =>
    Disjoint (transverseCapSurf k₁).body.thickening (transverseCapSurf k₂).body.thickening)
  transverse_hit : ∀ k, ∃ p : M,
    p ∈ (transverseCapSurf k).body.coreSurface ∧ p ∈ Set.range (whitney k).core
  transverse_off_diag : ∀ k l, k ≠ l →
    Disjoint (transverseCapSurf k).body.coreSurface (Set.range (whitney l).core)
  caps_alg_trivial_distinct :
    ∀ (k₁ k₂ : κ)
      (j₁ : Fin (transverseCapSurf k₁).body.genus ⊕ Fin (transverseCapSurf k₁).body.genus)
      (j₂ : Fin (transverseCapSurf k₂).body.genus ⊕ Fin (transverseCapSurf k₂).body.genus),
      (⟨k₁, j₁⟩ : Σ k : κ, Fin (transverseCapSurf k).body.genus ⊕ Fin (transverseCapSurf k).body.genus) ≠
        ⟨k₂, j₂⟩ →
      let cap₁ : C(ClosedD2, M) := Sum.elim (fun j => ((transverseCapSurf k₁).capA j).core)
        (fun j => ((transverseCapSurf k₁).capB j).core) j₁
      let cap₂ : C(ClosedD2, M) := Sum.elim (fun j => ((transverseCapSurf k₂).capA j).core)
        (fun j => ((transverseCapSurf k₂).capB j).core) j₂
      Nonempty (SignedDeltaAlgebraicallyTrivial r η_fill
        (K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core) cap₁ cap₂)
  caps_self_trivial :
    ∀ (k : κ)
      (j : Fin (transverseCapSurf k).body.genus ⊕ Fin (transverseCapSurf k).body.genus),
      let cap : C(ClosedD2, M) := Sum.elim (fun i => ((transverseCapSurf k).capA i).core)
        (fun i => ((transverseCapSurf k).capB i).core) j
      Nonempty (SignedDiscSelfIntersectionTrivial4D r η_fill
        (K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core) cap)
  b_W_K : κ → FramedDiskBoundary M K
  outerCollar : ∀ k : κ, OuterWhitneyCollar4D (b_W k) (b_W_K k)
  outerCollar_small : ∀ k, HasControlDiameter r δ_out (Set.range (outerCollar k).collarMap)
  outerCollar_lf : LocallyFinite (fun k => Set.range (outerCollar k).collarMap)
  outerCollar_pw : Pairwise (fun k₁ k₂ =>
    Disjoint (Set.range (outerCollar k₁).collarMap) (Set.range (outerCollar k₂).collarMap))
  outerCollar_avoid_bdy : ∀ k i,
    Disjoint (Set.range (outerCollar k).collarMap) (Set.range (P.boundary i).map)
  /-- Complement two-scale `1`-connectedness EXCLUDING `K`, `P.boundary`, `disc'.core`, AND ALL
  closed outer collar annuli `⋃ l, (outerCollar l).collarMap '' outerCollarClosedHalf`! -/
  one_connected_compl_eta :
    IsDeltaEtaOneConnected
      (fun x : ({y : M // y ∉ K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪
          (⋃ i : ι, Set.range (disc' i).core) ∪
          (⋃ l : κ, (outerCollar l).collarMap '' outerCollarClosedHalf)}) => r x.1)
      δ_out η_fill
  collar_extension_of_flat_interior :
    ∀ (ε : ControlRadius),
      let ε_int : ControlRadius := chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega)
      (∀ t : HalfLine, δ_out t ≤ ε_int t) →
      ∀ (W_int : ∀ k : κ, FlatFramedDiskEmbedding (b_W k)),
        (∀ k, Disjoint (Set.range (W_int k).map)
          (K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (disc' i).core)) →
        (∀ k₁ k₂, Disjoint ((outerCollar k₂).collarMap '' outerCollarOuterHalf)
          (Set.range (W_int k₁).map)) →
        (∀ k, (outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W_int k).map '' handleInterior) →
        Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) →
        LocallyFinite (fun k => Set.range (W_int k).map) →
        (∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map)) →
        Nonempty (TwoScaleWhitneyCollarExtension r K P.boundary disc' b_W W_int ε)

namespace TwoScaleProp16_1Output

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ₀ δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι}

/-- Combined closed obstacle `K_W := K ∪ (⋃ i, Set.range (P.boundary i).map) ∪ (⋃ i, Set.range (OG.disc' i).core)`. -/
def obstacleW (OG : TwoScaleProp16_1Output P δ_out η_fill) : Set M :=
  K ∪ (⋃ i : ι, Set.range (P.boundary i).map) ∪ ⋃ i : ι, Set.range (OG.disc' i).core

lemma isClosed_obstacleW (OG : TwoScaleProp16_1Output P δ_out η_fill) : IsClosed OG.obstacleW := by
  have hlf_core : LocallyFinite (fun i => Set.range (OG.disc' i).core) :=
    OG.disc'_lf.subset fun i => (OG.disc' i).range_core_subset
  exact P.isClosed_K_union_bdy.union
    (hlf_core.isClosed_iUnion fun i => (isCompact_range (OG.disc' i).core.continuous).isClosed)

/-- Closed union of all closed outer Whitney collar halves (`{1/2 ≤ ‖u‖ ≤ 1} × D²`). -/
def closedOuterAnnuli (OG : TwoScaleProp16_1Output P δ_out η_fill) : Set M :=
  ⋃ l : OG.κ, (OG.outerCollar l).collarMap '' outerCollarClosedHalf

lemma isClosed_closedOuterAnnuli (OG : TwoScaleProp16_1Output P δ_out η_fill) :
    IsClosed OG.closedOuterAnnuli := by
  have hlf : LocallyFinite (fun l : OG.κ => (OG.outerCollar l).collarMap '' outerCollarClosedHalf) :=
    OG.outerCollar_lf.subset fun l => Set.image_subset_range _ _
  exact hlf.isClosed_iUnion fun l =>
    (isCompact_outerCollarClosedHalf.image (OG.outerCollar l).isEmbedding.continuous).isClosed

/-- Union of all outer Whitney collar open-at-seam halves (`{1/2 < ‖u‖ ≤ 1} × D²`). -/
def outerCollarOuterAll (OG : TwoScaleProp16_1Output P δ_out η_fill) : Set M :=
  ⋃ l : OG.κ, (OG.outerCollar l).collarMap '' outerCollarOuterHalf

/-- Full closed exterior obstacle `OG.obstacleWExt := OG.obstacleW ∪ OG.closedOuterAnnuli`
(excluded from `OG.one_connected_compl_eta`). -/
def obstacleWExt (OG : TwoScaleProp16_1Output P δ_out η_fill) : Set M :=
  OG.obstacleW ∪ OG.closedOuterAnnuli

lemma isClosed_obstacleWExt (OG : TwoScaleProp16_1Output P δ_out η_fill) :
    IsClosed OG.obstacleWExt :=
  OG.isClosed_obstacleW.union OG.isClosed_closedOuterAnnuli

/-- Every Whitney disc `(OG.whitney k).framing` meets ONLY finitely many others. -/
theorem finite_meeting_whitney (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) :
    {l : OG.κ | (Set.range (OG.whitney k).framing ∩ Set.range (OG.whitney l).framing).Nonempty}.Finite := by
  have hcpt : IsCompact (Set.range (OG.whitney k).framing) :=
    isCompact_range (OG.whitney k).framing.continuous
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
    (fun y _ => isOpen_interior)
    (fun y hy => mem_iUnion₂.mpr
      ⟨y, hy, mem_interior_iff_mem_nhds.mpr (OG.whitney_lf y).choose_spec.1⟩)
  refine (ht_fin.biUnion fun y _ => (OG.whitney_lf y).choose_spec.2).subset ?_
  rintro l ⟨z, hzk, hzl⟩
  rcases mem_iUnion₂.mp (ht_cov hzk) with ⟨y, hyt, hz_int⟩
  exact mem_iUnion₂.mpr ⟨y, hyt, ⟨z, hzl, interior_subset hz_int⟩⟩

end TwoScaleProp16_1Output

end TwoScaleProp16Definitions

/-! ## Part 3 — Standalone Simultaneous Controlled 4D Whitney Move (ZERO `one_connected` needed) -/

section StandaloneTwoScaleWhitneyMove

/-- **Standalone Controlled Simultaneous 4D Whitney Move Along Pairwise Disjoint Flat Whitney Discs**:
Requires ONLY `continuous_r`, `proper_r`, `boundary`, `disc'`, and pairwise disjoint flat framed
Whitney embeddings `W k` (ZERO `one_connected` hypothesis!), producing a full
`FlatFramedDiskFamilyOutput r K ι boundary ε`! -/
theorem flatFramedDiskFamilyOutput_of_immersed_discs_and_disjoint_flat_whitney_discs
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_proper : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    {ε : ControlRadius} {K : Set M} {ι κ : Type}
    (boundary : ι → FramedDiskBoundary M K)
    (disc' : ∀ i, CInfFramedDisc (boundary i))
    (hdisc'_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega))
      (Set.range (disc' i).framing))
    (hdisc'_lf : LocallyFinite (fun i => Set.range (disc' i).framing))
    (hopen : ∀ (i : ι) (U : Set StandardHandle),
      U ⊆ handleInterior → IsOpen U → IsOpen ((disc' i).framing '' U))
    (b_W : κ → FramedDiskBoundary M K)
    (W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k))
    (hW_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W k₁).map) (Set.range (W k₂).map)))
    (hW_lf : LocallyFinite (fun k => Set.range (W k).map))
    (hW_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (Set.range (W k).map))
    (hW_avoid_bdy : ∀ k i, Disjoint (Set.range (W k).map) (Set.range (boundary i).map))
    (movingDisc : κ → ι)
    (movingPatch : κ → Set StandardHandle)
    (hmp_open : ∀ k, IsOpen (movingPatch k))
    (hmp_maps : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
      Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4)
    (hmp_fr : ∀ k (p : StandardHandle),
      p ∈ closure (movingPatch k) \ movingPatch k →
      (disc' (movingDisc k)).framing p ∉ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4)
    (hout_emb : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
      (disc' i₁).framing p₁ ∉ (⋃ k, Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4) →
      (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂)
    (hmov_inj : ∀ k, Set.InjOn (disc' (movingDisc k)).framing (movingPatch k))
    (hmov_A' : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
      Outer.flatChartOfEmbedding (W k) '' thickModelSheetA')
    (hstat_B : ∀ k i (p : StandardHandle),
      (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4 →
      ¬ (movingDisc k = i ∧ p ∈ movingPatch k) →
      (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W k) '' thickModelSheetB)
    (hstat_inj : ∀ k i₁ i₂ (p₁ p₂ : StandardHandle),
      (disc' i₁).framing p₁ ∈ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4 →
      ¬ (movingDisc k = i₁ ∧ p₁ ∈ movingPatch k) →
      ¬ (movingDisc k = i₂ ∧ p₂ ∈ movingPatch k) →
      (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂) :
    Nonempty (FlatFramedDiskFamilyOutput r K ι boundary ε) := by
  classical
  let δ₃ : ControlRadius := chainControlRadius ε 3 (by omega)
  let charts : κ → FlatWhitneyMoveChart M K := fun k =>
    FlatWhitneyMoveChart.ofFlatEmbedding Subset.rfl (W k)
  have hsub_W : ∀ k, (charts k).carrier ⊆ Set.range (W k).map := fun k =>
    FlatWhitneyMoveChart.ofFlatEmbedding_carrier_subset Subset.rfl (W k)
  have hsub_open : ∀ k, (charts k).openSupport ⊆ Set.range (W k).map := fun k =>
    (charts k).openSupport_subset_carrier.trans (hsub_W k)
  have hcharts_small : ∀ k, HasControlDiameter r δ₃ (charts k).carrier :=
    fun k => (hW_small k).mono (hsub_W k)
  have hcharts_lf : LocallyFinite (fun k => (charts k).openSupport) := hW_lf.subset hsub_open
  have hcharts_disj : Pairwise (Disjoint on fun k => (charts k).openSupport) :=
    fun k₁ k₂ hne => (hW_pw hne).mono (hsub_open k₁) (hsub_open k₂)
  have hcharts_avoid : ∀ k i, Disjoint (charts k).openSupport (Set.range (boundary i).map) :=
    fun k i => (hW_avoid_bdy k i).mono_left (hsub_open k)
  obtain ⟨_, H, _, hH_mem, _, _, _⟩ :=
    simultaneous_disjoint_whitney_homeo charts hcharts_lf hcharts_disj
  let isMoving : ι → StandardHandle → Prop := fun i p =>
    ∃ k : κ, movingDisc k = i ∧ p ∈ movingPatch k
  let movedMap : ι → StandardHandle → M := fun i p =>
    if isMoving i p then H ((disc' i).framing p) else (disc' i).framing p
  have hmoved_of_moving : ∀ {i : ι} {p : StandardHandle} {k : κ},
      movingDisc k = i → p ∈ movingPatch k →
      movedMap i p = (charts k).whitneyHomeo ((disc' i).framing p) ∧
      movedMap i p ∈ (charts k).openSupport := by
    intro i p k hki hpk
    have hm : isMoving i p := ⟨k, hki, hpk⟩
    have hfp : (disc' i).framing p ∈ (charts k).openSupport := by
      subst hki; exact hmp_maps k ⟨p, hpk, rfl⟩
    have heq : movedMap i p = (charts k).whitneyHomeo ((disc' i).framing p) := by
      dsimp only [movedMap]; rw [ite_eq_left hm]; exact hH_mem k hfp
    exact ⟨heq, heq ▸ ((charts k).whitneyHomeo_maps_openSupport _).mpr hfp⟩
  have hlocal_eq_unmoved : ∀ (i : ι) (p₀ : StandardHandle), ¬ isMoving i p₀ →
      ∃ Vw : Set StandardHandle, IsOpen Vw ∧ p₀ ∈ Vw ∧
        ∀ p ∈ Vw, movedMap i p = (disc' i).framing p := by
    intro i p₀ hp₀
    obtain ⟨V, hVnhds, hVfin⟩ := hcharts_lf ((disc' i).framing p₀)
    obtain ⟨V₀, hV₀V, hV₀open, hy₀V₀⟩ := _root_.mem_nhds_iff.mp hVnhds
    let S : Finset κ := hVfin.toFinset
    let W₀ : Set StandardHandle := (disc' i).framing ⁻¹' V₀
    have hW₀_open : IsOpen W₀ := hV₀open.preimage (disc' i).framing.continuous
    let Wk : κ → Set StandardHandle := fun k =>
      if hki : movingDisc k = i then
        if p₀ ∈ closure (movingPatch k) then
          (disc' i).framing ⁻¹' ((charts k).compactSupport)ᶜ
        else
          (closure (movingPatch k))ᶜ
      else Set.univ
    have hWk_open : ∀ k, IsOpen (Wk k) := by
      intro k; dsimp only [Wk]; split_ifs
      · exact ((charts k).isCompact_compactSupport.isClosed.isOpen_compl).preimage
          (disc' i).framing.continuous
      · exact isClosed_closure.isOpen_compl
      · exact isOpen_univ
    have hp₀_Wk : ∀ k, p₀ ∈ Wk k := by
      intro k; dsimp only [Wk]
      by_cases hki : movingDisc k = i
      · rw [dite_eq_left hki]
        by_cases hcl : p₀ ∈ closure (movingPatch k)
        · rw [ite_eq_left hcl]
          have hnot_patch : p₀ ∉ movingPatch k := fun h => hp₀ ⟨k, hki, h⟩
          have hnot_open : (disc' i).framing p₀ ∉ (charts k).openSupport := by
            subst hki; exact hmp_fr k p₀ ⟨hcl, hnot_patch⟩
          exact fun hmem => hnot_open ((charts k).compactSupport_subset_openSupport hmem)
        · rw [ite_eq_right hcl]; exact hcl
      · rw [dite_eq_right hki]; trivial
    let Vw : Set StandardHandle := W₀ ∩ ⋂ k ∈ S, Wk k
    refine ⟨Vw, hW₀_open.inter (isOpen_biInter_finset fun k _ => hWk_open k),
      ⟨hy₀V₀, mem_iInter₂.mpr fun k _ => hp₀_Wk k⟩, fun p hpW => ?_⟩
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      have hfp_open : (disc' i).framing p ∈ (charts k).openSupport := by
        subst hki; exact hmp_maps k ⟨p, hpk, rfl⟩
      have hkS : k ∈ S := hVfin.mem_toFinset.mpr ⟨(disc' i).framing p, hfp_open, hV₀V hpW.1⟩
      have hpWk : p ∈ Wk k := mem_iInter₂.mp hpW.2 k hkS
      dsimp only [Wk] at hpWk; rw [dite_eq_left hki] at hpWk
      by_cases hcl : p₀ ∈ closure (movingPatch k)
      · rw [ite_eq_left hcl] at hpWk
        rw [(hmoved_of_moving hki hpk).1]
        exact (charts k).whitneyHomeo_apply_outside_compactSupport hpWk
      · rw [ite_eq_right hcl] at hpWk
        exact False.elim (hpWk (subset_closure hpk))
    · dsimp only [movedMap]; rw [ite_eq_right hmp]
  have hcont : ∀ i, Continuous (movedMap i) := by
    intro i; rw [continuous_iff_continuousAt]; intro p₀
    by_cases hmp : isMoving i p₀
    · rcases hmp with ⟨k, hki, hpk⟩
      have hev : movedMap i =ᶠ[𝓝 p₀] (fun p => H ((disc' i).framing p)) :=
        Filter.eventually_of_mem ((hmp_open k).mem_nhds hpk) fun p hp => by
          dsimp only [movedMap]; exact ite_eq_left ⟨k, hki, hp⟩
      exact (H.continuous.comp (disc' i).framing.continuous).continuousAt.congr hev.symm
    · obtain ⟨Vw, hVw_open, hp₀Vw, hVweq⟩ := hlocal_eq_unmoved i p₀ hmp
      have hev : movedMap i =ᶠ[𝓝 p₀] (disc' i).framing :=
        Filter.eventually_of_mem (hVw_open.mem_nhds hp₀Vw) hVweq
      exact (disc' i).framing.continuous.continuousAt.congr hev.symm
  have hopen_int : ∀ i, IsOpen (movedMap i '' handleInterior) := by
    intro i; rw [isOpen_iff_mem_nhds]; rintro _ ⟨p₀, hp₀_int, rfl⟩
    by_cases hmp : isMoving i p₀
    · rcases hmp with ⟨k, hki, hpk⟩
      let Vw : Set StandardHandle := handleInterior ∩ movingPatch k
      have hVw_open : IsOpen Vw := isOpen_handleInterior_ts.inter (hmp_open k)
      have himg_eq : movedMap i '' Vw = H '' ((disc' i).framing '' Vw) := by
        ext y; simp only [Set.mem_image]; constructor
        · rintro ⟨p, hpW, rfl⟩
          exact ⟨(disc' i).framing p, ⟨p, hpW, rfl⟩, by dsimp only [movedMap]; exact (ite_eq_left ⟨k, hki, hpW.2⟩).symm⟩
        · rintro ⟨_, ⟨p, hpW, rfl⟩, rfl⟩
          exact ⟨p, hpW, by dsimp only [movedMap]; exact ite_eq_left ⟨k, hki, hpW.2⟩⟩
      have hopen_img : IsOpen (movedMap i '' Vw) := by
        rw [himg_eq]; exact H.isOpenMap _ (hopen i Vw inter_subset_left hVw_open)
      exact Filter.mem_of_superset (hopen_img.mem_nhds ⟨p₀, ⟨hp₀_int, hpk⟩, rfl⟩) (Set.image_mono inter_subset_left)
    · obtain ⟨W₀, hW₀_open, hp₀_W₀, hWeq⟩ := hlocal_eq_unmoved i p₀ hmp
      let Vw : Set StandardHandle := handleInterior ∩ W₀
      have hVw_open : IsOpen Vw := isOpen_handleInterior_ts.inter hW₀_open
      have himg_eq : movedMap i '' Vw = (disc' i).framing '' Vw := by
        ext y; simp only [Set.mem_image]; constructor
        · rintro ⟨p, hpW, rfl⟩; exact ⟨p, hpW, (hWeq p hpW.2).symm⟩
        · rintro ⟨p, hpW, rfl⟩; exact ⟨p, hpW, hWeq p hpW.2⟩
      have hopen_img : IsOpen (movedMap i '' Vw) := by
        rw [himg_eq]; exact hopen i Vw inter_subset_left hVw_open
      exact Filter.mem_of_superset (hopen_img.mem_nhds ⟨p₀, ⟨hp₀_int, hp₀_W₀⟩, rfl⟩) (Set.image_mono inter_subset_left)
  have hglobal_inj : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
      movedMap i₁ p₁ = movedMap i₂ p₂ → i₁ = i₂ ∧ p₁ = p₂ := by
    intro i₁ i₂ p₁ p₂ hEq
    set y : M := movedMap i₁ p₁
    by_cases hyU : y ∈ ⋃ k, (charts k).openSupport
    · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
      have hclass : ∀ (i : ι) (p : StandardHandle), movedMap i p = y →
          (movingDisc k = i ∧ p ∈ movingPatch k ∧
            y = (charts k).whitneyHomeo ((disc' i).framing p) ∧
            y ∈ (charts k).whitneyHomeo '' ((charts k).chart '' thickModelSheetA')) ∨
          (¬ (movingDisc k = i ∧ p ∈ movingPatch k) ∧
            y = (disc' i).framing p ∧
            y ∈ (charts k).chart '' thickModelSheetB) := by
        intro i p hpy
        by_cases hm : isMoving i p
        · rcases hm with ⟨k', hk'i, hpk'⟩
          obtain ⟨hval, hmemk'⟩ := hmoved_of_moving hk'i hpk'
          have hk'k : k' = k := by
            by_contra hne
            exact Set.disjoint_left.mp (hcharts_disj hne) (hpy ▸ hmemk') hyk
          subst hk'k; left
          refine ⟨hk'i, hpk', hpy.symm.trans hval, ?_⟩
          rw [hpy.symm.trans hval]
          refine ⟨(disc' i).framing p, ?_, rfl⟩
          subst hk'i; exact hmov_A' k' ⟨p, hpk', rfl⟩
        · right
          have hval : movedMap i p = (disc' i).framing p := by dsimp only [movedMap]; exact ite_eq_right hm
          have hfp_eq : (disc' i).framing p = y := hval.symm.trans hpy
          have hnot_k : ¬ (movingDisc k = i ∧ p ∈ movingPatch k) := fun h => hm ⟨k, h.1, h.2⟩
          exact ⟨hnot_k, hfp_eq.symm, hfp_eq ▸ hstat_B k i p (hfp_eq.symm ▸ hyk) hnot_k⟩
      rcases hclass i₁ p₁ rfl with ⟨hki₁, hp₁k, hy₁, hyA₁⟩ | ⟨hns₁, hy₁, hyB₁⟩ <;>
      rcases hclass i₂ p₂ hEq.symm with ⟨hki₂, hp₂k, hy₂, hyA₂⟩ | ⟨hns₂, hy₂, hyB₂⟩
      · have hi : i₁ = i₂ := hki₁.symm.trans hki₂; subst hi
        have hfp : (disc' i₁).framing p₁ = (disc' i₁).framing p₂ :=
          (charts k).whitneyHomeo.injective (hy₁.symm.trans hy₂)
        exact ⟨rfl, by subst hki₁; exact hmov_inj k hp₁k hp₂k hfp⟩
      · exact False.elim (Set.disjoint_left.mp (charts k).whitneyHomeo_thickSheetA'_disjoint_B hyA₁ hyB₂)
      · exact False.elim (Set.disjoint_left.mp (charts k).whitneyHomeo_thickSheetA'_disjoint_B hyA₂ hyB₁)
      · exact hstat_inj k i₁ i₂ p₁ p₂ (hy₁ ▸ hyk) hns₁ hns₂ (hy₁.symm.trans hy₂)
    · have hnm₁ : ¬ isMoving i₁ p₁ := by
        rintro ⟨k, hki, hpk⟩; exact hyU (mem_iUnion.mpr ⟨k, (hmoved_of_moving hki hpk).2⟩)
      have hnm₂ : ¬ isMoving i₂ p₂ := by
        rintro ⟨k, hki, hpk⟩; exact hyU (mem_iUnion.mpr ⟨k, hEq.symm ▸ (hmoved_of_moving hki hpk).2⟩)
      have h1 : movedMap i₁ p₁ = (disc' i₁).framing p₁ := by dsimp only [movedMap]; exact ite_eq_right hnm₁
      have h2 : movedMap i₂ p₂ = (disc' i₂).framing p₂ := by dsimp only [movedMap]; exact ite_eq_right hnm₂
      exact hout_emb i₁ i₂ p₁ p₂ (h1 ▸ hyU) (h1.symm.trans (hEq.trans h2))
  have hagrees : ∀ i (p : attachingRegion), movedMap i p.1 = (boundary i).map p := by
    intro i p
    have hnot : ¬ isMoving i p.1 := by
      rintro ⟨k, hki, hpk⟩
      have hmem : (disc' i).framing p.1 ∈ (charts k).openSupport := by
        subst hki; exact hmp_maps k ⟨p.1, hpk, rfl⟩
      rw [(disc' i).agrees_boundary p] at hmem
      exact Set.disjoint_left.mp (hcharts_avoid k i) hmem ⟨p, rfl⟩
    dsimp only [movedMap]; rw [ite_eq_right hnot]; exact (disc' i).agrees_boundary p
  have hdisjK : ∀ i, Disjoint (Set.range (movedMap i)) K := by
    intro i; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      exact Set.disjoint_left.mp (charts k).disjoint_openSupport_K (hmoved_of_moving hki hpk).2 hyK
    · dsimp only [movedMap] at hyK; rw [ite_eq_right hmp] at hyK
      exact Set.disjoint_left.mp (disc' i).disjoint_K ⟨p, rfl⟩ hyK
  have : CompactSpace StandardHandle := compactSpace_standardHandle_ts
  let emb : ∀ i, FlatFramedDiskEmbedding (boundary i) := fun i =>
    { map := movedMap i
      isEmbedding := ((hcont i).isClosedEmbedding fun p₁ p₂ h => (hglobal_inj i i p₁ p₂ h).2).isEmbedding
      isOpen_interior := hopen_int i
      agrees_boundary := hagrees i
      disjoint_obstacle := hdisjK i }
  have hhop : ∀ (i : ι) (z : M), z ∈ Set.range (emb i).map →
      ∃ a ∈ Set.range (disc' i).framing,
        dist (r z) (r a) < δ₃ (r z) ∧ dist (r a) (r z) < δ₃ (r a) := by
    rintro i _ ⟨p, rfl⟩
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      have hfp : (disc' i).framing p ∈ (charts k).carrier :=
        (charts k).openSupport_subset_carrier (by subst hki; exact hmp_maps k ⟨p, hpk, rfl⟩)
      have hmp_car : movedMap i p ∈ (charts k).carrier :=
        (charts k).openSupport_subset_carrier (hmoved_of_moving hki hpk).2
      exact ⟨(disc' i).framing p, ⟨p, rfl⟩,
        hcharts_small k _ hmp_car _ hfp, hcharts_small k _ hfp _ hmp_car⟩
    · have heq : movedMap i p = (disc' i).framing p := by dsimp only [movedMap]; exact ite_eq_right hmp
      refine ⟨(disc' i).framing p, ⟨p, rfl⟩, ?_, ?_⟩
      · change dist (r (movedMap i p)) (r ((disc' i).framing p)) < δ₃ (r (movedMap i p))
        rw [heq, dist_self]; exact δ₃.pos _
      · change dist (r ((disc' i).framing p)) (r (movedMap i p)) < δ₃ (r ((disc' i).framing p))
        rw [heq, dist_self]; exact δ₃.pos _
  have hsmall : ∀ i, HasControlDiameter r ε (Set.range (emb i).map) := by
    intro i
    refine hasControlDiameter_of_chain (N := 3) (by omega) fun x hx y hy => ?_
    obtain ⟨ax, hax, hxa, _⟩ := hhop i x hx
    obtain ⟨ay, hay, _, hay'⟩ := hhop i y hy
    refine ⟨![x, ax, ay, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxa
    · exact hdisc'_small i ax hax ay hay
    · exact hay'
  have hlf : LocallyFinite (fun i => Set.range (emb i).map) := by
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity hr_cont hr_proper hdisc'_lf ?_
    intro R
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ₃ R
    refine ⟨R + M₀, fun i x hx hxR => ?_⟩
    obtain ⟨a, ha, hxa, _⟩ := hhop i x hx
    have hδx : δ₃ (r x) ≤ M₀ := hM₀ (r x) hxR
    have hra : (r a).1 ≤ R + M₀ := by
      have habs : |(r x).1 - (r a).1| < δ₃ (r x) := by simpa [Subtype.dist_eq, Real.dist_eq] using hxa
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, ha, hra⟩
  exact ⟨{
    embedding := emb
    pairwise_disjoint := fun i j hij => by
      change Disjoint (Set.range (emb i).map) (Set.range (emb j).map)
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
      exact hij (hglobal_inj j i q p hEq).1.symm
    locally_finite := hlf
    small := hsmall }⟩

end StandaloneTwoScaleWhitneyMove

/-! ## Part 4 — Paradox-Free Multi-Scale Collar-Extension Assembly & Master Pillar 1 Glue -/

section TwoScaleMasterGlue

/-- **Clean Flat-Interior-to-DET Assembly (`flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs`)**:
Given `OG : TwoScaleProp16_1Output P δ_out η_fill` and ANY pairwise disjoint family of `< ε_int`-controlled
interior flat framed discs `W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k)` (produced by
BKKPR Ch. 17 + Ch. 18 on the structured smooth height-2 capped gropes, with NO universal quantifier
over degenerate `OneStoreyCappedTower`s!) avoiding `OG.outerCollarOuterAll` across ALL indices
`k₁, k₂` and containing `(OG.outerCollar k).collarMap '' outerCollarInnerOpen` inside
`(W_int k).map '' handleInterior`, automatically derives `LocallyFinite`, invokes
`OG.collar_extension_of_flat_interior`, and executes the standalone simultaneous controlled Whitney
move to produce **`Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)`**! -/
theorem flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ₀ : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k))
      (_hWint_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)))
      (_hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map))
      (_hWint_outer : ∀ k₁ k₂, Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)
        (Set.range (W_int k₁).map))
      (_hWint_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (W_int k).map '' handleInterior),
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ₀ K ι P OG W_int hWint_pw hWint_small
    hWint_outer hWint_inner
  have hδ_le_η₀ : ∀ t : HalfLine, δ_out t ≤ η₀ t := chainControlRadius_le_self η₀ (by omega)
  have hη₀_le_ηf : ∀ t : HalfLine, η₀ t ≤ η_fill t := chainControlRadius_le_self η_fill (by omega)
  have hδ_le_ηf : ∀ t : HalfLine, δ_out t ≤ η_fill t := fun t => (hδ_le_η₀ t).trans (hη₀_le_ηf t)
  have hηf_le_ε₁ : ∀ t : HalfLine, η_fill t ≤ ε₁ t := chainControlRadius_le_self ε₁ (by omega)
  have hε₁_le_εT : ∀ t : HalfLine, ε₁ t ≤ ε_T t := chainControlRadius_le_self ε_T (by omega)
  have hεT_le_εint : ∀ t : HalfLine, ε_T t ≤ ε_int t := chainControlRadius_le_self ε_int (by omega)
  have hεint_le_εW : ∀ t : HalfLine, ε_int t ≤ ε_W t := chainControlRadius_le_self ε_W (by omega)
  have hδ_le_εint : ∀ t : HalfLine, δ_out t ≤ ε_int t := fun t =>
    ((hδ_le_ηf t).trans (hηf_le_ε₁ t)).trans ((hε₁_le_εT t).trans (hεT_le_εint t))
  have hδ_le_εW : ∀ t : HalfLine, δ_out t ≤ ε_W t := fun t => (hδ_le_εint t).trans (hεint_le_εW t)
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hWint_lf : LocallyFinite (fun k => Set.range (W_int k).map) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r OG.whitney_lf ?_
    intro R
    let K_hl : Set HalfLine := (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc (0 : ℝ) (max 0 R)
    have hK_hl_cpt : IsCompact K_hl :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    obtain ⟨B, hB⟩ := hK_hl_cpt.exists_bound_of_continuousOn ε_int.continuous_toFun.continuousOn
    refine ⟨max 0 R + max 0 B, fun k x hxW hrx => ?_⟩
    let p₀ : attachingRegion := ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    let y₀ : M := (OG.b_W k).map p₀
    have hy₀_whit : y₀ ∈ Set.range (OG.whitney k).framing := ⟨p₀.1, (OG.whitney k).agrees_boundary p₀⟩
    have hy₀_W : y₀ ∈ Set.range (W_int k).map := ⟨p₀.1, (W_int k).agrees_boundary p₀⟩
    have hdist : dist (r x) (r y₀) < ε_int (r x) := hWint_small k x hxW y₀ hy₀_W
    have hrx_mem : r x ∈ K_hl := ⟨(r x).2, hrx.trans (le_max_right _ _)⟩
    have hεB : ε_int (r x) ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB (r x) hrx_mem)
    have hsub : |(r x).1 - (r y₀).1| < ε_int (r x) := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hy_le : (r y₀).1 ≤ max 0 R + max 0 B := by
      have h1 := (abs_lt.mp hsub).1
      have hR0 : R ≤ max 0 R := le_max_right _ _
      have hB0 : B ≤ max 0 B := le_max_right _ _
      linarith
    exact ⟨y₀, hy₀_whit, hy_le⟩
  obtain ⟨Ext⟩ := OG.collar_extension_of_flat_interior ε hδ_le_εint W_int
    (fun k => (W_int k).disjoint_obstacle)
    hWint_outer hWint_inner hWint_pw hWint_lf hWint_small
  exact flatFramedDiskFamilyOutput_of_immersed_discs_and_disjoint_flat_whitney_discs
    P.continuous_r P.proper_r P.boundary OG.disc'
    (fun i => hasControlDiameter_mono_radius hδ_le_εW (OG.disc'_small i))
    OG.disc'_lf OG.framing_open_on_interior
    Ext.b_W_K Ext.W_full Ext.W_full_pw Ext.W_full_lf Ext.W_full_small Ext.W_full_avoid_bdy
    Ext.movingDisc Ext.movingPatch Ext.movingPatch_open Ext.movingPatch_maps Ext.movingPatch_fr
    Ext.outside_emb Ext.moving_inj Ext.moving_A' Ext.stationary_B Ext.stationary_inj

/-- Control-radius headroom below `δ_out` allowing bounded-hop parallel BKKPR Ch. 17 height
raising (`2 → 6`) and 2-color Lemma 18.2 cap separation before calling `OG.one_connected_compl_eta`. -/
def gropeHeightRaisingRadius (δ_out : ControlRadius) : ControlRadius :=
  Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) 8 (chainControlRadius δ_out 16 (by omega))

lemma gropeHeightRaisingRadius_le_self (δ_out : ControlRadius) (t : HalfLine) :
    gropeHeightRaisingRadius δ_out t ≤ δ_out t := by
  have hstep : ∀ (n : ℕ) (ρ : ControlRadius),
      Nat.iterate (fun r => chainControlRadius r 5 (by omega)) n ρ t ≤ ρ t := by
    intro n
    induction n with
    | zero => intro ρ; exact le_rfl
    | succ k ih =>
      intro ρ
      rw [Function.iterate_succ_apply']
      exact (chainControlRadius_le_self _ (by omega) t).trans (ih ρ)
  exact (hstep 8 (chainControlRadius δ_out 16 (by omega))).trans
    (chainControlRadius_le_self δ_out (by omega) t)

/-- **Geometrically Transverse Framed 2-Sphere to a Height-2 Grope Stage 1 (`IsTransverseFramedSphereToStage1`)**:
Models the contracted parallel copy `S : CInfFramedSphere M K_ext` of the Clifford transverse
capped surface `Σ^c` to `G.stage1` (BKKPR Prop. 16.2 / Prop. 17.8, pp. 245–246, Fig. 17.6):
- Smooth immersion regularity (`Function.Bijective` on `sphereLocalFramedMap4D`),
- Meets `G.stage1.baseMap` in a single canonical transverse product fiber strictly inside
  `puncturedDiscBase` (`‖u_dual‖ + ρ_dual < 1/4`, avoiding all punctures and all outer collars),
- Disjoint from `G.toEmbeddedCappedGrope4D.bodyCarrier` outside that single hemisphere disc!
(Self-intersections of `S` and intersections with caps or other transverse spheres are allowed.) -/
def IsTransverseFramedSphereToStage1
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K K_ext : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (S : CInfFramedSphere M K_ext) : Prop :=
  (∀ (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (x, v)) ∘ sphereLocalFramedMap4D S x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
  ∃ (u_dual : ClosedD2) (ρ_dual : ℝ),
    0 < ρ_dual ∧
    ‖(u_dual : Euc 2)‖ + ρ_dual < 1 / 4 ∧
    (∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ_dual <
        ‖(u_dual : Euc 2) - punctureCenter G.stage1.toThickened.genus j‖) ∧
    (∀ (u v : ClosedD2) (hmem : u_dual.1 + ρ_dual • v.1 ∈ ClosedD2),
      S.extMap (sphereS2HemispherePlus (ρ_dual • u.1), v.1) =
        G.stage1.baseMap (handleToEuc4 (⟨u_dual.1 + ρ_dual • v.1, hmem⟩, u))) ∧
    Disjoint
      (S.framing '' {p : SphereS2 × ClosedD2 |
        p.1.1 ∉ (fun u : ClosedD2 => sphereS2HemispherePlus (ρ_dual • u.1)) '' Set.univ})
      G.toEmbeddedCappedGrope4D.bodyCarrier

/-- **PARADOX-FREE, NON-DEGENERATE MASTER PILLAR 1 GLUE (`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`)**:
Directly composes Pillar 1A (`hP1A`: choosing `δ_geom` arbitrarily small relative to `δ_out` and
producing genuine smooth positive-genus 1-handlebody height-2 capped gropes
`G_W k : SmoothModelHeight2Grope4D (OG.b_W k)`, geometrically transverse framed 2-spheres
`S_W k : CInfFramedSphere M OG.obstacleWExt` to `(G_W k).stage1`, seam-respecting open ambient
neighborhoods `N₀ k` of diameter `< gropeHeightRaisingRadius δ_out`, cross-index outer-collar
disjointness, pairwise disjoint bodies, cross-component cap–body & sphere–body disjointness, and
`outerCollarInnerOpen ⊆ stage1.toThickened.intSet`!) and Pillar 1B (`hP1B`: BKKPR Ch. 13.2 +
Ch. 17–18 height raising, squeezing, skyscraper standardness, & collar gluing → `FlatFramedDiskFamilyOutput`)
to prove **`TwoScaleGenuineSmoothCInfDETStatement`**! -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18
    (hP1A :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
              (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
              (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet))
    (hP1B :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  intro ε
  let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
  let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
  let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
  obtain ⟨δ_geom, h16⟩ := hP1A η_fill
  refine ⟨δ_geom, fun r K ι P => ?_⟩
  obtain ⟨OG, N₀, G_W, S_W, hN₀_disj, hN₀_small, hGW_sub, hGW_int, hSW_sub, hSW_transv,
    hSW_offdiag, hN₀_outer, hN₀_other, hBody_pw, hCapBody_cross, hInner_GW⟩ := h16 r K ι P
  exact hP1B ε P OG N₀ hN₀_disj hN₀_small G_W S_W hGW_sub hGW_int hSW_sub hSW_transv
    hSW_offdiag hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW

end TwoScaleMasterGlue

end Poincare4DModern.Core
