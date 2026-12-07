import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 01: BKKPR Lemma 18.2 Height `3 → 2` Splitter
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_01_Lemma182Height24D`)

Proves **`p1bStep3_uniEng_lemma18_2_split_height2`** (BKKPR Lemma 18.2 for `m = 2`):
Given ANY height-3 punctured sphere-like grope `F_plus : SmoothModelGrope4D b_link 3` with
globally framing-injective meridian cap `D_merid : SmoothCap4D b_link` inside `U_open \ Z_ext`
(with `D_merid`'s open interior disjoint from `F_plus.carrier` and `F_plus.openCapsCarrier`
disjoint from `Set.range D_merid.disc.framing`), and any `N : ℕ`, simultaneously produces
`N` **strictly pairwise carrier-disjoint height-2 gropes**
`(G2 q : SmoothModelGrope4D (b_link.subDisc (hα q) hρ0 hρ32) 2)` paired with their exact
sub-meridians `M2 q := D_merid.subCap (hα q) hρ0 hρ32`, such that:
- Every `(G2 q).carrier ∪ Set.range (M2 q).disc.framing ⊆ U_open \ Z_ext`,
- Every `(G2 q).bodyCarrier ⊆ F_plus.bodyCarrier`,
- Every `(G2 q).bodyCarrier ∩ Set.range (M2 q).disc.framing = Set.range (b_link.subDisc ...).map`,
- Every `(M2 q).openInt` is disjoint from `(G2 q).carrier`,
- Every `(G2 q).openCapsCarrier` is disjoint from `Set.range (M2 q).disc.framing`,
- ALL `N` packages `(G2 q).carrier ∪ Set.range (M2 q).disc.framing` are globally pairwise disjoint,
- ALL Stage-2 top caps of every `G2 q` are pairwise full-framing disjoint, self-transverse,
  finite-DP, and triple-free!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section Lemma182Height3To2

/-- Helper: `SmoothCap4D.subCap` maps `OpenD2` into `C.openInt` and preserves global framing
injectivity. -/
lemma p1bStep3_uniEng_subCap_open_and_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
    Function.Injective (C.subCap hα hρ0 hρ).disc.framing := by
  have hmk : ∀ p : StandardHandle, ∃ v : ClosedD2,
      (C.subCap hα hρ0 hρ).disc.framing p = C.disc.framing (p.1, v) ∧
      v.1 0 = ρ * p.2.1 0 ∧ v.1 1 = Real.sin α + ρ * p.2.1 1 := fun p => by
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hmem : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![0, Real.sin α] + ρ • p.2.1 := by ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2) + ρ • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
        _ = |Real.sin α| + ρ * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ = |Real.sin α| := by
              have hsq : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ ^ 2 = |Real.sin α| ^ 2 := by
                rw [euc2_norm_sq_expand, sq_abs]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![0, Real.sin α] : Euc2), abs_nonneg (Real.sin α)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨⟨_, hmem⟩, ?_, by simp, by simp⟩
    rw [← (C.subCap hα hρ0 hρ).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, ⟨_, hmem⟩)]
    rfl
  constructor
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v, hv, _, _⟩ := hmk p; exact ⟨(p.1, v), hp, hv.symm⟩
  · intro p₁ p₂ hEq
    obtain ⟨v₁, hv₁, h10, h11⟩ := hmk p₁; obtain ⟨v₂, hv₂, h20, h21⟩ := hmk p₂
    rw [hv₁, hv₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv : v₁ = v₂ := (Prod.mk.inj hpair).2
    have h0 : p₁.2.1 0 = p₂.2.1 0 :=
      mul_left_cancel₀ hρ0.ne' (h10.symm.trans ((congrArg (fun w : ClosedD2 => w.1 0) hv).trans h20))
    have h1 : p₁.2.1 1 = p₂.2.1 1 :=
      mul_left_cancel₀ hρ0.ne' (by linarith [h11, h21, congrArg (fun w : ClosedD2 => w.1 1) hv])
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))

set_option maxHeartbeats 2400000 in
/-- **BKKPR Lemma 18.2 (`3 → 2`) Disjoint Height-2 Grope Factory (`p1bStep3_uniEng_lemma18_2_split_height2`)**:
Splits ANY height-3 grope `F_plus : SmoothModelGrope4D b_link 3` with globally framing-injective
meridian `D_merid : SmoothCap4D b_link` inside `U_open \ Z_ext` into `N` strictly pairwise
carrier-disjoint height-2 gropes `(G2 q, M2 q)` (with `M2 q := D_merid.subCap (hα q) hρ0 hρ32`)
having pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free top caps! -/
theorem p1bStep3_uniEng_lemma18_2_split_height2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (F_plus : SmoothModelGrope4D b_link 3)
    (D_merid : SmoothCap4D b_link) (hM_inj : Function.Injective D_merid.disc.framing)
    (hM_open_disj_F : Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      F_plus.carrier)
    (hF_openCaps_disj_M : Disjoint F_plus.openCapsCarrier (Set.range D_merid.disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hF_UZ : F_plus.carrier ⊆ U_open \ Z_ext)
    (hM_UZ : Set.range D_merid.disc.framing ⊆ U_open \ Z_ext)
    (N : ℕ) :
    ∃ (α : Fin N → ℝ) (ρ : ℝ)
      (hα_gb : ∀ q, |α q| ≤ gropeShiftBound 3)
      (hα : ∀ q, |α q| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (G2 : ∀ q : Fin N, SmoothModelGrope4D (b_link.subDisc (hα q) hρ0 hρ32) 2),
      let M2 (q : Fin N) : SmoothCap4D (b_link.subDisc (hα q) hρ0 hρ32) :=
        D_merid.subCap (hα q) hρ0 hρ32
      (∀ {q₁ q₂ : Fin N}, q₁ ≠ q₂ → 5 * ρ ≤ |α q₁ - α q₂|) ∧
      (∀ q, (G2 q).carrier ∪ Set.range (M2 q).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ q, (G2 q).bodyCarrier ⊆ F_plus.bodyCarrier) ∧
      (∀ q, Set.range (M2 q).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M2 q).disc.framing ∧
        Disjoint ((M2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2 q).carrier ∧
        (G2 q).bodyCarrier ∩ Set.range (M2 q).disc.framing = Set.range (b_link.subDisc (hα q) hρ0 hρ32).map ∧
        Disjoint (G2 q).openCapsCarrier (Set.range (M2 q).disc.framing)) ∧
      Pairwise (fun q₁ q₂ : Fin N =>
        Disjoint ((G2 q₁).carrier ∪ Set.range (M2 q₁).disc.framing)
          ((G2 q₂).carrier ∪ Set.range (M2 q₂).disc.framing)) ∧
      -- Pairwise full-framing disjointness + regularity of ALL Stage-2 top caps inside each `G2 q`:
      (∀ q,
        let H1 := Fin (G2 q).stage.toThickened.genus ⊕ Fin (G2 q).stage.toThickened.genus
        let C1 (x : H1) : SmoothModelGrope4D
            (Sum.elim (G2 q).stage.toThickened.basisA (G2 q).stage.toThickened.basisB x) 1 :=
          match x with | Sum.inl j => (G2 q).childA j | Sum.inr j => (G2 q).childB j
        let TopIdx := Σ x : H1, Fin (C1 x).stage.toThickened.genus ⊕ Fin (C1 x).stage.toThickened.genus
        let topCap (p : TopIdx) :
            SmoothCap4D (Sum.elim (C1 p.1).stage.toThickened.basisA (C1 p.1).stage.toThickened.basisB p.2) :=
          match p with
          | ⟨x, Sum.inl l⟩ => (C1 x).childA l
          | ⟨x, Sum.inr l⟩ => (C1 x).childB l
        Pairwise (fun p₁ p₂ : TopIdx =>
          Disjoint (Set.range (topCap p₁).disc.framing) (Set.range (topCap p₂).disc.framing)) ∧
        (∀ p (x y : ClosedD2), x ≠ y → (topCap p).disc.core x = (topCap p).disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D (topCap p).disc)
            (discCoreMap4D (topCap p).disc) x.1 y.1 ≠ 0) ∧
        (∀ p, {u : ClosedD2 × ClosedD2 | u.1 ≠ u.2 ∧
          (topCap p).disc.core u.1 = (topCap p).disc.core u.2}.Finite) ∧
        (∀ p (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (topCap p).disc.core x = (topCap p).disc.core y →
          (topCap p).disc.core x ≠ (topCap p).disc.core z)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- Step 1: Build `N` parallel shifted height-3 copies via `SmoothModelGrope4D.subGrope`.
  let B : ℝ := gropeShiftBound 3
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α : Fin N → ℝ := fun q => ((q.1 : ℝ) + 1) * step - B / 2
  have hα_gb : ∀ q : Fin N, |α q| ≤ B := fun q => by
    dsimp only [α, step]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg q.1
    have hqN : ((q.1 : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have : (q.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr q.2; linarith
    have hmul_le : ((q.1 : ℝ) + 1) * (B / ((N : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((q.1 : ℝ) + 1) * (B / ((N : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : ∀ q : Fin N, |α q| ≤ 1 / 16 := fun q =>
    ((hα_gb q).trans (gropeShiftBound_le_200 3)).trans (by norm_num)
  let ρ : ℝ := min (step / 6) (1 / 32)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {q₁ q₂ : Fin N}, q₁ ≠ q₂ → 5 * ρ ≤ |α q₁ - α q₂| := fun {q₁ q₂} hne => by
    have hneN : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α q₁ - α q₂ = ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * step := by dsimp only [α]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  let b_q (q : Fin N) : FramedDiskBoundary M K := b_link.subDisc (hα q) hρ0 hρ32
  let T_copy (q : Fin N) : SmoothModelGrope4D (b_q q) 3 :=
    (SmoothModelGrope4D.subGrope F_plus (hα_gb q) hρ0 hρ32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ F_plus.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope F_plus (hα_gb q) hρ0 hρ32).2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ F_plus.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope F_plus (hα_gb q) hρ0 hρ32).2.2.2.1
  have hTc_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint F_plus (hα_gb q₁) (hα_gb q₂) hρ0 hρ32 (hsep hne)
  let M_raw (q : Fin N) : SmoothCap4D (b_q q) := D_merid.subCap (hα q) hρ0 hρ32
  have hMraw_rng : ∀ q, Set.range (M_raw q).disc.framing ⊆ Set.range D_merid.disc.framing :=
    fun q => D_merid.subCap_range_subset (hα q) hρ0 hρ32
  have hMraw_open : ∀ q, (M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (p1bStep3_uniEng_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).1
  have hMraw_inj : ∀ q, Function.Injective (M_raw q).disc.framing :=
    fun q => (p1bStep3_uniEng_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).2
  have hMraw_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint (Set.range (M_raw q₁).disc.framing) (Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hM_inj hEq.symm
    have hy : Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1 = Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1 := by
      have := congrArg (fun p : StandardHandle => (p.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using this
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α q₁) + ρ * (p₁.2 : Euc2) 1) - Real.sin (α q₁)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw1, hρ0]
    have h2 : |(Real.sin (α q₂) + ρ * (p₂.2 : Euc2) 1) - Real.sin (α q₂)| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith only [hw2, hρ0]
    exact sin_band_disjoint (hα q₁) (hα q₂) hρ0 (hsep hne) h1 (hy ▸ h2)
  -- Step 2: Index ALL Stage-3 height-1 sub-gropes across ALL `N` copies simultaneously!
  let Idx1 (q : Fin N) := Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus
  let b1 (q : Fin N) : Idx1 q → FramedDiskBoundary M K :=
    Sum.elim (T_copy q).stage.toThickened.basisA (T_copy q).stage.toThickened.basisB
  let G1 (q : Fin N) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 2 :=
    match x with | Sum.inl j => (T_copy q).childA j | Sum.inr j => (T_copy q).childB j
  let Idx3 := Σ (q : Fin N) (x : Idx1 q),
    Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus
  let e3 : Fin (Fintype.card Idx3) ≃ Idx3 := (Fintype.equivFin Idx3).symm
  let b3 (p : Idx3) : FramedDiskBoundary M K :=
    Sum.elim (G1 p.1 p.2.1).stage.toThickened.basisA (G1 p.1 p.2.1).stage.toThickened.basisB p.2.2
  let G3 (p : Idx3) : SmoothModelGrope4D (b3 p) 1 :=
    match p with
    | ⟨q, x, Sum.inl l⟩ => (G1 q x).childA l
    | ⟨q, x, Sum.inr l⟩ => (G1 q x).childB l
  have hG1_body_sub : ∀ (q : Fin N) (x : Idx1 q),
      SmoothModelGrope4D.bodyCarrier (G1 q x) ⊆ (T_copy q).bodyCarrier := by
    rintro q (j | j)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB l)) j).trans
        subset_union_right
  have hS3_sub_G1body : ∀ p : Idx3,
      (G3 p).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G1 p.1 p.2.1) := by
    rintro ⟨q, x, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 q x).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1 q x).childB r)) l).trans
          subset_union_right)
  have hS3_sub_Tcbody : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ⊆ (T_copy p.1).bodyCarrier :=
    fun p => (hS3_sub_G1body p).trans (hG1_body_sub p.1 p.2.1)
  have hS3_pw : Pairwise fun p₁ p₂ : Idx3 =>
      Disjoint (G3 p₁).stage.toThickened.thickening (G3 p₂).stage.toThickened.thickening := by
    rintro ⟨q₁, x₁, y₁⟩ ⟨q₂, x₂, y₂⟩ hne
    by_cases hq : q₁ = q₂
    · subst hq
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h1 : (G3 ⟨q₁, x₁, y₁⟩).stage.toThickened.thickening ⊆
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 q₁ x₁).childB l)) y₁ := by
          cases y₁ <;> exact subset_union_left.trans subset_union_left
        have h2 : (G3 ⟨q₁, x₁, y₂⟩).stage.toThickened.thickening ⊆
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1 q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1 q₁ x₁).childB l)) y₂ := by
          cases y₂ <;> exact subset_union_left.trans subset_union_left
        exact ((G1 q₁ x₁).child_body_pw hy).mono h1 h2
      · have h1 : SmoothModelGrope4D.bodyCarrier (G1 q₁ x₁) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₁ := by cases x₁ <;> rfl
        have h2 : SmoothModelGrope4D.bodyCarrier (G1 q₁ x₂) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₂ := by cases x₂ <;> rfl
        exact ((T_copy q₁).child_body_pw hx).mono
          (h1 ▸ hS3_sub_G1body ⟨q₁, x₁, y₁⟩) (h2 ▸ hS3_sub_G1body ⟨q₁, x₂, y₂⟩)
    · exact (hTc_pw hq).mono (hS3_sub_Tcbody _) (hS3_sub_Tcbody _)
  have hC3_sub_Fopen : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ F_plus.openCapsCarrier := by
    rintro ⟨q, x, l | l⟩ s r
    · refine Subset.trans ?_ (hTc_open q)
      have h1 : (if s then (((G1 q x).childA l).childB r).disc.framing
          else (((G1 q x).childA l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆
          SmoothModelGrope4D.openCapsCarrier (G1 q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1 q x).childA l).childA k).disc.framing '' _) r).trans subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 q x).childA k)) l).trans subset_union_left)
        · exact ((subset_iUnion (fun k => (((G1 q x).childA l).childB k).disc.framing '' _) r).trans subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 q x).childA k)) l).trans subset_union_left)
      refine h1.trans ?_
      cases x with
      | inl j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left
      | inr j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right
    · refine Subset.trans ?_ (hTc_open q)
      have h1 : (if s then (((G1 q x).childB l).childB r).disc.framing
          else (((G1 q x).childB l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆
          SmoothModelGrope4D.openCapsCarrier (G1 q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1 q x).childB l).childA k).disc.framing '' _) r).trans subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 q x).childB k)) l).trans subset_union_right)
        · exact ((subset_iUnion (fun k => (((G1 q x).childB l).childB k).disc.framing '' _) r).trans subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1 q x).childB k)) l).trans subset_union_right)
      refine h1.trans ?_
      cases x with
      | inl j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left
      | inr j => exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right
  have hFopen_disj_Fbody : Disjoint F_plus.openCapsCarrier F_plus.bodyCarrier := by
    refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
    · exact F_plus.child_openCaps_disj_body (Sum.inl j)
    · exact F_plus.child_openCaps_disj_body (Sum.inr j)
  have hFopen_sub_caps : F_plus.openCapsCarrier ⊆ F_plus.capsCarrier := by
    refine union_subset_union (iUnion_mono fun j₁ => ?_) (iUnion_mono fun j₁ => ?_)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
  let Z12 (q : Fin N) : Set M := (T_copy q).stage.toThickened.thickening ∪
    (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childA j).stage.toThickened.thickening) ∪
    (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childB j).stage.toThickened.thickening)
  have hZ12_cpt : ∀ q, IsCompact (Z12 q) := fun q =>
    ((T_copy q).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => ((T_copy q).childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j => ((T_copy q).childB j).stage.toThickened.isCompact_thickening)
  have hZ12_sub_Tcbody : ∀ q, Z12 q ⊆ (T_copy q).bodyCarrier := fun q =>
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hS3_inter_Z12 : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ∩ Z12 p.1 ⊆ Set.range (b3 p).map := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hz12⟩
    have hdisj_stage1 : z ∉ (T_copy q).stage.toThickened.thickening := by
      intro hzG
      have hmem : z ∈ SmoothModelGrope4D.bodyCarrier (G1 q x) ∩ (T_copy q).stage.toThickened.thickening :=
        ⟨hS3_sub_G1body ⟨q, x, y⟩ hz3, hzG⟩
      have hb1 : z ∈ Set.range (b1 q x).map := by
        cases x with
        | inl j => exact ((T_copy q).childA_inter_stage j).subset hmem
        | inr j => exact ((T_copy q).childB_inter_stage j).subset hmem
      have hz2 : z ∈ (G1 q x).stage.toThickened.thickening := (G1 q x).stage.toThickened.bdry_subset hb1
      have hmem2 : z ∈ (G3 ⟨q, x, y⟩).stage.toThickened.thickening ∩ (G1 q x).stage.toThickened.thickening :=
        ⟨hz3, hz2⟩
      cases y with
      | inl l =>
        have hb3 : z ∈ Set.range ((G1 q x).stage.toThickened.basisA l).map :=
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
            ((G1 q x).childA_inter_stage l).subset) hmem2
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 q x).stage l)
          (((G1 q x).stage.basisA_subset_bdry l).trans sdiff_subset hb3) hb1
      | inr l =>
        have hb3 : z ∈ Set.range ((G1 q x).stage.toThickened.basisB l).map :=
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
            ((G1 q x).childB_inter_stage l).subset) hmem2
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1 q x).stage l)
          (((G1 q x).stage.basisB_subset_bdry l).trans sdiff_subset hb3) hb1
    rcases hz12 with (hzG | hA) | hB
    · exact (hdisj_stage1 hzG).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have h1 : SmoothModelGrope4D.bodyCarrier (G1 q x) =
            Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
              (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by cases x <;> rfl
        exact Set.disjoint_left.mp ((T_copy q).child_body_pw hne) (h1 ▸ hS3_sub_G1body ⟨q, x, y⟩ hz3)
          ((subset_union_left.trans subset_union_left) hj)
      subst hxj
      cases y with
      | inl l =>
        exact ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
          (((T_copy q).childA j).childA_inter_stage l).subset) ⟨hz3, hj⟩
      | inr l =>
        exact ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
          (((T_copy q).childA j).childB_inter_stage l).subset) ⟨hz3, hj⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have h1 : SmoothModelGrope4D.bodyCarrier (G1 q x) =
            Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
              (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by cases x <;> rfl
        exact Set.disjoint_left.mp ((T_copy q).child_body_pw hne) (h1 ▸ hS3_sub_G1body ⟨q, x, y⟩ hz3)
          ((subset_union_left.trans subset_union_left) hj)
      subst hxj
      cases y with
      | inl l =>
        exact ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
          (((T_copy q).childB j).childA_inter_stage l).subset) ⟨hz3, hj⟩
      | inr l =>
        exact ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
          (((T_copy q).childB j).childB_inter_stage l).subset) ⟨hz3, hj⟩
  let Z_all : Set M := Z_ext ∪ (⋃ q : Fin N, Z12 q) ∪ (⋃ q : Fin N, Set.range (M_raw q).disc.framing)
  have hZall_cl : IsClosed Z_all :=
    (hZ_cl.union (isCompact_iUnion hZ12_cpt).isClosed).union
      (isCompact_iUnion fun q : Fin N => isCompact_range (M_raw q).disc.framing.continuous).isClosed
  have hS3_UZ : ∀ p : Idx3, (G3 p).stage.toThickened.thickening \ Set.range (b3 p).map ⊆ U_open \ Z_all := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hznb⟩
    have hzF : z ∈ F_plus.bodyCarrier := hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ hz3)
    refine ⟨(hF_UZ (Or.inl hzF)).1, ?_⟩
    rintro ((hZ | hZ12) | hM)
    · exact (hF_UZ (Or.inl hzF)).2 hZ
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      by_cases hqq' : q = q'
      · subst hqq'; exact hznb (hS3_inter_Z12 ⟨q, x, y⟩ ⟨hz3, hq'⟩)
      · exact Set.disjoint_left.mp (hTc_pw hqq') (hS3_sub_Tcbody ⟨q, x, y⟩ hz3) (hZ12_sub_Tcbody q' hq')
    · rcases mem_iUnion.mp hM with ⟨q', ⟨u, huEq⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_F (hMraw_open q' ⟨u, hu, huEq⟩) (Or.inl hzF)
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbq' : z ∈ Set.range (b_q q').map := ⟨qu, ((M_raw q').disc.agrees_boundary qu).symm.trans huEq⟩
        have hzZ12' : z ∈ Z12 q' :=
          (subset_union_left.trans subset_union_left) ((T_copy q').stage.toThickened.bdry_subset hbq')
        by_cases hqq' : q = q'
        · subst hqq'; exact hznb (hS3_inter_Z12 ⟨q, x, y⟩ ⟨hz3, hzZ12'⟩)
        · exact Set.disjoint_left.mp (hTc_pw hqq') (hS3_sub_Tcbody ⟨q, x, y⟩ hz3) (hZ12_sub_Tcbody q' hzZ12')
  have hC3_UZ : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_all := by
    intro p s r z hz
    have hzO := hC3_sub_Fopen p s r hz
    refine ⟨(hF_UZ (Or.inr (hFopen_sub_caps hzO))).1, ?_⟩
    rintro ((hZ | hZ12) | hM)
    · exact (hF_UZ (Or.inr (hFopen_sub_caps hzO))).2 hZ
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hFopen_disj_Fbody hzO (hTc_body q' (hZ12_sub_Tcbody q' hq'))
    · rcases mem_iUnion.mp hM with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hF_openCaps_disj_M hzO (hMraw_rng q' hq')
  -- Step 3: Simultaneously symmetrically contract ALL Stage-3 height-1 sub-gropes across ALL `N` copies!
  obtain ⟨Δ_fin, _, hΔ_UZ, hΔ_rng, _, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, _, _, _, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx3)
      (K := fun _ => K) (b := fun i => b3 (e3 i)) (S := fun i => (G3 (e3 i)).stage)
      (C_A := fun i r => (G3 (e3 i)).childA r) (C_B := fun i r => (G3 (e3 i)).childB r)
      (fun i₁ i₂ hne => hS3_pw (e3.injective.ne hne))
      (fun i r i' => hFopen_disj_Fbody.mono (hC3_sub_Fopen (e3 i) false r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
      (fun i r i' => hFopen_disj_Fbody.mono (hC3_sub_Fopen (e3 i) true r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
      U_open hU_open (fun _ => hU_K) Z_all hZall_cl
      (fun i => hS3_UZ (e3 i)) (fun i r => hC3_UZ (e3 i) false r) (fun i r => hC3_UZ (e3 i) true r)
      (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let Δ_idx (p : Idx3) : SmoothCap4D (b3 p) := (e3.apply_symm_apply p) ▸ Δ_fin (e3.symm p)
  have hΔ_fr : ∀ p : Idx3, (Δ_idx p).disc.framing = (Δ_fin (e3.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx3 => K) (b_D := b3) (e3.apply_symm_apply p) (Δ_fin (e3.symm p))
  have hΔ_core : ∀ p : Idx3, (Δ_idx p).disc.core = (Δ_fin (e3.symm p)).disc.core := fun p =>
    ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hΔ_fr p)
  have hΔ_cm : ∀ p : Idx3, discCoreMap4D (Δ_idx p).disc = discCoreMap4D (Δ_fin (e3.symm p)).disc := fun p =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx3 => K) (b_D := b3) (e3.apply_symm_apply p) (Δ_fin (e3.symm p))
  -- Step 4: Assemble all `N` globally pairwise carrier-disjoint height-2 gropes `G2 q`!
  have hS1_sub_Z12 : ∀ (q : Fin N) (x : Idx1 q), (G1 q x).stage.toThickened.thickening ⊆ Z12 q := by
    rintro q (j | j)
    · exact (subset_iUnion (fun k => ((T_copy q).childA k).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun k => ((T_copy q).childB k).stage.toThickened.thickening) j).trans
        subset_union_right
  have hbody1_eq : ∀ (q : Fin N) (x : Idx1 q),
      (G1 q x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisB l).map) =
        (G1 q x).stage.toThickened.thickening := fun q x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1 q x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1 q x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (q : Fin N) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 1 :=
    { stage := (G1 q x).stage
      childA := fun l => Δ_idx ⟨q, x, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨q, x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1 q x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1 q x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1 q x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1 q x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 q x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1 q x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inl l⟩).disc.framing '' _)
            ((G1 q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS =>
            (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12 q x hS⟩)))
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inr l⟩).disc.framing '' _)
            ((G1 q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1 q x).stage.toThickened.genus, Set.range ((G1 q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS =>
            (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12 q x hS⟩))) }
  have hG1'_body : ∀ (q : Fin N) (x : Idx1 q),
      SmoothModelGrope4D.bodyCarrier (G1' q x) = (G1 q x).stage.toThickened.thickening :=
    hbody1_eq
  have hG2_body_raw : ∀ q : Fin N,
      (T_copy q).stage.toThickened.thickening ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j))) ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j))) =
        Z12 q := fun q => by
    simp only [hG1'_body]; rfl
  let G2 (q : Fin N) : SmoothModelGrope4D (b_q q) 2 :=
    { stage := (T_copy q).stage
      childA := fun j => G1' q (Sum.inl j)
      childB := fun j => G1' q (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j)) ∩ _ = _
        rw [hG1'_body q (Sum.inl j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((T_copy q).childA_inter_stage j).subset)
          (subset_inter ((T_copy q).childA j).stage.toThickened.bdry_subset ((T_copy q).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j)) ∩ _ = _
        rw [hG1'_body q (Sum.inr j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((T_copy q).childB_inter_stage j).subset)
          (subset_inter ((T_copy q).childB j).stage.toThickened.bdry_subset ((T_copy q).stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₂)))
          rw [hG1'_body, hG1'_body]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₂)))
          rw [hG1'_body, hG1'_body]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₂)))
          rw [hG1'_body, hG1'_body]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₂)))
          rw [hG1'_body, hG1'_body]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' q (Sum.inl j)))
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl r))) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr r))))
          rw [hG2_body_raw q]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨q, Sum.inl j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
          · change Disjoint ((Δ_idx ⟨q, Sum.inl j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' q (Sum.inr j)))
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl r))) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr r))))
          rw [hG2_body_raw q]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨q, Sum.inr j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
          · change Disjoint ((Δ_idx ⟨q, Sum.inr j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩))) }
  have hG2_body : ∀ q, (G2 q).bodyCarrier = Z12 q := hG2_body_raw
  have hG2_caps_eq : ∀ q, (G2 q).capsCarrier =
      ⋃ (x : Idx1 q) (y : Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus),
        Set.range (Δ_idx ⟨q, x, y⟩).disc.framing := fun q => by
    ext z; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hA' | hB'⟩
        · rcases mem_iUnion.mp hA' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
        · rcases mem_iUnion.mp hB' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
      · rcases mem_iUnion.mp hB with ⟨j, hA' | hB'⟩
        · rcases mem_iUnion.mp hA' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
        · rcases mem_iUnion.mp hB' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
    · intro hz; rcases mem_iUnion₂.mp hz with ⟨j | j, l | l, h⟩
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, h⟩)⟩)
  have hG2_open_eq : ∀ q, (G2 q).openCapsCarrier =
      ⋃ (x : Idx1 q) (y : Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus),
        (Δ_idx ⟨q, x, y⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := fun q => by
    ext z; constructor
    · rintro (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hA' | hB'⟩
        · rcases mem_iUnion.mp hA' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
        · rcases mem_iUnion.mp hB' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
      · rcases mem_iUnion.mp hB with ⟨j, hA' | hB'⟩
        · rcases mem_iUnion.mp hA' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
        · rcases mem_iUnion.mp hB' with ⟨l, hl⟩
          exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
    · intro hz; rcases mem_iUnion₂.mp hz with ⟨j | j, l | l, h⟩
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, h⟩)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, h⟩)⟩)
  have hb3_sub_Z12 : ∀ p : Idx3, Set.range (b3 p).map ⊆ Z12 p.1 := by
    rintro ⟨q, x, l | l⟩
    · exact ((G1 q x).stage.toThickened.basisA_subset l).trans (hS1_sub_Z12 q x)
    · exact ((G1 q x).stage.toThickened.basisB_subset l).trans (hS1_sub_Z12 q x)
  -- Check containment in `U_open \ Z_ext`:
  have hG2_sub_UZ : ∀ q, (G2 q).carrier ∪ Set.range (M_raw q).disc.framing ⊆ U_open \ Z_ext := by
    intro q z hz
    rcases hz with (hbody | hcaps) | hM
    · rw [hG2_body q] at hbody
      exact hF_UZ (Or.inl (hTc_body q (hZ12_sub_Tcbody q hbody)))
    · rw [hG2_caps_eq q] at hcaps
      rcases mem_iUnion₂.mp hcaps with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rcases hΔ_rng _ hxy with hUZ | hb
      · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
        exact hF_UZ (Or.inl (hTc_body q (hZ12_sub_Tcbody q (hb3_sub_Z12 ⟨q, x, y⟩ hb'))))
    · exact hM_UZ (hMraw_rng q hM)
  -- Check disjointness of caps of `G2 q₁` from body ∪ meridian of `G2 q₂` (`q₁ ≠ q₂`):
  have hG2_caps_disj_other : ∀ {q₁ q₂ : Fin N}, q₁ ≠ q₂ →
      Disjoint (G2 q₁).capsCarrier ((G2 q₂).bodyCarrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [hG2_caps_eq q₁, hG2_body q₂]
    refine disjoint_iUnion₂_left.mpr fun x y => ?_
    rw [hΔ_fr, Set.disjoint_left]; intro z hz1 hz2
    rcases hΔ_rng _ hz1 with hUZ | hb
    · rcases hz2 with hZ2 | hM2
      · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q₂, hZ2⟩)))
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q₂, hM2⟩))
    · have hb' : z ∈ Set.range (b3 ⟨q₁, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
      have hz1_body : z ∈ (T_copy q₁).bodyCarrier := hZ12_sub_Tcbody q₁ (hb3_sub_Z12 ⟨q₁, x, y⟩ hb')
      rcases hz2 with hZ2 | ⟨u, rfl⟩
      · exact Set.disjoint_left.mp (hTc_pw hne) hz1_body (hZ12_sub_Tcbody q₂ hZ2)
      · by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp hM_open_disj_F (hMraw_open q₂ ⟨u, hu, rfl⟩) (Or.inl (hTc_body q₁ hz1_body))
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
          have hz2_body : (M_raw q₂).disc.framing u ∈ (T_copy q₂).bodyCarrier :=
            hZ12_sub_Tcbody q₂ ((subset_union_left.trans subset_union_left)
              ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩))
          exact Set.disjoint_left.mp (hTc_pw hne) hz1_body hz2_body
  -- Check meridian properties for each `q`:
  have hMraw_open_disj_G2 : ∀ q,
      Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2 q).carrier := by
    intro q; refine Disjoint.union_right ?_ ?_
    · rw [hG2_body q]
      exact hM_open_disj_F.mono (hMraw_open q) (((hZ12_sub_Tcbody q).trans (hTc_body q)).trans subset_union_left)
    · rw [hG2_caps_eq q]; refine disjoint_iUnion₂_right.mpr fun x y => ?_
      rw [hΔ_fr, Set.disjoint_left]; intro z hzM hzΔ
      rcases hΔ_rng _ hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q, image_subset_range _ _ hzM⟩))
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
        exact Set.disjoint_left.mp hM_open_disj_F (hMraw_open q hzM)
          (Or.inl (hTc_body q (hZ12_sub_Tcbody q (hb3_sub_Z12 ⟨q, x, y⟩ hb'))))
  have hG2_body_inter_M : ∀ q,
      (G2 q).bodyCarrier ∩ Set.range (M_raw q).disc.framing = Set.range (b_q q).map := fun q => by
    apply Subset.antisymm
    · rintro z ⟨hzB, u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact False.elim (Set.disjoint_left.mp (hMraw_open_disj_G2 q) ⟨u, hu, rfl⟩ (Or.inl hzB))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm⟩
    · rintro _ ⟨qu, rfl⟩
      exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (G2 q) ⟨qu, rfl⟩,
        ⟨qu.1, (M_raw q).disc.agrees_boundary qu⟩⟩
  have hG2_open_disj_M : ∀ q, Disjoint (G2 q).openCapsCarrier (Set.range (M_raw q).disc.framing) := by
    intro q; rw [hG2_open_eq q]; refine disjoint_iUnion₂_left.mpr fun x y => ?_
    rw [hΔ_fr]; exact Set.disjoint_left.mpr fun _ hzO hzM => (hΔ_UZ _ hzO).2 (Or.inr (mem_iUnion.mpr ⟨q, hzM⟩))
  -- Check global pairwise disjointness across ALL `N` copies:
  have hG2_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint ((G2 q₁).carrier ∪ Set.range (M_raw q₁).disc.framing)
        ((G2 q₂).carrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne
    have hcaps_pw : Disjoint (G2 q₁).capsCarrier (G2 q₂).capsCarrier := by
      rw [hG2_caps_eq q₁, hG2_caps_eq q₂]
      refine disjoint_iUnion₂_left.mpr fun x₁ y₁ => disjoint_iUnion₂_right.mpr fun x₂ y₂ => ?_
      rw [hΔ_fr, hΔ_fr]
      exact hΔ_pw (e3.symm.injective.ne (fun h => hne (congrArg Sigma.fst h)))
    have hB1_M2 : Disjoint (G2 q₁).bodyCarrier (Set.range (M_raw q₂).disc.framing) := by
      rw [hG2_body q₁, Set.disjoint_left]; rintro z hz1 ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_F (hMraw_open q₂ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₁ (hZ12_sub_Tcbody q₁ hz1)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne) (hZ12_sub_Tcbody q₁ hz1)
          (hZ12_sub_Tcbody q₂ ((subset_union_left.trans subset_union_left)
            ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩)))
    have hB2_M1 : Disjoint (Set.range (M_raw q₁).disc.framing) (G2 q₂).bodyCarrier := by
      rw [hG2_body q₂, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hz2
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_F (hMraw_open q₁ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₂ (hZ12_sub_Tcbody q₂ hz2)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne)
          (hZ12_sub_Tcbody q₁ ((subset_union_left.trans subset_union_left)
            ((T_copy q₁).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₁).disc.agrees_boundary qu).symm⟩)))
          (hZ12_sub_Tcbody q₂ hz2)
    have hB_pw : Disjoint (G2 q₁).bodyCarrier (G2 q₂).bodyCarrier := by
      rw [hG2_body q₁, hG2_body q₂]
      exact (hTc_pw hne).mono (hZ12_sub_Tcbody q₁) (hZ12_sub_Tcbody q₂)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact Disjoint.union_right (Disjoint.union_right hB_pw
        ((hG2_caps_disj_other hne.symm).mono_right subset_union_left).symm) hB1_M2
    · exact Disjoint.union_right (Disjoint.union_right ((hG2_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
        ((hG2_caps_disj_other hne).mono_right subset_union_right)
    · exact Disjoint.union_right (Disjoint.union_right hB2_M1
        ((hG2_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hMraw_pw hne)
  refine ⟨α, ρ, hα_gb, hα, hρ0, hρ32, G2, hsep, hG2_sub_UZ,
    fun q => (hG2_body q ▸ hZ12_sub_Tcbody q).trans (hTc_body q),
    fun q => ⟨hMraw_rng q, hMraw_inj q, hMraw_open_disj_G2 q, hG2_body_inter_M q, hG2_open_disj_M q⟩,
    hG2_pw, ?_⟩
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    have hne3 : (⟨q, x₁, y₁⟩ : Idx3) ≠ ⟨q, x₂, y₂⟩ := by
      intro h; apply hne
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> cases h <;> rfl
    have h1 : ∀ (x : Idx1 q) (y : Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus),
        (match (⟨x, y⟩ : Σ x : Idx1 q, Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus) with
          | ⟨x, Sum.inl l⟩ => (G1' q x).childA l
          | ⟨x, Sum.inr l⟩ => (G1' q x).childB l).disc.framing =
        (Δ_idx ⟨q, x, y⟩).disc.framing := by
      rintro (j | j) (l | l) <;> rfl
    change Disjoint
      (Set.range (match (⟨x₁, y₁⟩ : Σ x : Idx1 q, Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus) with
        | ⟨x, Sum.inl l⟩ => (G1' q x).childA l | ⟨x, Sum.inr l⟩ => (G1' q x).childB l).disc.framing)
      (Set.range (match (⟨x₂, y₂⟩ : Σ x : Idx1 q, Fin (G1 q x).stage.toThickened.genus ⊕ Fin (G1 q x).stage.toThickened.genus) with
        | ⟨x, Sum.inl l⟩ => (G1' q x).childA l | ⟨x, Sum.inr l⟩ => (G1' q x).childB l).disc.framing)
    rw [h1 x₁ y₁, h1 x₂ y₂, hΔ_fr, hΔ_fr]
    exact hΔ_pw (e3.symm.injective.ne hne3)
  · rintro ⟨x, y⟩ u v huv hEq
    have hEq' : (Δ_idx ⟨q, x, y⟩).disc.core u = (Δ_idx ⟨q, x, y⟩).disc.core v := by
      cases x <;> cases y <;> exact hEq
    rw [hΔ_core] at hEq'
    have hres := hΔ_sign (e3.symm ⟨q, x, y⟩) u v huv hEq'
    rw [← hΔ_cm ⟨q, x, y⟩] at hres
    cases x <;> cases y <;> exact hres
  · rintro ⟨x, y⟩
    have hfin := hΔ_fin (e3.symm ⟨q, x, y⟩)
    rw [← hΔ_core ⟨q, x, y⟩] at hfin
    cases x <;> cases y <;> exact hfin
  · rintro ⟨x, y⟩ u v w h1 h2 h3 hEq
    have hEq' : (Δ_idx ⟨q, x, y⟩).disc.core u = (Δ_idx ⟨q, x, y⟩).disc.core v := by
      cases x <;> cases y <;> exact hEq
    rw [hΔ_core] at hEq'
    have hnt := hΔ_nt (e3.symm ⟨q, x, y⟩) u v w h1 h2 h3 hEq'
    rw [← hΔ_core ⟨q, x, y⟩] at hnt
    cases x <;> cases y <;> exact hnt

end Lemma182Height3To2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_subCap_open_and_inj
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_lemma18_2_split_height2
