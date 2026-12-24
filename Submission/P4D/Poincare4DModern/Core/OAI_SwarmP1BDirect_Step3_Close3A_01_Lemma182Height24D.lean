import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 1 Module 01:
# Height-2 Lemma 18.2 Disjoint Copy Factory & Finite Height-2 Balanced Contraction
(`OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D`)

Proves two general, interface-independent 4D grope engines for literal BKKPR Prop. 18.1:
1. **`p1bStep3_lemma18_2_split_height2`**: Given ANY height-3 punctured sphere-like grope
   `T_minus : SmoothModelGrope4D b_link 3` with embedded meridian cap `D_merid : SmoothCap4D b_link`
   inside `U_open \ Z_ext` and any `N : ℕ`, sequentially contracts all Stage-3 height-1 sub-gropes
   across `N` parallel copies (`SmoothModelGrope4D.subGrope`) to produce `N` **strictly pairwise
   disjoint height-2 capped gropes `(G2 q, M2 q)`** inside `U_open \ Z_ext`, with globally pairwise
   full-framing-disjoint, self-transverse, finite-DP, triple-free Stage-2 caps!
2. **`p1bStep3_height2_family_balanced_contract`**: Given ANY finite family of body-disjoint
   height-2 gropes `G : ∀ i : ι, SmoothModelGrope4D (b i) 2` inside `U_open \ Z_ext` (whose top
   caps may intersect arbitrarily inside `U_open \ Z_ext`), sequentially contracts all Stage-2
   height-1 sub-gropes (`p1bStep3_symContract_seq_pushOff_4d`) and then asymmetrically contracts
   each Stage-1 surface (`asymmetricContractSurfaceStageA_balanced`) inside separated neighborhoods,
   producing **globally pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free,
   and balanced (`discSelfInterSignSum orient (Δ i).disc = 0`)** smooth caps `Δ i : SmoothCap4D (b i)`
   matching `(G i).stage.baseMap` near `S¹`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section Close3A_01

/-! ## Section 1 — SubCap Open-Interior & Global Injectivity Helper -/

private lemma close3A_subCap_open_and_inj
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

/-- Top-cap index for a height-2 grope `G : SmoothModelGrope4D b 2`: chooses a Stage-1 handle/side
`x`, then a Stage-2 handle/side `y`. -/
abbrev Height2TopCapIdx {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) : Type :=
  Σ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
    let G1 : SmoothModelGrope4D (Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB x) 1 :=
      match x with | Sum.inl j => G.childA j | Sum.inr j => G.childB j
    Fin G1.stage.toThickened.genus ⊕ Fin G1.stage.toThickened.genus

/-- Boundary of a top cap of `G : SmoothModelGrope4D b 2`. -/
def Height2TopCapBdy {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) (idx : Height2TopCapIdx G) : FramedDiskBoundary M K :=
  match idx with
  | ⟨Sum.inl j, Sum.inl l⟩ => (G.childA j).stage.toThickened.basisA l
  | ⟨Sum.inl j, Sum.inr l⟩ => (G.childA j).stage.toThickened.basisB l
  | ⟨Sum.inr j, Sum.inl l⟩ => (G.childB j).stage.toThickened.basisA l
  | ⟨Sum.inr j, Sum.inr l⟩ => (G.childB j).stage.toThickened.basisB l

/-- Top cap of `G : SmoothModelGrope4D b 2` at `idx : Height2TopCapIdx G`. -/
def Height2TopCap {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) (idx : Height2TopCapIdx G) :
    SmoothCap4D (Height2TopCapBdy G idx) :=
  match idx with
  | ⟨Sum.inl j, Sum.inl l⟩ => (G.childA j).childA l
  | ⟨Sum.inl j, Sum.inr l⟩ => (G.childA j).childB l
  | ⟨Sum.inr j, Sum.inl l⟩ => (G.childB j).childA l
  | ⟨Sum.inr j, Sum.inr l⟩ => (G.childB j).childB l

/-! ## Section 2 — BKKPR Lemma 18.2 (`m = 2`) Height-3 → `N` Disjoint Height-2 Copies -/

set_option maxHeartbeats 2400000 in
/-- **BKKPR Lemma 18.2 (`m = 2`) Disjoint Parallel Height-2 Grope Factory**:
Given ANY height-3 punctured sphere-like grope `T_minus : SmoothModelGrope4D b_link 3` with
embedded meridian cap `D_merid : SmoothCap4D b_link` inside `U_open \ Z_ext` (with open meridian
disjoint from `T_minus.carrier` and open top caps disjoint from `range D_merid.disc.framing`), and
any `N : ℕ`, produces `N` **strictly pairwise disjoint height-2 capped gropes `(G2 q, M2 q)`** inside
`U_open \ Z_ext`, where:
- every `M2 q` is the exact globally framing-injective subcap `D_merid.subCap (hα q) hρ0 hρ32`
  with open interior disjoint from `(G2 q).carrier`,
- every `(G2 q).bodyCarrier ⊆ T_minus.bodyCarrier`,
- ALL Stage-2 top caps across ALL `q : Fin N` and ALL `idx : Height2TopCapIdx (G2 q)` are
  globally pairwise full-framing-disjoint, self-transverse, finite-DP, and triple-free! -/
theorem p1bStep3_lemma18_2_split_height2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (T_minus : SmoothModelGrope4D b_link 3)
    (D_merid : SmoothCap4D b_link) (hM_inj : Function.Injective D_merid.disc.framing)
    (hM_open_disj_T : Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T_minus.carrier)
    (hT_openCaps_disj_M : Disjoint T_minus.openCapsCarrier (Set.range D_merid.disc.framing))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hT_UZ : T_minus.carrier ⊆ U_open \ Z_ext)
    (hM_UZ : Set.range D_merid.disc.framing ⊆ U_open \ Z_ext)
    (N : ℕ) :
    ∃ (α : Fin N → ℝ) (ρ : ℝ)
      (hα : ∀ q, |α q| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
      (G2 : ∀ q : Fin N, SmoothModelGrope4D (b_link.subDisc (hα q) hρ0 hρ32) 2)
      (M2 : ∀ q : Fin N, SmoothCap4D (b_link.subDisc (hα q) hρ0 hρ32)),
      (∀ q, (G2 q).carrier ∪ Set.range (M2 q).disc.framing ⊆ U_open \ Z_ext) ∧
      (∀ q, (G2 q).bodyCarrier ⊆ T_minus.bodyCarrier) ∧
      (∀ q, Set.range (M2 q).disc.framing ⊆ Set.range D_merid.disc.framing ∧
        Function.Injective (M2 q).disc.framing ∧
        (∀ u : ClosedD2, (M2 q).disc.core u = (D_merid.subCap (hα q) hρ0 hρ32).disc.core u) ∧
        Disjoint ((M2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2 q).carrier ∧
        (G2 q).bodyCarrier ∩ Set.range (M2 q).disc.framing =
          Set.range (b_link.subDisc (hα q) hρ0 hρ32).map) ∧
      Pairwise (fun q₁ q₂ : Fin N =>
        Disjoint ((G2 q₁).carrier ∪ Set.range (M2 q₁).disc.framing)
          ((G2 q₂).carrier ∪ Set.range (M2 q₂).disc.framing)) ∧
      Pairwise (fun a b : Σ q : Fin N, Height2TopCapIdx (G2 q) =>
        Disjoint (Set.range (Height2TopCap (G2 a.1) a.2).disc.framing)
          (Set.range (Height2TopCap (G2 b.1) b.2).disc.framing)) ∧
      (∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)) (x y : ClosedD2), x ≠ y →
        (Height2TopCap (G2 q) idx).disc.core x = (Height2TopCap (G2 q) idx).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Height2TopCap (G2 q) idx).disc)
          (discCoreMap4D (Height2TopCap (G2 q) idx).disc) x.1 y.1 ≠ 0) ∧
      (∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)),
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (Height2TopCap (G2 q) idx).disc.core p.1 = (Height2TopCap (G2 q) idx).disc.core p.2}.Finite) ∧
      (∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)) (x y z : ClosedD2),
        x ≠ y → x ≠ z → y ≠ z →
        (Height2TopCap (G2 q) idx).disc.core x = (Height2TopCap (G2 q) idx).disc.core y →
        (Height2TopCap (G2 q) idx).disc.core x ≠ (Height2TopCap (G2 q) idx).disc.core z) := by
  classical
  -- Step 1: Build `N` explicit shifted copies of height-3 `T_minus` and `D_merid`.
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
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ T_minus.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ T_minus.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_minus (hα_gb q) hρ0 hρ32).2.2.2.1
  have hTc_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_minus (hα_gb q₁) (hα_gb q₂) hρ0 hρ32 (hsep hne)
  let M_raw (q : Fin N) : SmoothCap4D (b_q q) := D_merid.subCap (hα q) hρ0 hρ32
  have hMraw_rng : ∀ q, Set.range (M_raw q).disc.framing ⊆ Set.range D_merid.disc.framing :=
    fun q => D_merid.subCap_range_subset (hα q) hρ0 hρ32
  have hMraw_open : ∀ q, (M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (close3A_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).1
  have hMraw_inj : ∀ q, Function.Injective (M_raw q).disc.framing :=
    fun q => (close3A_subCap_open_and_inj D_merid hM_inj (hα q) hρ0 hρ32).2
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
  -- Step 2: Index all Stage-3 height-1 sub-gropes across all `N` copies.
  let Idx1 (q : Fin N) := Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus
  let b1 (q : Fin N) (x : Idx1 q) : FramedDiskBoundary M K :=
    Sum.elim (T_copy q).stage.toThickened.basisA (T_copy q).stage.toThickened.basisB x
  let G1_copy (q : Fin N) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 2 :=
    match x with | Sum.inl j => (T_copy q).childA j | Sum.inr j => (T_copy q).childB j
  let Idx3 := Σ (q : Fin N) (x : Idx1 q),
    Fin (G1_copy q x).stage.toThickened.genus ⊕ Fin (G1_copy q x).stage.toThickened.genus
  let e3 : Fin (Fintype.card Idx3) ≃ Idx3 := (Fintype.equivFin Idx3).symm
  let b3 (p : Idx3) : FramedDiskBoundary M K :=
    Sum.elim (G1_copy p.1 p.2.1).stage.toThickened.basisA (G1_copy p.1 p.2.1).stage.toThickened.basisB p.2.2
  let G3 (p : Idx3) : SmoothModelGrope4D (b3 p) 1 :=
    match p with
    | ⟨q, x, Sum.inl l⟩ => (G1_copy q x).childA l
    | ⟨q, x, Sum.inr l⟩ => (G1_copy q x).childB l
  have hG1_body_sub : ∀ q x, SmoothModelGrope4D.bodyCarrier (G1_copy q x) ⊆ (T_copy q).bodyCarrier := by
    intro q x; cases x with
    | inl j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB l)) j).trans
        subset_union_right
  have hS3_sub_G1body : ∀ p : Idx3,
      (G3 p).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G1_copy p.1 p.2.1) := by
    rintro ⟨q, x, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1_copy q x).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1_copy q x).childB r)) l).trans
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
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childB l)) y₁ := by
          cases y₁ <;> exact subset_union_left.trans subset_union_left
        have h2 : (G3 ⟨q₁, x₁, y₂⟩).stage.toThickened.thickening ⊆
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childB l)) y₂ := by
          cases y₂ <;> exact subset_union_left.trans subset_union_left
        exact ((G1_copy q₁ x₁).child_body_pw hy).mono h1 h2
      · have h1 : SmoothModelGrope4D.bodyCarrier (G1_copy q₁ x₁) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₁ := by
          cases x₁ <;> rfl
        have h2 : SmoothModelGrope4D.bodyCarrier (G1_copy q₁ x₂) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₂ := by
          cases x₂ <;> rfl
        exact ((T_copy q₁).child_body_pw hx).mono
          (h1 ▸ hS3_sub_G1body ⟨q₁, x₁, y₁⟩) (h2 ▸ hS3_sub_G1body ⟨q₁, x₂, y₂⟩)
    · exact (hTc_pw hq).mono (hS3_sub_Tcbody _) (hS3_sub_Tcbody _)
  have hC3_sub_Topen : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ T_minus.openCapsCarrier := by
    rintro ⟨q, x, l | l⟩ s r
    · refine Subset.trans ?_ (hTc_open q)
      have hsub1 : (if s then (((G1_copy q x).childA l).childB r).disc.framing
            else (((G1_copy q x).childA l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1_copy q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childA l).childA k).disc.framing '' _) r).trans
              subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childA k)) l).trans
              subset_union_left)
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childA l).childB k).disc.framing '' _) r).trans
              subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childA k)) l).trans
              subset_union_left)
      cases x with
      | inl j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left)
      | inr j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right)
    · refine Subset.trans ?_ (hTc_open q)
      have hsub1 : (if s then (((G1_copy q x).childB l).childB r).disc.framing
            else (((G1_copy q x).childB l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1_copy q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childB l).childA k).disc.framing '' _) r).trans
              subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childB k)) l).trans
              subset_union_right)
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childB l).childB k).disc.framing '' _) r).trans
              subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childB k)) l).trans
              subset_union_right)
      cases x with
      | inl j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left)
      | inr j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right)
  have hTopen_disj_Tbody : Disjoint T_minus.openCapsCarrier T_minus.bodyCarrier := by
    refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
    · exact T_minus.child_openCaps_disj_body (Sum.inl j)
    · exact T_minus.child_openCaps_disj_body (Sum.inr j)
  have hTopen_sub_caps : T_minus.openCapsCarrier ⊆ T_minus.capsCarrier := by
    refine union_subset_union (iUnion_mono fun j₁ => ?_) (iUnion_mono fun j₁ => ?_)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
    · refine union_subset_union (iUnion_mono fun j₂ => ?_) (iUnion_mono fun j₂ => ?_)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
      · exact union_subset_union (iUnion_mono fun r => image_subset_range _ _) (iUnion_mono fun r => image_subset_range _ _)
  -- Compact stage-1&2 skeleton of each `T_copy q`.
  let Z12_q (q : Fin N) : Set M :=
    (T_copy q).stage.toThickened.thickening ∪
      (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childA j).stage.toThickened.thickening) ∪
      (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childB j).stage.toThickened.thickening)
  have hZ12q_cpt : ∀ q, IsCompact (Z12_q q) := fun q =>
    ((T_copy q).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => ((T_copy q).childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j => ((T_copy q).childB j).stage.toThickened.isCompact_thickening)
  have hZ12q_sub_Tc : ∀ q, Z12_q q ⊆ (T_copy q).bodyCarrier := fun q =>
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hS3_inter_Z12q : ∀ p : Idx3,
      (G3 p).stage.toThickened.thickening ∩ Z12_q p.1 ⊆ Set.range (b3 p).map := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hz12⟩
    have hnotSt1 : z ∉ (T_copy q).stage.toThickened.thickening := by
      intro hzSt1
      have hmem : z ∈ SmoothModelGrope4D.bodyCarrier (G1_copy q x) ∩ (T_copy q).stage.toThickened.thickening :=
        ⟨hS3_sub_G1body ⟨q, x, y⟩ hz3, hzSt1⟩
      have hb1 : z ∈ Set.range (b1 q x).map := by
        cases x with
        | inl j => exact ((T_copy q).childA_inter_stage j).subset hmem
        | inr j => exact ((T_copy q).childB_inter_stage j).subset hmem
      have htor : z ∈ (G1_copy q x).stage.torusMap (Sum.elim id id y) '' modelPuncturedTorus4D := by
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, x, y⟩) ∩ (G1_copy q x).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, (G1_copy q x).stage.toThickened.bdry_subset hb1⟩
        have hb3 : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by
          cases y with
          | inl l => exact ((G1_copy q x).childA_inter_stage l).subset hmem2
          | inr l => exact ((G1_copy q x).childB_inter_stage l).subset hmem2
        cases y with
        | inl l => exact ((G1_copy q x).stage.basisA_subset_bdry l hb3).1
        | inr l => exact ((G1_copy q x).stage.basisB_subset_bdry l hb3).1
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1_copy q x).stage (Sum.elim id id y)) htor hb1
    rcases hz12 with (hSt1 | hA) | hB
    · exact (hnotSt1 hSt1).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have hdisj := (T_copy q).child_body_pw hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by
          cases x with
          | inl r => exact hS3_sub_G1body ⟨q, Sum.inl r, y⟩ hz3
          | inr r => exact hS3_sub_G1body ⟨q, Sum.inr r, y⟩ hz3
        exact Set.disjoint_left.mp hdisj h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inr r => exact absurd hxj (by simp)
      | inl r =>
        obtain rfl : r = j := Sum.inl.inj hxj
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, Sum.inl r, y⟩) ∩ (G1_copy q (Sum.inl r)).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, hj⟩
        cases y with
        | inl l => exact ((G1_copy q (Sum.inl r)).childA_inter_stage l).subset hmem2
        | inr l => exact ((G1_copy q (Sum.inl r)).childB_inter_stage l).subset hmem2
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have hdisj := (T_copy q).child_body_pw hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by
          cases x with
          | inl r => exact hS3_sub_G1body ⟨q, Sum.inl r, y⟩ hz3
          | inr r => exact hS3_sub_G1body ⟨q, Sum.inr r, y⟩ hz3
        exact Set.disjoint_left.mp hdisj h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inl r => exact absurd hxj (by simp)
      | inr r =>
        obtain rfl : r = j := Sum.inr.inj hxj
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, Sum.inr r, y⟩) ∩ (G1_copy q (Sum.inr r)).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, hj⟩
        cases y with
        | inl l => exact ((G1_copy q (Sum.inr r)).childA_inter_stage l).subset hmem2
        | inr l => exact ((G1_copy q (Sum.inr r)).childB_inter_stage l).subset hmem2
  let Z_all : Set M := Z_ext ∪ (⋃ q : Fin N, Z12_q q) ∪ (⋃ q : Fin N, Set.range (M_raw q).disc.framing)
  have hZall_cl : IsClosed Z_all :=
    (hZ_cl.union (isCompact_iUnion hZ12q_cpt).isClosed).union
      (isCompact_iUnion fun q : Fin N => isCompact_range (M_raw q).disc.framing.continuous).isClosed
  have hS3_UZ : ∀ p : Idx3, (G3 p).stage.toThickened.thickening \ Set.range (b3 p).map ⊆ U_open \ Z_all := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hznb⟩
    have hzT : z ∈ T_minus.bodyCarrier := hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ hz3)
    refine ⟨(hT_UZ (Or.inl hzT)).1, ?_⟩
    rintro ((hZ | hZ12) | hM)
    · exact (hT_UZ (Or.inl hzT)).2 hZ
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      by_cases hqq' : q = q'
      · subst hqq'; exact hznb (hS3_inter_Z12q ⟨q, x, y⟩ ⟨hz3, hq'⟩)
      · exact Set.disjoint_left.mp (hTc_pw hqq') (hS3_sub_Tcbody ⟨q, x, y⟩ hz3) (hZ12q_sub_Tc q' hq')
    · rcases mem_iUnion.mp hM with ⟨q', ⟨u, huEq⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q' ⟨u, hu, huEq⟩) (Or.inl hzT)
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbq' : z ∈ Set.range (b_q q').map := ⟨qu, ((M_raw q').disc.agrees_boundary qu).symm.trans huEq⟩
        have hSt1' : z ∈ Z12_q q' := Or.inl (Or.inl ((T_copy q').stage.toThickened.bdry_subset hbq'))
        by_cases hqq' : q = q'
        · subst hqq'; exact hznb (hS3_inter_Z12q ⟨q, x, y⟩ ⟨hz3, hSt1'⟩)
        · exact Set.disjoint_left.mp (hTc_pw hqq') (hS3_sub_Tcbody ⟨q, x, y⟩ hz3) (hZ12q_sub_Tc q' hSt1')
  have hC3_UZ : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_all := by
    intro p s r z hz
    have hzO := hC3_sub_Topen p s r hz
    refine ⟨(hT_UZ (Or.inr (hTopen_sub_caps hzO))).1, ?_⟩
    rintro ((hZ | hZ12) | hM)
    · exact (hT_UZ (Or.inr (hTopen_sub_caps hzO))).2 hZ
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hTopen_disj_Tbody hzO (hTc_body q' (hZ12q_sub_Tc q' hq'))
    · rcases mem_iUnion.mp hM with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hT_openCaps_disj_M hzO (hMraw_rng q' hq')
  -- Step 3: Sequentially contract ALL Stage-3 height-1 sub-gropes simultaneously!
  obtain ⟨Δ_fin, _, hΔ_UZ, hΔ_rng, _, hΔ_pw, hΔ_sign, hΔ_fin, hΔ_nt, _, _, _, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx3)
      (K := fun _ => K) (b := fun i => b3 (e3 i)) (S := fun i => (G3 (e3 i)).stage)
      (C_A := fun i r => (G3 (e3 i)).childA r) (C_B := fun i r => (G3 (e3 i)).childB r)
      (fun i₁ i₂ hne => hS3_pw (e3.injective.ne hne))
      (fun i r i' => hTopen_disj_Tbody.mono (hC3_sub_Topen (e3 i) false r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
      (fun i r i' => hTopen_disj_Tbody.mono (hC3_sub_Topen (e3 i) true r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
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
  -- Step 4: Reassemble `N` height-2 gropes `G2 q`!
  have hS1_sub_Z12q : ∀ q x, (G1_copy q x).stage.toThickened.thickening ⊆ Z12_q q := by
    intro q x; cases x with
    | inl j =>
      exact (subset_iUnion (fun k => ((T_copy q).childA k).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun k => ((T_copy q).childB k).stage.toThickened.thickening) j).trans
        subset_union_right
  have hbody1_eq : ∀ q x,
      (G1_copy q x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB l).map) =
        (G1_copy q x).stage.toThickened.thickening := fun q x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1_copy q x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1_copy q x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (q : Fin N) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 1 :=
    { stage := (G1_copy q x).stage
      childA := fun l => Δ_idx ⟨q, x, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨q, x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1_copy q x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1_copy q x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inl l⟩).disc.framing '' _)
            ((G1_copy q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12q q x hS⟩)))
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inr l⟩).disc.framing '' _)
            ((G1_copy q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12q q x hS⟩))) }
  have hG1'_body : ∀ q x, SmoothModelGrope4D.bodyCarrier (G1' q x) = (G1_copy q x).stage.toThickened.thickening :=
    fun q x => hbody1_eq q x
  have hG2_body_raw : ∀ q : Fin N,
      (T_copy q).stage.toThickened.thickening ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j))) ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j))) = Z12_q q := fun q => by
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
          rw [hG1'_body q (Sum.inl j₁), hG1'_body q (Sum.inl j₂)]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₂)))
          rw [hG1'_body q (Sum.inl j₁), hG1'_body q (Sum.inr j₂)]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j₂)))
          rw [hG1'_body q (Sum.inr j₁), hG1'_body q (Sum.inl j₂)]
          exact ((T_copy q).child_body_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j₂)))
          rw [hG1'_body q (Sum.inr j₁), hG1'_body q (Sum.inr j₂)]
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
  have hG2_body : ∀ q, (G2 q).bodyCarrier = Z12_q q := hG2_body_raw
  -- Map `Height2TopCap (G2 q) idx` directly to `Δ_idx` via an explicit injection `toIdx3`:
  let toIdx3 : (Σ q : Fin N, Height2TopCapIdx (G2 q)) → Idx3 := fun p =>
    match p with
    | ⟨q, ⟨Sum.inl j, y⟩⟩ => ⟨q, Sum.inl j, y⟩
    | ⟨q, ⟨Sum.inr j, y⟩⟩ => ⟨q, Sum.inr j, y⟩
  have htoIdx3_inj : Function.Injective toIdx3 := by
    rintro ⟨q₁, ⟨j₁ | j₁, y₁⟩⟩ ⟨q₂, ⟨j₂ | j₂, y₂⟩⟩ hEq <;> dsimp only [toIdx3] at hEq
    · have hq : q₁ = q₂ := congrArg Sigma.fst hEq; subst hq
      have h2 := eq_of_heq (Sigma.mk.inj hEq).2
      have hj : j₁ = j₂ := Sum.inl.inj (congrArg Sigma.fst h2); subst hj
      have hy := eq_of_heq (Sigma.mk.inj h2).2; subst hy; rfl
    · have hq : q₁ = q₂ := congrArg Sigma.fst hEq; subst hq
      have h2 := eq_of_heq (Sigma.mk.inj hEq).2
      exact absurd (congrArg Sigma.fst h2) (by simp)
    · have hq : q₁ = q₂ := congrArg Sigma.fst hEq; subst hq
      have h2 := eq_of_heq (Sigma.mk.inj hEq).2
      exact absurd (congrArg Sigma.fst h2) (by simp)
    · have hq : q₁ = q₂ := congrArg Sigma.fst hEq; subst hq
      have h2 := eq_of_heq (Sigma.mk.inj hEq).2
      have hj : j₁ = j₂ := Sum.inr.inj (congrArg Sigma.fst h2); subst hj
      have hy := eq_of_heq (Sigma.mk.inj h2).2; subst hy; rfl
  have hTop_eq_fr : ∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)),
      (Height2TopCap (G2 q) idx).disc.framing = (Δ_fin (e3.symm (toIdx3 ⟨q, idx⟩))).disc.framing := by
    rintro q ⟨j | j, l | l⟩ <;> exact hΔ_fr _
  have hTop_eq_core : ∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)),
      (Height2TopCap (G2 q) idx).disc.core = (Δ_fin (e3.symm (toIdx3 ⟨q, idx⟩))).disc.core := by
    rintro q ⟨j | j, l | l⟩ <;> exact hΔ_core _
  have hTop_eq_cm : ∀ (q : Fin N) (idx : Height2TopCapIdx (G2 q)),
      discCoreMap4D (Height2TopCap (G2 q) idx).disc = discCoreMap4D (Δ_fin (e3.symm (toIdx3 ⟨q, idx⟩))).disc := by
    rintro q ⟨j | j, l | l⟩ <;> exact hΔ_cm _
  have hG2_caps_sub_iUnion : ∀ q, (G2 q).capsCarrier ⊆
      ⋃ (x : Idx1 q) (y : Fin (G1_copy q x).stage.toThickened.genus ⊕ Fin (G1_copy q x).stage.toThickened.genus),
        Set.range (Δ_idx ⟨q, x, y⟩).disc.framing := by
    intro q z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩
        exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩
        exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩
        exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩
        exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
  have hΔ_bdy_in_Z12q : ∀ (p : Idx3), Set.range (b3 p).map ⊆ Z12_q p.1 := by
    rintro ⟨q, x, l | l⟩ z hz
    · exact hS1_sub_Z12q q x ((G1_copy q x).stage.toThickened.basisA_subset l hz)
    · exact hS1_sub_Z12q q x ((G1_copy q x).stage.toThickened.basisB_subset l hz)
  have hG2_sub_UZ : ∀ q, (G2 q).carrier ∪ Set.range (M_raw q).disc.framing ⊆ U_open \ Z_ext := by
    intro q z hz
    rcases hz with (hbody | hcaps) | hM
    · rw [hG2_body q] at hbody
      exact hT_UZ (Or.inl (hTc_body q (hZ12q_sub_Tc q hbody)))
    · rcases mem_iUnion₂.mp (hG2_caps_sub_iUnion q hcaps) with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rcases hΔ_rng _ hxy with hUZ | hb
      · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
        exact hT_UZ (Or.inl (hTc_body q (hZ12q_sub_Tc q (hΔ_bdy_in_Z12q ⟨q, x, y⟩ hb'))))
    · exact hM_UZ (hMraw_rng q hM)
  have hG2_caps_disj_other : ∀ {q₁ q₂ : Fin N}, q₁ ≠ q₂ →
      Disjoint (G2 q₁).capsCarrier ((G2 q₂).bodyCarrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [hG2_body q₂]
    refine Disjoint.mono_left (hG2_caps_sub_iUnion q₁) (disjoint_iUnion₂_left.mpr fun x y => ?_)
    rw [hΔ_fr, Set.disjoint_left]; intro z hz h2
    rcases hΔ_rng _ hz with hUZ | hb
    · rcases h2 with hZ2 | hM2
      · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q₂, hZ2⟩)))
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q₂, hM2⟩))
    · have hb' : z ∈ Set.range (b3 ⟨q₁, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
      have hZ1 : z ∈ Z12_q q₁ := hΔ_bdy_in_Z12q ⟨q₁, x, y⟩ hb'
      rcases h2 with hZ2 | hM2
      · exact Set.disjoint_left.mp (hTc_pw hne) (hZ12q_sub_Tc q₁ hZ1) (hZ12q_sub_Tc q₂ hZ2)
      · rcases hM2 with ⟨u, rfl⟩
        by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
            (Or.inl (hTc_body q₁ (hZ12q_sub_Tc q₁ hZ1)))
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
          have hSt2 : (M_raw q₂).disc.framing u ∈ (T_copy q₂).stage.toThickened.thickening :=
            (T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩
          exact Set.disjoint_left.mp (hTc_pw hne) (hZ12q_sub_Tc q₁ hZ1)
            ((subset_union_left.trans subset_union_left) hSt2)
  have hMraw_open_disj_G2 : ∀ q, Disjoint ((M_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G2 q).carrier := by
    intro q; refine Disjoint.union_right ?_ ?_
    · rw [hG2_body q]
      exact hM_open_disj_T.mono (hMraw_open q) (((hZ12q_sub_Tc q).trans (hTc_body q)).trans subset_union_left)
    · refine Disjoint.mono_right (hG2_caps_sub_iUnion q) (disjoint_iUnion₂_right.mpr fun x y => ?_)
      rw [hΔ_fr, Set.disjoint_left]; intro z hzM hzΔ
      rcases hΔ_rng _ hzΔ with hUZ | hb
      · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨q, image_subset_range _ _ hzM⟩))
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa [e3.apply_symm_apply] using hb
        exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q hzM)
          (Or.inl (hTc_body q (hZ12q_sub_Tc q (hΔ_bdy_in_Z12q ⟨q, x, y⟩ hb'))))
  have hG2_body_inter_M : ∀ q, (G2 q).bodyCarrier ∩ Set.range (M_raw q).disc.framing = Set.range (b_q q).map := by
    intro q; apply Subset.antisymm
    · rintro z ⟨hB, ⟨u, rfl⟩⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact (Set.disjoint_left.mp (hMraw_open_disj_G2 q) ⟨u, hu, rfl⟩ (Or.inl hB)).elim
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact ⟨qu, ((M_raw q).disc.agrees_boundary qu).symm⟩
    · rintro _ ⟨qu, rfl⟩
      exact ⟨hG2_body q ▸ Or.inl (Or.inl ((T_copy q).stage.toThickened.bdry_subset ⟨qu, rfl⟩)),
        ⟨qu.1, (M_raw q).disc.agrees_boundary qu⟩⟩
  have hG2_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint ((G2 q₁).carrier ∪ Set.range (M_raw q₁).disc.framing)
        ((G2 q₂).carrier ∪ Set.range (M_raw q₂).disc.framing) := by
    intro q₁ q₂ hne
    have hcaps_pw : Disjoint (G2 q₁).capsCarrier (G2 q₂).capsCarrier := by
      refine Disjoint.mono (hG2_caps_sub_iUnion q₁) (hG2_caps_sub_iUnion q₂)
        (disjoint_iUnion₂_left.mpr fun x₁ y₁ => disjoint_iUnion₂_right.mpr fun x₂ y₂ => ?_)
      rw [hΔ_fr, hΔ_fr]
      exact hΔ_pw (e3.symm.injective.ne (fun h => hne (congrArg Sigma.fst h)))
    have hB1_M2 : Disjoint (G2 q₁).bodyCarrier (Set.range (M_raw q₂).disc.framing) := by
      rw [hG2_body q₁, Set.disjoint_left]; rintro z hz1 ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₂ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₁ (hZ12q_sub_Tc q₁ hz1)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne) (hZ12q_sub_Tc q₁ hz1)
          ((subset_union_left.trans subset_union_left)
            ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₂).disc.agrees_boundary qu).symm⟩))
    have hB2_M1 : Disjoint (Set.range (M_raw q₁).disc.framing) (G2 q₂).bodyCarrier := by
      rw [hG2_body q₂, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hz2
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM_open_disj_T (hMraw_open q₁ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₂ (hZ12q_sub_Tc q₂ hz2)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne)
          ((subset_union_left.trans subset_union_left)
            ((T_copy q₁).stage.toThickened.bdry_subset ⟨qu, ((M_raw q₁).disc.agrees_boundary qu).symm⟩))
          (hZ12q_sub_Tc q₂ hz2)
    have hB_pw : Disjoint (G2 q₁).bodyCarrier (G2 q₂).bodyCarrier := by
      rw [hG2_body q₁, hG2_body q₂]
      exact (hTc_pw hne).mono (hZ12q_sub_Tc q₁) (hZ12q_sub_Tc q₂)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact Disjoint.union_right (Disjoint.union_right hB_pw ((hG2_caps_disj_other hne.symm).mono_right subset_union_left).symm) hB1_M2
    · exact Disjoint.union_right (Disjoint.union_right ((hG2_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
        ((hG2_caps_disj_other hne).mono_right subset_union_right)
    · exact Disjoint.union_right (Disjoint.union_right hB2_M1 ((hG2_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hMraw_pw hne)
  refine ⟨α, ρ, hα, hρ0, hρ32, G2, M_raw, hG2_sub_UZ,
    fun q => hG2_body q ▸ (hZ12q_sub_Tc q).trans (hTc_body q),
    fun q => ⟨hMraw_rng q, hMraw_inj q, fun _ => rfl, hMraw_open_disj_G2 q, hG2_body_inter_M q⟩,
    hG2_pw, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q₁, idx₁⟩ ⟨q₂, idx₂⟩ hne
    rw [hTop_eq_fr, hTop_eq_fr]
    exact hΔ_pw (e3.symm.injective.ne (htoIdx3_inj.ne hne))
  · intro q idx x y hxy hEq
    rw [hTop_eq_core] at hEq; rw [hTop_eq_cm]; exact hΔ_sign _ x y hxy hEq
  · intro q idx
    simpa only [hTop_eq_core] using hΔ_fin (e3.symm (toIdx3 ⟨q, idx⟩))
  · intro q idx x y z h1 h2 h3 hEq
    rw [hTop_eq_core] at hEq ⊢; exact hΔ_nt _ x y z h1 h2 h3 hEq

/-! ## Section 3 — Finite Height-2 Grope Family Balanced Contraction (`2 → 1 → 0_bal`) -/

set_option maxHeartbeats 2400000 in
/-- **Finite Height-2 Grope Family Balanced Contraction (`p1bStep3_height2_family_balanced_contract`)**:
Given ANY finite family of body-disjoint height-2 gropes `G : ∀ i : ι, SmoothModelGrope4D (b i) 2`
inside `U_open \ Z_ext` (whose top caps may intersect arbitrarily inside `U_open \ Z_ext`),
sequentially contracts all Stage-2 height-1 sub-gropes (`p1bStep3_symContract_seq_pushOff_4d`) to
get pairwise-disjoint height-1 gropes, separates them into pairwise-disjoint open neighborhoods
`W_pkg i ⊆ U_open \ Z_ext`, and applies `asymmetricContractSurfaceStageA_balanced` to each Stage-1
surface, returning **globally pairwise full-framing-disjoint, self-transverse, finite-DP,
triple-free, and BALANCED (`discSelfInterSignSum orient (Δ i).disc = 0`)** smooth caps
`Δ i : SmoothCap4D (b i)` matching `(G i).stage.baseMap` on an outer collar `{r_col i ≤ ‖p.1‖}`! -/
theorem p1bStep3_height2_family_balanced_contract
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Set M} {b : ι → FramedDiskBoundary M K}
    (G : ∀ i : ι, SmoothModelGrope4D (b i) 2)
    (hBody_pw : Pairwise fun i₁ i₂ : ι => Disjoint (G i₁).bodyCarrier (G i₂).bodyCarrier)
    (hCaps_disj_body : ∀ i₁ i₂ : ι, Disjoint (G i₁).openCapsCarrier (G i₂).bodyCarrier)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hG_UZ : ∀ i : ι, (G i).carrier \ Set.range (b i).map ⊆ U_open \ Z_ext) :
    ∃ (Δ : ∀ i : ι, SmoothCap4D (b i)) (r_col : ι → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ →
        (Δ i).disc.framing p = (G i).stage.baseMap (handleToEuc4 p)) ∧
      (∀ i, (Δ i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_ext) ∧
      (∀ i, Set.range (Δ i).disc.framing ⊆ (U_open \ Z_ext) ∪ Set.range (b i).map) ∧
      Pairwise (fun i₁ i₂ : ι =>
        Disjoint (Set.range (Δ i₁).disc.framing) (Set.range (Δ i₂).disc.framing)) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (Δ i).disc.core x = (Δ i).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ i).disc) (discCoreMap4D (Δ i).disc) x.1 y.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ i).disc.core p.1 = (Δ i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ i).disc.core x = (Δ i).disc.core y → (Δ i).disc.core x ≠ (Δ i).disc.core z) ∧
      (∀ i, discSelfInterSignSum orient (Δ i).disc = 0) := by
  classical
  -- Step 1: Index all Stage-2 height-1 sub-gropes across all `i : ι`.
  let Idx2 := Σ i : ι, Fin (G i).stage.toThickened.genus ⊕ Fin (G i).stage.toThickened.genus
  let e2 : Fin (Fintype.card Idx2) ≃ Idx2 := (Fintype.equivFin Idx2).symm
  let b2 (p : Idx2) : FramedDiskBoundary M K :=
    Sum.elim (G p.1).stage.toThickened.basisA (G p.1).stage.toThickened.basisB p.2
  let G2 (p : Idx2) : SmoothModelGrope4D (b2 p) 1 :=
    match p with | ⟨i, Sum.inl l⟩ => (G i).childA l | ⟨i, Sum.inr l⟩ => (G i).childB l
  have hS2_sub_Gbody : ∀ p : Idx2, (G2 p).stage.toThickened.thickening ⊆ (G p.1).bodyCarrier := by
    rintro ⟨i, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G i).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G i).childB r)) l).trans
          subset_union_right)
  have hS2_pw : Pairwise fun p₁ p₂ : Idx2 =>
      Disjoint (G2 p₁).stage.toThickened.thickening (G2 p₂).stage.toThickened.thickening := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hx : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
      have h1 : (G2 ⟨i₁, x₁⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁).childB l)) x₁ := by
        cases x₁ <;> exact subset_union_left.trans subset_union_left
      have h2 : (G2 ⟨i₁, x₂⟩).stage.toThickened.thickening ⊆
          Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁).childA l))
            (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁).childB l)) x₂ := by
        cases x₂ <;> exact subset_union_left.trans subset_union_left
      exact ((G i₁).child_body_pw hx).mono h1 h2
    · exact (hBody_pw hi).mono (hS2_sub_Gbody _) (hS2_sub_Gbody _)
  have hC2_sub_Gopen : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ (G p.1).openCapsCarrier := by
    rintro ⟨i, l | l⟩ s r
    · cases s
      · exact ((subset_iUnion (fun k => (((G i).childA l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G i).childA k)) l).trans subset_union_left)
      · exact ((subset_iUnion (fun k => (((G i).childA l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G i).childA k)) l).trans subset_union_left)
    · cases s
      · exact ((subset_iUnion (fun k => (((G i).childB l).childA k).disc.framing '' _) r).trans subset_union_left).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G i).childB k)) l).trans subset_union_right)
      · exact ((subset_iUnion (fun k => (((G i).childB l).childB k).disc.framing '' _) r).trans subset_union_right).trans
          ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G i).childB k)) l).trans subset_union_right)
  have hGopen_sub_caps : ∀ i : ι, (G i).openCapsCarrier ⊆ (G i).capsCarrier := fun i =>
    union_subset_union
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
  let Z_all : Set M := Z_ext ∪ ⋃ i : ι, (G i).stage.toThickened.thickening
  have hZall_cl : IsClosed Z_all :=
    hZ_cl.union (isCompact_iUnion fun i : ι => (G i).stage.toThickened.isCompact_thickening).isClosed
  have hS2_UZ : ∀ p : Idx2, (G2 p).stage.toThickened.thickening \ Set.range (b2 p).map ⊆ U_open \ Z_all := by
    rintro ⟨i, x⟩ z ⟨hz2, hznb⟩
    have hnotSt1 : z ∉ (G i).stage.toThickened.thickening := by
      intro hSt1
      have hmem : z ∈ SmoothModelGrope4D.bodyCarrier (G2 ⟨i, x⟩) ∩ (G i).stage.toThickened.thickening :=
        ⟨(subset_union_left.trans subset_union_left) hz2, hSt1⟩
      cases x with
      | inl l => exact hznb (((G i).childA_inter_stage l).subset hmem)
      | inr l => exact hznb (((G i).childB_inter_stage l).subset hmem)
    have hnotBdy : z ∉ Set.range (b i).map := fun hb => hnotSt1 ((G i).stage.toThickened.bdry_subset hb)
    have hUZ := hG_UZ i ⟨Or.inl (hS2_sub_Gbody ⟨i, x⟩ hz2), hnotBdy⟩
    refine ⟨hUZ.1, ?_⟩
    rintro (hZ | hSt)
    · exact hUZ.2 hZ
    · rcases mem_iUnion.mp hSt with ⟨i', hi'⟩
      by_cases hii' : i = i'
      · subst hii'; exact hnotSt1 hi'
      · exact Set.disjoint_left.mp (hBody_pw hii') (hS2_sub_Gbody ⟨i, x⟩ hz2)
          ((subset_union_left.trans subset_union_left) hi')
  have hC2_UZ : ∀ (p : Idx2) (s : Bool) (r : Fin (G2 p).stage.toThickened.genus),
      (if s then ((G2 p).childB r).disc.framing else ((G2 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_all := by
    intro p s r z hz
    have hzO := hC2_sub_Gopen p s r hz
    have hnotBdy : z ∉ Set.range (b p.1).map := fun hb =>
      Set.disjoint_left.mp (hCaps_disj_body p.1 p.1) hzO
        ((subset_union_left.trans subset_union_left) ((G p.1).stage.toThickened.bdry_subset hb))
    have hUZ := hG_UZ p.1 ⟨Or.inr (hGopen_sub_caps p.1 hzO), hnotBdy⟩
    refine ⟨hUZ.1, ?_⟩
    rintro (hZ | hSt)
    · exact hUZ.2 hZ
    · rcases mem_iUnion.mp hSt with ⟨i', hi'⟩
      exact Set.disjoint_left.mp (hCaps_disj_body p.1 i') hzO
        ((subset_union_left.trans subset_union_left) hi')
  -- Step 2: Sequentially contract all Stage-2 height-1 sub-gropes across all `i : ι`!
  obtain ⟨Δ2_fin, _, hΔ2_UZ, hΔ2_rng, _, hΔ2_pw, hΔ2_sign, hΔ2_fin, hΔ2_nt, _, _, _, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx2)
      (K := fun _ => K) (b := fun q => b2 (e2 q)) (S := fun q => (G2 (e2 q)).stage)
      (C_A := fun q r => (G2 (e2 q)).childA r) (C_B := fun q r => (G2 (e2 q)).childB r)
      (fun q₁ q₂ hne => hS2_pw (e2.injective.ne hne))
      (fun q r q' => (hCaps_disj_body (e2 q).1 (e2 q').1).mono (hC2_sub_Gopen (e2 q) false r) (hS2_sub_Gbody (e2 q')))
      (fun q r q' => (hCaps_disj_body (e2 q).1 (e2 q').1).mono (hC2_sub_Gopen (e2 q) true r) (hS2_sub_Gbody (e2 q')))
      U_open hU_open (fun _ => hU_K) Z_all hZall_cl
      (fun q => hS2_UZ (e2 q)) (fun q r => hC2_UZ (e2 q) false r) (fun q r => hC2_UZ (e2 q) true r)
      (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let Δ2_idx (p : Idx2) : SmoothCap4D (b2 p) := (e2.apply_symm_apply p) ▸ Δ2_fin (e2.symm p)
  have hΔ2_fr : ∀ p : Idx2, (Δ2_idx p).disc.framing = (Δ2_fin (e2.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ2_fin (e2.symm p))
  have hΔ2_core : ∀ p : Idx2, (Δ2_idx p).disc.core = (Δ2_fin (e2.symm p)).disc.core := fun p =>
    ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hΔ2_fr p)
  have hΔ2_cm : ∀ p : Idx2, discCoreMap4D (Δ2_idx p).disc = discCoreMap4D (Δ2_fin (e2.symm p)).disc := fun p =>
    p1bStep3_cap_transport_coreMap (K_D := fun _ : Idx2 => K) (b_D := b2) (e2.apply_symm_apply p) (Δ2_fin (e2.symm p))
  -- Step 3: Separate compact height-1 packages `K_pkg i` into pairwise-disjoint open rooms `W_pkg i`.
  let K_pkg (i : ι) : Set M :=
    (G i).stage.toThickened.thickening ∪
      (⋃ l : Fin (G i).stage.toThickened.genus, Set.range (Δ2_idx ⟨i, Sum.inl l⟩).disc.framing)
  have hKpkg_cpt : ∀ i : ι, IsCompact (K_pkg i) := fun i =>
    (G i).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun l => isCompact_range (Δ2_idx ⟨i, Sum.inl l⟩).disc.framing.continuous)
  have hKpkg_pw : Pairwise fun i₁ i₂ : ι => Disjoint (K_pkg i₁) (K_pkg i₂) := by
    intro i₁ i₂ hne
    have hSt_pw : Disjoint (G i₁).stage.toThickened.thickening (G i₂).stage.toThickened.thickening :=
      (hBody_pw hne).mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
    have hC_St : ∀ {a c : ι}, a ≠ c →
        Disjoint (⋃ l : Fin (G a).stage.toThickened.genus, Set.range (Δ2_idx ⟨a, Sum.inl l⟩).disc.framing)
          (G c).stage.toThickened.thickening := fun {a c} hac =>
      disjoint_iUnion_left.mpr fun l => by
        rw [hΔ2_fr, Set.disjoint_left]; intro z hz hSc
        rcases hΔ2_rng _ hz with hUZ | hb
        · exact hUZ.2 (Or.inr (mem_iUnion.mpr ⟨c, hSc⟩))
        · have hb' : z ∈ Set.range ((G a).stage.toThickened.basisA l).map := by simpa [b2, e2.apply_symm_apply] using hb
          exact Set.disjoint_left.mp (hBody_pw hac)
            ((subset_union_left.trans subset_union_left) ((G a).stage.toThickened.basisA_subset l hb'))
            ((subset_union_left.trans subset_union_left) hSc)
    have hC_pw : Disjoint (⋃ l : Fin (G i₁).stage.toThickened.genus, Set.range (Δ2_idx ⟨i₁, Sum.inl l⟩).disc.framing)
        (⋃ l : Fin (G i₂).stage.toThickened.genus, Set.range (Δ2_idx ⟨i₂, Sum.inl l⟩).disc.framing) :=
      disjoint_iUnion_left.mpr fun l₁ => disjoint_iUnion_right.mpr fun l₂ => by
        rw [hΔ2_fr, hΔ2_fr]
        exact hΔ2_pw (e2.symm.injective.ne (fun h => hne (congrArg Sigma.fst h)))
    exact Disjoint.union_left (Disjoint.union_right hSt_pw (hC_St hne.symm).symm)
      (Disjoint.union_right (hC_St hne) hC_pw)
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨W_fin, hWfin_open, hKpkg_Wfin, _, hWfin_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact (fun a : Fin (Fintype.card ι) => K_pkg (eι a))
      Set.univ isOpen_univ (fun a => hKpkg_cpt (eι a)) (fun _ => subset_univ _)
      (fun a₁ a₂ hne => hKpkg_pw (eι.injective.ne hne))
  let W_pkg (i : ι) : Set M := W_fin (eι.symm i)
  have hWpkg_open : ∀ i, IsOpen (W_pkg i) := fun i => hWfin_open (eι.symm i)
  have hKpkg_W : ∀ i, K_pkg i ⊆ W_pkg i := fun i => by
    simpa only [W_pkg, eι.apply_symm_apply] using hKpkg_Wfin (eι.symm i)
  have hWpkg_pw : Pairwise fun i₁ i₂ : ι => Disjoint (W_pkg i₁) (W_pkg i₂) :=
    fun _ _ hne => hWfin_pw (eι.symm.injective.ne hne)
  -- Step 4: For each `i : ι`, asymmetrically contract `(G i).stage` along `Δ2_idx ⟨i, Sum.inl ·⟩` inside `V_i`!
  have hex : ∀ i : ι,
      ∃ (Δ : SmoothCap4D (b i)) (rc : ℝ),
        rc < 1 ∧
        (∀ p : StandardHandle, rc ≤ ‖(p.1 : Euc2)‖ → Δ.disc.framing p = (G i).stage.baseMap (handleToEuc4 p)) ∧
        Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_ext ∧
        Set.range Δ.disc.framing ⊆ W_pkg i ∧
        (∀ x y : ClosedD2, x ≠ y → Δ.disc.core x = Δ.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ.disc.core p.1 = Δ.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          Δ.disc.core x = Δ.disc.core y → Δ.disc.core x ≠ Δ.disc.core z) ∧
        discSelfInterSignSum orient Δ.disc = 0 := by
    intro i
    let V_i : Set M := W_pkg i ∩ (U_open \ Z_ext)
    have hVi_open : IsOpen V_i := (hWpkg_open i).inter (hU_open.sdiff hZ_cl)
    have hVi_tor : ∀ l : Fin (G i).stage.toThickened.genus,
        (G i).stage.torusMap l '' modelPuncturedTorus4D ⊆ V_i := fun l z hz => by
      have hSt : z ∈ (G i).stage.toThickened.thickening := by
        rw [(G i).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hz⟩)
      have hnb : z ∉ Set.range (b i).map := Set.disjoint_left.mp (torusMap_disjoint_bdy (G i).stage l) hz
      exact ⟨hKpkg_W i (Or.inl hSt), hG_UZ i ⟨Or.inl ((subset_union_left.trans subset_union_left) hSt), hnb⟩⟩
    obtain ⟨Δ, rc, hrc_lt, hΔ_col, hΔ_rng, hΔ_open, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
      asymmetricContractSurfaceStageA_balanced orient (G i).stage (fun l => Δ2_idx ⟨i, Sum.inl l⟩)
        (fun l => by
          rw [hΔ2_fr]
          exact Set.disjoint_left.mpr fun _ hz hSt => (hΔ2_UZ _ hz).2 (Or.inr (mem_iUnion.mpr ⟨i, hSt⟩)))
        (fun l₁ l₂ hne => by
          change Disjoint (Set.range (Δ2_idx ⟨i, Sum.inl l₁⟩).disc.framing) (Set.range (Δ2_idx ⟨i, Sum.inl l₂⟩).disc.framing)
          rw [hΔ2_fr, hΔ2_fr]
          exact hΔ2_pw (e2.symm.injective.ne (fun h => hne (by cases h; rfl))))
        (fun l x y hxy hEq => by
          change (Δ2_idx ⟨i, Sum.inl l⟩).disc.core x = (Δ2_idx ⟨i, Sum.inl l⟩).disc.core y at hEq
          rw [hΔ2_core] at hEq
          change manifoldTransverseSign4D orient (discCoreMap4D (Δ2_idx ⟨i, Sum.inl l⟩).disc)
            (discCoreMap4D (Δ2_idx ⟨i, Sum.inl l⟩).disc) x.1 y.1 ≠ 0
          rw [hΔ2_cm]; exact hΔ2_sign _ x y hxy hEq)
        (fun l => by
          change {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (Δ2_idx ⟨i, Sum.inl l⟩).disc.core p.1 = (Δ2_idx ⟨i, Sum.inl l⟩).disc.core p.2}.Finite
          rw [hΔ2_core]; exact hΔ2_fin _)
        (fun l x y z h1 h2 h3 hEq => by
          change (Δ2_idx ⟨i, Sum.inl l⟩).disc.core x = (Δ2_idx ⟨i, Sum.inl l⟩).disc.core y at hEq
          rw [hΔ2_core] at hEq
          change (Δ2_idx ⟨i, Sum.inl l⟩).disc.core x ≠ (Δ2_idx ⟨i, Sum.inl l⟩).disc.core z
          rw [hΔ2_core]; exact hΔ2_nt _ x y z h1 h2 h3 hEq)
        V_i hVi_open hVi_tor (hU_K.mono_left (inter_subset_right.trans sdiff_subset))
    refine ⟨Δ, rc, hrc_lt, hΔ_col, ?_, ?_, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩
    · refine hΔ_open.trans (union_subset (union_subset ?_ ?_) inter_subset_right)
      · rintro z ⟨hSt, hnb⟩
        exact hG_UZ i ⟨Or.inl ((subset_union_left.trans subset_union_left) hSt), hnb⟩
      · refine iUnion_subset fun l => ?_
        rw [hΔ2_fr]
        exact (hΔ2_UZ _).trans (fun z hz => ⟨hz.1, fun hZ => hz.2 (Or.inl hZ)⟩)
    · exact hΔ_rng.trans (union_subset (union_subset
        (subset_union_left.trans (hKpkg_W i))
        (iUnion_subset fun l => (subset_iUnion (fun r => Set.range (Δ2_idx ⟨i, Sum.inl r⟩).disc.framing) l).trans
          (subset_union_right.trans (hKpkg_W i)))) inter_subset_left)
  choose Δ r_col hrcol hΔ_col hΔ_open hΔ_W hΔ_sign hΔ_fin hΔ_nt hΔ_bal using hex
  refine ⟨Δ, r_col, hrcol, hΔ_col, hΔ_open, fun i z hz => ?_,
    fun i₁ i₂ hne => (hWpkg_pw hne).mono (hΔ_W i₁) (hΔ_W i₂), hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩
  rcases hz with ⟨p, rfl⟩
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Or.inl (hΔ_open i ⟨p, hp, rfl⟩)
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Or.inr ⟨q, ((Δ i).disc.agrees_boundary q).symm⟩

end Close3A_01

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_lemma18_2_split_height2
#print axioms Poincare4DModern.Core.p1bStep3_height2_family_balanced_contract
