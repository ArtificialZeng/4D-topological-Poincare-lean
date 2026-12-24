import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.BingWhitehead
import Submission.P4D.Poincare4DModern.Core.StandardHandleDesign
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations
import Submission.P4D.Poincare4DModern.DiffTop.SurfaceImmersions4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Concrete 4D Kirby Calculus: Slice-Disc Carving, Bing/Whitehead Tubes & `k`-Storey Tower Models
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapter 13, Sections 13.1–13.6, Theorem 13.2)

This module formalizes the concrete 4-dimensional Kirby-calculus geometry inside the standard
2-handle `StandardHandleH = D² × D²`:

1. **Part 1 — Fundamental 4D Slice-Disc Carving & Embedded Radial Collar Tubes**:
   - `solidTorusToHandle : SolidTorus → StandardHandleH` (`isEmbedding_solidTorusToHandle`,
     `solidTorusToHandle_int_disjoint_attachingBdry`).
   - **`carve_standard_slice_disc_homeo_S1xD3`**: explicit homeomorphism
     `{p : StandardHandleH | ρ ≤ ‖(p.1 : Euc 2)‖} ≃ₜ S¹ × ([ρ, 1] × D²)` witnessing that carving
     an open thickened slice disc `B̊_ρ² × D²` from `D² × D²` yields literally a 4D 1-handle
     `S¹ × D³`!
   - `collarTube e ρ₁ ρ₂ : Set StandardHandleH` for ANY `SolidTorusEmb` `e` and `0 < ρ₁ ≤ ρ₂ ≤ 1`:
     proves `collarTube_isCompact`, `collarTube_disjoint_attachingBdry`,
     **`collarTube_homeo_prod : collarTube e ρ₁ ρ₂ ≃ₜ (SolidTorus × Set.Icc ρ₁ ρ₂)`**,
     `collarTube_disjoint_of_emb_disjoint`, and `collarTube_mono_comp`.

2. **Part 2 — Explicit 4D Bing-Double Slice Tubes, Ramified Copies & Complement Surfaces**:
   - `bingSliceL ρ₁ ρ₂` & `bingSliceR ρ₁ ρ₂` built directly from `BingWhitehead.bingL` and `bingR`:
     proves **`disjoint_bingSliceL_bingSliceR`**, `disjoint_bingSlices_attachingBdry`, exact
     vertical boundary traces `bingSliceL_verticalTrace` / `bingSliceR_verticalTrace`,
     `coreDiscH_disjoint_bingSlices`, and `cliffordSummand_subset_bingComplement` (an explicit
     embedded 2-torus `CliffordTorus (1/4) ≃ₜ S¹ × S¹` inside the complement!).
   - `ramifiedBingSliceL`, `ramifiedBingSliceR`: `nL + nR` pairwise disjoint embedded 4D slice
     tubes via `BingWhitehead.parallelCopy`.

3. **Part 3 — Explicit 4D Whitehead-Double Slice Tube & Kink Immersion in the Complement**:
   - `whiteheadSlice ρ₁ ρ₂` built directly from `BingWhitehead.whiteheadEmb`:
     proves `disjoint_whiteheadSlice_attachingBdry`, `whiteheadSlice_verticalTrace`, and
     `scaledKink_subset_whiteheadComplement` (embedding a scaled `SurfaceImmersions4D.kinkMap s` —
     a smooth immersed 2-disc with one transverse self-intersection `det ≠ 0` — strictly inside
     `StandardHandleH \ whiteheadSlice (1 / 2) 1`!).

4. **Part 4 — Inductive Mixed Ramified `k`-Storey Kirby Tower Model (`kirbyTowerBody spec k`)**:
   - For ANY `spec : Decomposition.RamifiedBWSpec`, defines `kirbyTowerBody spec k` as the
     complement in `StandardHandleH` of the stage-`k` radial collar tubes pushed down to depth
     `1 - (1/3) * (1/2)^k`.
   - Proves `attachingBoundaryH_subset_kirbyTowerBody`, `coreBall_subset_kirbyTowerBody`,
     `kirbyTowerBody_mono`, `kirbyTowerBody_verticalTrace_eq`,
     `kirbyTowerOpen_eq_compl_verticalLimit`, and **`kirbyTower4D_boundary_shrinks_of_stageHeight`**
     (via `BingWhitehead.mixedRamifiedBW_scholium_8_13` + `not_summable_skyscraperStageHeight`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.Decomposition

/-! ## Part 1 — Standard 4D Slice-Disc Carving & Embedded Radial Collar Tubes -/

section SliceDiscCarvingAndCollarTubes

/-- Canonical inclusion of the vertical boundary solid torus `SolidTorus = D² × S¹` into
`StandardHandleH = D² × D²`. -/
def solidTorusToHandle (p : SolidTorus) : ClosedUnitBall 2 × ClosedUnitBall 2 :=
  (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩)

lemma continuous_solidTorusToHandle : Continuous solidTorusToHandle :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

lemma injective_solidTorusToHandle : Function.Injective solidTorusToHandle := by
  intro p₁ p₂ h
  have h1 : p₁.1 = p₂.1 := congrArg (Prod.fst : ClosedUnitBall 2 × ClosedUnitBall 2 → ClosedUnitBall 2) h
  have h2 : p₁.2 = p₂.2 := Subtype.ext (congrArg (fun q : ClosedUnitBall 2 × ClosedUnitBall 2 => (q.2 : Euc 2)) h)
  exact Prod.ext h1 h2

lemma isEmbedding_solidTorusToHandle : Topology.IsEmbedding solidTorusToHandle :=
  (continuous_solidTorusToHandle.isClosedEmbedding injective_solidTorusToHandle).isEmbedding

lemma solidTorusToHandle_int_disjoint_attachingBdry :
    Disjoint (solidTorusToHandle '' intSolidTorus) (Subtype.val '' (Set.univ : Set attachingBoundaryH)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, -, hq⟩
  have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_intSolidTorus_iff.mp hp
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := q.2
  have heq : (p.1 : Euc 2) = (q.1.1 : Euc 2) := by
    have := congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => (x.1 : Euc 2)) hq
    exact this.symm
  linarith [heq ▸ h2]

/-- **Fundamental 4D Slice-Disc Carving Identity (BKKPR §13.1)**:
For any radius `ρ ∈ (0, 1)`, carving the open thickened slice disc `B̊_ρ² × D²` out of the
standard 2-handle `D² × D²` yields literally the 4D 1-handle `S¹ × ([ρ, 1] × D²) ≃ₜ S¹ × D³`! -/
def carve_standard_slice_disc_homeo_S1xD3 {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    {p : ClosedUnitBall 2 × ClosedUnitBall 2 | ρ ≤ ‖(p.1 : Euc 2)‖} ≃ₜ
      (Metric.sphere (0 : Euc 2) 1 × (Set.Icc ρ 1 × ClosedUnitBall 2)) where
  toFun p :=
    have hpos : 0 < ‖(p.1.1 : Euc 2)‖ := lt_of_lt_of_le hρ0 p.2
    have hle1 : ‖(p.1.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.1.2
    (⟨(‖(p.1.1 : Euc 2)‖)⁻¹ • (p.1.1 : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
          inv_mul_cancel₀ hpos.ne']⟩,
     (⟨‖(p.1.1 : Euc 2)‖, p.2, hle1⟩, p.1.2))
  invFun q :=
    have hr0 : 0 < (q.2.1 : ℝ) := lt_of_lt_of_le hρ0 q.2.1.2.1
    have hnorm : ‖(q.2.1 : ℝ) • (q.1 : Euc 2)‖ = (q.2.1 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    ⟨(⟨(q.2.1 : ℝ) • (q.1 : Euc 2), by rw [mem_closedBall_zero_iff, hnorm]; exact q.2.1.2.2⟩, q.2.2),
      by change ρ ≤ ‖(q.2.1 : ℝ) • (q.1 : Euc 2)‖; rw [hnorm]; exact q.2.1.2.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hpos : 0 < ‖(p.1.1 : Euc 2)‖ := lt_of_lt_of_le hρ0 p.2
      change ‖(p.1.1 : Euc 2)‖ • ((‖(p.1.1 : Euc 2)‖)⁻¹ • (p.1.1 : Euc 2)) = (p.1.1 : Euc 2)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · rfl
  right_inv q := by
    have hr0 : 0 < (q.2.1 : ℝ) := lt_of_lt_of_le hρ0 q.2.1.2.1
    have hnorm : ‖(q.2.1 : ℝ) • (q.1 : Euc 2)‖ = (q.2.1 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change (‖(q.2.1 : ℝ) • (q.1 : Euc 2)‖)⁻¹ • ((q.2.1 : ℝ) • (q.1 : Euc 2)) = (q.1 : Euc 2)
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    · apply Prod.ext
      · apply Subtype.ext
        exact hnorm
      · rfl
  continuous_toFun := by
    have h1 : Continuous (fun p : {p : ClosedUnitBall 2 × ClosedUnitBall 2 | ρ ≤ ‖(p.1 : Euc 2)‖} =>
        (p.1.1 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hne : ∀ p : {p : ClosedUnitBall 2 × ClosedUnitBall 2 | ρ ≤ ‖(p.1 : Euc 2)‖},
        ‖(p.1.1 : Euc 2)‖ ≠ 0 := fun p => (lt_of_lt_of_le hρ0 p.2).ne'
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact ((h1.norm.inv₀ hne).smul h1).subtype_mk _
    · exact h1.norm.subtype_mk _
    · exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    have hr : Continuous (fun q : Metric.sphere (0 : Euc 2) 1 × (Set.Icc ρ 1 × ClosedUnitBall 2) =>
        (q.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hs : Continuous (fun q : Metric.sphere (0 : Euc 2) 1 × (Set.Icc ρ 1 × ClosedUnitBall 2) =>
        (q.1 : Euc 2)) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk ?_ _
    exact ((hr.smul hs).subtype_mk _).prodMk (continuous_snd.comp continuous_snd)

/-- Radial push-in map sending `(p, r) ∈ SolidTorus × [ρ₁, ρ₂]` into `StandardHandleH = D² × D²`
via `(p.1, r • p.2)`. -/
def radialCollarMap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : ρ₂ ≤ 1)
    (q : SolidTorus × Set.Icc ρ₁ ρ₂) : ClosedUnitBall 2 × ClosedUnitBall 2 :=
  (q.1.1, ⟨(q.2 : ℝ) • q.1.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hρ₁.trans q.2.2.1), mem_sphere_zero_iff_norm.mp q.1.2.2, mul_one]
    exact q.2.2.2.trans hρ₂⟩)

lemma norm_snd_radialCollarMap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : ρ₂ ≤ 1)
    (q : SolidTorus × Set.Icc ρ₁ ρ₂) :
    ‖((radialCollarMap hρ₁ hρ₂ q).2 : Euc 2)‖ = (q.2 : ℝ) := by
  change ‖(q.2 : ℝ) • q.1.2.1‖ = (q.2 : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ₁.trans q.2.2.1),
    mem_sphere_zero_iff_norm.mp q.1.2.2, mul_one]

lemma continuous_radialCollarMap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Continuous (radialCollarMap hρ₁ hρ₂) := by
  refine (continuous_fst.comp continuous_fst).prodMk ?_
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))

lemma injective_radialCollarMap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Function.Injective (radialCollarMap hρ₁.le hρ₂) := by
  intro q₁ q₂ h
  have hf1 : q₁.1.1 = q₂.1.1 :=
    congrArg (Prod.fst : ClosedUnitBall 2 × ClosedUnitBall 2 → ClosedUnitBall 2) h
  have hr : (q₁.2 : ℝ) = (q₂.2 : ℝ) := by
    have hn := congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => ‖(x.2 : Euc 2)‖) h
    simpa [norm_snd_radialCollarMap hρ₁.le hρ₂] using hn
  have hrpos : 0 < (q₁.2 : ℝ) := lt_of_lt_of_le hρ₁ q₁.2.2.1
  have hv : (q₁.2 : ℝ) • q₁.1.2.1 = (q₂.2 : ℝ) • q₂.1.2.1 :=
    congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => (x.2 : Euc 2)) h
  rw [← hr] at hv
  have hs : q₁.1.2.1 = q₂.1.2.1 := smul_right_injective (Euc 2) hrpos.ne' hv
  exact Prod.ext (Prod.ext hf1 (Subtype.ext hs)) (Subtype.ext hr)

/-- Radial 4D slice/collar tube inside `StandardHandleH = D² × D²` associated with ANY
`SolidTorusEmb` `e` and radial interval `[ρ₁, ρ₂] ⊆ (0, 1]`. -/
def collarTube (e : SolidTorusEmb) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  Set.range (fun q : SolidTorus × Set.Icc ρ₁ ρ₂ => radialCollarMap hρ₁.le hρ₂ (e.toFun q.1, q.2))

lemma collarTube_isCompact (e : SolidTorusEmb) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    IsCompact (collarTube e hρ₁ hρ₂) := by
  unfold collarTube
  have hcont : Continuous (fun q : SolidTorus × Set.Icc ρ₁ ρ₂ =>
      radialCollarMap hρ₁.le hρ₂ (e.toFun q.1, q.2)) :=
    (continuous_radialCollarMap hρ₁.le hρ₂).comp
      ((e.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  exact isCompact_range hcont

/-- Every `collarTube e hρ₁ hρ₂` is canonically homeomorphic to `SolidTorus × [ρ₁, ρ₂]`! -/
def collarTube_homeo_prod (e : SolidTorusEmb) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    (SolidTorus × Set.Icc ρ₁ ρ₂) ≃ₜ collarTube e hρ₁ hρ₂ := by
  let f : SolidTorus × Set.Icc ρ₁ ρ₂ → ClosedUnitBall 2 × ClosedUnitBall 2 :=
    fun q => radialCollarMap hρ₁.le hρ₂ (e.toFun q.1, q.2)
  have hf_cont : Continuous f :=
    (continuous_radialCollarMap hρ₁.le hρ₂).comp
      ((e.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have hpair := injective_radialCollarMap hρ₁ hρ₂ h
    exact Prod.ext (e.injective (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2
  let g : SolidTorus × Set.Icc ρ₁ ρ₂ → collarTube e hρ₁ hρ₂ := fun q => ⟨f q, ⟨q, rfl⟩⟩
  have hg_emb : Topology.IsEmbedding g := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  exact hg_emb.toHomeomorphOfSurjective (fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩)

lemma collarTube_norm_snd_ge (e : SolidTorusEmb) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1)
    {x : ClosedUnitBall 2 × ClosedUnitBall 2} (hx : x ∈ collarTube e hρ₁ hρ₂) :
    ρ₁ ≤ ‖(x.2 : Euc 2)‖ := by
  rcases hx with ⟨q, rfl⟩
  rw [norm_snd_radialCollarMap hρ₁.le hρ₂]
  exact q.2.2.1

lemma collarTube_disjoint_attachingBdry (e : SolidTorusEmb)
    (he_int : Set.range e.toFun ⊆ intSolidTorus)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint (collarTube e hρ₁ hρ₂) (Subtype.val '' (Set.univ : Set attachingBoundaryH)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨b, -, hb⟩
  have hint : e.toFun q.1 ∈ intSolidTorus := he_int ⟨q.1, rfl⟩
  have hlt : ‖((e.toFun q.1).1 : Euc 2)‖ < 1 := mem_intSolidTorus_iff.mp hint
  have heq : ((e.toFun q.1).1 : Euc 2) = (b.1.1 : Euc 2) :=
    (congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => (x.1 : Euc 2)) hb).symm
  have h1 : ‖(b.1.1 : Euc 2)‖ = 1 := b.2
  linarith [heq ▸ h1]

lemma collarTube_disjoint_of_emb_disjoint {e₁ e₂ : SolidTorusEmb}
    (hdisj : Disjoint (Set.range e₁.toFun) (Set.range e₂.toFun))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint (collarTube e₁ hρ₁ hρ₂) (collarTube e₂ hρ₁ hρ₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
  have hpair := injective_radialCollarMap hρ₁ hρ₂ hEq.symm
  have hmem : e₁.toFun q₁.1 ∈ Set.range e₂.toFun := ⟨q₂.1, (congrArg Prod.fst hpair).symm⟩
  exact Set.disjoint_left.mp hdisj ⟨q₁.1, rfl⟩ hmem

lemma collarTube_mono_comp (e₁ e₂ : SolidTorusEmb) (he₂ : Set.range e₂.toFun ⊆ intSolidTorus)
    {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1)
    (hρ₁' : 0 < ρ₁') (hρ₂' : ρ₂' ≤ 1) (hle₁ : ρ₁ ≤ ρ₁') (hle₂ : ρ₂' ≤ ρ₂) :
    collarTube (e₁.comp e₂ he₂) hρ₁' hρ₂' ⊆ collarTube e₁ hρ₁ hρ₂ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨(e₂.toFun q.1, ⟨q.2.1, hle₁.trans q.2.2.1, q.2.2.2.trans hle₂⟩), rfl⟩

lemma collarTube_verticalTrace (e : SolidTorusEmb) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    solidTorusToHandle ⁻¹' collarTube e hρ₁ le_rfl = Set.range e.toFun := by
  ext p
  constructor
  · rintro ⟨q, hEq⟩
    have h1 : (e.toFun q.1).1 = p.1 :=
      congrArg (Prod.fst : ClosedUnitBall 2 × ClosedUnitBall 2 → ClosedUnitBall 2) hEq
    have hr : (q.2 : ℝ) = 1 := by
      have hn := congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => ‖(x.2 : Euc 2)‖) hEq
      rw [norm_snd_radialCollarMap hρ₁.le le_rfl] at hn
      simpa [solidTorusToHandle, mem_sphere_zero_iff_norm.mp p.2.2] using hn
    have h2 : (e.toFun q.1).2 = p.2 := by
      have hv := congrArg (fun x : ClosedUnitBall 2 × ClosedUnitBall 2 => (x.2 : Euc 2)) hEq
      change (q.2 : ℝ) • (e.toFun q.1).2.1 = p.2.1 at hv
      rw [hr, one_smul] at hv
      exact Subtype.ext hv
    exact ⟨q.1, Prod.ext h1 h2⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(u, ⟨1, hρ₁_le, le_rfl⟩), ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 : ℝ) • (e.toFun u).2.1 = (e.toFun u).2.1
      rw [one_smul]

end SliceDiscCarvingAndCollarTubes

/-! ## Part 2 — Explicit 4D Bing-Double Slice Tubes, Ramified Copies & Complement Surfaces -/

section BingDoubleSliceTubes

/-- Explicit 4D left Bing-double slice tube inside `StandardHandleH = D² × D²`. -/
def bingSliceL {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  collarTube bingL hρ₁ hρ₂

/-- Explicit 4D right Bing-double slice tube inside `StandardHandleH = D² × D²`. -/
def bingSliceR {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  collarTube bingR hρ₁ hρ₂

/-- The two 4D Bing-double slice tubes in `StandardHandleH` are pairwise disjoint! -/
theorem disjoint_bingSliceL_bingSliceR {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint (bingSliceL hρ₁ hρ₂) (bingSliceR hρ₁ hρ₂) :=
  collarTube_disjoint_of_emb_disjoint disjoint_range_bingL_bingR hρ₁ hρ₂

/-- Both 4D Bing-double slice tubes avoid the attaching boundary `∂₋ H = S¹ × D²`! -/
theorem disjoint_bingSlices_attachingBdry {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint (bingSliceL hρ₁ hρ₂ ∪ bingSliceR hρ₁ hρ₂)
      (Subtype.val '' (Set.univ : Set attachingBoundaryH)) :=
  Disjoint.union_left
    (collarTube_disjoint_attachingBdry bingL bingL_range_subset_int hρ₁ hρ₂)
    (collarTube_disjoint_attachingBdry bingR bingR_range_subset_int hρ₁ hρ₂)

theorem bingSliceL_verticalTrace {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    solidTorusToHandle ⁻¹' bingSliceL hρ₁ le_rfl = Set.range bingL.toFun :=
  collarTube_verticalTrace bingL hρ₁ hρ₁_le

theorem bingSliceR_verticalTrace {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    solidTorusToHandle ⁻¹' bingSliceR hρ₁ le_rfl = Set.range bingR.toFun :=
  collarTube_verticalTrace bingR hρ₁ hρ₁_le

/-- The standard core 2-disc `D² × {0} ⊆ D² × D²` spanning `S¹ × {0} ⊆ ∂₋ H`. -/
def coreDiscH : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  {p | (p.2 : Euc 2) = 0}

/-- The core 2-disc `D² × {0}` is completely disjoint from `bingSliceL ∪ bingSliceR`! -/
theorem coreDiscH_disjoint_bingSlices {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint coreDiscH (bingSliceL hρ₁ hρ₂ ∪ bingSliceR hρ₁ hρ₂) := by
  rw [Set.disjoint_left]
  intro p hpC hpB
  have h0 : ‖(p.2 : Euc 2)‖ = 0 := by rw [hpC, norm_zero]
  rcases hpB with hL | hR
  · linarith [collarTube_norm_snd_ge bingL hρ₁ hρ₂ hL]
  · linarith [collarTube_norm_snd_ge bingR hρ₁ hρ₂ hR]

/-- The scaled embedded Clifford 2-torus `CliffordTorus (1/4) ≃ₜ S¹ × S¹` sits strictly inside
`StandardHandleH \ (bingSliceL (1/2) 1 ∪ bingSliceR (1/2) 1)`! -/
theorem cliffordSummand_subset_bingComplement :
    ∃ T : Set (ClosedUnitBall 2 × ClosedUnitBall 2),
      Nonempty (T ≃ₜ (Metric.sphere (0 : Euc 2) 1 × Metric.sphere (0 : Euc 2) 1)) ∧
      Disjoint T (bingSliceL (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl ∪
                  bingSliceR (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl) := by
  let embT : DiffTop.CliffordTorus (1 / 4) → ClosedUnitBall 2 × ClosedUnitBall 2 := fun x =>
    have h1 : ‖(euc4ToEuc2Prod x.1).1‖ = 1 / 4 := by
      have hsq : ‖(euc4ToEuc2Prod x.1).1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        exact x.2.1
      nlinarith [norm_nonneg (euc4ToEuc2Prod x.1).1]
    have h2 : ‖(euc4ToEuc2Prod x.1).2‖ = 1 / 4 := by
      have hsq : ‖(euc4ToEuc2Prod x.1).2‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        exact x.2.2
      nlinarith [norm_nonneg (euc4ToEuc2Prod x.1).2]
    (⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
     ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr (by linarith)⟩)
  have hemb_cont : Continuous embT := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_fst.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val))).subtype_mk _
    · exact ((continuous_snd.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val))).subtype_mk _
  have hemb_inj : Function.Injective embT := by
    intro x y h
    apply Subtype.ext
    have h1 : (euc4ToEuc2Prod x.1).1 = (euc4ToEuc2Prod y.1).1 :=
      congrArg (fun p : ClosedUnitBall 2 × ClosedUnitBall 2 => (p.1 : Euc 2)) h
    have h2 : (euc4ToEuc2Prod x.1).2 = (euc4ToEuc2Prod y.1).2 :=
      congrArg (fun p : ClosedUnitBall 2 × ClosedUnitBall 2 => (p.2 : Euc 2)) h
    exact euc4HomeoEuc2Prod.injective (Prod.ext h1 h2)
  have hT_cpt : CompactSpace (DiffTop.CliffordTorus (1 / 4)) :=
    (DiffTop.cliffordTorus_homeomorph_torus (r := 1 / 4) (by norm_num)).symm.compactSpace
  let gT : DiffTop.CliffordTorus (1 / 4) → Set.range embT := fun x => ⟨embT x, ⟨x, rfl⟩⟩
  have hgT_emb : Topology.IsEmbedding gT := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact (hemb_cont.isClosedEmbedding hemb_inj).isEmbedding
  let e1 : DiffTop.CliffordTorus (1 / 4) ≃ₜ Set.range embT :=
    hgT_emb.toHomeomorphOfSurjective (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  refine ⟨Set.range embT,
    ⟨e1.symm.trans (DiffTop.cliffordTorus_homeomorph_torus (r := 1 / 4) (by norm_num))⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hxB
  have h2 : ‖((embT x).2 : Euc 2)‖ = 1 / 4 := by
    have hsq : ‖(euc4ToEuc2Prod x.1).2‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      exact x.2.2
    nlinarith [norm_nonneg (euc4ToEuc2Prod x.1).2]
  rcases hxB with hL | hR
  · linarith [collarTube_norm_snd_ge bingL (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl hL]
  · linarith [collarTube_norm_snd_ge bingR (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl hR]

/-- Ramified `(nL, nR)`-fold 4D Bing-double slice family inside `StandardHandleH = D² × D²`
corresponding to a genus-`(nL, nR)` surface stage (BKKPR §13.3). -/
def ramifiedBingSlices {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    (Fin nL ⊕ Fin nR) → Set (ClosedUnitBall 2 × ClosedUnitBall 2)
  | Sum.inl i =>
      collarTube (bingL.comp (parallelCopy nL hnL i) (parallelCopy_range_subset_int hnL i)) hρ₁ hρ₂
  | Sum.inr j =>
      collarTube (bingR.comp (parallelCopy nR hnR j) (parallelCopy_range_subset_int hnR j)) hρ₁ hρ₂

/-- All `nL + nR` ramified 4D Bing-double slice tubes are pairwise disjoint! -/
theorem ramifiedBingSlices_pairwiseDisjoint {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Pairwise (fun a b => Disjoint (ramifiedBingSlices hnL hnR hρ₁ hρ₂ a)
      (ramifiedBingSlices hnL hnR hρ₁ hρ₂ b)) := by
  intro a b hab
  cases a with
  | inl i₁ =>
    cases b with
    | inl i₂ =>
      have hne : i₁ ≠ i₂ := fun h => hab (congrArg Sum.inl h)
      refine collarTube_disjoint_of_emb_disjoint ?_ hρ₁ hρ₂
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      have hpar := bingL.injective hEq
      exact Set.disjoint_left.mp (disjoint_range_parallelCopy hnL hne) ⟨p₁, rfl⟩ ⟨p₂, hpar⟩
    | inr j₂ =>
      refine collarTube_disjoint_of_emb_disjoint ?_ hρ₁ hρ₂
      exact disjoint_range_bingL_bingR.mono
        (Set.range_comp_subset_range _ bingL.toFun)
        (Set.range_comp_subset_range _ bingR.toFun)
  | inr j₁ =>
    cases b with
    | inl i₂ =>
      refine collarTube_disjoint_of_emb_disjoint ?_ hρ₁ hρ₂
      exact disjoint_range_bingL_bingR.symm.mono
        (Set.range_comp_subset_range _ bingR.toFun)
        (Set.range_comp_subset_range _ bingL.toFun)
    | inr j₂ =>
      have hne : j₁ ≠ j₂ := fun h => hab (congrArg Sum.inr h)
      refine collarTube_disjoint_of_emb_disjoint ?_ hρ₁ hρ₂
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      have hpar := bingR.injective hEq
      exact Set.disjoint_left.mp (disjoint_range_parallelCopy hnR hne) ⟨p₁, rfl⟩ ⟨p₂, hpar⟩

end BingDoubleSliceTubes

/-! ## Part 3 — Explicit 4D Whitehead-Double Slice Tube & Kink Immersion in the Complement -/

section WhiteheadSliceTubeAndKink

/-- Explicit 4D Whitehead-double slice tube inside `StandardHandleH = D² × D²` (BKKPR §13.4). -/
def whiteheadSlice {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  collarTube whiteheadEmb hρ₁ hρ₂

theorem disjoint_whiteheadSlice_attachingBdry {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1) :
    Disjoint (whiteheadSlice hρ₁ hρ₂) (Subtype.val '' (Set.univ : Set attachingBoundaryH)) :=
  collarTube_disjoint_attachingBdry whiteheadEmb whiteheadEmb_range_subset_int hρ₁ hρ₂

theorem whiteheadSlice_verticalTrace {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ 1) :
    solidTorusToHandle ⁻¹' whiteheadSlice hρ₁ le_rfl = Set.range whiteheadEmb.toFun :=
  collarTube_verticalTrace whiteheadEmb hρ₁ hρ₁_le

/-- The inner 4-ball `{‖p.1‖ ≤ 1/4 ∧ ‖p.2‖ ≤ 1/4}` sits strictly inside
`StandardHandleH \ whiteheadSlice (1/2) 1`, and receives a scaled copy of the smooth immersed
kink disc `SurfaceImmersions4D.kinkMap s` (with a single transverse self-intersection `det ≠ 0`)! -/
theorem scaledKink_subset_whiteheadComplement (s : Bool) :
    ∃ (c : ℝ) (_ : 0 < c) (φ : Euc 2 → ClosedUnitBall 2 × ClosedUnitBall 2),
      (∀ p ∈ Metric.closedBall (0 : Euc 2) 4,
        handleToEuc4 (φ p) = c • DiffTop.kinkMap s p) ∧
      (φ '' Metric.closedBall (0 : Euc 2) 4) ⊆
        (whiteheadSlice (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl)ᶜ ∧
      φ DiffTop.kinkPosPt = φ DiffTop.kinkNegPt ∧
      DiffTop.kinkPosPt ≠ DiffTop.kinkNegPt ∧
      LinearMap.det
        (DiffTop.transverseDiffMap (rfl : 2 + 2 = 4) (DiffTop.kinkMap s) (DiffTop.kinkMap s)
          DiffTop.kinkPosPt DiffTop.kinkNegPt).toLinearMap ≠ 0 := by
  classical
  have hk_cont : Continuous (fun p : Euc 2 => ‖DiffTop.kinkMap s p‖) :=
    (DiffTop.kinkMap_contDiff s).continuous.norm
  obtain ⟨M_val, hM⟩ := (isCompact_closedBall (0 : Euc 2) 4).exists_bound_of_continuousOn
    hk_cont.continuousOn
  let M₀ : ℝ := max M_val 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := 1 / (4 * M₀)
  have hc_pos : 0 < c := by positivity
  have hbound : ∀ p ∈ Metric.closedBall (0 : Euc 2) 4, ‖c • DiffTop.kinkMap s p‖ ≤ 1 / 4 := by
    intro p hp
    have hnorm : ‖DiffTop.kinkMap s p‖ ≤ M₀ := by
      have := hM p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    dsimp [c]
    have h1 : 1 / (4 * M₀) * ‖DiffTop.kinkMap s p‖ ≤ 1 / (4 * M₀) * M₀ :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    have h2 : 1 / (4 * M₀) * M₀ = 1 / 4 := by field_simp [hM₀_pos.ne']
    linarith
  let mkPt : ∀ (p : Euc 2), p ∈ Metric.closedBall (0 : Euc 2) 4 →
      ClosedUnitBall 2 × ClosedUnitBall 2 := fun p hp =>
    (⟨(euc4ToEuc2Prod (c • DiffTop.kinkMap s p)).1,
        mem_closedBall_zero_iff.mpr ((norm_fst_euc4ToEuc2Prod_le _).trans ((hbound p hp).trans (by norm_num)))⟩,
     ⟨(euc4ToEuc2Prod (c • DiffTop.kinkMap s p)).2,
        mem_closedBall_zero_iff.mpr ((norm_snd_euc4ToEuc2Prod_le _).trans ((hbound p hp).trans (by norm_num)))⟩)
  let φ : Euc 2 → ClosedUnitBall 2 × ClosedUnitBall 2 := fun p =>
    if hp : p ∈ Metric.closedBall (0 : Euc 2) 4 then mkPt p hp
    else (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hφ_mem : ∀ p (hp : p ∈ Metric.closedBall (0 : Euc 2) 4), φ p = mkPt p hp := fun p hp =>
    dite_eq_left hp
  have hpos_mem : DiffTop.kinkPosPt ∈ Metric.closedBall (0 : Euc 2) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.kinkPosPt‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.kinkPosPt]
    nlinarith [norm_nonneg DiffTop.kinkPosPt]
  have hneg_mem : DiffTop.kinkNegPt ∈ Metric.closedBall (0 : Euc 2) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.kinkNegPt‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.kinkNegPt]
    nlinarith [norm_nonneg DiffTop.kinkNegPt]
  refine ⟨c, hc_pos, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hφ_mem p hp]
    exact euc4HomeoEuc2Prod.left_inv (c • DiffTop.kinkMap s p)
  · rintro _ ⟨p, hp, rfl⟩ hmem
    have hle : ‖((φ p).2 : Euc 2)‖ ≤ 1 / 4 := by
      rw [hφ_mem p hp]
      exact (norm_snd_euc4ToEuc2Prod_le _).trans (hbound p hp)
    linarith [collarTube_norm_snd_ge whiteheadEmb (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl hmem]
  · rw [hφ_mem _ hpos_mem, hφ_mem _ hneg_mem]
    apply Prod.ext <;> apply Subtype.ext <;> simp [mkPt, DiffTop.kinkMap_pos_eq_neg s]
  · intro h
    have h0 := congrArg (fun x : Euc 2 => x 0) h
    simp [DiffTop.kinkPosPt, DiffTop.kinkNegPt] at h0
    norm_num at h0
  · rw [DiffTop.kinkMap_det_double_point s]
    cases s <;> norm_num [DiffTop.signReal]

end WhiteheadSliceTubeAndKink

/-! ## Part 4 — Inductive Mixed Ramified `k`-Storey Kirby Tower Model (BKKPR Theorem 13.2) -/

section KirbyTower4DModel

/-- Stage-`k` radial depth `1 - (1/3) * (1/2)^k ∈ [2/3, 1)` for `k`-storey Kirby tower carving. -/
def towerCarveDepth (k : ℕ) : ℝ :=
  1 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k

lemma towerCarveDepth_ge_two_thirds (k : ℕ) : (2 / 3 : ℝ) ≤ towerCarveDepth k := by
  unfold towerCarveDepth
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma towerCarveDepth_pos (k : ℕ) : 0 < towerCarveDepth k :=
  lt_of_lt_of_le (by norm_num) (towerCarveDepth_ge_two_thirds k)

lemma towerCarveDepth_lt_one (k : ℕ) : towerCarveDepth k < 1 := by
  unfold towerCarveDepth
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  linarith

lemma towerCarveDepth_le_succ (k : ℕ) : towerCarveDepth k ≤ towerCarveDepth (k + 1) := by
  unfold towerCarveDepth
  have h : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  linarith

/-- The carved `k`-storey Kirby tower body `kirbyTowerBody spec k ⊆ StandardHandleH` obtained by
drilling out all stage-`k` radial solid-torus collar tubes of `spec : RamifiedBWSpec` down to
depth `towerCarveDepth k`. -/
def kirbyTowerBody (spec : RamifiedBWSpec) (k : ℕ) :
    Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
  (⋃ p ∈ spec.paths k, collarTube (spec.emb p) (towerCarveDepth_pos k) le_rfl)ᶜ

/-- Every stage-`k` (`k ≥ 1`) carved Kirby tower body contains the ENTIRE attaching boundary
`∂₋ H = S¹ × D²`! -/
theorem attachingBoundaryH_subset_kirbyTowerBody (spec : RamifiedBWSpec) {k : ℕ} (hk : 1 ≤ k) :
    Subtype.val '' (Set.univ : Set attachingBoundaryH) ⊆ kirbyTowerBody spec k := by
  intro x hx hmem
  rcases mem_iUnion₂.mp hmem with ⟨p, hp, hxp⟩
  rcases hxp with ⟨q, rfl⟩
  have h1 : (spec.emb p).toFun q.1 ∈ spec.definingSequence.stageUnion 1 := by
    have hk_mem : (spec.emb p).toFun q.1 ∈ spec.definingSequence.stageUnion k := by
      rw [spec.definingSequence.mem_stageUnion_iff]
      exact ⟨Set.range (spec.emb p).toFun,
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp), ⟨q.1, rfl⟩⟩
    exact spec.definingSequence.stageUnion_antitone hk hk_mem
  have hnotB : (spec.emb p).toFun q.1 ∉ solidTorusBoundary :=
    fun hB => spec.boundary_subset_compl_stageUnion_one hB h1
  have hint : (spec.emb p).toFun q.1 ∈ intSolidTorus := by
    by_contra hni
    exact hnotB (mem_solidTorusBoundary_iff_not_int.mpr hni)
  have hlt : ‖(((spec.emb p).toFun q.1).1 : Euc 2)‖ < 1 := mem_intSolidTorus_iff.mp hint
  rcases hx with ⟨b, -, hb⟩
  have heq : (((spec.emb p).toFun q.1).1 : Euc 2) = (b.1.1 : Euc 2) :=
    (congrArg (fun z : ClosedUnitBall 2 × ClosedUnitBall 2 => (z.1 : Euc 2)) hb).symm
  have hnorm1 : ‖(b.1.1 : Euc 2)‖ = 1 := b.2
  linarith [heq ▸ hnorm1]

/-- The entire inner core `{‖p.2‖ < 2/3}` sits inside `kirbyTowerBody spec k` for ALL `k : ℕ`! -/
theorem coreBall_subset_kirbyTowerBody (spec : RamifiedBWSpec) (k : ℕ) :
    {p : ClosedUnitBall 2 × ClosedUnitBall 2 | ‖(p.2 : Euc 2)‖ < 2 / 3} ⊆
      kirbyTowerBody spec k := by
  intro p hp hmem
  rcases mem_iUnion₂.mp hmem with ⟨u, -, hpu⟩
  have hge := collarTube_norm_snd_ge (spec.emb u) (towerCarveDepth_pos k) le_rfl hpu
  linarith [towerCarveDepth_ge_two_thirds k, show ‖(p.2 : Euc 2)‖ < 2 / 3 from hp]

/-- **Proposition 26.7 Monotonic Nesting (`kirbyTowerBody_mono`)**:
`kirbyTowerBody spec k ⊆ kirbyTowerBody spec (k + 1)` for every `k : ℕ`! -/
theorem kirbyTowerBody_mono (spec : RamifiedBWSpec) (k : ℕ) :
    kirbyTowerBody spec k ⊆ kirbyTowerBody spec (k + 1) := by
  intro x hxk hxsucc
  apply hxk
  rcases mem_iUnion₂.mp hxsucc with ⟨q, hq, hxq⟩
  rcases (spec.mem_paths_succ_iff k q).mp hq with ⟨p, hp, c, hc, rfl⟩
  refine mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  rcases hxq with ⟨⟨u, r⟩, rfl⟩
  refine ⟨((spec.childEmb p c).toFun u,
    ⟨r.1, (towerCarveDepth_le_succ k).trans r.2.1, r.2.2⟩), ?_⟩
  apply Prod.ext
  · change ((spec.emb p).toFun ((spec.childEmb p c).toFun u)).1 =
      ((spec.emb (c :: p)).toFun u).1
    rw [spec.emb_cons_toFun hc]; rfl
  · apply Subtype.ext
    change r.1 • ((spec.emb p).toFun ((spec.childEmb p c).toFun u)).2.1 =
      r.1 • ((spec.emb (c :: p)).toFun u).2.1
    rw [spec.emb_cons_toFun hc]; rfl

/-- **Exact Vertical Boundary Trace of `kirbyTowerBody spec k`**:
The trace of `kirbyTowerBody spec k` on `∂₊ H = D² × S¹` is literally the complement of the
stage-`k` mixed ramified Bing–Whitehead solid tori `spec.definingSequence.stageUnion k`! -/
theorem kirbyTowerBody_verticalTrace_eq (spec : RamifiedBWSpec) (k : ℕ) :
    solidTorusToHandle ⁻¹' kirbyTowerBody spec k =
      (spec.definingSequence.stageUnion k)ᶜ := by
  ext p
  simp only [mem_preimage, kirbyTowerBody, mem_compl_iff]
  constructor
  · intro h hpU
    rcases spec.definingSequence.mem_stageUnion_iff.mp hpU with ⟨T, hT, hpT⟩
    rcases Finset.mem_image.mp hT with ⟨u, hu, rfl⟩
    apply h
    refine mem_iUnion₂.mpr ⟨u, List.mem_toFinset.mp hu, ?_⟩
    have htr := collarTube_verticalTrace (spec.emb u) (towerCarveDepth_pos k)
      (towerCarveDepth_lt_one k).le
    have : p ∈ solidTorusToHandle ⁻¹' collarTube (spec.emb u) (towerCarveDepth_pos k) le_rfl := by
      rw [htr]; exact hpT
    exact this
  · intro h hmem
    rcases mem_iUnion₂.mp hmem with ⟨u, hu, hpu⟩
    apply h
    have htr := collarTube_verticalTrace (spec.emb u) (towerCarveDepth_pos k)
      (towerCarveDepth_lt_one k).le
    have hpR : p ∈ Set.range (spec.emb u).toFun := by
      rw [← htr]; exact hpu
    exact spec.definingSequence.mem_stageUnion_iff.mpr
      ⟨Set.range (spec.emb u).toFun, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu), hpR⟩

/-- **Exact Limit Singular Set of the Open Kirby Skyscraper `⋃ k, kirbyTowerBody spec k`**:
Every point in `StandardHandleH \ ⋃ k, kirbyTowerBody spec k` lies in `∂₊ H = D² × S¹` and belongs
to `⋂ k, spec.definingSequence.stageUnion k`! -/
theorem kirbyTowerOpen_eq_compl_verticalLimit (spec : RamifiedBWSpec) :
    (⋃ k : ℕ, kirbyTowerBody spec k) =
      (solidTorusToHandle '' (⋂ k : ℕ, spec.definingSequence.stageUnion k))ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_image, mem_iInter]
  constructor
  · rintro ⟨k, hxk⟩ ⟨p, hp, rfl⟩
    have htr := kirbyTowerBody_verticalTrace_eq spec k
    have hpNot : p ∉ spec.definingSequence.stageUnion k := by
      have : p ∈ solidTorusToHandle ⁻¹' kirbyTowerBody spec k := hxk
      rwa [htr] at this
    exact hpNot (hp k)
  · intro hnot
    by_contra hall
    push Not at hall
    have hall_in : ∀ k : ℕ, x ∈ ⋃ p ∈ spec.paths k,
        collarTube (spec.emb p) (towerCarveDepth_pos k) le_rfl := fun k => by
      have := hall k
      unfold kirbyTowerBody at this
      simpa using this
    have hnorm1 : ‖(x.2 : Euc 2)‖ = 1 := by
      have hle : ‖(x.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2.2
      have hge : ∀ k : ℕ, towerCarveDepth k ≤ ‖(x.2 : Euc 2)‖ := by
        intro k
        rcases mem_iUnion₂.mp (hall_in k) with ⟨u, -, hxu⟩
        exact collarTube_norm_snd_ge (spec.emb u) (towerCarveDepth_pos k) le_rfl hxu
      by_contra hne
      have hlt : ‖(x.2 : Euc 2)‖ < 1 := lt_of_le_of_ne hle hne
      have hpos : 0 < 1 - ‖(x.2 : Euc 2)‖ := sub_pos.mpr hlt
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
      have hdk := hge k
      unfold towerCarveDepth at hdk
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    let p : SolidTorus := (x.1, ⟨x.2.1, mem_sphere_zero_iff_norm.mpr hnorm1⟩)
    have hpx : solidTorusToHandle p = x := Prod.ext rfl (Subtype.ext rfl)
    apply hnot
    refine ⟨p, fun k => ?_, hpx⟩
    have htr := kirbyTowerBody_verticalTrace_eq spec k
    by_contra hpNot
    have hpIn : p ∈ solidTorusToHandle ⁻¹' kirbyTowerBody spec k := by
      rw [htr]; exact hpNot
    exact hall k (hpx ▸ hpIn)

/-- **BKKPR Theorem 26.1 & Scholium 26.2 Automatic Vertical-Boundary Shrinking for `kirbyTowerBody`**:
Whenever `spec.sched = bwSchedule skyscraperStageHeight`, the vertical-boundary defining sequence
of `kirbyTowerBody spec` shrinks rel `∂(D² × S¹)` via `BingWhitehead.mixedRamifiedBW_scholium_8_13`! -/
theorem kirbyTower4D_boundary_shrinks_of_stageHeight
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.mixedRamifiedBW_shrinks_of_not_summable hsched
    not_summable_skyscraperStageHeight mQ hmQ

end KirbyTower4DModel

end Poincare4DModern.Core
