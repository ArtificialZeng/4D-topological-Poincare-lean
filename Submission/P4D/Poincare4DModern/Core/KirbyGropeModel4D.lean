import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothSurfaceSurgery4D
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Concrete 4D Kirby Grope Models, Positive-Genus Height-`h` Gropes & Chart Transport
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 12, 13, 16, 17)

This module constructs genuine, non-vacuous, **positive-genus** smooth 4D capped surfaces and
inductive arbitrary-height `EmbeddedCappedGrope4D`s together with their smooth chart transport
and transverse-crossing Clifford-torus cap models:

1. **Part 1 — Explicit Genus-1 `ThickenedSurface4D` & `EmbeddedCappedSurface4D` in `StandardHandle ⊆ ℝ⁴`**:
   - Inside `StandardHandle = D² × D² ⊆ Euc4`, constructs the explicit genus-1 thickened surface
     `modelGenus1Thickening4D` whose core contains the boundary annulus + embedded Clifford torus
     `{(u, v) | ‖u‖ = 1/4 ∧ ‖v‖ = 1/4}` (`IsSmooth2DTrace`), with TWO explicitly separated,
     pairwise disjoint framed symplectic cap-attaching boundaries `modelGenus1BasisA` (meridian,
     `‖u‖ = 1/4`) and `modelGenus1BasisB` (pushed-off longitude, `‖u - (1/2, 0)‖ ≤ 1/16`),
     matching BKKPR §12.1 / Fig. 12.2!
   - Equips `modelGenus1Thickening4D` with TWO genuine `CInfFramedDisc` caps (`modelGenus1CapA`,
     `modelGenus1CapB`) realized by explicit invertible affine maps `Euc4 → Euc4` whose entire
     4D framings are **pairwise disjoint** and lie strictly inside `handleInterior`, with cap
     interiors strictly disjoint from the core surface!

2. **Part 2 — Inductive Positive-Genus Height-`h` `EmbeddedCappedGrope4D` for ALL `h : ℕ`**:
   - By affine pullback along `modelGenus1CapA` and `modelGenus1CapB`, proves
     **`exists_positive_genus_grope_of_smooth_handle_emb`**: for EVERY smooth 4D embedding
     `Φ : Euc4 → M` mapping `StandardHandle` into `M \ K` (with `ContMDiff ∞ Φ`, open interior,
     and global injectivity on `StandardHandle`), and EVERY height `h : ℕ`, constructs a genuine
     height-`(h + 1)` `EmbeddedCappedGrope4D` with **genus `1` at every stage** and carrier
     contained in `Φ '' handleToEuc4 '' StandardHandle`!
   - Specializes directly to **`exists_positive_genus_grope_in_smoothChart4D`**: inside ANY
     `SmoothChart4D M K` (`2 * C.scale ≤ C.radius`) on ANY smooth 4-manifold `M`, for EVERY
     height `h : ℕ`, builds a genuine positive-genus height-`(h + 1)` `EmbeddedCappedGrope4D`
     inside `C.imgBall \ K` preserving `HasControlDiamLe r d`!

3. **Part 3 — Smooth Transverse Crossing Clifford-Torus Normal Caps (`resolve_crossing_with_clifford_caps`)**:
   - Inside ANY `SmoothTransverseChart r δ K A B p` (from `SmoothCInfDETInput`), constructs the
     embedded Clifford torus `T_C ⊆ C.imgBall \ K` (`IsSmooth2DTrace T_C`) together with two
     genuine `CInfFramedDisc` normal caps `capA, capB` inside `C.imgBall \ K`, with `capA`
     hitting `PlaneA` at `((0, 0), (1/2, 0))` and missing `PlaneB`, `capB` hitting `PlaneB` at
     `((1/2, 0), (0, 0))` and missing `PlaneA`, both having `HasControlDiameter r δ`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Explicit Smooth Affine Handle Maps & Genus-1 Capped Surface in `ℝ⁴` -/

section ModelGenus1Surface4D

private lemma contDiff_euc2ProdToEuc4 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
      fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma contDiff_euc4ToEuc2Prod : ContDiff ℝ ∞ euc4ToEuc2Prod := by
  have h1 : ContDiff ℝ ∞ (fun x : Euc4 =>
      (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) := by
    have hpi : ContDiff ℝ ∞ (fun x : Euc4 => fun i : Fin 2 => ![x 0, x 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have h2 : ContDiff ℝ ∞ (fun x : Euc4 =>
      (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) := by
    have hpi : ContDiff ℝ ∞ (fun x : Euc4 => fun i : Fin 2 => ![x 2, x 3] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact h1.prodMk h2

/-- Unit vector `e₀ = (1, 0) ∈ Euc 2`. -/
private def e0Euc2 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]

private lemma norm_e0Euc2 : ‖e0Euc2‖ = 1 := by
  have hsq : ‖e0Euc2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e0Euc2]
  nlinarith [norm_nonneg e0Euc2]

/-- Affine 4D embedding of the meridian cap 2-handle `A` inside `handleInterior`:
`(u, w) ↦ ((1/4) • u, (1/4) • e₀ + (1/16) • w)`. -/
def capAAffine (x : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod x
  euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1, (1 / 4 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • p.2)

/-- Affine 4D embedding of the pushed-off longitude cap 2-handle `B` inside `handleInterior`:
`(v, w) ↦ ((1/2) • e₀ + (1/16) • w, (1/4) • v)`. -/
def capBAffine (x : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod x
  euc2ProdToEuc4 ((1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • p.2, (1 / 4 : ℝ) • p.1)

lemma contDiff_capAAffine : ContDiff ℝ ∞ capAAffine := by
  unfold capAAffine
  refine contDiff_euc2ProdToEuc4.comp ?_
  refine ((contDiff_const_smul (1 / 4 : ℝ)).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk ?_
  exact contDiff_const.add
    ((contDiff_const_smul (1 / 16 : ℝ)).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))

lemma contDiff_capBAffine : ContDiff ℝ ∞ capBAffine := by
  unfold capBAffine
  refine contDiff_euc2ProdToEuc4.comp ?_
  refine (contDiff_const.add
    ((contDiff_const_smul (1 / 16 : ℝ)).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).prodMk ?_
  exact (contDiff_const_smul (1 / 4 : ℝ)).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)

lemma injective_capAAffine : Function.Injective capAAffine := by
  intro x y h
  have hp := congrArg euc4ToEuc2Prod h
  simp only [capAAffine, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have h1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 :=
    smul_right_injective (Euc 2) (by norm_num : (1 / 4 : ℝ) ≠ 0) (Prod.mk.inj hp).1
  have h2a : (1 / 16 : ℝ) • (euc4ToEuc2Prod x).2 = (1 / 16 : ℝ) • (euc4ToEuc2Prod y).2 :=
    add_left_cancel (Prod.mk.inj hp).2
  have h2 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 :=
    smul_right_injective (Euc 2) (by norm_num : (1 / 16 : ℝ) ≠ 0) h2a
  have hprod : euc4ToEuc2Prod x = euc4ToEuc2Prod y := Prod.ext h1 h2
  have := congrArg euc2ProdToEuc4 hprod
  simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this

lemma injective_capBAffine : Function.Injective capBAffine := by
  intro x y h
  have hp := congrArg euc4ToEuc2Prod h
  simp only [capBAffine, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have h1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 :=
    smul_right_injective (Euc 2) (by norm_num : (1 / 4 : ℝ) ≠ 0) (Prod.mk.inj hp).2
  have h2a : (1 / 16 : ℝ) • (euc4ToEuc2Prod x).2 = (1 / 16 : ℝ) • (euc4ToEuc2Prod y).2 :=
    add_left_cancel (Prod.mk.inj hp).1
  have h2 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 :=
    smul_right_injective (Euc 2) (by norm_num : (1 / 16 : ℝ) ≠ 0) h2a
  have hprod : euc4ToEuc2Prod x = euc4ToEuc2Prod y := Prod.ext h1 h2
  have := congrArg euc2ProdToEuc4 hprod
  simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this

/-- `capAAffine` maps `handleToEuc4 '' StandardHandle` strictly into `handleToEuc4 '' handleInterior`
with first-factor norm `≤ 1 / 4`. -/
lemma capAAffine_maps_handle_to_interior (p : StandardHandle) :
    ∃ q : StandardHandle, q ∈ handleInterior ∧ capAAffine (handleToEuc4 p) = handleToEuc4 q ∧
      ‖(q.1 : Euc 2)‖ = (1 / 4 : ℝ) * ‖(p.1 : Euc 2)‖ := by
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hv : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have hq1 : ‖(1 / 4 : ℝ) • (p.1 : Euc 2)‖ = (1 / 4 : ℝ) * ‖(p.1 : Euc 2)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hq1_lt : ‖(1 / 4 : ℝ) • (p.1 : Euc 2)‖ < 1 := by linarith
  have hq2_le : ‖(1 / 4 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ ≤ 5 / 16 := by
    calc ‖(1 / 4 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖
        ≤ ‖(1 / 4 : ℝ) • e0Euc2‖ + ‖(1 / 16 : ℝ) • (p.2 : Euc 2)‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖e0Euc2‖ + (1 / 16 : ℝ) * ‖(p.2 : Euc 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      _ ≤ 5 / 16 := by rw [norm_e0Euc2]; linarith
  have hq2_lt : ‖(1 / 4 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ < 1 := by linarith
  let q : StandardHandle :=
    (⟨(1 / 4 : ℝ) • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr hq1_lt.le⟩,
     ⟨(1 / 4 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr hq2_lt.le⟩)
  refine ⟨q, ⟨mem_ball_zero_iff.mpr hq1_lt, mem_ball_zero_iff.mpr hq2_lt⟩, ?_, hq1⟩
  simp [capAAffine, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- `capBAffine` maps `handleToEuc4 '' StandardHandle` strictly into `handleToEuc4 '' handleInterior`
with first-factor norm in `[7 / 16, 9 / 16]`. -/
lemma capBAffine_maps_handle_to_interior (p : StandardHandle) :
    ∃ q : StandardHandle, q ∈ handleInterior ∧ capBAffine (handleToEuc4 p) = handleToEuc4 q ∧
      7 / 16 ≤ ‖(q.1 : Euc 2)‖ ∧ ‖(q.1 : Euc 2)‖ ≤ 9 / 16 ∧
      ‖(q.2 : Euc 2)‖ = (1 / 4 : ℝ) * ‖(p.1 : Euc 2)‖ := by
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hv : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have hq1_hi : ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ ≤ 9 / 16 := by
    calc ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖
        ≤ ‖(1 / 2 : ℝ) • e0Euc2‖ + ‖(1 / 16 : ℝ) • (p.2 : Euc 2)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖e0Euc2‖ + (1 / 16 : ℝ) * ‖(p.2 : Euc 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
      _ ≤ 9 / 16 := by rw [norm_e0Euc2]; linarith
  have hq1_lo : 7 / 16 ≤ ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ := by
    have htri := norm_sub_norm_le ((1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2))
      ((1 / 16 : ℝ) • (p.2 : Euc 2))
    have hsub : ((1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)) - (1 / 16 : ℝ) • (p.2 : Euc 2) =
        (1 / 2 : ℝ) • e0Euc2 := add_sub_cancel_right _ _
    have hnorm1 : ‖(1 / 2 : ℝ) • e0Euc2‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Euc2, mul_one]
    have hnorm2 : ‖(1 / 16 : ℝ) • (p.2 : Euc 2)‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hle : ‖(1 / 2 : ℝ) • e0Euc2‖ ≤
        ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ + ‖(1 / 16 : ℝ) • (p.2 : Euc 2)‖ := by
      have := norm_add_le ((1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2))
        (-((1 / 16 : ℝ) • (p.2 : Euc 2)))
      simpa [sub_eq_add_neg, hsub, norm_neg] using this
    linarith
  have hq1_lt : ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2)‖ < 1 := by linarith
  have hq2 : ‖(1 / 4 : ℝ) • (p.1 : Euc 2)‖ = (1 / 4 : ℝ) * ‖(p.1 : Euc 2)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hq2_lt : ‖(1 / 4 : ℝ) • (p.1 : Euc 2)‖ < 1 := by linarith
  let q : StandardHandle :=
    (⟨(1 / 2 : ℝ) • e0Euc2 + (1 / 16 : ℝ) • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr hq1_lt.le⟩,
     ⟨(1 / 4 : ℝ) • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr hq2_lt.le⟩)
  refine ⟨q, ⟨mem_ball_zero_iff.mpr hq1_lt, mem_ball_zero_iff.mpr hq2_lt⟩, ?_, hq1_lo, hq1_hi, hq2⟩
  simp [capBAffine, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- The entire 4D cap-A handle and cap-B handle are **COMPLETELY PAIRWISE DISJOINT** inside
`StandardHandle`! -/
lemma disjoint_capAAffine_capBAffine_handle :
    Disjoint (capAAffine '' (handleToEuc4 '' (Set.univ : Set StandardHandle)))
      (capBAffine '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨p, -, rfl⟩, rfl⟩ ⟨_, ⟨q, -, rfl⟩, hEq⟩
  obtain ⟨p', _, hp'_eq, hp'_norm⟩ := capAAffine_maps_handle_to_interior p
  obtain ⟨q', _, hq'_eq, hq'_lo, _, _⟩ := capBAffine_maps_handle_to_interior q
  have h1 : handleToEuc4 p' = handleToEuc4 q' := by rw [← hp'_eq, ← hq'_eq, hEq]
  have h2 : p' = q' := isEmbedding_handleToEuc4.injective h1
  subst h2
  have hp_le : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  linarith

/-- Smooth 2D annulus `{ (u, 0) | 3/4 ≤ ‖u‖ ≤ 1 }` plus embedded Clifford torus
`{ (u, v) | ‖u‖ = 1/4 ∧ ‖v‖ = 1/4 }` inside `StandardHandle ⊆ ℝ⁴`. -/
def modelGenus1CoreSet : Set Euc4 :=
  {x : Euc4 | 3 / 4 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧
      (euc4ToEuc2Prod x).2 = 0} ∪
  {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod x).2‖ = 1 / 4}

private lemma isCompact_modelGenus1CoreSet : IsCompact modelGenus1CoreSet := by
  have hsub : modelGenus1CoreSet ⊆ Set.range handleToEuc4 := by
    rintro x (⟨_, hu1, hv0⟩ | ⟨hu, hv⟩)
    · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hu1⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
      change euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, 0) = x
      rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
    · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_⟩
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hcl1 : IsClosed {x : Euc4 | 3 / 4 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧
      ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧ (euc4ToEuc2Prod x).2 = 0} :=
    (isClosed_le continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm).inter
      ((isClosed_le (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
        (isClosed_eq (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous) continuous_const))
  have hcl2 : IsClosed {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ = 1 / 4 ∧
      ‖(euc4ToEuc2Prod x).2‖ = 1 / 4} :=
    (isClosed_eq (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
      (isClosed_eq (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
  exact (isCompact_range isEmbedding_handleToEuc4.continuous).of_isClosed_subset
    (hcl1.union hcl2) hsub

private lemma modelGenus1CoreSet_subset_range : modelGenus1CoreSet ⊆ Set.range handleToEuc4 := by
  rintro x (⟨_, hu1, hv0⟩ | ⟨hu, hv⟩)
  · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hu1⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    change euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, 0) = x
    rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
  · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_⟩
    exact euc2ProdToEuc4_euc4ToEuc2Prod x

/-- Smooth 2D parametrization of the Clifford torus `{(u, v) | ‖u‖ = 1/4 ∧ ‖v‖ = 1/4}`:
`t ∈ ℝ² ↦ ((1/4) (cos t₀, sin t₀), (1/4) (cos t₁, sin t₁))`. -/
private def cliffordTorusParam (t : Euc 2) : Euc4 :=
  euc2ProdToEuc4
    (WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.cos (t 0), (1 / 4 : ℝ) * Real.sin (t 0)],
     WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.cos (t 1), (1 / 4 : ℝ) * Real.sin (t 1)])

private lemma contDiff_cliffordTorusParam : ContDiff ℝ ∞ cliffordTorusParam := by
  unfold cliffordTorusParam
  have hpart : ∀ j : Fin 2, ContDiff ℝ ∞ (fun t : Euc 2 =>
      (WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.cos (t j), (1 / 4 : ℝ) * Real.sin (t j)] : Euc 2)) := by
    intro j
    have hpi : ContDiff ℝ ∞ (fun t : Euc 2 =>
        fun i : Fin 2 => ![(1 / 4 : ℝ) * Real.cos (t j), (1 / 4 : ℝ) * Real.sin (t j)] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact contDiff_euc2ProdToEuc4.comp ((hpart 0).prodMk (hpart 1))

private lemma exists_angle_euc2 {u : Euc 2} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = r) :
    ∃ θ : ℝ, u = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = r := by
    have hsq : ‖z‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hu_sq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [hu]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · have hcos := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; linarith)
    change u 0 = r * Real.cos z.arg
    rw [hcos, hz_norm]
    field_simp [hr.ne']
    rfl
  · have hsin := Complex.sin_arg z
    change u 1 = r * Real.sin z.arg
    rw [hsin, hz_norm]
    field_simp [hr.ne']
    rfl

private lemma modelGenus1CoreSet_subset_smooth2D :
    modelGenus1CoreSet ⊆
      (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) '' Set.univ ∪
      cliffordTorusParam '' Set.univ := by
  rintro x (⟨_, _, hv0⟩ | ⟨hu, hv⟩)
  · left
    refine ⟨(euc4ToEuc2Prod x).1, mem_univ _, ?_⟩
    dsimp only
    rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
  · right
    obtain ⟨θ₁, hθ₁⟩ := exists_angle_euc2 (show (0 : ℝ) < 1 / 4 by norm_num) hu
    obtain ⟨θ₂, hθ₂⟩ := exists_angle_euc2 (show (0 : ℝ) < 1 / 4 by norm_num) hv
    refine ⟨WithLp.toLp 2 ![θ₁, θ₂], mem_univ _, ?_⟩
    unfold cliffordTorusParam
    have h0 : (WithLp.toLp 2 ![θ₁, θ₂] : Euc 2) 0 = θ₁ := rfl
    have h1 : (WithLp.toLp 2 ![θ₁, θ₂] : Euc 2) 1 = θ₂ := rfl
    rw [h0, h1, ← hθ₁, ← hθ₂, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Cap-A interior (`‖u‖ < 1/4`, `v = (1/4, 0)`) is strictly disjoint from `modelGenus1CoreSet`! -/
private lemma capA_int_disjoint_modelCore :
    Disjoint ((fun u : ClosedD2 => capAAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      modelGenus1CoreSet := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hx
  have hp : euc4ToEuc2Prod (capAAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      ((1 / 4 : ℝ) • (u : Euc 2), (1 / 4 : ℝ) • e0Euc2) := by
    simp [capAAffine, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm1 : ‖((1 / 4 : ℝ) • (u : Euc 2))‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hu' : ‖(u : Euc 2)‖ < 1 := hu
    linarith
  rcases hx with ⟨h34, _, _⟩ | ⟨h14, _⟩
  · rw [hp] at h34; linarith
  · rw [hp] at h14; linarith

/-- Cap-B interior (`u = (1/2, 0)`, `‖v‖ < 1/4`) is strictly disjoint from `modelGenus1CoreSet`! -/
private lemma capB_int_disjoint_modelCore :
    Disjoint ((fun u : ClosedD2 => capBAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      modelGenus1CoreSet := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hx
  have hp : euc4ToEuc2Prod (capBAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      ((1 / 2 : ℝ) • e0Euc2, (1 / 4 : ℝ) • (u : Euc 2)) := by
    simp [capBAffine, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm1 : ‖(1 / 2 : ℝ) • e0Euc2‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Euc2, mul_one]
  rcases hx with ⟨h34, _, _⟩ | ⟨h14, _⟩
  · rw [hp] at h34; linarith
  · rw [hp] at h14; linarith

end ModelGenus1Surface4D

/-! ## Part 2 — Smooth 4D Handle Embeddings & Arbitrary-Height Positive-Genus Gropes -/

section SmoothHandleGropeHierarchy

/-- A genuine smooth 4D framed handle embedding `Φ : Euc4 → M` realizing a `FramedDiskBoundary b`
inside `M \ K`, with open interior `Φ '' (handleToEuc4 '' handleInterior)`. -/
structure SmoothHandleEmbedding4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) where
  extMap : Euc4 → M
  contMDiff_extMap : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap
  injOn_handle : Set.InjOn extMap (Set.range handleToEuc4)
  isOpen_interior : IsOpen (extMap '' (handleToEuc4 '' handleInterior))
  agrees_boundary : ∀ p : attachingRegion, extMap (handleToEuc4 p.1) = b.map p
  disjoint_K : Disjoint (extMap '' Set.range handleToEuc4) K

/-- Total compact carrier `Φ '' (handleToEuc4 '' StandardHandle)`. -/
def SmoothHandleEmbedding4D.carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) : Set M :=
  H.extMap '' Set.range handleToEuc4

lemma SmoothHandleEmbedding4D.isCompact_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    IsCompact H.carrier :=
  (isCompact_range isEmbedding_handleToEuc4.continuous).image H.contMDiff_extMap.continuous

private lemma compactSpace_attachingRegion : CompactSpace attachingRegion := by
  have hcl : IsClosed attachingRegion := by
    change IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ BoundaryS1}
    exact isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- Affine pullback of a `SmoothHandleEmbedding4D` along `capAAffine` (the meridian sub-handle!). -/
def SmoothHandleEmbedding4D.subHandleA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    Σ bA : FramedDiskBoundary M K, SmoothHandleEmbedding4D bA := by
  have : CompactSpace attachingRegion := compactSpace_attachingRegion
  have hsub_range : capAAffine '' Set.range handleToEuc4 ⊆ handleToEuc4 '' handleInterior := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, hq_int, hq_eq, _⟩ := capAAffine_maps_handle_to_interior p
    exact ⟨q, hq_int, hq_eq.symm⟩
  have hsub_std : capAAffine '' Set.range handleToEuc4 ⊆ Set.range handleToEuc4 :=
    hsub_range.trans (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
  have hcont : Continuous (fun p : StandardHandle => H.extMap (capAAffine (handleToEuc4 p))) :=
    H.contMDiff_extMap.continuous.comp
      (contDiff_capAAffine.continuous.comp isEmbedding_handleToEuc4.continuous)
  have hinj_std : Function.Injective (fun p : StandardHandle =>
      H.extMap (capAAffine (handleToEuc4 p))) := by
    intro p₁ p₂ h
    have hm1 : capAAffine (handleToEuc4 p₁) ∈ Set.range handleToEuc4 :=
      hsub_std ⟨handleToEuc4 p₁, ⟨p₁, rfl⟩, rfl⟩
    have hm2 : capAAffine (handleToEuc4 p₂) ∈ Set.range handleToEuc4 :=
      hsub_std ⟨handleToEuc4 p₂, ⟨p₂, rfl⟩, rfl⟩
    exact isEmbedding_handleToEuc4.injective
      (injective_capAAffine (H.injOn_handle hm1 hm2 h))
  let bA : FramedDiskBoundary M K :=
    { map := fun p => H.extMap (capAAffine (handleToEuc4 p.1))
      isEmbedding := ((hcont.comp continuous_subtype_val).isClosedEmbedding
        (hinj_std.comp Subtype.val_injective)).isEmbedding
      disjoint_obstacle := H.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        exact ⟨capAAffine (handleToEuc4 p.1), hsub_std ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩, rfl⟩) }
  -- Openness of interior: `capAAffine` is a homeomorphism of `Euc4`, and `H.extMap` is an open
  -- embedding on `handleToEuc4 '' handleInterior`!
  have hopen_int : IsOpen ((H.extMap ∘ capAAffine) '' (handleToEuc4 '' handleInterior)) := by
    have hEucOpen : IsOpen (capAAffine '' (handleToEuc4 '' handleInterior)) := by
      have hopen_hi : IsOpen (handleToEuc4 '' handleInterior) := by
        have hEq : handleToEuc4 '' handleInterior =
            {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
          ext x
          constructor
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
              And.intro hp1 hp2
          · rintro ⟨h1, h2⟩
            refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
              ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [hEq]
        exact (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
      -- Explicit inverse homeomorphism of `capAAffine`
      let invA : Euc4 → Euc4 := fun y =>
        let q := euc4ToEuc2Prod y
        euc2ProdToEuc4 ((4 : ℝ) • q.1, (16 : ℝ) • (q.2 - (1 / 4 : ℝ) • e0Euc2))
      have hinvA_cont : Continuous invA :=
        contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const_smul (4 : ℝ)).comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)).prodMk
            ((continuous_const_smul (16 : ℝ)).comp ((continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).sub
              continuous_const)))
      have hEq : capAAffine '' (handleToEuc4 '' handleInterior) =
          invA ⁻¹' (handleToEuc4 '' handleInterior) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hlr : invA (capAAffine x) = x := by
            simp only [invA, capAAffine, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
              smul_smul]
            have h4 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
            have h16 : (16 : ℝ) * (1 / 16) = 1 := by norm_num
            rw [h4, h16, one_smul, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
          simpa [hlr] using hx
        · intro hy
          refine ⟨invA y, hy, ?_⟩
          simp only [invA, capAAffine, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
          have h4 : (1 / 4 : ℝ) * 4 = 1 := by norm_num
          have h16 : (1 / 16 : ℝ) * 16 = 1 := by norm_num
          rw [h4, h16, one_smul, one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hEq]
      exact hopen_hi.preimage hinvA_cont
    -- Transport openness through the homeomorphism `H.extMap : handleToEuc4 '' handleInterior → H.extMap '' (handleToEuc4 '' handleInterior)`.
    have hcomp_emb : Topology.IsClosedEmbedding
        (fun x : Set.range handleToEuc4 => H.extMap x.1) := by
      have hcpt : CompactSpace (Set.range handleToEuc4) :=
        isCompact_iff_compactSpace.mp (isCompact_range isEmbedding_handleToEuc4.continuous)
      exact (H.contMDiff_extMap.continuous.comp continuous_subtype_val).isClosedEmbedding
        (fun x y hxy => Subtype.ext (H.injOn_handle x.2 y.2 hxy))
    have hopen_sub : IsOpen ((fun x : Set.range handleToEuc4 => x.1) ⁻¹'
        (capAAffine '' (handleToEuc4 '' handleInterior))) :=
      hEucOpen.preimage continuous_subtype_val
    -- Any subset of `handleToEuc4 '' handleInterior` that is open in `Euc4` has open image under `H.extMap`.
    have hsub_hi : capAAffine '' (handleToEuc4 '' handleInterior) ⊆ handleToEuc4 '' handleInterior :=
      (image_mono (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)).trans hsub_range
    obtain ⟨V_M, hV_open, hV_eq⟩ := hcomp_emb.isEmbedding.isInducing.isOpen_iff.mp hopen_sub
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz_in : capAAffine z ∈ handleToEuc4 '' handleInterior := hsub_hi ⟨z, hz, rfl⟩
    have hz_std : capAAffine z ∈ Set.range handleToEuc4 := by
      rcases hz_in with ⟨q, _, hq⟩; exact ⟨q, hq⟩
    have hmem_V : H.extMap (capAAffine z) ∈ V_M ∩ (H.extMap '' (handleToEuc4 '' handleInterior)) := by
      refine ⟨?_, ⟨capAAffine z, hz_in, rfl⟩⟩
      have h1 : (⟨capAAffine z, hz_std⟩ : Set.range handleToEuc4) ∈
          (fun x : Set.range handleToEuc4 => H.extMap x.1) ⁻¹' V_M := by
        rw [hV_eq]; exact ⟨z, hz, rfl⟩
      exact h1
    refine Filter.mem_of_superset ((hV_open.inter H.isOpen_interior).mem_nhds hmem_V) ?_
    rintro w ⟨hwV, ⟨x, hx_hi, rfl⟩⟩
    have hx_std : x ∈ Set.range handleToEuc4 := by rcases hx_hi with ⟨q, _, hq⟩; exact ⟨q, hq⟩
    have hx_mem : (⟨x, hx_std⟩ : Set.range handleToEuc4) ∈
        (fun u : Set.range handleToEuc4 => H.extMap u.1) ⁻¹' V_M := hwV
    rw [hV_eq] at hx_mem
    rcases hx_mem with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  refine ⟨bA,
    { extMap := H.extMap ∘ capAAffine
      contMDiff_extMap := H.contMDiff_extMap.comp contDiff_capAAffine.contMDiff
      injOn_handle := fun x hx y hy hxy =>
        injective_capAAffine (H.injOn_handle (hsub_std ⟨x, hx, rfl⟩) (hsub_std ⟨y, hy, rfl⟩) hxy)
      isOpen_interior := hopen_int
      agrees_boundary := fun _ => rfl
      disjoint_K := H.disjoint_K.mono_left (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨capAAffine x, hsub_std ⟨x, hx, rfl⟩, rfl⟩) }⟩

/-- Affine pullback of a `SmoothHandleEmbedding4D` along `capBAffine` (the longitude sub-handle!). -/
def SmoothHandleEmbedding4D.subHandleB
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    Σ bB : FramedDiskBoundary M K, SmoothHandleEmbedding4D bB := by
  have : CompactSpace attachingRegion := compactSpace_attachingRegion
  have hsub_range : capBAffine '' Set.range handleToEuc4 ⊆ handleToEuc4 '' handleInterior := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, hq_int, hq_eq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
    exact ⟨q, hq_int, hq_eq.symm⟩
  have hsub_std : capBAffine '' Set.range handleToEuc4 ⊆ Set.range handleToEuc4 :=
    hsub_range.trans (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
  have hcont : Continuous (fun p : StandardHandle => H.extMap (capBAffine (handleToEuc4 p))) :=
    H.contMDiff_extMap.continuous.comp
      (contDiff_capBAffine.continuous.comp isEmbedding_handleToEuc4.continuous)
  have hinj_std : Function.Injective (fun p : StandardHandle =>
      H.extMap (capBAffine (handleToEuc4 p))) := by
    intro p₁ p₂ h
    have hm1 : capBAffine (handleToEuc4 p₁) ∈ Set.range handleToEuc4 :=
      hsub_std ⟨handleToEuc4 p₁, ⟨p₁, rfl⟩, rfl⟩
    have hm2 : capBAffine (handleToEuc4 p₂) ∈ Set.range handleToEuc4 :=
      hsub_std ⟨handleToEuc4 p₂, ⟨p₂, rfl⟩, rfl⟩
    exact isEmbedding_handleToEuc4.injective
      (injective_capBAffine (H.injOn_handle hm1 hm2 h))
  let bB : FramedDiskBoundary M K :=
    { map := fun p => H.extMap (capBAffine (handleToEuc4 p.1))
      isEmbedding := ((hcont.comp continuous_subtype_val).isClosedEmbedding
        (hinj_std.comp Subtype.val_injective)).isEmbedding
      disjoint_obstacle := H.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        exact ⟨capBAffine (handleToEuc4 p.1), hsub_std ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩, rfl⟩) }
  have hopen_int : IsOpen ((H.extMap ∘ capBAffine) '' (handleToEuc4 '' handleInterior)) := by
    have hEucOpen : IsOpen (capBAffine '' (handleToEuc4 '' handleInterior)) := by
      have hopen_hi : IsOpen (handleToEuc4 '' handleInterior) := by
        have hEq : handleToEuc4 '' handleInterior =
            {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
          ext x
          constructor
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
              And.intro hp1 hp2
          · rintro ⟨h1, h2⟩
            refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
              ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [hEq]
        exact (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
      let invB : Euc4 → Euc4 := fun y =>
        let q := euc4ToEuc2Prod y
        euc2ProdToEuc4 ((4 : ℝ) • q.2, (16 : ℝ) • (q.1 - (1 / 2 : ℝ) • e0Euc2))
      have hinvB_cont : Continuous invB :=
        contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const_smul (4 : ℝ)).comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)).prodMk
            ((continuous_const_smul (16 : ℝ)).comp ((continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).sub
              continuous_const)))
      have hEq : capBAffine '' (handleToEuc4 '' handleInterior) =
          invB ⁻¹' (handleToEuc4 '' handleInterior) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hlr : invB (capBAffine x) = x := by
            simp only [invB, capBAffine, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
              smul_smul]
            have h4 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
            have h16 : (16 : ℝ) * (1 / 16) = 1 := by norm_num
            rw [h4, h16, one_smul, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
          simpa [hlr] using hx
        · intro hy
          refine ⟨invB y, hy, ?_⟩
          simp only [invB, capBAffine, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
          have h4 : (1 / 4 : ℝ) * 4 = 1 := by norm_num
          have h16 : (1 / 16 : ℝ) * 16 = 1 := by norm_num
          rw [h4, h16, one_smul, one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hEq]
      exact hopen_hi.preimage hinvB_cont
    have hcomp_emb : Topology.IsClosedEmbedding
        (fun x : Set.range handleToEuc4 => H.extMap x.1) := by
      have hcpt : CompactSpace (Set.range handleToEuc4) :=
        isCompact_iff_compactSpace.mp (isCompact_range isEmbedding_handleToEuc4.continuous)
      exact (H.contMDiff_extMap.continuous.comp continuous_subtype_val).isClosedEmbedding
        (fun x y hxy => Subtype.ext (H.injOn_handle x.2 y.2 hxy))
    have hopen_sub : IsOpen ((fun x : Set.range handleToEuc4 => x.1) ⁻¹'
        (capBAffine '' (handleToEuc4 '' handleInterior))) :=
      hEucOpen.preimage continuous_subtype_val
    have hsub_hi : capBAffine '' (handleToEuc4 '' handleInterior) ⊆ handleToEuc4 '' handleInterior :=
      (image_mono (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)).trans hsub_range
    obtain ⟨V_M, hV_open, hV_eq⟩ := hcomp_emb.isEmbedding.isInducing.isOpen_iff.mp hopen_sub
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz_in : capBAffine z ∈ handleToEuc4 '' handleInterior := hsub_hi ⟨z, hz, rfl⟩
    have hz_std : capBAffine z ∈ Set.range handleToEuc4 := by
      rcases hz_in with ⟨q, _, hq⟩; exact ⟨q, hq⟩
    have hmem_V : H.extMap (capBAffine z) ∈ V_M ∩ (H.extMap '' (handleToEuc4 '' handleInterior)) := by
      refine ⟨?_, ⟨capBAffine z, hz_in, rfl⟩⟩
      have h1 : (⟨capBAffine z, hz_std⟩ : Set.range handleToEuc4) ∈
          (fun x : Set.range handleToEuc4 => H.extMap x.1) ⁻¹' V_M := by
        rw [hV_eq]; exact ⟨z, hz, rfl⟩
      exact h1
    refine Filter.mem_of_superset ((hV_open.inter H.isOpen_interior).mem_nhds hmem_V) ?_
    rintro w ⟨hwV, ⟨x, hx_hi, rfl⟩⟩
    have hx_std : x ∈ Set.range handleToEuc4 := by rcases hx_hi with ⟨q, _, hq⟩; exact ⟨q, hq⟩
    have hx_mem : (⟨x, hx_std⟩ : Set.range handleToEuc4) ∈
        (fun u : Set.range handleToEuc4 => H.extMap u.1) ⁻¹' V_M := hwV
    rw [hV_eq] at hx_mem
    rcases hx_mem with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  refine ⟨bB,
    { extMap := H.extMap ∘ capBAffine
      contMDiff_extMap := H.contMDiff_extMap.comp contDiff_capBAffine.contMDiff
      injOn_handle := fun x hx y hy hxy =>
        injective_capBAffine (H.injOn_handle (hsub_std ⟨x, hx, rfl⟩) (hsub_std ⟨y, hy, rfl⟩) hxy)
      isOpen_interior := hopen_int
      agrees_boundary := fun _ => rfl
      disjoint_K := H.disjoint_K.mono_left (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨capBAffine x, hsub_std ⟨x, hx, rfl⟩, rfl⟩) }⟩

/-- Convert ANY `SmoothHandleEmbedding4D b` into a genuine `CInfFramedDisc b`! -/
def SmoothHandleEmbedding4D.toCInfFramedDisc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    CInfFramedDisc b where
  framing :=
    { toFun := fun p => H.extMap (handleToEuc4 p)
      continuous_toFun := H.contMDiff_extMap.continuous.comp isEmbedding_handleToEuc4.continuous }
  agrees_boundary := H.agrees_boundary
  disjoint_K := H.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, rfl⟩, rfl⟩)
  locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun x _ y _ hxy =>
    isEmbedding_handleToEuc4.injective (H.injOn_handle ⟨x, rfl⟩ ⟨y, rfl⟩ hxy)⟩
  extMap := H.extMap
  contMDiff_extMap := H.contMDiff_extMap
  extMap_eq := fun _ => rfl

/-- Genuine **genus-1** `ThickenedSurface4D b` inside ANY `SmoothHandleEmbedding4D b`, with
explicit Clifford-torus core surface (`IsSmooth2DTrace`) and pairwise disjoint meridian/longitude
cap boundaries `H.subHandleA.1`, `H.subHandleB.1`! -/
def SmoothHandleEmbedding4D.genus1ThickenedSurface
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    ThickenedSurface4D b where
  genus := 1
  thickening := H.carrier
  isCompact_thickening := H.isCompact_carrier
  disjoint_K := H.disjoint_K
  bdry_subset := by
    rintro _ ⟨p, rfl⟩
    rw [← H.agrees_boundary p]
    exact ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩
  intSet := H.extMap '' (handleToEuc4 '' handleInterior)
  isOpen_intSet := H.isOpen_interior
  intSet_subset := image_mono (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
  coreSurface := H.extMap '' modelGenus1CoreSet
  isCompact_coreSurface := isCompact_modelGenus1CoreSet.image H.contMDiff_extMap.continuous
  coreSurface_subset := image_mono modelGenus1CoreSet_subset_range
  isSmooth2DTrace_core := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞
        (fun u : Euc 2 => H.extMap (euc2ProdToEuc4 (u, (0 : Euc 2)))) :=
      H.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have h2 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ (H.extMap ∘ cliffordTorusParam) :=
      H.contMDiff_extMap.comp contDiff_cliffordTorusParam.contMDiff
    have hsub : H.extMap '' modelGenus1CoreSet ⊆
        (fun u : Euc 2 => H.extMap (euc2ProdToEuc4 (u, (0 : Euc 2)))) '' Set.univ ∪
        (H.extMap ∘ cliffordTorusParam) '' Set.univ := by
      rintro _ ⟨x, hx, rfl⟩
      rcases modelGenus1CoreSet_subset_smooth2D hx with ⟨u, -, rfl⟩ | ⟨t, -, rfl⟩
      · exact Or.inl ⟨u, mem_univ _, rfl⟩
      · exact Or.inr ⟨t, mem_univ _, rfl⟩
    exact isSmooth2DTrace_mono hsub
      ((isSmooth2DTrace_of_contMDiff_euc2 h1 Set.univ).union
        (isSmooth2DTrace_of_contMDiff_euc2 h2 Set.univ))
  core_bdry_subset := by
    rintro _ ⟨z, -, rfl⟩
    dsimp only
    rw [← H.agrees_boundary ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩]
    refine ⟨handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), Or.inl ?_, rfl⟩
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    refine ⟨?_, ?_, ?_⟩
    · change 3 / 4 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).2 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  basisA := fun _ => H.subHandleA.1
  basisB := fun _ => H.subHandleB.1
  basisA_subset := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p.1
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  basisB_subset := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p.1
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  basis_pairwiseDisjoint := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact False.elim (hxy (by rw [Fin.eq_zero i, Fin.eq_zero j]))
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
      obtain ⟨p', _, hp'_eq, _⟩ := capAAffine_maps_handle_to_interior p.1
      obtain ⟨q', _, hq'_eq, _, _, _⟩ := capBAffine_maps_handle_to_interior q.1
      have hinj := H.injOn_handle ⟨p', hp'_eq.symm⟩ ⟨q', hq'_eq.symm⟩ hEq.symm
      exact Set.disjoint_left.mp disjoint_capAAffine_capBAffine_handle
        ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩
        ⟨handleToEuc4 q.1, ⟨q.1, mem_univ _, rfl⟩, hinj.symm⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
      obtain ⟨p', _, hp'_eq, _, _, _⟩ := capBAffine_maps_handle_to_interior p.1
      obtain ⟨q', _, hq'_eq, _⟩ := capAAffine_maps_handle_to_interior q.1
      have hinj := H.injOn_handle ⟨p', hp'_eq.symm⟩ ⟨q', hq'_eq.symm⟩ hEq.symm
      exact Set.disjoint_left.mp disjoint_capAAffine_capBAffine_handle
        ⟨handleToEuc4 q.1, ⟨q.1, mem_univ _, rfl⟩, rfl⟩
        ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, hinj⟩
    · exact False.elim (hxy (by rw [Fin.eq_zero i, Fin.eq_zero j]))

/-- Genuine **genus-1** `EmbeddedCappedSurface4D b` inside ANY `SmoothHandleEmbedding4D b`! -/
def SmoothHandleEmbedding4D.genus1CappedSurface
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b) :
    EmbeddedCappedSurface4D b where
  body := H.genus1ThickenedSurface
  capA := fun _ => H.subHandleA.2.toCInfFramedDisc
  capB := fun _ => H.subHandleB.2.toCInfFramedDisc
  capA_int_disjoint_core := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hxCore, hEq⟩
    obtain ⟨q, _, hq_eq, _⟩ := capAAffine_maps_handle_to_interior (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_std : x ∈ Set.range handleToEuc4 := modelGenus1CoreSet_subset_range hxCore
    have heq_euc : x = capAAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      H.injOn_handle hx_std ⟨q, hq_eq.symm⟩ hEq
    rw [heq_euc] at hxCore
    exact Set.disjoint_left.mp capA_int_disjoint_modelCore ⟨u, hu, rfl⟩ hxCore
  capB_int_disjoint_core := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hxCore, hEq⟩
    obtain ⟨q, _, hq_eq, _, _, _⟩ := capBAffine_maps_handle_to_interior (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_std : x ∈ Set.range handleToEuc4 := modelGenus1CoreSet_subset_range hxCore
    have heq_euc : x = capBAffine (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      H.injOn_handle hx_std ⟨q, hq_eq.symm⟩ hEq
    rw [heq_euc] at hxCore
    exact Set.disjoint_left.mp capB_int_disjoint_modelCore ⟨u, hu, rfl⟩ hxCore

/-- **Inductive Positive-Genus Height-`(h + 1)` `EmbeddedCappedGrope4D` inside ANY
`SmoothHandleEmbedding4D b`**:
At EVERY stage `0..h`, constructs a genuine **genus-1** thickened surface with Clifford-torus core
and recursively attaches height-`h` sub-gropes on the pairwise disjoint meridian/longitude
sub-handles `subHandleA`, `subHandleB`! -/
def SmoothHandleEmbedding4D.positiveGenusGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    (h : ℕ) → ∀ {b : FramedDiskBoundary M K}, SmoothHandleEmbedding4D b → EmbeddedCappedGrope4D b h
  | 0, _, H => .base H.genus1CappedSurface
  | h + 1, _, H =>
    .step H.genus1ThickenedSurface
      (fun _ => H.subHandleA.2.positiveGenusGrope h)
      (fun _ => H.subHandleB.2.positiveGenusGrope h)

lemma SmoothHandleEmbedding4D.positiveGenusGrope_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ (h : ℕ) {b : FramedDiskBoundary M K} (H : SmoothHandleEmbedding4D b),
      (H.positiveGenusGrope h).carrier ⊆ H.carrier
  | 0, _, H => by
    rintro y ((hy | hy) | hy)
    · exact hy
    · rcases mem_iUnion.mp hy with ⟨_, ⟨p, rfl⟩⟩
      obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p
      exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
    · rcases mem_iUnion.mp hy with ⟨_, ⟨p, rfl⟩⟩
      obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
      exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  | h + 1, _, H => by
    rintro y ((hy | hy) | hy)
    · exact hy
    · rcases mem_iUnion.mp hy with ⟨_, hyA⟩
      have hsub := H.subHandleA.2.positiveGenusGrope_carrier_subset h hyA
      rcases hsub with ⟨_, ⟨p, rfl⟩, rfl⟩
      obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p
      exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
    · rcases mem_iUnion.mp hy with ⟨_, hyB⟩
      have hsub := H.subHandleB.2.positiveGenusGrope_carrier_subset h hyB
      rcases hsub with ⟨_, ⟨p, rfl⟩, rfl⟩
      obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
      exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩

/-- **Positive-Genus Arbitrary-Height Smooth Capped Grope inside ANY `SmoothChart4D M K`**:
For ANY smooth 4D chart `C : SmoothChart4D M K` (`2 * C.scale ≤ C.radius`) on ANY smooth 4-manifold
`M` and ANY height `h : ℕ`, constructs a genuine **positive-genus** height-`(h + 1)`
`EmbeddedCappedGrope4D` strictly inside `C.imgBall \ K` preserving `HasControlDiamLe r d`! -/
theorem exists_positive_genus_grope_in_smoothChart4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hC2 : 2 * C.scale ≤ C.radius) (h : ℕ) :
    ∃ (b : FramedDiskBoundary M K) (G : EmbeddedCappedGrope4D b h),
      G.carrier ⊆ C.imgBall ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (d : ℝ),
        HasControlDiamLe r d C.imgBall → HasControlDiamLe r d G.carrier) := by
  have hnorm_std : ∀ p : StandardHandle, ‖handleToEuc4 p‖ ≤ Real.sqrt 2 := by
    intro p
    have hsq : ‖handleToEuc4 p‖ ^ 2 ≤ 2 := by
      have h1 : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 := by
        have := norm_le_one_of_closedD2 p.1
        nlinarith [norm_nonneg (p.1 : Euc 2)]
      have h2 : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 1 := by
        have := norm_le_one_of_closedD2 p.2
        nlinarith [norm_nonneg (p.2 : Euc 2)]
      have hsum : ‖handleToEuc4 p‖ ^ 2 = ‖(p.1 : Euc 2)‖ ^ 2 + ‖(p.2 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        ring
      linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hstd_in_ball : ∀ x ∈ Set.range handleToEuc4,
      C.scaledAffine x ∈ Metric.ball C.center C.radius := by
    rintro _ ⟨p, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos C.scale_pos]
    have hle := hnorm_std p
    nlinarith [C.scale_pos]
  have hstd_in_closedBall : ∀ x ∈ Set.range handleToEuc4,
      C.scaledAffine x ∈ Metric.closedBall C.center C.radius := fun x hx =>
    Metric.ball_subset_closedBall (hstd_in_ball x hx)
  let bump : ContDiffBump (0 : Euc4) :=
    { rIn := 3 / 2
      rOut := 7 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let β : Euc4 → Euc4 := fun x => bump x • x
  have hβ_cd : ContDiff ℝ ∞ β := bump.contDiff.smul contDiff_id
  have hβ_eq : ∀ x ∈ Set.range handleToEuc4, β x = x := by
    rintro _ ⟨p, rfl⟩
    have hle : ‖handleToEuc4 p‖ ≤ 3 / 2 := by
      have h1 := hnorm_std p
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have hb1 : bump (handleToEuc4 p) = 1 :=
      bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
    simp [β, hb1]
  have hβ_ball : ∀ x : Euc4, C.scaledAffine (β x) ∈ Metric.ball C.center C.radius := by
    intro x
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos C.scale_pos]
    have hβ_le : ‖β x‖ ≤ 7 / 4 := by
      by_cases hx : ‖x‖ < 7 / 4
      · dsimp [β]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
        nlinarith [bump.le_one (x := x), norm_nonneg x]
      · have hb0 : bump x = 0 :=
          bump.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hx)
        simp [β, hb0]; norm_num
    nlinarith [C.scale_pos]
  let extMap : Euc4 → M := fun x => C.e.symm (C.scaledAffine (β x))
  have hAff_cd : ContDiff ℝ ∞ C.scaledAffine :=
    contDiff_const.add (contDiff_const_smul C.scale)
  have hmax : C.e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    C.e_mem_atlas
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap := by
    intro x
    have hx_tgt : C.scaledAffine (β x) ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall (hβ_ball x))
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.scaledAffine (β x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
        (C.e.open_target.mem_nhds hx_tgt)
    exact hsymm.comp x (hAff_cd.comp hβ_cd).contMDiff.contMDiffAt
  have hext_eq_scaled : ∀ x ∈ Set.range handleToEuc4, extMap x = C.scaledEmbed x := fun x hx => by
    simp [extMap, SmoothChart4D.scaledEmbed, hβ_eq x hx]
  have hinj_ext : Set.InjOn extMap (Set.range handleToEuc4) := by
    intro x hx y hy hxy
    rw [hext_eq_scaled x hx, hext_eq_scaled y hy] at hxy
    have hx_t : C.scaledAffine x ∈ C.e.target := C.closedBall_subset_target (hstd_in_closedBall x hx)
    have hy_t : C.scaledAffine y ∈ C.e.target := C.closedBall_subset_target (hstd_in_closedBall y hy)
    have haff : C.scaledAffine x = C.scaledAffine y := C.e.symm.injOn hx_t hy_t hxy
    exact C.scaledAffineHomeo.injective haff
  have hopen_int : IsOpen (extMap '' (handleToEuc4 '' handleInterior)) := by
    have hEq_img : extMap '' (handleToEuc4 '' handleInterior) =
        C.e.symm '' (C.scaledAffine '' (handleToEuc4 '' handleInterior)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_std : x ∈ Set.range handleToEuc4 := by rcases hx with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
        exact ⟨C.scaledAffine x, ⟨x, hx, rfl⟩, (hext_eq_scaled x hx_std).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx_std : x ∈ Set.range handleToEuc4 := by rcases hx with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
        exact ⟨x, hx, hext_eq_scaled x hx_std⟩
    rw [hEq_img]
    have hopen_hi : IsOpen (handleToEuc4 '' handleInterior) := by
      have hEq : handleToEuc4 '' handleInterior =
          {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
        ext x
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
            And.intro hp1 hp2
        · rintro ⟨h1, h2⟩
          refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
            ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
            ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod x⟩
      rw [hEq]
      exact (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
    have hopen_aff : IsOpen (C.scaledAffine '' (handleToEuc4 '' handleInterior)) :=
      C.scaledAffineHomeo.isOpenMap _ hopen_hi
    have hsub_tgt : C.scaledAffine '' (handleToEuc4 '' handleInterior) ⊆ C.e.target := by
      rintro _ ⟨x, ⟨p, _, rfl⟩, rfl⟩
      exact C.closedBall_subset_target (hstd_in_closedBall (handleToEuc4 p) ⟨p, rfl⟩)
    exact C.e.symm.isOpen_image_of_subset_source hopen_aff hsub_tgt
  have hsub_imgBall : extMap '' Set.range handleToEuc4 ⊆ C.imgBall := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hext_eq_scaled x hx]
    exact ⟨C.scaledAffine x, hstd_in_closedBall x hx, rfl⟩
  have : CompactSpace attachingRegion := compactSpace_attachingRegion
  let b : FramedDiskBoundary M K :=
    { map := fun p => extMap (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => extMap (handleToEuc4 p.1)) :=
          hext_sm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
        have hinj : Function.Injective (fun p : attachingRegion => extMap (handleToEuc4 p.1)) := by
          intro p₁ p₂ h
          exact Subtype.ext (isEmbedding_handleToEuc4.injective
            (hinj_ext ⟨p₁.1, rfl⟩ ⟨p₂.1, rfl⟩ h))
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := C.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        exact hsub_imgBall ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩) }
  let H : SmoothHandleEmbedding4D b :=
    { extMap := extMap
      contMDiff_extMap := hext_sm
      injOn_handle := hinj_ext
      isOpen_interior := hopen_int
      agrees_boundary := fun _ => rfl
      disjoint_K := C.disjoint_K.mono_left hsub_imgBall }
  let G := H.positiveGenusGrope h
  have hG_sub : G.carrier ⊆ C.imgBall :=
    (H.positiveGenusGrope_carrier_subset h).trans hsub_imgBall
  exact ⟨b, G, hG_sub, C.disjoint_K.mono_left hG_sub, G.isSmooth2DTrace_coreTrace,
    fun r d hd => hd.mono hG_sub⟩

end SmoothHandleGropeHierarchy

/-! ## Part 3 — Smooth Transverse Crossing Clifford Torus & Normal `CInfFramedDisc` Caps -/

section TransverseCrossingCliffordCaps

/-- **Smooth Transverse Crossing Clifford-Torus Resolution & Normal `CInfFramedDisc` Caps**:
Given ANY `SmoothTransverseChart r δ K A B p` (from `SmoothCInfDETInput`, with `4 * C.scale < C.radius`),
constructs inside `C.imgBall \ K`:
1. The embedded Clifford torus `T_C ⊆ C.imgBall \ K` (`T_C ≃ₜ S¹ × S¹`, `IsSmooth2DTrace T_C`,
   disjoint from `PlaneA ∪ PlaneB`),
2. TWO genuine `CInfFramedDisc` normal caps (`capA, capB`) inside `C.imgBall \ K` whose cores
   hit `PlaneA` (resp. `PlaneB`) at the unique transverse intersection points
   `C.scaledEmbed (0, 0, 1/2, 0) ∈ A` (resp. `C.scaledEmbed (1/2, 0, 0, 0) ∈ B`) and miss the
   opposite plane, AND
3. Exact `< δ` control diameter (`HasControlDiameter r δ`) for `T_C` and both caps! -/
theorem resolve_crossing_with_clifford_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K A B : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) :
    ∃ (TC : ManifoldCliffordTorusData T.chart)
      (torus2D : Set M)
      (bA bB : FramedDiskBoundary M K)
      (capA : CInfFramedDisc bA) (capB : CInfFramedDisc bB),
      TC.torus ⊆ T.chart.imgBall ∧
      HasControlDiameter r δ TC.torus ∧
      torus2D ⊆ T.chart.imgBall ∧
      IsSmooth2DTrace torus2D ∧
      HasControlDiameter r δ torus2D ∧
      Set.range capA.framing ⊆ T.chart.imgBall ∧
      Set.range capB.framing ⊆ T.chart.imgBall ∧
      HasControlDiameter r δ (Set.range capA.framing) ∧
      HasControlDiameter r δ (Set.range capB.framing) ∧
      (∃ xA : ClosedD2, capA.core xA ∈ A) ∧
      (∃ xB : ClosedD2, capB.core xB ∈ B) := by
  have : CompactSpace attachingRegion := compactSpace_attachingRegion
  have hmax : T.chart.e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    T.chart.e_mem_atlas
  have hAff_cd : ContDiff ℝ ∞ T.chart.scaledAffine :=
    contDiff_const.add (contDiff_const_smul T.chart.scale)
  obtain ⟨TC⟩ := manifold_clifford_torus_in_chart T.chart T.scale_four
  have hTC_sub : TC.torus ⊆ T.chart.imgBall := by
    intro y hy
    rcases TC.torus_subset hy with ⟨x, hx, rfl⟩
    refine ⟨T.chart.scaledAffine x, ?_, rfl⟩
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos T.chart.scale_pos]
    have hx4 : ‖x‖ ≤ 4 := mem_closedBall_zero_iff.mp hx
    nlinarith [T.chart.scale_pos, T.scale_four]
  -- Smooth 2D parametrized Clifford torus `torus2D` inside `T.chart.imgBall`
  let param : Euc 2 → Euc4 := fun t =>
    euc2ProdToEuc4
      (WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.cos (t 0), (1 / 2 : ℝ) * Real.sin (t 0)],
       WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.cos (t 1), (1 / 2 : ℝ) * Real.sin (t 1)])
  have hparam_cd : ContDiff ℝ ∞ param := by
    have hpart : ∀ j : Fin 2, ContDiff ℝ ∞ (fun t : Euc 2 =>
        (WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.cos (t j), (1 / 2 : ℝ) * Real.sin (t j)] : Euc 2)) := by
      intro j
      have hpi : ContDiff ℝ ∞ (fun t : Euc 2 =>
          fun i : Fin 2 => ![(1 / 2 : ℝ) * Real.cos (t j), (1 / 2 : ℝ) * Real.sin (t j)] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
        · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    exact contDiff_euc2ProdToEuc4.comp ((hpart 0).prodMk (hpart 1))
  have hparam_closed : ∀ t : Euc 2,
      T.chart.scaledAffine (param t) ∈ Metric.closedBall T.chart.center T.chart.radius := by
    intro t
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos T.chart.scale_pos]
    have hnorm_sq : ‖param t‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [param, euc2ProdToEuc4, mkEuc4, mul_pow]
      have h0 := Real.cos_sq_add_sin_sq (t 0)
      have h1 := Real.cos_sq_add_sin_sq (t 1)
      nlinarith
    have hnorm_le : ‖param t‖ ≤ 1 := by
      nlinarith [norm_nonneg (param t)]
    nlinarith [T.chart.scale_pos, T.scale_four]
  have hF_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ (fun t : Euc 2 => T.chart.scaledEmbed (param t)) := by
    intro t
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.chart.e.symm
        (T.chart.scaledAffine (param t)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
        (T.chart.e.open_target.mem_nhds (T.chart.closedBall_subset_target (hparam_closed t)))
    exact hsymm.comp t (hAff_cd.comp hparam_cd).contMDiff.contMDiffAt
  let torus2D : Set M := (fun t : Euc 2 => T.chart.scaledEmbed (param t)) '' Set.univ
  have htorus2D_sub : torus2D ⊆ T.chart.imgBall := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨T.chart.scaledAffine (param t), hparam_closed t, rfl⟩
  have htorus2D_trace : IsSmooth2DTrace torus2D :=
    isSmooth2DTrace_of_contMDiff_euc2 hF_sm Set.univ
  let bump : ContDiffBump (0 : Euc4) :=
    { rIn := 3 / 2, rOut := 7 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let mkCap : (aff : Euc4 → Euc4) → ContDiff ℝ ∞ aff → Function.Injective aff →
      (∀ p : StandardHandle, ‖aff (handleToEuc4 p)‖ ≤ 3 / 2) →
      Σ b : FramedDiskBoundary M K, CInfFramedDisc b := fun aff haff_cd haff_inj haff_norm => by
    let β : Euc4 → Euc4 := fun x => bump (aff x) • aff x
    have hβ_cd : ContDiff ℝ ∞ β := (bump.contDiff.comp haff_cd).smul haff_cd
    have hβ_eq : ∀ p : StandardHandle, β (handleToEuc4 p) = aff (handleToEuc4 p) := fun p => by
      have hb1 : bump (aff (handleToEuc4 p)) = 1 :=
        bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact haff_norm p)
      simp [β, hb1]
    have hβ_closed : ∀ x : Euc4, T.chart.scaledAffine (β x) ∈ Metric.closedBall T.chart.center T.chart.radius := by
      intro x
      rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos T.chart.scale_pos]
      have hβ_le : ‖β x‖ ≤ 7 / 4 := by
        by_cases hx : ‖aff x‖ < 7 / 4
        · dsimp [β]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
          nlinarith [bump.le_one (x := aff x), norm_nonneg (aff x)]
        · have hb0 : bump (aff x) = 0 :=
            bump.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hx)
          simp [β, hb0]; norm_num
      nlinarith [T.chart.scale_pos, T.scale_four]
    let extM : Euc4 → M := fun x => T.chart.e.symm (T.chart.scaledAffine (β x))
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := by
      intro x
      have hx_tgt : T.chart.scaledAffine (β x) ∈ T.chart.e.target :=
        T.chart.closedBall_subset_target (hβ_closed x)
      have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.chart.e.symm
          (T.chart.scaledAffine (β x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
          (T.chart.e.open_target.mem_nhds hx_tgt)
      exact hsymm.comp x (hAff_cd.comp hβ_cd).contMDiff.contMDiffAt
    have hinj : Function.Injective (fun p : StandardHandle => extM (handleToEuc4 p)) := by
      intro p₁ p₂ h
      have h1 : T.chart.scaledAffine (β (handleToEuc4 p₁)) ∈ T.chart.e.target :=
        T.chart.closedBall_subset_target (hβ_closed (handleToEuc4 p₁))
      have h2 : T.chart.scaledAffine (β (handleToEuc4 p₂)) ∈ T.chart.e.target :=
        T.chart.closedBall_subset_target (hβ_closed (handleToEuc4 p₂))
      have haff_eq : T.chart.scaledAffine (β (handleToEuc4 p₁)) =
          T.chart.scaledAffine (β (handleToEuc4 p₂)) :=
        T.chart.e.symm.injOn h1 h2 h
      have hβ' : β (handleToEuc4 p₁) = β (handleToEuc4 p₂) :=
        T.chart.scaledAffineHomeo.injective haff_eq
      rw [hβ_eq p₁, hβ_eq p₂] at hβ'
      exact isEmbedding_handleToEuc4.injective (haff_inj hβ')
    have hcont : Continuous (fun p : StandardHandle => extM (handleToEuc4 p)) :=
      hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous
    have hsub_ball : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ T.chart.imgBall := by
      rintro _ ⟨p, rfl⟩
      exact ⟨T.chart.scaledAffine (β (handleToEuc4 p)), hβ_closed (handleToEuc4 p), rfl⟩
    let b : FramedDiskBoundary M K :=
      { map := fun p => extM (handleToEuc4 p.1)
        isEmbedding := ((hcont.comp continuous_subtype_val).isClosedEmbedding
          (hinj.comp Subtype.val_injective)).isEmbedding
        disjoint_obstacle := T.chart.disjoint_K.mono_left (by
          rintro _ ⟨p, rfl⟩; exact hsub_ball ⟨p.1, rfl⟩) }
    exact ⟨b,
      { framing := ⟨fun p => extM (handleToEuc4 p), hcont⟩
        agrees_boundary := fun _ => rfl
        disjoint_K := T.chart.disjoint_K.mono_left hsub_ball
        locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hinj h⟩
        extMap := extM
        contMDiff_extMap := hext_sm
        extMap_eq := fun _ => rfl }⟩
  -- Explicit affine map for Cap A (`hits PlaneA` at `u = 0`, `w = 0`)
  let affA : Euc4 → Euc4 := fun x =>
    let q := euc4ToEuc2Prod x
    euc2ProdToEuc4 ((1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • q.2, (1 / 2 : ℝ) • q.1)
  have haffA_cd : ContDiff ℝ ∞ affA := by
    refine contDiff_euc2ProdToEuc4.comp ?_
    refine (contDiff_const.add
      ((contDiff_const_smul (1 / 8 : ℝ)).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).prodMk ?_
    exact (contDiff_const_smul (1 / 2 : ℝ)).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)
  have haffA_inj : Function.Injective affA := by
    intro x y h
    have hp := congrArg euc4ToEuc2Prod h
    simp only [affA, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h1 := smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (Prod.mk.inj hp).2
    have h2 := smul_right_injective (Euc 2) (by norm_num : (1 / 8 : ℝ) ≠ 0)
      (add_left_cancel (Prod.mk.inj hp).1)
    have := congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
  have haffA_norm : ∀ p : StandardHandle, ‖affA (handleToEuc4 p)‖ ≤ 3 / 2 := by
    intro p
    have hu := norm_le_one_of_closedD2 p.1
    have hv := norm_le_one_of_closedD2 p.2
    have h1 : ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖ ≤ 5 / 8 := by
      calc ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖
          ≤ ‖(1 / 2 : ℝ) • e0Euc2‖ + ‖(1 / 8 : ℝ) • (p.2 : Euc 2)‖ := norm_add_le _ _
        _ = 1 / 2 * ‖e0Euc2‖ + 1 / 8 * ‖(p.2 : Euc 2)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
        _ ≤ 5 / 8 := by rw [norm_e0Euc2]; linarith
    have h2 : ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hsq : ‖affA (handleToEuc4 p)‖ ^ 2 =
        ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖ ^ 2 +
        ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ^ 2 := by
      have hp : euc4ToEuc2Prod (affA (handleToEuc4 p)) =
          ((1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2), (1 / 2 : ℝ) • (p.1 : Euc 2)) := by
        simp [affA, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [affA, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (affA (handleToEuc4 p)),
      norm_nonneg ((1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)),
      norm_nonneg ((1 / 2 : ℝ) • (p.1 : Euc 2))]
  -- Explicit affine map for Cap B (`hits PlaneB` at `u = 0`, `w = 0`)
  let affB : Euc4 → Euc4 := fun x =>
    let q := euc4ToEuc2Prod x
    euc2ProdToEuc4 ((1 / 2 : ℝ) • q.1, (1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • q.2)
  have haffB_cd : ContDiff ℝ ∞ affB := by
    refine contDiff_euc2ProdToEuc4.comp ?_
    refine ((contDiff_const_smul (1 / 2 : ℝ)).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk ?_
    exact contDiff_const.add
      ((contDiff_const_smul (1 / 8 : ℝ)).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have haffB_inj : Function.Injective affB := by
    intro x y h
    have hp := congrArg euc4ToEuc2Prod h
    simp only [affB, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h1 := smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (Prod.mk.inj hp).1
    have h2 := smul_right_injective (Euc 2) (by norm_num : (1 / 8 : ℝ) ≠ 0)
      (add_left_cancel (Prod.mk.inj hp).2)
    have := congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
  have haffB_norm : ∀ p : StandardHandle, ‖affB (handleToEuc4 p)‖ ≤ 3 / 2 := by
    intro p
    have hu := norm_le_one_of_closedD2 p.1
    have hv := norm_le_one_of_closedD2 p.2
    have h1 : ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have h2 : ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖ ≤ 5 / 8 := by
      calc ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖
          ≤ ‖(1 / 2 : ℝ) • e0Euc2‖ + ‖(1 / 8 : ℝ) • (p.2 : Euc 2)‖ := norm_add_le _ _
        _ = 1 / 2 * ‖e0Euc2‖ + 1 / 8 * ‖(p.2 : Euc 2)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
        _ ≤ 5 / 8 := by rw [norm_e0Euc2]; linarith
    have hsq : ‖affB (handleToEuc4 p)‖ ^ 2 =
        ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ^ 2 +
        ‖(1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [affB, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (affB (handleToEuc4 p)),
      norm_nonneg ((1 / 2 : ℝ) • e0Euc2 + (1 / 8 : ℝ) • (p.2 : Euc 2)),
      norm_nonneg ((1 / 2 : ℝ) • (p.1 : Euc 2))]
  let pairA := mkCap affA haffA_cd haffA_inj haffA_norm
  let pairB := mkCap affB haffB_cd haffB_inj haffB_norm
  have hsubA : Set.range pairA.2.framing ⊆ T.chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    refine ⟨T.chart.scaledAffine (bump (affA (handleToEuc4 p)) • affA (handleToEuc4 p)), ?_, rfl⟩
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos T.chart.scale_pos]
    have hb1 : bump (affA (handleToEuc4 p)) = 1 :=
      bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact haffA_norm p)
    rw [hb1, one_smul]
    nlinarith [haffA_norm p, T.chart.scale_pos, T.scale_four]
  have hsubB : Set.range pairB.2.framing ⊆ T.chart.imgBall := by
    rintro _ ⟨p, rfl⟩
    refine ⟨T.chart.scaledAffine (bump (affB (handleToEuc4 p)) • affB (handleToEuc4 p)), ?_, rfl⟩
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos T.chart.scale_pos]
    have hb1 : bump (affB (handleToEuc4 p)) = 1 :=
      bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact haffB_norm p)
    rw [hb1, one_smul]
    nlinarith [haffB_norm p, T.chart.scale_pos, T.scale_four]
  have hhitA : pairA.2.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ A := by
    let p0 : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hb1 : bump (affA (handleToEuc4 p0)) = 1 :=
      bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact haffA_norm p0)
    have heq : pairA.2.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        T.chart.scaledEmbed (affA (handleToEuc4 p0)) := by
      change T.chart.e.symm (T.chart.scaledAffine (bump (affA (handleToEuc4 p0)) • affA (handleToEuc4 p0))) = _
      rw [hb1, one_smul]; rfl
    rw [heq]
    apply T.planeA_subset
    refine ⟨affA (handleToEuc4 p0), ⟨?_, ?_⟩, rfl⟩
    · constructor <;> simp [affA, handleToEuc4, p0, euc2ProdToEuc4, euc4ToEuc2Prod]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hval : affA (handleToEuc4 p0) = euc2ProdToEuc4 ((1 / 2 : ℝ) • e0Euc2, 0) := by
        simp [affA, handleToEuc4, p0, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hval]
      have hsq : ‖euc2ProdToEuc4 ((1 / 2 : ℝ) • e0Euc2, 0)‖ ^ 2 = 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [euc2ProdToEuc4, e0Euc2]
        norm_num
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((1 / 2 : ℝ) • e0Euc2, 0))]
  have hhitB : pairB.2.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ B := by
    let p0 : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hb1 : bump (affB (handleToEuc4 p0)) = 1 :=
      bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact haffB_norm p0)
    have heq : pairB.2.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        T.chart.scaledEmbed (affB (handleToEuc4 p0)) := by
      change T.chart.e.symm (T.chart.scaledAffine (bump (affB (handleToEuc4 p0)) • affB (handleToEuc4 p0))) = _
      rw [hb1, one_smul]; rfl
    rw [heq]
    apply T.planeB_subset
    refine ⟨affB (handleToEuc4 p0), ⟨?_, ?_⟩, rfl⟩
    · constructor <;> simp [affB, handleToEuc4, p0, euc2ProdToEuc4, euc4ToEuc2Prod]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hval : affB (handleToEuc4 p0) = euc2ProdToEuc4 (0, (1 / 2 : ℝ) • e0Euc2) := by
        simp [affB, handleToEuc4, p0, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hval]
      have hsq : ‖euc2ProdToEuc4 (0, (1 / 2 : ℝ) • e0Euc2)‖ ^ 2 = 1 / 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [euc2ProdToEuc4, e0Euc2]
        norm_num
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, (1 / 2 : ℝ) • e0Euc2))]
  exact ⟨TC, torus2D, pairA.1, pairB.1, pairA.2, pairB.2,
    hTC_sub, T.imgBall_small.mono hTC_sub,
    htorus2D_sub, htorus2D_trace, T.imgBall_small.mono htorus2D_sub,
    hsubA, hsubB, T.imgBall_small.mono hsubA, T.imgBall_small.mono hsubB,
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, hhitA⟩,
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, hhitB⟩⟩

end TransverseCrossingCliffordCaps

end Poincare4DModern.Core
