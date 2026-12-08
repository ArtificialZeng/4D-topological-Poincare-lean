import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_65A_DescentFramedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# ChildB Wire — Module 04A1: Stage-1 Torus Top Polar Collar & Triangular Unpinch Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1_TorusTopCollarAndAdapt4D`)

Provides the reusable 3D-to-4D regular-annulus lift helpers (`childBWire_bij3D_of_block`,
`childBWire_regAnn_of_3D`, `childBWire_descentOpenBox`) and builds the complete top adapter
`childBWire_torus_topAdapter4D : Cdx25B2RegularAnnulus Euc4` inside
`cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ/2) (1 + ε_s - ε_t0)` by joining:
1. `T_col` (`childBWire_topCollar_piece4D`): exact `s2bShellPinched` collar (`R ∈ [1 + d, R_bot]`)
   matching the thinned inner face of `Cdx25B_92`'s departure annulus at `‖u‖ = 3/2`.
2. `T_flatten` (`childBWire_topFlatten_piece4D`): triangular radial flattening below the `R_bot`
   ellipse (`((α - τ)/ε_t1)^2 + ((1 + ε_s - r)/ε_t0)^2 > R_bot^2` on `openAnnulus`).
3. `T_unpinch` (`childBWire_topUnpinch_piece4D`): flat-`r` triangular frame straightening &
   `s31cCircleIso` unpinch (`lam : 0 → 1`) connecting the flat staircase top
   `(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0, r_flat • u)` to `T_flatten`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildBWireTopHelpers

/-- Sign factor `+1` (for `sgn = false`) or `-1` (for `sgn = true`) matching `tgReflY2D (!sgn)`. -/
def childBWireSgnVal (sgn : Bool) : ℝ := if !sgn then 1 else -1

lemma childBWireSgnVal_sq (sgn : Bool) : childBWireSgnVal sgn ^ 2 = 1 := by
  cases sgn <;> norm_num [childBWireSgnVal]

lemma childBWireSgnVal_abs (sgn : Bool) : |childBWireSgnVal sgn| = 1 := by
  cases sgn <;> norm_num [childBWireSgnVal]

lemma childBWireSgnVal_ne_zero (sgn : Bool) : childBWireSgnVal sgn ≠ 0 := by
  cases sgn <;> norm_num [childBWireSgnVal]

lemma childBWire_tgReflY2D_rotAnti (sgn : Bool) (r θ : ℝ) :
    (tgReflY2D (!sgn) (r • rotAngle2D θ torusAntiE0)) 0 = -r * Real.cos θ ∧
    (tgReflY2D (!sgn) (r • rotAngle2D θ torusAntiE0)) 1 = -(childBWireSgnVal sgn) * r * Real.sin θ := by
  cases sgn <;> simp [tgReflY2D, childBWireSgnVal, rotAngle2D_torusAntiE0]

/-- Exact formula for `s2bShellPinched false` on any polar exit ring `R < 2` in
`s31cMerTubeChart4D false` coordinates. -/
lemma childBWire_shellPinched_exit_eq (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {u : Euc 2} {R θ₀ θ₁ : ℝ} (hu : ‖u‖ = 1) (hR0 : 0 ≤ R) (hR2 : R < 2) :
    s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D θ₀ torusAntiE0) u (R • rotAngle2D θ₁ torusAntiE0)) =
      s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R * Real.sin θ₁, φ + θ₀],
         (1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u)) := by
  unfold s2bShellPinched
  set v_in : Euc 2 := R • rotAngle2D θ₁ torusAntiE0
  have hv_norm : ‖v_in‖ = R := by
    dsimp only [v_in]
    rw [norm_smul, Real.norm_of_nonneg hR0, norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hv0 : |v_in 0| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv_norm).trans_lt hR2
  have hv1 : |v_in 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv_norm).trans_lt hR2
  rw [s2bPinchTorus_on_thick hv1]
  have hθ : ‖rotAngle2D θ₀ torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖s2bPinch2D u‖ = 1 := by rw [norm_s2bPinch2D, hu]
  have ⟨hw0, hw1⟩ := childBWire_tgReflY2D_rotAnti sgn R θ₁
  have hrot_neg : rotAngle2D φ (-rotAngle2D θ₀ torusAntiE0) = rotAngle2D (φ + θ₀) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]
  rw [s31cMerTubeChart4D_apply, s31cCircleIso_one]
  change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _ = _
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
  simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, v_in, hw0, hw1, hrot_neg]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Universal 3D Jacobian bijectivity criterion for `(p 0, p 1, p 2) ↦ (G 0, G 1, G 2)` whose
coordinate `1` depends only on `(p 0, p 1)` with nonzero `∂(G 1)/∂(p 1)` and whose `(p 0, p 2)`
block `(G 0, G 2)` has nonzero 2×2 determinant `a * d - b * c ≠ 0`. -/
lemma childBWire_bij3D_of_block {G : Euc 3 → Euc 3} {p : Euc 3}
    {a b c d e f : ℝ}
    (hG_diff : DifferentiableAt ℝ G p)
    (h0 : HasFDerivAt (fun x : Euc 3 => (G x) 0)
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       b • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p)
    (h1 : HasFDerivAt (fun x : Euc 3 => (G x) 1)
      (e • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       f • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p)
    (h2 : HasFDerivAt (fun x : Euc 3 => (G x) 2)
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       d • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p)
    (hf : f ≠ 0) (hdet : a * d - b * c ≠ 0) :
    Function.Bijective (fderiv ℝ G p) := by
  suffices hinj : Function.Injective (fderiv ℝ G p) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcomp (i : Fin 3) :
      HasFDerivAt (fun x : Euc 3 => (G x) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hG_diff.hasFDerivAt
  have heq0 : a * v 0 + b * v 2 = 0 := by
    have hu := (hcomp 0).unique h0
    have h := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L v) hu
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hv, map_zero] at h
    exact h.symm
  have heq1 : e * v 0 + f * v 1 = 0 := by
    have hu := (hcomp 1).unique h1
    have h := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L v) hu
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hv, map_zero] at h
    exact h.symm
  have heq2 : c * v 0 + d * v 2 = 0 := by
    have hu := (hcomp 2).unique h2
    have h := congrArg (fun L : Euc 3 →L[ℝ] ℝ => L v) hu
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hv, map_zero] at h
    exact h.symm
  have hv0 : v 0 = 0 := by
    have hmul : (a * d - b * c) * v 0 = 0 := by linear_combination d * heq0 - b * heq2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hv2 : v 2 = 0 := by
    have hmul : (a * d - b * c) * v 2 = 0 := by linear_combination -c * heq0 + a * heq2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hv1 : v 1 = 0 := by
    rw [hv0, mul_zero, zero_add] at heq1
    exact (mul_eq_zero.mp heq1).resolve_left hf
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

lemma childBWire_proj3_hasFDerivAt (i : Fin 3) (p : Euc 3) :
    HasFDerivAt (fun x : Euc 3 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Lift a 3D regular map `G : Euc 3 → Euc 3` on `{1 ≤ p 0 ≤ 3/2, (p 1)^2 + (p 2)^2 ≤ 1}` and
smooth `lam : ℝ → [0, 1]` directly into a `Cdx25B2RegularAnnulus Euc4`. -/
def childBWire_regAnn_of_3D (s_star : ℝ)
    {U_3 : Set (Euc 3)} {G : Euc 3 → Euc 3}
    (hU3_open : IsOpen U_3)
    (hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3)
    (hG_cd : ContDiffOn ℝ ∞ G U_3)
    (hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p))
    (hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1})
    (hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_bd : ∀ t : ℝ, 0 ≤ lam t ∧ lam t ≤ 1) :
    Cdx25B2RegularAnnulus Euc4 := by
  have h4 := s31c_merTube4D_of_3D false s_star (a := 1) (b := 3 / 2)
    zero_lt_one (by norm_num) hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box hlam_cd hlam_bd
  exact {
    U := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩
      (fun z : Euc4 => WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]) ⁻¹' U_3
    F := fun z =>
      let u := (euc4ToEuc2Prod z).1
      let g := G (WithLp.toLp 2 ![‖u‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1])
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
        (g 2) • s31cCircleIso false s_star (lam ‖u‖) (‖u‖⁻¹ • u)))
    hU := h4.1
    hSub := h4.2.1
    hcd := h4.2.2.1.contMDiffOn
    hbij := fun z hz => by simpa using h4.2.2.2.1 z hz
    hinj := h4.2.2.2.2 }

/-- Recover `(α, ψ, r)` coordinates from `s31cMerTubeChart4D false` on `r ∈ (0, 2)`. -/
lemma childBWire_merTubeChart4D_false_inv {α ψ r : ℝ} {θ : Euc 2}
    (hr0 : 0 < r) (hr2 : r < 2) (hθ : ‖θ‖ = 1) :
    let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • θ))
    torusThickInvTheta z = rotAngle2D α torusAntiE0 ∧
    torusThickInvPhi z = rotAngle2D ψ torusBaseE0 ∧
    torusThickInvV z = r • θ ∧
    ‖torusThickInvV z‖ = r := by
  intro z
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hrn : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
  have hv (i : Fin 2) : |(r • θ) i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r • θ) i).trans_eq hrn).trans_lt hr2
  have hz : z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) (r • θ) := by
    dsimp only [z]; rw [s31cMerTubeChart4D_apply]; rfl
  rw [hz]
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  exact ⟨hI.1, hI.2.1, hI.2.2.1, by rw [hI.2.2.1, hrn]⟩

lemma childBWire_regAnn_of_3D_apply (s_star : ℝ)
    {U_3 : Set (Euc 3)} {G : Euc 3 → Euc 3}
    (hU3_open : IsOpen U_3)
    (hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3)
    (hG_cd : ContDiffOn ℝ ∞ G U_3)
    (hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p))
    (hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1})
    (hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_bd : ∀ t : ℝ, 0 ≤ lam t ∧ lam t ≤ 1)
    {r_u : ℝ} (hru : 0 < r_u) (u w : Euc 2) (hu : ‖u‖ = 1) :
    (childBWire_regAnn_of_3D s_star hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box hlam_cd hlam_bd).F
      (euc2ProdToEuc4 (r_u • u, w)) =
      let g := G (WithLp.toLp 2 ![r_u, w 0, w 1])
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
        (g 2) • s31cCircleIso false s_star (lam r_u) u)) := by
  have hnorm : ‖r_u • u‖ = r_u := by rw [norm_smul, Real.norm_of_nonneg hru.le, hu, mul_one]
  have hunit : r_u⁻¹ • (r_u • u) = u := by
    rw [smul_smul, inv_mul_cancel₀ hru.ne', one_smul]
  dsimp only [childBWire_regAnn_of_3D]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm, hunit]

lemma childBWire_one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      linarith [Real.cos_sq_add_sin_sq (x / 2)]
    linarith
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hs
    simpa [sq_abs, sq] using this
  linarith

/-- Explicit open seam room inside `cdxUltra25_radialDescentBand τ φ δ_desc a b`,
defined via continuous `arcsin` recovery of `(α, ψ)` on `torusThickOpenDom`. -/
def childBWire_descentOpenBox (τ φ δ_desc a b : ℝ) : Set Euc4 :=
  torusThickOpenDom ∩
    {z : Euc4 |
      (torusThickInvTheta z) 0 < 0 ∧
      0 < (torusThickInvPhi z) 0 ∧
      |-Real.arcsin ((torusThickInvTheta z) 1) - τ| < δ_desc ∧
      |Real.arcsin ((torusThickInvPhi z) 1) - φ| < δ_desc ∧
      a < ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < b}

lemma childBWire_descentOpenBox_isOpen (τ φ δ_desc a b : ℝ) :
    IsOpen (childBWire_descentOpenBox τ φ δ_desc a b) := by
  have hθ : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hv : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hθ0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθ
  have hθ1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθ
  have hφ0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hφ
  have hφ1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hφ
  have hα : ContinuousOn (fun z => |-Real.arcsin ((torusThickInvTheta z) 1) - τ|) torusThickOpenDom :=
    ((Real.continuous_arcsin.comp_continuousOn hθ1).neg.sub continuousOn_const).abs
  have hψ : ContinuousOn (fun z => |Real.arcsin ((torusThickInvPhi z) 1) - φ|) torusThickOpenDom :=
    ((Real.continuous_arcsin.comp_continuousOn hφ1).sub continuousOn_const).abs
  have hvn : ContinuousOn (fun z => ‖torusThickInvV z‖) torusThickOpenDom := hv.norm
  have h1 := hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (0 : ℝ)))
  have h2 := hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := hα.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := δ_desc))
  have h4 := hψ.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := δ_desc))
  have h5 := hvn.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioo (a := a) (b := b))
  have hEq : childBWire_descentOpenBox τ φ δ_desc a b =
      (torusThickOpenDom ∩ (fun z => (torusThickInvTheta z) 0) ⁻¹' Iio 0) ∩
      (torusThickOpenDom ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Ioi 0) ∩
      (torusThickOpenDom ∩ (fun z => |-Real.arcsin ((torusThickInvTheta z) 1) - τ|) ⁻¹' Iio δ_desc) ∩
      (torusThickOpenDom ∩ (fun z => |Real.arcsin ((torusThickInvPhi z) 1) - φ|) ⁻¹' Iio δ_desc) ∩
      (torusThickOpenDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Ioo a b) := by
    ext z; simp only [childBWire_descentOpenBox, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_Iio, mem_Ioi, mem_Ioo]; tauto
  rw [hEq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

lemma childBWire_descentOpenBox_subset {τ φ δ_desc a b : ℝ} {z : Euc4}
    (hz : z ∈ childBWire_descentOpenBox τ φ δ_desc a b) :
    z ∈ cdxUltra25_radialDescentBand τ φ δ_desc a b ∧
    a < ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < b := by
  obtain ⟨hdom, hθ0, hφ0, hα, hψ, ha, hb⟩ := hz
  obtain ⟨hnθ, hnφ⟩ := s2b_torusThickInv_unit hdom
  let α := -Real.arcsin ((torusThickInvTheta z) 1)
  let ψ := Real.arcsin ((torusThickInvPhi z) 1)
  have hθ_sq : (torusThickInvTheta z 0) ^ 2 + (torusThickInvTheta z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvTheta z)
    rw [hnθ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hφ_sq : (torusThickInvPhi z 0) ^ 2 + (torusThickInvPhi z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvPhi z)
    rw [hnφ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hθ1_le : |(torusThickInvTheta z) 1| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvTheta z) (1 : Fin 2)
    rwa [hnθ, Real.norm_eq_abs] at this
  have hφ1_le : |(torusThickInvPhi z) 1| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvPhi z) (1 : Fin 2)
    rwa [hnφ, Real.norm_eq_abs] at this
  have hθ_eq : torusThickInvTheta z = rotAngle2D α torusAntiE0 := by
    rw [rotAngle2D_torusAntiE0]
    ext i; fin_cases i
    · change torusThickInvTheta z 0 = -Real.cos α
      simp only [α, Real.cos_neg, Real.cos_arcsin]
      have hsq : (torusThickInvTheta z 0) ^ 2 = 1 - (torusThickInvTheta z 1) ^ 2 := by linarith
      have hsq2 : (Real.sqrt (1 - (torusThickInvTheta z 1) ^ 2)) ^ 2 = 1 - (torusThickInvTheta z 1) ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_abs (torusThickInvTheta z 1), hθ1_le])
      nlinarith [Real.sqrt_nonneg (1 - (torusThickInvTheta z 1) ^ 2), hθ0]
    · change torusThickInvTheta z 1 = -Real.sin α
      simp only [α, Real.sin_neg, neg_neg]
      exact (Real.sin_arcsin (abs_le.mp hθ1_le).1 (abs_le.mp hθ1_le).2).symm
  have hφ_eq : torusThickInvPhi z = rotAngle2D ψ torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0]
    ext i; fin_cases i
    · change torusThickInvPhi z 0 = Real.cos ψ
      simp only [ψ, Real.cos_arcsin]
      have hsq : (torusThickInvPhi z 0) ^ 2 = 1 - (torusThickInvPhi z 1) ^ 2 := by linarith
      have hsq2 : (Real.sqrt (1 - (torusThickInvPhi z 1) ^ 2)) ^ 2 = 1 - (torusThickInvPhi z 1) ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_abs (torusThickInvPhi z 1), hφ1_le])
      nlinarith [Real.sqrt_nonneg (1 - (torusThickInvPhi z 1) ^ 2), hφ0]
    · change torusThickInvPhi z 1 = Real.sin ψ
      exact (Real.sin_arcsin (abs_le.mp hφ1_le).1 (abs_le.mp hφ1_le).2).symm
  refine ⟨⟨α, ψ, torusThickInvV z, hα.le, hψ.le, ha.le, hb.le, ?_⟩, ha, hb⟩
  rw [← hθ_eq, ← hφ_eq, torusThickMap_torusThickInv hdom]

lemma childBWire_merTubeChart4D_mem_descentOpenBox {τ φ δ_desc a b α ψ r : ℝ} {θ : Euc 2}
    (hθ : ‖θ‖ = 1) (hα_abs : |α| ≤ 1 / 2) (hψ_abs : |ψ| ≤ 1 / 2)
    (hα : |α - τ| < δ_desc) (hψ : |ψ - φ| < δ_desc)
    (ha0 : 0 < a) (har : a < r) (hrb : r < b) (hb2 : b ≤ 2) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • θ)) ∈
      childBWire_descentOpenBox τ φ δ_desc a b := by
  have hr0 : 0 < r := ha0.trans har
  have hr2 : r < 2 := hrb.trans_le hb2
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hrn : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
  have hv (i : Fin 2) : |(r • θ) i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r • θ) i).trans_eq hrn).trans_lt hr2
  have hz_eq : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r • θ)) =
      torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) (r • θ) := by
    rw [s31cMerTubeChart4D_apply]; rfl
  rw [hz_eq]
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  have hpi := Real.two_le_pi
  have hcos_α : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hα_abs).1], by linarith [(abs_le.mp hα_abs).2]⟩
  have hcos_ψ : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hψ_abs).1], by linarith [(abs_le.mp hψ_abs).2]⟩
  have hasin_α : Real.arcsin (-Real.sin α) = -α := by
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith [(abs_le.mp hα_abs).1]) (by linarith [(abs_le.mp hα_abs).2])]
  have hasin_ψ : Real.arcsin (Real.sin ψ) = ψ :=
    Real.arcsin_sin (by linarith [(abs_le.mp hψ_abs).1]) (by linarith [(abs_le.mp hψ_abs).2])
  refine ⟨hI.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI.1, rotAngle2D_torusAntiE0]; change -Real.cos α < 0; linarith
  · rw [hI.2.1, rotAngle2D_torusBaseE0]; exact hcos_ψ
  · rw [hI.1, rotAngle2D_torusAntiE0]; change |-Real.arcsin (-Real.sin α) - τ| < δ_desc
    rw [hasin_α, neg_neg]; exact hα
  · rw [hI.2.1, rotAngle2D_torusBaseE0]; change |Real.arcsin (Real.sin ψ) - φ| < δ_desc
    rw [hasin_ψ]; exact hψ
  · rw [hI.2.2.1, hrn]; exact har
  · rw [hI.2.2.1, hrn]; exact hrb

end ChildBWireTopHelpers


#print axioms childBWire_shellPinched_exit_eq
#print axioms childBWire_bij3D_of_block
#print axioms childBWire_descentOpenBox_subset

end Poincare4DModern.Core
