import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1B_TopUnpinchAndJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A2_TorusStaircaseAndTurn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D

/-!
# Slot 3 Orthogonal Zero-`L_push` Stage-1 Torus Tube & Top Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_02_ZeroLPushTorusTube4D`)

Compact (`<25 KB`) Euclidean Stage-1 torus-side regular annulus `T : Cdx25B2RegularAnnulus Euc4`
starting directly at the exact seam angle `α = s31cMerTubeSeamAlpha` (`L_push = 0` at the seam
interface!) and ending on the exact thinned `s2bShellPinched false` inner face of `Cdx25B_92`'s
wide shell departure, assembled from already-compiled `.olean` blocks:

1. **Section 1 (`MerOpenBox`)**: Open `s31cMerTubeChart4D false` boxes (`swSeamAltMerOpenBox`),
   coordinate recovery (`swSeamAlt_merTube_coords_eq`), and `‖torusThickInvV‖` recovery.
2. **Section 2 (`RadialShiftPiece`)**: Block-triangular smooth radial-descent + horizontal-shift
   piece `swSeamAlt_radialShift_piece4D` bridging `(α_seam, r_end)` smoothly onto `ChildBWire_04A2`'s
   `(α_exit, r_end_0)` with global injectivity and bijective `fderiv`.
3. **Section 3 (`swSeamAlt_zeroLPush_torusTube4D`)**: Joins `P_shift` + compiled
   `ChildBWire_04A2.childBWire_torus_staircase_and_turn4D` + compiled
   `ChildBWire_04A1B.childBWire_torus_topAdapter4D` into ONE `Cdx25B2RegularAnnulus Euc4`
   with exact `s31cSeamL (!sgn)` inner face, exact `s2bShellPinched false` outer face,
   strict `< 1 + ε_s - ε_t0` on the radial-descent branch, and single unified Zone-4 box
   `cdx25B2_torusBox4D 2 (α_seam + c_qbot * (r_end - 1)) (c_qbot * (r_end - 1)) (1 + (r_end - 1) / 5) r_end`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Open `s31cMerTubeChart4D false` Boxes & Coordinate Recovery -/

section MerOpenBox

/-- Open coordinate box in `s31cMerTubeChart4D false` coordinates. -/
def swSeamAltMerOpenBox (α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ) : Set Euc4 :=
  s31cMerTubeChart4D false ''
    {q : Euc4 | α_lo < q 0 ∧ q 0 < α_hi ∧ ψ_lo < q 1 ∧ q 1 < ψ_hi ∧
      r_lo < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < r_hi}

lemma swSeamAltMerOpenBox_isOpen {α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ} (hr2 : r_hi ≤ 2) :
    IsOpen (swSeamAltMerOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi) := by
  let W : Set Euc4 := {q : Euc4 | ‖euc4SndCLM q‖ < 2}
  have hW_open : IsOpen W := isOpen_lt euc4SndCLM.continuous.norm continuous_const
  let U : Set Euc4 := {q : Euc4 | α_lo < q 0 ∧ q 0 < α_hi ∧ ψ_lo < q 1 ∧ q 1 < ψ_hi ∧
    r_lo < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < r_hi}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous continuous_const).inter
            ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
              (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))))
  have hUW : U ⊆ W := fun q hq => hq.2.2.2.2.2.trans_le hr2
  exact isOpen_image_of_contMDiffOn_bijective_fderiv hW_open
    (s31cMerTubeChart4D_contDiff false).contMDiff.contMDiffOn
    (fun q hq => by simpa [chartAt, Function.comp_def] using s31cMerTubeChart4D_bij_fderiv false hq)
    hU_open hUW

lemma swSeamAltMerOpenBox_mem {α_lo α_hi ψ_lo ψ_hi r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (hα1 : α_lo < α) (hα2 : α < α_hi) (hψ1 : ψ_lo < ψ) (hψ2 : ψ < ψ_hi)
    (hr1 : r_lo < ‖v‖) (hr2 : ‖v‖ < r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      swSeamAltMerOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi := by
  refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v), ?_, rfl⟩
  have h0 : euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v) 0 = α := rfl
  have h1 : euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v) 1 = ψ := rfl
  have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) = v := childBAnn_euc4Snd_mk _ _
  exact ⟨by rw [h0]; exact hα1, by rw [h0]; exact hα2, by rw [h1]; exact hψ1, by rw [h1]; exact hψ2,
    by rw [h2]; exact hr1, by rw [h2]; exact hr2⟩

lemma swSeamAltMerOpenBox_mem_iff {α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ} {z : Euc4} :
    z ∈ swSeamAltMerOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi ↔
      ∃ (α ψ : ℝ) (v : Euc 2),
        α_lo < α ∧ α < α_hi ∧ ψ_lo < ψ ∧ ψ < ψ_hi ∧ r_lo < ‖v‖ ∧ ‖v‖ < r_hi ∧
        z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
    refine ⟨q 0, q 1, euc4SndCLM q, h1, h2, h3, h4, h5, h6, ?_⟩
    congr 1; ext i; fin_cases i <;> rfl
  · rintro ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩
    exact swSeamAltMerOpenBox_mem h1 h2 h3 h4 h5 h6

lemma swSeamAlt_merTube_coords_eq {α₁ ψ₁ α₂ ψ₂ : ℝ} {v₁ v₂ : Euc 2}
    (hα₁ : -(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) (hψ₁ : |ψ₁| < 1 / 2) (hv₁ : ‖v₁‖ < 2)
    (hα₂ : -(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) (hψ₂ : |ψ₂| < 1 / 2) (hv₂ : ‖v₂‖ < 2)
    (hEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) =
           s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₂, ψ₂], v₂))) :
    α₁ = α₂ ∧ ψ₁ = ψ₂ ∧ v₁ = v₂ := by
  have hq := s31cMerTubeChart4D_injOn false
    ⟨hα₁.1, hα₁.2, hψ₁, by rwa [childBAnn_euc4Snd_mk]⟩
    ⟨hα₂.1, hα₂.2, hψ₂, by rwa [childBAnn_euc4Snd_mk]⟩ hEq
  refine ⟨congrArg (fun q : Euc4 => q 0) hq, congrArg (fun q : Euc4 => q 1) hq, ?_⟩
  simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hq

lemma swSeamAlt_merTube_mem_torusBox4D {α_lo α_hi ψ_lim r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (hα1 : α_lo ≤ α) (hα2 : α ≤ α_hi) (hψ : |ψ| ≤ ψ_lim) (hr1 : r_lo ≤ ‖v‖) (hr2 : ‖v‖ ≤ r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi := by
  rw [cdx25B2_torusBox4D_mem_iff]
  exact ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, by rw [s31cMerTubeChart4D_apply]; rfl⟩

lemma swSeamAlt_merTube_mem_descentBand {τ φ δ_desc a b α ψ : ℝ} {v : Euc 2}
    (hα : |α - τ| ≤ δ_desc) (hψ : |ψ - φ| ≤ δ_desc) (hr1 : a ≤ ‖v‖) (hr2 : ‖v‖ ≤ b) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      cdxUltra25_radialDescentBand τ φ δ_desc a b :=
  ⟨α, ψ, v, hα, hψ, hr1, hr2, by rw [s31cMerTubeChart4D_apply]; rfl⟩

lemma swSeamAlt_merTube_norm_torusThickInvV {α ψ : ℝ} {v : Euc 2} (hv0 : 0 < ‖v‖) (hv2 : ‖v‖ < 2) :
    ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ := by
  have hθ : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  have hv_eq : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
  conv_lhs => rw [hv_eq]
  exact (childBWire_merTubeChart4D_false_inv hv0 hv2 hθ).2.2.2

end MerOpenBox

/-! ## Section 2: Block-Triangular Radial Descent + Horizontal `α`-Shift Regular Annulus -/

section RadialShiftPiece

private lemma swSeamAlt02_radialReverse2D_regular {r_lo r_hi : ℝ} (hrlo : 0 < r_lo) (hlt : r_lo < r_hi) :
    let r_of : ℝ → ℝ := fun s => r_hi - 2 * (r_hi - r_lo) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    let U : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ ρ U ∧
    (∀ u ∈ U, Bijective (fderiv ℝ ρ u)) ∧
    InjOn ρ U ∧
    (∀ u ∈ U, ‖ρ u‖ = r_of ‖u‖) := by
  intro r_of ρ U
  have hslope : 0 < 2 * (r_hi - r_lo) := by linarith
  have hr_cont : Continuous (fun u : Euc 2 => r_of ‖u‖) :=
    continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hr_cont)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu =>
    ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith only [hu.1, hu.2, hrlo, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd := (childBAnn_norm_euc2_fderiv_bound hu0).1
    exact (((contDiffAt_const.sub (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))).div
      hnorm_cd (norm_pos_iff.mpr hu0).ne').smul contDiffAt_id).contDiffWithinAt
  have hρ_bij : ∀ u ∈ U, Bijective (fderiv ℝ ρ u) := fun u hu => by
    suffices hinj : Injective (fderiv ℝ ρ u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hnd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x from
          funext fun x => (real_inner_self_eq_norm_sq x).symm]
        exact ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
          (by ext h; simp [real_inner_comm, two_smul])
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) from
        funext fun x => (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖)
          ((-(2 * (r_hi - r_lo)) * ‖u‖⁻¹) • innerSL ℝ u) u :=
        ((hasFDerivAt_const r_hi u).sub ((hnd.sub_const 1).const_mul (2 * (r_hi - r_lo)))).congr_fderiv
          (by ext h; simp [smul_apply]; ring)
      have hinv_d : HasFDerivAt (fun x : Euc 2 => (‖x‖)⁻¹)
          ((-(‖u‖ ^ 2)⁻¹ * ‖u‖⁻¹) • innerSL ℝ u) u :=
        ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd).congr_fderiv
          (by ext h; simp [smul_apply]; ring)
      have hmul : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ * (‖x‖)⁻¹) _ u := hr_d.mul hinv_d
      rw [show (fun x : Euc 2 => r_of ‖x‖ * (‖x‖)⁻¹) = (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) from
        funext fun x => (div_eq_mul_inv _ _).symm] at hmul
      refine hmul.congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp)
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [hρ_d.fderiv] at hh
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hinn : inner ℝ u ((r_of ‖u‖ / ‖u‖) • h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) • u) = 0 := by
      rw [hh, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimpl : (r_of ‖u‖ / ‖u‖) * inner ℝ u h +
        ((-(2 * (r_hi - r_lo)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) * ‖u‖ ^ 2 =
        (-(2 * (r_hi - r_lo))) * inner ℝ u h := by
      field_simp [hu_pos.ne']; ring
    rw [hsimpl] at hinn
    have huh0 : inner ℝ u h = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
    rw [huh0, mul_zero, zero_smul, add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (div_pos hu.2 hu_pos).ne'
  have hnorm_eq : ∀ u ∈ U, ‖ρ u‖ = r_of ‖u‖ := fun u hu => by
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    dsimp only [ρ]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu.2.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
  have hρ_inj : InjOn ρ U := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hn : r_of ‖u₁‖ = r_of ‖u₂‖ := by rw [← hnorm_eq u₁ hu₁, ← hnorm_eq u₂ hu₂, hEq]
    have hnu : ‖u₁‖ = ‖u₂‖ := by dsimp only [r_of] at hn; nlinarith only [hn, hslope]
    have hsc : r_of ‖u₁‖ / ‖u₁‖ ≠ 0 := (div_pos hu₁.2 (by linarith [hu₁.1])).ne'
    dsimp only [ρ] at hEq; rw [← hnu] at hEq
    exact smul_right_injective (Euc 2) hsc hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- Smooth block-triangular regular annulus in `s31cMerTubeChart4D false` coordinates descending
radially from `r_hi` to `r_lo` while smoothly shifting the `α`-center from `α₀` to `α₁`. -/
lemma swSeamAlt_radialShift_piece4D (sgn : Bool) {α₀ α₁ r_lo r_hi δ_w : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α₀ - δ_w) (hα_hi : α₁ + δ_w < Real.pi) (hα_le : α₀ ≤ α₁)
    (hδ0 : 0 < δ_w) (hδ4 : δ_w < 1 / 4)
    (hrlo : 1 < r_lo) (hrlt : r_lo < r_hi) (hrhi : r_hi < 3 / 2) :
    ∃ P : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        P.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![α₀ + childBWireSgnVal sgn * δ_w * q.1.2.1 1, δ_w * q.1.2.1 0],
             r_hi • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        P.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![α₁ + childBWireSgnVal sgn * δ_w * q.1.2.1 1, δ_w * q.1.2.1 0],
             r_lo • q.1.1.1))) ∧
      (∀ z ∈ P.F '' cdx25B_annulus,
        ∃ (α ψ : ℝ) (v : Euc 2),
          α₀ - δ_w ≤ α ∧ α ≤ α₁ + δ_w ∧ |ψ| ≤ δ_w ∧ r_lo ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi ∧
          z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∧
      (∀ z ∈ P.F '' cdx25B_openAnnulus,
        ∃ (α ψ : ℝ) (v : Euc 2),
          α₀ - δ_w ≤ α ∧ α ≤ α₁ + δ_w ∧ |ψ| ≤ δ_w ∧ r_lo < ‖v‖ ∧ ‖v‖ ≤ r_hi ∧
          z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  let r_of : ℝ → ℝ := fun s => r_hi - 2 * (r_hi - r_lo) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let U₂ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  obtain ⟨hU2_open, hU2_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    swSeamAlt02_radialReverse2D_regular (by linarith : 0 < r_lo) hrlt
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let L_w : Euc 2 →L[ℝ] Euc 2 := δ_w • s31cSeamL (!sgn)
  have hLw_apply : ∀ w : Euc 2, L_w w = WithLp.toLp 2 ![childBWireSgnVal sgn * δ_w * w 1, δ_w * w 0] := fun w => by
    ext i; fin_cases i <;> simp [L_w, s31cSeamL_apply, childBWireSgnVal] <;> ring
  have hLw_inj : Injective L_w := fun w₁ w₂ h => by
    have h0 := congrArg (fun x : Euc 2 => x 0) h
    have h1 := congrArg (fun x : Euc 2 => x 1) h
    rw [hLw_apply, hLw_apply] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsgn_ne : childBWireSgnVal sgn ≠ 0 := by cases sgn <;> norm_num [childBWireSgnVal]
    ext i; fin_cases i
    · exact mul_left_cancel₀ hδ0.ne' h1
    · exact mul_left_cancel₀ (mul_ne_zero hsgn_ne hδ0.ne') h0
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g_euc : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖) • e0 + L_w (euc4SndCLM z), ρ (euc4FstCLM z))
  have hg_coords : ∀ z : Euc4,
      g_euc z = euc2ProdToEuc4
        (WithLp.toLp 2 ![α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1,
                         δ_w * (euc4SndCLM z) 0], ρ (euc4FstCLM z)) := fun z => by
    dsimp only [g_euc]; congr 1
    exact Prod.ext (by rw [hLw_apply]; ext i; fin_cases i <;> simp [e0]) rfl
  let U_sh : Set Euc4 :=
    {z : Euc4 | euc4FstCLM z ∈ U₂ ∧ r_of ‖euc4FstCLM z‖ < 2 ∧
      -(1 / 2 : ℝ) < (euc4FstCLM (g_euc z)) 0 ∧ (euc4FstCLM (g_euc z)) 0 < Real.pi ∧
      |(euc4FstCLM (g_euc z)) 1| < 1 / 2}
  have hg_cd : ContDiffOn ℝ ∞ g_euc {z : Euc4 | euc4FstCLM z ∈ U₂} := fun z hz => by
    have hu0 : euc4FstCLM z ≠ 0 := by
      intro h0; have h1 := hz.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      (childBAnn_norm_euc2_fderiv_bound hu0).1.comp z euc4FstCLM.contDiff.contDiffAt
    have hfst_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => (α₀ + (α₁ - α₀) * χ ‖euc4FstCLM x‖) • e0 + L_w (euc4SndCLM x)) z :=
      ((contDiffAt_const.add (contDiffAt_const.mul (hχ_cd.contDiffAt.comp z hnorm_cd))).smul contDiffAt_const).add
        (L_w.contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)
    have hsnd_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ρ (euc4FstCLM x)) z :=
      (hρ_cd.contDiffAt (hU2_open.mem_nhds hz)).comp z euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hfst_cd.prodMk hsnd_cd)).contDiffWithinAt
  have hUsh_open : IsOpen U_sh := by
    have h1 : IsOpen {z : Euc4 | euc4FstCLM z ∈ U₂} := hU2_open.preimage euc4FstCLM.continuous
    have h2 : IsOpen {z : Euc4 | r_of ‖euc4FstCLM z‖ < 2} :=
      isOpen_lt (continuous_const.sub (continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const))) continuous_const
    have h3 : IsOpen ({z : Euc4 | euc4FstCLM z ∈ U₂} ∩ {z : Euc4 |
        -(1 / 2 : ℝ) < (euc4FstCLM (g_euc z)) 0 ∧ (euc4FstCLM (g_euc z)) 0 < Real.pi ∧
        |(euc4FstCLM (g_euc z)) 1| < 1 / 2}) := by
      have hopenW : IsOpen {y : Euc4 | -(1 / 2 : ℝ) < (euc4FstCLM y) 0 ∧ (euc4FstCLM y) 0 < Real.pi ∧
          |(euc4FstCLM y) 1| < 1 / 2} :=
        (isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4FstCLM.continuous)).inter
          ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4FstCLM.continuous) continuous_const).inter
            (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4FstCLM.continuous)) continuous_const))
      exact hg_cd.continuousOn.isOpen_inter_preimage h1 hopenW
    convert h3.inter h2 using 1
    ext z; simp [U_sh]; tauto
  have hUsh_sub : cdx25B_annulus ⊆ U_sh := fun z hz => by
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hw0 : |(euc4SndCLM z) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hw
    have hw1 : |(euc4SndCLM z) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    have hχ01 : 0 ≤ χ ‖euc4FstCLM z‖ ∧ χ ‖euc4FstCLM z‖ ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hsgn1 : |childBWireSgnVal sgn| = 1 := childBWireSgnVal_abs sgn
    have hsw1 : |childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn1, one_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le hw1
    have h0_eq : (euc4FstCLM (g_euc z)) 0 =
        α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1 := by
      rw [hg_coords, childBAnn_euc4Fst_mk]; rfl
    have h1_eq : (euc4FstCLM (g_euc z)) 1 = δ_w * (euc4SndCLM z) 0 := by
      rw [hg_coords, childBAnn_euc4Fst_mk]; rfl
    refine ⟨hU2_sub ⟨hu1, hu2⟩, by dsimp only [r_of]; nlinarith only [hu1, hu2, hrlo, hrlt, hrhi], ?_, ?_, ?_⟩
    · rw [h0_eq]; nlinarith only [hα_lo, hα_le, hχ01.1, (abs_le.mp hsw1).1]
    · rw [h0_eq]; nlinarith only [hα_hi, hα_le, hχ01.2, (abs_le.mp hsw1).2]
    · rw [h1_eq, abs_mul, abs_of_pos hδ0]; nlinarith only [hδ0, hδ4, hw0]
  let F : Euc4 → Euc4 := s31cMerTubeChart4D false ∘ g_euc
  have hF_cd : ContDiffOn ℝ ∞ F U_sh :=
    (s31cMerTubeChart4D_contDiff false).comp_contDiffOn (hg_cd.mono fun _ h => h.1)
  have hF_bij : ∀ z ∈ U_sh, Bijective (fderiv ℝ F z) := fun z hz => by
    have hg_d : HasFDerivAt g_euc (fderiv ℝ g_euc z) z :=
      ((hg_cd.contDiffAt ((hU2_open.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have hmer_d : HasFDerivAt (s31cMerTubeChart4D false) (fderiv ℝ (s31cMerTubeChart4D false) (g_euc z)) (g_euc z) :=
      ((s31cMerTubeChart4D_contDiff false).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp : fderiv ℝ F z = (fderiv ℝ (s31cMerTubeChart4D false) (g_euc z)).comp (fderiv ℝ g_euc z) :=
      (hmer_d.comp z hg_d).fderiv
    rw [hcomp]
    have hmer_bij : Bijective (fderiv ℝ (s31cMerTubeChart4D false) (g_euc z)) :=
      s31cMerTubeChart4D_bij_fderiv false (by
        dsimp only [g_euc]; rw [childBAnn_euc4Snd_mk, hρ_norm _ hz.1]; exact hz.2.1)
    have hg_bij : Bijective (fderiv ℝ g_euc z) := by
      suffices hinj : Injective (fderiv ℝ g_euc z) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro h hh
      have hsnd1 : HasFDerivAt (fun x => euc4SndCLM (g_euc x))
          ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM) z := by
        have hEq : (fun x => euc4SndCLM (g_euc x)) = fun x => ρ (euc4FstCLM x) := by
          funext x; dsimp only [g_euc]; exact childBAnn_euc4Snd_mk _ _
        rw [hEq]
        exact (((hρ_cd.contDiffAt (hU2_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt).comp z
          euc4FstCLM.hasFDerivAt
      have hsnd2 : HasFDerivAt (fun x => euc4SndCLM (g_euc x)) (euc4SndCLM.comp (fderiv ℝ g_euc z)) z :=
        euc4SndCLM.hasFDerivAt.comp z hg_d
      have hρh : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h) = 0 := by
        have hEq := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) (hsnd1.unique hsnd2)
        simpa [hh] using hEq
      have hh1 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz.1).1 _ hρh
      have hh_eq : h = childBAnnInr4 (euc4SndCLM h) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _
        rw [hh1]; rfl
      have hfst1 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (g_euc (euc2ProdToEuc4 (euc4FstCLM z, w))))
          L_w (euc4SndCLM z) := by
        have hlin : (fun w : Euc 2 => euc4FstCLM (g_euc (euc2ProdToEuc4 (euc4FstCLM z, w)))) =
            fun w => (α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖) • e0 + L_w w := by
          funext w; dsimp only [g_euc]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
        rw [hlin]; exact L_w.hasFDerivAt.const_add _
      have hz_eq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hg_d' : HasFDerivAt g_euc (fderiv ℝ g_euc z) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z)) := by
        rwa [hz_eq]
      have hfst2 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (g_euc (euc2ProdToEuc4 (euc4FstCLM z, w))))
          (euc4FstCLM.comp ((fderiv ℝ g_euc z).comp childBAnnInr4)) (euc4SndCLM z) := by
        have h1 := euc4FstCLM.hasFDerivAt.comp (euc4SndCLM z)
          (hg_d'.comp (euc4SndCLM z) (childBAnn_hasFDerivAt_prod_inr (euc4FstCLM z) (euc4SndCLM z)))
        simpa only [Function.comp_def] using h1
      have hLwh : L_w (euc4SndCLM h) = 0 := by
        have hEq := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4SndCLM h)) (hfst1.unique hfst2)
        simp only [ContinuousLinearMap.comp_apply] at hEq
        rw [← hh_eq, hh, map_zero] at hEq; exact hEq
      have hh2 : euc4SndCLM h = 0 := (injective_iff_map_eq_zero _).mp hLw_inj _ hLwh
      rw [hh_eq, hh2]; exact map_zero childBAnnInr4
    exact hmer_bij.comp hg_bij
  have hF_inj : InjOn F U_sh := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hz1_0 := hz₁.2.2.1; rw [hg_coords, childBAnn_euc4Fst_mk] at hz1_0
    have hz1_1 := hz₁.2.2.2.1; rw [hg_coords, childBAnn_euc4Fst_mk] at hz1_1
    have hz1_2 := hz₁.2.2.2.2; rw [hg_coords, childBAnn_euc4Fst_mk] at hz1_2
    have hz2_0 := hz₂.2.2.1; rw [hg_coords, childBAnn_euc4Fst_mk] at hz2_0
    have hz2_1 := hz₂.2.2.2.1; rw [hg_coords, childBAnn_euc4Fst_mk] at hz2_1
    have hz2_2 := hz₂.2.2.2.2; rw [hg_coords, childBAnn_euc4Fst_mk] at hz2_2
    have hcoord := swSeamAlt_merTube_coords_eq
      (α₁ := α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z₁‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z₁) 1)
      (ψ₁ := δ_w * (euc4SndCLM z₁) 0) (v₁ := ρ (euc4FstCLM z₁))
      (α₂ := α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z₂‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z₂) 1)
      (ψ₂ := δ_w * (euc4SndCLM z₂) 0) (v₂ := ρ (euc4FstCLM z₂))
      ⟨hz1_0, hz1_1⟩ hz1_2 (by rw [hρ_norm _ hz₁.1]; exact hz₁.2.1)
      ⟨hz2_0, hz2_1⟩ hz2_2 (by rw [hρ_norm _ hz₂.1]; exact hz₂.2.1)
      (by simpa only [F, Function.comp_apply, hg_coords] using hEq)
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := hρ_inj hz₁.1 hz₂.1 hcoord.2.2
    have hLw_eq : L_w (euc4SndCLM z₁) = L_w (euc4SndCLM z₂) := by
      rw [hLw_apply, hLw_apply]
      ext i; fin_cases i
      · change childBWireSgnVal sgn * δ_w * (euc4SndCLM z₁) 1 = childBWireSgnVal sgn * δ_w * (euc4SndCLM z₂) 1
        have h0 := hcoord.1; rw [hu_eq] at h0; linarith
      · exact hcoord.2.1
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := hLw_inj hLw_eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  let P : Cdx25B2RegularAnnulus Euc4 := {
    U := U_sh, F := F, hU := hUsh_open, hSub := hUsh_sub
    hcd := hF_cd.contMDiffOn
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz
    hinj := hF_inj.mono hUsh_sub }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change s31cMerTubeChart4D false (g_euc (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    rw [hg_coords, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hu1]
    have hχ0 : χ 1 = 0 := by dsimp only [χ]; rw [sub_self, mul_zero]; exact Real.smoothTransition.zero_of_nonpos le_rfl
    have hρ1 : ρ q.1.1.1 = r_hi • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    rw [hχ0, hρ1]; congr 2; exact Prod.ext (by ext i; fin_cases i <;> simp) rfl
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    change s31cMerTubeChart4D false (g_euc (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hg_coords, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, h32]
    have hχ1 : χ (3 / 2) = 1 := by
      dsimp only [χ]; rw [show (2 : ℝ) * (3 / 2 - 1) = 1 by norm_num]; exact Real.smoothTransition.one_of_one_le le_rfl
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_lo • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [h32, smul_smul]; congr 1; ring
    rw [hχ1, hρ32]; congr 2; exact Prod.ext (by ext i; fin_cases i <;> simp <;> ring) rfl
  · rintro _ ⟨z, hz, rfl⟩
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hw0 : |(euc4SndCLM z) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hw
    have hw1 : |(euc4SndCLM z) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    have hχ01 : 0 ≤ χ ‖euc4FstCLM z‖ ∧ χ ‖euc4FstCLM z‖ ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hsw1 : |childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le hw1
    refine ⟨α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1,
      δ_w * (euc4SndCLM z) 0, ρ (euc4FstCLM z),
      by nlinarith only [hα_le, hχ01.1, (abs_le.mp hsw1).1], by nlinarith only [hα_le, hχ01.2, (abs_le.mp hsw1).2],
      by rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le hw0,
      by rw [hρ_norm _ (hU2_sub ⟨hu1, hu2⟩)]; dsimp only [r_of]; nlinarith only [hu1, hu2, hrlt],
      by rw [hρ_norm _ (hU2_sub ⟨hu1, hu2⟩)]; dsimp only [r_of]; nlinarith only [hu1, hu2, hrlt],
      by change s31cMerTubeChart4D false (g_euc z) = _; rw [hg_coords]⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu2 : ‖euc4FstCLM z‖ < 3 / 2 := hz.2.1
    have hw : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hw0 : |(euc4SndCLM z) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans hw
    have hw1 : |(euc4SndCLM z) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans hw
    have hχ01 : 0 ≤ χ ‖euc4FstCLM z‖ ∧ χ ‖euc4FstCLM z‖ ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hsw1 : |childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le hw1
    refine ⟨α₀ + (α₁ - α₀) * χ ‖euc4FstCLM z‖ + childBWireSgnVal sgn * δ_w * (euc4SndCLM z) 1,
      δ_w * (euc4SndCLM z) 0, ρ (euc4FstCLM z),
      by nlinarith only [hα_le, hχ01.1, (abs_le.mp hsw1).1], by nlinarith only [hα_le, hχ01.2, (abs_le.mp hsw1).2],
      by rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le hw0,
      by rw [hρ_norm _ (hU2_sub ⟨hu1, hu2.le⟩)]; dsimp only [r_of]; nlinarith only [hu1, hu2, hrlt],
      by rw [hρ_norm _ (hU2_sub ⟨hu1, hu2.le⟩)]; dsimp only [r_of]; nlinarith only [hu1, hu2, hrlt],
      by change s31cMerTubeChart4D false (g_euc z) = _; rw [hg_coords]⟩

end RadialShiftPiece

/-! ## Section 3: Complete Zero-`L_push` Stage-1 Torus Tube (`swSeamAlt_zeroLPush_torusTube4D`) -/

section ZeroLPushTorusTube

private lemma swSeamAlt02_pinched_norm_lt
    {τ φ s ε_s ε_t0 ε_t1 d σ R : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (hRlo : 1 + d ≤ R) (hRhi : R ≤ 1 + (5 / 4 : ℝ) * d)
    {u w : Euc 2} (hu1 : ‖u‖ = 1) (hw1 : ‖w‖ ≤ 1) :
    ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
        (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0)))‖ < 1 + ε_s - ε_t0 := by
  have h1 := childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn
    (u := u) (R := R) (θ₀ := (σ / 8) * w 0) (θ₁ := (σ / 8) * w 1) hu1
    (by linarith) (by linarith)
  rw [h1]
  have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1
  have hθ_abs : |(σ / 8) * w 1| ≤ σ / 8 := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hw1_abs
  have hcos_bd : 1 - ((σ / 8) * w 1) ^ 2 / 2 ≤ Real.cos ((σ / 8) * w 1) := by
    have hsq := Real.cos_two_mul' (((σ / 8) * w 1) / 2)
    rw [show 2 * (((σ / 8) * w 1) / 2) = (σ / 8) * w 1 by ring] at hsq
    have hsin : Real.sin (((σ / 8) * w 1) / 2) ^ 2 ≤ (((σ / 8) * w 1) / 2) ^ 2 := by
      have ha := Real.abs_sin_le_abs (x := ((σ / 8) * w 1) / 2)
      nlinarith only [ha, sq_abs (Real.sin (((σ / 8) * w 1) / 2)), sq_abs (((σ / 8) * w 1) / 2),
        abs_nonneg (Real.sin (((σ / 8) * w 1) / 2)), abs_nonneg (((σ / 8) * w 1) / 2)]
    nlinarith only [hsq, hsin, Real.cos_sq_add_sin_sq (((σ / 8) * w 1) / 2)]
  have hcos_gt : 1 - d / 16 < Real.cos ((σ / 8) * w 1) := by
    have hsq_le : ((σ / 8) * w 1) ^ 2 ≤ (σ / 8) ^ 2 := by
      nlinarith only [hθ_abs, sq_abs ((σ / 8) * w 1), abs_nonneg ((σ / 8) * w 1), hσ0]
    linarith
  have hRcos : 1 < R * Real.cos ((σ / 8) * w 1) := by nlinarith only [hRlo, hcos_gt, hd0, hd16]
  have hpos : 0 < 1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1) := by
    have hεt0 : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
    nlinarith only [hp.hεs0, hp.hεs_le, hp.hεt0_pos, hεt0, hRhi, hd0, hd16, Real.cos_le_one ((σ / 8) * w 1)]
  have hvnorm : ‖(1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1)) • s31cCircleIso false s 1 u‖ =
      1 + ε_s - ε_t0 * R * Real.cos ((σ / 8) * w 1) := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le,
      show ‖s31cCircleIso false s 1 u‖ = 1 by rw [s31cCircleIso_norm, hu1], mul_one]
  rw [swSeamAlt_merTube_norm_torusThickInvV (by rw [hvnorm]; exact hpos)
    (by rw [hvnorm]; nlinarith only [hp.hεs_le, hp.hεt0_pos, hRcos]), hvnorm]
  nlinarith only [hp.hεt0_pos, hRcos]

/-- Complete zero-`L_push` Stage-1 torus tube connecting `p₀ = (α_seam, 0)` at radius `r_end`
directly onto `s2bShellPinched false`'s thinned meridian-exit inner face. -/
theorem swSeamAlt_zeroLPush_torusTube4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc r_end δ_w_max c_qbot : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 16)
    (hφ_hi : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (hrend1 : 1 < r_end) (hrend_hi : r_end ≤ 1 + μ / 32)
    (hδwmax0 : 0 < δ_w_max)
    (hcq0 : 0 < c_qbot) (hcq_le : c_qbot ≤ 1 / 8) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    ∃ (δ_w : ℝ) (T : Cdx25B2RegularAnnulus Euc4),
      0 < δ_w ∧ δ_w ≤ δ_w_max ∧ δ_w ≤ c_qbot * (r_end - 1) / 4 ∧ δ_w < δ_desc ∧
      (∀ q : attachingRegion,
        T.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ z ∈ T.F '' cdx25B_annulus,
        (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
          ‖torusThickInvV z‖ < 1 + ε_s - ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + (r_end - 1) / 5) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + c_qbot * (r_end - 1))
          (c_qbot * (r_end - 1)) (1 + (r_end - 1) / 5) r_end) ∧
      (∀ z ∈ T.F '' cdx25B_openAnnulus,
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ 1 + (5 / 4 : ℝ) * d ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro p₀
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbd := s31cMerTubeSeamAngle_bounds
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
  have hRbot_eq : (1 + (1 + (1 / 4 : ℝ)) * d : ℝ) = R_bot := by dsimp only [R_bot]; ring
  let r_flat : ℝ := (1 + μ / 2 + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hgap_top : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by
    dsimp only [R_bot]; nlinarith only [hp.hεs0, hp.hεt0_pos, hεt0_le, hd0, hd16, hμ_le]
  have hrflat_lo : 1 + μ / 2 < r_flat := by dsimp only [r_flat]; linarith
  have hrflat_hi_top : r_flat < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_flat]; linarith
  have hrflat_32 : r_flat ≤ 1 + 1 / 32 := by
    dsimp only [r_flat, R_bot]; nlinarith only [hp.hεs_le, hp.hεt0_pos, hμ_le, hd0]
  -- 1. Build lower staircase+turn via compiled `ChildBWire_04A2` at `e_seam := (4/9)*(r_end - 1)`:
  let e_seam : ℝ := (4 / 9 : ℝ) * (r_end - 1)
  have he0 : 0 < e_seam := by dsimp only [e_seam]; linarith
  have he_hi : 4 * e_seam < μ / 8 := by dsimp only [e_seam]; linarith
  let L_push : ℝ := min (s31cMerTubeSeamAngle / 8) (min (e_seam / 2) (c_qbot * (r_end - 1) / 4))
  have hLp0 : 0 < L_push := lt_min (by linarith [hbd.1]) (lt_min (by linarith) (by positivity))
  have hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 8 := min_le_left _ _
  have hLp_e : L_push ≤ e_seam / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hLp_cq : L_push ≤ c_qbot * (r_end - 1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let δ_w_cap : ℝ := min δ_w_max (min (δ_desc / 4) (min ((r_end - 1) / 36) (c_qbot * (r_end - 1) / 4)))
  have hδwcap0 : 0 < δ_w_cap := lt_min hδwmax0 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨α_exit, r_end_0, δ_w, A_bot, hαex_lo, hαex_hi, hrend0_lo, hrend0_hi,
    hδw0, hδw_cap, hδw_desc, hδw_e8, hδw_Lp8, hAbot_in, hAbot_out, hAbot_open, hAbot_ann⟩ :=
    childBWire_torus_staircase_and_turn4D sgn hμ0 hμ16 hτm0 hτm64 hτ_lo hτ_hi hφ_hi
      hrflat_lo hrflat_32 hδdesc0 hδdesc_le he0 he_hi hLp0 hLp_ang hLp_e hδwcap0
  have hδw_max : δ_w ≤ δ_w_max := hδw_cap.trans (min_le_left _ _)
  have hδw_desc4 : δ_w ≤ δ_desc / 4 := hδw_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδw_36 : δ_w ≤ (r_end - 1) / 36 :=
    hδw_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδw_cq4 : δ_w ≤ c_qbot * (r_end - 1) / 4 :=
    hδw_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrend0_lt : r_end_0 < r_end := by dsimp only [e_seam] at hrend0_hi; linarith
  have hrend0_gt1 : 1 < r_end_0 := by linarith
  have hαseam_gt : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by
    unfold s31cMerTubeSeamAlpha; linarith [hbd.2, hpi3]
  have hαex_hi_pi : α_exit + 2 * δ_w < Real.pi := by
    unfold s31cMerTubeSeamAlpha at hαex_hi; linarith [hbd.1, hLp_ang, hδw_Lp8]
  have hαex_cq : α_exit + 2 * δ_w ≤ s31cMerTubeSeamAlpha + c_qbot * (r_end - 1) := by
    linarith [hαex_hi, hLp_cq, hδw_cq4]
  have hδw_8 : δ_w < 1 / 8 := by linarith [hδw_36, hrend_hi, hμ16]
  -- 2. Build block-triangular radial-descent + horizontal shift piece `P_shift` from `(α_seam, r_end)` to `(α_exit, r_end_0)`:
  obtain ⟨P_shift, hPsh_in, hPsh_out, hPsh_ann, hPsh_open⟩ :=
    swSeamAlt_radialShift_piece4D sgn (α₀ := s31cMerTubeSeamAlpha) (α₁ := α_exit)
      (r_lo := r_end_0) (r_hi := r_end) (δ_w := δ_w)
      (by linarith [hαseam_gt, hδw_8]) (by linarith [hαex_hi_pi, hδw0]) (by linarith [hαex_lo, hLp0])
      hδw0 (by linarith [hδw_8]) hrend0_gt1 hrend0_lt (by linarith [hrend_hi, hμ16])
  -- 3. Join `P_shift` and `A_bot` in open room `V₁`:
  let V₁ : Set Euc4 := swSeamAltMerOpenBox (α_exit - 2 * δ_w) (α_exit + 2 * δ_w)
    (-(2 * δ_w)) (2 * δ_w) (r_end_0 - δ_w) (r_end_0 + δ_w)
  have hV1_open : IsOpen V₁ := swSeamAltMerOpenBox_isOpen (by linarith [hrend0_lt, hrend_hi, hμ16, hδw_36])
  have hSeam1 : ∀ q : attachingRegion,
      P_shift.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_bot.F (handleToEuc4 q.1) := fun q => by
    rw [hPsh_out q, hAbot_in q]
  have hSep1 : Disjoint (P_shift.F '' cdx25B_openAnnulus) (A_bot.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1, hr1a, hr1b, hEq1⟩ := hPsh_open z hz1
    have hα1_gt2 : 2 < α₁ := by linarith [hαseam_gt, hδw_8]
    have h1_bds : (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 :=
      ⟨⟨by linarith, by linarith [hαex_hi_pi, hδw0]⟩, by linarith [hδw_8], by linarith [hrend_hi, hμ16]⟩
    rcases hAbot_ann z hz2 with hB1 | hB2 | hB3 | hB4
    · rcases hB1 with ⟨α₂, ψ₂, v₂, hα2, hψ2, _, hv2, hEq2⟩
      have h2_bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
        ⟨⟨by linarith [(abs_le.mp hα2).1, (abs_le.mp hτ_hi).1, hδdesc_le, hτm64],
          by linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδdesc_le, hτm64, hpi3]⟩,
         by linarith [(abs_le.mp hψ2).1, (abs_le.mp hψ2).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hδdesc_le, hτm64],
         by linarith [hrflat_32]⟩
      have hc := swSeamAlt_merTube_coords_eq (α₂ := α₂) (ψ₂ := ψ₂) (v₂ := v₂)
        h1_bds.1 h1_bds.2.1 h1_bds.2.2 h2_bds.1 h2_bds.2.1 h2_bds.2.2
        (hEq1.symm.trans (hEq2.trans (by rw [s31cMerTubeChart4D_apply]; rfl)))
      linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδdesc_le, hτm64]
    · obtain ⟨α₂, ψ₂, v₂, hα2a, hα2b, hψ2, _, hv2, hEq2⟩ := cdx25B2_torusBox4D_mem_iff.mp hB2
      have hc := swSeamAlt_merTube_coords_eq (α₂ := α₂) (ψ₂ := ψ₂) (v₂ := v₂)
        h1_bds.1 h1_bds.2.1 h1_bds.2.2
        ⟨by linarith, by linarith⟩ (by linarith) (by linarith [hμ16])
        (hEq1.symm.trans (hEq2.trans (by rw [s31cMerTubeChart4D_apply]; rfl)))
      linarith
    · obtain ⟨α₂, ψ₂, v₂, hα2a, hα2b, hψ2, _, hv2, hEq2⟩ := cdx25B2_torusBox4D_mem_iff.mp hB3
      have hc := swSeamAlt_merTube_coords_eq (α₂ := α₂) (ψ₂ := ψ₂) (v₂ := v₂)
        h1_bds.1 h1_bds.2.1 h1_bds.2.2
        ⟨by linarith, by linarith⟩ (by linarith) (by linarith [hμ16])
        (hEq1.symm.trans (hEq2.trans (by rw [s31cMerTubeChart4D_apply]; rfl)))
      linarith
    · obtain ⟨α₂, ψ₂, v₂, hα2a, hα2b, hψ2, _, hv2, hEq2⟩ := cdx25B2_torusBox4D_mem_iff.mp hB4
      have hc := swSeamAlt_merTube_coords_eq (α₂ := α₂) (ψ₂ := ψ₂) (v₂ := v₂)
        h1_bds.1 h1_bds.2.1 h1_bds.2.2
        ⟨by linarith, by unfold s31cMerTubeSeamAlpha at hα2b; linarith [hα2b, hbd.1, hLp_ang, hδw_Lp8]⟩
        (by linarith [hδw_8]) (by linarith [hrend0_lt, hrend_hi, hμ16])
        (hEq1.symm.trans (hEq2.trans (by rw [s31cMerTubeChart4D_apply]; rfl)))
      rw [hc.2.2] at hr1a; linarith
  have hRoom1 : ∀ q : attachingRegion, A_bot.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [hAbot_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsw1 : |childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      exact mul_le_of_le_one_right hδw0.le hw1
    have hrv : ‖r_end_0 • q.1.1.1‖ = r_end_0 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith [(abs_le.mp hsw1).1]) (by linarith [(abs_le.mp hsw1).2])
      (by nlinarith only [(abs_le.mp hw0).1, hδw0])
      (by nlinarith only [(abs_le.mp hw0).2, hδw0]) (by linarith [hrv]) (by linarith [hrv])
  obtain ⟨Q_low, hQlow_in, hQlow_out, hQlow_sub, hQlow_open⟩ :=
    cdx25B2_join_annuli P_shift A_bot hV1_open hSeam1 hSep1 hRoom1
  -- 4. Build top adapter via compiled `ChildBWire_04A1B` at `d_ex = 1/4`, `δ_top = δ_w`:
  obtain ⟨A_top, hAtop_in, hAtop_out, hAtop_ann, hAtop_open⟩ :=
    childBWire_torus_topAdapter4D hp sgn hμ0 hτ_hi hφ_hi hd0 hd16 hσ0 hσ1
      (by norm_num : (0 : ℝ) < 1 / 4) le_rfl hδdesc0 (by linarith [hδdesc_le, hτm64])
      hδw0 hδw_desc hrflat_lo (by rw [hRbot_eq]; exact hrflat_hi_top)
      (by rw [hRbot_eq]; exact hAng) hPhi
      (by rw [show min (d / 4) ((1 / 4 : ℝ) * d / 4) = d / 16 by
            rw [min_eq_right (by linarith)]; ring]; exact hCos)
  -- 5. Join `Q_low` and `A_top` in open room `V₂`:
  let δ_top_r : ℝ := min ((r_flat - (1 + μ / 2)) / 2) ((1 + ε_s - ε_t0 * R_bot - r_flat) / 2)
  have hδtopr0 : 0 < δ_top_r := lt_min (by linarith) (by linarith)
  let V₂ : Set Euc4 := swSeamAltMerOpenBox (τ - 2 * δ_w) (τ + 2 * δ_w)
    (φ - 2 * δ_w) (φ + 2 * δ_w) (r_flat - δ_top_r) (r_flat + δ_top_r)
  have hV2_open : IsOpen V₂ := swSeamAltMerOpenBox_isOpen (by
    have h1 : δ_top_r ≤ (1 + ε_s - ε_t0 * R_bot - r_flat) / 2 := min_le_right _ _
    have h2 : r_flat + δ_top_r ≤ 1 + ε_s - ε_t0 * R_bot := by linarith [h1, hrflat_hi_top]
    dsimp only [R_bot] at h2
    nlinarith only [h2, hp.hεs_le, hp.hεt0_pos, hd0])
  have hSeam2 : ∀ q : attachingRegion,
      Q_low.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_top.F (handleToEuc4 q.1) := fun q => by
    rw [hQlow_out q, hAbot_out q, hAtop_in q]
  have hSep2 : Disjoint (Q_low.F '' cdx25B_openAnnulus) (A_top.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have hge : r_flat ≤ ‖torusThickInvV z‖ := (hAtop_ann z hz2).2
    have hlt : ‖torusThickInvV z‖ < r_flat := by
      rcases hQlow_open hz1 with (hP | hV) | hA
      · obtain ⟨α, ψ, v, _, _, _, hr1, hr2, hEq⟩ := hPsh_ann z hP
        rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hrend_hi, hμ16])]
        linarith [hrend_hi, hrflat_lo]
      · obtain ⟨α, ψ, v, _, _, _, _, hr1, hr2, hEq⟩ := swSeamAltMerOpenBox_mem_iff.mp hV
        rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith [hrend0_lo, hδw_36])
          (by linarith [hrend0_lt, hrend_hi, hμ16, hδw_36])]
        linarith [hrend0_lt, hδw_36, hrend_hi, hrflat_lo]
      · exact hAbot_open z hA
    linarith
  have hRoom2 : ∀ q : attachingRegion, A_top.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    rw [hAtop_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsw1 : |childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      exact mul_le_of_le_one_right hδw0.le hw1
    have hrv : ‖r_flat • q.1.1.1‖ = r_flat := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith [(abs_le.mp hsw1).2]) (by linarith [(abs_le.mp hsw1).1])
      (by nlinarith only [(abs_le.mp hw0).1, hδw0]) (by nlinarith only [(abs_le.mp hw0).2, hδw0])
      (by linarith [hrv]) (by linarith [hrv])
  obtain ⟨T, hT_in, hT_out, hT_sub, hT_open⟩ :=
    cdx25B2_join_annuli Q_low A_top hV2_open hSeam2 hSep2 hRoom2
  -- 6. Strict `‖torusThickInvV z‖ < 1 + ε_s - ε_t0` on all of `A_top.F '' cdx25B_annulus`:
  have hAtop_strict : ∀ z ∈ A_top.F '' cdx25B_annulus, ‖torusThickInvV z‖ < 1 + ε_s - ε_t0 := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hlt : ‖(euc4ToEuc2Prod q).1‖ < 3 / 2
    · rcases hAtop_open (A_top.F q) ⟨q, ⟨hq.1, hlt, hq.2.2⟩, rfl⟩ with h1 | ⟨u, w, R, hu1, hw1, hR1, hR2, hEq⟩
      · nlinarith only [h1, hp.hεt0_pos, hd0]
      · rw [hEq]; exact swSeamAlt02_pinched_norm_lt hp sgn hd0 hd16 hσ0 hσ1 hCos hR1.le
          (by linarith) hu1 hw1
    · have h32 : ‖(euc4ToEuc2Prod q).1‖ = 3 / 2 := le_antisymm hq.2.1 (le_of_not_gt hlt)
      let u : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod q).1
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32]; norm_num
      let q_att : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩,
        ⟨(euc4ToEuc2Prod q).2, mem_closedBall_zero_iff.mpr hq.2.2⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hq_eq : q = euc2ProdToEuc4 ((3 / 2 : ℝ) • q_att.1.1.1, q_att.1.2.1) := by
        have h1 : (3 / 2 : ℝ) • u = (euc4ToEuc2Prod q).1 := by dsimp only [u]; rw [smul_smul]; norm_num
        change q = euc2ProdToEuc4 ((3 / 2 : ℝ) • u, (euc4ToEuc2Prod q).2)
        rw [h1, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hq_eq, hAtop_out q_att]
      have hrew : ∀ i : Fin 2, (1 / 8 : ℝ) * (σ • (q_att.1.2 : Euc 2)) i = (σ / 8) * q_att.1.2.1 i := fun i => by
        simp [PiLp.smul_apply]; ring
      rw [hrew 0, hrew 1]
      exact swSeamAlt02_pinched_norm_lt hp sgn hd0 hd16 hσ0 hσ1 hCos le_rfl (by linarith)
        hu1 (mem_closedBall_zero_iff.mp q_att.1.2.2)
  -- 7. Package final theorem conclusions:
  refine ⟨δ_w, T, hδw0, hδw_max, hδw_cq4, hδw_desc, ?_, fun q => (hT_out q).trans (hAtop_out q), ?_, ?_⟩
  · intro q
    rw [hT_in q, hQlow_in q, hPsh_in q]
    congr 2; exact Prod.ext (by ext i; cases sgn <;> fin_cases i <;> simp [p₀, s31cSeamL_apply, childBWireSgnVal] <;> ring) rfl
  · intro z hz
    rcases hT_sub hz with (hQL | hV2) | hAT
    · rcases hQlow_sub hQL with (hPsh | hV1) | hAb
      · obtain ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, hEq⟩ := hPsh_ann z hPsh
        refine Or.inr (Or.inr (Or.inr (hEq ▸ swSeamAlt_merTube_mem_torusBox4D
          (by linarith [hαseam_gt, hδw_8]) (by linarith [hαex_cq]) (by linarith [hδw_cq4])
          (by dsimp only [e_seam] at hrend0_lo; linarith) hr2)))
      · obtain ⟨α, ψ, v, hα1, hα2, hψ1, hψ2, hr1, hr2, hEq⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
        refine Or.inr (Or.inr (Or.inr (hEq ▸ swSeamAlt_merTube_mem_torusBox4D
          (by linarith [hαex_lo, hLp0, hαseam_gt, hδw_8]) (by linarith [hαex_cq])
          (abs_le.mpr ⟨by linarith [hδw_cq4], by linarith [hδw_cq4]⟩)
          (by dsimp only [e_seam] at hrend0_lo; linarith [hδw_36])
          (by dsimp only [e_seam] at hrend0_hi; linarith [hδw_36]))))
      · rcases hAbot_ann z hAb with hB1 | hB2 | hB3 | hB4
        · rcases hB1 with ⟨α, ψ, v, hα, hψ, hr1, hr2, hEq⟩
          refine Or.inl ⟨⟨α, ψ, v, hα, hψ, hr1,
            by dsimp only [R_bot] at hrflat_hi_top; nlinarith only [hr2, hrflat_hi_top, hp.hεt0_pos, hd0], hEq⟩, ?_⟩
          rw [hEq, show torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
              s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) by rw [s31cMerTubeChart4D_apply]; rfl,
            swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hrflat_32])]
          dsimp only [R_bot] at hrflat_hi_top; nlinarith only [hr2, hrflat_hi_top, hp.hεt0_pos, hd0]
        · exact Or.inr (Or.inl hB2)
        · obtain ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hB3
          exact Or.inr (Or.inr (Or.inl (cdx25B2_torusBox4D_mem_iff.mpr
            ⟨α, ψ, v, hα1, hα2, hψ, by dsimp only [e_seam] at hr1; linarith, hr2, hEq⟩)))
        · obtain ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hB4
          exact Or.inr (Or.inr (Or.inr (cdx25B2_torusBox4D_mem_iff.mpr
            ⟨α, ψ, v, hα1, by linarith [hLp_cq, hδw_cq4], by linarith [hδw_cq4],
             by dsimp only [e_seam] at hr1; linarith, by linarith [hrend0_lt], hEq⟩)))
    · obtain ⟨α, ψ, v, hα1, hα2, hψ1, hψ2, hr1, hr2, hEq⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
      have htr1 : δ_top_r ≤ (r_flat - (1 + μ / 2)) / 2 := min_le_left _ _
      have htr2 : δ_top_r ≤ (1 + ε_s - ε_t0 * R_bot - r_flat) / 2 := min_le_right _ _
      refine Or.inl ⟨hEq ▸ swSeamAlt_merTube_mem_descentBand
        (abs_le.mpr ⟨by linarith [hδw_desc4], by linarith [hδw_desc4]⟩)
        (abs_le.mpr ⟨by linarith [hδw_desc4], by linarith [hδw_desc4]⟩)
        (by linarith)
        (by dsimp only [R_bot] at htr2 hrflat_hi_top; nlinarith only [hr2, htr2, hrflat_hi_top, hp.hεt0_pos, hd0]), ?_⟩
      rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith)
        (by dsimp only [R_bot] at htr2 hrflat_hi_top; nlinarith only [hr2, htr2, hrflat_hi_top, hp.hεs_le, hp.hεt0_pos, hd0])]
      dsimp only [R_bot] at htr2 hrflat_hi_top; nlinarith only [hr2, htr2, hrflat_hi_top, hp.hεt0_pos, hd0]
    · rcases (hAtop_ann z hAT).1 with ⟨α, ψ, v, hα, hψ, hr1, hr2, hEq⟩
      exact Or.inl ⟨⟨α, ψ, v, hα, hψ, by linarith, hr2, hEq⟩, hAtop_strict z hAT⟩
  · intro z hz
    rcases hT_open hz with (hQL | hV2) | hAT
    · refine Or.inl ?_
      have hlt_top : r_flat < 1 + ε_s - (1 + d) * ε_t0 := by
        dsimp only [R_bot] at hrflat_hi_top; nlinarith only [hrflat_hi_top, hp.hεt0_pos, hd0]
      rcases hQlow_sub hQL with (hPsh | hV1) | hAb
      · obtain ⟨α, ψ, v, _, _, _, hr1, hr2, hEq⟩ := hPsh_ann z hPsh
        rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hrend_hi, hμ16])]
        linarith [hrend_hi, hrflat_lo]
      · obtain ⟨α, ψ, v, _, _, _, _, hr1, hr2, hEq⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
        rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith [hrend0_lo, hδw_36])
          (by linarith [hrend0_lt, hrend_hi, hμ16, hδw_36])]
        linarith [hrend0_lt, hδw_36, hrend_hi, hrflat_lo]
      · rcases hAbot_ann z hAb with hB1 | hB2 | hB3 | hB4
        · rcases hB1 with ⟨α, ψ, v, _, _, hr1, hr2, hEq⟩
          rw [hEq, show torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
              s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) by rw [s31cMerTubeChart4D_apply]; rfl,
            swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hrflat_32])]
          linarith
        · obtain ⟨α, ψ, v, _, _, _, hr1, hr2, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hB2
          rw [hEq, show torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
              s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) by rw [s31cMerTubeChart4D_apply]; rfl,
            swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hμ16])]
          linarith [hrflat_lo]
        · obtain ⟨α, ψ, v, _, _, _, hr1, hr2, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hB3
          rw [hEq, show torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
              s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) by rw [s31cMerTubeChart4D_apply]; rfl,
            swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hμ16])]
          linarith [hrflat_lo]
        · obtain ⟨α, ψ, v, _, _, _, hr1, hr2, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hB4
          rw [hEq, show torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
              s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) by rw [s31cMerTubeChart4D_apply]; rfl,
            swSeamAlt_merTube_norm_torusThickInvV (by linarith) (by linarith [hrend0_lt, hrend_hi, hμ16])]
          linarith [hrend0_lt, hrend_hi, hrflat_lo]
    · obtain ⟨α, ψ, v, _, _, _, _, hr1, hr2, hEq⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
      have htr1 : δ_top_r ≤ (r_flat - (1 + μ / 2)) / 2 := min_le_left _ _
      have htr2 : δ_top_r ≤ (1 + ε_s - ε_t0 * R_bot - r_flat) / 2 := min_le_right _ _
      refine Or.inl ?_
      rw [hEq, swSeamAlt_merTube_norm_torusThickInvV (by linarith)
        (by dsimp only [R_bot] at htr2 hrflat_hi_top; nlinarith only [hr2, htr2, hrflat_hi_top, hp.hεs_le, hp.hεt0_pos, hd0])]
      dsimp only [R_bot] at htr2 hrflat_hi_top; nlinarith only [hr2, htr2, hrflat_hi_top, hp.hεt0_pos, hd0]
    · rcases hAtop_open z hAT with h1 | ⟨u, w, R, hu1, hw1, hR1, hR2, hEq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨u, w, R, hu1, hw1, hR1, by linarith, hEq⟩

end ZeroLPushTorusTube

#print axioms swSeamAltMerOpenBox_isOpen
#print axioms swSeamAlt_merTube_coords_eq
#print axioms swSeamAlt_radialShift_piece4D
#print axioms swSeamAlt_zeroLPush_torusTube4D

end Poincare4DModern.Core
