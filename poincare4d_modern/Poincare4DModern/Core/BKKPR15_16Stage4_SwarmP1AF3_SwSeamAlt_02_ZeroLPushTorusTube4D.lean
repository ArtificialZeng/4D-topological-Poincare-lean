import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A2_Torus3DCornerTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1A_TopCollarAndFlatten4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D

/-!
# Slot 3 Orthogonal Zero-`L_push` Stage-1 Torus Tube & Top Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_02_ZeroLPushTorusTube4D`)

Builds the complete Euclidean Stage-1 torus-side regular annulus `T : Cdx25B2RegularAnnulus Euc4`
starting directly at the exact seam angle `α = s31cMerTubeSeamAlpha` (`L_push = 0`!) and ending on
the exact thinned `s2bShellPinched false` inner face of `Cdx25B_92`'s wide shell departure, using
exclusively already-compiled primitives (`Cdx25B2_50A1`, `Cdx25B2_50A2`, `ChildBWire_04A1A`):

1. **Section 1**: Open `s31cMerTubeChart4D false` coordinate boxes (`swSeamAltMerOpenBox`) and
   exact coordinate recovery (`swSeamAlt_merTube_coords_eq`).
2. **Section 2**: Flat-`r` top straightening piece (`swSeamAlt_topStraighten_piece4D`, constant
   `s31cCircleIso false s 1`) joined with compiled `ChildBWire_04A1A` (`topFlatten` + `topCollar`)
   inside `childBWire_descentOpenBox` (`swSeamAlt_topAdapter_pinned4D`).
3. **Section 3 (`swSeamAlt_zeroLPush_torusTube4D`)**: Joins the 10-piece monotone `(α, r)` chain
   (`downToLeft` at `α_seam` → `horiz` → `leftToUp` at `3/8` → `vert` in `L_far` → `upToLeft` →
   `horiz` in `L_horiz` → `leftToUp` at `τ` → `vert (doIso := true)` into `L_vert` → top adapter)
   into ONE `Cdx25B2RegularAnnulus Euc4`, exporting exact seam-side `s31cSeamL (!sgn)` matching,
   exact 4-corridor containment, strict seam-neighborhood separation, and strict open-annulus
   shell-exit separation.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

/-! ## Section 2: Flat-`r` Top Straightening Piece & Top Adapter on Compiled `ChildBWire_04A1A` -/

section TopAdapterPinned

/-- Flat-`r` triangular frame straightening keeping `s31cCircleIso false s 1 u` fixed:
connects `(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0, r_flat • s31cCircleIso false s 1 u)` at
`‖u‖ = 1` smoothly onto `childBWire_topFlatten_piece4D`'s inner face at `‖u‖ = 3/2`. -/
theorem swSeamAlt_topStraighten_piece4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc δ_top r_flat r_mid_f : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hδtop0 : 0 < δ_top) (hδtop_lt : δ_top < δ_desc)
    (hrflat_lo : 1 + μ / 2 < r_flat)
    (hrflat_lt : r_flat < r_mid_f)
    (hrmid_hi : r_mid_f < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc) :
    let R_bot : ℝ := 1 + (1 + d_ex) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * δ_top * q.1.2.1 1,
                             φ + δ_top * q.1.2.1 0],
             r_flat • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1),
                             φ + (σ / 8) * q.1.2.1 0],
             r_mid_f • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        r_flat ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_mid_f) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus, ‖torusThickInvV z‖ < r_mid_f) := by
  intro R_bot
  have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
  have hRbot_lt2 : R_bot < 3 / 2 := by dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4]
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - 1))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ_01 : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_1 : χ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hχ_32 : χ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ - childBWireSgnVal sgn *
                      ((1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)),
                    φ + ((1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)) * p 1,
                    (3 - 2 * p 0) * r_flat + (2 * p 0 - 2) * r_mid_f]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 7 / 8 < p 0 ∧ p 0 < 13 / 8 ∧ |p 1| < 3 / 2 ∧ |p 2| < 3 / 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
       (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hpD
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hpD.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
    exact ⟨by linarith [hpD.1], by linarith [hpD.2.1], by linarith, by linarith⟩
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hχ0 : ContDiff ℝ ∞ (fun p : Euc 3 => χ (p 0)) := hχ_cd.comp hp0
    exact (cdx25B2_euc3_mk_contDiff
      (contDiff_const.sub (contDiff_const.mul
        ((((contDiff_const.sub hχ0).mul contDiff_const).mul hp2).add
         (((hχ0.mul contDiff_const).mul contDiff_const).mul (Real.contDiff_sin.comp (contDiff_const.mul hp2))))))
      (contDiff_const.add
        ((((contDiff_const.sub hχ0).mul contDiff_const).add (hχ0.mul contDiff_const)).mul hp1))
      (((contDiff_const.sub (contDiff_const.mul hp0)).mul contDiff_const).add
        (((contDiff_const.mul hp0).sub contDiff_const).mul contDiff_const))).contDiffOn
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hpU => by
    have hχd : HasFDerivAt (fun x : Euc 3 => χ (x 0))
        ((deriv χ (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
      ((hχ_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p (childBWire_proj3_hasFDerivAt 0 p)
    have hθd : HasFDerivAt (fun x : Euc 3 => (σ / 8) * x 2)
        ((σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (childBWire_proj3_hasFDerivAt 2 p).const_mul (σ / 8)
    have hsind : HasFDerivAt (fun x : Euc 3 => Real.sin ((σ / 8) * x 2))
        ((Real.cos ((σ / 8) * p 2) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_sin ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    set a_v : ℝ := -(childBWireSgnVal sgn * deriv χ (p 0) *
      (ε_t1 * R_bot * Real.sin ((σ / 8) * p 2) - δ_top * p 2))
    set b_v : ℝ := -(childBWireSgnVal sgn *
      ((1 - χ (p 0)) * δ_top + χ (p 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)))
    set e_v : ℝ := deriv χ (p 0) * (σ / 8 - δ_top) * p 1
    set f_v : ℝ := (1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)
    set c_v : ℝ := 2 * (r_mid_f - r_flat)
    have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
        (a_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         b_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have ht1 := ((hχd.const_sub 1).mul_const δ_top).mul (childBWire_proj3_hasFDerivAt 2 p)
      have ht2 := ((hχd.mul_const ε_t1).mul_const R_bot).mul hsind
      have hsub := ((ht1.add ht2).const_mul (childBWireSgnVal sgn)).const_sub τ
      refine hsub.congr_fderiv ?_; ext v; simp [smul_apply, add_apply, a_v, b_v]; ring
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        (e_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         f_v • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have hcoef := ((hχd.const_sub 1).mul_const δ_top).add (hχd.mul_const (σ / 8))
      have h := (hcoef.mul (childBWire_proj3_hasFDerivAt 1 p)).const_add φ
      refine h.congr_fderiv ?_; ext v; simp [smul_apply, add_apply, e_v, f_v]; ring
    have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
        (c_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have hp0_d := childBWire_proj3_hasFDerivAt 0 p
      have h := (((hp0_d.const_mul 2).const_sub 3).mul_const r_flat).add
        (((hp0_d.const_mul 2).sub_const 2).mul_const r_mid_f)
      refine h.congr_fderiv ?_; ext v; simp [smul_apply, add_apply, c_v]; ring
    have hcos_pos : 0 < Real.cos ((σ / 8) * p 2) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith only [(abs_lt.mp hpU.2.2.2).1, hσ0, hσ1, Real.two_le_pi],
         by nlinarith only [(abs_lt.mp hpU.2.2.2).2, hσ0, hσ1, Real.two_le_pi]⟩
    have ⟨hχ0, hχ1⟩ := hχ_01 (p 0)
    have hfv_pos : 0 < f_v := by
      dsimp only [f_v]
      have hmin : 0 < min δ_top (σ / 8) := lt_min hδtop0 (by positivity)
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (σ / 8), min_le_right δ_top (σ / 8)]
    have hbv_in_pos : 0 < (1 - χ (p 0)) * δ_top + χ (p 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) := by
      have h2pos : 0 < ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) :=
        mul_pos (mul_pos (mul_pos hp.hεt1_pos hRbot_pos) (by positivity)) hcos_pos
      have hmin : 0 < min δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)) := lt_min hδtop0 h2pos
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)),
        min_le_right δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2))]
    have hbv : b_v ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (childBWireSgnVal_ne_zero sgn) hbv_in_pos.ne')
    have hcv : c_v ≠ 0 := by dsimp only [c_v]; linarith
    have hdet : a_v * (0 : ℝ) - b_v * c_v ≠ 0 := by
      rw [mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero hbv hcv)
    exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hpU)).differentiableAt (by simp))
      h0d h1d h2d hfv_pos.ne' hdet
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hpD q hq hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp0 : p 0 = q 0 := by nlinarith only [h2, hrflat_lt]
    rw [hp0] at h0 h1
    have ⟨hχ0, hχ1⟩ := hχ_01 (q 0)
    have hf_pos : 0 < (1 - χ (q 0)) * δ_top + χ (q 0) * (σ / 8) := by
      have hmin : 0 < min δ_top (σ / 8) := lt_min hδtop0 (by positivity)
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (σ / 8), min_le_right δ_top (σ / 8)]
    have hp1 : p 1 = q 1 := by
      have hm : ((1 - χ (q 0)) * δ_top + χ (q 0) * (σ / 8)) * (p 1 - q 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hf_pos.ne')
    have hp2 : p 2 = q 2 := by
      have hp2_le : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
      have hq2_le : |q 2| ≤ 1 := by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hq.2.2]
      have hsin_strict : StrictMonoOn (fun x : ℝ => Real.sin ((σ / 8) * x)) (Set.Icc (-1) 1) := by
        intro a ha b hb hab
        refine Real.strictMonoOn_sin ?_ ?_ (by nlinarith only [hab, hσ0])
        · constructor <;> nlinarith only [ha.1, ha.2, hσ0, hσ1, Real.two_le_pi]
        · constructor <;> nlinarith only [hb.1, hb.2, hσ0, hσ1, Real.two_le_pi]
      have hsum : (1 - χ (q 0)) * δ_top * p 2 + χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2) =
          (1 - χ (q 0)) * δ_top * q 2 + χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * q 2) :=
        mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) (by linarith)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs := hsin_strict (abs_le.mp hp2_le) (abs_le.mp hq2_le) hlt
        have hpos : 0 < (1 - χ (q 0)) * δ_top * (q 2 - p 2) +
            χ (q 0) * ε_t1 * R_bot * (Real.sin ((σ / 8) * q 2) - Real.sin ((σ / 8) * p 2)) := by
          have ha : 0 < δ_top * (q 2 - p 2) := mul_pos hδtop0 (sub_pos.mpr hlt)
          have hb : 0 < ε_t1 * R_bot * (Real.sin ((σ / 8) * q 2) - Real.sin ((σ / 8) * p 2)) :=
            mul_pos (mul_pos hp.hεt1_pos hRbot_pos) (sub_pos.mpr hs)
          have hm := lt_min ha hb
          nlinarith only [hm, hχ0, hχ1, min_le_left (δ_top * (q 2 - p 2)) _, min_le_right (δ_top * (q 2 - p 2)) _]
        linarith
      · have hs := hsin_strict (abs_le.mp hq2_le) (abs_le.mp hp2_le) hgt
        have hpos : 0 < (1 - χ (q 0)) * δ_top * (p 2 - q 2) +
            χ (q 0) * ε_t1 * R_bot * (Real.sin ((σ / 8) * p 2) - Real.sin ((σ / 8) * q 2)) := by
          have ha : 0 < δ_top * (p 2 - q 2) := mul_pos hδtop0 (sub_pos.mpr hgt)
          have hb : 0 < ε_t1 * R_bot * (Real.sin ((σ / 8) * p 2) - Real.sin ((σ / 8) * q 2)) :=
            mul_pos (mul_pos hp.hεt1_pos hRbot_pos) (sub_pos.mpr hs)
          have hm := lt_min ha hb
          nlinarith only [hm, hχ0, hχ1, min_le_left (δ_top * (p 2 - q 2)) _, min_le_right (δ_top * (p 2 - q 2)) _]
        linarith
    ext i; fin_cases i <;> assumption
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hpU => by
    have ⟨hχ0, hχ1⟩ := hχ_01 (p 0)
    have hp1_abs : |p 1| < 3 / 2 := hpU.2.2.1
    have hp2_abs : |p 2| < 3 / 2 := hpU.2.2.2
    have hα_diff : |(G p) 0 - τ| < 3 / 2 * δ_desc := by
      change |τ - childBWireSgnVal sgn *
        ((1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)) - τ| < _
      rw [sub_sub_cancel_left, abs_neg, abs_mul, childBWireSgnVal_abs, one_mul]
      have h1 : |(1 - χ (p 0)) * δ_top * p 2| ≤ (1 - χ (p 0)) * δ_top * |p 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hδtop0]
      have hsin : |Real.sin ((σ / 8) * p 2)| ≤ (σ / 8) * |p 2| :=
        Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)])
      have h2 : |χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤
          χ (p 0) * (ε_t1 * R_bot * (σ / 8)) * |p 2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
        have hnn : 0 ≤ χ (p 0) * ε_t1 * R_bot := mul_nonneg (mul_nonneg hχ0 hp.hεt1_pos.le) hRbot_pos.le
        calc χ (p 0) * ε_t1 * R_bot * |Real.sin ((σ / 8) * p 2)|
            ≤ χ (p 0) * ε_t1 * R_bot * ((σ / 8) * |p 2|) := mul_le_mul_of_nonneg_left hsin hnn
          _ = χ (p 0) * (ε_t1 * R_bot * (σ / 8)) * |p 2| := by ring
      have htri := abs_add_le ((1 - χ (p 0)) * δ_top * p 2) (χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2))
      have hcoef : (1 - χ (p 0)) * δ_top + χ (p 0) * (ε_t1 * R_bot * (σ / 8)) ≤ δ_desc := by
        nlinarith only [hχ0, hχ1, hδtop_lt, hAng]
      have hle_tot : |(1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤
          δ_desc * |p 2| := by nlinarith only [htri, h1, h2, hcoef, abs_nonneg (p 2)]
      nlinarith only [hle_tot, hp2_abs, hδdesc0]
    have hψ_diff : |(G p) 1 - φ| < 3 / 2 * δ_desc := by
      change |φ + ((1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)) * p 1 - φ| < _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by nlinarith only [hχ0, hχ1, hδtop0, hσ0])]
      have hcoef : (1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8) ≤ δ_desc := by nlinarith only [hχ0, hχ1, hδtop_lt, hPhi]
      nlinarith only [hcoef, hp1_abs, hδdesc0, abs_nonneg (p 1)]
    have hG2_eq : (G p) 2 = r_flat + (2 * p 0 - 2) * (r_mid_f - r_flat) := by
      change (3 - 2 * p 0) * r_flat + (2 * p 0 - 2) * r_mid_f = _; ring
    have hrmid_lt2 : r_mid_f < 1 + 1 / 16 := by
      have : 0 < ε_t0 * R_bot := mul_pos hp.hεt0_pos hRbot_pos
      linarith [hp.hεs_le, hrmid_hi]
    refine ⟨by linarith [(abs_lt.mp hα_diff).1, (abs_le.mp hτ).1, hδdesc16],
      by linarith [(abs_lt.mp hα_diff).2, (abs_le.mp hτ).2, hδdesc16, Real.two_le_pi],
      by have := abs_add_le ((G p) 1 - φ) φ; rw [sub_add_cancel] at this; linarith [hψ_diff, hφ, hδdesc16],
      by rw [hG2_eq]; nlinarith only [hpU.1, hrflat_lo, hrflat_lt, hrmid_lt2, hμ],
      by rw [hG2_eq]; nlinarith only [hpU.2.1, hrflat_lo, hrflat_lt, hrmid_lt2, hμ]⟩
  let A := childBWire_regAnn_of_3D s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q
    have h1 := childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) zero_lt_one q.1.1.1 q.1.2.1 (mem_sphere_zero_iff_norm.mp q.2)
    rw [one_smul] at h1
    change A.F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    rw [h1]; dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hχ_1]
    congr 2
    · ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · congr 1; ring
  · intro q
    have h32 := childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by norm_num : (0 : ℝ) < 3 / 2)
      q.1.1.1 q.1.2.1 (mem_sphere_zero_iff_norm.mp q.2)
    rw [h32]; dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hχ_32]
    congr 2
    · ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · congr 1; ring
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    let p3 : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp3_mem : p3 ∈ {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
      refine ⟨hz.1, hz.2.1, ?_⟩
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hw : ‖w‖ ^ 2 ≤ 1 := by nlinarith only [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    have hw0_abs : |w 0| ≤ 1 := by nlinarith only [sq_abs (w 0), sq_nonneg (w 1), hp3_mem.2.2]
    have hw1_abs : |w 1| ≤ 1 := by nlinarith only [sq_abs (w 1), sq_nonneg (w 0), hp3_mem.2.2]
    have hbox := hG_box p3 (hU3_sub hp3_mem)
    have ⟨hχ0, hχ1⟩ := hχ_01 ‖u‖
    have hα_le : |(G p3) 0 - τ| ≤ δ_desc := by
      change |τ - childBWireSgnVal sgn *
        ((1 - χ ‖u‖) * δ_top * w 1 + χ ‖u‖ * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)) - τ| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_mul, childBWireSgnVal_abs, one_mul]
      have h1 : |(1 - χ ‖u‖) * δ_top * w 1| ≤ (1 - χ ‖u‖) * δ_top := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hδtop0]
        nlinarith only [hw1_abs, hχ0, hχ1, hδtop0]
      have hsin : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have h2 : |χ ‖u‖ * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)| ≤ χ ‖u‖ * (ε_t1 * R_bot * (σ / 8)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
        have hnn : 0 ≤ χ ‖u‖ * ε_t1 * R_bot := mul_nonneg (mul_nonneg hχ0 hp.hεt1_pos.le) hRbot_pos.le
        calc χ ‖u‖ * ε_t1 * R_bot * |Real.sin ((σ / 8) * w 1)|
            ≤ χ ‖u‖ * ε_t1 * R_bot * (σ / 8) := mul_le_mul_of_nonneg_left hsin hnn
          _ = χ ‖u‖ * (ε_t1 * R_bot * (σ / 8)) := by ring
      have htri := abs_add_le ((1 - χ ‖u‖) * δ_top * w 1) (χ ‖u‖ * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1))
      nlinarith only [htri, h1, h2, hχ0, hχ1, hδtop_lt, hAng]
    have hψ_le : |(G p3) 1 - φ| ≤ δ_desc := by
      change |φ + ((1 - χ ‖u‖) * δ_top + χ ‖u‖ * (σ / 8)) * w 0 - φ| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by nlinarith only [hχ0, hχ1, hδtop0, hσ0])]
      have hcoef : (1 - χ ‖u‖) * δ_top + χ ‖u‖ * (σ / 8) ≤ δ_desc := by nlinarith only [hχ0, hχ1, hδtop_lt, hPhi]
      nlinarith only [hcoef, hw0_abs, hδdesc0, abs_nonneg (w 0)]
    have hG2_lo : r_flat ≤ (G p3) 2 := by
      change r_flat ≤ (3 - 2 * ‖u‖) * r_flat + (2 * ‖u‖ - 2) * r_mid_f
      nlinarith only [hp3_mem.1, hrflat_lt]
    have hG2_hi : (G p3) 2 ≤ r_mid_f := by
      change (3 - 2 * ‖u‖) * r_flat + (2 * ‖u‖ - 2) * r_mid_f ≤ r_mid_f
      nlinarith only [hp3_mem.2.1, hrflat_lt]
    have hdir_n : ‖s31cCircleIso false s 1 (‖u‖⁻¹ • u)‖ = 1 := by
      rw [s31cCircleIso_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])),
        inv_mul_cancel₀ (by linarith [hz.1])]
    have hinv := childBWire_merTubeChart4D_false_inv (α := (G p3) 0) (ψ := (G p3) 1)
      (by linarith [hbox.2.2.2.1]) hbox.2.2.2.2 hdir_n
    have hFz : A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![(G p3) 0, (G p3) 1], (G p3) 2 • s31cCircleIso false s 1 (‖u‖⁻¹ • u))) := rfl
    rw [hFz, hinv.2.2.2]
    have hr_band_hi : (G p3) 2 ≤ 1 + ε_s - ε_t0 := by
      have : ε_t0 ≤ ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0, hdex0]
      linarith
    refine ⟨⟨(G p3) 0, (G p3) 1, (G p3) 2 • s31cCircleIso false s 1 (‖u‖⁻¹ • u),
      hα_le, hψ_le, ?_, ?_, by rw [s31cMerTubeChart4D_apply]; rfl⟩, hG2_lo, hG2_hi⟩
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [hbox.2.2.2.1]), hdir_n, mul_one]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [hbox.2.2.2.1]), hdir_n, mul_one]; exact hr_band_hi
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    let p3 : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp3_mem : p3 ∈ {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
      refine ⟨hz.1, hz.2.1.le, ?_⟩
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hw : ‖w‖ ^ 2 ≤ 1 := by nlinarith only [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    have hbox := hG_box p3 (hU3_sub hp3_mem)
    have hdir_n : ‖s31cCircleIso false s 1 (‖u‖⁻¹ • u)‖ = 1 := by
      rw [s31cCircleIso_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])),
        inv_mul_cancel₀ (by linarith [hz.1])]
    have hinv := childBWire_merTubeChart4D_false_inv (α := (G p3) 0) (ψ := (G p3) 1)
      (by linarith [hbox.2.2.2.1]) hbox.2.2.2.2 hdir_n
    have hFz : A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![(G p3) 0, (G p3) 1], (G p3) 2 • s31cCircleIso false s 1 (‖u‖⁻¹ • u))) := rfl
    rw [hFz, hinv.2.2.2]
    change (3 - 2 * ‖u‖) * r_flat + (2 * ‖u‖ - 2) * r_mid_f < r_mid_f
    nlinarith only [hz.2.1, hrflat_lt]

/-- Complete top adapter joining `swSeamAlt_topStraighten_piece4D` with compiled
`ChildBWire_04A1A` (`topFlatten` + `topCollar`) inside `childBWire_descentOpenBox`. -/
theorem swSeamAlt_topAdapter_pinned4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ δ_desc δ_top r_flat : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hδtop0 : 0 < δ_top) (hδtop_lt : δ_top < δ_desc)
    (hrflat_lo : 1 + μ / 2 < r_flat)
    (hrflat_hi : r_flat < 1 + ε_s - ε_t0 * (1 + (5 / 4 : ℝ) * d))
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * δ_top * q.1.2.1 1,
                             φ + δ_top * q.1.2.1 0],
             r_flat • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        r_flat ≤ ‖torusThickInvV z‖) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus,
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  have hRbot_eq : 1 + (1 + (1 / 4 : ℝ)) * d = R_bot := by dsimp only [R_bot]; ring
  have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0]
  have hCos' : (σ / 8) ^ 2 / 2 < min (d / 4) ((1 / 4 : ℝ) * d / 4) := by
    rw [min_eq_right (by linarith)]; linarith
  let r_mid_f : ℝ := (r_flat + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrmid_gt : r_flat < r_mid_f := by dsimp only [r_mid_f]; linarith
  have hrmid_lt : r_mid_f < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_mid_f]; linarith
  have hLo : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := lt_trans hrflat_lo hrflat_hi
  have hrmid_lo : 1 + μ / 2 < r_mid_f := lt_trans hrflat_lo hrmid_gt
  obtain ⟨A_col, hCol_out, hCol_in, hCol_ann, hCol_open⟩ :=
    childBWire_topCollar_piece4D (d_ex := 1 / 4) hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 (by rwa [hRbot_eq]) (by rwa [hRbot_eq]) hPhi hCos'
  obtain ⟨A_fl, hFl_out, hFl_in, hFl_ann, hFl_open⟩ :=
    childBWire_topFlatten_piece4D (d_ex := 1 / 4) hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 hrmid_lo (by rwa [hRbot_eq]) (by rwa [hRbot_eq]) hPhi hCos'
  obtain ⟨A_st, hSt_in, hSt_out, hSt_ann, hSt_open⟩ :=
    swSeamAlt_topStraighten_piece4D (d_ex := 1 / 4) hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 hδtop0 hδtop_lt hrflat_lo hrmid_gt
      (by rwa [hRbot_eq]) (by rwa [hRbot_eq]) hPhi
  let V₁ : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - ε_t0 * R_bot)
  let V₂ : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - (1 + d) * ε_t0)
  have hV1_open : IsOpen V₁ := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hV2_open : IsOpen V₂ := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hBound1_le2 : 1 + ε_s - ε_t0 * R_bot ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hRbot_pos]
  have hBound2_le2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
  have hSeam1_V1 : ∀ q : attachingRegion, A_fl.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [hFl_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [hRbot_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ ε_t1 * R_bot * (σ / 8) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg hp.hεt1_pos.le hRbot_pos.le)
        _ < δ_desc := hAng
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hdir_n : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 := by
      rw [s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hdir_n hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hrmid_gt hrmid_lt hBound1_le2
  have hSeam2_V2 : ∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    rw [hCol_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [hRbot_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ ε_t1 * R_bot * (σ / 8) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg hp.hεt1_pos.le hRbot_pos.le)
        _ < δ_desc := hAng
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * (1 + (1 + 1 / 4) * d) * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hdir_n : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 := by
      rw [s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2]
    have hcos_lo : 1 - d / 16 < Real.cos ((σ / 8) * q.1.2.1 1) := by
      have h1 := childBWire_one_sub_cos_le ((σ / 8) * q.1.2.1 1)
      have hsq : ((σ / 8) * q.1.2.1 1) ^ 2 ≤ (σ / 8) ^ 2 := by
        have hle : |q.1.2.1 1| ^ 2 ≤ 1 := by nlinarith only [abs_nonneg (q.1.2.1 1), hw1_abs]
        rw [sq_abs] at hle; nlinarith only [hle, sq_nonneg (σ / 8)]
      linarith
    have hr_lo : r_flat < 1 + ε_s - ε_t0 * (1 + (1 + 1 / 4) * d) * Real.cos ((σ / 8) * q.1.2.1 1) := by
      rw [hRbot_eq]
      have hrc : R_bot * Real.cos ((σ / 8) * q.1.2.1 1) ≤ R_bot := by nlinarith only [hRbot_pos, Real.cos_le_one ((σ / 8) * q.1.2.1 1)]
      nlinarith only [hrc, hp.hεt0_pos, hrflat_hi]
    have hr_hi : 1 + ε_s - ε_t0 * (1 + (1 + 1 / 4) * d) * Real.cos ((σ / 8) * q.1.2.1 1) < 1 + ε_s - (1 + d) * ε_t0 := by
      rw [hRbot_eq]
      have hrc : 1 + d < R_bot * Real.cos ((σ / 8) * q.1.2.1 1) := by
        dsimp only [R_bot]; nlinarith only [hcos_lo, hd0, hd16]
      nlinarith only [hrc, hp.hεt0_pos]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hdir_n hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hr_lo hr_hi hBound2_le2
  have hSep1 : Disjoint (A_st.F '' cdx25B_openAnnulus) (A_fl.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    linarith [hSt_open z hz1, (hFl_ann z hz2).2.1]
  obtain ⟨A₁₂, h12_in, h12_out, h12_sub, h12_open⟩ :=
    cdx25B2_join_annuli A_st A_fl hV1_open (fun q => (hSt_out q).trans (hFl_in q).symm) hSep1 hSeam1_V1
  have hSep2 : Disjoint (A₁₂.F '' cdx25B_openAnnulus) (A_col.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨_, hcol_lo, _, α, hα_lt, hθ_eq, hpol_le⟩ := hCol_ann z hz2
    rw [hRbot_eq] at hcol_lo hpol_le
    rcases h12_open hz1 with (hSt | hV1) | hFl
    · linarith [(hSt_ann z hSt).2.2, hrmid_lt, hcol_lo]
    · linarith [(childBWire_descentOpenBox_subset hV1).2.2, hcol_lo]
    · have hpol_gt := hFl_open z hFl α hα_lt hθ_eq
      rw [hRbot_eq] at hpol_gt; linarith
  obtain ⟨A, hA_in, hA_out, hA_sub, hA_open⟩ :=
    cdx25B2_join_annuli A₁₂ A_col hV2_open
      (fun q => (h12_out q).trans ((hFl_out q).trans (hCol_in q).symm)) hSep2 hSeam2_V2
  have hV1_band : V₁ ⊆ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) := by
    intro z hz
    obtain ⟨⟨α, ψ, v, hα, hψ, ha, hb, hEq⟩, _, _⟩ := childBWire_descentOpenBox_subset hz
    have hle : 1 + ε_s - ε_t0 * R_bot ≤ 1 + ε_s - ε_t0 := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
    exact ⟨α, ψ, v, hα, hψ, by linarith, by linarith, hEq⟩
  have hV2_band : V₂ ⊆ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) := by
    intro z hz
    obtain ⟨⟨α, ψ, v, hα, hψ, ha, hb, hEq⟩, _, _⟩ := childBWire_descentOpenBox_subset hz
    have hle : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
    exact ⟨α, ψ, v, hα, hψ, by linarith, by linarith, hEq⟩
  refine ⟨A, fun q => (hA_in q).trans ((h12_in q).trans (hSt_in q)),
    fun q => (hA_out q).trans (hCol_out q), ?_, ?_⟩
  · intro z hz
    rcases hA_sub hz with (h12 | hV2) | hCol
    · rcases h12_sub h12 with (hSt | hV1) | hFl
      · exact ⟨(hSt_ann z hSt).1, (hSt_ann z hSt).2.1⟩
      · exact ⟨hV1_band hV1, (childBWire_descentOpenBox_subset hV1).2.1.le⟩
      · exact ⟨(hFl_ann z hFl).1, by linarith [(hFl_ann z hFl).2.1, hrmid_gt]⟩
    · exact ⟨hV2_band hV2, (childBWire_descentOpenBox_subset hV2).2.1.le⟩
    · have hc := hCol_ann z hCol; rw [hRbot_eq] at hc
      exact ⟨hc.1, by linarith [hc.2.1, hrflat_hi]⟩
  · intro z hz
    rcases hA_open hz with (h12 | hV2) | hCol
    · left
      rcases h12_sub h12 with (hSt | hV1) | hFl
      · have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
        linarith [(hSt_ann z hSt).2.2, hrmid_lt, h1]
      · have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
        linarith [(childBWire_descentOpenBox_subset hV1).2.2, h1]
      · exact (hFl_ann z hFl).2.2.2
    · left; exact (childBWire_descentOpenBox_subset hV2).2.2
    · right; have hc := hCol_open z hCol; rwa [hRbot_eq] at hc

end TopAdapterPinned

/-! ## Section 3: Complete Zero-`L_push` Stage-1 Torus Tube (`α_seam → Top Shell Exit`) -/

section ZeroLPushTorusTube

/-- **Complete Zero-`L_push` Stage-1 Torus Tube (`swSeamAlt_zeroLPush_torusTube4D`)**:
For any prescribed seam radius `1 < r_end ≤ 1 + μ / 32` and width cap `δ_w_max > 0`, constructs
`(δ_w, T)` (`0 < δ_w ≤ δ_w_max`) where `T : Cdx25B2RegularAnnulus Euc4` connects:
- `‖u‖ = 1`: `s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀ + δ_w • s31cSeamL (!sgn) w, r_end • u))`
  (matching `SwSeamAlt_01A.swSeamAlt_euc_seamBridge` with `L_end = s31cSeamL (!sgn)` at `L_push = 0`!),
- `‖u‖ = 3/2`: exact thinned `s2bShellPinched false` departure at `(d, σ)`,
with exact 4-box corridor containment, strict seam-neighborhood decomposition (for 4-line
disjointness from `Φ_seam`), and strict open-annulus clearance from the wide shell exit! -/
theorem swSeamAlt_zeroLPush_torusTube4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc r_end δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 32)
    (hφ_hi : |φ| ≤ 1 / 64)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (hrend1 : 1 < r_end) (hrend_hi : r_end ≤ 1 + μ / 32)
    (hδwmax0 : 0 < δ_w_max) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    ∃ (δ_w : ℝ) (T : Cdx25B2RegularAnnulus Euc4),
      0 < δ_w ∧ δ_w ≤ δ_w_max ∧ δ_w ≤ (r_end - 1) / 64 ∧ δ_w < δ_desc ∧
      (∀ q : attachingRegion,
        T.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ z ∈ T.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + (r_end - 1) / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - (3 / 2 : ℝ) * δ_w) (2 * δ_w)
          (1 + (r_end - 1) / 2) r_end ∨
        z ∈ cdx25B2_torusBox4D (s31cMerTubeSeamAlpha - (r_end - 1) / 4) (s31cMerTubeSeamAlpha + δ_w)
          δ_w (1 + (r_end - 1) / 2) r_end) ∧
      (∀ z ∈ T.F '' cdx25B_openAnnulus,
        (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
          ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + (r_end - 1) / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + δ_w) (2 * δ_w)
          (1 + (r_end - 1) / 2) r_end ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro p₀ R_bot
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hseam_ang := s31cMerTubeSeamAngle_bounds
  have hαseam_lo : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by unfold s31cMerTubeSeamAlpha; linarith
  have hαseam_hi : s31cMerTubeSeamAlpha < Real.pi := by unfold s31cMerTubeSeamAlpha; linarith
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hδdesc16 : δ_desc ≤ 1 / 16 := by linarith
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by
    have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
      have : ε_t0 * R_bot ≤ (ε_s / 16) * 2 := by gcongr
      linarith
    linarith [hp.hεs0]
  let r_flat : ℝ := (1 + μ / 2 + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrflat_lo : 1 + μ / 2 < r_flat := by dsimp only [r_flat]; linarith
  have hrflat_hi : r_flat < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_flat]; linarith
  have hrflat_lt2 : r_flat < 2 := by
    have hnn : 0 ≤ ε_t0 * R_bot := by dsimp only [R_bot]; positivity
    dsimp only [r_flat]; linarith [hp.hεs_le, hμ_le]
  -- Extract two quarter-turn models: tiny `Q_bot` at the seam and `Q_mid` for the three interior bends.
  let L_q_bot : ℝ := (r_end - 1) / 8
  have hLq_bot0 : 0 < L_q_bot := by dsimp only [L_q_bot]; linarith
  obtain ⟨Q_bot⟩ := cdx25B2_exists_quarterTurnData hLq_bot0
  let L_q_mid : ℝ := min (τ_m / 128) (μ / 64)
  have hLq_mid0 : 0 < L_q_mid := lt_min (by positivity) (by positivity)
  have hLq_mid_τ : L_q_mid ≤ τ_m / 128 := min_le_left _ _
  have hLq_mid_μ : L_q_mid ≤ μ / 64 := min_le_right _ _
  obtain ⟨Q_mid⟩ := cdx25B2_exists_quarterTurnData hLq_mid0
  -- Choose ONE uniform tube half-width `δ_w` satisfying every piece & join room bound:
  let δ_w : ℝ := min δ_w_max (min (1 / (4 * Q_bot.M_q)) (min (1 / (4 * Q_mid.M_q))
    (min (L_q_bot / 8) (min (Q_bot.α₁ / 4) (min (L_q_mid / 8) (min (Q_mid.α₁ / 4)
      (min (δ_desc / 8) (min (s31cMerTubeSeamAngle / 4) (μ / 256)))))))))
  have hδw0 : 0 < δ_w :=
    lt_min hδwmax0 (lt_min (div_pos one_pos (by linarith [Q_bot.hMq]))
      (lt_min (div_pos one_pos (by linarith [Q_mid.hMq]))
        (lt_min (by positivity) (lt_min (by linarith [Q_bot.hα1_pos])
          (lt_min (by positivity) (lt_min (by linarith [Q_mid.hα1_pos])
            (lt_min (by positivity) (lt_min (by linarith [hseam_ang.1]) (by positivity)))))))))
  have hδw_max : δ_w ≤ δ_w_max := min_le_left _ _
  have hδw_Qbot : δ_w ≤ 1 / (4 * Q_bot.M_q) := (min_le_right _ _).trans (min_le_left _ _)
  have hδw_Qmid : δ_w ≤ 1 / (4 * Q_mid.M_q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδw_Lqbot : δ_w ≤ L_q_bot / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδw_αbot : δ_w ≤ Q_bot.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδw_Lqmid : δ_w ≤ L_q_mid / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδw_αmid : δ_w ≤ Q_mid.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδw_desc : δ_w ≤ δ_desc / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hδw_ang : δ_w ≤ s31cMerTubeSeamAngle / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have hδw_μ : δ_w ≤ μ / 256 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
  have hδw_64 : δ_w ≤ (r_end - 1) / 64 := by dsimp only [L_q_bot] at hδw_Lqbot; linarith
  -- Key coordinates along the monotone `(α, r)` staircase:
  let sgn_u : ℝ := -childBWireSgnVal sgn
  have hsgn_abs : |sgn_u| = 1 := by dsimp only [sgn_u]; rw [abs_neg, childBWireSgnVal_abs]
  let α_0_out : ℝ := s31cMerTubeSeamAlpha - (Q_bot.r₁ + 2 * δ_w)
  let r_1_bot : ℝ := r_end - Q_bot.α₁
  let α_1_in : ℝ := (3 / 8 : ℝ) + Q_mid.α₁
  let r_2_lo : ℝ := r_1_bot + (Q_mid.r₁ + 2 * δ_w)
  let r_5 : ℝ := 1 + 3 * μ / 16
  let r_3_lo : ℝ := r_5 - Q_mid.α₁
  let α_3_out : ℝ := (3 / 8 : ℝ) - (Q_mid.r₁ + 2 * δ_w)
  let α_5_in : ℝ := τ + Q_mid.α₁
  let r_6_lo : ℝ := r_5 + (Q_mid.r₁ + 2 * δ_w)
  have hr1_lo : 1 + (7 / 8 : ℝ) * (r_end - 1) ≤ r_1_bot := by
    dsimp only [r_1_bot, L_q_bot] at *; linarith [Q_bot.hα1_le]
  have hα0_gt2 : (2 : ℝ) + δ_w < α_0_out := by
    dsimp only [α_0_out, L_q_bot] at *; linarith [Q_bot.hr1_le, hαseam_lo, hrend_hi, hμ16, hδw_Lqbot]
  have hα0_hi : α_0_out ≤ s31cMerTubeSeamAlpha - 2 * δ_w := by dsimp only [α_0_out]; linarith [Q_bot.hr1_nonneg]
  have hα0_lo : s31cMerTubeSeamAlpha - (r_end - 1) / 4 ≤ α_0_out := by
    dsimp only [α_0_out, L_q_bot] at *; linarith [Q_bot.hr1_le, hδw_Lqbot]
  have hr2_lt_r3 : r_2_lo < r_3_lo := by
    dsimp only [r_2_lo, r_3_lo, r_5, r_1_bot]; linarith [Q_bot.hα1_pos, Q_mid.hr1_le, Q_mid.hα1_le, hrend_hi, hLq_mid_μ, hδw_μ]
  have hα5_lt_α3 : α_5_in < α_3_out := by
    dsimp only [α_5_in, α_3_out]; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid]
  have hr6_lt_rflat : r_6_lo < r_flat := by
    dsimp only [r_6_lo, r_5]; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hrflat_lo]
  have hr6_lt_qtr : r_6_lo + δ_w < 1 + μ / 4 := by
    dsimp only [r_6_lo, r_5]; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ]
  -- Construct all 9 pieces directly from compiled `50A1`, `50A2`, and `swSeamAlt_topAdapter_pinned4D`:
  -- Piece 0a (`downToLeft` at `α_seam, ψ=0, r_end`):
  obtain ⟨P0a, h0a_in, h0a_out, h0a_rng⟩ :=
    cdx25B2_corner_tube4D .downToLeft Q_bot (α_start := s31cMerTubeSeamAlpha) (ψ₀ := 0) (r_start := r_end)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδw_Qbot hsgn_abs
      (by simp only [abs_zero, zero_add]; linarith [hδw_μ, hμ16])
      (by dsimp only [L_q_bot]; linarith [hαseam_lo, hrend_hi, hμ16, hδw_Lqbot])
      (by unfold s31cMerTubeSeamAlpha; linarith [hδw_ang, hseam_ang.1])
      (by dsimp only [L_q_bot]; linarith [hrend1, hδw_Lqbot])
      (by dsimp only [L_q_bot]; linarith [hrend_hi, hμ16, hδw_Lqbot])
  -- Piece 0b (`horiz` `-α` at `r_1_bot`, `ψ = 0`, `α_0_out → α_1_in`):
  obtain ⟨P0b, h0b_in, h0b_out, h0b_rng⟩ :=
    cdx25B2_horiz_tube4D (α_start := α_0_out) (α_end := α_1_in) (ψ_start := 0) (ψ_end := 0)
      (r₀ := r_1_bot) (δ_w := δ_w) (sgn_r := sgn_u)
      (by dsimp only [α_1_in]; linarith [hα0_gt2, Q_mid.hα1_le, hLq_mid_τ, hτm64]) hδw0 hsgn_abs
      (by dsimp only [α_1_in]; linarith [Q_mid.hα1_pos])
      (by linarith [hα0_hi, hαseam_hi, hδw0])
      (by simp only [abs_zero, max_self, zero_add]; linarith [hδw_μ, hμ16])
      (by linarith [hr1_lo, hδw_64, hrend1])
      (by dsimp only [r_1_bot]; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ])
  -- Piece 1 (`leftToUp` at `α_1_in, ψ=0, r_1_bot`):
  obtain ⟨P1, h1_in, h1_out, h1_rng⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q_mid (α_start := α_1_in) (ψ₀ := 0) (r_start := r_1_bot)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδw_Qmid hsgn_abs
      (by simp only [abs_zero, zero_add]; linarith [hδw_μ, hμ16])
      (by dsimp only [α_1_in]; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid])
      (by dsimp only [α_1_in]; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3])
      (by linarith [hr1_lo, hLq_mid_μ, hδw_μ, hμ16, hrend1])
      (by dsimp only [r_1_bot]; linarith [Q_bot.hα1_pos, hrend_hi, hLq_mid_μ, hδw_μ, hμ16])
  -- Piece 2 (`vert` `+r` at `3/8, ψ=0`, `r_2_lo → r_3_lo`, `doIso = false`):
  obtain ⟨P2, h2_in, h2_out, h2_rng⟩ :=
    cdx25B2_vert_tube4D 0 false (α₀ := 3 / 8) (ψ₀ := 0) (r_start := r_2_lo) (r_end := r_3_lo)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) hr2_lt_r3 hδw0 hδw0 hsgn_abs
      (by rw [max_self]; linarith [hδw_μ, hμ16])
      (by rw [max_self]; linarith [hδw_μ, hμ16, hpi3])
      (by rw [max_self, abs_zero, zero_add]; linarith [hδw_μ, hμ16])
      (by dsimp only [r_2_lo]; linarith [hr1_lo, Q_mid.hr1_nonneg, hδw0, hrend1])
      (by dsimp only [r_3_lo, r_5]; linarith [Q_mid.hα1_pos, hμ16])
  -- Piece 3 (`upToLeft` at `3/8, ψ=0, r_3_lo`):
  obtain ⟨P3, h3_in, h3_out, h3_rng⟩ :=
    cdx25B2_corner_tube4D .upToLeft Q_mid (α_start := 3 / 8) (ψ₀ := 0) (r_start := r_3_lo)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδw_Qmid hsgn_abs
      (by simp only [abs_zero, zero_add]; linarith [hδw_μ, hμ16])
      (by linarith [hLq_mid_τ, hτm64, hδw_Lqmid])
      (by linarith [hδw_μ, hμ16, hpi3])
      (by dsimp only [r_3_lo, r_5]; linarith [Q_mid.hα1_le, hLq_mid_μ, hδw_μ, hμ16])
      (by dsimp only [r_3_lo, r_5]; linarith [Q_mid.hα1_pos, hLq_mid_μ, hδw_μ, hμ16])
  -- Piece 4 (`horiz` `-α` at `r_5`, `ψ : 0 → φ`, `α_3_out → α_5_in`):
  obtain ⟨P4, h4_in, h4_out, h4_rng⟩ :=
    cdx25B2_horiz_tube4D (α_start := α_3_out) (α_end := α_5_in) (ψ_start := 0) (ψ_end := φ)
      (r₀ := r_5) (δ_w := δ_w) (sgn_r := sgn_u) hα5_lt_α3 hδw0 hsgn_abs
      (by dsimp only [α_5_in]; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos])
      (by dsimp only [α_3_out]; linarith [Q_mid.hr1_nonneg, hδw0, hpi3])
      (by rw [abs_zero, max_eq_right (abs_nonneg φ)]; linarith [hφ_hi, hδw_μ, hμ16])
      (by dsimp only [r_5]; linarith [hμ0, hδw_μ])
      (by dsimp only [r_5]; linarith [hμ16, hδw_μ])
  -- Piece 5 (`leftToUp` at `α_5_in, ψ=φ, r_5`):
  obtain ⟨P5, h5_in, h5_out, h5_rng⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q_mid (α_start := α_5_in) (ψ₀ := φ) (r_start := r_5)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδw_Qmid hsgn_abs
      (by linarith [hφ_hi, hδw_μ, hμ16])
      (by dsimp only [α_5_in]; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid])
      (by dsimp only [α_5_in]; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3])
      (by dsimp only [r_5]; linarith [hμ0, hLq_mid_μ, hδw_μ])
      (by dsimp only [r_5]; linarith [hμ16, hLq_mid_μ, hδw_μ])
  -- Piece 6 (`vert` `+r` at `τ, ψ=φ`, `r_6_lo → r_flat`, `doIso = true`!):
  obtain ⟨P6, h6_in, h6_out, h6_rng⟩ :=
    cdx25B2_vert_tube4D s true (α₀ := τ) (ψ₀ := φ) (r_start := r_6_lo) (r_end := r_flat)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) hr6_lt_rflat hδw0 hδw0 hsgn_abs
      (by rw [max_self]; linarith [(abs_le.mp hτ_hi).1, hδw_μ, hμ16])
      (by rw [max_self]; linarith [(abs_le.mp hτ_hi).2, hδw_μ, hμ16, hpi3])
      (by rw [max_self]; linarith [hφ_hi, hδw_μ, hμ16])
      (by dsimp only [r_6_lo, r_5]; linarith [hμ0, Q_mid.hr1_nonneg, hδw0])
      hrflat_lt2
  -- Piece 7 (`swSeamAlt_topAdapter_pinned4D` from `r_flat` to exact `s2bShellPinched` exit):
  obtain ⟨P7, h7_in, h7_out, h7_ann, h7_open⟩ :=
    swSeamAlt_topAdapter_pinned4D hp sgn hμ0 (hτ_hi.trans (by norm_num)) (hφ_hi.trans (by norm_num))
      hd0 hd16 hσ0 hσ1 hδdesc0 hδdesc16 hδw0 (by linarith) hrflat_lo hrflat_hi hAng hPhi hCos
  -- Helper: extract `(α, ψ, v)` bounds for every point of `P7` (`cdxUltra25_radialDescentBand` implies `α ≤ τ + δ_desc < 1/4`, `r ≥ r_flat`):
  have h7_coords : ∀ z ∈ P7.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      |α - τ| ≤ δ_desc ∧ |ψ - φ| ≤ δ_desc ∧ r_flat ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_s - ε_t0 ∧
      z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    intro z hz
    obtain ⟨⟨α, ψ, v, hα, hψ, _, hr_hi, hEq⟩, hr_lo⟩ := h7_ann z hz
    have hEq' : z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
      rw [hEq, s31cMerTubeChart4D_apply]; rfl
    have hvn : ‖v‖ = ‖torusThickInvV z‖ := by
      have hv_lt2 : ‖v‖ < 2 := by linarith [hp.hεs_le, hp.hεt0_pos]
      have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hv_c (i : Fin 2) : |v i| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv_lt2
      have hI := torusThickInv_leftInverse_open h1 h2 (hv_c 0) (hv_c 1)
      rw [hEq, hI.2.2.1]
    exact ⟨α, ψ, v, hα, hψ, hvn ▸ hr_lo, hr_hi, hEq'⟩
  -- Join the 9 pieces sequentially using explicit open `swSeamAltMerOpenBox` seam rooms!
  -- Step 1: Join `P0a` and `P0b` in `V₀`:
  let V₀ := swSeamAltMerOpenBox (α_0_out - δ_w / 4) (α_0_out + δ_w / 4)
    (-(3 / 2 : ℝ) * δ_w) ((3 / 2 : ℝ) * δ_w) (r_1_bot - (3 / 2 : ℝ) * δ_w) (r_1_bot + (3 / 2 : ℝ) * δ_w)
  have hV0_open : IsOpen V₀ := swSeamAltMerOpenBox_isOpen
    (by dsimp only [r_1_bot]; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ])
  have hSep_0a0b : Disjoint (P0a.F '' cdx25B_openAnnulus) (P0b.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, hr1a, hr1b, hgt⟩, he1⟩ := h0a_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, hα2a, hα2b, _, hψ2a, hψ2b, hr2a, hr2b, he2⟩ := h0b_rng q₂ hq₂
    have ⟨hαeq, _, _⟩ := swSeamAlt_merTube_coords_eq
      ⟨by linarith [hα0_gt2, hα1a], by unfold s31cMerTubeSeamAlpha at hα1b ⊢; linarith [hδw_ang, hseam_ang.1]⟩
      (by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16])
      (by linarith [hr1b, hrend_hi, hμ16])
      ⟨by dsimp only [α_1_in] at hα2a; linarith [Q_mid.hα1_pos], by linarith [hα2b, hα0_hi, hαseam_hi, hδw0]⟩
      (by rw [min_self, max_self] at hψ2a hψ2b; exact abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
      (by dsimp only [r_1_bot] at hr2b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ])
      (he1.symm.trans (hEq.symm.trans he2))
    linarith [hgt hq₁, hα2b, hαeq]
  have hRoom0 : ∀ q : attachingRegion, P0b.F (handleToEuc4 q.1) ∈ V₀ := fun q => by
    rw [h0b_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrn : ‖(r_1_bot + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_1_bot + sgn_u * δ_w * q.1.2.1 1 := by
      have hpos : 0 < r_1_bot + sgn_u * δ_w * q.1.2.1 1 := by
        have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
          rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
        linarith [(abs_le.mp hsd).1, hr1_lo, hδw_64, hrend1]
      rw [norm_smul, Real.norm_of_nonneg hpos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    exact swSeamAltMerOpenBox_mem (by linarith) (by linarith)
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith [(abs_le.mp hsd).1]) (by rw [hrn]; linarith [(abs_le.mp hsd).2])
  obtain ⟨Q0, hQ0_in, hQ0_out, hQ0_sub, hQ0_open⟩ :=
    cdx25B2_join_annuli P0a P0b hV0_open (fun q => (h0a_out q).trans (h0b_in q).symm) hSep_0a0b hRoom0
  -- Step 2: Join `Q0` and `P1` in `V₁`:
  let V₁ := swSeamAltMerOpenBox (α_1_in - δ_w / 4) (α_1_in + δ_w / 4)
    (-(3 / 2 : ℝ) * δ_w) ((3 / 2 : ℝ) * δ_w) (r_1_bot - (3 / 2 : ℝ) * δ_w) (r_1_bot + (3 / 2 : ℝ) * δ_w)
  have hV1_open : IsOpen V₁ := swSeamAltMerOpenBox_isOpen
    (by dsimp only [r_1_bot]; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ])
  have hSep_Q0P1 : Disjoint (Q0.F '' cdx25B_openAnnulus) (P1.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hψ₂, ⟨hα2a, hα2b, hr2a, hr2b, _⟩, he2⟩ := h1_rng q₂ hq₂
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by dsimp only [α_1_in] at hα2a; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
        by dsimp only [α_1_in] at hα2b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
       by simp only [sub_zero] at hψ₂; linarith [hδw_μ, hμ16],
       by dsimp only [r_1_bot] at hr2b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16]⟩
    have hα_gt : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        α_1_in < α₁ ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ0_open hz1 with (⟨q₁, hq₁, rfl⟩ | hV0) | ⟨q₁, hq₁, rfl⟩
      · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h0a_rng q₁ hq₁
        exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by unfold s31cMerTubeSeamAlpha at hα1b ⊢; linarith [hδw_ang, hseam_ang.1]⟩,
          by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16], by linarith [hr1b, hrend_hi, hμ16],
          by dsimp only [α_1_in]; linarith [hα0_gt2, hα1a, Q_mid.hα1_le, hLq_mid_τ, hτm64], he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
        exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
          by dsimp only [α_1_in]; linarith [hα0_gt2, hα1a, Q_mid.hα1_le, hLq_mid_τ, hτm64], hEqv⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hgt, hψ1a, hψ1b, _, hr1b, he1⟩ := h0b_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        rw [min_self, max_self] at hψ1a hψ1b
        exact ⟨α₁, ψ₁, v₁, ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
          hgt hq₁, he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hα1_gt, hEq1⟩ := hα_gt
    have ⟨hαeq, _, _⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    linarith [hα1_gt, hα2b, hαeq]
  have hRoom1 : ∀ q : attachingRegion, P1.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [h1_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_1_bot + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_1_bot + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hsd).1, hr1_lo, hδw_64, hrend1]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith) (by linarith)
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith [(abs_le.mp hsd).1]) (by rw [hrn]; linarith [(abs_le.mp hsd).2])
  obtain ⟨Q1, hQ1_in, hQ1_out, hQ1_sub, hQ1_open⟩ :=
    cdx25B2_join_annuli Q0 P1 hV1_open (fun q => (hQ0_out q).trans ((h0b_out q).trans (h1_in q).symm)) hSep_Q0P1 hRoom1
  -- Step 3: Join `Q1` and `P2` in `V₂`:
  let V₂ := swSeamAltMerOpenBox (3 / 8 - (3 / 2 : ℝ) * δ_w) (3 / 8 + (3 / 2 : ℝ) * δ_w)
    (-(3 / 2 : ℝ) * δ_w) ((3 / 2 : ℝ) * δ_w) (r_2_lo - δ_w / 4) (r_2_lo + δ_w / 4)
  have hV2_open : IsOpen V₂ := swSeamAltMerOpenBox_isOpen
    (by dsimp only [r_2_lo, r_1_bot]; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16])
  have hSep_Q1P2 : Disjoint (Q1.F '' cdx25B_openAnnulus) (P2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, hr2a, hr2b, _, he2⟩ := h2_rng q₂ hq₂
    rw [max_self] at hα2 hψ2
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by linarith [(abs_le.mp hα2).1, hδw_μ, hμ16], by linarith [(abs_le.mp hα2).2, hδw_μ, hμ16, hpi3]⟩,
       by simp only [sub_zero] at hψ2; linarith [hδw_μ, hμ16],
       by dsimp only [r_3_lo, r_5] at hr2b; linarith [Q_mid.hα1_pos, hμ16]⟩
    have h1_sep : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        (2 < α₁ ∨ ‖v₁‖ < r_2_lo) ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ1_open hz1 with (hQ0 | hV1) | ⟨q₁, hq₁, rfl⟩
      · rcases hQ0_sub hQ0 with (⟨q₁, hq₁, rfl⟩ | hV0) | ⟨q₁, hq₁, rfl⟩
        · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h0a_rng q₁ hq₁
          exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by unfold s31cMerTubeSeamAlpha at hα1b ⊢; linarith [hδw_ang, hseam_ang.1]⟩,
            by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16], by linarith [hr1b, hrend_hi, hμ16],
            Or.inl (by linarith [hα0_gt2, hα1a, hδw0]), he1⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
          exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
            abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
            by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
            Or.inl (by linarith [hα0_gt2, hα1a, hδw0]), hEqv⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, _, hψ1a, hψ1b, _, hr1b, he1⟩ := h0b_rng q₁ hq₁
          rw [min_self, max_self] at hψ1a hψ1b
          exact ⟨α₁, ψ₁, v₁, ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
            abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
            by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
            Or.inr (by dsimp only [r_2_lo]; linarith [hr1b, Q_mid.hr1_nonneg, hδw0]), he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hδw_αmid],
           by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
          Or.inr (by dsimp only [r_2_lo]; linarith [hr1b, Q_mid.hr1_nonneg, hδw0]), hEqv⟩
      · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, hlt⟩, he1⟩ := h1_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
           by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
          by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16],
          by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
          Or.inr (hlt hq₁), he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep, hEq1⟩ := h1_sep
    have ⟨hαeq, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    rcases hsep with hαgt | hrlt
    · linarith [(abs_le.mp hα2).2, hδw_μ, hμ16, hαeq]
    · rw [hveq] at hrlt; linarith
  have hRoom2 : ∀ q : attachingRegion, P2.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    rw [h2_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r_2_lo • q.1.1.1‖ = r_2_lo := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_2_lo]; linarith [hr1_lo, Q_mid.hr1_nonneg, hδw0, hrend1]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith [(abs_le.mp hsd).1]) (by linarith [(abs_le.mp hsd).2])
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  have hMatch_12 : ∀ q : attachingRegion, P1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = P2.F (handleToEuc4 q.1) := fun q => by
    rw [h1_out q, h2_in q]
    congr 1; exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> (simp [α_1_in]; try ring)) rfl)
  obtain ⟨Q2, hQ2_in, hQ2_out, hQ2_sub, hQ2_open⟩ :=
    cdx25B2_join_annuli Q1 P2 hV2_open (fun q => (hQ1_out q).trans (hMatch_12 q)) hSep_Q1P2 hRoom2
  -- Step 4: Join `Q2` and `P3` in `V₃`:
  let V₃ := swSeamAltMerOpenBox (3 / 8 - (3 / 2 : ℝ) * δ_w) (3 / 8 + (3 / 2 : ℝ) * δ_w)
    (-(3 / 2 : ℝ) * δ_w) ((3 / 2 : ℝ) * δ_w) (r_3_lo - δ_w / 4) (r_3_lo + δ_w / 4)
  have hV3_open : IsOpen V₃ := swSeamAltMerOpenBox_isOpen
    (by dsimp only [r_3_lo, r_5]; linarith [Q_mid.hα1_pos, hμ16, hδw_μ])
  have hSep_Q2P3 : Disjoint (Q2.F '' cdx25B_openAnnulus) (P3.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hψ₂, ⟨hα2a, hα2b, hr2a, hr2b, _⟩, he2⟩ := h3_rng q₂ hq₂
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid, hα2a], by linarith [hα2b, hδw_μ, hμ16, hpi3]⟩,
       by simp only [sub_zero] at hψ₂; linarith [hδw_μ, hμ16],
       by dsimp only [r_3_lo, r_5] at hr2b; linarith [Q_mid.hα1_pos, hLq_mid_μ, hδw_μ, hμ16]⟩
    have h1_sep : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        (2 < α₁ ∨ ‖v₁‖ < r_3_lo) ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ2_open hz1 with (hQ1 | hV2) | ⟨q₁, hq₁, rfl⟩
      · rcases hQ1_sub hQ1 with (hQ0 | hV1) | ⟨q₁, hq₁, rfl⟩
        · rcases hQ0_sub hQ0 with (⟨q₁, hq₁, rfl⟩ | hV0) | ⟨q₁, hq₁, rfl⟩
          · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h0a_rng q₁ hq₁
            exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by unfold s31cMerTubeSeamAlpha at hα1b ⊢; linarith [hδw_ang, hseam_ang.1]⟩,
              by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16], by linarith [hr1b, hrend_hi, hμ16],
              Or.inl (by linarith [hα0_gt2, hα1a, hδw0]), he1⟩
          · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
            exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
              abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
              by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
              Or.inl (by linarith [hα0_gt2, hα1a, hδw0]), hEqv⟩
          · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, _, hψ1a, hψ1b, _, hr1b, he1⟩ := h0b_rng q₁ hq₁
            rw [min_self, max_self] at hψ1a hψ1b
            exact ⟨α₁, ψ₁, v₁, ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
              abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
              by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
              Or.inr (by dsimp only [r_2_lo] at hr2_lt_r3; linarith [hr1b, Q_mid.hr1_nonneg, hδw0, hr2_lt_r3]), he1⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
          exact ⟨α₁, ψ₁, v₁,
            ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hδw_αmid],
             by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
            abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
            by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
            Or.inr (by dsimp only [r_2_lo] at hr2_lt_r3; linarith [hr1b, Q_mid.hr1_nonneg, hδw0, hr2_lt_r3]), hEqv⟩
        · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h1_rng q₁ hq₁
          exact ⟨α₁, ψ₁, v₁,
            ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
             by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
            by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16],
            by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
            Or.inr (by dsimp only [r_2_lo] at hr2_lt_r3; linarith [hr1b, hr2_lt_r3]), he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [hα1a, hδw_μ, hμ16], by linarith [hα1b, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_2_lo, r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
          Or.inr (by dsimp only [r_2_lo, r_3_lo, r_5, r_1_bot] at hr1b ⊢; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, Q_mid.hα1_le, hLq_mid_μ, hδw_μ]), hEqv⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1, hψ1, _, hr1b, hlt, he1⟩ := h2_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        rw [max_self] at hα1 hψ1
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [(abs_le.mp hα1).1, hδw_μ, hμ16], by linarith [(abs_le.mp hα1).2, hδw_μ, hμ16, hpi3]⟩,
          by simp only [sub_zero] at hψ1; linarith [hδw_μ, hμ16],
          by dsimp only [r_3_lo, r_5] at hr1b; linarith [Q_mid.hα1_pos, hμ16],
          Or.inr (hlt hq₁), he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep, hEq1⟩ := h1_sep
    have ⟨hαeq, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    rcases hsep with hαgt | hrlt
    · linarith [hα2b, hδw_μ, hμ16, hαeq]
    · rw [hveq] at hrlt; linarith
  have hRoom3 : ∀ q : attachingRegion, P3.F (handleToEuc4 q.1) ∈ V₃ := fun q => by
    rw [h3_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r_3_lo • q.1.1.1‖ = r_3_lo := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_3_lo, r_5]; linarith [Q_mid.hα1_le, hLq_mid_μ, hμ0]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith [(abs_le.mp hsd).1]) (by linarith [(abs_le.mp hsd).2])
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  obtain ⟨Q3, hQ3_in, hQ3_out, hQ3_sub, hQ3_open⟩ :=
    cdx25B2_join_annuli Q2 P3 hV3_open (fun q => (hQ2_out q).trans ((h2_out q).trans (h3_in q).symm)) hSep_Q2P3 hRoom3
  -- Step 5: Join `Q3` and `P4` in `V₄`:
  let V₄ := swSeamAltMerOpenBox (α_3_out - δ_w / 4) (α_3_out + δ_w / 4)
    (-(3 / 2 : ℝ) * δ_w) ((3 / 2 : ℝ) * δ_w) (r_5 - (3 / 2 : ℝ) * δ_w) (r_5 + (3 / 2 : ℝ) * δ_w)
  have hV4_open : IsOpen V₄ := swSeamAltMerOpenBox_isOpen (by dsimp only [r_5]; linarith [hμ16, hδw_μ])
  have hSep_Q3P4 : Disjoint (Q3.F '' cdx25B_openAnnulus) (P4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hα2a, hα2b, _, hψ2a, hψ2b, _, hr2b, he2⟩ := h4_rng q₂ hq₂
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by dsimp only [α_5_in] at hα2a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos],
        by dsimp only [α_3_out] at hα2b; linarith [Q_mid.hr1_nonneg, hδw0, hpi3]⟩,
       abs_lt.mpr ⟨by linarith [min_le_left (0 : ℝ) φ, min_le_right (0 : ℝ) φ, (abs_le.mp hφ_hi).1, hδw_μ, hμ16],
                   by linarith [le_max_left (0 : ℝ) φ, le_max_right (0 : ℝ) φ, (abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
       by dsimp only [r_5] at hr2b; linarith [hμ16, hδw_μ]⟩
    have h1_gt : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        α_3_out < α₁ ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ3_open hz1 with (hQ2 | hV3) | ⟨q₁, hq₁, rfl⟩
      · rcases hQ2_sub hQ2 with (hQ1 | hV2) | ⟨q₁, hq₁, rfl⟩
        · rcases hQ1_sub hQ1 with (hQ0 | hV1) | ⟨q₁, hq₁, rfl⟩
          · rcases hQ0_sub hQ0 with (⟨q₁, hq₁, rfl⟩ | hV0) | ⟨q₁, hq₁, rfl⟩
            · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h0a_rng q₁ hq₁
              exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by unfold s31cMerTubeSeamAlpha at hα1b ⊢; linarith [hδw_ang, hseam_ang.1]⟩,
                by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16], by linarith [hr1b, hrend_hi, hμ16],
                by dsimp only [α_3_out]; linarith [hα0_gt2, hα1a, Q_mid.hr1_nonneg, hδw0], he1⟩
            · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
              exact ⟨α₁, ψ₁, v₁, ⟨by linarith [hα0_gt2, hα1a], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
                abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
                by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
                by dsimp only [α_3_out]; linarith [hα0_gt2, hα1a, Q_mid.hr1_nonneg, hδw0], hEqv⟩
            · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, _, hψ1a, hψ1b, _, hr1b, he1⟩ := h0b_rng q₁ hq₁
              rw [min_self, max_self] at hψ1a hψ1b
              exact ⟨α₁, ψ₁, v₁, ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos], by linarith [hα1b, hα0_hi, hαseam_hi, hδw0]⟩,
                abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
                by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
                by dsimp only [α_3_out, α_1_in] at hα1a ⊢; linarith [Q_mid.hα1_pos, Q_mid.hr1_nonneg, hδw0], he1⟩
          · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
            exact ⟨α₁, ψ₁, v₁,
              ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hδw_αmid],
               by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
              abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
              by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
              by dsimp only [α_3_out, α_1_in] at hα1a ⊢; linarith [Q_mid.hα1_pos, Q_mid.hr1_nonneg, hδw0], hEqv⟩
          · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h1_rng q₁ hq₁
            exact ⟨α₁, ψ₁, v₁,
              ⟨by dsimp only [α_1_in] at hα1a; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
               by dsimp only [α_1_in] at hα1b; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
              by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16],
              by dsimp only [r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
              by dsimp only [α_3_out, α_1_in] at hα1a ⊢; linarith [Q_mid.hα1_le, Q_mid.hr1_nonneg, hδw0, hδw_Lqmid], he1⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
          exact ⟨α₁, ψ₁, v₁,
            ⟨by linarith [hα1a, hδw_μ, hμ16], by linarith [hα1b, hδw_μ, hμ16, hpi3]⟩,
            abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
            by dsimp only [r_2_lo, r_1_bot] at hr1b; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
            by dsimp only [α_3_out]; linarith [hα1a, Q_mid.hr1_nonneg, hδw0], hEqv⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1, hψ1, _, hr1b, _, he1⟩ := h2_rng q₁ hq₁
          rw [max_self] at hα1 hψ1
          exact ⟨α₁, ψ₁, v₁,
            ⟨by linarith [(abs_le.mp hα1).1, hδw_μ, hμ16], by linarith [(abs_le.mp hα1).2, hδw_μ, hμ16, hpi3]⟩,
            by simp only [sub_zero] at hψ1; linarith [hδw_μ, hμ16],
            by dsimp only [r_3_lo, r_5] at hr1b; linarith [Q_mid.hα1_pos, hμ16],
            by dsimp only [α_3_out]; linarith [(abs_le.mp hα1).1, Q_mid.hr1_nonneg, hδw0], he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, hEqv⟩ := swSeamAltMerOpenBox_mem_iff.mp hV3
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [hα1a, hδw_μ, hμ16], by linarith [hα1b, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_3_lo, r_5] at hr1b; linarith [Q_mid.hα1_pos, hμ16, hδw_μ],
          by dsimp only [α_3_out]; linarith [hα1a, Q_mid.hr1_nonneg, hδw0], hEqv⟩
      · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, hgt⟩, he1⟩ := h3_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid, hα1a], by linarith [hα1b, hδw_μ, hμ16, hpi3]⟩,
          by simp only [sub_zero] at hψ₁; linarith [hδw_μ, hμ16],
          by dsimp only [r_3_lo, r_5] at hr1b; linarith [Q_mid.hα1_pos, hLq_mid_μ, hδw_μ, hμ16],
          hgt hq₁, he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hα1_gt, hEq1⟩ := h1_gt
    have ⟨hαeq, _, _⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    linarith [hα1_gt, hα2b, hαeq]
  have hRoom4 : ∀ q : attachingRegion, P4.F (handleToEuc4 q.1) ∈ V₄ := fun q => by
    rw [h4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_5 + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_5 + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_5]; linarith [(abs_le.mp hsd).1, hμ0, hδw_μ]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith) (by linarith)
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith [(abs_le.mp hsd).1]) (by rw [hrn]; linarith [(abs_le.mp hsd).2])
  have hMatch_34 : ∀ q : attachingRegion, P3.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = P4.F (handleToEuc4 q.1) := fun q => by
    rw [h3_out q, h4_in q]
    congr 1; exact congrArg euc2ProdToEuc4 (Prod.ext rfl (congrArg (· • q.1.1.1) (by dsimp only [r_3_lo]; ring)))
  obtain ⟨Q4, hQ4_in, hQ4_out, hQ4_sub, hQ4_open⟩ :=
    cdx25B2_join_annuli Q3 P4 hV4_open (fun q => (hQ3_out q).trans (hMatch_34 q)) hSep_Q3P4 hRoom4
  -- Step 6: Join `Q4` and `P5` in `V₅`:
  let V₅ := swSeamAltMerOpenBox (α_5_in - δ_w / 4) (α_5_in + δ_w / 4)
    (φ - (3 / 2 : ℝ) * δ_w) (φ + (3 / 2 : ℝ) * δ_w) (r_5 - (3 / 2 : ℝ) * δ_w) (r_5 + (3 / 2 : ℝ) * δ_w)
  have hV5_open : IsOpen V₅ := swSeamAltMerOpenBox_isOpen (by dsimp only [r_5]; linarith [hμ16, hδw_μ])
  -- Helper: every point of `Q3` has `α ≥ α_3_out > α_5_in` and `r ≤ r_5 + δ_w` (except `P0a` which has `α > 2`):
  have hQ3_coords : ∀ z ∈ Q3.F '' cdx25B_annulus, ∃ α ψ v,
      (-(1 / 2 : ℝ) < α ∧ α < Real.pi) ∧ |ψ| < 1 / 2 ∧ ‖v‖ < 2 ∧
      α_3_out ≤ α ∧ (α > 2 ∨ ‖v‖ ≤ r_5 + δ_w) ∧
      z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    intro z hz
    rcases hQ3_sub hz with (hQ2 | hV3) | ⟨q₁, hq₁, rfl⟩
    · rcases hQ2_sub hQ2 with (hQ1 | hV2) | ⟨q₁, hq₁, rfl⟩
      · rcases hQ1_sub hQ1 with (hQ0 | hV1) | ⟨q₁, hq₁, rfl⟩
        · rcases hQ0_sub hQ0 with (⟨q₁, hq₁, rfl⟩ | hV0) | ⟨q₁, hq₁, rfl⟩
          · obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, _, hrb, _⟩, he⟩ := h0a_rng q₁ hq₁
            exact ⟨α, ψ, v, ⟨by linarith [hα0_gt2, hαa], by unfold s31cMerTubeSeamAlpha at hαb ⊢; linarith [hδw_ang, hseam_ang.1]⟩,
              by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16], by linarith [hrb, hrend_hi, hμ16],
              by dsimp only [α_3_out]; linarith [hα0_gt2, hαa, Q_mid.hr1_nonneg, hδw0],
              Or.inl (by linarith [hα0_gt2, hαa, hδw0]), he⟩
          · obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, _, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
            exact ⟨α, ψ, v, ⟨by linarith [hα0_gt2, hαa], by linarith [hαb, hα0_hi, hαseam_hi, hδw0]⟩,
              abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
              by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
              by dsimp only [α_3_out]; linarith [hα0_gt2, hαa, Q_mid.hr1_nonneg, hδw0],
              Or.inl (by linarith [hα0_gt2, hαa, hδw0]), he⟩
          · obtain ⟨α, ψ, v, hαa, hαb, _, hψa, hψb, _, hrb, he⟩ := h0b_rng q₁ hq₁
            rw [min_self, max_self] at hψa hψb
            exact ⟨α, ψ, v, ⟨by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos], by linarith [hαb, hα0_hi, hαseam_hi, hδw0]⟩,
              abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
              by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
              by dsimp only [α_3_out, α_1_in] at hαa ⊢; linarith [Q_mid.hα1_pos, Q_mid.hr1_nonneg, hδw0],
              Or.inr (by dsimp only [r_5, r_1_bot] at hrb ⊢; linarith [Q_bot.hα1_pos, hrend_hi, hμ0, hδw_μ]), he⟩
        · obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, _, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
          exact ⟨α, ψ, v,
            ⟨by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos, hδw_αmid],
             by dsimp only [α_1_in] at hαb; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
            abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
            by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, hμ16, hδw_μ],
            by dsimp only [α_3_out, α_1_in] at hαa ⊢; linarith [Q_mid.hα1_pos, Q_mid.hr1_nonneg, hδw0],
            Or.inr (by dsimp only [r_5, r_1_bot] at hrb ⊢; linarith [Q_bot.hα1_pos, hrend_hi, hμ0, hδw_μ]), he⟩
        · obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, _, hrb, _⟩, he⟩ := h1_rng q₁ hq₁
          exact ⟨α, ψ, v,
            ⟨by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
             by dsimp only [α_1_in] at hαb; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
            by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16],
            by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
            by dsimp only [α_3_out, α_1_in] at hαa ⊢; linarith [Q_mid.hα1_le, Q_mid.hr1_nonneg, hδw0, hδw_Lqmid],
            Or.inr (by dsimp only [r_2_lo, r_3_lo, r_5] at hr2_lt_r3 ⊢; linarith [hrb, Q_mid.hα1_pos, hδw0]), he⟩
      · obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, _, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
        exact ⟨α, ψ, v,
          ⟨by linarith [hαa, hδw_μ, hμ16], by linarith [hαb, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_2_lo, r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
          by dsimp only [α_3_out]; linarith [hαa, Q_mid.hr1_nonneg, hδw0],
          Or.inr (by dsimp only [r_2_lo, r_3_lo, r_5, r_1_bot] at hrb ⊢; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ]), he⟩
      · obtain ⟨α, ψ, v, hα, hψ, _, hrb, _, he⟩ := h2_rng q₁ hq₁
        rw [max_self] at hα hψ
        exact ⟨α, ψ, v,
          ⟨by linarith [(abs_le.mp hα).1, hδw_μ, hμ16], by linarith [(abs_le.mp hα).2, hδw_μ, hμ16, hpi3]⟩,
          by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16],
          by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hμ16],
          by dsimp only [α_3_out]; linarith [(abs_le.mp hα).1, Q_mid.hr1_nonneg, hδw0],
          Or.inr (by dsimp only [r_3_lo] at hrb; linarith [Q_mid.hα1_pos, hδw0]), he⟩
    · obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, _, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV3
      exact ⟨α, ψ, v,
        ⟨by linarith [hαa, hδw_μ, hμ16], by linarith [hαb, hδw_μ, hμ16, hpi3]⟩,
        abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
        by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hμ16, hδw_μ],
        by dsimp only [α_3_out]; linarith [hαa, Q_mid.hr1_nonneg, hδw0],
        Or.inr (by dsimp only [r_3_lo] at hrb; linarith [Q_mid.hα1_pos, hδw_αmid]), he⟩
    · obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, _, hrb, _⟩, he⟩ := h3_rng q₁ hq₁
      exact ⟨α, ψ, v,
        ⟨by linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid, hαa], by linarith [hαb, hδw_μ, hμ16, hpi3]⟩,
        by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16],
        by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hLq_mid_μ, hδw_μ, hμ16],
        hαa, Or.inr (by dsimp only [r_3_lo] at hrb; linarith [Q_mid.hα1_le, hLq_mid_μ, hδw_μ, hrb]), he⟩
  have hSep_Q4P5 : Disjoint (Q4.F '' cdx25B_openAnnulus) (P5.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hψ₂, ⟨hα2a, hα2b, _, hr2b, _⟩, he2⟩ := h5_rng q₂ hq₂
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by dsimp only [α_5_in] at hα2a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
        by dsimp only [α_5_in] at hα2b; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
       by have := abs_add_le (ψ₂ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ₂, hφ_hi, hδw_μ, hμ16],
       by dsimp only [r_5] at hr2b; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16]⟩
    have h1_gt : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        α_5_in < α₁ ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ4_open hz1 with (hQ3 | hV4) | ⟨q₁, hq₁, rfl⟩
      · obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hα1a, _, he1⟩ := hQ3_coords z hQ3
        exact ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, lt_of_lt_of_le hα5_lt_α3 hα1a, he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, he1⟩ := swSeamAltMerOpenBox_mem_iff.mp hV4
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_3_out] at hα1a; linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid],
           by dsimp only [α_3_out] at hα1b; linarith [Q_mid.hr1_nonneg, hδw0, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
          by dsimp only [r_5] at hr1b; linarith [hμ16, hδw_μ],
          by dsimp only [α_3_out, α_5_in] at hα1a ⊢; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid], he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hgt, hψ1a, hψ1b, _, hr1b, he1⟩ := h4_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_5_in] at hα1a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos],
           by dsimp only [α_3_out] at hα1b; linarith [Q_mid.hr1_nonneg, hδw0, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [min_le_left (0 : ℝ) φ, min_le_right (0 : ℝ) φ, (abs_le.mp hφ_hi).1, hδw_μ, hμ16],
                      by linarith [le_max_left (0 : ℝ) φ, le_max_right (0 : ℝ) φ, (abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
          by dsimp only [r_5] at hr1b; linarith [hμ16, hδw_μ],
          hgt hq₁, he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hα1_gt, hEq1⟩ := h1_gt
    have ⟨hαeq, _, _⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    linarith [hα1_gt, hα2b, hαeq]
  have hRoom5 : ∀ q : attachingRegion, P5.F (handleToEuc4 q.1) ∈ V₅ := fun q => by
    rw [h5_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_5 + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_5 + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_5]; linarith [(abs_le.mp hsd).1, hμ0, hδw_μ]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith) (by linarith)
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith [(abs_le.mp hsd).1]) (by rw [hrn]; linarith [(abs_le.mp hsd).2])
  obtain ⟨Q5, hQ5_in, hQ5_out, hQ5_sub, hQ5_open⟩ :=
    cdx25B2_join_annuli Q4 P5 hV5_open (fun q => (hQ4_out q).trans ((h4_out q).trans (h5_in q).symm)) hSep_Q4P5 hRoom5
  -- Step 7: Join `Q5` and `P6` in `V₆`:
  let V₆ := swSeamAltMerOpenBox (τ - (3 / 2 : ℝ) * δ_w) (τ + (3 / 2 : ℝ) * δ_w)
    (φ - (3 / 2 : ℝ) * δ_w) (φ + (3 / 2 : ℝ) * δ_w) (r_6_lo - δ_w / 4) (r_6_lo + δ_w / 4)
  have hV6_open : IsOpen V₆ := swSeamAltMerOpenBox_isOpen (by linarith [hr6_lt_qtr, hμ16])
  -- Helper: every point of `Q4` has `α > 2` OR `‖v‖ ≤ r_5 + (3/2) δ_w < r_6_lo`:
  have hQ4_coords : ∀ z ∈ Q4.F '' cdx25B_annulus, ∃ α ψ v,
      (-(1 / 2 : ℝ) < α ∧ α < Real.pi) ∧ |ψ| < 1 / 2 ∧ ‖v‖ < 2 ∧
      (α > 2 ∨ ‖v‖ < r_6_lo) ∧
      z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    intro z hz
    rcases hQ4_sub hz with (hQ3 | hV4) | ⟨q₁, hq₁, rfl⟩
    · obtain ⟨α, ψ, v, h1a, h1ψ, h1v, _, hsep, he⟩ := hQ3_coords z hQ3
      exact ⟨α, ψ, v, h1a, h1ψ, h1v, hsep.imp id (fun h => by dsimp only [r_6_lo]; linarith [Q_mid.hr1_nonneg, hδw0]), he⟩
    · obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, _, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV4
      exact ⟨α, ψ, v,
        ⟨by dsimp only [α_3_out] at hαa; linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid],
         by dsimp only [α_3_out] at hαb; linarith [Q_mid.hr1_nonneg, hδw0, hpi3]⟩,
        abs_lt.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩,
        by dsimp only [r_5] at hrb; linarith [hμ16, hδw_μ],
        Or.inr (by dsimp only [r_6_lo]; linarith [hrb, Q_mid.hr1_nonneg, hδw0]), he⟩
    · obtain ⟨α, ψ, v, hαa, hαb, _, hψa, hψb, _, hrb, he⟩ := h4_rng q₁ hq₁
      exact ⟨α, ψ, v,
        ⟨by dsimp only [α_5_in] at hαa; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos],
         by dsimp only [α_3_out] at hαb; linarith [Q_mid.hr1_nonneg, hδw0, hpi3]⟩,
        abs_lt.mpr ⟨by linarith [min_le_left (0 : ℝ) φ, min_le_right (0 : ℝ) φ, (abs_le.mp hφ_hi).1, hδw_μ, hμ16],
                    by linarith [le_max_left (0 : ℝ) φ, le_max_right (0 : ℝ) φ, (abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
        by dsimp only [r_5] at hrb; linarith [hμ16, hδw_μ],
        Or.inr (by dsimp only [r_6_lo]; linarith [hrb, Q_mid.hr1_nonneg, hδw0]), he⟩
  have hSep_Q5P6 : Disjoint (Q5.F '' cdx25B_openAnnulus) (P6.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 ⟨q₂, hq₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, hr2a, hr2b, _, he2⟩ := h6_rng q₂ hq₂
    rw [max_self] at hα2 hψ2
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by linarith [(abs_le.mp hα2).1, (abs_le.mp hτ_hi).1, hδw_μ, hμ16],
        by linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδw_μ, hμ16, hpi3]⟩,
       by have := abs_add_le (ψ₂ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ2, hφ_hi, hδw_μ, hμ16],
       by linarith [hr2b, hrflat_lt2]⟩
    have h1_sep : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        (α₁ > 2 ∨ ‖v₁‖ < r_6_lo) ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ5_open hz1 with (hQ4 | hV5) | ⟨q₁, hq₁, rfl⟩
      · exact hQ4_coords z hQ4
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, he1⟩ := swSeamAltMerOpenBox_mem_iff.mp hV5
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_5_in] at hα1a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hδw_αmid],
           by dsimp only [α_5_in] at hα1b; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
          by dsimp only [r_5] at hr1b; linarith [hμ16, hδw_μ],
          Or.inr (by dsimp only [r_6_lo]; linarith [hr1b, Q_mid.hr1_nonneg, hδw0]), he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, hlt⟩, he1⟩ := h5_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        exact ⟨α₁, ψ₁, v₁,
          ⟨by dsimp only [α_5_in] at hα1a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
           by dsimp only [α_5_in] at hα1b; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
          by have := abs_add_le (ψ₁ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ₁, hφ_hi, hδw_μ, hμ16],
          by dsimp only [r_5] at hr1b; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
          Or.inr (hlt hq₁), he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep, hEq1⟩ := h1_sep
    have ⟨hαeq, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (hEq.symm.trans he2))
    rcases hsep with hαgt | hrlt
    · linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδw_μ, hμ16, hαeq]
    · rw [hveq] at hrlt; linarith
  have hRoom6 : ∀ q : attachingRegion, P6.F (handleToEuc4 q.1) ∈ V₆ := fun q => by
    rw [h6_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hsd : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r_6_lo • q.1.1.1‖ = r_6_lo := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_6_lo, r_5]; linarith [hμ0, Q_mid.hr1_nonneg, hδw0]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact swSeamAltMerOpenBox_mem (by linarith [(abs_le.mp hsd).1]) (by linarith [(abs_le.mp hsd).2])
      (by nlinarith [(abs_le.mp hw0).1, hδw0]) (by nlinarith [(abs_le.mp hw0).2, hδw0])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  have hMatch_56 : ∀ q : attachingRegion, P5.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = P6.F (handleToEuc4 q.1) := fun q => by
    rw [h5_out q, h6_in q]
    congr 1; exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> (simp [α_5_in]; try ring)) rfl)
  obtain ⟨Q6, hQ6_in, hQ6_out, hQ6_sub, hQ6_open⟩ :=
    cdx25B2_join_annuli Q5 P6 hV6_open (fun q => (hQ5_out q).trans (hMatch_56 q)) hSep_Q5P6 hRoom6
  -- Step 8: Join `Q6` and `P7` inside `childBWire_descentOpenBox τ φ δ_desc (1 + μ/4) (1 + ε_s - (1 + d)*ε_t0)`:
  let V₇ : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)
  have hV7_open : IsOpen V₇ := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hrflat_lt_top : r_flat < 1 + ε_s - (1 + d) * ε_t0 := by
    have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
    linarith
  have hSep_Q6P7 : Disjoint (Q6.F '' cdx25B_openAnnulus) (P7.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, hr2a, hr2b, he2⟩ := h7_coords z hz2
    have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
      ⟨⟨by linarith [(abs_le.mp hα2).1, (abs_le.mp hτ_hi).1, hδdesc16],
        by linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδdesc16, hpi3]⟩,
       by have := abs_add_le (ψ₂ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ2, hφ_hi, hδdesc16],
       by linarith [hr2b, hp.hεs_le, hp.hεt0_pos]⟩
    have h1_sep : ∃ α₁ ψ₁ v₁, (-(1 / 2 : ℝ) < α₁ ∧ α₁ < Real.pi) ∧ |ψ₁| < 1 / 2 ∧ ‖v₁‖ < 2 ∧
        (α₁ > 2 ∨ ‖v₁‖ < r_flat) ∧ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) := by
      rcases hQ6_open hz1 with (hQ5 | hV6) | ⟨q₁, hq₁, rfl⟩
      · rcases hQ5_sub hQ5 with (hQ4 | hV5) | ⟨q₁, hq₁, rfl⟩
        · obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep, he1⟩ := hQ4_coords z hQ4
          exact ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep.imp id (fun h => h.trans hr6_lt_rflat), he1⟩
        · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, he1⟩ := swSeamAltMerOpenBox_mem_iff.mp hV5
          exact ⟨α₁, ψ₁, v₁,
            ⟨by dsimp only [α_5_in] at hα1a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hδw_αmid],
             by dsimp only [α_5_in] at hα1b; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hpi3]⟩,
            abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
            by dsimp only [r_5] at hr1b; linarith [hμ16, hδw_μ],
            Or.inr (by dsimp only [r_6_lo] at hr6_lt_rflat; linarith [hr1b, Q_mid.hr1_nonneg, hδw0, hr6_lt_rflat]), he1⟩
        · obtain ⟨α₁, ψ₁, v₁, hψ₁, ⟨hα1a, hα1b, _, hr1b, _⟩, he1⟩ := h5_rng q₁ hq₁
          exact ⟨α₁, ψ₁, v₁,
            ⟨by dsimp only [α_5_in] at hα1a; linarith [(abs_le.mp hτ_hi).1, Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid],
             by dsimp only [α_5_in] at hα1b; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hpi3]⟩,
            by have := abs_add_le (ψ₁ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ₁, hφ_hi, hδw_μ, hμ16],
            by dsimp only [r_5] at hr1b; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ16],
            Or.inr (by dsimp only [r_6_lo] at hr6_lt_rflat; linarith [hr1b, hr6_lt_rflat]), he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1a, hα1b, hψ1a, hψ1b, _, hr1b, he1⟩ := swSeamAltMerOpenBox_mem_iff.mp hV6
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [(abs_le.mp hτ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hτ_hi).2, hδw_μ, hμ16, hpi3]⟩,
          abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩,
          by linarith [hr1b, hr6_lt_qtr, hμ16],
          Or.inr (by linarith [hr1b, hr6_lt_qtr, hrflat_lo, hμ0]), he1⟩
      · obtain ⟨α₁, ψ₁, v₁, hα1, hψ1, _, hr1b, hlt, he1⟩ := h6_rng q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        rw [max_self] at hα1 hψ1
        exact ⟨α₁, ψ₁, v₁,
          ⟨by linarith [(abs_le.mp hα1).1, (abs_le.mp hτ_hi).1, hδw_μ, hμ16],
           by linarith [(abs_le.mp hα1).2, (abs_le.mp hτ_hi).2, hδw_μ, hμ16, hpi3]⟩,
          by have := abs_add_le (ψ₁ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ1, hφ_hi, hδw_μ, hμ16],
          by linarith [hr1b, hrflat_lt2], Or.inr (hlt hq₁), he1⟩
    obtain ⟨α₁, ψ₁, v₁, h1a, h1ψ, h1v, hsep, hEq1⟩ := h1_sep
    have ⟨hαeq, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1a h1ψ h1v h2bds.1 h2bds.2.1 h2bds.2.2
      (hEq1.symm.trans (he2))
    rcases hsep with hαgt | hrlt
    · linarith [(abs_le.mp hα2).2, (abs_le.mp hτ_hi).2, hδdesc16, hαeq]
    · rw [hveq] at hrlt; linarith
  have hRoom7 : ∀ q : attachingRegion, P7.F (handleToEuc4 q.1) ∈ V₇ := fun q => by
    rw [h7_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      nlinarith only [hw1, hδw0, hδw_desc]
    have hψ_lt : |(φ + δ_w * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]; nlinarith only [hw0, hδw0, hδw_desc]
    have hα_abs : |τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ) τ
      rw [sub_add_cancel] at this; linarith [(abs_le.mp hτ_hi).1, (abs_le.mp hτ_hi).2, hδdesc16]
    have hψ_abs : |φ + δ_w * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + δ_w * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith [(abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hδdesc16]
    have hdir_n : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 := by
      rw [s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hdir_n hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) (by linarith) hrflat_lt_top (by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0])
  have hMatch_67 : ∀ q : attachingRegion, P6.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = P7.F (handleToEuc4 q.1) := fun q => by
    rw [h6_out q, h7_in q]
    simp only [↓reduceIte, s31cCircleIso_one]
    congr 1; exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> (simp [sgn_u]; try ring)) rfl)
  obtain ⟨T, hT_in, hT_out, hT_sub, hT_open⟩ :=
    cdx25B2_join_annuli Q6 P7 hV7_open (fun q => (hQ6_out q).trans (hMatch_67 q)) hSep_Q6P7 hRoom7
  -- Match `T.F (handleToEuc4 q.1)` with `p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1`:
  have hT_in' : ∀ q : attachingRegion, T.F (handleToEuc4 q.1) =
      s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1)) := fun q => by
    rw [hT_in q, hQ6_in q, hQ5_in q, hQ4_in q, hQ3_in q, hQ2_in q, hQ1_in q, hQ0_in q, h0a_in q]
    congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext _ rfl
    ext i; fin_cases i
    · change s31cMerTubeSeamAlpha - sgn_u * δ_w * q.1.2.1 1 =
        s31cMerTubeSeamAlpha + δ_w * ((if !sgn then (1 : ℝ) else -1) * q.1.2.1 1)
      dsimp only [sgn_u, childBWireSgnVal]; cases sgn <;> ring
    · change 0 + δ_w * q.1.2.1 0 = 0 + δ_w * q.1.2.1 0; rfl
  -- Corridor containment helper for `Q6`:
  have hQ6_cor : ∀ z ∈ Q6.F '' cdx25B_annulus,
      (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + (r_end - 1) / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - (3 / 2 : ℝ) * δ_w) (2 * δ_w)
        (1 + (r_end - 1) / 2) r_end ∨
      z ∈ cdx25B2_torusBox4D (s31cMerTubeSeamAlpha - (r_end - 1) / 4) (s31cMerTubeSeamAlpha + δ_w)
        δ_w (1 + (r_end - 1) / 2) r_end := by
    intro z hz
    rcases hQ6_sub hz with (hQ5 | hV6) | ⟨q, hq, rfl⟩
    · rcases hQ5_sub hQ5 with (hQ4 | hV5) | ⟨q, hq, rfl⟩
      · rcases hQ4_sub hQ4 with (hQ3 | hV4) | ⟨q, hq, rfl⟩
        · rcases hQ3_sub hQ3 with (hQ2 | hV3) | ⟨q, hq, rfl⟩
          · rcases hQ2_sub hQ2 with (hQ1 | hV2) | ⟨q, hq, rfl⟩
            · rcases hQ1_sub hQ1 with (hQ0 | hV1) | ⟨q, hq, rfl⟩
              · rcases hQ0_sub hQ0 with (⟨q, hq, rfl⟩ | hV0) | ⟨q, hq, rfl⟩
                · -- `P0a`
                  obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, hra, hrb, _⟩, he⟩ := h0a_rng q hq
                  rw [he]; right; right; right; right
                  exact swSeamAlt_merTube_mem_torusBox4D (by linarith [hα0_lo, hαa]) hαb
                    (by simpa only [sub_zero] using hψ) (by dsimp only [L_q_bot] at hra; linarith [hδw_64]) hrb
                · -- `V₀`
                  obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV0
                  rw [he]; right; right; right; left
                  exact swSeamAlt_merTube_mem_torusBox4D (by linarith [hα0_gt2, hαa, hδw0])
                    (by linarith [hα0_hi, hαb, hδw0]) (abs_le.mpr ⟨by linarith, by linarith⟩)
                    (by linarith [hr1_lo, hδw_64, hra]) (by dsimp only [r_1_bot] at hrb; linarith [hδw_αbot, hrb])
                · -- `P0b` (`α ∈ [α_1_in, α_0_out]`, split at `α = 2`!)
                  obtain ⟨α, ψ, v, hαa, hαb, _, hψa, hψb, hra, hrb, he⟩ := h0b_rng q hq
                  rw [min_self, max_self] at hψa hψb; rw [he]
                  by_cases hα2 : α ≤ 2
                  · right; right; left
                    exact swSeamAlt_merTube_mem_torusBox4D (by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos]) hα2
                      (abs_le.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
                      (by linarith [hr1_lo, hδw_64, hra])
                      (by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, hδw_μ, hrb])
                  · right; right; right; left
                    exact swSeamAlt_merTube_mem_torusBox4D (by linarith) (by linarith [hα0_hi, hαb, hδw0])
                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith [hr1_lo, hδw_64, hra])
                      (by dsimp only [r_1_bot] at hrb; linarith [hδw_αbot, hrb])
              · -- `V₁`
                obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV1
                rw [he]; right; right; left
                exact swSeamAlt_merTube_mem_torusBox4D
                  (by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos, hδw_αmid])
                  (by dsimp only [α_1_in] at hαb; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16])
                  (abs_le.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
                  (by linarith [hr1_lo, hδw_64, hra])
                  (by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, hδw_μ, hrb])
              · -- `P1`
                obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, hra, hrb, _⟩, he⟩ := h1_rng q hq
                rw [he]; right; right; left
                exact swSeamAlt_merTube_mem_torusBox4D
                  (by dsimp only [α_1_in] at hαa; linarith [Q_mid.hα1_pos, hLq_mid_τ, hτm64, hδw_Lqmid])
                  (by dsimp only [α_1_in] at hαb; linarith [Q_mid.hα1_le, hLq_mid_τ, hτm64])
                  (by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16])
                  (by linarith [hr1_lo, hδw_64, hra])
                  (by dsimp only [r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hrb])
            · -- `V₂`
              obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV2
              rw [he]; right; right; left
              exact swSeamAlt_merTube_mem_torusBox4D
                (by linarith [hδw_μ, hμ16]) (by linarith [hδw_μ, hμ16])
                (abs_le.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
                (by dsimp only [r_2_lo] at hra; linarith [hr1_lo, Q_mid.hr1_nonneg, hδw_64, hra])
                (by dsimp only [r_2_lo, r_1_bot] at hrb; linarith [Q_bot.hα1_pos, hrend_hi, Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hrb])
            · -- `P2`
              obtain ⟨α, ψ, v, hα, hψ, hra, hrb, _, he⟩ := h2_rng q hq
              rw [max_self] at hα hψ; rw [he]; right; right; left
              exact swSeamAlt_merTube_mem_torusBox4D
                (by linarith [(abs_le.mp hα).1, hδw_μ, hμ16]) (by linarith [(abs_le.mp hα).2, hδw_μ, hμ16])
                (by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16])
                (by dsimp only [r_2_lo] at hra; linarith [hr1_lo, Q_mid.hr1_nonneg, hδw0, hra])
                (by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hμ0, hrb])
          · -- `V₃`
            obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV3
            rw [he]; right; right; left
            exact swSeamAlt_merTube_mem_torusBox4D
              (by linarith [hδw_μ, hμ16]) (by linarith [hδw_μ, hμ16])
              (abs_le.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
              (by dsimp only [r_3_lo, r_5] at hra; linarith [Q_mid.hα1_le, hLq_mid_μ, hδw_μ, hrend_hi, hra])
              (by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hδw_μ, hμ0, hrb])
          · -- `P3`
            obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, hra, hrb, _⟩, he⟩ := h3_rng q hq
            rw [he]; right; right; left
            exact swSeamAlt_merTube_mem_torusBox4D
              (by linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid, hαa]) (by linarith [hαb, hδw_μ, hμ16])
              (by simp only [sub_zero] at hψ; linarith [hδw_μ, hμ16])
              (by dsimp only [r_3_lo, r_5] at hra; linarith [Q_mid.hα1_le, hLq_mid_μ, hrend_hi, hra])
              (by dsimp only [r_3_lo, r_5] at hrb; linarith [Q_mid.hα1_pos, hLq_mid_μ, hδw_μ, hrb])
        · -- `V₄`
          obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV4
          rw [he]; right; left
          exact swSeamAlt_merTube_mem_torusBox4D
            (by dsimp only [α_3_out] at hαa; linarith [Q_mid.hr1_le, hLq_mid_τ, hτm64, hδw_Lqmid, hαa])
            (by dsimp only [α_3_out] at hαb; linarith [Q_mid.hr1_nonneg, hδw0, hαb])
            (abs_le.mpr ⟨by linarith [hδw_μ, hμ16], by linarith [hδw_μ, hμ16]⟩)
            (by dsimp only [r_5] at hra; linarith [hδw_μ, hμ0, hra])
            (by dsimp only [r_5] at hrb; linarith [hδw_μ, hμ0, hrb])
        · -- `P4`
          obtain ⟨α, ψ, v, hαa, hαb, _, hψa, hψb, hra, hrb, he⟩ := h4_rng q hq
          rw [he]; right; left
          exact swSeamAlt_merTube_mem_torusBox4D
            (by dsimp only [α_5_in] at hαa; linarith [hτ_lo, Q_mid.hα1_pos, hαa])
            (by dsimp only [α_3_out] at hαb; linarith [Q_mid.hr1_nonneg, hδw0, hαb])
            (abs_le.mpr ⟨by linarith [min_le_left (0 : ℝ) φ, min_le_right (0 : ℝ) φ, (abs_le.mp hφ_hi).1, hδw_μ, hμ16],
                         by linarith [le_max_left (0 : ℝ) φ, le_max_right (0 : ℝ) φ, (abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩)
            (by dsimp only [r_5] at hra; linarith [hδw_μ, hμ0, hra])
            (by dsimp only [r_5] at hrb; linarith [hδw_μ, hμ0, hrb])
      · -- `V₅`
        obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV5
        rw [he]; right; left
        exact swSeamAlt_merTube_mem_torusBox4D
          (by dsimp only [α_5_in] at hαa; linarith [hτ_lo, Q_mid.hα1_pos, hδw_αmid, hαa])
          (by dsimp only [α_5_in] at hαb; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hδw_μ, hμ16, hαb])
          (abs_le.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩)
          (by dsimp only [r_5] at hra; linarith [hδw_μ, hμ0, hra])
          (by dsimp only [r_5] at hrb; linarith [hδw_μ, hμ0, hrb])
      · -- `P5`
        obtain ⟨α, ψ, v, hψ, ⟨hαa, hαb, hra, hrb, _⟩, he⟩ := h5_rng q hq
        rw [he]; right; left
        exact swSeamAlt_merTube_mem_torusBox4D
          (by dsimp only [α_5_in] at hαa; linarith [hτ_lo, Q_mid.hα1_pos, hLq_mid_τ, hδw_Lqmid, hαa])
          (by dsimp only [α_5_in] at hαb; linarith [(abs_le.mp hτ_hi).2, Q_mid.hα1_le, hLq_mid_τ, hτm64, hαb])
          (by have := abs_add_le (ψ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ, hφ_hi, hδw_μ, hμ16])
          (by dsimp only [r_5] at hra; linarith [hδw_μ, hμ0, hra])
          (by dsimp only [r_5] at hrb; linarith [Q_mid.hr1_le, hLq_mid_μ, hδw_μ, hμ0, hrb])
    · -- `V₆`
      obtain ⟨α, ψ, v, hαa, hαb, hψa, hψb, hra, hrb, he⟩ := swSeamAltMerOpenBox_mem_iff.mp hV6
      rw [he]; right; left
      exact swSeamAlt_merTube_mem_torusBox4D
        (by linarith [hτ_lo, hδw_desc, hδdesc_le, hαa])
        (by linarith [(abs_le.mp hτ_hi).2, hδw_μ, hμ16, hαb])
        (abs_le.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hδw_μ, hμ16], by linarith [(abs_le.mp hφ_hi).2, hδw_μ, hμ16]⟩)
        (by dsimp only [r_6_lo, r_5] at hra; linarith [Q_mid.hr1_nonneg, hδw_μ, hμ0, hra])
        (by linarith [hr6_lt_qtr, hrb, hδw0])
    · -- `P6` (`r ∈ [r_6_lo, r_flat]`, split at `r = 1 + μ/4`!)
      obtain ⟨α, ψ, v, hα, hψ, hra, hrb, _, he⟩ := h6_rng q hq
      rw [max_self] at hα hψ; rw [he]
      by_cases hrq : ‖v‖ ≤ 1 + μ / 4
      · right; left
        exact swSeamAlt_merTube_mem_torusBox4D
          (by linarith [(abs_le.mp hα).1, hτ_lo, hδw_desc, hδdesc_le])
          (by linarith [(abs_le.mp hα).2, (abs_le.mp hτ_hi).2, hδw_μ, hμ16])
          (by have := abs_add_le (ψ - φ) φ; rw [sub_add_cancel] at this; linarith [hψ, hφ_hi, hδw_μ, hμ16])
          (by dsimp only [r_6_lo, r_5] at hra; linarith [Q_mid.hr1_nonneg, hδw0, hμ0, hra])
          hrq
      · left
        have hvn : ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ :=
          swSeamAlt_merTube_norm_torusThickInvV (by linarith [hμ0, hrq]) (by linarith [hrb, hrflat_lt2])
        refine ⟨swSeamAlt_merTube_mem_descentBand (by linarith [hδw_desc]) (by linarith [hδw_desc])
          (by linarith) (by have : ε_t0 ≤ (1 + d) * ε_t0 := by nlinarith [hp.hεt0_pos, hd0]; linarith [hrb, hrflat_lt_top]), ?_⟩
        rw [hvn]; linarith [hrb, hrflat_lt_top]
  have hV7_band : ∀ z ∈ V₇,
      z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
      ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 := by
    intro z hz
    obtain ⟨⟨α, ψ, v, hα, hψ, ha, hb, hEq⟩, _, hlt⟩ := childBWire_descentOpenBox_subset hz
    have hle : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
    exact ⟨⟨α, ψ, v, hα, hψ, ha, hb.trans hle, hEq⟩, hlt⟩
  have hP7_band : ∀ z ∈ P7.F '' cdx25B_annulus,
      z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) := by
    intro z hz
    obtain ⟨α, ψ, v, hα, hψ, ha, hb, hEq⟩ := (h7_ann z hz).1
    exact ⟨α, ψ, v, hα, hψ, by linarith, hb, hEq⟩
  refine ⟨δ_w, T, hδw0, hδw_max, hδw_64, by linarith, hT_in', fun q => (hT_out q).trans (h7_out q), ?_, ?_⟩
  · intro z hz
    rcases hT_sub hz with (hQ6 | hV7) | hP7
    · rcases hQ6_cor z hQ6 with ⟨h1, _⟩ | h2 | h3 | h4 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inl (hV7_band z hV7).1
    · exact Or.inl (hP7_band z hP7)
  · intro z hz
    rcases hT_open hz with (hQ6 | hV7) | hP7
    · rcases hQ6_cor z hQ6 with h1 | h2 | h3 | h4 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left
        rw [cdx25B2_torusBox4D_mem_iff] at h4 ⊢
        rcases h4 with ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩
        exact ⟨α, ψ, v, h1, by linarith, h3, h4, h5, hEq⟩
      · right; right; right; left
        rw [cdx25B2_torusBox4D_mem_iff] at h5 ⊢
        rcases h5 with ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩
        exact ⟨α, ψ, v, by linarith [hα0_gt2, hα0_lo, hδw0], h2, by linarith [hδw0], h4, h5, hEq⟩
    · exact Or.inl (hV7_band z hV7)
    · rcases h7_open z hP7 with hlt | hcol
      · exact Or.inl ⟨hP7_band z (Set.image_mono (fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩) hP7), hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr hcol)))

end ZeroLPushTorusTube

#print axioms swSeamAltMerOpenBox_isOpen
#print axioms swSeamAlt_topStraighten_piece4D
#print axioms swSeamAlt_topAdapter_pinned4D
#print axioms swSeamAlt_zeroLPush_torusTube4D

end Poincare4DModern.Core
