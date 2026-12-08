import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1A_TopCollarAndFlatten4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 02A: Torus Open-Box Helpers & Top Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02A_TorusTopAndHelpers4D`)

Built strictly on already-compiled `ChildBWire_04A0`, `ChildBWire_04A1A`, and `Cdx25B2_48`:
1. `swMidJ2_torusOpenBox`: explicit open smoothing room on `(0, π) × (-1/2, 1/2) × (0, 2)` via
   continuous `arccos` / `arcsin` recovery of `(α, ψ, ‖v‖)` from `torusThickInv`.
2. `swMidJ2_merTube_coords`: 1-call recovery of `(α, ψ, ‖v‖)` for single-coordinate separation.
3. `swMidJ2_topSinMorph_piece4D`: constant-`s31cCircleIso` (`lam ≡ 1`) flat-`r` triangular
   normal-frame morph from linear `(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0)` to
   `(τ - sgnVal * ε_t1 * R_bot * sin ((σ/8) * w 1), φ + (σ/8) * w 0)`.
4. `swMidJ2_topAdapter4D`: joins `swMidJ2_topSinMorph_piece4D` with compiled
   `ChildBWire_04A1A.childBWire_topFlatten_piece4D` and `childBWire_topCollar_piece4D` into ONE
   `Cdx25B2RegularAnnulus Euc4` inside `cdxUltra25_radialDescentBand`, ready to splice straight
   onto `Cdx25B2_50A1.cdx25B2_vert_tube4D s true`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: General Open Torus Smoothing Boxes & Coordinate Recovery on `(0, π)` -/

section TorusOpenBox

/-- Open coordinate box in `s31cMerTubeChart4D false` for `α ∈ (α_lo, α_hi) ⊂ (0, π)`,
`|ψ| < ψ_lim ≤ 1/2`, `‖v‖ ∈ (r_lo, r_hi) ⊂ (0, 2)`. -/
def swMidJ2_torusOpenBox (α_lo α_hi ψ_lim r_lo r_hi : ℝ) : Set Euc4 :=
  torusThickOpenDom ∩
    {z : Euc4 |
      (torusThickInvTheta z) 1 < 0 ∧
      0 < (torusThickInvPhi z) 0 ∧
      α_lo < Real.arccos (-(torusThickInvTheta z) 0) ∧
      Real.arccos (-(torusThickInvTheta z) 0) < α_hi ∧
      |Real.arcsin ((torusThickInvPhi z) 1)| < ψ_lim ∧
      r_lo < ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < r_hi}

lemma swMidJ2_torusOpenBox_isOpen (α_lo α_hi ψ_lim r_lo r_hi : ℝ) :
    IsOpen (swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi) := by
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
  have hα : ContinuousOn (fun z => Real.arccos (-(torusThickInvTheta z) 0)) torusThickOpenDom :=
    Real.continuous_arccos.comp_continuousOn hθ0.neg
  have hψ : ContinuousOn (fun z => |Real.arcsin ((torusThickInvPhi z) 1)|) torusThickOpenDom :=
    (Real.continuous_arcsin.comp_continuousOn hφ1).abs
  have hvn : ContinuousOn (fun z => ‖torusThickInvV z‖) torusThickOpenDom := hv.norm
  have h1 := hθ1.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (0 : ℝ)))
  have h2 := hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := hα.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioo (a := α_lo) (b := α_hi))
  have h4 := hψ.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := ψ_lim))
  have h5 := hvn.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioo (a := r_lo) (b := r_hi))
  have hEq : swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi =
      (torusThickOpenDom ∩ (fun z => (torusThickInvTheta z) 1) ⁻¹' Iio 0) ∩
      (torusThickOpenDom ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Ioi 0) ∩
      (torusThickOpenDom ∩ (fun z => Real.arccos (-(torusThickInvTheta z) 0)) ⁻¹' Ioo α_lo α_hi) ∩
      (torusThickOpenDom ∩ (fun z => |Real.arcsin ((torusThickInvPhi z) 1)|) ⁻¹' Iio ψ_lim) ∩
      (torusThickOpenDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Ioo r_lo r_hi) := by
    ext z; simp only [swMidJ2_torusOpenBox, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_Iio, mem_Ioi, mem_Ioo]; tauto
  rw [hEq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

/-- Exact coordinate recovery on `s31cMerTubeChart4D false` for `α ∈ (0, π)`, `|ψ| ≤ 1/2`, `‖v‖ < 2`. -/
lemma swMidJ2_merTube_coords {α ψ : ℝ} {v : Euc 2}
    (hα0 : 0 < α) (hαpi : α < Real.pi) (hψ : |ψ| ≤ 1 / 2) (hv2 : ‖v‖ < 2) :
    let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    z ∈ torusThickOpenDom ∧
    (torusThickInvTheta z) 1 < 0 ∧
    0 < (torusThickInvPhi z) 0 ∧
    Real.arccos (-(torusThickInvTheta z) 0) = α ∧
    Real.arcsin ((torusThickInvPhi z) 1) = ψ ∧
    ‖torusThickInvV z‖ = ‖v‖ := by
  intro z
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv2
  have hz_eq : z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
    dsimp only [z]; rw [s31cMerTubeChart4D_apply]; rfl
  rw [hz_eq]
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  have hpi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hψ).1], by linarith [(abs_le.mp hψ).2]⟩
  refine ⟨hI.2.2.2, ?_, ?_, ?_, ?_, by rw [hI.2.2.1]⟩
  · rw [hI.1, rotAngle2D_torusAntiE0]; change -Real.sin α < 0; linarith
  · rw [hI.2.1, rotAngle2D_torusBaseE0]; exact hcos_pos
  · rw [hI.1, rotAngle2D_torusAntiE0]
    change Real.arccos (-(-Real.cos α)) = α
    rw [neg_neg, Real.arccos_cos hα0.le hαpi.le]
  · rw [hI.2.1, rotAngle2D_torusBaseE0]
    change Real.arcsin (Real.sin ψ) = ψ
    exact Real.arcsin_sin (by linarith [(abs_le.mp hψ).1]) (by linarith [(abs_le.mp hψ).2])

lemma swMidJ2_merTube_mem_torusOpenBox {α_lo α_hi ψ_lim r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (hαlo0 : 0 ≤ α_lo) (hαhipi : α_hi ≤ Real.pi) (hψlim : ψ_lim ≤ 1 / 2) (hrhi2 : r_hi ≤ 2)
    (hα1 : α_lo < α) (hα2 : α < α_hi) (hψ : |ψ| < ψ_lim) (hr1 : r_lo < ‖v‖) (hr2 : ‖v‖ < r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi := by
  have hc := swMidJ2_merTube_coords (hαlo0.trans_lt hα1) (hα2.trans_le hαhipi)
    (hψ.le.trans hψlim) (hr2.trans_le hrhi2)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.2.2.2.1]; exact hα1
  · rw [hc.2.2.2.1]; exact hα2
  · rw [hc.2.2.2.2.1]; exact hψ
  · rw [hc.2.2.2.2.2]; exact hr1
  · rw [hc.2.2.2.2.2]; exact hr2

lemma swMidJ2_torusOpenBox_coords {α_lo α_hi ψ_lim r_lo r_hi : ℝ}
    (hαlo0 : 0 ≤ α_lo) (hαhipi : α_hi ≤ Real.pi) {z : Euc4}
    (hz : z ∈ swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi) :
    ∃ (α ψ : ℝ) (v : Euc 2),
      α_lo < α ∧ α < α_hi ∧ |ψ| < ψ_lim ∧ r_lo < ‖v‖ ∧ ‖v‖ < r_hi ∧
      Real.arccos (-(torusThickInvTheta z) 0) = α ∧
      ‖torusThickInvV z‖ = ‖v‖ ∧
      z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
  obtain ⟨hdom, hθ1, hφ0, hα1, hα2, hψ, hr1, hr2⟩ := hz
  obtain ⟨hnθ, hnφ⟩ := s2b_torusThickInv_unit hdom
  let α : ℝ := Real.arccos (-(torusThickInvTheta z) 0)
  let ψ : ℝ := Real.arcsin ((torusThickInvPhi z) 1)
  have hθ_sq : (torusThickInvTheta z 0) ^ 2 + (torusThickInvTheta z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvTheta z)
    rw [hnθ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hφ_sq : (torusThickInvPhi z 0) ^ 2 + (torusThickInvPhi z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvPhi z)
    rw [hnφ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hθ0_le : |(torusThickInvTheta z) 0| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvTheta z) (0 : Fin 2)
    rwa [hnθ, Real.norm_eq_abs] at this
  have hφ1_le : |(torusThickInvPhi z) 1| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvPhi z) (1 : Fin 2)
    rwa [hnφ, Real.norm_eq_abs] at this
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (hαlo0.trans_lt hα1) (hα2.trans_le hαhipi)
  have hcos_α : Real.cos α = -(torusThickInvTheta z) 0 := by
    dsimp only [α]
    exact Real.cos_arccos (by linarith [(abs_le.mp hθ0_le).2]) (by linarith [(abs_le.mp hθ0_le).1])
  have hθ_eq : torusThickInvTheta z = rotAngle2D α torusAntiE0 := by
    rw [rotAngle2D_torusAntiE0]
    ext i; fin_cases i
    · change torusThickInvTheta z 0 = -Real.cos α; linarith
    · change torusThickInvTheta z 1 = -Real.sin α
      have hsq : (torusThickInvTheta z 1) ^ 2 = (Real.sin α) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq α
        rw [hcos_α, neg_sq] at hsc
        linarith
      nlinarith [hsin_pos, hθ1]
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
  refine ⟨α, ψ, torusThickInvV z, hα1, hα2, hψ, hr1, hr2, rfl, rfl, ?_⟩
  rw [s31cMerTubeChart4D_apply]
  change z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) (torusThickInvV z)
  rw [← hθ_eq, ← hφ_eq, torusThickMap_torusThickInv hdom]

lemma swMidJ2_torusOpenBox_subset_torusBox4D {α_lo α_hi ψ_lim r_lo r_hi : ℝ}
    (hαlo0 : 0 ≤ α_lo) (hαhipi : α_hi ≤ Real.pi) :
    swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi ⊆ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi := by
  intro z hz
  obtain ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, _, _, rfl⟩ := swMidJ2_torusOpenBox_coords hαlo0 hαhipi hz
  rw [cdx25B2_torusBox4D_mem_iff]
  exact ⟨α, ψ, v, hα1.le, hα2.le, hψ.le, hr1.le, hr2.le, by rw [s31cMerTubeChart4D_apply]; rfl⟩

end TorusOpenBox

/-! ## Section 2: Constant-`s31cCircleIso` Normal-Frame `sin` Morph & Complete Top Adapter -/

section TopAdapter

/-- Constant-`s31cCircleIso` (`lam ≡ 1`) flat-`r` triangular frame morph from
`(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0, r_flat • s31cCircleIso false s 1 u)` to
`(τ - sgnVal * ε_t1 * R_bot * sin ((σ/8) * w 1), φ + (σ/8) * w 0, r_mid_f • s31cCircleIso false s 1 u)`. -/
theorem swMidJ2_topSinMorph_piece4D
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
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hpD => by
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hpD.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
    exact ⟨by linarith [hpD.1], by linarith [hpD.2.1], by linarith, by linarith⟩
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hχ0 : ContDiff ℝ ∞ (fun p : Euc 3 => χ (p 0)) := hχ_cd.comp hp0
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul
        ((((contDiff_const.sub hχ0).mul contDiff_const).mul hp2).add
         (((hχ0.mul contDiff_const).mul contDiff_const).mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))))
    · exact contDiff_const.add
        ((((contDiff_const.sub hχ0).mul contDiff_const).add (hχ0.mul contDiff_const)).mul hp1)
    · exact ((contDiff_const.sub (contDiff_const.mul hp0)).mul contDiff_const).add
        (((contDiff_const.mul hp0).sub contDiff_const).mul contDiff_const)
  have hcos_pos_U3 : ∀ p ∈ U_3, 0 < Real.cos ((σ / 8) * p 2) := fun p hpU => by
    have hpi := Real.two_le_pi
    have habs : |(σ / 8) * p 2| < 1 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hσ0, hσ1, hpU.2.2.2, abs_nonneg (p 2)]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hconv_pos : ∀ {c a b : ℝ}, 0 ≤ c → c ≤ 1 → 0 < a → 0 < b → 0 < (1 - c) * a + c * b := by
    intro c a b hc0 hc1 ha hb
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · linarith
    · nlinarith only [hcpos, hc1, ha, hb]
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hpU => by
    have hχd : HasFDerivAt (fun x : Euc 3 => χ (x 0))
        ((deriv χ (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
      have h1 := ((hχ_cd.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p
        (childBWire_proj3_hasFDerivAt 0 p)
      exact h1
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
      refine hsub.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, a_v, b_v]; ring
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        (e_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         f_v • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have hcoef := ((hχd.const_sub 1).mul_const δ_top).add (hχd.mul_const (σ / 8))
      have hm := (hcoef.mul (childBWire_proj3_hasFDerivAt 1 p)).const_add φ
      refine hm.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, e_v, f_v]; ring
    have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
        (c_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have h1 := ((childBWire_proj3_hasFDerivAt 0 p).const_mul 2).const_sub 3
      have h2 := (((childBWire_proj3_hasFDerivAt 0 p).const_mul 2).sub_const 2).mul_const r_mid_f
      have h3 := (h1.mul_const r_flat).add h2
      refine h3.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, c_v]; ring
    have hchi := hχ_01 (p 0)
    have hf_pos : 0 < f_v := hconv_pos hchi.1 hchi.2 hδtop0 (by positivity)
    have hcos_p : 0 < Real.cos ((σ / 8) * p 2) := hcos_pos_U3 p hpU
    have hinner_pos : 0 < (1 - χ (p 0)) * δ_top + χ (p 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) := by
      have hterm2 : 0 < ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) := by
        have := hp.hεt1_pos; positivity
      have := hconv_pos hchi.1 hchi.2 hδtop0 hterm2
      linarith
    have hdet : a_v * 0 - b_v * c_v ≠ 0 := by
      rw [mul_zero, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr
        (mul_ne_zero (childBWireSgnVal_ne_zero sgn) hinner_pos.ne')) (by dsimp only [c_v]; linarith))
    exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hpU)).differentiableAt (by simp))
      h0d h1d h2d hf_pos.ne' hdet
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hpD q hqD hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp0 : p 0 = q 0 := by nlinarith only [h2, hrflat_lt]
    rw [hp0] at h0 h1
    have hchi := hχ_01 (q 0)
    have hf_pos : 0 < (1 - χ (q 0)) * δ_top + χ (q 0) * (σ / 8) :=
      hconv_pos hchi.1 hchi.2 hδtop0 (by positivity)
    have hp1 : p 1 = q 1 := mul_left_cancel₀ hf_pos.ne' (by linarith)
    have hfun_eq : (1 - χ (q 0)) * δ_top * p 2 + χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2) =
        (1 - χ (q 0)) * δ_top * q 2 + χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * q 2) :=
      mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) (by linarith)
    have hstrict : StrictMonoOn (fun x : ℝ => (1 - χ (q 0)) * δ_top * x +
        χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * x)) (Set.Icc (-1 : ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
      · exact ((continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        have hd_x : HasDerivAt (fun y : ℝ => (1 - χ (q 0)) * δ_top * y +
            χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * y))
            ((1 - χ (q 0)) * δ_top + χ (q 0) * ε_t1 * R_bot * (Real.cos ((σ / 8) * x) * (σ / 8))) x := by
          have hlin := (hasDerivAt_id x).const_mul ((1 - χ (q 0)) * δ_top)
          have hs := (Real.hasDerivAt_sin ((σ / 8) * x)).comp x ((hasDerivAt_id x).const_mul (σ / 8))
          have hsum := hlin.add (hs.const_mul (χ (q 0) * ε_t1 * R_bot))
          exact hsum.congr_deriv (by ring)
        rw [hd_x.deriv]
        have hpi := Real.two_le_pi
        have hcos_x : 0 < Real.cos ((σ / 8) * x) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1, hσ0, hσ1], by nlinarith [hx.2, hσ0, hσ1]⟩
        have ht2 : 0 < ε_t1 * R_bot * (Real.cos ((σ / 8) * x) * (σ / 8)) := by
          have := hp.hεt1_pos; positivity
        have := hconv_pos hchi.1 hchi.2 hδtop0 ht2
        linarith
    have hp2_Icc : p 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2])
    have hq2_Icc : q 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hqD.2.2])
    have hp2 : p 2 = q 2 := hstrict.injOn hp2_Icc hq2_Icc hfun_eq
    ext i; fin_cases i <;> assumption
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hpU => by
    have hchi := hχ_01 (p 0)
    have hpi := Real.two_le_pi
    have hsin_abs : |Real.sin ((σ / 8) * p 2)| ≤ (σ / 8) * |p 2| := by
      calc |Real.sin ((σ / 8) * p 2)| ≤ |(σ / 8) * p 2| := Real.abs_sin_le_abs
        _ = (σ / 8) * |p 2| := by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
    have hα_diff : |(G p) 0 - τ| < 3 / 2 * δ_desc := by
      dsimp only [G]
      simp only [Matrix.cons_val_zero, sub_sub_cancel_left, abs_neg, abs_mul, childBWireSgnVal_abs, one_mul]
      have ht1 : |(1 - χ (p 0)) * δ_top * p 2| ≤ (1 - χ (p 0)) * δ_desc * |p 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hchi.2]), abs_of_pos hδtop0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδtop_lt.le (by linarith [hchi.2])) (abs_nonneg _)
      have ht2 : |χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤ χ (p 0) * δ_desc * |p 2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hchi.1, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
        have hc : 0 ≤ χ (p 0) * ε_t1 * R_bot := mul_nonneg (mul_nonneg hchi.1 hp.hεt1_pos.le) hRbot_pos.le
        have h1 : χ (p 0) * ε_t1 * R_bot * |Real.sin ((σ / 8) * p 2)| ≤
            χ (p 0) * (ε_t1 * R_bot * (σ / 8)) * |p 2| := by
          have := mul_le_mul_of_nonneg_left hsin_abs hc; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAng.le hchi.1) (abs_nonneg _))
      have hsum : |(1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤
          δ_desc * |p 2| := (abs_add_le _ _).trans (by linarith)
      nlinarith only [hsum, hpU.2.2.2, hδdesc0]
    have hψ_diff : |(G p) 1 - φ| < 3 / 2 * δ_desc := by
      dsimp only [G]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left, abs_mul]
      have hcoef : |(1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)| ≤ δ_desc := by
        rw [abs_of_nonneg (by nlinarith only [hchi.1, hchi.2, hδtop0, hσ0])]
        nlinarith only [hchi.1, hchi.2, hδtop_lt, hPhi]
      nlinarith only [hcoef, hpU.2.2.1, hδdesc0, abs_nonneg (p 1)]
    have hr_lo : 1 / 2 < (G p) 2 := by
      dsimp only [G]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have h1 : r_mid_f - r_flat < 1 / 4 := by
        have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; positivity
        linarith only [hrflat_lo, hrmid_hi, hp.hεs_le, hμ, hnn]
      nlinarith only [hpU.1, hrflat_lo, hrflat_lt, h1, hμ]
    have hr_hi : (G p) 2 < 2 := by
      dsimp only [G]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; positivity
      have h1 : r_mid_f - r_flat < 1 / 4 := by linarith only [hrflat_lo, hrmid_hi, hp.hεs_le, hμ, hnn]
      nlinarith only [hpU.1, hpU.2.1, hrmid_hi, hp.hεs_le, hnn, h1, hrflat_lt]
    have hα_abs : |(G p) 0| < 1 / 4 := by
      have := abs_add_le ((G p) 0 - τ) τ; rw [sub_add_cancel] at this; linarith
    have hψ_abs : |(G p) 1| < 1 / 4 := by
      have := abs_add_le ((G p) 1 - φ) φ; rw [sub_add_cancel] at this; linarith
    exact ⟨by linarith [(abs_lt.mp hα_abs).1], by linarith [(abs_lt.mp hα_abs).2],
      by linarith, hr_lo, hr_hi⟩
  let A := childBWire_regAnn_of_3D s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h := childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) zero_lt_one q.1.1.1 q.1.2.1 hu1
    have hA : A.F (handleToEuc4 q.1) = _ := by
      simpa only [handleToEuc4, one_smul] using h
    rw [hA]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ ?_)
    · ext i; fin_cases i
      · simp only [G, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hχ_1]; ring
      · simp only [G, Matrix.cons_val_one, Matrix.cons_val_zero, hχ_1]; ring
    · congr 1
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h := childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by norm_num : (0 : ℝ) < 3 / 2) q.1.1.1 q.1.2.1 hu1
    change A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    rw [show A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _ from h]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ ?_)
    · ext i; fin_cases i
      · simp only [G, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hχ_32]; ring
      · simp only [G, Matrix.cons_val_one, Matrix.cons_val_zero, hχ_32]; ring
    · congr 1
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u ≤ 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set p : Euc 3 := WithLp.toLp 2 ![r_u, w 0, w 1]
    have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw1
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have hchi := hχ_01 r_u
    have hr_lo : r_flat ≤ (G p) 2 := by
      dsimp only [G, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith only [hru1, hrflat_lt]
    have hr_hi : (G p) 2 ≤ r_mid_f := by
      dsimp only [G, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith only [hru32, hrflat_lt]
    have hr_lt2 : (G p) 2 < 2 := by
      have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; positivity
      linarith only [hr_hi, hrmid_hi, hp.hεs_le, hnn]
    have hα_le : |(G p) 0 - τ| ≤ δ_desc := by
      dsimp only [G, p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        sub_sub_cancel_left, abs_neg, abs_mul, childBWireSgnVal_abs, one_mul]
      have hsin_le : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 := by
        calc |Real.sin ((σ / 8) * w 1)| ≤ |(σ / 8) * w 1| := Real.abs_sin_le_abs
          _ = (σ / 8) * |w 1| := by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
          _ ≤ σ / 8 := mul_le_of_le_one_right (by positivity) hw1_abs
      have ht1 : |(1 - χ r_u) * δ_top * w 1| ≤ (1 - χ r_u) * δ_desc := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hchi.2]), abs_of_pos hδtop0]
        exact (mul_le_of_le_one_right (mul_nonneg (by linarith [hchi.2]) hδtop0.le) hw1_abs).trans
          (mul_le_mul_of_nonneg_left hδtop_lt.le (by linarith [hchi.2]))
      have ht2 : |χ r_u * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)| ≤ χ r_u * δ_desc := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hchi.1, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
        have hc : 0 ≤ χ r_u * ε_t1 * R_bot := mul_nonneg (mul_nonneg hchi.1 hp.hεt1_pos.le) hRbot_pos.le
        have h1 : χ r_u * ε_t1 * R_bot * |Real.sin ((σ / 8) * w 1)| ≤ χ r_u * (ε_t1 * R_bot * (σ / 8)) := by
          have := mul_le_mul_of_nonneg_left hsin_le hc; linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hAng.le hchi.1)
      exact (abs_add_le _ _).trans (by linarith)
    have hψ_le : |(G p) 1 - φ| ≤ δ_desc := by
      dsimp only [G, p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, abs_mul]
      have hcoef : |(1 - χ r_u) * δ_top + χ r_u * (σ / 8)| ≤ δ_desc := by
        rw [abs_of_nonneg (by nlinarith only [hchi.1, hchi.2, hδtop0, hσ0])]
        nlinarith only [hchi.1, hchi.2, hδtop_lt, hPhi]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw0_abs).trans hcoef
    have hiso_norm : ‖s31cCircleIso false s 1 θ_u‖ = 1 :=
      (s31cCircleIso_norm false s 1 θ_u).trans hθu
    have hinv := childBWire_merTubeChart4D_false_inv (α := (G p) 0) (ψ := (G p) 1)
      (by linarith : 0 < (G p) 2) hr_lt2 hiso_norm
    refine ⟨⟨(G p) 0, (G p) 1, (G p) 2 • s31cCircleIso false s 1 θ_u, hα_le, hψ_le, ?_, ?_, ?_⟩,
      by rw [hinv.2.2.2]; exact hr_lo, by rw [hinv.2.2.2]; exact hr_hi⟩
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), hiso_norm, mul_one]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), hiso_norm, mul_one]
      have h1R : 1 ≤ R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
      have : ε_t0 * 1 ≤ ε_t0 * R_bot := mul_le_mul_of_nonneg_left h1R hp.hεt0_pos.le
      linarith
    · rw [s31cMerTubeChart4D_apply]; rfl
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u < 3 / 2 := hz.2.1
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set p : Euc 3 := WithLp.toLp 2 ![r_u, w 0, w 1]
    have hr_lo : r_flat ≤ (G p) 2 := by
      dsimp only [G, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith only [hru1, hrflat_lt]
    have hr_lt : (G p) 2 < r_mid_f := by
      dsimp only [G, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith only [hru32, hrflat_lt]
    have hr_lt2 : (G p) 2 < 2 := by
      have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; positivity
      linarith only [hr_lt, hrmid_hi, hp.hεs_le, hnn]
    have hiso_norm : ‖s31cCircleIso false s 1 θ_u‖ = 1 :=
      (s31cCircleIso_norm false s 1 θ_u).trans hθu
    have hinv := childBWire_merTubeChart4D_false_inv (α := (G p) 0) (ψ := (G p) 1)
      (by linarith : 0 < (G p) 2) hr_lt2 hiso_norm
    rw [hinv.2.2.2]; exact hr_lt

/-- **Complete Top Adapter (`swMidJ2_topAdapter4D`)**:
Joins `swMidJ2_topSinMorph_piece4D` with compiled `ChildBWire_04A1A.childBWire_topFlatten_piece4D`
and `childBWire_topCollar_piece4D` into ONE `Cdx25B2RegularAnnulus Euc4` inside
`cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ/2) (1 + ε_s - ε_t0)`, bridging
`(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0, r_flat • s31cCircleIso false s 1 u)` to the exact
thinned `s2bShellPinched false` departure at `(d, σ)`. -/
theorem swMidJ2_topAdapter4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc δ_top r_flat : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hδtop0 : 0 < δ_top) (hδtop_lt : δ_top < δ_desc)
    (hrflat_lo : 1 + μ / 2 < r_flat)
    (hrflat_hi : r_flat < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < min (d / 4) (d_ex * d / 4)) :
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
  let r_mid_f : ℝ := (r_flat + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrflat_lt : r_flat < r_mid_f := by dsimp only [r_mid_f]; linarith
  have hrmid_hi : r_mid_f < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_mid_f]; linarith
  have hrmid_lo : 1 + μ / 2 < r_mid_f := hrflat_lo.trans hrflat_lt
  obtain ⟨A_sin, hSin_in, hSin_out, hSin_ann, hSin_open⟩ :=
    swMidJ2_topSinMorph_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 hδtop0 hδtop_lt hrflat_lo hrflat_lt hrmid_hi hAng hPhi
  obtain ⟨A_fl, hFl_out, hFl_in, hFl_ann, hFl_open⟩ :=
    childBWire_topFlatten_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 hrmid_lo hrmid_hi hAng hPhi hCos
  obtain ⟨A_col, hCol_out, hCol_in, hCol_ann, hCol_open⟩ :=
    childBWire_topCollar_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 (hrflat_lo.trans hrflat_hi) hAng hPhi hCos
  -- Join `A_sin` and `A_fl` inside `V₁ := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - ε_t0 * R_bot)`:
  let V₁ : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - ε_t0 * R_bot)
  have hSep1 : Disjoint (A_sin.F '' cdx25B_openAnnulus) (A_fl.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    linarith [hSin_open z hz1, (hFl_ann z hz2).2.1]
  have hSeam1 : ∀ q : attachingRegion, A_fl.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [hFl_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos (by dsimp only [R_bot]; nlinarith only [hd0, hdex0])]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; exact mul_le_of_le_one_right (by positivity) hw1_abs)
      have hmul : ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ ε_t1 * R_bot * (σ / 8) :=
        mul_le_mul_of_nonneg_left hs (by have := hp.hεt1_pos; dsimp only [R_bot]; positivity)
      linarith
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      exact (mul_le_of_le_one_right (by positivity) hw0_abs).trans_lt hPhi
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hiso : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 :=
      (s31cCircleIso_norm false s 1 q.1.1.1).trans (mem_sphere_zero_iff_norm.mp q.2)
    have hhi2 : 1 + ε_s - ε_t0 * R_bot ≤ 2 := by
      have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; dsimp only [R_bot]; positivity
      linarith only [hp.hεs_le, hnn]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hiso hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hrflat_lt hrmid_hi hhi2
  obtain ⟨A_12, h12_in, h12_out, h12_ann, h12_open⟩ :=
    cdx25B2_join_annuli A_sin A_fl (childBWire_descentOpenBox_isOpen _ _ _ _ _)
      (fun q => (hSin_out q).trans (hFl_in q).symm) hSep1 hSeam1
  -- Join `A_12` and `A_col` inside `V₂ := childBWire_descentOpenBox τ φ δ_desc r_mid_f (1 + ε_s - (1 + d) * ε_t0)`:
  let V₂ : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_mid_f (1 + ε_s - (1 + d) * ε_t0)
  have h1dR : 1 + d < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
  have hRbot_gt : (1 + d) * ε_t0 < ε_t0 * R_bot := by nlinarith only [h1dR, hp.hεt0_pos]
  have hSep2 : Disjoint (A_12.F '' cdx25B_openAnnulus) (A_col.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨_, hcol_lo, _, α, hα_lt, hθ_eq, hcol_ell⟩ := hCol_ann z hz2
    rcases h12_open hz1 with (hzSin | hzV1) | hzFl
    · linarith [(hSin_ann z hzSin).2.2, hrmid_hi, hcol_lo]
    · linarith [(childBWire_descentOpenBox_subset hzV1).2.2, hcol_lo]
    · linarith [hFl_open z hzFl α hα_lt hθ_eq, hcol_ell]
  have hSeam2 : ∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    rw [hCol_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos (by dsimp only [R_bot]; nlinarith only [hd0, hdex0])]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; exact mul_le_of_le_one_right (by positivity) hw1_abs)
      have hmul : ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ ε_t1 * R_bot * (σ / 8) :=
        mul_le_mul_of_nonneg_left hs (by have := hp.hεt1_pos; dsimp only [R_bot]; positivity)
      linarith
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      exact (mul_le_of_le_one_right (by positivity) hw0_abs).trans_lt hPhi
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hiso : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 :=
      (s31cCircleIso_norm false s 1 q.1.1.1).trans (mem_sphere_zero_iff_norm.mp q.2)
    have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
    have hRbot_lt2 : R_bot < 3 / 2 := by dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4]
    have hlo_r : r_mid_f < 1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1) := by
      have hrc : R_bot * Real.cos ((σ / 8) * q.1.2.1 1) ≤ R_bot := by
        nlinarith only [hRbot_pos, Real.cos_le_one ((σ / 8) * q.1.2.1 1)]
      nlinarith only [hrc, hp.hεt0_pos, hrmid_hi]
    have hhi_r : 1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1) < 1 + ε_s - (1 + d) * ε_t0 := by
      have hcos_lb : 1 - ((σ / 8) * q.1.2.1 1) ^ 2 / 2 ≤ Real.cos ((σ / 8) * q.1.2.1 1) := by
        linarith [childBWire_one_sub_cos_le ((σ / 8) * q.1.2.1 1)]
      have hsq_le : ((σ / 8) * q.1.2.1 1) ^ 2 ≤ (σ / 8) ^ 2 := by
        rw [mul_pow]
        have hw1sq : (q.1.2.1 1) ^ 2 ≤ 1 := by
          nlinarith only [sq_abs (q.1.2.1 1), hw1_abs, abs_nonneg (q.1.2.1 1)]
        nlinarith only [hw1sq, sq_nonneg (σ / 8)]
      have hcos_d : (σ / 8) ^ 2 / 2 < d_ex * d / 4 := hCos.trans_le (min_le_right _ _)
      have hrc : 1 + d < R_bot * Real.cos ((σ / 8) * q.1.2.1 1) := by
        dsimp only [R_bot] at hRbot_lt2 ⊢
        nlinarith only [hcos_lb, hsq_le, hcos_d, hRbot_pos, hRbot_lt2, hd0, hdex0]
      nlinarith only [hrc, hp.hεt0_pos]
    have hhi2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hiso hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hlo_r hhi_r hhi2
  obtain ⟨A, hA_in, hA_out, hA_ann, hA_open⟩ :=
    cdx25B2_join_annuli A_12 A_col (childBWire_descentOpenBox_isOpen _ _ _ _ _)
      (fun q => (h12_out q).trans ((hFl_out q).trans (hCol_in q).symm)) hSep2 hSeam2
  have hBand_mono : ∀ {a' b' : ℝ}, 1 + μ / 2 ≤ a' → b' ≤ 1 + ε_s - ε_t0 →
      cdxUltra25_radialDescentBand τ φ δ_desc a' b' ⊆
        cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) :=
    fun ha hb z ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ => ⟨α, ψ, v, h1, h2, ha.trans h3, h4.trans hb, h5⟩
  have h1d_le : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
  have hRbot_le_sh : 1 + ε_s - ε_t0 * R_bot ≤ 1 + ε_s - ε_t0 := by
    nlinarith only [h1dR, hd0, hp.hεt0_pos]
  refine ⟨A, fun q => (hA_in q).trans ((h12_in q).trans (hSin_in q)),
    fun q => (hA_out q).trans (hCol_out q), ?_, ?_⟩
  · intro z hz
    rcases hA_ann hz with (hz12 | hzV2) | hzCol
    · rcases h12_ann hz12 with (hzSin | hzV1) | hzFl
      · exact ⟨(hSin_ann z hzSin).1, (hSin_ann z hzSin).2.1⟩
      · obtain ⟨hb, hlo, _⟩ := childBWire_descentOpenBox_subset hzV1
        exact ⟨hBand_mono hrflat_lo.le hRbot_le_sh hb, hlo.le⟩
      · exact ⟨(hFl_ann z hzFl).1, hrflat_lt.le.trans (hFl_ann z hzFl).2.1⟩
    · obtain ⟨hb, hlo, _⟩ := childBWire_descentOpenBox_subset hzV2
      exact ⟨hBand_mono hrmid_lo.le h1d_le hb, (hrflat_lt.trans hlo).le⟩
    · exact ⟨(hCol_ann z hzCol).1, hrflat_hi.le.trans (hCol_ann z hzCol).2.1⟩
  · intro z hz
    rcases hA_open hz with (hz12 | hzV2) | hzCol
    · rcases h12_ann hz12 with (hzSin | hzV1) | hzFl
      · exact Or.inl (by linarith [(hSin_ann z hzSin).2.2, hrmid_hi, hRbot_gt])
      · exact Or.inl (by linarith [(childBWire_descentOpenBox_subset hzV1).2.2, hRbot_gt])
      · exact Or.inl (hFl_ann z hzFl).2.2
    · exact Or.inl (childBWire_descentOpenBox_subset hzV2).2.2
    · exact Or.inr (hCol_open z hzCol)

end TopAdapter

#print axioms Poincare4DModern.Core.swMidJ2_torusOpenBox_isOpen
#print axioms Poincare4DModern.Core.swMidJ2_merTube_coords
#print axioms Poincare4DModern.Core.swMidJ2_torusOpenBox_subset_torusBox4D
#print axioms Poincare4DModern.Core.swMidJ2_topSinMorph_piece4D
#print axioms Poincare4DModern.Core.swMidJ2_topAdapter4D

end Poincare4DModern.Core
