import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04S2_SeamBridgeModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04T_TorusMiddleConnector4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04M_SeamSectorAndBaseReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B2_JointChildAChildBBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_RadialTaperMeridian4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# ChildB Wire — Module 04C1: Forward-Cone Clearance, Torus Connector Lift & Seam Bridge Lift
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04C1_SeamLiftAndCone4D`)

Provides the four clean manifold-lifting and disjointness components connecting `04S2` (Euclidean
seam bridge), `04T` (Euclidean torus connector), `04M` (budgeted base exit, `Box4`, thinned exit),
and `Cdx25B2_49B2` (joint ChildA + ChildB reserved body) into `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`:
1. `childBWire_merTube_cone_bound` & `childBWire_forwardCone_clear_modelTorus`: elementary zero-inverse
   proof that every point `(u, v)` in the forward cone `0 < ‖u - a‖`, `θ_sec * ‖u - a‖ ≤ inner (u - a) z.1`
   avoids `(S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D`.
2. `childBWire_farBox4_clear_seamBox`: compactness margin `e_far > 0` separating `Box4 ∩ {α ≤ α_seam - η₀}`
   from `F '' childBAnnProdBox a d_box (1 + d_box)`.
3. `childBWire_lift_torusConnector_4D`: post-composes `04T` with `cdxUltra25_radialTaperTwist` and lifts
   by `(S1.t t.1).torusMap t.2.1` to `T_tor : Cdx25B2RegularAnnulus M` matching `C_seam` and `E_thinned`,
   clearing all obstacles, `A_base`, and `E_thinned` (open annulus).
4. `childBWire_lift_seamBridge_4D`: lifts `04S2` by `F = (S1.B.base t.1).F (S1.ρ t.1)` to
   `C_seam : Cdx25B2RegularAnnulus M` matching `A_base'` and `T_tor`, proving forward-cone containment,
   obstacle/Stage-1/base/torus clearance, and open-annulus disjointness from `T_tor`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Forward-Cone Exclusion of `modelPuncturedTorus4D` -/

section ForwardConeExclusion

private lemma childBWire_prodBox_mono {p₀ : Euc 2} {δ₁ δ₂ R₁ R₂ : ℝ} {z : Euc4}
    (hz : z ∈ childBAnnProdBox p₀ δ₁ R₁) (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    z ∈ childBAnnProdBox p₀ δ₂ R₂ := by
  rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact ⟨(u, v), ⟨Metric.closedBall_subset_closedBall hδ hu,
    Metric.closedBall_subset_closedBall hR hv⟩, rfl⟩

private lemma childBWire_euc2_basis_decomp (d : Euc 2) :
    d = d 0 • WithLp.toLp 2 ![(1 : ℝ), 0] + d 1 • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp

lemma childBWire_sin_half_seamAngle : Real.sin (s31cMerTubeSeamAngle / 2) = 1 / 8 := by
  have hb := s31cMerTubeSeamAngle_bounds
  have hpos : 0 < Real.sin (s31cMerTubeSeamAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hb.1) (by linarith [hb.2, Real.pi_pos])
  have hcos : Real.cos s31cMerTubeSeamAngle = 31 / 32 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hdbl := Real.cos_two_mul' (s31cMerTubeSeamAngle / 2)
  rw [show 2 * (s31cMerTubeSeamAngle / 2) = s31cMerTubeSeamAngle by ring] at hdbl
  have hsq := Real.cos_sq_add_sin_sq (s31cMerTubeSeamAngle / 2)
  nlinarith only [hpos, hcos, hdbl, hsq]

/-- Elementary quadratic cone bound on `modelPuncturedTorus4D`: any point
`s31cMerTubeChart4D false (WithLp.toLp 2 ![α, ψ], w)` in `modelPuncturedTorus4D` with `‖w‖ < 2`
satisfies `‖w‖ ≤ 1`, and if `α_seam < α ≤ α_seam + α_seamAngle / 2` then `α - α_seam ≤ 4 * ψ ^ 2`. -/
theorem childBWire_merTube_cone_bound {α ψ : ℝ} {w : Euc 2}
    (hw2 : ‖w‖ < 2)
    (hmem : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], w)) ∈ modelPuncturedTorus4D) :
    ‖w‖ ≤ 1 ∧ (s31cMerTubeSeamAlpha < α → α ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2 →
      α - s31cMerTubeSeamAlpha ≤ 4 * ψ ^ 2) := by
  rw [s31cMerTubeChart4D_apply] at hmem
  rcases hmem with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq_mem, _⟩, hEq⟩
  change torusThickMap θ'.1 φ'.1 v'.1 = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) w at hEq
  have hw_i (i : Fin 2) : |w i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w i).trans_lt hw2
  have hv'_le : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
  have hv'_i (i : Fin 2) : |v'.1 i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans_lt (by linarith only [hv'_le])
  have hI1 := torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 θ') (norm_eq_one_of_boundaryS1 φ') (hv'_i 0) (hv'_i 1)
  have hI2 := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hw_i 0) (hw_i 1)
  have hθeq : θ'.1 = rotAngle2D α torusAntiE0 := by rw [← hI1.1, hEq, hI2.1]
  have hφeq : φ'.1 = rotAngle2D ψ torusBaseE0 := by rw [← hI1.2.1, hEq, hI2.2.1]
  have hweq : w = v'.1 := by rw [← hI2.2.2.1, ← hEq, hI1.2.2.1]
  refine ⟨hweq ▸ hv'_le, fun hα_gt hα_le => ?_⟩
  have hb := s31cMerTubeSeamAngle_bounds
  let θ : ℝ := Real.pi - α
  let θ₀ : ℝ := s31cMerTubeSeamAngle
  have hθ_lt : θ < θ₀ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_gt; linarith only [hα_gt]
  have hθ_lo : θ₀ / 2 ≤ θ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_le; linarith only [hα_le]
  obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hθ_lt
    (Real.continuous_cos.continuousOn) (fun x _ => Real.hasDerivAt_cos x)
  have hsin_ge : (1 / 8 : ℝ) ≤ Real.sin ξ := by
    rw [← childBWire_sin_half_seamAngle]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [hb.1, Real.pi_pos], by linarith only [hb.2, Real.pi_pos]⟩
      ⟨by linarith only [hξ_mem.1, hθ_lo, hb.1, Real.pi_pos], by linarith only [hξ_mem.2, hb.2, Real.pi_pos]⟩
      (hθ_lo.trans hξ_mem.1.le)
  have hcos_diff : (1 / 8 : ℝ) * (θ₀ - θ) ≤ Real.cos θ - Real.cos θ₀ := by
    have h1 := (eq_div_iff (sub_ne_zero.mpr hθ_lt.ne')).mp hslope.symm
    nlinarith only [h1, hsin_ge, hθ_lt]
  have hcos_θ₀ : Real.cos θ₀ = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hA : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [childBWire_rotAnti_dist_sq_eq]; dsimp only [θ]; rw [Real.cos_pi_sub]; ring
  have hB : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 ≤ ψ ^ 2 := by
    have hnorm : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos ψ := by
      rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, sub_zero]
      have hsc := Real.cos_sq_add_sin_sq ψ
      linear_combination hsc
    have hdbl := Real.cos_two_mul' (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at hdbl
    have hsc := Real.cos_sq_add_sin_sq (ψ / 2)
    have hsin := Real.abs_sin_le_abs (x := ψ / 2)
    have hsq : Real.sin (ψ / 2) ^ 2 ≤ (ψ / 2) ^ 2 := by
      nlinarith only [hsin, sq_abs (Real.sin (ψ / 2)), sq_abs (ψ / 2), abs_nonneg (Real.sin (ψ / 2)), abs_nonneg (ψ / 2)]
    linarith only [hnorm, hdbl, hsc, hsq]
  have hq' : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rw [← hθeq, ← hφeq]; exact hq_mem
  have hθ_eq : θ₀ - θ = α - s31cMerTubeSeamAlpha := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha; ring
  linarith only [hq', hA, hB, hcos_diff, hcos_θ₀, hθ_eq]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Zero-Inverse Forward-Cone Clearance of `modelPuncturedTorus4D`**:
If `F (u, v)` avoids `(torusMap '' modelPuncturedTorus4D) \ F '' (Ttr '' W_cone)` and `(u, v)`
lies in the positive forward cone `0 < ‖u - a‖`, `θ_sec * ‖u - a‖ ≤ inner ℝ (u - a) z.1`,
then `F (u, v) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
theorem childBWire_forwardCone_clear_modelTorus
    {η_tor : ControlRadius}
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {U Wtr : Set Euc4} {Ttr : Euc4 → Euc4}
    (hUinj : Set.InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U)
    (hW : IsOpen Wtr) (hTcd : ContDiffOn ℝ ∞ Ttr Wtr)
    (hCompat : ∀ p ∈ Wtr, Ttr p ∈ U ∧
      (S1.B.base t.1).F (S1.ρ t.1) (Ttr p) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false p))
    (Est : Cdx25B2SeamEstimateData Ttr Wtr
      (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0])
      ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1))
    (hSeam : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) =
        euc2ProdToEuc4 ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1, v))
    (hJac : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (euc4FstCLM ((fderiv ℝ Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![0, 1]))))
        (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1 = 0 ∧
      0 < inner ℝ (euc4FstCLM ((fderiv ℝ Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0]))))
        (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1)
    {θ_sec : ℝ} (hθ0 : 0 < θ_sec)
    {u v : Euc 2} (huv_U : euc2ProdToEuc4 (u, v) ∈ U)
    (hu_pos : 0 < ‖u - ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1)‖)
    (hCone : θ_sec * ‖u - ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1)‖ ≤
      inner ℝ (u - ((S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1))
        (((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)).1)
    (hAway : (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (u, v)) ∈
        (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D →
      ∃ p_t ∈ Wtr,
        ‖euc4FstCLM p_t - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ <
          min (Est.δ₀ / 2) (min (s31cMerTubeSeamAngle / 2)
            (min (Est.c_A / (2 * Est.M_T)) (θ_sec * Est.c_A / (10 * Est.M_T)))) ∧
        ‖euc4SndCLM p_t‖ < 3 / 2 ∧
        s31cMerTubeChart4D false p_t ∈ V.V_inj t ∧
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (u, v)) = (S1.B.base t.1).F (S1.ρ t.1) (Ttr p_t)) :
    (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (u, v)) ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
  intro hMem
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let δ_cone := min (Est.δ₀ / 2) (min (s31cMerTubeSeamAngle / 2)
    (min (Est.c_A / (2 * Est.M_T)) (θ_sec * Est.c_A / (10 * Est.M_T))))
  obtain ⟨p_t, hpW, hq_lt, hw_lt, hdom_pt, hEqF⟩ := hAway hMem
  obtain ⟨y, hy_mod, hEqY⟩ := hMem
  have hT_eq : euc2ProdToEuc4 (u, v) = Ttr p_t := hUinj huv_U (hCompat p_t hpW).1 hEqF
  have hTor_eq : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false p_t) = (S1.t t.1).torusMap t.2.1 y := by
    rw [← (hCompat p_t hpW).2, ← hEqF, hEqY]
  have hChart_mem : s31cMerTubeChart4D false p_t ∈ modelPuncturedTorus4D := by
    rw [V.hVinj_inj t hdom_pt (V.hMod_Vinj t hy_mod) hTor_eq]; exact hy_mod
  let q : Euc 2 := euc4FstCLM p_t
  let w : Euc 2 := euc4SndCLM p_t
  have hpt_eq : p_t = euc2ProdToEuc4 (q, w) := (euc2ProdToEuc4_euc4ToEuc2Prod p_t).symm
  have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
  rw [hpt_eq, hq_eq] at hChart_mem
  obtain ⟨hw_le, hCone_q⟩ := childBWire_merTube_cone_bound (by linarith only [hw_lt]) hChart_mem
  have hq_δ0 : ‖q - p₀‖ ≤ Est.δ₀ := (hq_lt.le).trans ((min_le_left _ _).trans (by linarith [Est.hδ]))
  have hq_ang : ‖q - p₀‖ < s31cMerTubeSeamAngle / 2 :=
    hq_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq_cA : ‖q - p₀‖ < Est.c_A / (2 * Est.M_T) :=
    hq_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq_θ : ‖q - p₀‖ < θ_sec * Est.c_A / (10 * Est.M_T) :=
    hq_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hu_eq : u = euc4FstCLM (Ttr (euc2ProdToEuc4 (q, w))) := by
    rw [← hpt_eq, ← hT_eq, childBAnn_euc4Fst_mk]
  have hq_pos : 0 < ‖q - p₀‖ := by
    by_contra h0; push Not at h0
    have hq0 : q = p₀ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    rw [hq0, hSeam w hw_le, childBAnn_euc4Fst_mk] at hu_eq
    rw [hu_eq, sub_self, norm_zero] at hu_pos
    exact lt_irrefl 0 hu_pos
  -- MVT quadratic remainder for `x ↦ Ttr₁(x, w) - L₀(x - p₀)` on `segment ℝ p₀ q`:
  let L0 : Euc 2 →L[ℝ] Euc 2 :=
    euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, w))).comp childBAnnInl4)
  have hbox_sub : childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) ⊆ Wtr := fun _ hz =>
    Est.hBox (childBWire_prodBox_mono hz (by linarith [Est.hδ]) (by linarith [Est.hε]))
  have hbox_seg : ∀ x ∈ segment ℝ p₀ q, euc2ProdToEuc4 (x, w) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun x hx =>
    ⟨(x, w), ⟨(convex_closedBall p₀ Est.δ₀).segment_subset (mem_closedBall_self Est.hδ.le)
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq_δ0)) hx,
      mem_closedBall_zero_iff.mpr (by linarith [Est.hε])⟩, rfl⟩
  have hRem : ‖(u - a) - L0 (q - p₀)‖ ≤ Est.M_T * ‖q - p₀‖ ^ 2 := by
    let g : Euc 2 → Euc 2 := fun x => euc4FstCLM (Ttr (euc2ProdToEuc4 (x, w))) - L0 (x - p₀)
    have hgd : ∀ x ∈ segment ℝ p₀ q, HasFDerivAt g
        (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (x, w)) -
          fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, w))).comp childBAnnInl4)) x := fun x hx => by
      have hTd := ((hTcd.contDiffAt (hW.mem_nhds (hbox_sub (hbox_seg x hx)))).differentiableAt (by simp)).hasFDerivAt
      have hinl : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (y, w)) childBAnnInl4 x := by
        simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 w x
      exact ((euc4FstCLM.hasFDerivAt.comp x (hTd.comp x hinl)).sub
        (L0.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p₀))).congr_fderiv (by ext h; simp [L0])
    have hfd_lip : ∀ c ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀),
        ∀ d ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀), ‖fderiv ℝ Ttr c - fderiv ℝ Ttr d‖ ≤ Est.M_T * ‖c - d‖ :=
      fun c hc d hd => (childBAnnProdBox_convex p₀ Est.δ₀ (1 + Est.ε₀)).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => ((hTcd.fderiv_of_isOpen hW (m := ∞) (by simp)).contDiffAt
          (hW.mem_nhds (hbox_sub hx))).differentiableAt (by simp))
        (fun x hx => (Est.hBlock x hx).2.2.2) hd hc
    have hm := (convex_segment p₀ q).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hgd x hx).differentiableAt)
      (fun x hx => by
        rw [(hgd x hx).fderiv]
        refine (childBAnn_opNorm_fst_inl _).trans
          ((hfd_lip _ (hbox_seg x hx) _ (hbox_seg p₀ (left_mem_segment ℝ p₀ q))).trans ?_)
        have hd_x : ‖euc2ProdToEuc4 (x, w) - euc2ProdToEuc4 (p₀, w)‖ = ‖x - p₀‖ := by
          have := childBAnn_euc4_dist_inl p₀ (x - p₀) w; rwa [add_sub_cancel] at this
        have hx_le : ‖x - p₀‖ ≤ ‖q - p₀‖ := by
          rcases hx with ⟨s, t', hs, ht', hst, rfl⟩
          have : s • p₀ + t' • q - p₀ = t' • (q - p₀) := by
            have : s = 1 - t' := by linarith; subst this; module
          rw [this, norm_smul, Real.norm_of_nonneg ht']
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le hMT0.le)
      (left_mem_segment ℝ p₀ q) (right_mem_segment ℝ p₀ q)
    have hgeq : g q - g p₀ = (u - a) - L0 (q - p₀) := by
      dsimp only [g]; rw [hu_eq, sub_self, map_zero, sub_zero, hSeam w hw_le, childBAnn_euc4Fst_mk]; abel
    rw [hgeq] at hm
    nlinarith only [hm]
  -- Lower bound `‖u - a‖ ≥ (c_A / 2) * ‖q - p₀‖`:
  have hu_lo : (Est.c_A / 2) * ‖q - p₀‖ ≤ ‖u - a‖ := by
    have hL0_lo : Est.c_A * ‖q - p₀‖ ≤ ‖L0 (q - p₀)‖ :=
      (Est.hBlock _ (hbox_seg p₀ (left_mem_segment ℝ p₀ q))).1 (q - p₀)
    have htri := norm_add_le (u - a) (L0 (q - p₀) - (u - a))
    rw [add_sub_cancel, norm_sub_rev] at htri
    have hM_lt : Est.M_T * ‖q - p₀‖ ≤ Est.c_A / 2 := by
      have h' := (lt_div_iff₀ (show 0 < 2 * Est.M_T by positivity)).mp hq_cA
      nlinarith only [h']
    nlinarith only [hL0_lo, htri, hRem, hM_lt, hq_pos]
  -- Upper bound `inner (u - a) z.1 ≤ 5 * Est.M_T * ‖q - p₀‖ ^ 2`:
  have hInn_hi : inner ℝ (u - a) z.1 ≤ 5 * Est.M_T * ‖q - p₀‖ ^ 2 := by
    have hL0_inn : inner ℝ (L0 (q - p₀)) z.1 =
        (q 0 - s31cMerTubeSeamAlpha) * inner ℝ (L0 (WithLp.toLp 2 ![(1 : ℝ), 0])) z.1 := by
      have hdec := childBWire_euc2_basis_decomp (q - p₀)
      have h0 : (q - p₀) 0 = q 0 - s31cMerTubeSeamAlpha := rfl
      conv_lhs => rw [hdec, map_add, map_smul, map_smul]
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        (hJac w hw_le).1, mul_zero, add_zero, h0]
    have hφ_pos : 0 < inner ℝ (L0 (WithLp.toLp 2 ![(1 : ℝ), 0])) z.1 := (hJac w hw_le).2
    have hφ_le : inner ℝ (L0 (WithLp.toLp 2 ![(1 : ℝ), 0])) z.1 ≤ Est.M_T := by
      have h1 := abs_real_inner_le_norm (L0 (WithLp.toLp 2 ![(1 : ℝ), 0])) z.1
      rw [norm_eq_one_of_boundaryS1 z, mul_one] at h1
      have he0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]
      have hL0_op : ‖L0‖ ≤ Est.M_T :=
        (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ (hbox_seg p₀ (left_mem_segment ℝ p₀ q))).2.2.1
      have h2 := (L0.le_opNorm (WithLp.toLp 2 ![(1 : ℝ), 0])).trans
        ((mul_le_mul_of_nonneg_right hL0_op (norm_nonneg _)).trans (by rw [he0, mul_one]))
      exact (le_abs_self _).trans (h1.trans h2)
    have hLin_hi : inner ℝ (L0 (q - p₀)) z.1 ≤ 4 * Est.M_T * ‖q - p₀‖ ^ 2 := by
      rw [hL0_inn]
      by_cases hgt : s31cMerTubeSeamAlpha < q 0
      · have hq0_le : q 0 ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2 := by
          have h1 : |q 0 - s31cMerTubeSeamAlpha| ≤ ‖q - p₀‖ := by
            have := PiLp.norm_apply_le (q - p₀) (0 : Fin 2)
            simpa only [Real.norm_eq_abs, PiLp.sub_apply, p₀, Matrix.cons_val_zero] using this
          linarith only [(abs_le.mp h1).2, hq_ang]
        have h4ψ := hCone_q hgt hq0_le
        have hψsq : (q 1) ^ 2 ≤ ‖q - p₀‖ ^ 2 := by
          have h1 : |q 1| ≤ ‖q - p₀‖ := by
            have := PiLp.norm_apply_le (q - p₀) (1 : Fin 2)
            simpa only [Real.norm_eq_abs, PiLp.sub_apply, p₀, Matrix.cons_val_one, Matrix.head_cons, sub_zero] using this
          nlinarith only [sq_abs (q 1), h1, abs_nonneg (q 1), norm_nonneg (q - p₀)]
        nlinarith only [h4ψ, hψsq, hφ_pos, hφ_le, hgt]
      · nlinarith only [not_lt.mp hgt, hφ_pos, hMT0, sq_nonneg ‖q - p₀‖]
    have hRem_inn : inner ℝ ((u - a) - L0 (q - p₀)) z.1 ≤ Est.M_T * ‖q - p₀‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm ((u - a) - L0 (q - p₀)) z.1
      rw [norm_eq_one_of_boundaryS1 z, mul_one] at h1
      exact (le_abs_self _).trans (h1.trans hRem)
    have hsp : inner ℝ (u - a) z.1 = inner ℝ (L0 (q - p₀)) z.1 + inner ℝ ((u - a) - L0 (q - p₀)) z.1 := by
      rw [← inner_add_left]; congr 1; abel
    linarith only [hsp, hLin_hi, hRem_inn]
  have h10 : 10 * Est.M_T * ‖q - p₀‖ < θ_sec * Est.c_A := by
    have h' := (lt_div_iff₀ (show 0 < 10 * Est.M_T by positivity)).mp hq_θ
    nlinarith only [h']
  nlinarith only [hCone, hu_lo, hInn_hi, h10, hq_pos, hθ0]

/-- Compact thickening margin `e_far > 0` separating `Box4 ∩ {2 ≤ α ≤ α_seam - η₀}` from
`F '' childBAnnProdBox a d_box (1 + d_box)`. -/
theorem childBWire_farBox4_clear_seamBox
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {U : Set Euc4} {a : Euc 2} {d_box η₀ : ℝ}
    (hUcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U)
    (hdbox : 0 < d_box)
    (hBoxSub : childBAnnProdBox a d_box (1 + d_box) ⊆ U)
    (hη0 : 0 < η₀) (hη_ang : η₀ < s31cMerTubeSeamAlpha - 2)
    (hBoxClearFar : Disjoint ((S1.B.base k).F (S1.ρ k) '' childBAnnProdBox a d_box (1 + d_box))
      ((S1.t k).torusMap j '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1)) :
    ∃ e_far : ℝ, 0 < e_far ∧
      ∀ {e_seam : ℝ}, 0 < e_seam → e_seam < e_far →
        Disjoint ((S1.B.base k).F (S1.ρ k) '' childBAnnProdBox a d_box (1 + d_box))
          ((S1.t k).torusMap j '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 1 (1 + 2 * e_seam)) := by
  have hBox_cpt : IsCompact (childBAnnProdBox a d_box (1 + d_box)) :=
    ((isCompact_closedBall a d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box))).image
      euc2ProdToEuc4CLM.continuous
  have hImg_cl : IsClosed ((S1.B.base k).F (S1.ρ k) '' childBAnnProdBox a d_box (1 + d_box)) :=
    (hBox_cpt.image_of_continuousOn (hUcd.continuousOn.mono hBoxSub)).isClosed
  let U_far : Set Euc4 := (S1.t k).torusOpenDom j ∩
    (S1.t k).torusMap j ⁻¹' ((S1.B.base k).F (S1.ρ k) '' childBAnnProdBox a d_box (1 + d_box))ᶜ
  have hUfar_open : IsOpen U_far :=
    ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hImg_cl.isOpen_compl
  have hFoot_sub : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1 ⊆ U_far := fun z hz =>
    ⟨(S1.t k).htor_dom j
      ((childBWire_torusBox_subset_lowDescentFoot (by linarith only [hη_ang]) (by linarith only [hη0])) hz).1,
     fun h => Set.disjoint_left.mp hBoxClearFar h ⟨z, hz, rfl⟩⟩
  obtain ⟨e1, he1, hThick⟩ :=
    (cdx25B2_torusBox4D_compact 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1).exists_thickening_subset_open
      hUfar_open hFoot_sub
  refine ⟨e1 / 4, by linarith only [he1], fun {e_seam} he0 he_lt => ?_⟩
  rw [Set.disjoint_left]
  rintro _ hB ⟨z, hz, hEq⟩
  obtain ⟨α, ψ, v, h2, hα, hψ, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  obtain ⟨v₀, hv₀_le, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he0.le hv2
  have hmem := hThick (Metric.mem_thickening_iff.mpr
    ⟨torusThickMap Θ.1 Φ.1 v₀,
      cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v₀, h2, hα, hψ, norm_nonneg v₀, hv₀_le, rfl⟩,
      hDist.trans_lt (by linarith only [he_lt])⟩)
  exact hmem.2 (hEq ▸ hB)

end ForwardConeExclusion

/-! ## Section 2: Manifold Lift of Torus Middle Connector (`04T` → `T_tor`) -/

section TorusConnectorLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Post-composes `04T`'s Euclidean connector `T_euc` with `cdxUltra25_radialTaperTwist` and lifts
via `(S1.t t.1).torusMap t.2.1` into `T_tor : Cdx25B2RegularAnnulus M`, establishing exact seam
endpoints, `Room t` containment, all obstacle clearances, `A_base` clearance, and `E_thinned`
open-annulus separation. -/
theorem childBWire_lift_torusConnector_4D
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (hCor : Cdx25B2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1)
    (A_base E_thinned : Cdx25B2RegularAnnulus M)
    {Wtr : Set Euc4} {Ttr : Euc4 → Euc4} {U : Set Euc4}
    (hCompat : ∀ p ∈ Wtr, Ttr p ∈ U ∧
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1) (Ttr p) =
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false p))
    {d σ e_seam L_push α_exit r_end δ_w : ℝ}
    (T_euc : Cdx25B2RegularAnnulus Euc4)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam)
    (he_μ : 4 * e_seam < D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 8)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδw0 : 0 < δ_w)
    (hSeamWtr : ∀ q : attachingRegion,
      euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] +
        δ_w • childBWireSeamFrameCLM (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 q.1.2.1,
        r_end • q.1.1.1) ∈ Wtr)
    (hTeuc_in : ∀ q : attachingRegion,
      T_euc.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] +
            δ_w • childBWireSeamFrameCLM (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 q.1.2.1,
           r_end • q.1.1.1)))
    (hTeuc_out : ∀ q : attachingRegion,
      T_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s2bShellPinched false
          (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.s_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_t1 ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hTeuc_ann : ∀ z ∈ T_euc.F '' cdx25B_annulus,
      z ∈ cdxUltra25_radialDescentBand
        (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1 / 64)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4)
        (1 + D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩ - D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩) ∨
      z ∈ cdx25B2_torusBox4D
        (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1 / 2)
        (1 / 2) (1 / 8)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 8)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        δ_w (1 + e_seam / 2) r_end)
    (hTeuc_open : ∀ z ∈ T_euc.F '' cdx25B_openAnnulus,
      (z ∈ cdxUltra25_radialDescentBand
        (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1 / 64)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4)
        (1 + D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩ - D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩) ∧
        ‖torusThickInvV z‖ < 1 + D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩ -
          (1 + d) * D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩) ∨
      z ∈ cdx25B2_torusBox4D
        (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1 / 2)
        (1 / 2) (1 / 8)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 8)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2)
        (1 + D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1) / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        δ_w (1 + e_seam / 2) r_end ∨
      ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ 1 + (5 / 4 : ℝ) * d ∧
        z = s2bShellPinched false
          (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.s_star ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.W.old.ε_t1 ⟨x, (D.B.branch x).puncEquiv j⟩)
          (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
          (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
            (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0)))
    (hE_in : ∀ q : attachingRegion, E_thinned.F (handleToEuc4 q.1) =
      cdxUltra25_widePlanTEnd D.W.old ⟨x, (D.B.branch x).puncEquiv j⟩
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hE_sub : E_thinned.F '' cdx25B_annulus ⊆
      (cdxUltra25_widePlanTEnd D.W.old ⟨x, (D.B.branch x).puncEquiv j⟩
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 ∘
        cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus)
    (hE_open : Disjoint (E_thinned.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x))
    (hBox4_dom : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        δ_w (1 + e_seam / 2) r_end ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hModV : (cdxUltra25_widePinchedA
        (D.W.old.τ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.φ_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.s_star ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_s ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t0 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.W.old.ε_t1 ⟨x, (D.B.branch x).puncEquiv j⟩)
        (D.GN.glued ⟨x, (D.B.branch x).puncEquiv j⟩).sgnV1 ∘
        cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hBox4_rm : (S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end ⊆
      Room (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))
    (hBox4_car : Disjoint
      ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end)
      (cdxUltra25_directChildCarrierObs D.B x))
    (hBox4_exact : Disjoint
      ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hBox4_sph : Disjoint
      ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end)
      (Set.range Sph.D_sph.disc.framing))
    (hBox4_A : Disjoint
      ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end)
      (A_base.F '' cdx25B_annulus))
    (hSph_cor : Disjoint (Set.range Sph.D_sph.disc.framing)
      (cdxUltra25_selectedDescentReserve D.W ⟨x, (D.B.branch x).puncEquiv j⟩
          (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1) ∪
       cdx25B2_horizReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)) ∪
       cdx25B2_farReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1))))
    (hA_cor : Disjoint (A_base.F '' cdx25B_annulus)
      (cdxUltra25_selectedDescentReserve D.W ⟨x, (D.B.branch x).puncEquiv j⟩
          (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1) ∪
       cdx25B2_horizReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (sub25ChildAGlue_tauMin Sel (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)) ∪
       cdx25B2_farReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)
          (D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1)))) :
    let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let τm := sub25ChildAGlue_tauMin Sel y
    let μ := D.W.old.ε_min_tor t
    let Z_cor := cdxUltra25_selectedDescentReserve D.W p τm ∪ cdx25B2_horizReserve S1 t τm μ ∪
      cdx25B2_farReserve S1 t μ
    let Box4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
      δ_w (1 + e_seam / 2) r_end
    ∃ T_tor : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
        (S1.B.base t.1).F (S1.ρ t.1) (Ttr (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] +
            δ_w • childBWireSeamFrameCLM (D.GN.glued p).sgnV1 q.1.2.1, r_end • q.1.1.1)))) ∧
      (∀ q : attachingRegion, T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E_thinned.F (handleToEuc4 q.1)) ∧
      T_tor.F '' cdx25B_annulus ⊆ Z_cor ∪ (S1.t t.1).torusMap t.2.1 '' Box4 ∧
      T_tor.F '' cdx25B_annulus ⊆ Room t ∧
      Disjoint (T_tor.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
      Disjoint (T_tor.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (T_tor.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint (A_base.F '' cdx25B_annulus) (T_tor.F '' cdx25B_annulus) ∧
      Disjoint (T_tor.F '' cdx25B_openAnnulus) (E_thinned.F '' cdx25B_annulus) := by
  intro p y t τm μ Z_cor Box4
  let sgn := (D.GN.glued p).sgnV1
  let τ := D.W.old.τ_star p
  let φ := D.W.old.φ_star p
  let s := D.W.old.s_star p
  let ε_s := D.W.old.ε_s p
  let ε_t0 := D.W.old.ε_t0 p
  let ε_t1 := D.W.old.ε_t1 p
  have hp := D.W.old.hp_params p
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le : μ ≤ ε_s - ε_t0 := D.W.old.hεmin_le p
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le, hp.hεt0_pos])
  obtain ⟨_, _, _, hRP⟩ := hCor
  obtain ⟨hτm0, hτm64, _, _, _, _, _, hLv_rm, hLh_rm, hLf_rm,
    hLv_Vinj, hLh_Vinj, hLf_Vinj, hLh_body, hLf_body, hLv_sub_body,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, _, _, _, _⟩ := hRP p
  let Φ : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hlo0 : (0 : ℝ) ≤ 1 + μ / 4 := by linarith only [hμ0]
  have hlo_lt : 1 + μ / 4 < 1 + μ / 2 := by linarith only [hμ0]
  have hBox_norm : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi < 2 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ ≤ r_hi := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hr2 hz
    obtain ⟨α, ψ, v, _, _, _, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hv_i (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv2.trans_lt hr2)
    have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_i 0) (hv_i 1)
    exact ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hv2⟩
  have hBand_dom : ∀ z ∈ cdxUltra25_radialDescentBand τ φ (τm / 64) (1 + μ / 4) (1 + ε_s - ε_t0),
      z ∈ torusThickOpenDom := by
    rintro z ⟨α, ψ, v, _, _, _, hvb, rfl⟩
    have hv_lt2 : ‖v‖ < 2 := hvb.trans_lt (by linarith [hp.hεs_le, hp.hεt0_pos])
    have hv_i (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv_lt2
    exact (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_i 0) (hv_i 1)).2.2.2
  have hΦ_id_box : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi ≤ 1 + μ / 4 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ Φ z = z := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hr_le hz
    obtain ⟨hdom, hn⟩ := hBox_norm (hr_le.trans_lt (by linarith only [hμ16])) hz
    exact ⟨hdom, cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlo_lt (hn.trans hr_le)⟩
  -- Every point `z ∈ T_euc.F '' cdx25B_annulus` lies in `torusThickOpenDom` and `Φ z ∈ D.V.V_inj t`:
  have hTeuc_dom : ∀ w ∈ cdx25B_annulus,
      T_euc.F w ∈ torusThickOpenDom ∧ Φ (T_euc.F w) ∈ D.V.V_inj t := fun w hw => by
    rcases hTeuc_ann _ ⟨w, hw, rfl⟩ with h1 | h2 | h3 | h4
    · exact ⟨hBand_dom _ h1, hLv_Vinj ⟨_, h1, rfl⟩⟩
    · obtain ⟨hdom, hid⟩ := hΦ_id_box le_rfl h2
      exact ⟨hdom, by rw [hid]; exact hLh_Vinj h2⟩
    · obtain ⟨hdom, hid⟩ := hΦ_id_box le_rfl h3
      have h3' : T_euc.F w ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := by
        obtain ⟨α, ψ, v, ha1, ha2, hψ, hv1, hv2, heq⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
        exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hψ, by linarith only [hv1, he0], hv2, heq⟩
      exact ⟨hdom, by rw [hid]; exact hLf_Vinj h3'⟩
    · obtain ⟨hdom, hid⟩ := hΦ_id_box (by linarith only [hr_hi, he_μ]) h4
      exact ⟨hdom, by rw [hid]; exact hBox4_dom h4⟩
  let U_T : Set Euc4 := T_euc.U ∩ T_euc.F ⁻¹' (torusThickOpenDom ∩ Φ ⁻¹' D.V.V_inj t)
  have hUT_open : IsOpen U_T := by
    have hΦ_pre : IsOpen (torusThickOpenDom ∩ Φ ⁻¹' D.V.V_inj t) :=
      (cdxUltra25_radialTaperTwist_smooth _ _ _).continuousOn.isOpen_inter_preimage
        isOpen_torusThickOpenDom (D.V.hVinj_open t)
    exact (contMDiffOn_iff_contDiffOn.mp T_euc.hcd).continuousOn.isOpen_inter_preimage T_euc.hU hΦ_pre
  have hUT_sub : cdx25B_annulus ⊆ U_T := fun w hw => ⟨T_euc.hSub hw, (hTeuc_dom w hw).1, (hTeuc_dom w hw).2⟩
  have hΦT_cd : ContDiffOn ℝ ∞ (Φ ∘ T_euc.F) U_T :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).comp
      ((contMDiffOn_iff_contDiffOn.mp T_euc.hcd).mono inter_subset_left) fun _ hw => hw.2.1
  have hΦT_bij : ∀ w ∈ U_T, Function.Bijective (fderiv ℝ (Φ ∘ T_euc.F) w) := fun w hw => by
    have h1 := ((cdxUltra25_radialTaperTwist_smooth _ _ _).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hw.2.1)).differentiableAt (by simp)
    have h2 := ((contMDiffOn_iff_contDiffOn.mp T_euc.hcd).contDiffAt (T_euc.hU.mem_nhds hw.1)).differentiableAt (by simp)
    rw [fderiv_comp w h1 h2]
    have hTe_bij : Function.Bijective (fderiv ℝ T_euc.F w) := by simpa using T_euc.hbij w hw.1
    exact (cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hw.2.1).comp hTe_bij
  let T_tor : Cdx25B2RegularAnnulus M := {
    U := U_T
    F := (S1.t t.1).torusMap t.2.1 ∘ Φ ∘ T_euc.F
    hU := hUT_open
    hSub := hUT_sub
    hcd := ((S1.t t.1).htor_cd t.2.1).comp hΦT_cd.contMDiffOn fun _ hw => D.V.hVinj_dom t hw.2.2
    hbij := fun w hw => by
      have h1 : DifferentiableAt ℝ (chartAt Euc4 ((S1.t t.1).torusMap t.2.1 (Φ (T_euc.F w))) ∘
          (S1.t t.1).torusMap t.2.1) (Φ (T_euc.F w)) := by
        have hmd := (((S1.t t.1).htor_cd t.2.1).contMDiffAt
          (((S1.t t.1).htor_open t.2.1).mem_nhds (D.V.hVinj_dom t hw.2.2))).mdifferentiableAt (by simp)
        simpa [mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id] using hmd.2.differentiableAt
      have h2 := (hΦT_cd.contDiffAt (hUT_open.mem_nhds hw)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 _ ∘ (S1.t t.1).torusMap t.2.1) ∘ (Φ ∘ T_euc.F)) w)
      rw [fderiv_comp w h1 h2]
      exact ((S1.t t.1).htor_bij t.2.1 (Φ (T_euc.F w)) (D.V.hVinj_dom t hw.2.2)).comp (hΦT_bij w hw)
    hinj := fun w₁ hw₁ w₂ hw₂ hEq => by
      have hΦeq := D.V.hVinj_inj t (hTeuc_dom w₁ hw₁).2 (hTeuc_dom w₂ hw₂).2 hEq
      have hTeq := (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective hΦeq
      exact T_euc.hinj hw₁ hw₂ hTeq }
  -- 1. Inner boundary (`‖u‖ = 1`): `r_end ≤ 1 + μ/4`, so `Φ = id`!
  have hT_in : ∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
      (S1.B.base t.1).F (S1.ρ t.1) (Ttr (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_w • childBWireSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1))) := fun q => by
    change (S1.t t.1).torusMap t.2.1 (Φ (T_euc.F (handleToEuc4 q.1))) = _
    rw [hTeuc_in q, (hCompat _ (hSeamWtr q)).2]
    congr 1
    apply cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlo_lt
    have hv_n : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [hr_lo, he0] : (0 : ℝ) ≤ r_end),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hv_lt2 : ‖r_end • q.1.1.1‖ < 2 := by rw [hv_n]; linarith only [hr_hi, he_μ, hμ16]
    have hv_i (i : Fin 2) : |(r_end • q.1.1.1) i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt hv_lt2
    rw [s31cMerTubeChart4D_apply]
    have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_i 0) (hv_i 1)
    rw [hI.2.2.1, hv_n]; linarith only [hr_hi, he_μ]
  -- 2. Outer boundary (`‖u‖ = 3/2`): `‖torusThickInvV‖ ≥ 1 + ε_s - (1 + d)*ε_t0 ≥ 1 + μ/2`, so `Φ = wideAngularTwist`!
  have hPinch_rad_ge : ∀ {w_raw : Euc4}, w_raw ∈ swarmParTorusOpenDom → ‖torusThickInvV w_raw‖ ≤ 1 + d →
      1 + ε_s - (1 + d) * ε_t0 ≤ ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w_raw)‖ := by
    intro w_raw hw_dom hw_le
    have hpin := s2bPinchTorus_mapsTo_openDom hw_dom
    have hV_pin : torusThickInvV (s2bPinchTorus w_raw) = torusThickInvV w_raw := by
      obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hw_dom.1
      have hv0 : |(torusThickInvV w_raw) 0| < 2 := hw_dom.2.1.trans (by norm_num)
      have hv1 : |(torusThickInvV w_raw) 1| < 2 := hw_dom.2.2.trans (by norm_num)
      conv_lhs => rw [← torusThickMap_torusThickInv hw_dom.1, s2bPinchTorus_on_thick hv1]
      exact (torusThickInv_leftInverse_open hθ1
        (by rw [norm_s2bPinch2D, hφ1]) hv0 hv1).2.2.1
    have hmid := (s2bShellMid_mem_and_leftInv false hp sgn hpin).2.1
    change 1 + ε_s - (1 + d) * ε_t0 ≤ ‖torusThickInvV (s2bShellMid false τ φ s ε_s ε_t0 ε_t1 sgn (s2bPinchTorus w_raw))‖
    rw [hmid, hV_pin]
    have h0_eq : (tgReflY2D (!sgn) (torusThickInvV w_raw)) 0 = (torusThickInvV w_raw) 0 := by
      cases sgn <;> simp [tgReflY2D]
    rw [h0_eq]
    have h0_le : |(torusThickInvV w_raw) 0| ≤ 1 + d :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV w_raw) (0 : Fin 2)).trans hw_le
    nlinarith only [(abs_le.mp h0_le).2, hp.hεt0_pos]
  have hHi_le_top : 1 + μ / 2 ≤ 1 + ε_s - (1 + d) * ε_t0 := by
    have hε0 : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
    nlinarith only [hμ_le, hε0, hp.hεt0_pos, hp.hεs0, hd0, hd16]
  have hT_out : ∀ q : attachingRegion,
      T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E_thinned.F (handleToEuc4 q.1) := fun q => by
    change (S1.t t.1).torusMap t.2.1 (Φ (T_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hTeuc_out q, hE_in q]
    let w_raw := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
      q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)
    have hvn : ‖(1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0‖ = 1 + d := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [hd0]), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hvi (i : Fin 2) : |((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0) i| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt (by rw [hvn]; linarith only [hd16])
    have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2) ((hvi 0).trans (by norm_num)) ((hvi 1).trans (by norm_num))
    have hw_dom : w_raw ∈ swarmParTorusOpenDom := ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hvi 0, by rw [hI.2.2.1]; exact hvi 1⟩
    have hw_le : ‖torusThickInvV w_raw‖ ≤ 1 + d := by rw [hI.2.2.1, hvn]
    have hΦ_eq : Φ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w_raw) =
        cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn w_raw :=
      cdxUltra25_radialTaperTwist_eq_wide _ hlo0 hlo_lt (hHi_le_top.trans (hPinch_rad_ge hw_dom hw_le))
    change (S1.t t.1).torusMap t.2.1 (Φ (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn w_raw)) =
      (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn w_raw)
    rw [hΦ_eq]
  -- 3. Containment in `Z_cor ∪ torusMap '' Box4` and `Room t`:
  have hT_sub_corBox : T_tor.F '' cdx25B_annulus ⊆ Z_cor ∪ (S1.t t.1).torusMap t.2.1 '' Box4 := by
    rintro _ ⟨w, hw, rfl⟩
    change (S1.t t.1).torusMap t.2.1 (Φ (T_euc.F w)) ∈ _
    rcases hTeuc_ann _ ⟨w, hw, rfl⟩ with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨_, h1, rfl⟩, rfl⟩))
    · rw [(hΦ_id_box le_rfl h2).2]; exact Or.inl (Or.inl (Or.inr ⟨_, h2, rfl⟩))
    · rw [(hΦ_id_box le_rfl h3).2]
      obtain ⟨α, ψ, v, ha1, ha2, hψ, hv1, hv2, heq⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
      exact Or.inl (Or.inr ⟨_, cdx25B2_torusBox4D_mem_iff.mpr
        ⟨α, ψ, v, ha1, ha2, hψ, by linarith only [hv1, he0], hv2, heq⟩, rfl⟩)
    · rw [(hΦ_id_box (by linarith only [hr_hi, he_μ]) h4).2]; exact Or.inr ⟨_, h4, rfl⟩
  have hT_rm : T_tor.F '' cdx25B_annulus ⊆ Room t :=
    hT_sub_corBox.trans (union_subset (union_subset (union_subset hLv_rm hLh_rm) hLf_rm) hBox4_rm)
  -- 4. Obstacle clearances (`cdxUltra25_directChildCarrierObs`, `Kobs ∪ Zexact`, `Sph`, `A_base`):
  have hFar_gt1_sub : cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ⊆
      cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := fun _ hz => by
    obtain ⟨α, ψ, v, ha1, ha2, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hψ, by linarith only [hv1, he0], hv2, rfl⟩
  have hFar_gt1_st : Disjoint
      ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4))
      (⋃ l, (S1.T l).stage.toThickened.thickening) :=
    cdx25B2_torusBox_gt1_clear_stage1 D.V t (by linarith only [he0]) (by linarith only [hμ16])
      (hFar_gt1_sub.trans hLf_Vinj) (hLf_fix.mono_left (Set.image_mono hFar_gt1_sub))
  have hLh_all := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t hLh_body hLh_st hLh_fix
  have hLf_all := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t
    (hLf_body.mono_left (Set.image_mono hFar_gt1_sub)) hFar_gt1_st (hLf_fix.mono_left (Set.image_mono hFar_gt1_sub))
  have hT_exact : Disjoint (T_tor.F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    have hLv_ex : Disjoint (cdxUltra25_selectedDescentReserve D.W p τm)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
      have hNo := hLv_fix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      exact Disjoint.union_right (hNo.mono_right fun _ h => Or.inl (Or.inl h))
        (disjoint_iUnion_right.mpr fun m => hLv_fix.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩)))
    have hLf_ex : Disjoint (cdx25B2_farReserve S1 t μ)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
      have hNo := hLf_fix.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      exact Disjoint.union_right (hNo.mono_right fun _ h => Or.inl (Or.inl h))
        (disjoint_iUnion_right.mpr fun m => hLf_fix.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩)))
    exact ((hLv_ex.union_left hLh_all.2).union_left hLf_ex).union_left hBox4_exact |>.mono_left hT_sub_corBox
  have hT_car : Disjoint (T_tor.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hbad
    by_cases hbdry : ‖(euc4ToEuc2Prod w).1‖ = 3 / 2
    · -- Outer boundary `‖u‖ = 3/2` equals `E_thinned` at `‖u‖ = 1` (which lies in `cdx25B_openAnnulus`)!
      let u1 : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod w).1
      have hu1 : ‖u1‖ = 1 := by
        dsimp only [u1]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hbdry]; norm_num
      let q : attachingRegion := ⟨(⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw.2.2⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hw_eq : w = euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
        change w = euc2ProdToEuc4 ((3 / 2 : ℝ) • ((2 / 3 : ℝ) • (euc4ToEuc2Prod w).1), (euc4ToEuc2Prod w).2)
        rw [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hw_eq, hT_out q] at hbad
      have hq_open : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
        refine ⟨?_, ?_, mem_closedBall_zero_iff.mp q.1.2.2⟩ <;>
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1] <;> norm_num
      exact Set.disjoint_left.mp hE_open ⟨_, hq_open, rfl⟩ hbad
    · have hw_open : w ∈ cdx25B_openAnnulus := ⟨hw.1, lt_of_le_of_ne hw.2.1 hbdry, hw.2.2⟩
      change (S1.t t.1).torusMap t.2.1 (Φ (T_euc.F w)) ∈ _ at hbad
      rcases hTeuc_open _ ⟨w, hw_open, rfl⟩ with ⟨h1, hlt1⟩ | h2 | h3 | h4 | ⟨u, w', R, hu1, hw'1, hRd, hRbot, hEq5⟩
      · have hBand' : T_euc.F w ∈ cdxUltra25_radialDescentBand τ φ (τm / 64) (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0) := by
          obtain ⟨α, ψ, v, ha, hψ, hva, hvb, rfl⟩ := h1
          have hv_i (i : Fin 2) : |v i| < 2 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hvb.trans_lt (by linarith [hp.hεs_le, hp.hεt0_pos]))
          have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_i 0) (hv_i 1)
          rw [hI.2.2.1] at hlt1
          exact ⟨α, ψ, v, ha, hψ, hva, hlt1.le, rfl⟩
        have hBody' := hLv_sub_body (1 + ε_s - (1 + d) * ε_t0) (by linarith only [hHi_le_top, hμ0])
          (by nlinarith only [hp.hεt0_pos, hd0])
        have hLv_sub : (S1.t t.1).torusMap t.2.1 '' (Φ '' cdxUltra25_radialDescentBand τ φ (τm / 64)
            (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)) ⊆ cdxUltra25_selectedDescentReserve D.W p τm := by
          rintro _ ⟨_, ⟨z', ⟨α, ψ, v, ha, hψ, hva, hvb, rfl⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨_, ⟨α, ψ, v, ha, hψ, hva, hvb.trans (by nlinarith only [hp.hεt0_pos, hd0]), rfl⟩, rfl⟩, rfl⟩
        have hAll := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t hBody'
          (hLv_st.mono_left hLv_sub) (hLv_fix.mono_left hLv_sub)
        exact Set.disjoint_left.mp (hAll.1 x) ⟨_, ⟨_, hBand', rfl⟩, rfl⟩ hbad
      · rw [(hΦ_id_box le_rfl h2).2] at hbad
        exact Set.disjoint_left.mp (hLh_all.1 x) ⟨_, h2, rfl⟩ hbad
      · rw [(hΦ_id_box le_rfl h3).2] at hbad
        exact Set.disjoint_left.mp (hLf_all.1 x) ⟨_, h3, rfl⟩ hbad
      · rw [(hΦ_id_box (by linarith only [hr_hi, he_μ]) h4).2] at hbad
        exact Set.disjoint_left.mp hBox4_car ⟨_, h4, rfl⟩ hbad
      · -- Case 5: `T_euc.F w = s2bShellPinched ...` at `R > 1 + d`, so `‖v‖ ≤ 1 + ε_s - (1 + d/2)*ε_t0 < 1 + ε_s - ε_t0`!
        have hw'1_1 : |w' 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w' (1 : Fin 2)).trans hw'1
        have hcos_lo : 1 - d / 16 < Real.cos ((σ / 8) * w' 1) := by
          have h1 := childBWire_one_sub_cos_le ((σ / 8) * w' 1)
          have hsq : ((σ / 8) * w' 1) ^ 2 ≤ (σ / 8) ^ 2 := by
            have hle : |w' 1| ^ 2 ≤ 1 := by nlinarith only [abs_nonneg (w' 1), hw'1_1]
            rw [sq_abs] at hle; nlinarith only [hle, sq_nonneg (σ / 8)]
          linarith only [h1, hsq, hCos]
        have hRcos : 1 + d / 2 ≤ R * Real.cos ((σ / 8) * w' 1) := by
          have hRpos : 0 < R := by linarith only [hRd, hd0]
          have h1 : (1 + d) * (1 - d / 16) < R * Real.cos ((σ / 8) * w' 1) := by
            calc (1 + d) * (1 - d / 16) < R * (1 - d / 16) := by nlinarith only [hRd, hd0, hd16]
              _ < R * Real.cos ((σ / 8) * w' 1) := mul_lt_mul_of_pos_left hcos_lo hRpos
          nlinarith only [h1, hd0, hd16]
        have hnorm_le : ‖torusThickInvV (T_euc.F w)‖ ≤ 1 + ε_s - (1 + d / 2) * ε_t0 := by
          rw [hEq5]
          let w_raw := torusThickMap (rotAngle2D ((σ / 8) * w' 0) torusAntiE0) u
            (R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0)
          have hvn : ‖R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0‖ = R := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hRd, hd0]), norm_rotAngle2D, norm_torusAntiE0, mul_one]
          have hvi (i : Fin 2) : |(R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0) i| < 5 / 4 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt (by rw [hvn]; linarith only [hRbot, hd16])
          have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            hu1 ((hvi 0).trans (by norm_num)) ((hvi 1).trans (by norm_num))
          have hw_dom : w_raw ∈ swarmParTorusOpenDom := ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hvi 0, by rw [hI.2.2.1]; exact hvi 1⟩
          have hpin := s2bPinchTorus_mapsTo_openDom hw_dom
          have hV_pin : torusThickInvV (s2bPinchTorus w_raw) = torusThickInvV w_raw := by
            obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hw_dom.1
            conv_lhs => rw [← torusThickMap_torusThickInv hw_dom.1, s2bPinchTorus_on_thick (hw_dom.2.2.trans (by norm_num))]
            exact (torusThickInv_leftInverse_open hθ1 (by rw [norm_s2bPinch2D, hφ1])
              (hw_dom.2.1.trans (by norm_num)) (hw_dom.2.2.trans (by norm_num))).2.2.1
          have hmid := (s2bShellMid_mem_and_leftInv false hp sgn hpin).2.1
          change ‖torusThickInvV (s2bShellMid false τ φ s ε_s ε_t0 ε_t1 sgn (s2bPinchTorus w_raw))‖ ≤ _
          have h0_eq : (tgReflY2D (!sgn) (R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0)) 0 =
              -R * Real.cos ((σ / 8) * w' 1) := by
            have hc : (tgReflY2D (!sgn) (R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0)) 0 =
                (R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0) 0 := by cases sgn <;> simp [tgReflY2D]
            rw [hc, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0]
            simp only [Matrix.cons_val_zero]; ring
          rw [hmid, hV_pin, hI.2.2.1, h0_eq]
          nlinarith only [hRcos, hp.hεt0_pos]
        -- Also `T_euc.F w ∈ cdxUltra25_radialDescentBand τ φ (τm / 64) (1 + μ / 4) (1 + ε_s - ε_t0)` from `hTeuc_ann`:
        have hInBand : T_euc.F w ∈ cdxUltra25_radialDescentBand τ φ (τm / 64) (1 + μ / 4) (1 + ε_s - (1 + d / 2) * ε_t0) := by
          have h4 := hTeuc_ann _ ⟨w, hw, rfl⟩
          rcases h4 with h1 | h2 | h3 | h4
          · obtain ⟨α, ψ, v, ha, hψ, hva, hvb, heq⟩ := h1
            have hv_i (i : Fin 2) : |v i| < 2 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hvb.trans_lt (by linarith [hp.hεs_le, hp.hεt0_pos]))
            have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
              (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_i 0) (hv_i 1)
            rw [heq, hI.2.2.1] at hnorm_le
            exact ⟨α, ψ, v, ha, hψ, hva, hnorm_le, heq⟩
          · exfalso; rw [(hΦ_id_box le_rfl h2).2] at hbad; exact Set.disjoint_left.mp (hLh_all.1 x) ⟨_, h2, rfl⟩ hbad
          · exfalso; rw [(hΦ_id_box le_rfl h3).2] at hbad; exact Set.disjoint_left.mp (hLf_all.1 x) ⟨_, h3, rfl⟩ hbad
          · exfalso; rw [(hΦ_id_box (by linarith only [hr_hi, he_μ]) h4).2] at hbad; exact Set.disjoint_left.mp hBox4_car ⟨_, h4, rfl⟩ hbad
        have hBody' := hLv_sub_body (1 + ε_s - (1 + d / 2) * ε_t0)
          (by nlinarith only [hHi_le_top, hμ0, hd0, hp.hεt0_pos]) (by nlinarith only [hp.hεt0_pos, hd0])
        have hLv_sub : (S1.t t.1).torusMap t.2.1 '' (Φ '' cdxUltra25_radialDescentBand τ φ (τm / 64)
            (1 + μ / 4) (1 + ε_s - (1 + d / 2) * ε_t0)) ⊆ cdxUltra25_selectedDescentReserve D.W p τm := by
          rintro _ ⟨_, ⟨z', ⟨α, ψ, v, ha, hψ, hva, hvb, rfl⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨_, ⟨α, ψ, v, ha, hψ, hva, hvb.trans (by nlinarith only [hp.hεt0_pos, hd0]), rfl⟩, rfl⟩, rfl⟩
        have hAll := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t hBody'
          (hLv_st.mono_left hLv_sub) (hLv_fix.mono_left hLv_sub)
        exact Set.disjoint_left.mp (hAll.1 x) ⟨_, ⟨_, hInBand, rfl⟩, rfl⟩ hbad
  have hT_sph : Disjoint (T_tor.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) :=
    (hSph_cor.symm.union_left hBox4_sph).mono_left hT_sub_corBox
  have hA_T : Disjoint (A_base.F '' cdx25B_annulus) (T_tor.F '' cdx25B_annulus) :=
    (hA_cor.union_right hBox4_A.symm).mono_right hT_sub_corBox
  -- 5. `Disjoint (T_tor.F '' cdx25B_openAnnulus) (E_thinned.F '' cdx25B_annulus)`:
  have hT_sep_E : Disjoint (T_tor.F '' cdx25B_openAnnulus) (E_thinned.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ hE_mem
    obtain ⟨w₂, hw₂, hEqE⟩ := hE_sub hE_mem
    have hw₁_ann : w₁ ∈ cdx25B_annulus := ⟨hw₁.1, hw₁.2.1.le, hw₁.2.2⟩
    have hLreg := cdxUltra25_meridianExitAnnulus_regular hd0 hd16
    have hw2_dom : cdxUltra25_meridianExitAnnulusModel d w₂ ∈ swarmParTorusOpenDom :=
      hLreg.2.2.2.1 (cdxUltra25_annulus_sub_exitDom hw₂)
    have hw2_norm : ‖torusThickInvV (cdxUltra25_meridianExitAnnulusModel d w₂)‖ ≤ 1 + d := by
      rw [hLreg.2.2.2.2 w₂ (cdxUltra25_annulus_sub_exitDom hw₂)]
      nlinarith only [hw₂.1, hd0]
    have hE_Vinj : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d w₂) ∈
        D.V.V_inj t :=
      hModV ⟨w₂, hw₂, rfl⟩
    have hΦeq : Φ (T_euc.F w₁) =
        cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d w₂) :=
      D.V.hVinj_inj t (hTeuc_dom w₁ hw₁_ann).2 hE_Vinj hEqE.symm
    have hE_rad : 1 + ε_s - (1 + d) * ε_t0 ≤
        ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d w₂))‖ :=
      hPinch_rad_ge hw2_dom hw2_norm
    rw [← cdxUltra25_radialTaperTwist_eq_wide (Real.pi / 2 + 1 / 8) hlo0 hlo_lt (hHi_le_top.trans hE_rad)] at hΦeq
    have hEqP : T_euc.F w₁ = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d w₂) :=
      (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective hΦeq
    have hlt_rad : 1 + μ / 4 < 1 + ε_s - (1 + d) * ε_t0 := by linarith only [hHi_le_top, hμ0]
    rcases hTeuc_open _ ⟨w₁, hw₁, rfl⟩ with ⟨_, hlt1⟩ | h2 | h3 | h4 | ⟨u, w', R, hu1, _, hRd, hRbot, hEq5⟩
    · rw [hEqP] at hlt1; exact not_lt_of_ge hE_rad hlt1
    · have hn := (hBox_norm (by linarith only [hμ16]) h2).2; rw [hEqP] at hn; linarith only [hn, hE_rad, hlt_rad]
    · have hn := (hBox_norm (by linarith only [hμ16]) h3).2; rw [hEqP] at hn; linarith only [hn, hE_rad, hlt_rad]
    · have hn := (hBox_norm (by linarith only [hr_hi, he_μ, hμ16]) h4).2
      rw [hEqP] at hn; linarith only [hn, hE_rad, hlt_rad, hr_hi, he_μ]
    · let w_raw := torusThickMap (rotAngle2D ((σ / 8) * w' 0) torusAntiE0) u
        (R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0)
      have hvn : ‖R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith only [hRd, hd0]), norm_rotAngle2D, norm_torusAntiE0, mul_one]
      have hvi (i : Fin 2) : |(R • rotAngle2D ((σ / 8) * w' 1) torusAntiE0) i| < 5 / 4 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt (by rw [hvn]; linarith only [hRbot, hd16])
      have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
        hu1 ((hvi 0).trans (by norm_num)) ((hvi 1).trans (by norm_num))
      have hw_dom : w_raw ∈ swarmParTorusOpenDom := ⟨hI.2.2.2, by rw [hI.2.2.1]; exact hvi 0, by rw [hI.2.2.1]; exact hvi 1⟩
      have hraw_eq := s2bShellPinched_injOn false hp sgn hw_dom hw2_dom (hEq5.symm.trans hEqP)
      have hR_eq : R = ‖torusThickInvV (cdxUltra25_meridianExitAnnulusModel d w₂)‖ := by
        rw [← hraw_eq, hI.2.2.1, hvn]
      linarith only [hR_eq, hRd, hw2_norm]
  exact ⟨T_tor, hT_in, hT_out, hT_sub_corBox, hT_rm, hT_car, hT_exact, hT_sph, hA_T, hT_sep_E⟩

end TorusConnectorLift

/-! ## Section 3: Manifold Lift of Seam Bridge (`04S2` → `C_seam`) & Separation from `T_tor` -/

section SeamBridgeLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Lifts `04S2`'s Euclidean seam bridge `C_euc` via `F = (S1.B.base t.1).F (S1.ρ t.1)` to
`C_seam : Cdx25B2RegularAnnulus M`, proving box/Room containment, forward-cone & radius bounds,
all obstacle/Stage-1 clearances, `A_base'` separation, and open-annulus disjointness from `T_tor`! -/
theorem childBWire_lift_seamBridge_4D
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (A_base' T_tor : Cdx25B2RegularAnnulus M)
    {U Wtr : Set Euc4}
    {RoomM Z_cor : Set M}
    {Ttr : Euc4 → Euc4}
    {d_box κ_min η₀ src δ_out R_out e_seam L_push α_exit r_end r_mid_1 r_mid δ_w : ℝ}
    {a_exit : Euc 2} (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (C_euc : Cdx25B2RegularAnnulus Euc4)
    (Est : Cdx25B2SeamEstimateData Ttr Wtr
      (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0])
      ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1))
    (hU : IsOpen U)
    (hUsub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1 (1 + 2 * Sph.ε_punc) ⊆ U)
    (hUcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U)
    (hUbij : ∀ p ∈ U, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) p) ∘
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) p))
    (hUinj : Set.InjOn
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U)
    (hTinj : Set.InjOn Ttr Wtr)
    (hCompat : ∀ p ∈ Wtr, Ttr p ∈ U ∧
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) (Ttr p) =
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false p))
    (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hdbox : 0 < d_box) (hκ0 : 0 < κ_min) (hη0 : 0 < η₀) (hη_δ : η₀ ≤ Est.δ₀ / 2)
    (hη_κ1 : η₀ ≤ κ_min / (16 * Est.M_T))
    (hsrc0 : 0 < src) (hsrc_box : src < d_box / 2) (hδout0 : 0 < δ_out)
    (hRout1 : 1 < R_out) (hRout_box : R_out < 1 + d_box / 2) (hRout_ε : R_out < 1 + Est.ε₀ / 2)
    (he0 : 0 < e_seam) (he_dbox : e_seam < d_box / 8) (he_δ0 : e_seam < Est.δ₀ / 4) (he_ε0 : e_seam < Est.ε₀ / 4)
    (he_MT : e_seam ≤ 1 / (1024 * Est.M_T)) (he_κ : 2 * Est.M_T * e_seam ≤ κ_min / 8)
    (hLp0 : 0 < L_push) (hLp_e : L_push ≤ e_seam / (128 * Est.M_T))
    (hα_lo : s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit)
    (hα_hi : α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hrm1_eq : r_mid_1 = r_end + e_seam) (hrm_eq : r_mid = r_end + 2 * e_seam) (hrm_lt : r_mid < R_out)
    (hδw0 : 0 < δ_w) (hδw_Lp : δ_w ≤ L_push / 8) (hδw_MT : Est.M_T * δ_w ≤ e_seam / 16)
    (hδw_cone : 2 * Est.M_T * δ_w ≤ min (κ_min * L_push / 8) (src / 8))
    (hErr_B : 2 * Est.M_T * (‖WithLp.toLp 2 ![α_exit, 0] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ +
      (r_mid - 1) ^ 2) ≤ e_seam / 16)
    (hEsq_Lp : 50 * Est.M_T * e_seam ^ 2 ≤ κ_min * L_push / 8)
    (hEsq_src : 12 * Est.M_T * e_seam ^ 2 < min (κ_min * L_push / 4) (src / 2))
    (hEsq_L2 : 25 * e_seam ^ 2 ≤ L_push / 4)
    (hL_κ : Est.M_T * ((5 / 4 : ℝ) * L_push + 5 * e_seam) * ((5 / 4 : ℝ) * L_push) ≤ κ_min * L_push / 8)
    (hFace : ∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈
      Metric.ball (((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1) +
        src • (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
          (s31cMerTubeSeamPt false)).1) (src / 4))
    (hKappa : ∀ (q v : Euc 2), q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) Est.δ₀ →
      v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) →
      (q 0 ≤ s31cMerTubeSeamAlpha →
        inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) -
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1))
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1 ≤
          κ_min * (q 0 - s31cMerTubeSeamAlpha) +
            Est.M_T * (‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) *
              ‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ +
            2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2) ∧
      (s31cMerTubeSeamAlpha ≤ q 0 →
        κ_min * (q 0 - s31cMerTubeSeamAlpha) -
          Est.M_T * (‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) *
            ‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ -
          2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤
        inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) -
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1))
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1))
    (hBoxSub : childBAnnProdBox
        ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
              (s31cMerTubeSeamPt false)).1) d_box (1 + d_box) ⊆ U)
    (hBoxRoom : (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1) d_box (1 + d_box) ⊆ RoomM)
    (hBoxClearFix : Disjoint
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1) d_box (1 + d_box))
      (cdx25B2_seamFixedObs B (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1 Sph))
    (hBoxClearCor : Disjoint
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1) d_box (1 + d_box)) Z_cor)
    (hBoxClearForTor : Disjoint
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1) d_box (1 + d_box))
      (⋃ i : {i : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).g //
        i ≠ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1},
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap i.1 '' modelPuncturedTorus4D))
    (hBoxClearFar : Disjoint
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1) d_box (1 + d_box))
      ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 1 (1 + 2 * e_seam)))
    (hConeClearOwnTor : ∀ (u v : Euc 2),
      euc2ProdToEuc4 (u, v) ∈ childBAnnProdBox
        ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
              (s31cMerTubeSeamPt false)).1) d_box (1 + d_box) →
      0 < ‖u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
              (s31cMerTubeSeamPt false)).1)‖ →
      min (3 / 5 : ℝ) (κ_min / (12 * Est.M_T)) / 2 *
          ‖u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1)‖ ≤
        inner ℝ (u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1))
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1 →
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) (euc2ProdToEuc4 (u, v)) ∉
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 '' modelPuncturedTorus4D)
    (hCeuc_in : ∀ q : attachingRegion,
      C_euc.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))
    (hCeuc_out : ∀ q : attachingRegion,
      C_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_w • L_end q.1.2.1, r_end • q.1.1.1)))
    (hCeuc_zone : ∀ z ∈ cdx25B_annulus,
      let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
      let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
      let p := euc4ToEuc2Prod (C_euc.F z)
      let Δ_A := min ((R_out - r_mid) / 3) (r_mid - r_mid_1)
      ‖p.2‖ ≤ R_out ∧
      (r_mid + Δ_A ≤ r_z → p.1 ∈ Metric.closedBall a_exit δ_out ∧ p.2 = v_z) ∧
      (r_mid ≤ r_z → r_z ≤ r_mid + Δ_A →
        (∃ c ∈ segment ℝ a_exit (euc4FstCLM (Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0], v_z)))),
          ‖p.1 - c‖ ≤ Est.M_T * δ_w) ∧ p.2 = v_z) ∧
      (r_z ≤ r_mid →
        ‖p.1 - euc4FstCLM (Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0], v_z)))‖ ≤ 2 * Est.M_T * δ_w ∧
        ‖p.2 - v_z‖ ≤ 2 * Est.M_T * (‖WithLp.toLp 2 ![α_exit, 0] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ +
          (r_mid - 1) ^ 2) + Est.M_T * δ_w) ∧
      (r_z ≤ r_end + (r_mid_1 - r_end) / 4 →
        C_euc.F z = Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_w • L_end (euc4ToEuc2Prod z).2, v_z))))
    (hA_open : A_base'.F '' cdx25B_openAnnulus ⊆
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        (U ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hA_out : ∀ q : attachingRegion,
      A_base'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
          (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)))
    (hT_in : ∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
        (Ttr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_w • L_end q.1.2.1, r_end • q.1.1.1))))
    (hT_sub : T_tor.F '' cdx25B_annulus ⊆
      Z_cor ∪ (S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) δ_w (1 + e_seam / 2) r_end) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    let F := (S1.B.base t.1).F (S1.ρ t.1)
    ∃ C_seam : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_base'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        C_seam.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_tor.F (handleToEuc4 q.1)) ∧
      C_seam.F '' cdx25B_annulus ⊆ F '' childBAnnProdBox a d_box (1 + d_box) ∧
      C_seam.F '' cdx25B_annulus ⊆ RoomM ∧
      Disjoint (A_base'.F '' cdx25B_openAnnulus) (C_seam.F '' cdx25B_annulus) ∧
      Disjoint (C_seam.F '' cdx25B_openAnnulus) (T_tor.F '' cdx25B_annulus) ∧
      Disjoint (C_seam.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (C_seam.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (C_seam.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) := by
  intro t z a F
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  let θ_0 : ℝ := min (3 / 5 : ℝ) (κ_min / (12 * Est.M_T))
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hMT0 : 0 < Est.M_T := by linarith only [hMT1]
  have hθ0_pos : 0 < θ_0 := lt_min (by norm_num) (div_pos hκ0 (by positivity))
  have hθ0_35 : θ_0 ≤ 3 / 5 := min_le_left _ _
  have hθ0_κ : θ_0 ≤ κ_min / (12 * Est.M_T) := min_le_right _ _
  have hθ0_le1 : θ_0 ≤ 1 := hθ0_35.trans (by norm_num)
  have hqex_norm : ‖q_ex - p₀‖ = α_exit - s31cMerTubeSeamAlpha := by
    have hsq : ‖q_ex - p₀‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q_ex, p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        sub_self, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    nlinarith only [hsq, norm_nonneg (q_ex - p₀), hα_lo, hLp0]
  have hL_e128 : L_push ≤ e_seam / 128 :=
    hLp_e.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by linarith only [hMT1]))
  have he_1024 : e_seam ≤ 1 / 1024 :=
    he_MT.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hMT1]))
  have hδw_e : δ_w ≤ e_seam / 16 := by nlinarith only [hδw_MT, hMT1, hδw0]
  have hqex_mem : q_ex ∈ Metric.closedBall p₀ Est.δ₀ :=
    mem_closedBall.mpr (by rw [dist_eq_norm, hqex_norm]; linarith only [hα_hi, hL_e128, he_δ0])
  have hTtr_qex_props : ∀ v : Euc 2, 1 + (3 / 2 : ℝ) * e_seam ≤ ‖v‖ → ‖v‖ ≤ 1 + 5 * e_seam →
      let w_t := euc4FstCLM (Ttr (euc2ProdToEuc4 (q_ex, v))) - a
      ‖w_t‖ ≤ 3 * Est.M_T * L_push ∧
      (κ_min / 2) * L_push ≤ inner ℝ w_t z.1 ∧
      θ_0 * ‖w_t‖ ≤ inner ℝ w_t z.1 ∧
      ‖w_t‖ ≤ d_box / 4 := by
    intro v hv1 hv2 w_t
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith only [hv2, he_ε0, Est.hε])
    have hmax_le : max 0 (‖v‖ - 1) ≤ 5 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2])
    have hTay := (Est.hTaylor q_ex hqex_mem v hv_mem).2.2.1
    have hmax_sq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 25 * e_seam ^ 2 := by
      nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
    have hw_le1 : ‖w_t‖ ≤ 3 * Est.M_T * L_push := by
      dsimp only [w_t]; rw [hqex_norm] at hTay
      have h1 : α_exit - s31cMerTubeSeamAlpha + (max 0 (‖v‖ - 1)) ^ 2 ≤ (3 / 2 : ℝ) * L_push := by
        linarith only [hα_hi, hmax_sq, hEsq_L2]
      nlinarith only [hTay, h1, hMT0]
    have hw_dbox : ‖w_t‖ ≤ d_box / 4 := by
      have h1 : 3 * Est.M_T * L_push ≤ (3 / 128 : ℝ) * e_seam := by
        have h' := (le_div_iff₀ (show 0 < 128 * Est.M_T by positivity)).mp hLp_e
        nlinarith only [h']
      linarith only [hw_le1, h1, he_dbox]
    have hInn := (hKappa q_ex v hqex_mem hv_mem).2 (by change s31cMerTubeSeamAlpha ≤ α_exit; linarith only [hα_lo, hLp0])
    have hInn_lo : (κ_min / 2) * L_push ≤ inner ℝ w_t z.1 := by
      dsimp only [w_t]; rw [hqex_norm] at hInn
      have ht1 : Est.M_T * ((α_exit - s31cMerTubeSeamAlpha) + max 0 (‖v‖ - 1)) * (α_exit - s31cMerTubeSeamAlpha) ≤
          κ_min * L_push / 8 := by
        have ha : α_exit - s31cMerTubeSeamAlpha ≤ (5 / 4 : ℝ) * L_push := by linarith only [hα_hi]
        have ha0 : 0 ≤ α_exit - s31cMerTubeSeamAlpha := by linarith only [hα_lo, hLp0]
        have hsum : (α_exit - s31cMerTubeSeamAlpha) + max 0 (‖v‖ - 1) ≤ (5 / 4 : ℝ) * L_push + 5 * e_seam := by
          linarith only [ha, hmax_le]
        have hprod := mul_le_mul hsum ha ha0 (by linarith only [hLp0, he0])
        exact (mul_le_mul_of_nonneg_left hprod hMT0.le).trans (by linarith only [hL_κ])
      have ht2 : 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤ κ_min * L_push / 8 := by
        nlinarith only [hmax_sq, hEsq_Lp, hMT0]
      have hq0 : q_ex 0 - s31cMerTubeSeamAlpha = α_exit - s31cMerTubeSeamAlpha := rfl
      rw [hq0] at hInn
      nlinarith only [hInn, hα_lo, ht1, ht2, hκ0]
    have hCone_wt : θ_0 * ‖w_t‖ ≤ inner ℝ w_t z.1 := by
      have h1 : θ_0 * (3 * Est.M_T * L_push) ≤ (κ_min / 4) * L_push := by
        have h' := (le_div_iff₀ (show 0 < 12 * Est.M_T by positivity)).mp hθ0_κ
        nlinarith only [h', hLp0]
      nlinarith only [h1, hw_le1, hInn_lo, hθ0_pos, hκ0, hLp0]
    exact ⟨hw_le1, hInn_lo, hCone_wt, hw_dbox⟩
  have hBall_props : ∀ u : Euc 2, u ∈ Metric.closedBall a_exit δ_out →
      ‖u - a‖ ≤ (5 / 4 : ℝ) * src ∧ (3 / 4 : ℝ) * src ≤ inner ℝ (u - a) z.1 ∧
      θ_0 * ‖u - a‖ ≤ inner ℝ (u - a) z.1 ∧ ‖u - a‖ ≤ (3 / 4 : ℝ) * d_box := by
    intro u hu
    let w_u : Euc 2 := δ_out⁻¹ • (u - a_exit)
    have hwu1 : ‖w_u‖ ≤ 1 := by
      dsimp only [w_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le),
        inv_mul_le_iff₀ hδout0, mul_one]
      exact dist_eq_norm u a_exit ▸ mem_closedBall.mp hu
    have hu_eq : u = a_exit + δ_out • w_u := by
      dsimp only [w_u]; rw [smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
    have hmem := Metric.mem_ball.mp (hu_eq ▸ hFace w_u hwu1)
    rw [dist_eq_norm] at hmem
    have hdiff : u - a = src • z.1 + (u - (a + src • z.1)) := by abel
    have hnorm : ‖u - a‖ ≤ (5 / 4 : ℝ) * src := by
      have htri := norm_add_le (src • z.1) (u - (a + src • z.1))
      rw [← hdiff, norm_smul, Real.norm_of_nonneg hsrc0.le, norm_eq_one_of_boundaryS1 z, mul_one] at htri
      linarith only [htri, hmem]
    have hinn : (3 / 4 : ℝ) * src ≤ inner ℝ (u - a) z.1 := by
      rw [hdiff, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        norm_eq_one_of_boundaryS1 z, one_pow, mul_one]
      have hcs := abs_real_inner_le_norm (u - (a + src • z.1)) z.1
      rw [norm_eq_one_of_boundaryS1 z, mul_one] at hcs
      linarith only [(abs_le.mp (hcs.trans hmem.le)).1]
    exact ⟨hnorm, hinn, by nlinarith only [hnorm, hinn, hθ0_35, hθ0_pos, hsrc0], by linarith only [hnorm, hsrc_box]⟩
  -- Key pointwise properties on ALL of `cdx25B_annulus` for `C_euc`:
  have hCeuc_all : ∀ w ∈ cdx25B_annulus,
      let p := euc4ToEuc2Prod (C_euc.F w)
      C_euc.F w ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      1 < ‖p.2‖ ∧ ‖p.2‖ ≤ R_out ∧
      0 < ‖p.1 - a‖ ∧
      min (κ_min * L_push / 4) (src / 2) ≤ inner ℝ (p.1 - a) z.1 ∧
      (θ_0 / 2) * ‖p.1 - a‖ ≤ inner ℝ (p.1 - a) z.1 := by
    intro w hw p
    obtain ⟨hSnd_le, hZ1, hZ2, hZ3, _⟩ := hCeuc_zone w hw
    set r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod w).1‖ - 1)
    set v_z := (r_z / ‖(euc4ToEuc2Prod w).1‖) • (euc4ToEuc2Prod w).1
    set Δ_A := min ((R_out - r_mid) / 3) (r_mid - r_mid_1)
    have hru1 : 1 ≤ ‖(euc4ToEuc2Prod w).1‖ := hw.1
    have hru32 : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := hw.2.1
    have hrz_lo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith only [hru1, hru32, hrm_lt, hrm_eq, he0]
    have hrz_hi : r_z ≤ R_out := by dsimp only [r_z]; nlinarith only [hru1, hru32, hrm_lt, hrm_eq, he0]
    have hvz_n : ‖v_z‖ = r_z := by
      have hru0 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hru1]
      have hrz0 : 0 < r_z := by linarith only [hrz_lo, hr_lo, he0]
      dsimp only [v_z]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrz0.le hru0.le), div_mul_cancel₀ _ hru0.ne']
    have hSnd_gt1 : 1 < ‖p.2‖ := by
      by_cases hge : r_mid ≤ r_z
      · by_cases htop : r_mid + Δ_A ≤ r_z
        · rw [(hZ1 htop).2, hvz_n]; linarith only [hrz_lo, hr_lo, he0]
        · rw [(hZ2 hge (le_of_not_ge htop)).2, hvz_n]; linarith only [hrz_lo, hr_lo, he0]
      · have h3 := (hZ3 (le_of_not_ge hge)).2
        have htri := norm_sub_norm_le v_z p.2; rw [norm_sub_rev, hvz_n] at htri
        linarith only [htri, h3, hErr_B, hδw_MT, hrz_lo, hr_lo, he0]
    have hPert : ∀ {c : Euc 2},
        ‖c - a‖ ≤ (3 / 4 : ℝ) * d_box →
        min (κ_min * L_push / 2) ((3 / 4 : ℝ) * src) ≤ inner ℝ (c - a) z.1 →
        θ_0 * ‖c - a‖ ≤ inner ℝ (c - a) z.1 →
        ‖p.1 - c‖ ≤ 2 * Est.M_T * δ_w →
        ‖p.1 - a‖ ≤ d_box ∧ min (κ_min * L_push / 4) (src / 2) ≤ inner ℝ (p.1 - a) z.1 ∧
          (θ_0 / 2) * ‖p.1 - a‖ ≤ inner ℝ (p.1 - a) z.1 := by
      intro c hcd hci hcc hpc
      have hbox_p : ‖p.1 - a‖ ≤ d_box := by
        have htri := norm_add_le (p.1 - c) (c - a); rw [sub_add_sub_cancel] at htri
        linarith only [htri, hpc, hcd, hδw_MT, he_dbox]
      have hpc_I : ‖p.1 - c‖ ≤ inner ℝ (c - a) z.1 / 4 := by
        have h1' : 2 * Est.M_T * δ_w ≤ inner ℝ (c - a) z.1 / 4 := by
          have ha := hδw_cone.trans (min_le_left _ _)
          have hb := hδw_cone.trans (min_le_right _ _)
          rcases le_total (κ_min * L_push / 2) ((3 / 4 : ℝ) * src) with hle | hle
          · rw [min_eq_left hle] at hci; linarith only [ha, hci]
          · rw [min_eq_right hle] at hci; linarith only [hb, hci, hsrc0]
        exact hpc.trans h1'
      have hsp : inner ℝ (p.1 - a) z.1 = inner ℝ (c - a) z.1 + inner ℝ (p.1 - c) z.1 := by
        rw [← inner_add_left]; congr 1; abel
      have herr_inn : |inner ℝ (p.1 - c) z.1| ≤ ‖p.1 - c‖ := by
        have h := abs_real_inner_le_norm (p.1 - c) z.1; rwa [norm_eq_one_of_boundaryS1 z, mul_one] at h
      have hinn_ge : (3 / 4 : ℝ) * inner ℝ (c - a) z.1 ≤ inner ℝ (p.1 - a) z.1 := by
        linarith only [hsp, (abs_le.mp herr_inn).1, hpc_I]
      have hI_pos : 0 < inner ℝ (c - a) z.1 := lt_of_lt_of_le (lt_min (by positivity) (by positivity)) hci
      have hinn_min : min (κ_min * L_push / 4) (src / 2) ≤ inner ℝ (p.1 - a) z.1 := by
        rcases le_total (κ_min * L_push / 2) ((3 / 4 : ℝ) * src) with hle | hle
        · rw [min_eq_left hle] at hci; exact (min_le_left _ _).trans (by linarith only [hinn_ge, hci, hκ0, hLp0])
        · rw [min_eq_right hle] at hci; exact (min_le_right _ _).trans (by linarith only [hinn_ge, hci, hsrc0])
      have hcone_p : (θ_0 / 2) * ‖p.1 - a‖ ≤ inner ℝ (p.1 - a) z.1 := by
        have htri := norm_add_le (p.1 - c) (c - a); rw [sub_add_sub_cancel] at htri
        nlinarith only [htri, hcc, hpc_I, hinn_ge, hθ0_pos, hθ0_le1, norm_nonneg (p.1 - c), hI_pos]
      exact ⟨hbox_p, hinn_min, hcone_p⟩
    have hFst_props : ‖p.1 - a‖ ≤ d_box ∧ min (κ_min * L_push / 4) (src / 2) ≤ inner ℝ (p.1 - a) z.1 ∧
        (θ_0 / 2) * ‖p.1 - a‖ ≤ inner ℝ (p.1 - a) z.1 := by
      by_cases htop : r_mid + Δ_A ≤ r_z
      · obtain ⟨hn, hi, hc, hd⟩ := hBall_props p.1 (hZ1 htop).1
        refine ⟨by linarith only [hd, hdbox], (min_le_right _ _).trans (by linarith only [hi, hsrc0]),
          by nlinarith only [hc, hθ0_pos, norm_nonneg (p.1 - a)]⟩
      · by_cases hmid : r_mid ≤ r_z
        · obtain ⟨⟨c, hc_seg, hpc⟩, _⟩ := hZ2 hmid (le_of_not_ge htop)
          obtain ⟨s1, s2, hs1, hs2, hsum, rfl⟩ := hc_seg
          obtain ⟨_, ha_i, ha_c, ha_d⟩ := hBall_props a_exit (mem_closedBall_self hδout0.le)
          have hΔ_e : Δ_A ≤ e_seam := by
            have := min_le_right ((R_out - r_mid) / 3) (r_mid - r_mid_1)
            dsimp only [Δ_A]; linarith only [this, hrm_eq, hrm1_eq]
          have hvz_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ ‖v_z‖ := by rw [hvz_n]; linarith only [hrz_lo, hr_lo]
          have hvz_hi : ‖v_z‖ ≤ 1 + 5 * e_seam := by
            rw [hvz_n]; linarith only [le_of_not_ge htop, hΔ_e, hrm_eq, hr_hi]
          obtain ⟨_, ht_i, ht_c, ht_d⟩ := hTtr_qex_props v_z hvz_lo hvz_hi
          let w_t := euc4FstCLM (Ttr (euc2ProdToEuc4 (q_ex, v_z))) - a
          have hca_eq : s1 • a_exit + s2 • euc4FstCLM (Ttr (euc2ProdToEuc4 (q_ex, v_z))) - a =
              s1 • (a_exit - a) + s2 • w_t := by
            dsimp only [w_t]; rw [show a = (s1 + s2) • a by rw [hsum, one_smul], add_smul, smul_sub, smul_sub]; abel
          have hca_n : ‖s1 • a_exit + s2 • euc4FstCLM (Ttr (euc2ProdToEuc4 (q_ex, v_z))) - a‖ ≤
              s1 * ‖a_exit - a‖ + s2 * ‖w_t‖ := by
            rw [hca_eq]; refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs2]
          have hca_inn : inner ℝ (s1 • a_exit + s2 • euc4FstCLM (Ttr (euc2ProdToEuc4 (q_ex, v_z))) - a) z.1 =
              s1 * inner ℝ (a_exit - a) z.1 + s2 * inner ℝ w_t z.1 := by
            rw [hca_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
          refine hPert ?_ ?_ ?_ (hpc.trans (by nlinarith only [hMT0, hδw0]))
          · nlinarith only [hca_n, ha_d, ht_d, hs1, hs2, hsum, hdbox]
          · rw [hca_inn]
            have h1 : min (κ_min * L_push / 2) ((3 / 4 : ℝ) * src) ≤ inner ℝ (a_exit - a) z.1 :=
              (min_le_right _ _).trans ha_i
            have h2 : min (κ_min * L_push / 2) ((3 / 4 : ℝ) * src) ≤ inner ℝ w_t z.1 :=
              (min_le_left _ _).trans (by linarith only [ht_i])
            nlinarith only [h1, h2, hs1, hs2, hsum]
          · rw [hca_inn]; nlinarith only [hca_n, ha_c, ht_c, hs1, hs2, hθ0_pos]
        · have h3 := (hZ3 (le_of_not_ge hmid)).1
          have hvz_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ ‖v_z‖ := by rw [hvz_n]; linarith only [hrz_lo, hr_lo]
          have hvz_hi : ‖v_z‖ ≤ 1 + 5 * e_seam := by
            rw [hvz_n]; linarith only [le_of_not_ge hmid, hrm_eq, hr_hi, he0]
          obtain ⟨_, ht_i, ht_c, ht_d⟩ := hTtr_qex_props v_z hvz_lo hvz_hi
          exact hPert (by linarith only [ht_d, hdbox]) ((min_le_left _ _).trans (by linarith only [ht_i])) ht_c h3
    have hInBox : C_euc.F w ∈ childBAnnProdBox a d_box (1 + d_box) := by
      refine ⟨p, ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hFst_props.1),
        mem_closedBall_zero_iff.mpr (by linarith only [hSnd_le, hRout_box, hdbox])⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    have hp1_pos : 0 < ‖p.1 - a‖ := by
      have hmin_pos : 0 < min (κ_min * L_push / 4) (src / 2) := lt_min (by positivity) (by positivity)
      have hcs := abs_real_inner_le_norm (p.1 - a) z.1
      rw [norm_eq_one_of_boundaryS1 z, mul_one] at hcs
      linarith only [hmin_pos, hFst_props.2.1, (abs_le.mp hcs).2]
    exact ⟨hInBox, hSnd_gt1, hSnd_le, hp1_pos, hFst_props.2.1, hFst_props.2.2⟩
  -- Build lifted `C_seam : Cdx25B2RegularAnnulus M`:
  let U_C : Set Euc4 := C_euc.U ∩ C_euc.F ⁻¹' U
  have hUC_open : IsOpen U_C :=
    (contMDiffOn_iff_contDiffOn.mp C_euc.hcd).continuousOn.isOpen_inter_preimage C_euc.hU hU
  have hUC_sub : cdx25B_annulus ⊆ U_C := fun w hw => ⟨C_euc.hSub hw, hBoxSub (hCeuc_all w hw).1⟩
  let C_seam : Cdx25B2RegularAnnulus M := {
    U := U_C
    F := F ∘ C_euc.F
    hU := hUC_open
    hSub := hUC_sub
    hcd := hUcd.comp (C_euc.hcd.mono inter_subset_left) fun _ hw => hw.2
    hbij := fun w hw => by
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (F (C_euc.F w)) ∘ F) (C_euc.F w) := by
        have hmd := (hUcd.contMDiffAt (hU.mem_nhds hw.2)).mdifferentiableAt (by simp)
        simpa [mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id] using hmd.2.differentiableAt
      have h2 := ((contMDiffOn_iff_contDiffOn.mp C_euc.hcd).contDiffAt (C_euc.hU.mem_nhds hw.1)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 _ ∘ F) ∘ C_euc.F) w)
      rw [fderiv_comp w h1 h2]
      have hCb : Function.Bijective (fderiv ℝ C_euc.F w) := by simpa using C_euc.hbij w hw.1
      exact (hUbij (C_euc.F w) hw.2).comp hCb
    hinj := fun w₁ hw₁ w₂ hw₂ hEq =>
      C_euc.hinj hw₁ hw₂ (hUinj (hBoxSub (hCeuc_all w₁ hw₁).1) (hBoxSub (hCeuc_all w₂ hw₂).1) hEq) }
  have hC_box : C_seam.F '' cdx25B_annulus ⊆ F '' childBAnnProdBox a d_box (1 + d_box) := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨C_euc.F w, (hCeuc_all w hw).1, rfl⟩
  have hC_rm : C_seam.F '' cdx25B_annulus ⊆ RoomM := hC_box.trans hBoxRoom
  -- 1. `Disjoint (A_base'.F '' cdx25B_openAnnulus) (C_seam.F '' cdx25B_annulus)`:
  have hSep_AC : Disjoint (A_base'.F '' cdx25B_openAnnulus) (C_seam.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ hA ⟨w, hw, hEq⟩
    obtain ⟨p_a, hp_a, hEqA⟩ := hA_open hA
    have hEqU := hUinj hp_a.1 (hBoxSub (hCeuc_all w hw).1) (hEqA.trans hEq.symm)
    have hle := (hCeuc_all w hw).2.2.1
    rw [← hEqU] at hle
    exact not_lt_of_ge hle hp_a.2
  -- 2. `Disjoint (C_seam.F '' cdx25B_openAnnulus) (T_tor.F '' cdx25B_annulus)`:
  have hSep_CT : Disjoint (C_seam.F '' cdx25B_openAnnulus) (T_tor.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨w₁, hw₁, rfl⟩ hT_mem
    have hw₁_ann : w₁ ∈ cdx25B_annulus := ⟨hw₁.1, hw₁.2.1.le, hw₁.2.2⟩
    have hAll1 := hCeuc_all w₁ hw₁_ann
    rcases hT_sub hT_mem with hCor_mem | ⟨z₂, hz₂, hEqT⟩
    · exact Set.disjoint_left.mp hBoxClearCor ⟨C_euc.F w₁, hAll1.1, rfl⟩ hCor_mem
    · obtain ⟨α, ψ, v₂, h2, hα_hi', hψ_le, hv2_lo, hv2_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₂
      by_cases hC1 : α ≤ s31cMerTubeSeamAlpha - η₀
      · have hψ_8 : |ψ| ≤ 1 / 8 := hψ_le.trans (by linarith only [hδw_e, he_1024])
        exact Set.disjoint_left.mp hBoxClearFar ⟨C_euc.F w₁, hAll1.1, rfl⟩
          ⟨_, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v₂, h2, hC1, hψ_8, by linarith only [hv2_lo, he0],
            by linarith only [hv2_hi, hr_hi], rfl⟩, hEqT⟩
      · push Not at hC1
        let q₂ : Euc 2 := WithLp.toLp 2 ![α, ψ]
        have hq2_n : ‖q₂ - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + δ_w := by
          have hsq : ‖q₂ - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [q₂, p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              sub_zero, Real.norm_eq_abs, sq_abs]
          have hψsq : ψ ^ 2 ≤ δ_w ^ 2 := by nlinarith only [sq_abs ψ, hψ_le, abs_nonneg ψ, hδw0]
          nlinarith only [hsq, hψsq, sq_abs (α - s31cMerTubeSeamAlpha), abs_nonneg (α - s31cMerTubeSeamAlpha), hδw0, norm_nonneg (q₂ - p₀)]
        have hq2_mem : q₂ ∈ Metric.closedBall p₀ Est.δ₀ := by
          have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ max η₀ ((5 / 4 : ℝ) * L_push + δ_w) :=
            abs_le.mpr ⟨by linarith only [hC1, le_max_left η₀ ((5 / 4 : ℝ) * L_push + δ_w)],
              (by linarith only [hα_hi'] : α - s31cMerTubeSeamAlpha ≤ (5 / 4 : ℝ) * L_push + δ_w).trans (le_max_right _ _)⟩
          have hmax_le : max η₀ ((5 / 4 : ℝ) * L_push + δ_w) ≤ Est.δ₀ / 2 :=
            max_le hη_δ (by linarith only [hL_e128, hδw_Lp, he_δ0])
          exact mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hq2_n, hα_abs, hmax_le, hδw_e, he_δ0])
        have hv2_mem : v₂ ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
          mem_closedBall_zero_iff.mpr (by linarith only [hv2_hi, hr_hi, he_ε0])
        have hW2 : euc2ProdToEuc4 (q₂, v₂) ∈ Wtr :=
          Est.hBox (childBWire_prodBox_mono ⟨(q₂, v₂), ⟨hq2_mem, hv2_mem⟩, rfl⟩
            (by linarith [Est.hδ]) (by linarith [Est.hε]))
        have hChart2 : s31cMerTubeChart4D false (euc2ProdToEuc4 (q₂, v₂)) =
            torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v₂ := by
          rw [s31cMerTubeChart4D_apply]; rfl
        have hEq_C : C_euc.F w₁ = Ttr (euc2ProdToEuc4 (q₂, v₂)) := by
          apply hUinj (hBoxSub hAll1.1) (hCompat _ hW2).1
          rw [(hCompat _ hW2).2, hChart2]; exact hEqT.symm
        by_cases hC2 : α ≤ s31cMerTubeSeamAlpha
        · -- Case 2: `α_seam - η₀ < α ≤ α_seam` → `inner (Ttr₁(q₂, v₂) - a) z.1 ≤ 12*M_T*e_seam^2 < min(κ*L/4, src/2)`!
          let s_α : ℝ := s31cMerTubeSeamAlpha - α
          have hs0 : 0 ≤ s_α := by dsimp only [s_α]; linarith only [hC2]
          have hs_η : s_α ≤ η₀ := by dsimp only [s_α]; linarith only [hC1]
          have hq2_s : ‖q₂ - p₀‖ ≤ s_α + δ_w := by
            have habs : |α - s31cMerTubeSeamAlpha| = s_α := by
              rw [abs_of_nonpos (by dsimp only [s_α]; linarith only [hs0])]; dsimp only [s_α]; ring
            linarith only [hq2_n, habs]
          have hmax2 : max 0 (‖v₂‖ - 1) ≤ 2 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2_hi, hr_hi])
          have hInn2 := (hKappa q₂ v₂ hq2_mem hv2_mem).1 hC2
          have hq0 : q₂ 0 - s31cMerTubeSeamAlpha = -s_α := by change α - _ = _; dsimp only [s_α]; ring
          rw [hq0] at hInn2
          have ht1 : Est.M_T * ‖q₂ - p₀‖ ^ 2 ≤ (κ_min / 8) * s_α + 2 * Est.M_T * δ_w ^ 2 := by
            have hsq : ‖q₂ - p₀‖ ^ 2 ≤ 2 * s_α ^ 2 + 2 * δ_w ^ 2 := by
              nlinarith only [hq2_s, norm_nonneg (q₂ - p₀), sq_nonneg (s_α - δ_w), hs0, hδw0]
            have hms : Est.M_T * s_α ≤ κ_min / 16 := by
              have h' := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp (hs_η.trans hη_κ1)
              nlinarith only [h']
            nlinarith only [hsq, hms, hMT0, hs0]
          have ht2 : Est.M_T * max 0 (‖v₂‖ - 1) * ‖q₂ - p₀‖ ≤ (κ_min / 8) * s_α + 2 * Est.M_T * e_seam * δ_w := by
            have h1 : Est.M_T * max 0 (‖v₂‖ - 1) ≤ 2 * Est.M_T * e_seam := by nlinarith only [hmax2, hMT0]
            have h2 : max 0 (‖v₂‖ - 1) * ‖q₂ - p₀‖ ≤ (2 * e_seam) * (s_α + δ_w) :=
              mul_le_mul hmax2 hq2_s (norm_nonneg _) (by linarith only [he0])
            nlinarith only [h2, he_κ, hMT0, hs0]
          have ht3 : 2 * Est.M_T * (max 0 (‖v₂‖ - 1)) ^ 2 ≤ 8 * Est.M_T * e_seam ^ 2 := by
            have hsq : (max 0 (‖v₂‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
              nlinarith only [hmax2, le_max_left (0 : ℝ) (‖v₂‖ - 1), he0]
            nlinarith only [hsq, hMT0]
          have hδe_sq : 2 * Est.M_T * δ_w ^ 2 + 2 * Est.M_T * e_seam * δ_w ≤ 4 * Est.M_T * e_seam ^ 2 := by
            nlinarith only [hδw0, hδw_e, he0, hMT0]
          have hP1 : (euc4ToEuc2Prod (C_euc.F w₁)).1 = euc4FstCLM (Ttr (euc2ProdToEuc4 (q₂, v₂))) := by
            rw [hEq_C]; rfl
          have hLo := hAll1.2.2.2.2.1; rw [hP1] at hLo
          nlinarith only [hInn2, ht1, ht2, ht3, hδe_sq, hEsq_src, hLo, hκ0, hs0]
        · -- Case 3: `α_seam < α ≤ α_seam + (5/4)*L_push + δ_w` → compare `r_z` vs `r_end + e_seam / 4`!
          push Not at hC2
          obtain ⟨_, hZ1, hZ2, hZ3, hZ4⟩ := hCeuc_zone w₁ hw₁_ann
          set r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod w₁).1‖ - 1)
          set v_z := (r_z / ‖(euc4ToEuc2Prod w₁).1‖) • (euc4ToEuc2Prod w₁).1
          have hrz_gt : r_end < r_z := by dsimp only [r_z]; nlinarith only [hw₁.2.1, hrm_lt, hrm_eq, he0]
          have hvz_n : ‖v_z‖ = r_z := by
            have hru0 : 0 < ‖(euc4ToEuc2Prod w₁).1‖ := by linarith only [hw₁.1]
            have hrz0 : 0 < r_z := by linarith only [hrz_gt, hr_lo, he0]
            dsimp only [v_z]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrz0.le hru0.le), div_mul_cancel₀ _ hru0.ne']
          by_cases hlow : r_z ≤ r_end + (r_mid_1 - r_end) / 4
          · have hEq_low := hZ4 hlow
            let q₁ := q_ex + δ_w • L_end (euc4ToEuc2Prod w₁).2
            have hq1_mem : q₁ ∈ Metric.closedBall p₀ Est.δ₀ := by
              refine mem_closedBall.mpr ?_; rw [dist_eq_norm]
              have htri := norm_add_le (q_ex - p₀) (δ_w • L_end (euc4ToEuc2Prod w₁).2)
              have hrew : q₁ - p₀ = (q_ex - p₀) + δ_w • L_end (euc4ToEuc2Prod w₁).2 := by dsimp only [q₁]; abel
              rw [← hrew, norm_smul, Real.norm_of_nonneg hδw0.le, hLend_norm] at htri
              have hw12 : δ_w * ‖(euc4ToEuc2Prod w₁).2‖ ≤ δ_w := mul_le_of_le_one_right hδw0.le hw₁.2.2
              linarith only [htri, hqex_norm, hα_hi, hw12, hL_e128, hδw_e, he_δ0]
            have hvz_mem : v_z ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
              mem_closedBall_zero_iff.mpr (by rw [hvz_n]; linarith only [hlow, hrm1_eq, hr_hi, he_ε0])
            have hW1 : euc2ProdToEuc4 (q₁, v_z) ∈ Wtr :=
              Est.hBox (childBWire_prodBox_mono ⟨(q₁, v_z), ⟨hq1_mem, hvz_mem⟩, rfl⟩
                (by linarith [Est.hδ]) (by linarith [Est.hε]))
            have hPair := hTinj hW1 hW2 (hEq_low.symm.trans hEq_C)
            have hv_eq : v_z = v₂ := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hPair
            rw [← hv_eq, hvz_n] at hv2_hi
            linarith only [hrz_gt, hv2_hi]
          · push Not at hlow
            have hT2_hi : ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q₂, v₂)))‖ ≤ r_end + e_seam / 32 := by
              have hTay2 := (Est.hTaylor q₂ hq2_mem v₂ hv2_mem).2.2.2
              have hq2_sm : ‖q₂ - p₀‖ ≤ (3 / 2 : ℝ) * L_push := by
                have habs : |α - s31cMerTubeSeamAlpha| = α - s31cMerTubeSeamAlpha :=
                  abs_of_pos (sub_pos.mpr hC2)
                linarith only [hq2_n, habs, hα_hi', hδw_Lp]
              have h1 : 2 * Est.M_T * ‖q₂ - p₀‖ ≤ (3 / 128 : ℝ) * e_seam := by
                have h' := (le_div_iff₀ (show 0 < 128 * Est.M_T by positivity)).mp hLp_e
                nlinarith only [hq2_sm, h', hMT0]
              have h2 : 2 * Est.M_T * (max 0 (‖v₂‖ - 1)) ^ 2 ≤ (1 / 128 : ℝ) * e_seam := by
                have hmax2 : max 0 (‖v₂‖ - 1) ≤ 2 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2_hi, hr_hi])
                have hsq : (max 0 (‖v₂‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
                  nlinarith only [hmax2, le_max_left (0 : ℝ) (‖v₂‖ - 1), he0]
                have h' := (le_div_iff₀ (show 0 < 1024 * Est.M_T by positivity)).mp he_MT
                nlinarith only [hsq, h', he0, hMT0]
              have htri := norm_add_le (euc4SndCLM (Ttr (euc2ProdToEuc4 (q₂, v₂))) - v₂) v₂
              rw [sub_add_cancel] at htri
              linarith only [htri, hTay2, h1, h2, hv2_hi]
            have hP2_lo : r_end + e_seam / 8 < ‖(euc4ToEuc2Prod (C_euc.F w₁)).2‖ := by
              set Δ_A := min ((R_out - r_mid) / 3) (r_mid - r_mid_1)
              by_cases hge : r_mid ≤ r_z
              · by_cases htop : r_mid + Δ_A ≤ r_z
                · rw [(hZ1 htop).2, hvz_n]; linarith only [hge, hrm_eq, he0]
                · rw [(hZ2 hge (le_of_not_ge htop)).2, hvz_n]; linarith only [hge, hrm_eq, he0]
              · have h3 := (hZ3 (le_of_not_ge hge)).2
                have htri := norm_sub_norm_le v_z (euc4ToEuc2Prod (C_euc.F w₁)).2
                rw [norm_sub_rev, hvz_n] at htri
                linarith only [htri, h3, hErr_B, hδw_MT, hlow, hrm1_eq]
            have hP2_eq : (euc4ToEuc2Prod (C_euc.F w₁)).2 = euc4SndCLM (Ttr (euc2ProdToEuc4 (q₂, v₂))) := by
              rw [hEq_C]; rfl
            rw [hP2_eq] at hP2_lo
            linarith only [hP2_lo, hT2_hi, he0]
  -- 3. Obstacles (`cdxUltra25_directChildCarrierObs B x`, `Kobs ∪ Zexact`, `Sph`):
  have hC_car : Disjoint (C_seam.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hCar
    have hAll := hCeuc_all w hw
    have hFx_clear := fun h => Set.disjoint_left.mp hBoxClearFix ⟨C_euc.F w, hAll.1, rfl⟩ h
    unfold cdxUltra25_directChildCarrierObs at hCar
    rcases hCar with ((((hBody | hSt) | hLoc) | hOwnC) | hForC)
    · exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hBody)))))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
      by_cases hlt : l = t.1
      · subst l
        rw [S1.stage1_thickening_eq t.1] at hl
        rcases hl with ⟨_, ⟨p_r, hp_r, rfl⟩, hEqR⟩ | hTors
        · have hpU : handleToEuc4 p_r ∈ U :=
            hUsub ⟨(p_r.1.1, p_r.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_r.1.2, hp_r⟩,
              mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p_r.2.2, Sph.hε_pos])⟩, rfl⟩
          have hEqP := hUinj hpU (hBoxSub hAll.1) hEqR
          have hv_eq : p_r.2.1 = (euc4ToEuc2Prod (C_euc.F w)).2 := by
            simpa only [handleToEuc4, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEqP
          linarith only [mem_closedBall_zero_iff.mp p_r.2.2, hv_eq ▸ hAll.2.1]
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hTors
          by_cases hit : i = t.2.1
          · subst i
            have hEq_pair : C_euc.F w = euc2ProdToEuc4 ((euc4ToEuc2Prod (C_euc.F w)).1, (euc4ToEuc2Prod (C_euc.F w)).2) :=
              (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
            exact hConeClearOwnTor _ _ (hEq_pair ▸ hAll.1) hAll.2.2.2.1 hAll.2.2.2.2.2 (hEq_pair ▸ hi)
          · exact Set.disjoint_left.mp hBoxClearForTor ⟨C_euc.F w, hAll.1, rfl⟩ (mem_iUnion.mpr ⟨⟨i, hit⟩, hi⟩)
      · exact hFx_clear (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩)))
    · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inl hLoc))))
    · by_cases hxt : x.1 = t.1
      · rw [hxt] at hOwnC
        exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hOwnC)))))
      · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨x.1, hxt⟩, Set.image_subset_range _ _ hOwnC⟩))))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hForC
      by_cases hlt : l.1 = t.1
      · rw [hlt] at hl
        rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1 hl with hHalf | ⟨_, ⟨p_r, hp_r, rfl⟩, hEqR⟩
        · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hHalf)))))
        · have hpU : handleToEuc4 p_r ∈ U :=
            hUsub ⟨(p_r.1.1, p_r.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_r.1.2, hp_r⟩,
              mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p_r.2.2, Sph.hε_pos])⟩, rfl⟩
          have hEqP := hUinj hpU (hBoxSub hAll.1) hEqR
          have hv_eq : p_r.2.1 = (euc4ToEuc2Prod (C_euc.F w)).2 := by
            simpa only [handleToEuc4, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEqP
          linarith only [mem_closedBall_zero_iff.mp p_r.2.2, hv_eq ▸ hAll.2.1]
      · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l.1, hlt⟩, hl⟩))))))
  have hC_exact : Disjoint (C_seam.F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ (hK | hEx)
    · exact Set.disjoint_left.mp hBoxClearFix ⟨C_euc.F w, (hCeuc_all w hw).1, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))))
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hEx
      rw [cdx25B2_exactDualCore_eq (sep := sep)] at hm
      rcases hm with hns | hmb
      · by_cases hmt : m = t.1
        · subst m
          exact Set.disjoint_left.mp hBoxClearFix ⟨C_euc.F w, (hCeuc_all w hw).1, rfl⟩
            (Or.inl (Or.inl (Or.inl (Or.inr hns))))
        · exact Set.disjoint_left.mp hBoxClearFix ⟨C_euc.F w, (hCeuc_all w hw).1, rfl⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hmt⟩, hns⟩))))))
      · exact Set.disjoint_left.mp hBoxClearFix ⟨C_euc.F w, (hCeuc_all w hw).1, rfl⟩
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hmb⟩)))))))
  have hC_sph : Disjoint (C_seam.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) :=
    (hBoxClearFix.mono_right subset_union_right).mono_left hC_box
  exact ⟨C_seam,
    fun q => (hA_out q).trans (by change F _ = F (C_euc.F (handleToEuc4 q.1)); rw [hCeuc_in q]),
    fun q => by change F (C_euc.F _) = _; rw [hCeuc_out q, hT_in q],
    hC_box, hC_rm, hSep_AC, hSep_CT, hC_car, hC_exact, hC_sph⟩

end SeamBridgeLift

#print axioms childBWire_merTube_cone_bound
#print axioms childBWire_forwardCone_clear_modelTorus
#print axioms childBWire_farBox4_clear_seamBox
#print axioms childBWire_lift_torusConnector_4D
#print axioms childBWire_lift_seamBridge_4D

end Poincare4DModern.Core
