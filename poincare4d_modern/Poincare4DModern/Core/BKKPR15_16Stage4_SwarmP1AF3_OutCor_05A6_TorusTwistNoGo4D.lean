import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A5B_TorusTwistFderiv4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A6`: Framing-Parity No-Go for Smooth Caps on Torus Twists
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A6_TorusTwistNoGo4D`)

Proves `outCor_no_both_smoothCap_of_torusTwist`: given ANY `OutCorTangentTriv W`-trivialized open
set `W ⊆ M` and smooth immersion `T : U_T → M` with `T '' modelPuncturedTorus4D ⊆ W`, NO two
`SmoothCap4D` caps with cores inside `W` can simultaneously fill both `T ∘ basis` and
`T ∘ outCorTwistTorus side false ∘ basis`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

/-- **Main Framing-Parity No-Go Theorem (`outCor_no_both_smoothCap_of_torusTwist`)**:
Given an `OutCorTangentTriv W`-trivialized open set `W ⊆ M` and a smooth immersion
`T : U_T → M` on open `U_T ⊇ modelPuncturedTorus4D` with `T '' modelPuncturedTorus4D ⊆ W`,
NO two `SmoothCap4D` caps with cores in `W` can simultaneously fill both `T ∘ basis` and
`T ∘ outCorTwistTorus side false ∘ basis`! -/
theorem outCor_no_both_smoothCap_of_torusTwist
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K W : Set M} (τ : OutCorTangentTriv W)
    {U_T : Set Euc4} {T : Euc4 → M}
    (hUT : IsOpen U_T) (hMod : modelPuncturedTorus4D ⊆ U_T)
    (hT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T U_T)
    (hT_bij : ∀ z ∈ U_T, Function.Bijective (fderiv ℝ (chartAt Euc4 (T z) ∘ T) z))
    (hT_W : T '' modelPuncturedTorus4D ⊆ W)
    (side : Bool)
    {b b' : FramedDiskBoundary M K}
    (hb : ∀ q : attachingRegion, b.map q = T (if side then torusBasisBMap q else torusBasisAMap q))
    (hb' : ∀ q : attachingRegion,
      b'.map q = T (outCorTwistTorus side false (if side then torusBasisBMap q else torusBasisAMap q)))
    (C : SmoothCap4D b) (hC_W : Set.range C.disc.core ⊆ W)
    (C' : SmoothCap4D b') (hC'_W : Set.range C'.disc.core ⊆ W) : False := by
  let U_TW : Set Euc4 := U_T ∩ T ⁻¹' W
  have hUTW_open : IsOpen U_TW := hT_cd.continuousOn.isOpen_inter_preimage hUT τ.isOpen_W
  have hMod_TW : modelPuncturedTorus4D ⊆ U_TW := fun z hz => ⟨hMod hz, hT_W ⟨z, hz, rfl⟩⟩
  let V : Set Euc4 := extBasisDom ∩ extBasisModel4D side ⁻¹' (outCorTorusBallDom ∩ U_TW ∩
    outCorTwistTorus side false ⁻¹' U_TW)
  have hV_open : IsOpen V := by
    have hmid : IsOpen (outCorTorusBallDom ∩ U_TW ∩ outCorTwistTorus side false ⁻¹' U_TW) := by
      have h1 : IsOpen (outCorTorusBallDom ∩ outCorTwistTorus side false ⁻¹' U_TW) :=
        (outCorTwistTorus_contDiffOn side false).continuousOn.isOpen_inter_preimage isOpen_outCorTorusBallDom hUTW_open
      convert h1.inter hUTW_open using 1; ext z; simp only [Set.mem_inter_iff]; tauto
    exact (contDiffOn_extBasisModel4D side).continuousOn.isOpen_inter_preimage isOpen_extBasisDom hmid
  have h4anti : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
  have hCircle_V (t : unitInterval) : outCorCircleEuc4 t ∈ V := by
    have hdom : outCorCircleEuc4 t ∈ extBasisDom := by
      have he : euc4ToEuc2Prod (outCorCircleEuc4 t) = (outCorCirclePt t, 0) :=
        euc4ToEuc2Prod_euc2ProdToEuc4 _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [he, outCorCirclePt_norm t]; norm_num
      · rw [he, outCorCirclePt_norm t]; norm_num
      · rw [he]; norm_num
      · rw [he]; norm_num
    let q : attachingRegion := ⟨(⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩,
      ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr (outCorCirclePt_norm t)⟩
    have hmem_mod : extBasisModel4D side (outCorCircleEuc4 t) ∈ modelPuncturedTorus4D := by
      change extBasisModel4D side (handleToEuc4 q.1) ∈ _
      rw [extBasisModel4D_seam side q]
      cases side
      · unfold torusBasisAMap
        refine ⟨⟨⟨⟨q.1.1.1, q.2⟩,
            ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0,
              mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩⟩,
          ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 1) torusBaseE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩⟩, ⟨?_, trivial⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
        simp only [PiLp.zero_apply, mul_zero, rotAngle2D_zero, h4anti]
        nlinarith [sq_nonneg ‖(q.1.1 : Euc 2) - torusBaseE0‖]
      · unfold torusBasisBMap
        refine ⟨⟨⟨⟨rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0,
              mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
            ⟨q.1.1.1, q.2⟩⟩,
          ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 1) torusAntiE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩⟩, ⟨?_, trivial⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2
        simp only [PiLp.zero_apply, mul_zero, rotAngle2D_zero, h4anti]
        nlinarith [sq_nonneg ‖(q.1.1 : Euc 2) - torusBaseE0‖]
    have hmem_mod' : outCorTwistTorus side false (extBasisModel4D side (outCorCircleEuc4 t)) ∈ modelPuncturedTorus4D := by
      rw [← outCorTwistTorus_image_modelPuncturedTorus4D side false]; exact ⟨_, hmem_mod, rfl⟩
    exact ⟨hdom, ⟨modelPuncturedTorus4D_subset_ballDom hmem_mod, hMod_TW hmem_mod⟩, hMod_TW hmem_mod'⟩
  have hTd_at {y : Euc4} (hy : y ∈ U_T) : DifferentiableAt ℝ (chartAt Euc4 (T y) ∘ T) y :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 (T y)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
      (hT_cd.contMDiffAt (hUT.mem_nhds hy)))).differentiableAt (by simp)
  -- Apply `outCor_cap_matches_collar_spinEven` to `Φ = T ∘ extBasisModel4D side` and `Φ' = T ∘ Ψ ∘ extBasisModel4D side`!
  let Φ : Euc4 → M := T ∘ extBasisModel4D side
  let Φ' : Euc4 → M := T ∘ outCorTwistTorus side false ∘ extBasisModel4D side
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V := by
    intro z hz
    have hE := (contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)
    have hT := hT_cd.contMDiffAt (hUT.mem_nhds hz.2.1.2.1)
    have hC := hT.comp z hE.contMDiffAt
    exact hC.contMDiffWithinAt
  have hΦ'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ' V := by
    intro z hz
    have hE := (contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)
    have hΨ := (outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hz.2.1.1)
    have hΨE := hΨ.comp z hE
    have hT := hT_cd.contMDiffAt (hUT.mem_nhds hz.2.2.1)
    have hC := hT.comp z hΨE.contMDiffAt
    exact hC.contMDiffWithinAt
  have hΦ_ev := outCor_cap_matches_collar_spinEven τ C hC_W hV_open hCircle_V (fun z hz => hz.2.1.2.2) hΦ_cd
    (fun z hz => by
      have hEd := ((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T (extBasisModel4D side z)) ∘ T) ∘ extBasisModel4D side) z)
      rw [fderiv_comp z (hTd_at hz.2.1.2.1) hEd]
      exact (hT_bij _ hz.2.1.2.1).comp (extBasisModel4D_bijective_fderiv side hz.1))
    (fun q => by rw [extBasisModel4D_seam side q, hb q])
  have hΦ'_ev := outCor_cap_matches_collar_spinEven τ C' hC'_W hV_open hCircle_V (fun z hz => hz.2.2.2) hΦ'_cd
    (fun z hz => by
      have hΨd := ((outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
      have hEd := ((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)).differentiableAt (by simp)
      let y := outCorTwistTorus side false (extBasisModel4D side z)
      have hTd' : DifferentiableAt ℝ (chartAt Euc4 (T y) ∘ T) ((outCorTwistTorus side false ∘ extBasisModel4D side) z) :=
        hTd_at hz.2.2.1
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T y) ∘ T) ∘
        (outCorTwistTorus side false ∘ extBasisModel4D side)) z)
      rw [fderiv_comp z hTd' (hΨd.comp z hEd), fderiv_comp z hΨd hEd]
      exact ((hT_bij _ hz.2.2.1).comp (outCorTwistTorus_bijective_fderiv side false hz.2.1.1)).comp
        (extBasisModel4D_bijective_fderiv side hz.1))
    (fun q => by rw [extBasisModel4D_seam side q, hb' q])
  -- Factor `B_Φ = M_T(p) * E` and `B_Φ' = M_T(p') * DΨ * E`, and radially homotope `M_T(p) ~ M_T(p')` inside `modelPuncturedTorus4D`!
  let MT (z : Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
    outCorCLMToMat4 ((τ.triv (T z)).comp (fderiv ℝ (chartAt Euc4 (T z) ∘ T) z))
  let p (t : unitInterval) : Euc4 := extBasisModel4D side (outCorCircleEuc4 t)
  let p' (t : unitInterval) : Euc4 := outCorTwistTorus side false (p t)
  let DΨ (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := outCorCLMToMat4 (fderiv ℝ (outCorTwistTorus side false) (p t))
  let E (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := outCorCLMToMat4 (fderiv ℝ (extBasisModel4D side) (outCorCircleEuc4 t))
  have hMT_c : ContinuousOn MT U_TW :=
    continuous_outCorCLMToMat4.comp_continuousOn (τ.continuousOn_push hUTW_open (fun _ h => h.2) (hT_cd.mono fun _ h => h.1))
  have hMT_det (z : Euc4) (hz : z ∈ U_TW) : (MT z).det ≠ 0 :=
    outCorCLMToMat4_det_ne_zero ((τ.bij_triv _ hz.2).comp (hT_bij z hz.1))
  have hFac1 : (fun t => outCorCLMToMat4 ((τ.triv (Φ (outCorCircleEuc4 t))).comp
      (fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ Φ) (outCorCircleEuc4 t)))) = fun t => MT (p t) * E t := by
    funext t
    have hz := hCircle_V t
    have hEd := ((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)).differentiableAt (by simp)
    change outCorCLMToMat4 ((τ.triv (T (p t))).comp (fderiv ℝ ((chartAt Euc4 (T (p t)) ∘ T) ∘ extBasisModel4D side) (outCorCircleEuc4 t))) = _
    rw [fderiv_comp _ (hTd_at hz.2.1.2.1) hEd, ← ContinuousLinearMap.comp_assoc, outCorCLMToMat4_comp]
  have hFac2 : (fun t => outCorCLMToMat4 ((τ.triv (Φ' (outCorCircleEuc4 t))).comp
      (fderiv ℝ (chartAt Euc4 (Φ' (outCorCircleEuc4 t)) ∘ Φ') (outCorCircleEuc4 t)))) = fun t => MT (p' t) * (DΨ t * E t) := by
    funext t
    have hz := hCircle_V t
    have hΨd := ((outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hEd := ((contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)).differentiableAt (by simp)
    change outCorCLMToMat4 ((τ.triv (T (p' t))).comp
      (fderiv ℝ ((chartAt Euc4 (T (p' t)) ∘ T) ∘ (outCorTwistTorus side false ∘ extBasisModel4D side)) (outCorCircleEuc4 t))) = _
    have hTd' : DifferentiableAt ℝ (chartAt Euc4 (T (p' t)) ∘ T)
        ((outCorTwistTorus side false ∘ extBasisModel4D side) (outCorCircleEuc4 t)) := hTd_at hz.2.2.1
    rw [fderiv_comp (outCorCircleEuc4 t) hTd' (hΨd.comp (outCorCircleEuc4 t) hEd),
      fderiv_comp (outCorCircleEuc4 t) hΨd hEd, ← ContinuousLinearMap.comp_assoc,
      outCorCLMToMat4_comp]
    exact congrArg (MT (p' t) * ·) (outCorCLMToMat4_comp _ _)
  -- Radial homotopy `MT (p t) ~ MT (p0 t) ~ MT (p' t)` inside `modelPuncturedTorus4D`!
  let θ_of (t : unitInterval) : Euc 2 := if side then torusAntiE0 else outCorCirclePt t
  let φ_of (t : unitInterval) : Euc 2 := if side then outCorCirclePt t else torusAntiE0
  let v0 : Euc 2 := if side then torusAntiE0 else torusBaseE0
  have hθn (t : unitInterval) : ‖θ_of t‖ = 1 := by cases side <;> [exact outCorCirclePt_norm t; exact norm_torusAntiE0]
  have hφn (t : unitInterval) : ‖φ_of t‖ = 1 := by cases side <;> [exact norm_torusAntiE0; exact outCorCirclePt_norm t]
  have hv0n : ‖v0‖ = 1 := by cases side <;> [exact norm_torusBaseE0; exact norm_torusAntiE0]
  have hrad_mem (t : unitInterval) (v : Euc 2) (hv : ‖v‖ ≤ 1) : torusThickMap (θ_of t) (φ_of t) v ∈ modelPuncturedTorus4D := by
    refine ⟨⟨⟨⟨θ_of t, mem_sphere_zero_iff_norm.mpr (hθn t)⟩, ⟨φ_of t, mem_sphere_zero_iff_norm.mpr (hφn t)⟩⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩⟩, ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖θ_of t - torusBaseE0‖ ^ 2 + ‖φ_of t - torusBaseE0‖ ^ 2
    cases side <;> dsimp only [θ_of, φ_of] <;> simp only [↓reduceIte, Bool.false_eq_true, h4anti] <;>
      nlinarith [sq_nonneg ‖outCorCirclePt t - torusBaseE0‖]
  have hcirc_c : Continuous outCorCirclePt :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
  have h10_circ : outCorCirclePt 1 = outCorCirclePt 0 := by
    ext i; fin_cases i <;> simp [outCorCirclePt, Real.cos_two_pi, Real.sin_two_pi]
  have hrad_hom (v : unitInterval → Euc 2) (hvc : Continuous v) (hvn : ∀ t, ‖v t‖ ≤ 1) (hv10 : v 1 = v 0) :
      OutCorGL4LoopEven (fun t => MT (torusThickMap (θ_of t) (φ_of t) (v t))) ↔
      OutCorGL4LoopEven (fun t => MT (torusThickMap (θ_of t) (φ_of t) 0)) := by
    let path (q : unitInterval × unitInterval) : Euc4 := torusThickMap (θ_of q.2) (φ_of q.2) ((1 - (q.1 : ℝ)) • v q.2)
    have hpc : Continuous path := by
      unfold path torusThickMap
      have hθc : Continuous θ_of := by cases side <;> [exact hcirc_c; exact continuous_const]
      have hφc : Continuous φ_of := by cases side <;> [exact continuous_const; exact hcirc_c]
      have hvc' : Continuous (fun q : unitInterval × unitInterval => (1 - (q.1 : ℝ)) • v q.2) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hvc.comp continuous_snd)
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvc'))).smul (hθc.comp continuous_snd)).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvc'))).smul (hφc.comp continuous_snd)))
    have hpmem (q : unitInterval × unitInterval) : path q ∈ U_TW :=
      hMod_TW (hrad_mem _ _ (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [q.1.2.2])]; nlinarith [hvn q.2, q.1.2.1, q.1.2.2]))
    have hhom := outCorGL4LoopEven_homotopy (hMT_c.comp_continuous hpc hpmem) (fun q => hMT_det _ (hpmem q))
      (fun s => by dsimp only [Function.comp_apply, path, θ_of, φ_of]; rw [hv10]; cases side <;> simp [h10_circ])
    have h0 : (fun t => (MT ∘ path) (0, t)) = fun t => MT (torusThickMap (θ_of t) (φ_of t) (v t)) := funext fun t => by
      dsimp only [Function.comp_apply, path]
      have h0' : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0', sub_zero, one_smul]
    have h1 : (fun t => (MT ∘ path) (1, t)) = fun t => MT (torusThickMap (θ_of t) (φ_of t) 0) := funext fun t => by
      dsimp only [Function.comp_apply, path]
      have h1' : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1', sub_self, zero_smul]
    rw [h0, h1] at hhom
    exact hhom
  have hp_eq (t : unitInterval) : p t = torusThickMap (θ_of t) (φ_of t) v0 := by
    unfold p extBasisModel4D outCorCircleEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [Prod.fst, Prod.snd]; rw [outCorCirclePt_norm t]
    simp only [θ_of, φ_of, v0]
    cases side <;> simp [rotAngle2D_zero, show (2 - 1 : ℝ) = 1 by norm_num]
  have hp'_eq (t : unitInterval) : p' t = torusThickMap (θ_of t) (φ_of t) (outCorTwistRot false (outCorCirclePt t) v0) := by
    dsimp only [p']; rw [hp_eq t, outCorTwistTorus_on_thick side false (hθn t) (hφn t) (by rw [hv0n]; norm_num)]
    congr 1; dsimp only [θ_of, φ_of]; cases side <;> rfl
  have hMT_eq : OutCorGL4LoopEven (fun t => MT (p t)) ↔ OutCorGL4LoopEven (fun t => MT (p' t)) := by
    have h1 := hrad_hom (fun _ => v0) continuous_const (fun _ => hv0n.le) rfl
    have hrot_c' := (contDiffOn_outCorTwistRot false).continuousOn.comp_continuous
      (hcirc_c.prodMk (continuous_const (y := v0)))
      fun t => ⟨by change (1 / 2 : ℝ) < ‖outCorCirclePt t‖; rw [outCorCirclePt_norm]; norm_num, trivial⟩
    have hrot_c : Continuous (fun t => outCorTwistRot false (outCorCirclePt t) v0) := hrot_c'
    have h2 := hrad_hom (fun t => outCorTwistRot false (outCorCirclePt t) v0) hrot_c
      (fun t => by rw [norm_outCorTwistRot]; exact hv0n.le) (by rw [h10_circ])
    have he1 : (fun t => MT (p t)) = fun t => MT (torusThickMap (θ_of t) (φ_of t) v0) := funext fun t => by rw [hp_eq]
    have he2 : (fun t => MT (p' t)) = fun t => MT (torusThickMap (θ_of t) (φ_of t) (outCorTwistRot false (outCorCirclePt t) v0)) :=
      funext fun t => by rw [hp'_eq]
    rw [he1, he2, h1, h2]
  -- Conclude `OutCorGL4LoopEven DΨ`, contradicting `outCorTwistTorus_fderiv_not_even side`!
  have hcirc4_c : Continuous outCorCircleEuc4 := contDiff_euc2ProdToEuc4.continuous.comp (hcirc_c.prodMk continuous_const)
  have hpc' := (contDiffOn_extBasisModel4D side).continuousOn.comp_continuous hcirc4_c fun t => (hCircle_V t).1
  have hpc : Continuous p := hpc'
  have hp'c' := (outCorTwistTorus_contDiffOn side false).continuousOn.comp_continuous hpc fun t => (hCircle_V t).2.1.1
  have hp'c : Continuous p' := hp'c'
  have hEc' := continuous_outCorCLMToMat4.comp
    (((contDiffOn_extBasisModel4D side).continuousOn_fderiv_of_isOpen isOpen_extBasisDom (by simp)).comp_continuous
      hcirc4_c fun t => (hCircle_V t).1)
  have hEc : Continuous E := hEc'
  have hDΨc' := continuous_outCorCLMToMat4.comp
    (((outCorTwistTorus_contDiffOn side false).continuousOn_fderiv_of_isOpen isOpen_outCorTorusBallDom (by simp)).comp_continuous
      hpc fun t => (hCircle_V t).2.1.1)
  have hDΨc : Continuous DΨ := hDΨc'
  have hEdet (t : unitInterval) : (E t).det ≠ 0 := outCorCLMToMat4_det_ne_zero (extBasisModel4D_bijective_fderiv side (hCircle_V t).1)
  have hDΨdet (t : unitInterval) : (DΨ t).det ≠ 0 := outCorCLMToMat4_det_ne_zero (outCorTwistTorus_bijective_fderiv side false (hCircle_V t).2.1.1)
  have h10_c4 : outCorCircleEuc4 1 = outCorCircleEuc4 0 := by unfold outCorCircleEuc4; rw [h10_circ]
  have hp10 : p 1 = p 0 := by dsimp only [p]; rw [h10_c4]
  have hp'10 : p' 1 = p' 0 := by dsimp only [p']; rw [hp10]
  have hΦ_ev_f : OutCorGL4LoopEven (fun t => MT (p t) * E t) := by
    have h0 : OutCorGL4LoopEven (fun t => outCorCLMToMat4 ((τ.triv (Φ (outCorCircleEuc4 t))).comp
        (fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ Φ) (outCorCircleEuc4 t)))) := hΦ_ev
    rwa [hFac1] at h0
  have hΦ'_ev_f : OutCorGL4LoopEven (fun t => MT (p' t) * (DΨ t * E t)) := by
    have h0 : OutCorGL4LoopEven (fun t => outCorCLMToMat4 ((τ.triv (Φ' (outCorCircleEuc4 t))).comp
        (fderiv ℝ (chartAt Euc4 (Φ' (outCorCircleEuc4 t)) ∘ Φ') (outCorCircleEuc4 t)))) := hΦ'_ev
    rwa [hFac2] at h0
  have hm1 := (outCorGL4LoopEven_mul (hMT_c.comp_continuous hpc fun t => (hCircle_V t).2.1.2)
    (fun t => hMT_det _ (hCircle_V t).2.1.2) (congrArg MT hp10) hEc hEdet (by dsimp only [E]; rw [h10_c4])).mp hΦ_ev_f
  have hm2 := (outCorGL4LoopEven_mul (hMT_c.comp_continuous hp'c fun t => (hCircle_V t).2.2)
    (fun t => hMT_det _ (hCircle_V t).2.2) (congrArg MT hp'10) (hDΨc.matrix_mul hEc)
    (fun t => by rw [Matrix.det_mul]; exact mul_ne_zero (hDΨdet t) (hEdet t)) (by dsimp only [DΨ, E]; rw [hp10, h10_c4])).mp hΦ'_ev_f
  have hm3 := outCorGL4LoopEven_mul hDΨc hDΨdet (by dsimp only [DΨ]; rw [hp10]) hEc hEdet (by dsimp only [E]; rw [h10_c4])
  exact outCorTwistTorus_fderiv_not_even side (by
    have hDE : OutCorGL4LoopEven (fun t => DΨ t * E t) ↔ OutCorGL4LoopEven E :=
      hm2.symm.trans (hMT_eq.symm.trans hm1)
    by_cases hEe : OutCorGL4LoopEven E
    · exact (hm3.mp (hDE.mpr hEe)).mpr hEe
    · exact by_contra fun hno => hEe (hDE.mp (hm3.mpr (iff_of_false hno hEe))))

#print axioms outCor_no_both_smoothCap_of_torusTwist

end Poincare4DModern.Core
