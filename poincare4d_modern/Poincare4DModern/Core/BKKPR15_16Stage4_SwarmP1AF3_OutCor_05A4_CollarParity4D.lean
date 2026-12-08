import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A3_GramSchmidtParity4D
import Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A4`: Tangent Trivializations & Collar-Matching Spin-Parity
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A4_CollarParity4D`)

Connects `OutCor_05A3_GramSchmidtParity4D` (`OutCorGL4LoopEven`) to `SmoothCap4D`:
1. `outCorCLMToMat4`: faithful continuous algebra homomorphism `(Euc4 →L[ℝ] Euc4) → Matrix (Fin 4) (Fin 4) ℝ`.
2. `OutCorTangentTriv W`: continuous global tangent trivialization over open `W ⊆ M`, canonically
   inhabited on `M = Euc4` (`outCorTangentTriv_euc4`) and on any single smooth chart domain
   `e.source` (`outCorTangentTriv_of_chart`, e.g., `S⁴ \ {pt}` avoiding `stage3WhitneyObstacle`).
3. `outCor_cap_matches_collar_spinEven`: if `C : SmoothCap4D b` has `Set.range C.disc.core ⊆ W`
   and `Φ : U → W` is ANY smooth immersion matching `b.map` on `attachingRegion`, then the
   boundary Jacobian loop of `Φ` along `S¹ × {0}` is **spin-even** (`OutCorGL4LoopEven`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

/-! ## Section 1: CLM ↔ Matrix Bridge & Tangent Trivializations -/

/-- Matrix representation of `L : Euc4 →L[ℝ] Euc4` in the standard basis `outCorE4`. -/
def outCorCLMToMat4 (L : Euc4 →L[ℝ] Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (L (outCorE4 j)) i

lemma outCorEuc4_eq_sum_e4 (x : Euc4) : x = ∑ k : Fin 4, (x k) • outCorE4 k := by
  ext i
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, outCorE4]
  fin_cases i <;> simp

lemma outCorCLMToMat4_id : outCorCLMToMat4 (ContinuousLinearMap.id ℝ Euc4) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [outCorCLMToMat4, outCorE4]

lemma outCorCLMToMat4_comp (L₁ L₂ : Euc4 →L[ℝ] Euc4) :
    outCorCLMToMat4 (L₁.comp L₂) = outCorCLMToMat4 L₁ * outCorCLMToMat4 L₂ := by
  ext i j
  change (L₁ (L₂ (outCorE4 j))) i = ∑ k : Fin 4, (L₁ (outCorE4 k)) i * (L₂ (outCorE4 j)) k
  conv_lhs => rw [outCorEuc4_eq_sum_e4 (L₂ (outCorE4 j))]
  simp only [Fin.sum_univ_four, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma outCorCLMToMat4_mulVec (L : Euc4 →L[ℝ] Euc4) (x : Euc4) :
    WithLp.toLp 2 ((outCorCLMToMat4 L).mulVec x.ofLp) = L x := by
  ext i
  conv_rhs => rw [outCorEuc4_eq_sum_e4 x]
  simp only [Matrix.mulVec, dotProduct, outCorCLMToMat4, Fin.sum_univ_four, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma outCorCLMToMat4_det_ne_zero {L : Euc4 →L[ℝ] Euc4} (hL : Function.Bijective L) :
    (outCorCLMToMat4 L).det ≠ 0 := by
  let e : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective L.toLinearMap hL
  let L' : Euc4 →L[ℝ] Euc4 := e.symm.toLinearMap.toContinuousLinearMap
  have hcomp : L.comp L' = ContinuousLinearMap.id ℝ Euc4 :=
    ContinuousLinearMap.ext fun x => e.apply_symm_apply x
  have hm := congrArg (fun M => (outCorCLMToMat4 M).det) hcomp
  rw [outCorCLMToMat4_comp, outCorCLMToMat4_id, Matrix.det_mul, Matrix.det_one] at hm
  intro h0; rw [h0, zero_mul] at hm; exact zero_ne_one hm

lemma continuous_outCorCLMToMat4 : Continuous outCorCLMToMat4 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 (outCorE4 j)).continuous

/-- Continuous global trivialization of the tangent bundle `TM` over an open subset `W ⊆ M`. -/
structure OutCorTangentTriv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (W : Set M) where
  isOpen_W : IsOpen W
  triv : M → (Euc4 →L[ℝ] Euc4)
  bij_triv : ∀ x ∈ W, Function.Bijective (triv x)
  continuousOn_push : ∀ {U : Set Euc4} {f : Euc4 → M},
    IsOpen U → Set.MapsTo f U W → ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U →
    ContinuousOn (fun z => (triv (f z)).comp (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) U

/-- Every `Euc4` manifold trivially carries a global `OutCorTangentTriv Set.univ`. -/
def outCorTangentTriv_euc4 : OutCorTangentTriv (Set.univ : Set Euc4) where
  isOpen_W := isOpen_univ
  triv := fun _ => ContinuousLinearMap.id ℝ Euc4
  bij_triv := fun _ _ => Function.bijective_id
  continuousOn_push := fun hU _ hf => by
    have hcd : ContDiffOn ℝ ∞ _ _ := contMDiffOn_iff_contDiffOn.mp hf
    simpa [chartAt] using hcd.continuousOn_fderiv_of_isOpen hU (by simp)

/-- Every single smooth chart domain `e.source` (e.g., stereographic `S⁴ \ {pt}`) carries a
canonical `OutCorTangentTriv e.source`. -/
def outCorTangentTriv_of_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M) :
    OutCorTangentTriv e.source where
  isOpen_W := e.open_source
  triv := fun x => fderiv ℝ (e ∘ (chartAt Euc4 x).symm) (chartAt Euc4 x x)
  bij_triv := fun x hx => by
    let c := chartAt Euc4 x
    have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas x
    have h1d : DifferentiableAt ℝ (e ∘ c.symm) (c x) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
          (e.open_source.mem_nhds (by rw [c.left_inv (mem_chart_source Euc4 x)]; exact hx))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
            (c.open_target.mem_nhds (c.map_source (mem_chart_source Euc4 x)))))).differentiableAt (by simp)
    have h2d : DifferentiableAt ℝ (c ∘ e.symm) (e x) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_source.mem_nhds (by rw [e.left_inv hx]; exact mem_chart_source Euc4 x))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hx))))).differentiableAt (by simp)
    have hL : (fderiv ℝ (e ∘ c.symm) (c x)).comp (fderiv ℝ (c ∘ e.symm) (e x)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hce : (c ∘ e.symm) (e x) = c x := by simp [e.left_inv hx]
      have h1d' : DifferentiableAt ℝ (e ∘ c.symm) ((c ∘ e.symm) (e x)) := by rwa [hce]
      rw [← hce, ← fderiv_comp (e x) h1d' h2d]
      have hev : ((e ∘ c.symm) ∘ (c ∘ e.symm)) =ᶠ[𝓝 (e x)] id := by
        have ho := e.symm.continuousOn.isOpen_inter_preimage e.open_target c.open_source
        filter_upwards [ho.mem_nhds ⟨e.map_source hx,
          Set.mem_preimage.mpr (by rw [e.left_inv hx]; exact mem_chart_source Euc4 x)⟩] with y hy
        simp [c.left_inv hy.2, e.right_inv hy.1]
      rw [hev.fderiv_eq, fderiv_id]
    have hR : (fderiv ℝ (c ∘ e.symm) (e x)).comp (fderiv ℝ (e ∘ c.symm) (c x)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hec : (e ∘ c.symm) (c x) = e x := by simp [c.left_inv (mem_chart_source Euc4 x)]
      have h2d' : DifferentiableAt ℝ (c ∘ e.symm) ((e ∘ c.symm) (c x)) := by rwa [hec]
      rw [← hec, ← fderiv_comp (c x) h2d' h1d]
      have hev : ((c ∘ e.symm) ∘ (e ∘ c.symm)) =ᶠ[𝓝 (c x)] id := by
        have ho := c.symm.continuousOn.isOpen_inter_preimage c.open_target e.open_source
        filter_upwards [ho.mem_nhds ⟨c.map_source (mem_chart_source Euc4 x), by simpa [c] using hx⟩] with y hy
        simp [e.left_inv hy.2, c.right_inv hy.1]
      rw [hev.fderiv_eq, fderiv_id]
    exact ⟨Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hR; simpa using this,
      Function.RightInverse.surjective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hL; simpa using this⟩
  continuousOn_push := fun {U f} hU hmaps hf => by
    have hef : ContDiffOn ℝ ∞ (e ∘ f) U :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp hf hmaps)
    have hcongr : Set.EqOn (fun z => (fderiv ℝ (e ∘ (chartAt Euc4 (f z)).symm) (chartAt Euc4 (f z) (f z))).comp
        (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) (fun z => fderiv ℝ (e ∘ f) z) U := by
      intro z hz
      let c := chartAt Euc4 (f z)
      have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f z)
      have h1d : DifferentiableAt ℝ (e ∘ c.symm) (c (f z)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
            (e.open_source.mem_nhds (by rw [c.left_inv (mem_chart_source Euc4 (f z))]; exact hmaps hz))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
              (c.open_target.mem_nhds (c.map_source (mem_chart_source Euc4 (f z))))))).differentiableAt (by simp)
      have h2d : DifferentiableAt ℝ (c ∘ f) z :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source Euc4 (f z)))).comp
            z (hf.contMDiffAt (hU.mem_nhds hz)))).differentiableAt (by simp)
      change (fderiv ℝ (e ∘ c.symm) ((c ∘ f) z)).comp (fderiv ℝ (c ∘ f) z) = fderiv ℝ (e ∘ f) z
      rw [← fderiv_comp z h1d h2d]
      have hev : ((e ∘ c.symm) ∘ (c ∘ f)) =ᶠ[𝓝 z] (e ∘ f) := by
        have hfc : ContinuousAt f z := hf.continuousOn.continuousAt (hU.mem_nhds hz)
        filter_upwards [hfc.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source Euc4 (f z)))] with y hy
        simp [c.left_inv hy]
      exact hev.fderiv_eq
    exact (hef.continuousOn_fderiv_of_isOpen hU (by simp)).congr hcongr

/-! ## Section 2: Collar-Matching Spin-Parity Theorem -/

/-- Unit circle parametrization `t ↦ (cos(2πt), sin(2πt))`. -/
def outCorCirclePt (t : unitInterval) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

lemma outCorCirclePt_norm (t : unitInterval) : ‖outCorCirclePt t‖ = 1 := by
  have hsq : ‖outCorCirclePt t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [outCorCirclePt, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (outCorCirclePt t)]

/-- Circle `S¹ × {0} ⊂ Euc4`. -/
def outCorCircleEuc4 (t : unitInterval) : Euc4 :=
  euc2ProdToEuc4 (outCorCirclePt t, 0)

/-- Polar-frame rotation `diag(R(2πt), I₂) ∈ SO(4)`. -/
def outCorPolarRotMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![Real.cos θ, -Real.sin θ, 0, 0],
    ![Real.sin θ,  Real.cos θ, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

lemma outCorPolarRotMat_isSO4 (θ : ℝ) : OutCorIsSO4 (outCorPolarRotMat θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  constructor
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (simp [outCorPolarRotMat]; try nlinarith)
  · rw [outCor_det_fin4]; simp [outCorPolarRotMat]; linarith

/-- The double-winding loop `t ↦ diag(R(4πt), I₂)` is spin-even! -/
lemma outCorPolarRot_double_spinEven :
    OutCorGL4LoopEven (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t)) := by
  have hEq : OutCorGL4LoopEven (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t)) =
      OutCorSpinLoopEven (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t)) := by
    unfold OutCorGL4LoopEven outCorAlignDet
    have hd0 : 0 < (outCorPolarRotMat (4 * Real.pi * (0 : unitInterval))).det := by
      rw [(outCorPolarRotMat_isSO4 _).2]; exact one_pos
    simp only [hd0, ↓reduceIte]
    congr 1; funext t; exact outCorGramSchmidt4_eq_self (outCorPolarRotMat_isSO4 _)
  rw [hEq]
  let q (t : unitInterval) : OutCorUnitQuat :=
    ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0, 0], by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0, 0] : Euc4)‖ ^ 2 = 1 := by
        rw [outCorEuc4_norm_sq]; simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0, 0] : Euc4)]⟩
  let qbar (t : unitInterval) : OutCorUnitQuat :=
    ⟨outCorQuatConj (q t).1, by rw [norm_outCorQuatConj, (q t).2]⟩
  let α (t : unitInterval) : OutCorSpin4 := (q t, qbar t)
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
    · exact continuous_const
    · exact continuous_const
  have hαc : Continuous α := hqc.prodMk (Continuous.subtype_mk (continuous_outCorQuatConj.comp (continuous_subtype_val.comp hqc)) _)
  refine ⟨α, hαc, fun t => ?_, ?_⟩
  · have hcos : Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2 = Real.cos (4 * Real.pi * t) := by
      have := (Real.cos_two_mul' (2 * Real.pi * t)).symm; rwa [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at this
    have hsin : 2 * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) = Real.sin (4 * Real.pi * t) := by
      have := (Real.sin_two_mul (2 * Real.pi * t)).symm; rwa [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at this
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outCorSpin4Mat, α, q, qbar, outCorQuatMul, outCorQuatConj, outCorE4, outCorPolarRotMat] <;>
      (first | linear_combination hcs | linear_combination hcos | linear_combination hsin |
        linear_combination -hsin | ring)
  · ext i <;> fin_cases i <;> simp [α, q, qbar, outCorQuatConj, Real.cos_two_pi, Real.sin_two_pi]

private lemma outCor_continuous_matrix_inv {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 4) (Fin 4) ℝ} (hf : Continuous f) (hdet : ∀ x, (f x).det ≠ 0) :
    Continuous (fun x => (f x)⁻¹) := by
  have heq : (fun x => (f x)⁻¹) = fun x => (f x).det⁻¹ • (f x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hadj : Continuous (fun x => (f x).adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hrow : (fun x => (f x).adjugate i j) =
        fun x => Matrix.det (fun r c : Fin 4 => if r = j then Pi.single i (1 : ℝ) c else f x r c) := by
      funext x; rw [Matrix.adjugate_apply]; congr 1; ext r c
      by_cases h : r = j <;> simp [Matrix.updateRow_apply, h]
    rw [hrow]
    refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases h : r = j
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]; exact (continuous_apply c).comp ((continuous_apply r).comp hf)
  exact ((Continuous.matrix_det hf).inv₀ hdet).smul hadj

/-- **Collar-Matching Spin-Parity Theorem**:
If `C : SmoothCap4D b` has core inside a trivialized open set `W`, and `Φ : U → W` is ANY smooth
immersion on an open neighborhood `U` of `S¹ × {0}` agreeing with `b.map` on `attachingRegion`,
then the trivialized boundary Jacobian loop of `Φ` along `S¹ × {0}` is **spin-even**! -/
theorem outCor_cap_matches_collar_spinEven
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {W : Set M}
    (τ : OutCorTangentTriv W)
    (C : SmoothCap4D b) (hC_W : Set.range C.disc.core ⊆ W)
    {U : Set Euc4} {Φ : Euc4 → M}
    (hU : IsOpen U) (hCircle : ∀ t : unitInterval, outCorCircleEuc4 t ∈ U)
    (hMaps : Set.MapsTo Φ U W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_bdy : ∀ q : attachingRegion, Φ (handleToEuc4 q.1) = b.map q) :
    OutCorGL4LoopEven (fun t : unitInterval =>
      outCorCLMToMat4 ((τ.triv (Φ (outCorCircleEuc4 t))).comp
        (fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ Φ) (outCorCircleEuc4 t)))) := by
  let emb0 : ClosedD2 → Euc4 := fun u => euc2ProdToEuc4 (u.1, 0)
  let U_C : Set Euc4 := C.disc.extMap ⁻¹' W
  have hUC_open : IsOpen U_C := τ.isOpen_W.preimage C.disc.contMDiff_extMap.continuous
  have hUC_sub : ∀ u : ClosedD2, emb0 u ∈ U_C := fun u => by
    change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)) ∈ W
    rw [C.disc.extMap_eq]; exact hC_W ⟨u, rfl⟩
  let A_disk (u : ClosedD2) : Matrix (Fin 4) (Fin 4) ℝ :=
    outCorCLMToMat4 ((τ.triv (C.disc.extMap (emb0 u))).comp
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (emb0 u)) ∘ C.disc.extMap) (emb0 u)))
  have hAdisk_cont : Continuous A_disk := by
    have hpush := τ.continuousOn_push hUC_open (fun _ hz => hz) C.disc.contMDiff_extMap.contMDiffOn
    have hemb : Continuous emb0 := contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
    exact continuous_outCorCLMToMat4.comp (hpush.comp_continuous hemb hUC_sub)
  have hAdisk_det (u : ClosedD2) : (A_disk u).det ≠ 0 := by
    refine outCorCLMToMat4_det_ne_zero ((τ.bij_triv _ (hUC_sub u)).comp ?_)
    exact C.bij_fderiv (u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
  have hA_even : OutCorGL4LoopEven (fun t : unitInterval =>
      A_disk ⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩) :=
    outCorGL4LoopEven_of_disk hAdisk_cont hAdisk_det
  let B (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    outCorCLMToMat4 ((τ.triv (Φ (outCorCircleEuc4 t))).comp
      (fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ Φ) (outCorCircleEuc4 t)))
  let A (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    A_disk ⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩
  have hcircle_cont : Continuous outCorCircleEuc4 := by
    have hc : Continuous outCorCirclePt :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
        · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    exact contDiff_euc2ProdToEuc4.continuous.comp (hc.prodMk continuous_const)
  have hBc : Continuous B :=
    continuous_outCorCLMToMat4.comp ((τ.continuousOn_push hU hMaps hΦ_cd).comp_continuous hcircle_cont hCircle)
  have hBdet (t : unitInterval) : (B t).det ≠ 0 :=
    outCorCLMToMat4_det_ne_zero ((τ.bij_triv _ (hMaps (hCircle t))).comp (hΦ_bij _ (hCircle t)))
  have hAc : Continuous A := hAdisk_cont.comp (Continuous.subtype_mk (by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)) _)
  have hAdet (t : unitInterval) : (A t).det ≠ 0 := hAdisk_det _
  have hBl : B 1 = B 0 := by
    have h10 : outCorCircleEuc4 1 = outCorCircleEuc4 0 := by
      unfold outCorCircleEuc4 outCorCirclePt
      exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> simp [Real.cos_two_pi, Real.sin_two_pi]) rfl)
    dsimp only [B]; rw [h10]
  have hAl : A 1 = A 0 := by
    have h10 : (⟨outCorCirclePt 1, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm 1).le⟩ : ClosedD2) =
        ⟨outCorCirclePt 0, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm 0).le⟩ := by
      ext i; fin_cases i <;> simp [outCorCirclePt, Real.cos_two_pi, Real.sin_two_pi]
    dsimp only [A]; rw [h10]
  -- Compare derivatives of `C.disc.extMap` and `Φ` along the 3 attaching-region directions at `outCorCircleEuc4 t`.
  have hEq_pt (t : unitInterval) : C.disc.extMap (outCorCircleEuc4 t) = Φ (outCorCircleEuc4 t) := by
    let q : attachingRegion := ⟨(⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩,
      ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr (outCorCirclePt_norm t)⟩
    change C.disc.extMap (handleToEuc4 q.1) = Φ (handleToEuc4 q.1)
    rw [C.disc.extMap_eq, C.disc.agrees_boundary, hΦ_bdy]
  have hagree_dir (t : unitInterval) (γ : ℝ → Euc4) (v : Euc4)
      (hγ0 : γ 0 = outCorCircleEuc4 t) (hγd : HasDerivAt γ v 0)
      (hγatt : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ q : attachingRegion, γ s = handleToEuc4 q.1) :
      fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ C.disc.extMap) (outCorCircleEuc4 t) v =
      fderiv ℝ (chartAt Euc4 (Φ (outCorCircleEuc4 t)) ∘ Φ) (outCorCircleEuc4 t) v := by
    let c := chartAt Euc4 (Φ (outCorCircleEuc4 t))
    have h1d : DifferentiableAt ℝ (c ∘ C.disc.extMap) (outCorCircleEuc4 t) := by
      have hcd := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (by rw [hEq_pt]; exact mem_chart_source Euc4 _))).comp
          (outCorCircleEuc4 t) C.disc.contMDiff_extMap.contMDiffAt)
      exact hcd.differentiableAt (by simp)
    have h2d : DifferentiableAt ℝ (c ∘ Φ) (outCorCircleEuc4 t) := by
      have hcd := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp
          (outCorCircleEuc4 t) (hΦ_cd.contMDiffAt (hU.mem_nhds (hCircle t))))
      exact hcd.differentiableAt (by simp)
    have hd1 : HasDerivAt ((c ∘ C.disc.extMap) ∘ γ) (fderiv ℝ (c ∘ C.disc.extMap) (outCorCircleEuc4 t) v) 0 := by
      rw [← hγ0] at h1d ⊢; exact h1d.hasFDerivAt.comp_hasDerivAt 0 hγd
    have hd2 : HasDerivAt ((c ∘ Φ) ∘ γ) (fderiv ℝ (c ∘ Φ) (outCorCircleEuc4 t) v) 0 := by
      rw [← hγ0] at h2d ⊢; exact h2d.hasFDerivAt.comp_hasDerivAt 0 hγd
    have hev : ((c ∘ C.disc.extMap) ∘ γ) =ᶠ[𝓝 0] ((c ∘ Φ) ∘ γ) := by
      filter_upwards [hγatt] with s ⟨q, hq⟩
      simp only [Function.comp_apply, hq, C.disc.extMap_eq, C.disc.agrees_boundary, hΦ_bdy]
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  let Rpol (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := outCorPolarRotMat (2 * Real.pi * t)
  have hRpol_c : Continuous Rpol := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> (dsimp only [Rpol, outCorPolarRotMat]; fun_prop)
  have hcol_eq (t : unitInterval) (j : Fin 4) (hj : j ≠ 0) :
      outCorMatCol (A t * Rpol t) j = outCorMatCol (B t * Rpol t) j := by
    have hmul (L : Euc4 →L[ℝ] Euc4) : outCorMatCol (outCorCLMToMat4 L * Rpol t) j = L (outCorMatCol (Rpol t) j) := by
      rw [← outCorCLMToMat4_mulVec]; ext i
      simp [outCorMatCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    dsimp only [A, A_disk, B]
    rw [hmul, hmul, show emb0 ⟨outCorCirclePt t, _⟩ = outCorCircleEuc4 t from rfl, hEq_pt t]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    fin_cases j
    · exact (hj rfl).elim
    · refine hagree_dir t (fun s => euc2ProdToEuc4 (rotAngle2D s (outCorCirclePt t), 0))
        (outCorMatCol (Rpol t) 1) (by simp [outCorCircleEuc4, rotAngle2D_zero]) ?_ ?_
      · have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 =>
            (euc2ProdToEuc4 (rotAngle2D s (outCorCirclePt t), 0)) i) (outCorMatCol (Rpol t) 1).ofLp 0 := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · change HasDerivAt (fun s => Real.cos s * Real.cos (2 * Real.pi * t) -
              Real.sin s * Real.sin (2 * Real.pi * t)) (-Real.sin (2 * Real.pi * t)) 0
            convert ((Real.hasDerivAt_cos 0).mul_const _).sub ((Real.hasDerivAt_sin 0).mul_const _) using 1; simp
          · change HasDerivAt (fun s => Real.sin s * Real.cos (2 * Real.pi * t) +
              Real.cos s * Real.sin (2 * Real.pi * t)) (Real.cos (2 * Real.pi * t)) 0
            convert ((Real.hasDerivAt_sin 0).mul_const _).add ((Real.hasDerivAt_cos 0).mul_const _) using 1; simp
          · simpa [euc2ProdToEuc4, mkEuc4, outCorMatCol, Rpol, outCorPolarRotMat] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
          · simpa [euc2ProdToEuc4, mkEuc4, outCorMatCol, Rpol, outCorPolarRotMat] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi)
      · refine Filter.Eventually.of_forall fun s => ?_
        have hn : ‖rotAngle2D s (outCorCirclePt t)‖ = 1 := by rw [norm_rotAngle2D, outCorCirclePt_norm]
        exact ⟨⟨(⟨_, mem_closedBall_zero_iff.mpr hn.le⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
          mem_sphere_zero_iff_norm.mpr hn⟩, rfl⟩
    · refine hagree_dir t (fun s => euc2ProdToEuc4 (outCorCirclePt t, WithLp.toLp 2 ![s, 0]))
        (outCorMatCol (Rpol t) 2) (by ext i; fin_cases i <;> simp [outCorCircleEuc4, euc2ProdToEuc4, mkEuc4]) ?_ ?_
      · have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 =>
            (euc2ProdToEuc4 (outCorCirclePt t, WithLp.toLp 2 ![s, 0])) i) (outCorMatCol (Rpol t) 2).ofLp 0 := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4, outCorMatCol, Rpol, outCorPolarRotMat, hasDerivAt_const]
          exact hasDerivAt_id (0 : ℝ)
        exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi)
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
        have hsn : ‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ≤ 1 := by
          have h1 : |s| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
          have hsq : ‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ^ 2 = s ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![s, 0] : Euc 2), (abs_lt.mp h1).1, (abs_lt.mp h1).2]
        exact ⟨⟨(⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩,
          ⟨_, mem_closedBall_zero_iff.mpr hsn⟩), mem_sphere_zero_iff_norm.mpr (outCorCirclePt_norm t)⟩, rfl⟩
    · refine hagree_dir t (fun s => euc2ProdToEuc4 (outCorCirclePt t, WithLp.toLp 2 ![0, s]))
        (outCorMatCol (Rpol t) 3) (by ext i; fin_cases i <;> simp [outCorCircleEuc4, euc2ProdToEuc4, mkEuc4]) ?_ ?_
      · have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 =>
            (euc2ProdToEuc4 (outCorCirclePt t, WithLp.toLp 2 ![0, s])) i) (outCorMatCol (Rpol t) 3).ofLp 0 := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4, outCorMatCol, Rpol, outCorPolarRotMat, hasDerivAt_const]
          exact hasDerivAt_id (0 : ℝ)
        exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi)
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
        have hsn : ‖(WithLp.toLp 2 ![0, s] : Euc 2)‖ ≤ 1 := by
          have h1 : |s| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
          have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc 2)‖ ^ 2 = s ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Euc 2), (abs_lt.mp h1).1, (abs_lt.mp h1).2]
        exact ⟨⟨(⟨outCorCirclePt t, mem_closedBall_zero_iff.mpr (outCorCirclePt_norm t).le⟩,
          ⟨_, mem_closedBall_zero_iff.mpr hsn⟩), mem_sphere_zero_iff_norm.mpr (outCorCirclePt_norm t)⟩, rfl⟩
  -- Form `K t := (Rpol t)ᵀ * (B t)⁻¹ * A t * Rpol t` (fixing columns `1, 2, 3`) and homotope to `diag(±1, 1, 1, 1)`!
  let K (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := (Rpol t).transpose * ((B t)⁻¹ * A t) * Rpol t
  have hBinv_c : Continuous (fun t => (B t)⁻¹) := outCor_continuous_matrix_inv hBc hBdet
  have hRpolT_c : Continuous (fun t => (Rpol t).transpose) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_apply j).comp hRpol_c)
  have hKc : Continuous K := (hRpolT_c.matrix_mul (hBinv_c.matrix_mul hAc)).matrix_mul hRpol_c
  have hKdet (t : unitInterval) : (K t).det ≠ 0 := by
    dsimp only [K]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (outCorPolarRotMat_isSO4 _).2, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (inv_ne_zero (hBdet t)) (hAdet t))) one_ne_zero
  have hK_col (t : unitInterval) (j : Fin 4) (hj : j ≠ 0) : outCorMatCol (K t) j = outCorE4 j := by
    have hmul : B t * Rpol t * K t = A t * Rpol t := by
      simp only [K, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Rpol t) (Rpol t).transpose, outCorIsSO4_mul_transpose (outCorPolarRotMat_isSO4 _),
        Matrix.one_mul, ← Matrix.mul_assoc (B t), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hBdet t)),
        Matrix.one_mul]
    have hcol : (B t * Rpol t).mulVec (outCorMatCol (K t) j).ofLp = (B t * Rpol t).mulVec (outCorE4 j).ofLp := by
      have h1 : WithLp.toLp 2 ((B t * Rpol t).mulVec (outCorMatCol (K t) j).ofLp) = outCorMatCol (B t * Rpol t * K t) j := by
        ext i; simp [outCorMatCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have h2 : WithLp.toLp 2 ((B t * Rpol t).mulVec (outCorE4 j).ofLp) = outCorMatCol (B t * Rpol t) j := by
        ext i; simp [outCorMatCol, outCorE4, Matrix.mulVec, dotProduct]
      have h3 : WithLp.toLp 2 ((B t * Rpol t).mulVec (outCorMatCol (K t) j).ofLp) =
          WithLp.toLp 2 ((B t * Rpol t).mulVec (outCorE4 j).ofLp) := by
        rw [h1, h2, hmul, hcol_eq t j hj]
      exact congrArg WithLp.ofLp h3
    have hBR_det : (B t * Rpol t).det ≠ 0 := by rw [Matrix.det_mul, (outCorPolarRotMat_isSO4 _).2, mul_one]; exact hBdet t
    have hinv := congrArg (fun v => (B t * Rpol t)⁻¹.mulVec v) hcol
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBR_det),
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    exact congrArg (WithLp.toLp 2) hinv
  have hKdet_eq (t : unitInterval) : (K t).det = K t 0 0 := by
    have hc1 (i : Fin 4) : K t i 1 = if i = 1 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col t 1 (by decide))
    have hc2 (i : Fin 4) : K t i 2 = if i = 2 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col t 2 (by decide))
    have hc3 (i : Fin 4) : K t i 3 = if i = 3 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col t 3 (by decide))
    rw [outCor_det_fin4]; simp [hc1, hc2, hc3]
  let D_eps : Matrix (Fin 4) (Fin 4) ℝ := if 0 < (K 0).det then 1 else outCorRefl0
  let H_Q (q : unitInterval × unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    Rpol q.2 * ((1 - (q.1 : ℝ)) • K q.2 + (q.1 : ℝ) • D_eps) * (Rpol q.2).transpose
  have hHQ_c : Continuous H_Q :=
    ((hRpol_c.comp continuous_snd).matrix_mul
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hKc.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))).matrix_mul (hRpolT_c.comp continuous_snd)
  have hHQ_det (q : unitInterval × unitInterval) : (H_Q q).det ≠ 0 := by
    dsimp only [H_Q]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (outCorPolarRotMat_isSO4 _).2, one_mul, mul_one]
    have hc1 (i : Fin 4) : K q.2 i 1 = if i = 1 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col q.2 1 (by decide))
    have hc2 (i : Fin 4) : K q.2 i 2 = if i = 2 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col q.2 2 (by decide))
    have hc3 (i : Fin 4) : K q.2 i 3 = if i = 3 then 1 else 0 := congrArg (fun v : Euc4 => v i) (hK_col q.2 3 (by decide))
    by_cases hpos : 0 < (K 0).det
    · have hkt : 0 < K q.2 0 0 := by rw [← hKdet_eq]; exact (outCor_det_const_sign hKc hKdet 0 q.2).mp hpos
      have hval : 0 < (1 - (q.1 : ℝ)) * K q.2 0 0 + (q.1 : ℝ) := by
        by_cases h0 : (q.1 : ℝ) = 0; · rw [h0]; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [q.1.2.2]) hkt.le)
            (lt_of_le_of_ne q.1.2.1 (Ne.symm h0))
      have hdet_eq : ((1 - (q.1 : ℝ)) • K q.2 + (q.1 : ℝ) • D_eps).det = (1 - (q.1 : ℝ)) * K q.2 0 0 + (q.1 : ℝ) := by
        rw [outCor_det_fin4]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D_eps, hpos, ↓reduceIte, hc1, hc2, hc3]
        simp
      rw [hdet_eq]; exact hval.ne'
    · have hkt : K q.2 0 0 < 0 := by
        rw [← hKdet_eq]; exact lt_of_le_of_ne (not_lt.mp fun hp => hpos ((outCor_det_const_sign hKc hKdet 0 q.2).mpr hp)) (hKdet q.2)
      have hval : (1 - (q.1 : ℝ)) * K q.2 0 0 - (q.1 : ℝ) < 0 := by
        by_cases h0 : (q.1 : ℝ) = 0; · rw [h0]; linarith
        · have : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm h0)
          nlinarith [q.1.2.2]
      have hdet_eq : ((1 - (q.1 : ℝ)) • K q.2 + (q.1 : ℝ) • D_eps).det = (1 - (q.1 : ℝ)) * K q.2 0 0 - (q.1 : ℝ) := by
        rw [outCor_det_fin4]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D_eps, hpos, ↓reduceIte, hc1, hc2, hc3]
        simp [outCorRefl0]; ring
      rw [hdet_eq]; exact hval.ne
  have hR10 : Rpol 1 = Rpol 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rpol, outCorPolarRotMat, Real.cos_two_pi, Real.sin_two_pi]
  have hK10 : K 1 = K 0 := by dsimp only [K]; rw [hR10, hBl, hAl]
  have hHQ_loop (s : unitInterval) : H_Q (s, 1) = H_Q (s, 0) := by dsimp only [H_Q]; rw [hR10, hK10]
  have hHQ_1_even : OutCorGL4LoopEven (fun t => H_Q (1, t)) := by
    by_cases hpos : 0 < (K 0).det
    · have heq : (fun t => H_Q (1, t)) = fun _ => 1 := by
        funext t
        have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        simp only [H_Q, D_eps, hpos, ↓reduceIte, h1, sub_self, zero_smul, zero_add,
          one_smul, Matrix.mul_one]
        exact outCorIsSO4_mul_transpose (outCorPolarRotMat_isSO4 _)
      have h1SO : OutCorIsSO4 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        rw [← outCorSpin4Mat_one]; exact outCorSpin4Mat_isSO4 outCorSpin4One
      rw [heq]; unfold OutCorGL4LoopEven outCorAlignDet
      simp only [Matrix.det_one, one_pos, ↓reduceIte, outCorGramSchmidt4_eq_self h1SO]
      exact ⟨fun _ => outCorSpin4One, continuous_const, fun _ => outCorSpin4Mat_one, rfl⟩
    · have heq : (fun t : unitInterval => H_Q (1, t)) = fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t) * outCorRefl0 := by
        funext t
        have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        simp only [H_Q, D_eps, hpos, ↓reduceIte, h1, sub_self, zero_smul, zero_add, one_smul]
        have hcos : Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2 = Real.cos (4 * Real.pi * t) := by
          have := (Real.cos_two_mul' (2 * Real.pi * t)).symm; rwa [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at this
        have hsin : 2 * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) = Real.sin (4 * Real.pi * t) := by
          have := (Real.sin_two_mul (2 * Real.pi * t)).symm; rwa [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at this
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          simp [Rpol, outCorPolarRotMat, outCorRefl0] <;>
          (first | linear_combination -hcos | linear_combination hcos | linear_combination -hsin)
      rw [heq]
      have hAlEq : outCorAlignDet (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t) * outCorRefl0) =
          fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t) := by
        funext t; unfold outCorAlignDet
        have hd : ¬ (0 < (outCorPolarRotMat (4 * Real.pi * (0 : unitInterval)) * outCorRefl0).det) := by
          rw [Matrix.det_mul, (outCorPolarRotMat_isSO4 _).2, outCorRefl0_det]; norm_num
        simp only [hd, ↓reduceIte, Matrix.mul_assoc, outCorRefl0_mul_self, Matrix.mul_one]
      have hEv : OutCorGL4LoopEven (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t) * outCorRefl0) =
          OutCorGL4LoopEven (fun t : unitInterval => outCorPolarRotMat (4 * Real.pi * t)) := by
        unfold OutCorGL4LoopEven; rw [hAlEq]; congr 1; funext t; unfold outCorAlignDet
        have hd0 : 0 < (outCorPolarRotMat (4 * Real.pi * (0 : unitInterval))).det := by
          rw [(outCorPolarRotMat_isSO4 _).2]; exact one_pos
        simp only [hd0, ↓reduceIte]
      rw [hEv]; exact outCorPolarRot_double_spinEven
  have hQ0_even : OutCorGL4LoopEven (fun t => (B t)⁻¹ * A t) := by
    have h0eq : (fun t => H_Q (0, t)) = fun t => (B t)⁻¹ * A t := by
      funext t
      have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      simp only [H_Q, K, h0, sub_zero, one_smul, zero_smul, add_zero, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Rpol t) (Rpol t).transpose, outCorIsSO4_mul_transpose (outCorPolarRotMat_isSO4 _),
        Matrix.one_mul, Matrix.mul_one]
    rw [← h0eq]; exact (outCorGL4LoopEven_homotopy hHQ_c hHQ_det hHQ_loop).mpr hHQ_1_even
  have hprod : (fun t => B t * ((B t)⁻¹ * A t)) = A := by
    funext t; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hBdet t)), Matrix.one_mul]
  have hmul := outCorGL4LoopEven_mul hBc hBdet hBl (hBinv_c.matrix_mul hAc)
    (fun t => by rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact mul_ne_zero (inv_ne_zero (hBdet t)) (hAdet t))
    (by simp [hBl, hAl])
  rw [hprod] at hmul
  exact (hmul.mp hA_even).mpr hQ0_even

#print axioms outCorTangentTriv_euc4
#print axioms outCorTangentTriv_of_chart
#print axioms outCor_cap_matches_collar_spinEven

end Poincare4DModern.Core
