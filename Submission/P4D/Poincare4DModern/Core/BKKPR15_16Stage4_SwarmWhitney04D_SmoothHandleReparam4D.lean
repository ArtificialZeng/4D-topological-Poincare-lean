import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04C_IteratedTubing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04D — lens → `StandardHandle` reparametrisation of A4's Whitney discs

Item 3 of `SWARM_STAGE4_REPORT.md` §00.2, first half. A4's Whitney disc
`W : FramedWhitneyDiscOnCollar4D` is a map `Ψ_W` on a thickening of the parabola lens, smooth only
there. The obligation needs a `CInfFramedDisc` on `StandardHandle = D² × D²` with a GLOBALLY smooth
`extMap`, plus `whitney_bij_fderiv` at every handle point, `whitney_dp_open`, `whitney_finite_dp`,
and a framed boundary `b_W k` typed for the full obstacle `stage3WhitneyObstacle P A.F`.

Construction (all compiled, no hypotheses beyond A4's output):
- the Whitney disc is A4's disc on the inner lens disc of level `κ`:
  `(x, w) ↦ Ψ_W (σ w₀, L(κ x)₀, L(κ x)₁, σ w₁)`, `L = lensInnerMap ε`;
- global smoothness: a tight radial squash `swarmW04DSqR a τ` is the identity on `‖x‖ ≤ a` (with
  `a > 1`) and keeps `κ • x` in the unit disc (`κ² a² (1+τ) ≤ 1`). A second squash keeps the normal
  offset below `r_W`. Near the handle both squashes are the identity, so derivatives there are those
  of the unsquashed map;
- `whitney_bij_fderiv`: chain rule (`swarmW04D_bij_comp`) through `Ψ_W` (A4's `bij_fderiv_Ψ`),
  the coordinate permutation `swarmW04DPerm`, `lensInnerMap_bijective_fderiv`, and the normal scaling;
- local injectivity: inverse function theorem;
- embedded boundary circle: `κ` avoids the finitely many levels of A4's double points
  (`core_finite_dp`, `swarmW04D_exists_kappa`). `E₀` is then injective on the core circle, hence on a
  thickening (`exists_open_nhds_injOn_of_compact_immersion`), and the normal scale `σ` is chosen
  below that thickening;
- `whitney_dp_open`, `whitney_finite_dp`: from the choice of `κ` and `core_finite_dp`;
- **boundary typed for the full obstacle**: `κ` also avoids the finitely many levels where A4's
  core meets `Z = ⋃ F'_i.core` (Module 04's `inner_finite`). The thickened boundary circle then
  misses the closed set `Z` (compactness), which gives `b_W : FramedDiskBoundary M
  (stage3WhitneyObstacle P A.F)`.

Exported (all `[propext, Classical.choice, Quot.sound]`):
- `swarmW04D_exists_reparam` (any A4 Whitney disc, any closed `Z` with finitely many core hits);
- `SwarmW04BCleanFamily.exists_reparam` (the actual Casson family at piece radii): `b_W` for the full
  obstacle, `D : CInfFramedDisc` with the same boundary map, `stage4PieceRadius_A3`-small, with
  `whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp`, transversality of `D.core` to every
  `F'` core, and finitely many `F'` hits;
- helpers: `swarmW04DSq`, `swarmW04DSqR`, `swarmW04DPerm`, `swarmW04D_bij_comp`, `swarmW04DScale`,
  `swarmW04D_exists_kappa`, `swarmW04DBoundaryUnion`.

NOT done here (honest gaps):
- `D`'s thickening still meets the `F'` cores at the finitely many transverse hits. They must be
  tubed into `G'` push-offs with Module 04C's `swarmW04CMultiTube`. That needs
  `SmoothPipeTubingData` (pipe chart along an arc in `F'_i` plus local normal form), which is not
  built. So `whitney k` and the unconditional `Stage3CleanDualOutput` are NOT produced;
- `outerCollar` (`OuterWhitneyCollar4D` from the inner level-`κ` circle to the lens boundary,
  `pair_in_collar`). A4's core may have double points between level `κ` and the lens boundary
  unless `κ` is above all of them. Choosing `κ₂` close to `1 - ε²/4` handles the inner disc, but
  the band between the inner disc and the lens boundary is not analysed;
- `SwarmW06SmoothingHomeo` for the collar's model obstacle.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section TightSquash

/-- Smooth radial squash with tolerance `τ`: the identity on the closed unit disc, with image in
`{‖w‖² ≤ 1 + τ}`. (`swarmW04CSq` is the case `τ = 1`.) -/
def swarmW04DSq (τ : ℝ) (w : Euc 2) : Euc 2 :=
  (1 / Real.sqrt (1 + Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) * (‖w‖ ^ 2 - 1))) • w

lemma swarmW04D_sq_den_ge_one {τ : ℝ} (hτ : 0 < τ) (w : Euc 2) :
    1 ≤ 1 + Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) * (‖w‖ ^ 2 - 1) := by
  by_cases h : ‖w‖ ^ 2 ≤ 1
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le),
      zero_mul, add_zero]
  · push Not at h
    have := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - 1) / τ)
    nlinarith

lemma swarmW04D_sq_eq {τ : ℝ} (hτ : 0 < τ) {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    swarmW04DSq τ w = w := by
  unfold swarmW04DSq
  have ht1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le),
    zero_mul, add_zero, Real.sqrt_one, div_one, one_smul]

lemma swarmW04D_sq_normSq_le {τ : ℝ} (hτ : 0 < τ) (w : Euc 2) :
    ‖swarmW04DSq τ w‖ ^ 2 ≤ 1 + τ := by
  unfold swarmW04DSq
  have hden_ge := swarmW04D_sq_den_ge_one hτ w
  have hsq_pos : 0 < Real.sqrt (1 + Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) * (‖w‖ ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hsq_pos), mul_pow,
    one_div, inv_pow, Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
  by_cases h : ‖w‖ ^ 2 ≤ 1 + τ
  · nlinarith
  · push Not at h
    have hφ1 : Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hτ]; linarith)
    rw [hφ1]; nlinarith

lemma swarmW04D_contDiff_sq {τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ ∞ (swarmW04DSq τ) := by
  unfold swarmW04DSq
  have ht : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
    have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
      funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hφ : ContDiff ℝ ∞ (fun w : Euc 2 => Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ)) :=
    Real.smoothTransition.contDiff.comp ((ht.sub contDiff_const).div_const τ)
  have hrad : ContDiff ℝ ∞
      (fun w : Euc 2 => 1 + Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) * (‖w‖ ^ 2 - 1)) :=
    contDiff_const.add (hφ.mul (ht.sub contDiff_const))
  have hpos : ∀ w : Euc 2,
      1 + Real.smoothTransition ((‖w‖ ^ 2 - 1) / τ) * (‖w‖ ^ 2 - 1) ≠ 0 :=
    fun w => by linarith [swarmW04D_sq_den_ge_one hτ w]
  exact (contDiff_const.div (hrad.sqrt hpos) fun w =>
    (Real.sqrt_pos.mpr (by linarith [swarmW04D_sq_den_ge_one hτ w])).ne').smul contDiff_id

/-- The squash rescaled to radius `a`: the identity on `‖x‖ ≤ a`, image in `‖·‖² ≤ a²(1+τ)`. -/
def swarmW04DSqR (a τ : ℝ) (x : Euc 2) : Euc 2 := a • swarmW04DSq τ (a⁻¹ • x)

lemma swarmW04D_sqR_eq {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) {x : Euc 2} (hx : ‖x‖ ≤ a) :
    swarmW04DSqR a τ x = x := by
  unfold swarmW04DSqR
  have h : ‖a⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha, mul_one]
    exact hx
  rw [swarmW04D_sq_eq hτ h, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma swarmW04D_sqR_normSq_le {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (x : Euc 2) :
    ‖swarmW04DSqR a τ x‖ ^ 2 ≤ a ^ 2 * (1 + τ) := by
  unfold swarmW04DSqR
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  exact mul_le_mul_of_nonneg_left (swarmW04D_sq_normSq_le hτ _) (by positivity)

lemma swarmW04D_contDiff_sqR {a τ : ℝ} (hτ : 0 < τ) : ContDiff ℝ ∞ (swarmW04DSqR a τ) :=
  ((swarmW04D_contDiff_sq hτ).comp (contDiff_id.const_smul a⁻¹)).const_smul a

end TightSquash

section Perm

/-- `(p, v) ↦ (v₀, p₀, p₁, v₁)`: the lens coordinates of A4's Whitney disc are the middle two,
the normal framing coordinates are the outer two. -/
def swarmW04DPermLin : (Euc 2 × Euc 2) ≃ₗ[ℝ] Euc4 where
  toFun q := WithLp.toLp 2 ![q.2 0, q.1 0, q.1 1, q.2 1]
  invFun z := (WithLp.toLp 2 ![z 1, z 2], WithLp.toLp 2 ![z 0, z 3])
  left_inv q := by
    apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  right_inv z := by
    ext i; fin_cases i <;> rfl
  map_add' q₁ q₂ := by
    ext i; fin_cases i <;> rfl
  map_smul' c q := by
    ext i; fin_cases i <;> rfl

/-- `swarmW04DPermLin` as a continuous linear equivalence. -/
def swarmW04DPerm : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 := swarmW04DPermLin.toContinuousLinearEquiv

lemma swarmW04DPerm_apply (p v : Euc 2) :
    swarmW04DPerm (p, v) = WithLp.toLp 2 ![v 0, p 0, p 1, v 1] := rfl

lemma swarmW04D_norm_perm_zero_left (v : Euc 2) : ‖swarmW04DPerm (0, v)‖ = ‖v‖ := by
  have hsq : ‖swarmW04DPerm (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [swarmW04DPerm_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma swarmW04D_perm_lens_mem {p : Euc 2} (hp : p ∈ parabLens2D) :
    swarmW04DPerm (p, 0) ∈ parabLens4D := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [swarmW04DPerm_apply] <;> first | assumption | linarith

end Perm

section Bij

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Bijective chart derivatives are preserved by precomposition with a Euclidean map with
bijective derivative. -/
lemma swarmW04D_bij_comp {F : Euc4 → M} {G : Euc4 → Euc4} {z : Euc4}
    (hF : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F (G z))
    (hFb : Function.Bijective (fderiv ℝ (chartAt Euc4 (F (G z)) ∘ F) (G z)))
    (hG : DifferentiableAt ℝ G z) (hGb : Function.Bijective (fderiv ℝ G z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((F ∘ G) z) ∘ (F ∘ G)) z) := by
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F (G z))) (F (G z)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F (G z)))).contMDiffAt
      ((chartAt Euc4 (F (G z))).open_source.mem_nhds (mem_chart_source Euc4 (F (G z))))
  have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (F (G z)) ∘ F) (G z) :=
    contMDiffAt_iff_contDiffAt.mp (hch.comp (G z) hF)
  have hd : DifferentiableAt ℝ (chartAt Euc4 (F (G z)) ∘ F) (G z) :=
    hcd.differentiableAt (by simp)
  have heq : (chartAt Euc4 ((F ∘ G) z) : M → Euc4) ∘ (F ∘ G) =
      ((chartAt Euc4 (F (G z)) : M → Euc4) ∘ F) ∘ G := rfl
  rw [heq, fderiv_comp z hd hG, ContinuousLinearMap.coe_comp]
  exact hFb.comp hGb

end Bij

section Lam

/-- The lens map of the reparametrisation: `(x, v) ↦ (v₀, L(κ x), v₁)` with `L = lensInnerMap ε`,
squashed so that it is globally smooth and stays in the domain of A4's disc. -/
def swarmW04DLam (ε κ a τ σ₀ : ℝ) (z : Euc4) : Euc4 :=
  swarmW04DPerm (lensInnerMap ε (κ • swarmW04DSqR a τ (euc4ToEuc2Prod z).1),
    σ₀ • swarmW04CSq (σ₀⁻¹ • (euc4ToEuc2Prod z).2))

/-- Its unsquashed form, valid near the handle. -/
def swarmW04DLamLin (ε κ : ℝ) (z : Euc4) : Euc4 :=
  swarmW04DPerm (lensInnerMap ε (κ • (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)

/-- Standing parameter conditions. -/
structure SwarmW04DParams (ε κ a τ σ₀ : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 4
  κ_pos : 0 < κ
  κ_lt : κ < 1
  a_gt : 1 < a
  τ_pos : 0 < τ
  fit : κ ^ 2 * (a ^ 2 * (1 + τ)) ≤ 1
  σ₀_pos : 0 < σ₀

variable {ε κ a τ σ₀ : ℝ}

lemma SwarmW04DParams.arg_norm_le (hP : SwarmW04DParams ε κ a τ σ₀) (x : Euc 2) :
    ‖κ • swarmW04DSqR a τ x‖ ≤ 1 := by
  have h := swarmW04D_sqR_normSq_le (lt_trans zero_lt_one hP.a_gt) hP.τ_pos x
  have h2 : ‖κ • swarmW04DSqR a τ x‖ ^ 2 ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hP.κ_pos, mul_pow]
    calc κ ^ 2 * ‖swarmW04DSqR a τ x‖ ^ 2 ≤ κ ^ 2 * (a ^ 2 * (1 + τ)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg κ)
      _ ≤ 1 := hP.fit
  nlinarith [norm_nonneg (κ • swarmW04DSqR a τ x)]

lemma swarmW04D_lens_dom {u : Euc 2} (hε : 0 < ε) (hε1 : ε < 1) (hu : ‖u‖ ≤ 1) :
    u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1 ∧ u 0 ^ 2 ≤ 1 := by
  have hsq : u 0 ^ 2 ≤ 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    nlinarith [sq_nonneg (u 1), norm_nonneg u]
  refine ⟨by nlinarith, ?_, hsq⟩
  have h1 : (1 - ε) ^ 2 < 1 := by nlinarith
  calc ((1 - ε) * u 0) ^ 2 = (1 - ε) ^ 2 * u 0 ^ 2 := by ring
    _ ≤ (1 - ε) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ < 1 := by linarith

lemma swarmW04D_contDiff_lam (hP : SwarmW04DParams ε κ a τ σ₀) :
    ContDiff ℝ ∞ (swarmW04DLam ε κ a τ σ₀) := by
  unfold swarmW04DLam
  have hin : ContDiff ℝ ∞ (fun z : Euc4 => κ • swarmW04DSqR a τ (euc4ToEuc2Prod z).1) :=
    ((swarmW04D_contDiff_sqR hP.τ_pos).comp swarmW04C_contDiff_fst).const_smul κ
  have hL : ContDiff ℝ ∞ (fun z : Euc4 =>
      lensInnerMap ε (κ • swarmW04DSqR a τ (euc4ToEuc2Prod z).1)) :=
    (lensInnerMap_contDiffOn hP.ε_pos).comp_contDiff hin fun z =>
      (swarmW04D_lens_dom hP.ε_pos (by linarith [hP.ε_lt]) (hP.arg_norm_le _)).1
  have hv : ContDiff ℝ ∞ (fun z : Euc4 => σ₀ • swarmW04CSq (σ₀⁻¹ • (euc4ToEuc2Prod z).2)) :=
    (swarmW04C_contDiff_sq.comp (swarmW04C_contDiff_snd.const_smul σ₀⁻¹)).const_smul σ₀
  exact swarmW04DPerm.contDiff.comp (hL.prodMk hv)

/-- The open region where the squashes are the identity. -/
def swarmW04DOmega (a σ₀ : ℝ) : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ < a ∧ ‖(euc4ToEuc2Prod z).2‖ < σ₀}

lemma swarmW04D_isOpen_omega (a σ₀ : ℝ) : IsOpen (swarmW04DOmega a σ₀) :=
  (isOpen_lt swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
    (isOpen_lt swarmW04C_contDiff_snd.continuous.norm continuous_const)

lemma swarmW04D_lam_eq_lin (hP : SwarmW04DParams ε κ a τ σ₀) {z : Euc4}
    (hz : z ∈ swarmW04DOmega a σ₀) : swarmW04DLam ε κ a τ σ₀ z = swarmW04DLamLin ε κ z := by
  unfold swarmW04DLam swarmW04DLamLin
  have ha : 0 < a := lt_trans zero_lt_one hP.a_gt
  rw [swarmW04D_sqR_eq ha hP.τ_pos hz.1.le]
  have hv : ‖σ₀⁻¹ • (euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hP.σ₀_pos, inv_mul_le_iff₀ hP.σ₀_pos,
      mul_one]
    exact hz.2.le
  rw [swarmW04C_sq_eq hv, smul_smul, mul_inv_cancel₀ hP.σ₀_pos.ne', one_smul]

lemma swarmW04D_lam_eventuallyEq (hP : SwarmW04DParams ε κ a τ σ₀) {z : Euc4}
    (hz : z ∈ swarmW04DOmega a σ₀) :
    swarmW04DLam ε κ a τ σ₀ =ᶠ[𝓝 z] swarmW04DLamLin ε κ :=
  Filter.eventually_of_mem ((swarmW04D_isOpen_omega a σ₀).mem_nhds hz) fun _ hq =>
    swarmW04D_lam_eq_lin hP hq

lemma swarmW04D_lamLin_hasFDerivAt (hP : SwarmW04DParams ε κ a τ σ₀) {z : Euc4}
    (hz : ‖κ • (euc4ToEuc2Prod z).1‖ < 1) :
    HasFDerivAt (swarmW04DLamLin ε κ)
      ((swarmW04DPerm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((((fderiv ℝ (lensInnerMap ε) (κ • (euc4ToEuc2Prod z).1)).comp
          (κ • ContinuousLinearMap.id ℝ (Euc 2))).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
            (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z := by
  have hdom := swarmW04D_lens_dom hP.ε_pos (by linarith [hP.ε_lt]) hz.le
  have hLd : DifferentiableAt ℝ (lensInnerMap ε) (κ • (euc4ToEuc2Prod z).1) := by
    have hopen : IsOpen {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const
    exact ((lensInnerMap_contDiffOn hP.ε_pos).contDiffAt (hopen.mem_nhds hdom.1)).differentiableAt
      (by simp)
  have hsm : HasFDerivAt (fun x : Euc 2 => κ • x) (κ • ContinuousLinearMap.id ℝ (Euc 2))
      (euc4ToEuc2Prod z).1 := (hasFDerivAt_id _).const_smul κ
  have h1 : HasFDerivAt (fun x : Euc 2 => lensInnerMap ε (κ • x))
      ((fderiv ℝ (lensInnerMap ε) (κ • (euc4ToEuc2Prod z).1)).comp
        (κ • ContinuousLinearMap.id ℝ (Euc 2))) (euc4ToEuc2Prod z).1 :=
    hLd.hasFDerivAt.comp _ hsm
  have h2 := HasFDerivAt.prodMap (euc4ToEuc2Prod z) h1 (hasFDerivAt_id (euc4ToEuc2Prod z).2)
  have h3 := h2.comp z (euc4ProdCLE.hasFDerivAt (x := z))
  exact swarmW04DPerm.hasFDerivAt.comp z h3

lemma swarmW04D_lamLin_bij (hP : SwarmW04DParams ε κ a τ σ₀) {z : Euc4}
    (hz : ‖κ • (euc4ToEuc2Prod z).1‖ < 1) :
    DifferentiableAt ℝ (swarmW04DLamLin ε κ) z ∧
      Function.Bijective (fderiv ℝ (swarmW04DLamLin ε κ) z) := by
  have hd := swarmW04D_lamLin_hasFDerivAt hP hz
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have hdom := swarmW04D_lens_dom hP.ε_pos (by linarith [hP.ε_lt]) hz.le
  have hLb : Function.Bijective (fderiv ℝ (lensInnerMap ε) (κ • (euc4ToEuc2Prod z).1)) :=
    lensInnerMap_bijective_fderiv hP.ε_pos (by linarith [hP.ε_lt]) hdom.1 hdom.2.1
  have hκb : Function.Bijective (κ • ContinuousLinearMap.id ℝ (Euc 2)) := by
    refine ⟨fun x y h => ?_, fun y => ⟨κ⁻¹ • y, ?_⟩⟩
    · have h' : κ • x = κ • y := by simpa using h
      exact smul_right_injective (Euc 2) hP.κ_pos.ne' h'
    · simp [smul_smul, inv_mul_cancel₀ hP.κ_pos.ne']
  have hprod : Function.Bijective
      ((((fderiv ℝ (lensInnerMap ε) (κ • (euc4ToEuc2Prod z).1)).comp
        (κ • ContinuousLinearMap.id ℝ (Euc 2))).prodMap (ContinuousLinearMap.id ℝ (Euc 2)))) := by
    rw [ContinuousLinearMap.coe_prodMap']
    exact (by rw [ContinuousLinearMap.coe_comp]; exact hLb.comp hκb : Function.Bijective _).prodMap
      ⟨fun x y h => h, fun y => ⟨y, rfl⟩⟩
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact swarmW04DPerm.bijective.comp (hprod.comp euc4ProdCLE.bijective)

end Lam

section Reparam

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)

/-- The fixed normal scale `σ₀ = r_W / 3` of the reparametrisation. -/
def swarmW04DSigma0 : ℝ := W.r_W / 3

/-- `E₀ = Ψ_W ∘ Λ`: A4's Whitney disc in handle-like coordinates `(x, v)`, `x` the disc parameter
(the inner lens disc of level `κ`), `v` the normal offset. Globally smooth. -/
def swarmW04DE0 (κ a τ : ℝ) (z : Euc4) : M :=
  W.Ψ_W (swarmW04DLam W.ε κ a τ (swarmW04DSigma0 W) z)

lemma swarmW04D_eps_lt : W.ε < 1 / 4 := by
  have := W.hε_le
  have h : W.ε ≤ 1 / 32 := this.trans (min_le_right _ _)
  linarith

lemma swarmW04D_params {κ a τ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (ha : 1 < a) (hτ : 0 < τ)
    (hfit : κ ^ 2 * (a ^ 2 * (1 + τ)) ≤ 1) :
    SwarmW04DParams W.ε κ a τ (swarmW04DSigma0 W) :=
  ⟨W.hε_pos, swarmW04D_eps_lt W, hκ0, hκ1, ha, hτ, hfit, by
    unfold swarmW04DSigma0; linarith [W.hrW_pos]⟩

lemma swarmW04D_euc2_sub (x v : Euc 2) :
    euc2ProdToEuc4 (x, v) - euc2ProdToEuc4 (x, 0) = euc2ProdToEuc4 (0, v) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

lemma swarmW04D_norm_euc2_zero_left (v : Euc 2) : ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma swarmW04D_lam_mem {κ a τ : ℝ} (hP : SwarmW04DParams W.ε κ a τ (swarmW04DSigma0 W))
    (z : Euc4) : swarmW04DLam W.ε κ a τ (swarmW04DSigma0 W) z ∈
      Metric.thickening W.r_W parabLens4D := by
  set σ₀ := swarmW04DSigma0 W
  set u := κ • swarmW04DSqR a τ (euc4ToEuc2Prod z).1
  set v := σ₀ • swarmW04CSq (σ₀⁻¹ • (euc4ToEuc2Prod z).2)
  have hu : u ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr (hP.arg_norm_le _)
  have hlens : lensInnerMap W.ε u ∈ parabLens2D := by
    obtain ⟨h1, h2, h3⟩ := lensInnerMap_mem_intLens W.hε_pos (swarmW04D_eps_lt W) hu
    exact ⟨h1.le, h2.le, h3.le⟩
  have hv : ‖v‖ < W.r_W := by
    have h1 : ‖v‖ ^ 2 ≤ 2 * σ₀ ^ 2 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hP.σ₀_pos, mul_pow]
      have := swarmW04C_sq_normSq_le (σ₀⁻¹ • (euc4ToEuc2Prod z).2)
      nlinarith [sq_nonneg σ₀]
    have h2 : 2 * σ₀ ^ 2 < W.r_W ^ 2 := by
      simp only [σ₀, swarmW04DSigma0]; nlinarith [W.hrW_pos]
    nlinarith [norm_nonneg v, W.hrW_pos]
  rw [Metric.mem_thickening_iff]
  refine ⟨swarmW04DPerm (lensInnerMap W.ε u, 0), swarmW04D_perm_lens_mem hlens, ?_⟩
  rw [dist_eq_norm]
  have hsub : swarmW04DLam W.ε κ a τ σ₀ z - swarmW04DPerm (lensInnerMap W.ε u, 0) =
      swarmW04DPerm (0, v) := by
    change swarmW04DPerm (lensInnerMap W.ε u, v) - swarmW04DPerm (lensInnerMap W.ε u, 0) = _
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  rw [hsub, swarmW04D_norm_perm_zero_left]; exact hv

lemma swarmW04D_contMDiff_E0 {κ a τ : ℝ} (hP : SwarmW04DParams W.ε κ a τ (swarmW04DSigma0 W)) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swarmW04DE0 W κ a τ) := by
  intro z
  have hΨ : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ W.Ψ_W
      (swarmW04DLam W.ε κ a τ (swarmW04DSigma0 W) z) :=
    W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (swarmW04D_lam_mem W hP z))
  exact hΨ.comp z (swarmW04D_contDiff_lam hP).contMDiff.contMDiffAt

lemma swarmW04D_kappa_a_lt {κ a τ σ₀ : ℝ} (hP : SwarmW04DParams W.ε κ a τ σ₀) : κ * a < 1 := by
  have ha : 0 < a := lt_trans zero_lt_one hP.a_gt
  have h1 : κ ^ 2 * a ^ 2 < 1 := by
    have := hP.fit
    have hpos : 0 < κ ^ 2 * a ^ 2 := mul_pos (pow_pos hP.κ_pos 2) (pow_pos ha 2)
    nlinarith [hP.τ_pos]
  nlinarith [mul_pos hP.κ_pos ha]

lemma swarmW04D_E0_bij {κ a τ : ℝ} (hP : SwarmW04DParams W.ε κ a τ (swarmW04DSigma0 W))
    {z : Euc4} (hz : z ∈ swarmW04DOmega a (swarmW04DSigma0 W)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmW04DE0 W κ a τ z) ∘ swarmW04DE0 W κ a τ) z) := by
  have heq := swarmW04D_lam_eventuallyEq hP hz
  have hpt : swarmW04DLam W.ε κ a τ (swarmW04DSigma0 W) z = swarmW04DLamLin W.ε κ z :=
    swarmW04D_lam_eq_lin hP hz
  have hκz : ‖κ • (euc4ToEuc2Prod z).1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hP.κ_pos]
    have := swarmW04D_kappa_a_lt W hP
    nlinarith [hz.1, hP.κ_pos, norm_nonneg (euc4ToEuc2Prod z).1]
  obtain ⟨hd, hb⟩ := swarmW04D_lamLin_bij hP hκz
  have hmem : swarmW04DLamLin W.ε κ z ∈ Metric.thickening W.r_W parabLens4D :=
    hpt ▸ swarmW04D_lam_mem W hP z
  have hΨ : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ W.Ψ_W (swarmW04DLamLin W.ε κ z) :=
    W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem)
  have hcomp := swarmW04D_bij_comp hΨ (W.bij_fderiv_Ψ _ hmem) hd hb
  have hfun : (chartAt Euc4 (swarmW04DE0 W κ a τ z) : M → Euc4) ∘ swarmW04DE0 W κ a τ =ᶠ[𝓝 z]
      (chartAt Euc4 ((W.Ψ_W ∘ swarmW04DLamLin W.ε κ) z) : M → Euc4) ∘
        (W.Ψ_W ∘ swarmW04DLamLin W.ε κ) := by
    have hpt' : swarmW04DE0 W κ a τ z = (W.Ψ_W ∘ swarmW04DLamLin W.ε κ) z := by
      simp only [swarmW04DE0, Function.comp, hpt]
    rw [hpt']
    filter_upwards [heq] with q hq
    simp only [Function.comp, swarmW04DE0, hq]
  rw [hfun.fderiv_eq]
  exact hcomp

lemma swarmW04D_E0_core {κ a τ : ℝ} (hP : SwarmW04DParams W.ε κ a τ (swarmW04DSigma0 W))
    {x : Euc 2} (hx : ‖x‖ < a) :
    swarmW04DE0 W κ a τ (euc2ProdToEuc4 (x, 0)) = W.wCore (lensInnerMap W.ε (κ • x)) := by
  have hz : euc2ProdToEuc4 (x, 0) ∈ swarmW04DOmega a (swarmW04DSigma0 W) := by
    refine ⟨?_, ?_⟩ <;> simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
    · exact hx
    · exact hP.σ₀_pos
  unfold swarmW04DE0
  rw [swarmW04D_lam_eq_lin hP hz]
  simp only [swarmW04DLamLin, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04DPerm_apply,
    FramedWhitneyDiscOnCollar4D.wCore]
  congr 1

/-- **Choice of the boundary level `κ`**: in any interval of levels there is one whose circle
`lensInnerMap ε (κ • S¹)` carries no double point of A4's core (finitely many double points,
`core_finite_dp`) and misses a set `Z` that A4's core meets only finitely often below level `κ₂`. -/
theorem swarmW04D_exists_kappa {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂) (h2 : κ₂ ≤ 1)
    (Z : Set M) (hZfin : {u : Euc 2 | ‖u‖ ≤ κ₂ ∧ W.wCore (lensInnerMap W.ε u) ∈ Z}.Finite) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂, (∀ x y : Euc 2, ‖x‖ = 1 → ‖y‖ ≤ 1 → x ≠ y →
      W.wCore (lensInnerMap W.ε (κ • x)) ≠ W.wCore (lensInnerMap W.ε (κ • y))) ∧
      ∀ x : Euc 2, ‖x‖ = 1 → W.wCore (lensInnerMap W.ε (κ • x)) ∉ Z := by
  set DP := {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
    W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) =
      W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])}
  have hDP : DP.Finite := W.core_finite_dp
  have hB : ((fun pq : Euc 2 × Euc 2 => ‖lensInnerMapInv W.ε pq.1‖) '' DP ∪
      (fun u : Euc 2 => ‖u‖) '' {u : Euc 2 | ‖u‖ ≤ κ₂ ∧ W.wCore (lensInnerMap W.ε u) ∈ Z}).Finite :=
    (hDP.image _).union (hZfin.image _)
  obtain ⟨κ, hκI, hκB⟩ := (Set.Ioo_infinite h12).exists_notMem_finset hB.toFinset
  rw [Set.Finite.mem_toFinset] at hκB
  have hε1 : W.ε < 1 := by linarith [swarmW04D_eps_lt W]
  have hκ0 : 0 < κ := lt_trans h0 hκI.1
  have hκ1 : κ ≤ 1 := (le_of_lt hκI.2).trans h2
  refine ⟨κ, hκI, fun x y hx hy hxy heq => hκB (Or.inl ?_), fun x hx hZ => hκB (Or.inr ?_)⟩
  · have hux : ‖κ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0, hx, mul_one]; exact hκ1
    have huy : ‖κ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]; nlinarith [norm_nonneg y]
    have hdx := swarmW04D_lens_dom W.hε_pos hε1 hux
    have hdy := swarmW04D_lens_dom W.hε_pos hε1 huy
    have hlx : lensInnerMap W.ε (κ • x) ∈ parabLens2D := by
      obtain ⟨h1, h2, h3⟩ := lensInnerMap_mem_intLens W.hε_pos (swarmW04D_eps_lt W)
        (mem_closedBall_zero_iff.mpr hux)
      exact ⟨h1.le, h2.le, h3.le⟩
    have hly : lensInnerMap W.ε (κ • y) ∈ parabLens2D := by
      obtain ⟨h1, h2, h3⟩ := lensInnerMap_mem_intLens W.hε_pos (swarmW04D_eps_lt W)
        (mem_closedBall_zero_iff.mpr huy)
      exact ⟨h1.le, h2.le, h3.le⟩
    have hne : lensInnerMap W.ε (κ • x) ≠ lensInnerMap W.ε (κ • y) := by
      intro h
      have := lensInnerMap_injOn W.hε_pos hε1 ⟨hdx.1, hdx.2.1⟩ ⟨hdy.1, hdy.2.1⟩ h
      exact hxy (smul_right_injective (Euc 2) hκ0.ne' this)
    refine ⟨(lensInnerMap W.ε (κ • x), lensInnerMap W.ε (κ • y)), ⟨hlx, hly, hne, heq⟩, ?_⟩
    simp only
    rw [lensInnerMapInv_lensInnerMap W.hε_pos hε1 hdx.1 hdx.2.1, norm_smul, Real.norm_eq_abs,
      abs_of_pos hκ0, hx, mul_one]
  · have hnorm : ‖κ • x‖ = κ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0, hx, mul_one]
    exact ⟨κ • x, ⟨hnorm.le.trans hκI.2.le, hZ⟩, hnorm⟩

/-- The scaling `(x, w) ↦ (x, σ w)` of the normal factor. -/
def swarmW04DScale (σ : ℝ) : Euc4 →L[ℝ] Euc4 :=
  (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
    (((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (σ • ContinuousLinearMap.id ℝ (Euc 2))).comp
      (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))

lemma swarmW04DScale_apply (σ : ℝ) (z : Euc4) :
    swarmW04DScale σ z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, σ • (euc4ToEuc2Prod z).2) := rfl

lemma swarmW04DScale_bijective {σ : ℝ} (hσ : σ ≠ 0) : Function.Bijective (swarmW04DScale σ) := by
  have hs : Function.Bijective (σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
    refine ⟨fun x y h => ?_, fun y => ⟨σ⁻¹ • y, ?_⟩⟩
    · have h' : σ • x = σ • y := by simpa using h
      exact smul_right_injective (Euc 2) hσ h'
    · simp [smul_smul, inv_mul_cancel₀ hσ]
  have hprod : Function.Bijective
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (σ • ContinuousLinearMap.id ℝ (Euc 2))) := by
    rw [ContinuousLinearMap.coe_prodMap']
    exact Function.Bijective.prodMap (⟨fun x y h => h, fun y => ⟨y, rfl⟩⟩ : Function.Bijective
      (ContinuousLinearMap.id ℝ (Euc 2))) hs
  unfold swarmW04DScale
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact euc4ProdCLE.symm.bijective.comp (hprod.comp euc4ProdCLE.bijective)

lemma swarmW04D_handle_scale (σ : ℝ) (p : StandardHandle) :
    swarmW04DScale σ (handleToEuc4 p) = euc2ProdToEuc4 ((p.1 : Euc 2), σ • (p.2 : Euc 2)) := by
  rw [swarmW04DScale_apply, euc4ToEuc2Prod_handleToEuc4]

/-- **Lens → `StandardHandle` reparametrisation of A4's Whitney disc.** For every A4 Whitney disc
`W` and every interval `(κ₁, κ₂)` of boundary levels, there are a level `κ` in it, a framed
boundary `b` avoiding A4's fill obstacle `K_fill` and a genuine `CInfFramedDisc b` such that:
- the core is A4's core on the inner lens disc of level `κ`: `core x = W.wCore (L (κ • x))`;
- the whole thickening lies in A4's thickened disc (so it misses `K_fill` and is `δ_W`-small);
- the chart derivative of `extMap` is bijective at every handle point (`whitney_bij_fderiv`);
- every double point of the core has both preimages in the open disc (`whitney_dp_open`);
- the core has finitely many double points (`whitney_finite_dp`). -/
theorem swarmW04D_exists_reparam {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂) (h2 : κ₂ < 1)
    (Z : Set M) (hZ : IsClosed Z)
    (hZfin : {u : Euc 2 | ‖u‖ ≤ κ₂ ∧ W.wCore (lensInnerMap W.ε u) ∈ Z}.Finite) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂, ∃ (b : FramedDiskBoundary M K_fill) (D : CInfFramedDisc b),
      Disjoint (Set.range b.map) Z ∧
      (∀ x : ClosedD2, D.core x = W.wCore (lensInnerMap W.ε (κ • (x : Euc 2)))) ∧
      Set.range D.framing ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      HasControlDiameter r δ_W (Set.range D.framing) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      {pq : ClosedD2 × ClosedD2 | pq.1 ≠ pq.2 ∧ D.core pq.1 = D.core pq.2}.Finite := by
  obtain ⟨κ, hκI, hκ, hκZ⟩ := swarmW04D_exists_kappa W h0 h12 h2.le Z hZfin
  have hκ0 : 0 < κ := lt_trans h0 hκI.1
  have hκ1 : κ < 1 := lt_trans hκI.2 h2
  -- squash parameters: a = κ^(-1/2), 1 + τ = κ⁻¹, written without roots.
  set a : ℝ := 1 / Real.sqrt κ with ha_def
  set τ : ℝ := κ⁻¹ - 1 with hτ_def
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hsq_lt : Real.sqrt κ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hκ0.le hκ1
  have ha : 1 < a := by rw [ha_def, lt_div_iff₀ hsq_pos, one_mul]; exact hsq_lt
  have hτ : 0 < τ := by
    rw [hτ_def, sub_pos, lt_inv_comm₀ one_pos hκ0, inv_one]; exact hκ1
  have hfit : κ ^ 2 * (a ^ 2 * (1 + τ)) ≤ 1 := by
    have h1 : a ^ 2 = κ⁻¹ := by
      rw [ha_def, div_pow, one_pow, Real.sq_sqrt hκ0.le, one_div]
    rw [h1, hτ_def]
    have : κ ^ 2 * (κ⁻¹ * (1 + (κ⁻¹ - 1))) = 1 := by field_simp; ring
    rw [this]
  have hP := swarmW04D_params W hκ0 hκ1 ha hτ hfit
  set σ₀ := swarmW04DSigma0 W
  set E₀ := swarmW04DE0 W κ a τ
  -- injectivity of `E₀` near the boundary circle
  set C₀ : Set Euc4 := (fun x : Euc 2 => euc2ProdToEuc4 (x, 0)) '' Metric.sphere (0 : Euc 2) 1
  have hC₀ : IsCompact C₀ :=
    (isCompact_sphere 0 1).image (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hC₀U : C₀ ⊆ swarmW04DOmega a σ₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
    · rw [mem_sphere_zero_iff_norm.mp hx]; exact ha
    · exact hP.σ₀_pos
  have hE₀inj : Set.InjOn E₀ C₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have h' : W.wCore (lensInnerMap W.ε (κ • x)) = W.wCore (lensInnerMap W.ε (κ • y)) := by
      rw [← swarmW04D_E0_core W hP (by rw [hx1]; exact ha),
        ← swarmW04D_E0_core W hP (by rw [hy1]; exact ha)]
      exact h
    by_contra hne
    have hxy : x ≠ y := fun hxy => hne (by rw [hxy])
    exact hκ x y hx1 hy1.le hxy h'
  obtain ⟨ρ₁, hρ₁, -, hinjT⟩ := exists_open_nhds_injOn_of_compact_immersion hC₀
    (swarmW04D_isOpen_omega a σ₀) hC₀U (swarmW04D_contMDiff_E0 W hP).contMDiffOn
    (fun z hz => swarmW04D_E0_bij W hP hz) hE₀inj
  -- the boundary circle of the core misses `Z`, hence so does a thickening of it
  have hC₀Z : C₀ ⊆ E₀ ⁻¹' Zᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    show swarmW04DE0 W κ a τ (euc2ProdToEuc4 (x, 0)) ∉ Z
    rw [swarmW04D_E0_core W hP (by rw [hx1]; exact ha)]
    exact hκZ x hx1
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := hC₀.exists_thickening_subset_open
    (hZ.isOpen_compl.preimage (swarmW04D_contMDiff_E0 W hP).continuous) hC₀Z
  -- the normal scale
  set σ : ℝ := min (min (ρ₁ / 2) (ρ₂ / 2)) (σ₀ / 2) with hσ_def
  have hσ0 : 0 < σ := lt_min (lt_min (by linarith) (by linarith)) (by linarith [hP.σ₀_pos])
  have hσρ : σ < ρ₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hσρ₂ : σ < ρ₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hσσ₀ : σ < σ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hP.σ₀_pos])
  set S := swarmW04DScale σ
  set ext : Euc4 → M := E₀ ∘ S with hext_def
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext :=
    (swarmW04D_contMDiff_E0 W hP).comp S.contDiff.contMDiff
  have hΩ : IsOpen (S ⁻¹' swarmW04DOmega a σ₀) :=
    (swarmW04D_isOpen_omega a σ₀).preimage S.continuous
  have hbij_Ω : ∀ z ∈ S ⁻¹' swarmW04DOmega a σ₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ext z) ∘ ext) z) := by
    intro z hz
    have hF : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₀ (S z) :=
      (swarmW04D_contMDiff_E0 W hP).contMDiffAt
    have hG : DifferentiableAt ℝ S z := S.differentiableAt
    have hGb : Function.Bijective (fderiv ℝ S z) := by
      rw [S.fderiv]; exact swarmW04DScale_bijective hσ0.ne'
    exact swarmW04D_bij_comp hF (swarmW04D_E0_bij W hP hz) hG hGb
  have hhandle_Ω : ∀ p : StandardHandle, handleToEuc4 p ∈ S ⁻¹' swarmW04DOmega a σ₀ := by
    intro p
    change S (handleToEuc4 p) ∈ swarmW04DOmega a σ₀
    rw [swarmW04D_handle_scale]
    refine ⟨?_, ?_⟩ <;> simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    · exact lt_of_le_of_lt (norm_le_one_of_closedD2 p.1) ha
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ0]
      have := norm_le_one_of_closedD2 p.2
      nlinarith
  have hrange : ∀ z, ext z ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := fun z =>
    ⟨_, swarmW04D_lam_mem W hP (S z), rfl⟩
  have hdisjK : Disjoint (Set.range fun p : StandardHandle => ext (handleToEuc4 p)) K_fill :=
    W.disj_K.mono_left (by rintro _ ⟨p, rfl⟩; exact hrange _)
  -- the framed boundary
  have hcpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have hbmap_cont : Continuous fun p : attachingRegion => ext (handleToEuc4 p.1) :=
    hext_sm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hmemT : ∀ ρ : ℝ, σ < ρ → ∀ p : attachingRegion,
      S (handleToEuc4 p.1) ∈ Metric.thickening ρ C₀ := by
    intro ρ hρ p
    rw [swarmW04D_handle_scale, Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 ((p.1.1 : Euc 2), 0), ⟨_, p.2, rfl⟩, ?_⟩
    rw [dist_eq_norm, swarmW04D_euc2_sub, swarmW04D_norm_euc2_zero_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hσ0]
    have := norm_le_one_of_closedD2 p.1.2
    nlinarith
  have hbmap_inj : Function.Injective fun p : attachingRegion => ext (handleToEuc4 p.1) := by
    intro p q h
    have hS := hinjT (hmemT ρ₁ hσρ p) (hmemT ρ₁ hσρ q) h
    rw [swarmW04D_handle_scale, swarmW04D_handle_scale] at hS
    have hS' := congrArg euc4ToEuc2Prod hS
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hS'
    have h1 : p.1.1 = q.1.1 := Subtype.ext hS'.1
    have h2 : p.1.2 = q.1.2 := Subtype.ext (smul_right_injective (Euc 2) hσ0.ne' hS'.2)
    exact Subtype.ext (Prod.ext h1 h2)
  let b : FramedDiskBoundary M K_fill :=
    { map := fun p => ext (handleToEuc4 p.1)
      isEmbedding := (hbmap_cont.isClosedEmbedding hbmap_inj).isEmbedding
      disjoint_obstacle := hdisjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) }
  have hloc : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : StandardHandle => ext (handleToEuc4 q)) U := by
    intro p
    obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv hΩ
      hext_sm.contMDiffOn hbij_Ω hΩ subset_rfl (hhandle_Ω p)
    exact ⟨handleToEuc4 ⁻¹' V,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
      fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => ext (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := hdisjK
      locally_injective := hloc
      extMap := ext
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl }
  have hcore : ∀ x : ClosedD2, D.core x = W.wCore (lensInnerMap W.ε (κ • (x : Euc 2))) := by
    intro x
    change E₀ (S (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
    rw [swarmW04D_handle_scale]
    simp only [smul_zero]
    exact swarmW04D_E0_core W hP (lt_of_le_of_lt (norm_le_one_of_closedD2 x) ha)
  refine ⟨κ, hκI, b, D, ?_, hcore, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩
    exact hρ₂sub (hmemT ρ₂ hσρ₂ p)
  · rintro _ ⟨p, rfl⟩; exact hrange _
  · exact W.small.mono (by rintro _ ⟨p, rfl⟩; exact hrange _)
  · intro p; exact hbij_Ω _ (hhandle_Ω p)
  · intro x y hxy heq
    rw [hcore, hcore] at heq
    have hx : ‖(x : Euc 2)‖ < 1 := by
      refine lt_of_le_of_ne (norm_le_one_of_closedD2 x) fun hx1 => ?_
      exact hκ x y hx1 (norm_le_one_of_closedD2 y) (fun h => hxy (Subtype.ext h)) heq
    have hy : ‖(y : Euc 2)‖ < 1 := by
      refine lt_of_le_of_ne (norm_le_one_of_closedD2 y) fun hy1 => ?_
      exact hκ y x hy1 (norm_le_one_of_closedD2 x) (fun h => hxy (Subtype.ext h).symm) heq.symm
    exact ⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr hy⟩
  · -- finitely many double points: inject into A4's finite double point set
    have hε1 : W.ε < 1 := by linarith [swarmW04D_eps_lt W]
    set f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun pq =>
      (lensInnerMap W.ε (κ • (pq.1 : Euc 2)), lensInnerMap W.ε (κ • (pq.2 : Euc 2)))
    have hdom : ∀ x : ClosedD2, ‖κ • (x : Euc 2)‖ ≤ 1 := fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
      have := norm_le_one_of_closedD2 x
      nlinarith
    have hLinj : ∀ x y : ClosedD2, lensInnerMap W.ε (κ • (x : Euc 2)) =
        lensInnerMap W.ε (κ • (y : Euc 2)) → x = y := by
      intro x y h
      have hdx := swarmW04D_lens_dom W.hε_pos hε1 (hdom x)
      have hdy := swarmW04D_lens_dom W.hε_pos hε1 (hdom y)
      have := lensInnerMap_injOn W.hε_pos hε1 ⟨hdx.1, hdx.2.1⟩ ⟨hdy.1, hdy.2.1⟩ h
      exact Subtype.ext (smul_right_injective (Euc 2) hκ0.ne' this)
    have hlens : ∀ x : ClosedD2, lensInnerMap W.ε (κ • (x : Euc 2)) ∈ parabLens2D := fun x => by
      obtain ⟨h1, h2, h3⟩ := lensInnerMap_mem_intLens W.hε_pos (swarmW04D_eps_lt W)
        (mem_closedBall_zero_iff.mpr (hdom x))
      exact ⟨h1.le, h2.le, h3.le⟩
    refine Set.Finite.of_finite_image (f := f) (W.core_finite_dp.subset ?_) ?_
    · rintro _ ⟨pq, ⟨hne, heq⟩, rfl⟩
      rw [hcore, hcore] at heq
      exact ⟨hlens pq.1, hlens pq.2, fun h => hne (hLinj _ _ h), heq⟩
    · intro pq _ pq' _ h
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext (hLinj _ _ h.1) (hLinj _ _ h.2)

end Reparam

section FamilyReparam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Re-type a framed boundary to a larger obstacle that it misses (same map). -/
def swarmW04DBoundaryUnion {K₁ Z : Set M} (b : FramedDiskBoundary M K₁)
    (h : Disjoint (Set.range b.map) Z) : FramedDiskBoundary M (K₁ ∪ Z) where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := Disjoint.union_right b.disjoint_obstacle h

/-- **Reparametrised A4 Whitney discs for the actual Casson family.** For every Whitney pair `k`
of a clean A4 family and every interval `(κ₁, κ₂)` of levels below the inner disc radius
`1 - ε²/4`, there are a level `κ`, a framed boundary `b_W` typed for the FULL Whitney obstacle
`stage3WhitneyObstacle P A.F` (the `b_W k` field of the obligation), and a genuine
`CInfFramedDisc` `D` on a boundary with the same map (typed for `K ∪ ⋃ ∂`), such that:
- `D.core x = wCore (L (κ x))` is A4's core on the inner lens disc of level `κ`;
- `D` is `stage4PieceRadius_A3 η_fill`-small and avoids `K ∪ ⋃ ∂`;
- `D` satisfies `whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp`;
- `D.core` is transverse to every `F'` core (`IsManifoldTransverseAt`, Module 04), and meets the
  `F'` cores in finitely many points (the input of the tubing engine of Module 04C).

What `D` still lacks to be the `whitney k` field: its thickening still meets the `F'` cores at
those finitely many points. -/
theorem SwarmW04BCleanFamily.exists_reparam {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04BCleanFamily A) (k : F.D.κ) {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ ≤ 1 - (F.W k).ε ^ 2 / 4) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂,
      ∃ (b : FramedDiskBoundary M (K ∪ ⋃ i, Set.range (P.boundary i).map))
        (D : CInfFramedDisc b) (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)),
      (∀ p, b_W.map p = b.map p) ∧
      (∀ x : ClosedD2, D.core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ • (x : Euc 2)))) ∧
      Set.range D.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range D.framing) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      {pq : ClosedD2 × ClosedD2 | pq.1 ≠ pq.2 ∧ D.core pq.1 = D.core pq.2}.Finite ∧
      (∀ (x : ClosedD2) (i : ι), ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (F.W k).wCore (discCoreMap4D (A.F i))
          (lensInnerMap (F.W k).ε (κ • (x : Euc 2))) y) ∧
      {q : ClosedD2 × ι × Euc 2 | q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        D.core q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
  set W := F.W k
  set ε := W.ε
  set L := lensInnerMap ε
  have hε1 : ε < 1 := by linarith [swarmW04D_eps_lt W]
  have hεpos : 0 < ε := W.hε_pos
  have hκ₂1 : κ₂ < 1 := by
    have : 0 < ε ^ 2 / 4 := by positivity
    linarith
  set Z : Set M := ⋃ i, Set.range (A.F i).core
  have hZ : IsClosed Z := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    refine LocallyFinite.isClosed_iUnion (A.FG_lf.subset fun j => ?_) fun j =>
      (isCompact_range (A.F j).core.continuous).isClosed
    rintro _ ⟨y, rfl⟩
    exact Or.inl ((A.F j).range_core_subset ⟨y, rfl⟩)
  -- `discCoreMap4D` agrees with the core on the closed disc
  have hdcm : ∀ (i : ι) (y : ClosedD2), discCoreMap4D (A.F i) (y : Euc 2) = (A.F i).core y :=
    fun i y => (A.F i).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  set S := {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc ε ∧
    q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}
  have hS : S.Finite := F.inner_finite k
  have hLinj : Set.InjOn L (Metric.closedBall (0 : Euc 2) 1) := by
    intro u hu v hv h
    have hdu := swarmW04D_lens_dom hεpos hε1 (mem_closedBall_zero_iff.mp hu)
    have hdv := swarmW04D_lens_dom hεpos hε1 (mem_closedBall_zero_iff.mp hv)
    exact lensInnerMap_injOn hεpos hε1 ⟨hdu.1, hdu.2.1⟩ ⟨hdv.1, hdv.2.1⟩ h
  have hinner : ∀ u : Euc 2, ‖u‖ ≤ κ₂ → L u ∈ swarmW04InnerDisc ε := fun u hu =>
    ⟨u, mem_closedBall_zero_iff.mpr (hu.trans h2), rfl⟩
  have hZfin : {u : Euc 2 | ‖u‖ ≤ κ₂ ∧ W.wCore (L u) ∈ Z}.Finite := by
    refine Set.Finite.of_finite_image (f := L) ((hS.image Prod.fst).subset ?_) ?_
    · rintro _ ⟨u, ⟨hu, hZu⟩, rfl⟩
      obtain ⟨i, y, hy⟩ := mem_iUnion.mp hZu
      exact ⟨(L u, i, (y : Euc 2)), ⟨hinner u hu, y.2, by rw [hdcm, hy]⟩, rfl⟩
    · exact hLinj.mono fun u hu => mem_closedBall_zero_iff.mpr (hu.1.trans (by linarith))
  obtain ⟨κ, hκI, b, D, hbZ, hcore, hrange, hsmall, hbij, hdp, hfin⟩ :=
    swarmW04D_exists_reparam W h0 h12 hκ₂1 Z hZ hZfin
  have hκ0 : 0 < κ := lt_trans h0 hκI.1
  have hxκ : ∀ x : ClosedD2, ‖κ • (x : Euc 2)‖ ≤ κ₂ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    have := norm_le_one_of_closedD2 x
    nlinarith [hκI.2]
  refine ⟨κ, hκI, b, D, swarmW04DBoundaryUnion b hbZ, fun _ => rfl, hcore, hrange,
    hasControlDiameter_mono_radius (swarmW04_discWhitneyRadius_le_piece η_fill) hsmall,
    hbij, hdp, hfin, ?_, ?_⟩
  · intro x i y hy
    exact F.inner_transverse k i _ (hinner _ (hxκ x)) y hy
  · refine Set.Finite.of_finite_image
      (f := fun q : ClosedD2 × ι × Euc 2 => (L (κ • (q.1 : Euc 2)), q.2.1, q.2.2))
      (hS.subset ?_) ?_
    · rintro _ ⟨q, ⟨hq2, hq⟩, rfl⟩
      refine ⟨hinner _ (hxκ q.1), hq2, ?_⟩
      rw [← hcore]; exact hq
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      have hx : (κ • (q.1 : Euc 2)) = κ • (q'.1 : Euc 2) :=
        hLinj (mem_closedBall_zero_iff.mpr ((hxκ q.1).trans (by linarith)))
          (mem_closedBall_zero_iff.mpr ((hxκ q'.1).trans (by linarith))) h.1
      exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) hκ0.ne' hx))
        (Prod.ext h.2.1 h.2.2)

end FamilyReparam

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04D_bij_comp
#print axioms Poincare4DModern.Core.swarmW04D_lamLin_bij
#print axioms Poincare4DModern.Core.swarmW04D_E0_bij
#print axioms Poincare4DModern.Core.swarmW04D_exists_kappa
#print axioms Poincare4DModern.Core.swarmW04D_exists_reparam
#print axioms Poincare4DModern.Core.SwarmW04BCleanFamily.exists_reparam
