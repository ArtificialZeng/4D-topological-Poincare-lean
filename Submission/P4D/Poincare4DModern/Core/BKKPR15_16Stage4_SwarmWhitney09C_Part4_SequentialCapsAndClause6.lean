import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part1
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part3
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_BandWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Pushoffs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C — Part 4: Central Pipe `λ`-Thinning & Unified Clause-6 Closure on `B`

Provides two core reusable engines on top of the already-compiled `09C_Part1`, `09C_Part3`,
`12_BandWhitney4D`, and `12_Pushoffs4D` modules:

1. **Simultaneous Central `λ`-Thinning of `PreparedFramedPipeReplacement`**
   (`swarmW09C_thin_pipeReplacement_central` & `swarmW09C_thin_pipeReplacement_avoid_closed`):
   Using the exact algebraic identity
   `modelFramedTube4D (lam * η) (euc2ProdToEuc4 (x, w)) = modelFramedTube4D η (euc2ProdToEuc4 (x, lam • w))`,
   simultaneously thins `(D_raw, D_tubed, g_clear, T.η)` by any `lam ∈ (0, 1]` on `{‖x‖ ≤ R_in}`
   while fixing `D_tubed.framing` verbatim on `{R_out ≤ ‖x‖}` (e.g. `1 / 2 ≤ ‖x‖`), preserving
   `PreparedFramedPipeReplacement`, `.core`, and `bij_fderiv` everywhere. Whenever `D_tubed.core`
   and `D_tubed.framing '' {R_in ≤ ‖p.1‖}` avoid any closed set `W_cl`, chooses `lam ∈ (0, 1]`
   so ALL of `Set.range D_tubed'.framing` avoids `W_cl`!
2. **Uniform Constant-Pushoff Radii on `B : SwarmW12PreparedStage3Bundle η_fill P A`**
   (`SwarmW09CUniformG'Radii` & `swarmW09C_exists_uniform_G'_pushoff_radii`):
   Combines `Part3.swarmW09C_twoSphere_constPushoff_stability_{ne,same}`,
   `12_Pushoffs4D.swarmW12_disc_sphere_constPushoff_unique_near`,
   `12_SphereReparam4D.swarmW12_upgrade_core_filling_via_reparam`, and `B.hZfine_disj_bodyObs`
   into a single per-index radius function `ε_G : ι → ℝ` (`0 < ε_G i ≤ 1 / 4`) simultaneously
   certifying unique transverse `F'–G'` hits, off-diagonal and same-sphere `G'–G'` stability,
   `bodyObstacle_v4` avoidance, and `η_fill`-controlled filling-disc upgrades.
3. **Unified Group-3 Clause-6 Closure on `B`** (`SwarmW09CInnerCapClause6Data` &
   `swarmW09C_clause6_of_innerCapData`):
   For ANY confined inner-cap family on `B` whose cap-cap and cap-self intersections occur inside
   the inner dual-sphere caps with offsets within `ε_G`, unconditionally discharges literal
   `cap_transverse`, `cap_inter_central` (`‖x‖ < 1 / 2 ∧ ‖y‖ < 1 / 2`), `distinct_pair_fill`
   (`bodyObstacle_v4`-avoiding, `η_fill`-controlled), `self_pair_fill` (`bodyObstacle_v4`-avoiding,
   `η_fill`-controlled), `caps_alg_trivial_distinct`, and `caps_self_trivial`.

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Simultaneous Central `λ`-Thinning of `PreparedFramedPipeReplacement` -/

section CentralPipeThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact scaling identity for `modelFramedTube4D`: rescaling `η` by `lam` equals rescaling the
normal fiber `w` by `lam`. -/
lemma swarmW09C_modelFramedTube4D_scale (η lam : ℝ) (x w : Euc 2) :
    modelFramedTube4D (lam * η) (euc2ProdToEuc4 (x, w)) =
      modelFramedTube4D η (euc2ProdToEuc4 (x, lam • w)) := by
  unfold modelFramedTube4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  ext i
  fin_cases i
  · change tubeProfileS ‖x‖ + lam * η * w 0 * _ = tubeProfileS ‖x‖ + η * (lam * w 0) * _
    ring
  · change lam * η * w 1 = η * (lam * w 1)
    ring
  · change (tubeProfileR ‖x‖ + lam * η * w 0 * _) / ‖x‖ * x 0 =
      (tubeProfileR ‖x‖ + η * (lam * w 0) * _) / ‖x‖ * x 0
    congr 2; ring
  · change (tubeProfileR ‖x‖ + lam * η * w 0 * _) / ‖x‖ * x 1 =
      (tubeProfileR ‖x‖ + η * (lam * w 0) * _) / ‖x‖ * x 1
    congr 2; ring

private lemma swarmW09C_sphere_scale_bij
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (y : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.extMap (y.1, lam • (v : Euc 2))) ∘
          (fun z : Euc4 => g.extMap (sphereLocalParam4D y (euc4ToEuc2Prod z).1,
            lam • (euc4ToEuc2Prod z).2)))
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := by
  let v' : ClosedD2 := ⟨lam • (v : Euc 2), mem_closedBall_zero_iff.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg hlam0.le]
    nlinarith [norm_le_one_of_closedD2 v, norm_nonneg (v : Euc 2)]⟩
  let L : Euc4 →L[ℝ] Euc4 :=
    euc4ProdCLE.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
        (lam • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
        euc4ProdCLE.toContinuousLinearMap)
  let Linv : Euc4 →L[ℝ] Euc4 :=
    euc4ProdCLE.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
        (lam⁻¹ • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
        euc4ProdCLE.toContinuousLinearMap)
  have hL_apply : ∀ z : Euc4, L z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, lam • (euc4ToEuc2Prod z).2) :=
    fun _ => rfl
  have hLinv_L : ∀ z : Euc4, Linv (L z) = z := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (L z)).1, lam⁻¹ • (euc4ToEuc2Prod (L z)).2) = z
    rw [hL_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hL_bij : Function.Bijective L := by
    have hinj : Function.Injective L := fun a b hab => by
      have := congrArg Linv hab; rwa [hLinv_L, hLinv_L] at this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hpt : L (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)) =
      euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1) := by
    rw [hL_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfun : (fun z : Euc4 => g.extMap (sphereLocalParam4D y (euc4ToEuc2Prod z).1,
      lam • (euc4ToEuc2Prod z).2)) = sphereLocalFramedMap4D g y ∘ L := by
    funext z; simp only [Function.comp_apply, sphereLocalFramedMap4D, hL_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hval : g.extMap (y.1, lam • (v : Euc 2)) = g.framing (y, v') := g.extMap_eq y v'
  have hsf : sphereLocalFramedMap4D g y (euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1)) =
      g.framing (y, v') := by
    unfold sphereLocalFramedMap4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW12_sphereLocalParam4D_coord y, g.extMap_eq y v']
  have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) :=
    g.contMDiff_extMap.comp
      (((swarmW12_contDiff_sphereLocalParam4D y).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
  rw [hfun, hval]
  have hcomp := swarmW04D_bij_comp hsm.contMDiffAt
    (by rw [hpt, hsf]; exact hg_bij y v') (L.differentiableAt) (by rw [L.fderiv]; exact hL_bij)
  simpa only [Function.comp_assoc, Function.comp_apply, hpt, hsf] using hcomp

set_option maxHeartbeats 1200000 in
/-- **Simultaneous Central `λ`-Thinning of `PreparedFramedPipeReplacement`**:
Given `PreparedFramedPipeReplacement D_raw D_tubed g_clear` witnessed by `T` with
`Metric.closedBall T.x₀ T.ρ₀ ⊆ Metric.closedBall 0 R_in`, `0 < R_in < R_out ≤ 1`, and ANY
`lam ∈ (0, 1]`, simultaneously shrinks the normal fibers of `(D_raw, D_tubed, g_clear, T.η)` by
`lam` on `{‖x‖ ≤ R_in}` while keeping `D_tubed.framing` and `D_raw.framing` pointwise verbatim on
`{R_out ≤ ‖x‖}`, preserving `.core`, `PreparedFramedPipeReplacement`, and `bij_fderiv`! -/
theorem swarmW09C_thin_pipeReplacement_central
    {K : Set M} {b : FramedDiskBoundary M K}
    (D_raw D_tubed : CInfFramedDisc b) (g_clear : CInfFramedSphere M K)
    (T : SmoothPipeTubingData D_raw g_clear)
    (h_out : ∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ →
      D_tubed.framing p = D_raw.framing p)
    (h_tube : ∀ p : StandardHandle, 1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ →
      ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
      D_tubed.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2)))))
    (h_in : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
      D_tubed.framing p = g_clear.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
        ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
        WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))
    (hDraw_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_raw.extMap (handleToEuc4 p)) ∘ D_raw.extMap) (handleToEuc4 p)))
    (hDtub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_tubed.extMap (handleToEuc4 p)) ∘ D_tubed.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_clear.framing (y, v)) ∘ sphereLocalFramedMap4D g_clear y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {R_in R_out lam : ℝ} (hRin_pos : 0 < R_in) (hRin_lt : R_in < R_out) (hRout_le : R_out ≤ 1)
    (hBall_sub : ∀ x : Euc 2, ‖x - T.x₀‖ ≤ T.ρ₀ → ‖x‖ ≤ R_in)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ (D_raw' D_tubed' : CInfFramedDisc b) (g_clear' : CInfFramedSphere M K),
      D_raw'.core = D_raw.core ∧
      D_tubed'.core = D_tubed.core ∧
      g_clear'.core = g_clear.core ∧
      Set.range D_raw'.framing ⊆ Set.range D_raw.framing ∧
      Set.range D_tubed'.framing ⊆ Set.range D_tubed.framing ∧
      Set.range g_clear'.framing ⊆ Set.range g_clear.framing ∧
      (∀ p : StandardHandle, R_out ≤ ‖(p.1 : Euc 2)‖ → D_tubed'.framing p = D_tubed.framing p) ∧
      (∀ p : StandardHandle, R_out ≤ ‖(p.1 : Euc 2)‖ → D_raw'.framing p = D_raw.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ R_in →
        D_tubed'.framing p = D_tubed.framing (p.1, ⟨lam • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg hlam0.le]
          nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)]⟩)) ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_tubed'.framing p = D_tubed.framing (p.1, w')) ∧
      PreparedFramedPipeReplacement D_raw' D_tubed' g_clear' ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_raw'.extMap (handleToEuc4 p)) ∘ D_raw'.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_tubed'.extMap (handleToEuc4 p)) ∘ D_tubed'.extMap) (handleToEuc4 p))) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_clear'.framing (y, v)) ∘ sphereLocalFramedMap4D g_clear' y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) := by
  have hden : 0 < R_out ^ 2 - R_in ^ 2 := by nlinarith
  let mu : Euc 2 → ℝ := fun x =>
    1 - (1 - lam) * Real.smoothTransition ((R_out ^ 2 - ‖x‖ ^ 2) / (R_out ^ 2 - R_in ^ 2))
  have hmu_cd : ContDiff ℝ ∞ mu :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)))
  have hmu_bd : ∀ x, lam ≤ mu x ∧ mu x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg ((R_out ^ 2 - ‖x‖ ^ 2) / (R_out ^ 2 - R_in ^ 2))
    have h1 := Real.smoothTransition.le_one ((R_out ^ 2 - ‖x‖ ^ 2) / (R_out ^ 2 - R_in ^ 2))
    dsimp only [mu]; constructor <;> nlinarith
  have hmu_pos : ∀ x, 0 < mu x := fun x => lt_of_lt_of_le hlam0 (hmu_bd x).1
  have hmu_out : ∀ x, R_out ≤ ‖x‖ → mu x = 1 := fun x hx => by
    have hle : (R_out ^ 2 - ‖x‖ ^ 2) / (R_out ^ 2 - R_in ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hden.le
    dsimp only [mu]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_in : ∀ x, ‖x‖ ≤ R_in → mu x = lam := fun x hx => by
    have hge : 1 ≤ (R_out ^ 2 - ‖x‖ ^ 2) / (R_out ^ 2 - R_in ^ 2) := by
      rw [le_div_iff₀ hden]; nlinarith [norm_nonneg x]
    dsimp only [mu]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  let Θ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, mu (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (mu (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun _ => (hmu_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hmu_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_inj : Function.Injective Θ := fun a b hab => by
    have := congrArg Θ_inv hab; rwa [hΘ_linv, hΘ_linv] at this
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hcomp : Θ_inv ∘ Θ = id := funext hΘ_linv
    have hfd := fderiv_comp z (hΘinv_cd.differentiable (by simp) _) (hΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Θ z).toLinearMap := fun w₁ w₂ hw => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hw' : fderiv ℝ Θ z w₁ = fderiv ℝ Θ z w₂ := hw
      rw [h1, h2, hw']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΘ_out : ∀ z, R_out ≤ ‖(euc4ToEuc2Prod z).1‖ → Θ z = z := fun z hz => by
    dsimp only [Θ]; rw [hmu_out _ hz, one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let wMap (p : StandardHandle) : ClosedD2 :=
    ⟨mu (p.1 : Euc 2) • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (hmu_pos _).le]
      nlinarith [(hmu_bd (p.1 : Euc 2)).2, norm_le_one_of_closedD2 p.2,
        norm_nonneg (p.2 : Euc 2), (hmu_pos (p.1 : Euc 2)).le]⟩
  have hΘ_h : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (p.1, wMap p) := fun p => by
    dsimp only [Θ, wMap]; rw [euc4ToEuc2Prod_handleToEuc4]; rfl
  let hMap : StandardHandle → StandardHandle := fun p => (p.1, wMap p)
  have hhMap_cont : Continuous hMap :=
    continuous_fst.prodMk
      ((((hmu_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ h => by
    have hΘ_eq : Θ (handleToEuc4 p₁) = Θ (handleToEuc4 p₂) := by
      rw [hΘ_h, hΘ_h]; exact congrArg handleToEuc4 h
    exact isEmbedding_handleToEuc4.injective (hΘ_inj hΘ_eq)
  let mkDisc (D : CInfFramedDisc b) : CInfFramedDisc b :=
    { framing := ⟨fun p => D.framing (hMap p), D.framing.continuous.comp hhMap_cont⟩
      agrees_boundary := fun p => by
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hm1 : mu (p.1.1 : Euc 2) = 1 := hmu_out _ (by linarith)
        have hp' : hMap p.1 = p.1 := by
          ext <;> simp [hMap, wMap, hm1]
        change D.framing (hMap p.1) = b.map p
        rw [hp', D.agrees_boundary]
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hInj⟩ := D.locally_injective (hMap p)
        refine ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hU, fun a ha b' hb hEq => ?_⟩
        exact hhMap_inj (hInj ha hb hEq)
      extMap := D.extMap ∘ Θ
      contMDiff_extMap := D.contMDiff_extMap.comp hΘ_cd.contMDiff
      extMap_eq := fun p => by
        change D.extMap (Θ (handleToEuc4 p)) = D.framing (hMap p)
        rw [hΘ_h, D.extMap_eq] }
  let D_raw' : CInfFramedDisc b := mkDisc D_raw
  let D_tubed' : CInfFramedDisc b := mkDisc D_tubed
  let sMap : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
    (q.1, ⟨lam • (q.2 : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      nlinarith [norm_le_one_of_closedD2 q.2, norm_nonneg (q.2 : Euc 2)]⟩)
  have hsMap_cont : Continuous sMap :=
    continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul lam).subtype_mk _)
  have hsMap_inj : Function.Injective sMap := fun a c h => by
    have h1 : (sMap a).1 = (sMap c).1 := congrArg Prod.fst h
    have h2 : lam • (a.2 : Euc 2) = lam • (c.2 : Euc 2) :=
      congrArg (fun q : SphereS2 × ClosedD2 => (q.2 : Euc 2)) h
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hlam0.ne' h2))
  let g_clear' : CInfFramedSphere M K :=
    { framing := ⟨fun q => g_clear.framing (sMap q), g_clear.framing.continuous.comp hsMap_cont⟩
      disjoint_K := g_clear.disjoint_K.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨sMap q, rfl⟩)
      locally_injective := fun q => by
        obtain ⟨U, hU, hInj⟩ := g_clear.locally_injective (sMap q)
        refine ⟨sMap ⁻¹' U, hsMap_cont.continuousAt.preimage_mem_nhds hU, fun a ha b' hb hEq => ?_⟩
        exact hsMap_inj (hInj ha hb hEq)
      extMap := fun p => g_clear.extMap (p.1, lam • p.2)
      contMDiff_extMap := by
        have hcd : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (p.1, lam • p.2)) :=
          contDiff_fst.prodMk (contDiff_snd.const_smul lam)
        exact g_clear.contMDiff_extMap.comp hcd.contMDiff
      extMap_eq := fun y v => by
        change g_clear.extMap (y.1, lam • (v : Euc 2)) = g_clear.framing (sMap (y, v))
        exact g_clear.extMap_eq y (sMap (y, v)).2 }
  let T' : SmoothPipeTubingData D_raw' g_clear' :=
    { x₀ := T.x₀
      ρ₀ := T.ρ₀
      ρ₀_pos := T.ρ₀_pos
      ball_in_open := T.ball_in_open
      u₀ := T.u₀
      latR := T.latR
      latR_pos := T.latR_pos
      η := lam * T.η
      η_pos := mul_pos hlam0 T.η_pos
      η_small := by nlinarith [T.η_pos, T.η_small]
      pipeChart := T.pipeChart
      pipe_scale := T.pipe_scale
      match_disc := fun x w hx1 hx2 => by
        have hmu_x : mu x = lam := hmu_in x (hBall_sub x hx2)
        change D_raw.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
        have hΘx : Θ (euc2ProdToEuc4 (x, w)) = euc2ProdToEuc4 (x, lam • w) := by
          dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmu_x]
        rw [hΘx, T.match_disc x (lam • w) hx1 hx2, smul_smul, mul_comm T.η lam]
      match_dual := fun x w hx1 hx2 => by
        change g_clear.extMap (_, lam • WithLp.toLp 2 ![-w 0, w 1]) = _
        have hvec : lam • (WithLp.toLp 2 ![-w 0, w 1] : Euc 2) =
            WithLp.toLp 2 ![-(lam • w) 0, (lam • w) 1] := by
          ext i; fin_cases i <;> simp [smul_eq_mul]
        rw [hvec, T.match_dual x (lam • w) hx1 hx2]
        congr 1; ext i; fin_cases i
        · change 1 - T.η * (lam * w 0) = 1 - (lam * T.η) * w 0; ring
        · change T.η * (lam * w 1) = (lam * T.η) * w 1; ring
        · rfl
        · rfl
      dual_loc_inj := fun u w => by
        let σ : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
          (p.1, ⟨lam • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr <| by
            rw [norm_smul, Real.norm_of_nonneg hlam0.le]
            nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)]⟩)
        have hσ_cont : Continuous σ :=
          continuous_fst.prodMk
            (((continuous_subtype_val.comp continuous_snd).const_smul lam).subtype_mk _)
        have hσ_inj : Function.Injective σ := fun a c h => by
          have h1 : (σ a).1 = (σ c).1 := congrArg Prod.fst h
          exact Prod.ext h1
            (Subtype.ext (smul_right_injective (Euc 2) hlam0.ne'
              (congrArg (fun p : ClosedD2 × ClosedD2 => (p.2 : Euc 2)) h)))
        obtain ⟨U, hU, hInj⟩ := T.dual_loc_inj u (σ (u, w)).2
        refine ⟨σ ⁻¹' U, hσ_cont.continuousAt.preimage_mem_nhds hU, fun a ha b' hb hEq => ?_⟩
        have hconv : ∀ p : ClosedD2 × ClosedD2,
            lam • (WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1] : Euc 2) =
              WithLp.toLp 2 ![-((σ p).2 : Euc 2) 0, ((σ p).2 : Euc 2) 1] := fun p => by
          ext i; fin_cases i <;> simp [σ, smul_eq_mul]
        have hEq' : g_clear.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
            ((2 * T.latR)⁻¹ • ((σ a).1 : Euc 2))),
            WithLp.toLp 2 ![-((σ a).2 : Euc 2) 0, ((σ a).2 : Euc 2) 1]) =
            g_clear.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
            ((2 * T.latR)⁻¹ • ((σ b').1 : Euc 2))),
            WithLp.toLp 2 ![-((σ b').2 : Euc 2) 0, ((σ b').2 : Euc 2) 1]) := by
          rw [← hconv a, ← hconv b']; exact hEq
        exact hσ_inj (hInj ha hb hEq') }
  have hPrep' : PreparedFramedPipeReplacement D_raw' D_tubed' g_clear' := by
    refine ⟨T', ?_, ?_, ?_⟩
    · intro p hp
      change D_tubed.framing (hMap p) = D_raw.framing (hMap p)
      exact h_out (hMap p) hp
    · intro p hp1 hp2
      have hmu_p : mu (p.1 : Euc 2) = lam := hmu_in p.1 (hBall_sub p.1 hp2.le)
      change D_tubed.framing (hMap p) = _
      rw [h_tube (hMap p) hp1 hp2]
      change T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), mu (p.1 : Euc 2) • (p.2 : Euc 2)))) =
        T.pipeChart.scaledEmbed (modelFramedTube4D (lam * T.η)
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2))))
      rw [hmu_p, swarmW09C_modelFramedTube4D_scale]
    · intro p hp
      have hmu_p : mu (p.1 : Euc 2) = lam :=
        hmu_in p.1 (hBall_sub p.1 (hp.trans (by linarith [T.ρ₀_pos])))
      change D_tubed.framing (hMap p) = g_clear.extMap (_, lam • WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])
      rw [h_in (hMap p) hp]
      refine congrArg g_clear.extMap (Prod.ext rfl ?_)
      ext i; fin_cases i <;> simp [hMap, wMap, hmu_p, smul_eq_mul]
  refine ⟨D_raw', D_tubed', g_clear', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPrep', ?_, ?_, ?_⟩
  · ext x; exact congrArg D_raw.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  · ext x; exact congrArg D_tubed.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  · ext y; exact congrArg g_clear.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  · rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩
  · rintro _ ⟨q, rfl⟩; exact ⟨sMap q, rfl⟩
  · intro p hp
    have hm1 : mu (p.1 : Euc 2) = 1 := hmu_out p.1 hp
    change D_tubed.framing (hMap p) = D_tubed.framing p
    congr 1; ext <;> simp [hMap, wMap, hm1]
  · intro p hp
    have hm1 : mu (p.1 : Euc 2) = 1 := hmu_out p.1 hp
    change D_raw.framing (hMap p) = D_raw.framing p
    congr 1; ext <;> simp [hMap, wMap, hm1]
  · intro p hp
    have hml : mu (p.1 : Euc 2) = lam := hmu_in p.1 hp
    exact congrArg D_tubed.framing (Prod.ext rfl (Subtype.ext (congrArg (· • (p.2 : Euc 2)) hml)))
  · intro p; exact ⟨wMap p, rfl⟩
  · intro p
    exact swarmW04D_bij_comp D_raw.contMDiff_extMap.contMDiffAt
      (by rw [hΘ_h]; exact hDraw_bij (hMap p))
      (hΘ_cd.differentiable (by simp) _) (hΘ_bij _)
  · intro p
    exact swarmW04D_bij_comp D_tubed.contMDiff_extMap.contMDiffAt
      (by rw [hΘ_h]; exact hDtub_bij (hMap p))
      (hΘ_cd.differentiable (by simp) _) (hΘ_bij _)
  · intro y v
    have h := swarmW09C_sphere_scale_bij g_clear hg_bij hlam0 hlam1 y v
    have hpt_eq : g_clear'.framing (y, v) = g_clear.extMap (y.1, lam • (v : Euc 2)) :=
      (g_clear.extMap_eq y (sMap (y, v)).2).symm
    have hfun_eq : sphereLocalFramedMap4D g_clear' y =
        fun z : Euc4 => g_clear.extMap (sphereLocalParam4D y (euc4ToEuc2Prod z).1,
          lam • (euc4ToEuc2Prod z).2) := rfl
    rw [hpt_eq, hfun_eq]; exact h

/-- **Closed-Obstacle Clearing via Central `λ`-Thinning**:
If `D_tubed.core` avoids a closed set `W_cl` AND `D_tubed.framing` avoids `W_cl` on `{R_in ≤ ‖p.1‖}`,
then choosing a small enough `lam ∈ (0, 1]` makes ALL of `Set.range D_tubed'.framing` avoid `W_cl`
while preserving `PreparedFramedPipeReplacement`, `.core`, `{R_out ≤ ‖p.1‖}`, and `bij_fderiv`! -/
theorem swarmW09C_thin_pipeReplacement_avoid_closed
    {K : Set M} {b : FramedDiskBoundary M K}
    (D_raw D_tubed : CInfFramedDisc b) (g_clear : CInfFramedSphere M K)
    (T : SmoothPipeTubingData D_raw g_clear)
    (h_out : ∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ →
      D_tubed.framing p = D_raw.framing p)
    (h_tube : ∀ p : StandardHandle, 1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ →
      ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
      D_tubed.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2)))))
    (h_in : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
      D_tubed.framing p = g_clear.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
        ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
        WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))
    (hDraw_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_raw.extMap (handleToEuc4 p)) ∘ D_raw.extMap) (handleToEuc4 p)))
    (hDtub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_tubed.extMap (handleToEuc4 p)) ∘ D_tubed.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_clear.framing (y, v)) ∘ sphereLocalFramedMap4D g_clear y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {R_in R_out : ℝ} (hRin_pos : 0 < R_in) (hRin_lt : R_in < R_out) (hRout_le : R_out ≤ 1)
    (hBall_sub : ∀ x : Euc 2, ‖x - T.x₀‖ ≤ T.ρ₀ → ‖x‖ ≤ R_in)
    {W_cl : Set M} (hW_cl : IsClosed W_cl)
    (hCore_disj : Disjoint (Set.range D_tubed.core) W_cl)
    (hOuter_disj : ∀ p : StandardHandle, R_in ≤ ‖(p.1 : Euc 2)‖ → D_tubed.framing p ∉ W_cl) :
    ∃ (D_raw' D_tubed' : CInfFramedDisc b) (g_clear' : CInfFramedSphere M K),
      D_raw'.core = D_raw.core ∧
      D_tubed'.core = D_tubed.core ∧
      g_clear'.core = g_clear.core ∧
      Set.range D_raw'.framing ⊆ Set.range D_raw.framing ∧
      Set.range D_tubed'.framing ⊆ Set.range D_tubed.framing ∧
      Set.range g_clear'.framing ⊆ Set.range g_clear.framing ∧
      (∀ p : StandardHandle, R_out ≤ ‖(p.1 : Euc 2)‖ → D_tubed'.framing p = D_tubed.framing p) ∧
      (∀ p : StandardHandle, R_out ≤ ‖(p.1 : Euc 2)‖ → D_raw'.framing p = D_raw.framing p) ∧
      PreparedFramedPipeReplacement D_raw' D_tubed' g_clear' ∧
      Disjoint (Set.range D_tubed'.framing) W_cl ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_raw'.extMap (handleToEuc4 p)) ∘ D_raw'.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_tubed'.extMap (handleToEuc4 p)) ∘ D_tubed'.extMap) (handleToEuc4 p))) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_clear'.framing (y, v)) ∘ sphereLocalFramedMap4D g_clear' y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF_cont : Continuous (fun q : ClosedD2 × ClosedD2 => D_tubed.framing q) :=
    D_tubed.framing.continuous
  have hopen : IsOpen (D_tubed.framing ⁻¹' W_clᶜ) :=
    hW_cl.isOpen_compl.preimage hF_cont
  have hmem : ∀ x : ClosedD2, (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈
      D_tubed.framing ⁻¹' W_clᶜ := fun x =>
    Set.disjoint_left.mp hCore_disj ⟨x, rfl⟩
  obtain ⟨U, V, _, hVo, _, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    hopen (by rintro ⟨x, w⟩ ⟨_, rfl⟩; exact hmem x)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  let lam : ℝ := min 1 (δ / 2)
  have hlam0 : 0 < lam := lt_min zero_lt_one (half_pos hδ_pos)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hlam_lt : lam < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  obtain ⟨D_raw', D_tubed', g_clear', hcr, hct, hcg, hrr, hrt, hrg, houtT, houtR, hinT, hfibT,
      hPrep', hbr, hbt, hbg⟩ :=
    swarmW09C_thin_pipeReplacement_central D_raw D_tubed g_clear T h_out h_tube h_in
      hDraw_bij hDtub_bij hg_bij hRin_pos hRin_lt hRout_le hBall_sub hlam0 hlam1
  refine ⟨D_raw', D_tubed', g_clear', hcr, hct, hcg, hrr, hrt, hrg, houtT, houtR, hPrep', ?_, hbr, hbt, hbg⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hpW
  by_cases hp_in : ‖(p.1 : Euc 2)‖ ≤ R_in
  · rw [hinT p hp_in] at hpW
    let w' : ClosedD2 := ⟨lam • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]
      nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)]⟩
    have hw'_ball : w' ∈ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) δ := by
      rw [Metric.mem_ball]
      change dist (lam • (p.2 : Euc 2)) 0 < δ
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam0.le]
      have h1 := norm_le_one_of_closedD2 p.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    exact hUV (Set.mk_mem_prod (by exact ‹Set.univ ⊆ U› (Set.mem_univ p.1)) (hδ_sub hw'_ball)) hpW
  · obtain ⟨w', hw'⟩ := hfibT p
    rw [hw'] at hpW
    exact hOuter_disj (p.1, w') (le_of_not_ge hp_in) hpW

end CentralPipeThinning

/-! ## Section 2: Uniform Constant-Pushoff Radii on `B : SwarmW12PreparedStage3Bundle` -/

section UniformPushoffRadii

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW09C_sphere_core_avoid_bodyObstacle
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (i : ι) (y : SphereS2)
    (hy : y ≠ B.setup.Gfill.u₀ i) :
    (B.S3.S.G' i).core y ∉ B.S3.pkg.bodyObstacle_v4 := by
  intro hmem
  rcases hmem with (hStage | hCol) | hBody
  · rcases hStage with (hK | hBdy) | hF
    · exact Set.disjoint_left.mp (B.S3.S.G' i).disjoint_K ((B.S3.S.G' i).range_core_subset ⟨y, rfl⟩) hK
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hBdy
      rw [B.hG_eq] at hj
      exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨y, rfl⟩) hj
    · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hF
      rw [B.hcoreF j] at hx
      rw [B.hG_eq] at hx
      by_cases hji : j = i
      · subst j
        exact hy (A.diag_unique i x (B.setup.Gfill.x₀ i) y (B.setup.Gfill.u₀ i) hx (B.setup.Gfill.hit₀ i)).2
      · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨y, rfl⟩
  · obtain ⟨k, p, hp, hpEq⟩ := mem_iUnion.mp hCol
    rw [B.houterCollar_eq k] at hpEq
    have hmem_big : (B.S3.S.G' i).core y ∈ B.setup.Gfill.O_big :=
      B.setup.hcol_sub_big (B.eκ k) ⟨p, hp, hpEq⟩
    have hmem_col : (A.G i).core y ∈ Set.range (B.setup.itemR (B.eκ k)).outerCollar.collarMap := by
      rw [← B.hG_eq]; exact ⟨p, hpEq⟩
    have hsub_N : Set.range (B.setup.itemR (B.eκ k)).outerCollar.collarMap ⊆ B.setup.C.F.N (B.eκ k) := by
      rintro _ ⟨q, rfl⟩
      rw [← (B.setup.itemR (B.eκ k)).collarExt_eq q]
      exact interior_subset ((B.setup.itemR (B.eκ k)).collarExt_sub_N
        ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
    exact Set.disjoint_left.mp (B.setup.C.F.N_avoid (B.eκ k)) (hsub_N hmem_col)
      (Or.inr (mem_iUnion.mpr ⟨i, y, rfl⟩))
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
    have hk_img : (B.S3.S.G' i).core y ∈ (B.S3.pkg.CC.chart k).chart.imgBall :=
      B.S3.pkg.body_and_puncture_subset_imgBall k hk
    exact Set.disjoint_left.mp (B.S3.pkg.CC.avoids_G k i) hk_img ⟨y, rfl⟩

private lemma swarmW09C_sphere_core_avoid_corners_and_collars
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (i : ι) :
    Disjoint (Set.range (B.S3.S.G' i).core)
      (⋃ k : B.S3.S.κ,
        (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∪
        Set.range (B.S3.S.outerCollar k).collarMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ hU
  obtain ⟨k, hk | hcol⟩ := mem_iUnion.mp hU
  · have hsub := (B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le
    exact Set.disjoint_left.mp (B.S3.pkg.CC.avoids_G k i) (hsub hk) ⟨y, rfl⟩
  · obtain ⟨p, hpEq⟩ := hcol
    rw [B.houterCollar_eq k] at hpEq
    have hsub_N : Set.range (B.setup.itemR (B.eκ k)).outerCollar.collarMap ⊆ B.setup.C.F.N (B.eκ k) := by
      rintro _ ⟨q, rfl⟩
      rw [← (B.setup.itemR (B.eκ k)).collarExt_eq q]
      exact interior_subset ((B.setup.itemR (B.eκ k)).collarExt_sub_N
        ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
    exact Set.disjoint_left.mp (B.setup.C.F.N_avoid (B.eκ k)) (hsub_N ⟨p, hpEq⟩)
      (Or.inr (mem_iUnion.mpr ⟨i, y, by rw [← B.hG_eq]⟩))

private lemma swarmW09C_isCompact_outerCollarAnnulus :
    IsCompact outerCollarAnnulus := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact

private lemma swarmW09C_continuous_outerCollarMap
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    Continuous (B.S3.S.outerCollar k).collarMap := by
  have hEq : (B.S3.S.outerCollar k).collarMap =
      fun p : outerCollarAnnulus => B.S3.collarExt k (handleToEuc4 p.1) :=
    funext fun p => (B.S3.collarExt_eq k p).symm
  rw [hEq]
  exact (B.S3.collarExt_smooth k).continuousOn.comp_continuous
    (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
    (B.S3.collarDomain_contains k)

private lemma swarmW09C_isClosed_corners_and_collars
    (B : SwarmW12PreparedStage3Bundle η_fill P A) :
    IsClosed (⋃ k : B.S3.S.κ,
      (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∪
      Set.range (B.S3.S.outerCollar k).collarMap) := by
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp swarmW09C_isCompact_outerCollarAnnulus
  have hlf : LocallyFinite (fun k : B.S3.S.κ =>
      (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∪
      Set.range (B.S3.S.outerCollar k).collarMap) := by
    have hlf1 : LocallyFinite (fun k : B.S3.S.κ =>
        (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
      B.S3.pkg.CC.locally_finite.subset fun k =>
        (B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le
    have hlf2 : LocallyFinite (fun k : B.S3.S.κ => Set.range (B.S3.S.outerCollar k).collarMap) := by
      have hsub : ∀ k : B.S3.S.κ, Set.range (B.S3.S.outerCollar k).collarMap ⊆
          B.setup.C.F.N (B.eκ k) := fun k => by
        rintro _ ⟨q, rfl⟩
        rw [B.houterCollar_eq k]
        change (B.setup.itemR (B.eκ k)).outerCollar.collarMap q ∈ _
        rw [← (B.setup.itemR (B.eκ k)).collarExt_eq q]
        exact interior_subset ((B.setup.itemR (B.eκ k)).collarExt_sub_N
          ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact (B.setup.C.F.N_lf.comp_injective B.eκ.injective).subset hsub
    intro x
    obtain ⟨t₁, ht₁, hf₁⟩ := hlf1 x
    obtain ⟨t₂, ht₂, hf₂⟩ := hlf2 x
    refine ⟨t₁ ∩ t₂, inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun k ⟨y, hyU, hy1, hy2⟩ =>
      hyU.elim (fun h => Or.inl ⟨y, h, hy1⟩) (fun h => Or.inr ⟨y, h, hy2⟩)⟩
  refine hlf.isClosed_iUnion fun k => ?_
  have h1 : IsCompact ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((B.S3.pkg.CC.chart k).chart.scaledEmbed_continuousOn (B.S3.pkg.CC.chart k).scale_four.le)
  have h2 : IsCompact (Set.range (B.S3.S.outerCollar k).collarMap) :=
    isCompact_range (swarmW09C_continuous_outerCollarMap B k)
  exact h1.isClosed.union h2.isClosed

omit [SecondCountableTopology M] in
private lemma swarmW09C_sphere_pushoff_avoid_closed_of_core_avoid
    (G : CInfFramedSphere M K) {E : Set M} (hE_cl : IsClosed E)
    (hCore : Disjoint (Set.range G.core) E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε →
      Disjoint (Set.range (G.parallelPushoff v)) E := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcont : Continuous (fun q : SphereS2 × Euc 2 => G.extMap (q.1.1, q.2)) :=
    G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨U, V, _, hVo, hUsub, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hE_cl.isOpen_compl.preimage hcont) (by
      rintro ⟨y, v⟩ ⟨_, rfl⟩
      change G.extMap (y.1, 0) ∉ E
      rw [G.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩]
      exact Set.disjoint_left.mp hCore ⟨y, rfl⟩)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  refine ⟨ε, hε_pos, fun v hv => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ hmem
  have hvV : (v : Euc 2) ∈ V := hε_sub (by simpa [Metric.mem_ball] using hv)
  have hnot := hUV (Set.mk_mem_prod (hUsub (Set.mem_univ y)) hvV)
  change G.extMap (y.1, v.1) ∉ E at hnot
  rw [G.extMap_eq y v] at hnot
  exact hnot hmem

private lemma swarmW09C_finite_interacting_spheres
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (i : ι) :
    {j : ι | (Set.range (B.S3.S.G' i).framing ∩ Set.range (B.S3.S.G' j).framing).Nonempty}.Finite := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hlf : LocallyFinite (fun j : ι => Set.range (B.S3.S.G' j).framing) :=
    B.S3.S.FG'_lf.subset fun j => Set.subset_union_right
  have hcov : ∀ x ∈ Set.range (B.S3.S.G' i).framing,
      ∃ U, IsOpen U ∧ x ∈ U ∧ {j : ι | (Set.range (B.S3.S.G' j).framing ∩ U).Nonempty}.Finite := fun x _ => by
    obtain ⟨U, hU, hfin⟩ := hlf x
    obtain ⟨W, hWU, hWo, hxW⟩ := _root_.mem_nhds_iff.mp hU
    exact ⟨W, hWo, hxW, hfin.subset fun j ⟨y, hyG, hyW⟩ => ⟨y, hyG, hWU hyW⟩⟩
  choose U hUo hxU hUfin using hcov
  obtain ⟨t, ht⟩ := (isCompact_range (B.S3.S.G' i).framing.continuous).elim_finite_subcover
    (fun x : Set.range (B.S3.S.G' i).framing => U x.1 x.2) (fun x => hUo x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
  refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset ?_
  rintro j ⟨y, hyi, hyj⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht hyi)
  exact Set.mem_biUnion hxt ⟨y, hyj, hyU⟩

/-- **Uniform Constant-Pushoff Radii Bundle on `B : SwarmW12PreparedStage3Bundle η_fill P A`**:
Packages a per-sphere radius `ε_G : ι → ℝ` (`0 < ε_G i ≤ 1 / 4`) and pole-clearance margin
`δ_pole : ι → ℝ` (`0 < δ_pole i`) simultaneously governing ALL constant pushoffs `(G' i)_v` with
`‖v‖ < ε_G i`: unique transverse `F'–G'` hits, off-diagonal and same-sphere `G'–G'` stability,
`bodyObstacle_v4` / corner / collar avoidance, and `η_fill`-controlled `bodyObstacle_v4`-avoiding
Clause-6 filling-disc upgrades! -/
structure SwarmW09CUniformG'Radii
    (B : SwarmW12PreparedStage3Bundle η_fill P A) where
  ε_G : ι → ℝ
  hε_pos : ∀ i, 0 < ε_G i
  hε_le : ∀ i, ε_G i ≤ 1 / 4
  δ_pole : ι → ℝ
  hδ_pole_pos : ∀ i, 0 < δ_pole i
  /-- Unique transverse hit of `(G' i)_v` on `F' i`, strictly near `(x₀ i, u₀ i)` and avoiding
  all other `F' l` (`l ≠ i`). -/
  unique_F_hit : ∀ (i : ι) (v : ClosedD2), ‖(v : Euc 2)‖ < ε_G i →
    ∃ (x_v : ClosedD2) (u_v : SphereS2),
      (B.S3.S.F' i).core x_v = (B.S3.S.G' i).parallelPushoff v u_v ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (B.S3.S.F' i))
        (fun u : Euc 2 => (B.S3.S.G' i).extMap (sphereLocalParam4D u_v u, (v : Euc 2)))
        x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
      (∀ (x : ClosedD2) (u : SphereS2), (B.S3.S.F' i).core x = (B.S3.S.G' i).parallelPushoff v u →
        x = x_v ∧ u = u_v) ∧
      (∀ l : ι, l ≠ i → Disjoint (Set.range ((B.S3.S.G' i).parallelPushoff v)) (Set.range (B.S3.S.F' l).core)) ∧
      (∀ y : SphereS2, y ≠ u_v → (B.S3.S.G' i).parallelPushoff v y ∉ B.S3.pkg.bodyObstacle_v4)
  /-- Full avoidance of all corner charts `closedBall 0 4` and all outer collars. -/
  avoid_corners_collars : ∀ (i : ι) (v : ClosedD2), ‖(v : Euc 2)‖ < ε_G i →
    Disjoint (Set.range ((B.S3.S.G' i).parallelPushoff v))
      (⋃ k : B.S3.S.κ,
        (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∪
        Set.range (B.S3.S.outerCollar k).collarMap)
  /-- Distinct-sphere constant-pushoff stability + opposite-sign involution + `bodyObstacle_v4`-avoiding
  `η_fill` filling-disc upgrade for ANY pole-fixing sphere reparametrizations! -/
  stab_ne : ∀ (i j : ι) (_hij : i ≠ j) (v₁ v₂ : ClosedD2)
    (hv₁ : ‖(v₁ : Euc 2)‖ < ε_G i) (hv₂ : ‖(v₂ : Euc 2)‖ < ε_G j)
    (u_g1 u_g2 : SphereS2),
      (∀ y : SphereS2, y ≠ u_g1 → (B.S3.S.G' i).parallelPushoff v₁ y ∉ B.S3.pkg.bodyObstacle_v4) →
      (∀ y : SphereS2, y ≠ u_g2 → (B.S3.S.G' j).parallelPushoff v₂ y ∉ B.S3.pkg.bodyObstacle_v4) →
      (∃ x₁, (B.S3.S.F' i).core x₁ = (B.S3.S.G' i).parallelPushoff v₁ u_g1) →
      (∃ x₂, (B.S3.S.F' j).core x₂ = (B.S3.S.G' j).parallelPushoff v₂ u_g2) →
      let H₁ := normalShearSphere (B.S3.S.G' i) (fun _ => v₁.1) contDiff_const
        (fun _ => by linarith [hε_le i, hv₁]) (B.hG_bij i)
      let H₂ := normalShearSphere (B.S3.S.G' j) (fun _ => v₂.1) contDiff_const
        (fun _ => by linarith [hε_le j, hv₂]) (B.hG_bij j)
      ∃ inv : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2} →
              {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2}),
          δ_pole i ≤ dist p.1.1 u_g1 ∧ δ_pole j ≤ dist p.1.2 u_g2) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2}),
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ p.1.1) (sphereLocalCoreMap4D H₂ p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2}),
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ (inv p).1.1) (sphereLocalCoreMap4D H₂ (inv p).1.2)
            (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2) =
          -manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ p.1.1) (sphereLocalCoreMap4D H₂ p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2})
          (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
          ψ₁ (swarmW10StereoAtInv u_g1 w₁) = p.1.1 →
          ψ₁ (swarmW10StereoAtInv u_g1 w₂) = (inv p).1.1 →
          ψ₂ (swarmW10StereoAtInv u_g2 z₁) = p.1.2 →
          ψ₂ (swarmW10StereoAtInv u_g2 z₂) = (inv p).1.2 →
          (∀ t : Set.Icc (0 : ℝ) 1,
            f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₁
                (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' j).parallelPushoff v₂
                (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D))
  /-- Same-sphere constant-pushoff stability (both `v₁ ≠ v₂` AND `v₁ = v₂`) + opposite-sign involution +
  `bodyObstacle_v4`-avoiding `η_fill` filling-disc upgrade! -/
  stab_same : ∀ (i : ι) (v₁ v₂ : ClosedD2)
    (hv₁ : ‖(v₁ : Euc 2)‖ < ε_G i) (hv₂ : ‖(v₂ : Euc 2)‖ < ε_G i)
    (u_g1 u_g2 : SphereS2),
      (∀ y : SphereS2, y ≠ u_g1 → (B.S3.S.G' i).parallelPushoff v₁ y ∉ B.S3.pkg.bodyObstacle_v4) →
      (∀ y : SphereS2, y ≠ u_g2 → (B.S3.S.G' i).parallelPushoff v₂ y ∉ B.S3.pkg.bodyObstacle_v4) →
      (∃ x₁, (B.S3.S.F' i).core x₁ = (B.S3.S.G' i).parallelPushoff v₁ u_g1) →
      (∃ x₂, (B.S3.S.F' i).core x₂ = (B.S3.S.G' i).parallelPushoff v₂ u_g2) →
      let H₁ := normalShearSphere (B.S3.S.G' i) (fun _ => v₁.1) contDiff_const
        (fun _ => by linarith [hε_le i, hv₁]) (B.hG_bij i)
      let H₂ := normalShearSphere (B.S3.S.G' i) (fun _ => v₂.1) contDiff_const
        (fun _ => by linarith [hε_le i, hv₂]) (B.hG_bij i)
      ∃ inv : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2} →
              {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2}),
          δ_pole i ≤ dist p.1.1 u_g1 ∧ δ_pole i ≤ dist p.1.2 u_g2) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2}),
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ p.1.1) (sphereLocalCoreMap4D H₂ p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2}),
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ (inv p).1.1) (sphereLocalCoreMap4D H₂ (inv p).1.2)
            (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2) =
          -manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D H₁ p.1.1) (sphereLocalCoreMap4D H₂ p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) ∧
        (∀ (p : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2})
          (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
          ψ₁ (swarmW10StereoAtInv u_g1 w₁) = p.1.1 →
          ψ₁ (swarmW10StereoAtInv u_g1 w₂) = (inv p).1.1 →
          ψ₂ (swarmW10StereoAtInv u_g2 z₁) = p.1.2 →
          ψ₂ (swarmW10StereoAtInv u_g2 z₂) = (inv p).1.2 →
          (∀ t : Set.Icc (0 : ℝ) 1,
            f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₁
                (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₂
                (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D))

set_option maxHeartbeats 2400000 in
/-- **Unconditional Existence of `SwarmW09CUniformG'Radii B`**. -/
theorem swarmW09C_exists_uniform_G'_pushoff_radii
    (B : SwarmW12PreparedStage3Bundle η_fill P A) :
    Nonempty (SwarmW09CUniformG'Radii B) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hObs_cl : IsClosed B.S3.pkg.bodyObstacle_v4 := by
    unfold SwarmW07CliffordPackage.bodyObstacle_v4
    have h1 : IsClosed (stage3WhitneyObstacle P B.S3.S.F') := by
      unfold stage3WhitneyObstacle
      refine P.isClosed_K_union_bdy.union ?_
      exact (B.S3.S.FG'_lf.subset fun i => (B.S3.S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (B.S3.S.F' i).core.continuous).isClosed
    have h2 : IsClosed (⋃ m : B.S3.S.κ, (B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
      have hlf : LocallyFinite (fun m : B.S3.S.κ =>
          (B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
        refine (B.setup.C.F.N_lf.comp_injective B.eκ.injective).subset fun m => ?_
        rintro _ ⟨q, _, rfl⟩
        rw [B.houterCollar_eq m]
        change (B.setup.itemR (B.eκ m)).outerCollar.collarMap q ∈ _
        rw [← (B.setup.itemR (B.eκ m)).collarExt_eq q]
        exact interior_subset ((B.setup.itemR (B.eκ m)).collarExt_sub_N
          ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      refine hlf.isClosed_iUnion fun m => ?_
      have hch_cpt : IsCompact outerCollarClosedHalf := by
        have : CompactSpace outerCollarAnnulus :=
          isCompact_iff_compactSpace.mp swarmW09C_isCompact_outerCollarAnnulus
        exact (isClosed_le continuous_const
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
      exact (hch_cpt.image (swarmW09C_continuous_outerCollarMap B m)).isClosed
    have h3 : IsClosed (⋃ m : B.S3.S.κ, (B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift m).punctureCap.disc.framing) := by
      have hlf : LocallyFinite (fun m : B.S3.S.κ =>
          (B.S3.pkg.lift m).model.toThickened.thickening ∪
          Set.range (B.S3.pkg.lift m).punctureCap.disc.framing) :=
        B.S3.pkg.CC.locally_finite.subset fun m => B.S3.pkg.body_and_puncture_subset_imgBall m
      refine hlf.isClosed_iUnion fun m => ?_
      have hpa : IsCompact (Set.range (B.S3.pkg.lift m).punctureCap.disc.framing) :=
        isCompact_range (B.S3.pkg.lift m).punctureCap.disc.framing.continuous
      have hth : IsCompact (B.S3.pkg.lift m).model.toThickened.thickening :=
        (B.S3.pkg.lift m).model.toThickened.isCompact_thickening
      exact hth.isClosed.union hpa.isClosed
    exact (h1.union h2).union h3
  -- Small radius relation for `A.G i`
  have hG_fine_sm : ∀ i : ι,
      HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (B.S3.S.G' i).framing) := by
    intro i
    rw [B.hG_eq]
    have hle : ∀ t : HalfLine,
        p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤ swarmW12FineFillRadius η_fill t := fun t => by
      have h1 : p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
          stage4PieceRadius_A3 η_fill t := swarmW02_cassonRadius_le_piece η_fill t
      have h2 : stage4PieceRadius_A3 η_fill t ≤ p1aRebasedOuterRadius η_fill t :=
        stage4PieceRadius_le_outer η_fill t
      have h3 : p1aRebasedOuterRadius η_fill t ≤ swarmW12FineFillRadius η_fill t := by
        unfold p1aRebasedOuterRadius swarmW12FineFillRadius
        exact (chainControlRadius_le_self _ (by omega) t).trans
          (chainControlRadius_le_self _ (by omega) t)
      exact h1.trans (h2.trans h3)
    exact hasControlDiameter_mono_radius hle (A.G_small i)
  -- Per-pair `swarmW12_upgrade_core_filling_via_reparam` tolerances (`i ≠ j` and `i = j`):
  have hUp_ne : ∀ (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
      ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
        ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ‖v₁.1‖ < δ_v → ‖v₂.1‖ < δ_v →
          dist u_g1 (B.setup.Gfill.u₀ i) < δ_pt → dist u_g2 (B.setup.Gfill.u₀ j) < δ_pt →
          ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
          dist (ψ₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δ_pt →
          dist (ψ₁ (swarmW10StereoAtInv u_g1 w₂)) (B.setup.Gfill.inv_ne i j hij p).1.1 < δ_pt →
          dist (ψ₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δ_pt →
          dist (ψ₂ (swarmW10StereoAtInv u_g2 z₂)) (B.setup.Gfill.inv_ne i j hij p).1.2 < δ_pt →
          (∀ y : SphereS2, y ≠ u_g1 → (B.S3.S.G' i).parallelPushoff v₁ y ∉ B.S3.pkg.bodyObstacle_v4) →
          (∀ y : SphereS2, y ≠ u_g2 → (B.S3.S.G' j).parallelPushoff v₂ y ∉ B.S3.pkg.bodyObstacle_v4) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₁
                (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' j).parallelPushoff v₂
                (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D) := fun i j hij p => by
    have hsm_i := hG_fine_sm i
    have hsm_j := hG_fine_sm j
    have hav_i : ∀ y : SphereS2, y ≠ B.setup.Gfill.u₀ i → (A.G i).core y ∉ B.S3.pkg.bodyObstacle_v4 :=
      fun y hy => by rw [← B.hG_eq]; exact swarmW09C_sphere_core_avoid_bodyObstacle B i y hy
    have hav_j : ∀ y : SphereS2, y ≠ B.setup.Gfill.u₀ j → (A.G j).core y ∉ B.S3.pkg.bodyObstacle_v4 :=
      fun y hy => by rw [← B.hG_eq]; exact swarmW09C_sphere_core_avoid_bodyObstacle B j y hy
    rw [B.hG_eq] at hsm_i hsm_j
    obtain ⟨δ_pt, δ_v, hδp, hδv, hspec⟩ := swarmW12_upgrade_core_filling_via_reparam
      η_fill P.continuous_r hObs_cl (A.G i) (A.G j) hsm_i hsm_j
      (B.setup.Gfill.u₀ i) (B.setup.Gfill.u₀ j)
      p.1.1 (B.setup.Gfill.inv_ne i j hij p).1.1
      p.1.2 (B.setup.Gfill.inv_ne i j hij p).1.2
      p.2 (B.setup.Gfill.inv_ne i j hij p).2
      (B.setup.Gfill.ne_avoid_pole i j hij p).1
      (B.setup.Gfill.ne_avoid_pole i j hij (B.setup.Gfill.inv_ne i j hij p)).1
      (B.setup.Gfill.ne_avoid_pole i j hij p).2
      (B.setup.Gfill.ne_avoid_pole i j hij (B.setup.Gfill.inv_ne i j hij p)).2
      hav_i hav_j (B.setup.D_ne_fine i j hij p) (B.setup.D_ne_fine_bdy i j hij p)
      (B.hZfine_disj_bodyObs.mono_left (B.setup.D_ne_fine_sub i j hij p))
      (B.setup.D_ne_fine_sm i j hij p)
    refine ⟨δ_pt, δ_v, hδp, hδv, fun v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv₁ hv₂ hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hf_seg hg_seg => ?_⟩
    rw [B.hG_eq] at hav1 hav2 hf_seg hg_seg
    exact hspec v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv₁ hv₂ hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hf_seg hg_seg
  have hUp_self : ∀ (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
      ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
        ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ‖v₁.1‖ < δ_v → ‖v₂.1‖ < δ_v →
          dist u_g1 (B.setup.Gfill.u₀ i) < δ_pt → dist u_g2 (B.setup.Gfill.u₀ i) < δ_pt →
          ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
          dist (ψ₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δ_pt →
          dist (ψ₁ (swarmW10StereoAtInv u_g1 w₂)) (B.setup.Gfill.inv_self i p).1.1 < δ_pt →
          dist (ψ₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δ_pt →
          dist (ψ₂ (swarmW10StereoAtInv u_g2 z₂)) (B.setup.Gfill.inv_self i p).1.2 < δ_pt →
          (∀ y : SphereS2, y ≠ u_g1 → (B.S3.S.G' i).parallelPushoff v₁ y ∉ B.S3.pkg.bodyObstacle_v4) →
          (∀ y : SphereS2, y ≠ u_g2 → (B.S3.S.G' i).parallelPushoff v₂ y ∉ B.S3.pkg.bodyObstacle_v4) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₁
                (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1,
            g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
              (B.S3.S.G' i).parallelPushoff v₂
                (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D) := fun i p => by
    have hsm_i := hG_fine_sm i
    have hav_i : ∀ y : SphereS2, y ≠ B.setup.Gfill.u₀ i → (A.G i).core y ∉ B.S3.pkg.bodyObstacle_v4 :=
      fun y hy => by rw [← B.hG_eq]; exact swarmW09C_sphere_core_avoid_bodyObstacle B i y hy
    rw [B.hG_eq] at hsm_i
    obtain ⟨δ_pt, δ_v, hδp, hδv, hspec⟩ := swarmW12_upgrade_core_filling_via_reparam
      η_fill P.continuous_r hObs_cl (A.G i) (A.G i) hsm_i hsm_i
      (B.setup.Gfill.u₀ i) (B.setup.Gfill.u₀ i)
      p.1.1 (B.setup.Gfill.inv_self i p).1.1
      p.1.2 (B.setup.Gfill.inv_self i p).1.2
      p.2.2 (B.setup.Gfill.inv_self i p).2.2
      (B.setup.Gfill.self_avoid_pole i p).1
      (B.setup.Gfill.self_avoid_pole i (B.setup.Gfill.inv_self i p)).1
      (B.setup.Gfill.self_avoid_pole i p).2
      (B.setup.Gfill.self_avoid_pole i (B.setup.Gfill.inv_self i p)).2
      hav_i hav_i (B.setup.D_self_fine i p) (B.setup.D_self_fine_bdy i p)
      (B.hZfine_disj_bodyObs.mono_left (B.setup.D_self_fine_sub i p))
      (B.setup.D_self_fine_sm i p)
    refine ⟨δ_pt, δ_v, hδp, hδv, fun v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv₁ hv₂ hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hf_seg hg_seg => ?_⟩
    rw [B.hG_eq] at hav1 hav2 hf_seg hg_seg
    exact hspec v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv₁ hv₂ hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hf_seg hg_seg
  choose δp_ne δv_ne hδp_ne_pos hδv_ne_pos hUp_ne_spec using hUp_ne
  choose δp_self δv_self hδp_self_pos hδv_self_pos hUp_self_spec using hUp_self
  -- For each `i : ι`, finite set of interacting spheres `J i` and uniform point/pole tolerance `δ_i`
  let J (i : ι) : Set ι :=
    {j : ι | (Set.range (B.S3.S.G' i).framing ∩ Set.range (B.S3.S.G' j).framing).Nonempty}
  have hJ_fin : ∀ i, (J i).Finite := swarmW09C_finite_interacting_spheres B
  have hne_tr : ∀ (i j : ι), i ≠ j → ∀ y₁ y₂ : SphereS2,
      (B.S3.S.G' i).core y₁ = (B.S3.S.G' j).core y₂ →
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (B.S3.S.G' i) y₁) (sphereLocalCoreMap4D (B.S3.S.G' j) y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := by
    intro i j hij y₁ y₂ hEq
    rw [B.hG_eq] at hEq ⊢
    rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> (dsimp only at h; rw [h]; decide)
  have hself_tr : ∀ (i : ι) (y₁ y₂ : SphereS2), y₁ ≠ y₂ →
      (B.S3.S.G' i).core y₁ = (B.S3.S.G' i).core y₂ →
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (B.S3.S.G' i) y₁) (sphereLocalCoreMap4D (B.S3.S.G' i) y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := by
    intro i y₁ y₂ hne hEq
    rw [B.hG_eq] at hEq ⊢
    rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> (dsimp only at h; rw [h]; decide)
  -- Choose per-pair `δ_pair i j` (for `i ≠ j`) and `δ_s i` (for `i = j`) smaller than pole separation / 3
  -- and all `δp_ne` / `δp_self` tolerances.
  have hδ_pair_ex : ∀ (i j : ι) (hij : i ≠ j),
      ∃ δ : ℝ, 0 < δ ∧
        (∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2},
          δ ≤ δp_ne i j hij p ∧ 3 * δ ≤ dist p.1.1 (B.setup.Gfill.u₀ i) ∧
          3 * δ ≤ dist p.1.2 (B.setup.Gfill.u₀ j)) := fun i j hij => by
    let S := {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}
    let _instFinS : Fintype S := (A.GG_ne_balanced i j hij).1.fintype
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · let f : S → ℝ := fun p => min (δp_ne i j hij p)
        (min (dist p.1.1 (B.setup.Gfill.u₀ i) / 3) (dist p.1.2 (B.setup.Gfill.u₀ j) / 3))
      refine ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun p _ => ?_, fun p => ?_⟩
      · exact lt_min (hδp_ne_pos i j hij p)
          (lt_min (div_pos (dist_pos.mpr (B.setup.Gfill.ne_avoid_pole i j hij p).1) (by norm_num))
            (div_pos (dist_pos.mpr (B.setup.Gfill.ne_avoid_pole i j hij p).2) (by norm_num)))
      · have hle := Finset.inf'_le f (Finset.mem_univ p)
        exact ⟨hle.trans (min_le_left _ _),
          by linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _))],
          by linarith [hle.trans ((min_le_right _ _).trans (min_le_right _ _))]⟩
    · refine ⟨1, zero_lt_one, fun p => False.elim (hne ⟨p, Finset.mem_univ p⟩)⟩
  have hδ_self_ex : ∀ i : ι,
      ∃ δ : ℝ, 0 < δ ∧
        (∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
          δ ≤ δp_self i p ∧ 3 * δ ≤ dist p.1.1 (B.setup.Gfill.u₀ i) ∧
          3 * δ ≤ dist p.1.2 (B.setup.Gfill.u₀ i)) := fun i => by
    let S := {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
    let _instFinS : Fintype S := (A.GG_self_balanced i).1.fintype
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · let f : S → ℝ := fun p => min (δp_self i p)
        (min (dist p.1.1 (B.setup.Gfill.u₀ i) / 3) (dist p.1.2 (B.setup.Gfill.u₀ i) / 3))
      refine ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun p _ => ?_, fun p => ?_⟩
      · exact lt_min (hδp_self_pos i p)
          (lt_min (div_pos (dist_pos.mpr (B.setup.Gfill.self_avoid_pole i p).1) (by norm_num))
            (div_pos (dist_pos.mpr (B.setup.Gfill.self_avoid_pole i p).2) (by norm_num)))
      · have hle := Finset.inf'_le f (Finset.mem_univ p)
        exact ⟨hle.trans (min_le_left _ _),
          by linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _))],
          by linarith [hle.trans ((min_le_right _ _).trans (min_le_right _ _))]⟩
    · refine ⟨1, zero_lt_one, fun p => False.elim (hne ⟨p, Finset.mem_univ p⟩)⟩
  choose δ_ne hδ_ne_pos hδ_ne_spec using hδ_pair_ex
  choose δ_sf hδ_sf_pos hδ_sf_spec using hδ_self_ex
  -- For each `i`, define `δ_pole i := min (δ_sf i) (inf_{j ∈ J i, j ≠ i} min (δ_ne i j) (δ_ne j i))`
  have hδ_pole_ex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_sf i ∧
      (∀ j ∈ J i, ∀ hij : i ≠ j, δ ≤ δ_ne i j hij ∧ δ ≤ δ_ne j i hij.symm) := fun i => by
    let _instFinJ : Fintype (J i) := (hJ_fin i).fintype
    let f : J i → ℝ := fun j => if hij : i = j.1 then δ_sf i
      else min (δ_ne i j.1 hij) (δ_ne j.1 i (Ne.symm hij))
    by_cases hne : (Finset.univ : Finset (J i)).Nonempty
    · refine ⟨min (δ_sf i) (Finset.univ.inf' hne f),
        lt_min (hδ_sf_pos i) ((Finset.lt_inf'_iff hne).mpr fun j _ => by
          dsimp only [f]; split_ifs with h
          · exact hδ_sf_pos i
          · exact lt_min (hδ_ne_pos i j.1 h) (hδ_ne_pos j.1 i (Ne.symm h))),
        min_le_left _ _, fun j hj hij => ?_⟩
      have hle : min (δ_sf i) (Finset.univ.inf' hne f) ≤ f ⟨j, hj⟩ :=
        (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ ⟨j, hj⟩))
      dsimp only [f] at hle; rw [dite_eq_right hij] at hle
      exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
    · refine ⟨δ_sf i, hδ_sf_pos i, le_rfl, fun j hj _ => False.elim (hne ⟨⟨j, hj⟩, Finset.mem_univ _⟩)⟩
  choose δ_pole hδ_pole_pos hδ_pole_sf hδ_pole_ne using hδ_pole_ex
  -- Stability radii from `Part3`:
  choose ε_st_ne hε_st_ne_pos hε_st_ne_le hst_ne using fun (i j : ι) (hij : i ≠ j) =>
    swarmW09C_twoSphere_constPushoff_stability_ne P.orient P.orient.chartSign_locallyConstant
      (B.S3.S.G' i) (B.S3.S.G' j) (B.hG_bij i) (B.hG_bij j) (hne_tr i j hij) (hδ_ne_pos i j hij)
  choose ε_st_sf hε_st_sf_pos hε_st_sf_le hst_sf using fun (i : ι) =>
    swarmW09C_twoSphere_constPushoff_stability_same P.orient P.orient.chartSign_locallyConstant
      (B.S3.S.G' i) (B.hG_bij i) (hself_tr i) (hδ_sf_pos i)
  -- Fill `δ_v` minimums per pair (`i ≠ j`) and per sphere (`i = j`):
  have hεv_ne_ex : ∀ (i j : ι) (hij : i ≠ j), ∃ ε : ℝ, 0 < ε ∧
      ∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}, ε ≤ δv_ne i j hij p := fun i j hij => by
    let S := {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}
    let _instFinS : Fintype S := (A.GG_ne_balanced i j hij).1.fintype
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · exact ⟨Finset.univ.inf' hne (δv_ne i j hij),
        (Finset.lt_inf'_iff hne).mpr fun p _ => hδv_ne_pos i j hij p,
        fun p => Finset.inf'_le _ (Finset.mem_univ p)⟩
    · exact ⟨1, zero_lt_one, fun p => False.elim (hne ⟨p, Finset.mem_univ p⟩)⟩
  have hεv_sf_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧
      ∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
        ε ≤ δv_self i p := fun i => by
    let S := {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
    let _instFinS : Fintype S := (A.GG_self_balanced i).1.fintype
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · exact ⟨Finset.univ.inf' hne (δv_self i),
        (Finset.lt_inf'_iff hne).mpr fun p _ => hδv_self_pos i p,
        fun p => Finset.inf'_le _ (Finset.mem_univ p)⟩
    · exact ⟨1, zero_lt_one, fun p => False.elim (hne ⟨p, Finset.mem_univ p⟩)⟩
  choose εv_ne hεv_ne_pos hεv_ne_le using hεv_ne_ex
  choose εv_sf hεv_sf_pos hεv_sf_le using hεv_sf_ex
  -- Unique `F' i ∩ (G' i)_v` hit within `δ_pole i` of `(x₀ i, u₀ i)`:
  have hF_uniq_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          (B.S3.S.F' i).core x_v = (B.S3.S.G' i).parallelPushoff v u_v ∧
          dist x_v (B.setup.Gfill.x₀ i) < δ_pole i ∧
          dist u_v (B.setup.Gfill.u₀ i) < δ_pole i ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (B.S3.S.F' i))
            (fun u : Euc 2 => (B.S3.S.G' i).extMap (sphereLocalParam4D u_v u, (v : Euc 2)))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ (x : ClosedD2) (u : SphereS2), (B.S3.S.F' i).core x = (B.S3.S.G' i).parallelPushoff v u →
            x = x_v ∧ u = u_v) := fun i => by
    have hdiag : (B.S3.S.F' i).core (B.setup.Gfill.x₀ i) = (B.S3.S.G' i).core (B.setup.Gfill.u₀ i) := by
      rw [B.hcoreF i, B.hG_eq]; exact B.setup.Gfill.hit₀ i
    have huniq : ∀ (x : ClosedD2) (u : SphereS2), (B.S3.S.F' i).core x = (B.S3.S.G' i).core u →
        x = B.setup.Gfill.x₀ i ∧ u = B.setup.Gfill.u₀ i := fun x u hEq => by
      rw [B.hcoreF i, B.hG_eq] at hEq
      exact A.diag_unique i x (B.setup.Gfill.x₀ i) u (B.setup.Gfill.u₀ i) hEq (B.setup.Gfill.hit₀ i)
    have htr : manifoldTransverseSign4D P.orient (discCoreMap4D (B.S3.S.F' i))
        (sphereLocalCoreMap4D (B.S3.S.G' i) (B.setup.Gfill.u₀ i))
        (B.setup.Gfill.x₀ i).1 (sphereLocalCoord4D (B.setup.Gfill.u₀ i)) ≠ 0 := by
      rw [B.hcoreMapF i, B.hG_eq]
      exact A.FG_transv i i (B.setup.Gfill.x₀ i) (B.setup.Gfill.u₀ i) (B.setup.Gfill.hit₀ i)
    have hdisj_bdy : Disjoint (Set.range (B.S3.S.G' i).framing) (Set.range (P.boundary i).map) := by
      rw [B.hG_eq]; exact A.G_disj_bdy i i
    exact swarmW12_disc_sphere_constPushoff_unique_near P.orient (B.S3.S.F' i) (B.S3.S.G' i)
      (B.hG_bij i) hdisj_bdy hdiag huniq htr (hδ_pole_pos i)
  choose ε_F hε_F_pos hε_F_le hF_uniq using hF_uniq_ex
  -- Avoidance of corners, collars, and foreign `F' l` (`l ≠ i`):
  have hAvoid_cc_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε →
      Disjoint (Set.range ((B.S3.S.G' i).parallelPushoff v))
        (⋃ k : B.S3.S.κ,
          (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∪
          Set.range (B.S3.S.outerCollar k).collarMap) := fun i =>
    swarmW09C_sphere_pushoff_avoid_closed_of_core_avoid (B.S3.S.G' i)
      (swarmW09C_isClosed_corners_and_collars B) (swarmW09C_sphere_core_avoid_corners_and_collars B i)
  choose ε_cc hε_cc_pos hAvoid_cc using hAvoid_cc_ex
  have hAvoid_F_other_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε →
      ∀ l : ι, l ≠ i → Disjoint (Set.range ((B.S3.S.G' i).parallelPushoff v)) (Set.range (B.S3.S.F' l).core) := fun i => by
    let E_F : Set M := ⋃ l : {l : ι // l ≠ i}, Set.range (B.S3.S.F' l.1).core
    have hEF_cl : IsClosed E_F := by
      have hlf : LocallyFinite (fun l : {l : ι // l ≠ i} => Set.range (B.S3.S.F' l.1).core) :=
        ((B.S3.S.FG'_lf.subset fun j => Set.subset_union_left).comp_injective Subtype.val_injective).subset
          fun l => (B.S3.S.F' l.1).range_core_subset
      exact hlf.isClosed_iUnion fun l => (isCompact_range (B.S3.S.F' l.1).core.continuous).isClosed
    have hcore : Disjoint (Set.range (B.S3.S.G' i).core) E_F := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, rfl⟩ hmem
      obtain ⟨⟨l, hli⟩, x, hx⟩ := mem_iUnion.mp hmem
      rw [B.hcoreF l, B.hG_eq] at hx
      exact Set.disjoint_left.mp (A.off_diag l i hli) ⟨x, hx⟩ ⟨y, rfl⟩
    obtain ⟨ε, hε0, hspec⟩ := swarmW09C_sphere_pushoff_avoid_closed_of_core_avoid (B.S3.S.G' i) hEF_cl hcore
    exact ⟨ε, hε0, fun v hv l hli =>
      (hspec v hv).mono_right (Set.subset_iUnion (fun l' : {l : ι // l ≠ i} => Set.range (B.S3.S.F' l'.1).core) ⟨l, hli⟩)⟩
  choose ε_Fo hε_Fo_pos hAvoid_Fo using hAvoid_F_other_ex
  -- Combine all per-sphere radii into `ε_G i ∈ (0, 1/4]`:
  have hε_G_ex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ε ≤ ε_F i ∧ ε ≤ ε_cc i ∧ ε ≤ ε_Fo i ∧ ε ≤ ε_st_sf i ∧ ε ≤ εv_sf i ∧
      (∀ j ∈ J i, ∀ hij : i ≠ j,
        ε ≤ ε_st_ne i j hij ∧ ε ≤ ε_st_ne j i hij.symm ∧
        ε ≤ εv_ne i j hij ∧ ε ≤ εv_ne j i hij.symm) := fun i => by
    let base := min (min (1 / 4) (min (ε_F i) (ε_cc i)))
      (min (ε_Fo i) (min (ε_st_sf i) (εv_sf i)))
    have hbase_pos : 0 < base := lt_min
      (lt_min (by norm_num) (lt_min (hε_F_pos i) (hε_cc_pos i)))
      (lt_min (hε_Fo_pos i) (lt_min (hε_st_sf_pos i) (hεv_sf_pos i)))
    let _instFinJ : Fintype (J i) := (hJ_fin i).fintype
    let f : J i → ℝ := fun j => if hij : i = j.1 then base
      else min (min (ε_st_ne i j.1 hij) (ε_st_ne j.1 i (Ne.symm hij)))
        (min (εv_ne i j.1 hij) (εv_ne j.1 i (Ne.symm hij)))
    by_cases hne : (Finset.univ : Finset (J i)).Nonempty
    · refine ⟨min base (Finset.univ.inf' hne f),
        lt_min hbase_pos ((Finset.lt_inf'_iff hne).mpr fun j _ => by
          dsimp only [f]; split_ifs with h
          · exact hbase_pos
          · exact lt_min (lt_min (hε_st_ne_pos i j.1 h) (hε_st_ne_pos j.1 i (Ne.symm h)))
              (lt_min (hεv_ne_pos i j.1 h) (hεv_ne_pos j.1 i (Ne.symm h)))),
        (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
        (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
        (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
        fun j hj hij => ?_⟩
      have hle : min base (Finset.univ.inf' hne f) ≤ f ⟨j, hj⟩ :=
        (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ ⟨j, hj⟩))
      dsimp only [f] at hle; rw [dite_eq_right hij] at hle
      exact ⟨hle.trans ((min_le_left _ _).trans (min_le_left _ _)),
        hle.trans ((min_le_left _ _).trans (min_le_right _ _)),
        hle.trans ((min_le_right _ _).trans (min_le_left _ _)),
        hle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    · refine ⟨base, hbase_pos,
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
        fun j hj _ => False.elim (hne ⟨⟨j, hj⟩, Finset.mem_univ _⟩)⟩
  choose ε_G hεG_pos hεG_14 hεG_F hεG_cc hεG_Fo hεG_sf hεG_vsf hεG_ne using hε_G_ex
  -- Helper: `(G' i).parallelPushoff v y ∉ bodyObstacle_v4` for `y ≠ u_v`:
  have hpush_av_body : ∀ (i : ι) (v : ClosedD2), ‖(v : Euc 2)‖ < ε_G i →
      ∀ (u_v : SphereS2), (∀ x u, (B.S3.S.F' i).core x = (B.S3.S.G' i).parallelPushoff v u → u = u_v) →
      ∀ y : SphereS2, y ≠ u_v → (B.S3.S.G' i).parallelPushoff v y ∉ B.S3.pkg.bodyObstacle_v4 := by
    intro i v hv u_v huniq y hy hmem
    rcases hmem with (hStage | hCol) | hBody
    · rcases hStage with (hK | hBdy) | hF
      · exact Set.disjoint_left.mp (B.S3.S.G' i).disjoint_K
          ((B.S3.S.G' i).range_parallelPushoff_subset v ⟨y, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hBdy
        rw [B.hG_eq] at hj
        exact Set.disjoint_left.mp (A.G_disj_bdy i j)
          ((A.G i).range_parallelPushoff_subset v ⟨y, rfl⟩) hj
      · obtain ⟨l, x, hx⟩ := mem_iUnion.mp hF
        by_cases hli : l = i
        · subst hli; exact hy (huniq x y hx)
        · exact Set.disjoint_left.mp (hAvoid_Fo i v (hv.trans_le (hεG_Fo i)) l hli) ⟨y, rfl⟩ ⟨x, hx⟩
    · obtain ⟨k, p, _, hpEq⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hAvoid_cc i v (hv.trans_le (hεG_cc i))) ⟨y, rfl⟩
        (mem_iUnion.mpr ⟨k, Or.inr ⟨p, hpEq⟩⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
        (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
      have hk4 : (B.S3.S.G' i).parallelPushoff v y ∈
          (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        Set.image_mono h24 (hk.elim (fun h => (B.S3.pkg.lift k).body_in_ball2 h)
          (fun h => (B.S3.pkg.lift k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (hAvoid_cc i v (hv.trans_le (hεG_cc i))) ⟨y, rfl⟩
        (mem_iUnion.mpr ⟨k, Or.inl hk4⟩)
  refine ⟨{
    ε_G := ε_G
    hε_pos := hεG_pos
    hε_le := hεG_14
    δ_pole := δ_pole
    hδ_pole_pos := hδ_pole_pos
    unique_F_hit := fun i v hv => by
      obtain ⟨x_v, u_v, hEq, _, _, htr, huniq⟩ := hF_uniq i v (hv.trans_le (hεG_F i))
      exact ⟨x_v, u_v, hEq, htr, huniq, hAvoid_Fo i v (hv.trans_le (hεG_Fo i)),
        hpush_av_body i v hv u_v (fun x u h => (huniq x u h).2)⟩
    avoid_corners_collars := fun i v hv => hAvoid_cc i v (hv.trans_le (hεG_cc i))
    stab_ne := fun i j hij v₁ v₂ hv₁ hv₂ u_g1 u_g2 hav1 hav2 hex1 hex2 => by
      dsimp only
      let H₁ := normalShearSphere (B.S3.S.G' i) (fun _ => v₁.1) contDiff_const
        (fun _ => by linarith [hεG_14 i]) (B.hG_bij i)
      let H₂ := normalShearSphere (B.S3.S.G' j) (fun _ => v₂.1) contDiff_const
        (fun _ => by linarith [hεG_14 j]) (B.hG_bij j)
      have hH₁_core : ∀ y, H₁.core y = (B.S3.S.G' i).parallelPushoff v₁ y := fun y => by
        rw [normalShearSphere_core]; exact (B.S3.S.G' i).extMap_eq y v₁
      have hH₂_core : ∀ y, H₂.core y = (B.S3.S.G' j).parallelPushoff v₂ y := fun y => by
        rw [normalShearSphere_core]; exact (B.S3.S.G' j).extMap_eq y v₂
      by_cases hjJ : j ∈ J i
      · obtain ⟨x₁, hx₁⟩ := hex1
        obtain ⟨x₂, hx₂⟩ := hex2
        obtain ⟨xv1, uv1, _, _, huv1_d, _, huniq1⟩ := hF_uniq i v₁ (hv₁.trans_le (hεG_F i))
        obtain ⟨xv2, uv2, _, _, huv2_d, _, huniq2⟩ := hF_uniq j v₂ (hv₂.trans_le (hεG_F j))
        have hu1_eq : u_g1 = uv1 := (huniq1 x₁ u_g1 hx₁).2
        have hu2_eq : u_g2 = uv2 := (huniq2 x₂ u_g2 hx₂).2
        have hdu1 : dist u_g1 (B.setup.Gfill.u₀ i) < δ_ne i j hij :=
          hu1_eq ▸ huv1_d.trans_le (hδ_pole_ne i j hjJ hij).1
        have hdu2 : dist u_g2 (B.setup.Gfill.u₀ j) < δ_ne i j hij := by
          have hiJ : i ∈ J j := by
            obtain ⟨y, hy1, hy2⟩ := hjJ; exact ⟨y, hy2, hy1⟩
          exact hu2_eq ▸ huv2_d.trans_le (hδ_pole_ne j i hiJ hij.symm).2
        have hiJ : i ∈ J j := by obtain ⟨y, hy1, hy2⟩ := hjJ; exact ⟨y, hy2, hy1⟩
        have hv1_st : ‖v₁.1‖ < ε_st_ne i j hij := hv₁.trans_le (hεG_ne i j hjJ hij).1
        have hv2_st : ‖v₂.1‖ < ε_st_ne i j hij := hv₂.trans_le (hεG_ne j i hiJ hij.symm).2.1
        obtain ⟨e_st, he_st⟩ := hst_ne i j hij v₁.1 v₂.1 hv1_st hv2_st
        -- Transport `B.setup.Gfill.inv_ne i j hij` across `B.hG_eq` and `e_st`:
        let eA : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
            {p : SphereS2 × SphereS2 | (B.S3.S.G' i).core p.1 = (B.S3.S.G' j).core p.2} :=
          Equiv.subtypeEquivRight fun p => by rw [B.hG_eq]
        let eTot := eA.trans e_st
        let inv : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2} →
            {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2} :=
          fun p => eTot (B.setup.Gfill.inv_ne i j hij (eTot.symm p))
        refine ⟨inv, fun p => by dsimp only [inv]; rw [eTot.symm_apply_apply, B.setup.Gfill.inv_ne_invol i j hij, eTot.apply_symm_apply],
          fun p hEq => B.setup.Gfill.inv_ne_nofix i j hij (eTot.symm p) (eTot.injective (by simpa [inv] using hEq)),
          ?_, ?_, ?_, ?_⟩
        · intro p
          set q := eTot.symm p
          have hst_q := he_st (eA q)
          have hep : e_st (eA q) = p := eTot.apply_symm_apply p
          rw [hep] at hst_q
          have hspec_q := hδ_ne_spec i j hij q
          have hst1 : dist p.1.1 q.1.1 < δ_ne i j hij := hst_q.1
          have hst2 : dist p.1.2 q.1.2 < δ_ne i j hij := hst_q.2.1
          have hdp1 : dist q.1.1 (B.setup.Gfill.u₀ i) ≤ dist q.1.1 p.1.1 + dist p.1.1 u_g1 + dist u_g1 (B.setup.Gfill.u₀ i) := by
            linarith [dist_triangle q.1.1 p.1.1 u_g1, dist_triangle q.1.1 u_g1 (B.setup.Gfill.u₀ i)]
          have hdp2 : dist q.1.2 (B.setup.Gfill.u₀ j) ≤ dist q.1.2 p.1.2 + dist p.1.2 u_g2 + dist u_g2 (B.setup.Gfill.u₀ j) := by
            linarith [dist_triangle q.1.2 p.1.2 u_g2, dist_triangle q.1.2 u_g2 (B.setup.Gfill.u₀ j)]
          rw [dist_comm q.1.1 p.1.1] at hdp1
          rw [dist_comm q.1.2 p.1.2] at hdp2
          have hδi : δ_pole i ≤ δ_ne i j hij := (hδ_pole_ne i j hjJ hij).1
          have hδj : δ_pole j ≤ δ_ne i j hij := (hδ_pole_ne j i hiJ hij.symm).2
          exact ⟨by linarith [hst1, hdu1, hspec_q.2.1], by linarith [hst2, hdu2, hspec_q.2.2]⟩
        · intro p
          set q := eTot.symm p
          have hst_q := he_st (eA q)
          have hep : e_st (eA q) = p := eTot.apply_symm_apply p
          rw [hep] at hst_q
          rw [hst_q.2.2]
          exact hne_tr i j hij (eA q).1.1 (eA q).1.2 (eA q).2
        · intro p
          set q := eTot.symm p
          have hst_q := he_st (eA q)
          have hst_iq := he_st (eA (B.setup.Gfill.inv_ne i j hij q))
          have hep : e_st (eA q) = p := eTot.apply_symm_apply p
          have heip : e_st (eA (B.setup.Gfill.inv_ne i j hij q)) = inv p := rfl
          rw [hep] at hst_q; rw [heip] at hst_iq
          rw [hst_iq.2.2, hst_q.2.2]
          have hOpp := B.setup.Gfill.inv_ne_opp i j hij q
          have hG := B.hG_eq
          revert hOpp
          simp only [eA, Equiv.subtypeEquivRight_apply_coe, hG]
          intro hOpp; exact hOpp
        · intro p ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hψ1 hψ2 hw1 hw2 hz1 hz2 hf_seg hg_seg
          set q := eTot.symm p
          have hst_q := he_st (eA q)
          have hst_iq := he_st (eA (B.setup.Gfill.inv_ne i j hij q))
          have hep : e_st (eA q) = p := eTot.apply_symm_apply p
          have heip : e_st (eA (B.setup.Gfill.inv_ne i j hij q)) = inv p := rfl
          rw [hep] at hst_q; rw [heip] at hst_iq
          have hspec_q := hδ_ne_spec i j hij q
          have hv1_f : ‖v₁.1‖ < δv_ne i j hij q :=
            hv₁.trans_le ((hεG_ne i j hjJ hij).2.2.1.trans (hεv_ne_le i j hij q))
          have hv2_f : ‖v₂.1‖ < δv_ne i j hij q :=
            hv₂.trans_le ((hεG_ne j i hiJ hij.symm).2.2.2.trans (hεv_ne_le i j hij q))
          exact hUp_ne_spec i j hij q v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
            hv1_f hv2_f (hdu1.trans_le hspec_q.1) (hdu2.trans_le hspec_q.1) hψ1 hψ2
            (by rw [hw1]; exact hst_q.1.trans_le hspec_q.1)
            (by rw [hw2]; exact hst_iq.1.trans_le hspec_q.1)
            (by rw [hz1]; exact hst_q.2.1.trans_le hspec_q.1)
            (by rw [hz2]; exact hst_iq.2.1.trans_le hspec_q.1)
            hav1 hav2 hf_seg hg_seg
      · -- `j ∉ J i`: `H₁.core` and `H₂.core` are completely disjoint!
        have hemp : ∀ p : {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2}, False := fun p => by
          apply hjJ
          refine ⟨H₁.core p.1.1, ?_, ?_⟩
          · rw [hH₁_core]; exact (B.S3.S.G' i).range_parallelPushoff_subset v₁ ⟨p.1.1, rfl⟩
          · rw [p.2, hH₂_core]; exact (B.S3.S.G' j).range_parallelPushoff_subset v₂ ⟨p.1.2, rfl⟩
        exact ⟨id, fun p => False.elim (hemp p), fun p => False.elim (hemp p),
          fun p => False.elim (hemp p), fun p => False.elim (hemp p),
          fun p => False.elim (hemp p), fun p => False.elim (hemp p)⟩
    stab_same := fun i v₁ v₂ hv₁ hv₂ u_g1 u_g2 hav1 hav2 hex1 hex2 => by
      dsimp only
      let H₁ := normalShearSphere (B.S3.S.G' i) (fun _ => v₁.1) contDiff_const
        (fun _ => by linarith [hεG_14 i]) (B.hG_bij i)
      let H₂ := normalShearSphere (B.S3.S.G' i) (fun _ => v₂.1) contDiff_const
        (fun _ => by linarith [hεG_14 i]) (B.hG_bij i)
      obtain ⟨x₁, hx₁⟩ := hex1
      obtain ⟨x₂, hx₂⟩ := hex2
      obtain ⟨xv1, uv1, _, _, huv1_d, _, huniq1⟩ := hF_uniq i v₁ (hv₁.trans_le (hεG_F i))
      obtain ⟨xv2, uv2, _, _, huv2_d, _, huniq2⟩ := hF_uniq i v₂ (hv₂.trans_le (hεG_F i))
      have hu1_eq : u_g1 = uv1 := (huniq1 x₁ u_g1 hx₁).2
      have hu2_eq : u_g2 = uv2 := (huniq2 x₂ u_g2 hx₂).2
      have hdu1 : dist u_g1 (B.setup.Gfill.u₀ i) < δ_sf i :=
        hu1_eq ▸ huv1_d.trans_le (hδ_pole_sf i)
      have hdu2 : dist u_g2 (B.setup.Gfill.u₀ i) < δ_sf i :=
        hu2_eq ▸ huv2_d.trans_le (hδ_pole_sf i)
      obtain ⟨e_st, he_st⟩ := hst_sf i v₁.1 v₂.1 (hv₁.trans_le (hεG_sf i)) (hv₂.trans_le (hεG_sf i))
      let eA : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (B.S3.S.G' i).core p.1 = (B.S3.S.G' i).core p.2} :=
        Equiv.subtypeEquivRight fun p => by rw [B.hG_eq]
      let eTot := eA.trans e_st
      let inv : {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2} →
          {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁.1 ≠ v₂.1) ∧ H₁.core p.1 = H₂.core p.2} :=
        fun p => eTot (B.setup.Gfill.inv_self i (eTot.symm p))
      refine ⟨inv, fun p => by dsimp only [inv]; rw [eTot.symm_apply_apply, B.setup.Gfill.inv_self_invol i, eTot.apply_symm_apply],
        fun p hEq => B.setup.Gfill.inv_self_nofix i (eTot.symm p) (eTot.injective (by simpa [inv] using hEq)),
        ?_, ?_, ?_, ?_⟩
      · intro p
        set q := eTot.symm p
        have hst_q := he_st (eA q)
        have hep : e_st (eA q) = p := eTot.apply_symm_apply p
        rw [hep] at hst_q
        have hspec_q := hδ_sf_spec i q
        have hst1 : dist p.1.1 q.1.1 < δ_sf i := hst_q.1
        have hst2 : dist p.1.2 q.1.2 < δ_sf i := hst_q.2.1
        have hdp1 : dist q.1.1 (B.setup.Gfill.u₀ i) ≤ dist q.1.1 p.1.1 + dist p.1.1 u_g1 + dist u_g1 (B.setup.Gfill.u₀ i) := by
          linarith [dist_triangle q.1.1 p.1.1 u_g1, dist_triangle q.1.1 u_g1 (B.setup.Gfill.u₀ i)]
        have hdp2 : dist q.1.2 (B.setup.Gfill.u₀ i) ≤ dist q.1.2 p.1.2 + dist p.1.2 u_g2 + dist u_g2 (B.setup.Gfill.u₀ i) := by
          linarith [dist_triangle q.1.2 p.1.2 u_g2, dist_triangle q.1.2 u_g2 (B.setup.Gfill.u₀ i)]
        rw [dist_comm q.1.1 p.1.1] at hdp1
        rw [dist_comm q.1.2 p.1.2] at hdp2
        have hδi : δ_pole i ≤ δ_sf i := hδ_pole_sf i
        exact ⟨by linarith [hst1, hdu1, hspec_q.2.1], by linarith [hst2, hdu2, hspec_q.2.2]⟩
      · intro p
        set q := eTot.symm p
        have hst_q := he_st (eA q)
        have hep : e_st (eA q) = p := eTot.apply_symm_apply p
        rw [hep] at hst_q
        rw [hst_q.2.2]
        exact hself_tr i (eA q).1.1 (eA q).1.2 (eA q).2.1 (eA q).2.2
      · intro p
        set q := eTot.symm p
        have hst_q := he_st (eA q)
        have hst_iq := he_st (eA (B.setup.Gfill.inv_self i q))
        have hep : e_st (eA q) = p := eTot.apply_symm_apply p
        have heip : e_st (eA (B.setup.Gfill.inv_self i q)) = inv p := rfl
        rw [hep] at hst_q; rw [heip] at hst_iq
        rw [hst_iq.2.2, hst_q.2.2]
        have hOpp := B.setup.Gfill.inv_self_opp i q
        have hG := B.hG_eq
        revert hOpp
        simp only [eA, Equiv.subtypeEquivRight_apply_coe, hG]
        intro hOpp; exact hOpp
      · intro p ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hψ1 hψ2 hw1 hw2 hz1 hz2 hf_seg hg_seg
        set q := eTot.symm p
        have hst_q := he_st (eA q)
        have hst_iq := he_st (eA (B.setup.Gfill.inv_self i q))
        have hep : e_st (eA q) = p := eTot.apply_symm_apply p
        have heip : e_st (eA (B.setup.Gfill.inv_self i q)) = inv p := rfl
        rw [hep] at hst_q; rw [heip] at hst_iq
        have hspec_q := hδ_sf_spec i q
        have hv1_f : ‖v₁.1‖ < δv_self i q := hv₁.trans_le ((hεG_vsf i).trans (hεv_sf_le i q))
        have hv2_f : ‖v₂.1‖ < δv_self i q := hv₂.trans_le ((hεG_vsf i).trans (hεv_sf_le i q))
        exact hUp_self_spec i q v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
          hv1_f hv2_f (hdu1.trans_le hspec_q.1) (hdu2.trans_le hspec_q.1) hψ1 hψ2
          (by rw [hw1]; exact hst_q.1.trans_le hspec_q.1)
          (by rw [hw2]; exact hst_iq.1.trans_le hspec_q.1)
          (by rw [hz1]; exact hst_q.2.1.trans_le hspec_q.1)
          (by rw [hz2]; exact hst_iq.2.1.trans_le hspec_q.1)
          hav1 hav2 hf_seg hg_seg
  }⟩

end UniformPushoffRadii

/-! ## Section 3: Unified Group-3 Clause-6 Closure on `B` (`Rows 49–50, 55–58`) -/

section UnifiedClause6Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Dual-sphere index for cap `(k, b)` (`false = A = secondDisc`, `true = B = firstDisc`). -/
def swarmW09CCapDualIdx (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (k : B.S3.S.κ) (b : Bool) : ι :=
  if b then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc

/-- Confined inner-cap data on `B : SwarmW12PreparedStage3Bundle η_fill P A`: captures any family of
caps `cap k b` whose mutual and off-diagonal self-intersections lie strictly inside inner balls
`‖x‖ < r_in k b < 1 / 2` where `cap k b` is an exact stereographic-flipped constant pushoff of
`(B.S3.S.G' (swarmW09CCapDualIdx B k b))` at offset `off k b` within `R.ε_G`! -/
structure SwarmW09CInnerCapClause6Data
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (R : SwarmW09CUniformG'Radii B) where
  capA : ∀ k : B.S3.S.κ, SmoothCap4D
    ((B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
  capB : ∀ k : B.S3.S.κ, SmoothCap4D
    ((B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
  off : B.S3.S.κ → Bool → ClosedD2
  u_g : B.S3.S.κ → Bool → SphereS2
  flip_b : B.S3.S.κ → Bool → Bool
  r_in : B.S3.S.κ → Bool → ℝ
  c_scale : B.S3.S.κ → Bool → ℝ
  hr_in_pos : ∀ k b, 0 < r_in k b
  hr_in_lt_half : ∀ k b, r_in k b < 1 / 2
  hc_scale_pos : ∀ k b, 0 < c_scale k b
  hoff_lt : ∀ k b, ‖(off k b : Euc 2)‖ < R.ε_G (swarmW09CCapDualIdx B k b)
  hoff_distinct : ∀ k l b b', (k, b) ≠ (l, b') →
    swarmW09CCapDualIdx B k b = swarmW09CCapDualIdx B l b' →
    (off k b).1 ≠ (off l b').1
  hu_g_hit : ∀ k b, ∃ x, (B.S3.S.F' (swarmW09CCapDualIdx B k b)).core x =
    (B.S3.S.G' (swarmW09CCapDualIdx B k b)).parallelPushoff (off k b) (u_g k b)
  hu_g_avoid : ∀ k b (y : SphereS2), y ≠ u_g k b →
    (B.S3.S.G' (swarmW09CCapDualIdx B k b)).parallelPushoff (off k b) y ∉ B.S3.pkg.bodyObstacle_v4
  /-- Every point on `S²` at distance `≥ R.δ_pole` from `u_g k b` pulls back strictly inside `‖x‖ < r_in k b`. -/
  hpole_inv_lt : ∀ k b (y : SphereS2), R.δ_pole (swarmW09CCapDualIdx B k b) ≤ dist y (u_g k b) →
    ‖(c_scale k b)⁻¹ • flipEuc2 (flip_b k b) (swarmW10StereoAt (u_g k b) y)‖ < r_in k b
  /-- Exact inner-cap stereographic core formula on `‖x‖ ≤ r_in k b`. -/
  hcore_inner : ∀ k b (x : ClosedD2), ‖(x : Euc 2)‖ ≤ r_in k b →
    (if b then (capB k).disc.core else (capA k).disc.core) x =
      (B.S3.S.G' (swarmW09CCapDualIdx B k b)).parallelPushoff (off k b)
        (swarmW12SphereFlipHomeo (u_g k b) (flip_b k b)
          (swarmW10StereoAtInv (u_g k b) (c_scale k b • (x : Euc 2))))
  /-- All mutual & off-diagonal self intersections of `capA`/`capB` occur strictly inside the inner discs. -/
  hinter_in_inner : ∀ k l b b' (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    (if b then (capB k).disc.core else (capA k).disc.core) x =
      (if b' then (capB l).disc.core else (capA l).disc.core) y →
    ‖(x : Euc 2)‖ < r_in k b ∧ ‖(y : Euc 2)‖ < r_in l b'

private lemma swarmW09C_inner_core_ev_extMap
    {B : SwarmW12PreparedStage3Bundle η_fill P A}
    {R : SwarmW09CUniformG'Radii B}
    (D : SwarmW09CInnerCapClause6Data B R) (k : B.S3.S.κ) (b : Bool)
    {x : ClosedD2} (hx : ‖(x : Euc 2)‖ < D.r_in k b) :
    ∀ᶠ z in 𝓝 (x : Euc 2),
      (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc) z =
        (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap
          ((swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
            (swarmW10StereoAtInv (D.u_g k b) (D.c_scale k b • z))).1, (D.off k b).1) := by
  have hopen : IsOpen (Metric.ball (0 : Euc 2) (D.r_in k b)) := Metric.isOpen_ball
  have hx_mem : (x : Euc 2) ∈ Metric.ball (0 : Euc 2) (D.r_in k b) := by
    rwa [mem_ball_zero_iff]
  filter_upwards [hopen.mem_nhds hx_mem] with z hz
  have hz_le : ‖z‖ ≤ D.r_in k b := (mem_ball_zero_iff.mp hz).le
  have hz_cl : z ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hz_le.trans ((D.hr_in_lt_half k b).le.trans (by norm_num)))
  have hc := D.hcore_inner k b ⟨z, hz_cl⟩ hz_le
  have hext : (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc) z =
      (if b then (D.capB k).disc.core else (D.capA k).disc.core) ⟨z, hz_cl⟩ := by
    cases b <;> exact (CInfFramedDisc.extMap_eq _ (⟨z, hz_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
  rw [hext, hc]
  exact ((B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap_eq _ (D.off k b)).symm

private lemma swarmW09C_inner_map_inj
    (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c) :
    Function.Injective (fun x : Euc 2 =>
      swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x))) := by
  intro x₁ x₂ hEq
  have h1 := (swarmW12SphereFlipHomeo u₀ flip_b).injective hEq
  have h2 := congrArg (swarmW10StereoAt u₀) h1
  rw [swarmW10_stereoAt_left_inv, swarmW10_stereoAt_left_inv] at h2
  exact smul_right_injective (Euc 2) hc.ne' h2

private lemma swarmW09C_inner_map_right_inv
    (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c) {y : SphereS2} (hy : y ≠ u₀) :
    swarmW12SphereFlipHomeo u₀ flip_b
      (swarmW10StereoAtInv u₀ (c • (c⁻¹ • flipEuc2 flip_b (swarmW10StereoAt u₀ y)))) = y := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    flipEuc2_involutive]
  exact swarmW10_stereoAt_right_inv u₀ hy

omit [SecondCountableTopology M] in
private lemma swarmW09C_normalShear_localCoreMap
    (G : CInfFramedSphere M K) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ ≤ 1 / 4)
    (hG_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (y, w)) ∘ sphereLocalFramedMap4D G y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    (p : SphereS2) :
    sphereLocalCoreMap4D (normalShearSphere G (fun _ => v.1) contDiff_const (fun _ => hv) hG_bij) p =
      fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v.1) := by
  funext u
  change G.extMap (sphereLocalParam4D p u, (1 / 2 : ℝ) • (0 : Euc 2) + v.1) = _
  simp

private lemma swarmW09C_decide_neg_int {a b : ℤ} (hb : b ≠ 0) (hab : a = -b) :
    decide (0 < a) = !(decide (0 < b)) := by
  by_cases h : 0 < b
  · have hna : ¬ (0 < a) := by omega
    simp [h, hna]
  · have ha : 0 < a := by omega
    simp [h, ha]

set_option maxHeartbeats 2400000 in
/-- **Unified Group-3 Clause-6 Closure Theorem on `B : SwarmW12PreparedStage3Bundle η_fill P A`**:
Unconditionally discharges `cap_transverse`, `cap_inter_central` (`‖x‖ < 1 / 2 ∧ ‖y‖ < 1 / 2`),
`distinct_pair_fill` (`bodyObstacle_v4`-avoiding, `η_fill`-controlled), and `self_pair_fill`
(`bodyObstacle_v4`-avoiding, `η_fill`-controlled) for ANY `SwarmW09CInnerCapClause6Data B R`! -/
theorem swarmW09C_clause6_of_innerCapData
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (R : SwarmW09CUniformG'Radii B)
    (D : SwarmW09CInnerCapClause6Data B R) :
    -- 1. Global cap transversality (`Row 56`)
    (∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
      IsManifoldTransverseAt 4
        (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc)
        (if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc) x.1 y.1) ∧
    -- 2. Strict centrality (`‖x‖ < 1/2 ∧ ‖y‖ < 1/2`, `Row 57`)
    (∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
      (if b then (D.capB k).disc.core else (D.capA k).disc.core) x =
        (if b' then (D.capB l).disc.core else (D.capA l).disc.core) y →
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2) ∧
    -- 3. Distinct-cap opposite-sign involution + `bodyObstacle_v4`-avoiding `η_fill` filling discs (`Rows 49, 58`)
    (∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
      let f : C(ClosedD2, M) := if b then (D.capB k).disc.core else (D.capA k).disc.core
      let g : C(ClosedD2, M) := if b' then (D.capB l).disc.core else (D.capA l).disc.core
      let fMap : Euc 2 → M := if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc
      let gMap : Euc 2 → M := if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc
      ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
          {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) =
            whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D_fill) B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D_fill))) ∧
    -- 4. Self-cap opposite-sign involution + `bodyObstacle_v4`-avoiding `η_fill` filling discs (`Rows 50, 58`)
    (∀ k (b : Bool),
      let f : C(ClosedD2, M) := if b then (D.capB k).disc.core else (D.capA k).disc.core
      let fMap : Euc 2 → M := if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) =
            whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D_fill) B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D_fill))) := by
  classical
  -- Helper: given any `(k, b)` and `(l, b')`, build the sign factor `σ₁, σ₂ ∈ {1, -1}`
  have hFactor : ∀ k b, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
        ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
        (∀ᶠ z in 𝓝 x, fMap z =
          G.extMap ((swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
            (swarmW10StereoAtInv (D.u_g k b) (c • z))).1, v)) →
        let p := swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
          (swarmW10StereoAtInv (D.u_g k b) (c • x))
        manifoldTransverseSign4D P.orient fMap β x y =
          σ * manifoldTransverseSign4D P.orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := fun k b =>
    swarmW12_inner_cap_transverseSign_factor P.orient (D.u_g k b) (D.flip_b k b)
  choose σ hσ_pm hσ_spec using hFactor
  have hσ_ne : ∀ k b, σ k b ≠ 0 := fun k b => by rcases hσ_pm k b with h | h <;> rw [h] <;> decide
  -- Helper: core-to-extMap equality on `ClosedD2`
  have hcore_eq_map : ∀ (k : B.S3.S.κ) (b : Bool) (x : ClosedD2),
      (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc) x.1 =
        (if b then (D.capB k).disc.core else (D.capA k).disc.core) x := by
    intro k b x; cases b <;> exact CInfFramedDisc.extMap_eq _ (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Helper: `manifoldTransverseSign4D` transfer for ANY hit `(x, y)` inside `r_in`:
  have hSign_eq : ∀ (k l : B.S3.S.κ) (b b' : Bool) (x y : ClosedD2),
      ‖(x : Euc 2)‖ < D.r_in k b → ‖(y : Euc 2)‖ < D.r_in l b' →
      (if b then (D.capB k).disc.core else (D.capA k).disc.core) x =
        (if b' then (D.capB l).disc.core else (D.capA l).disc.core) y →
      let i := swarmW09CCapDualIdx B k b
      let j := swarmW09CCapDualIdx B l b'
      let p₁ := swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
        (swarmW10StereoAtInv (D.u_g k b) (D.c_scale k b • (x : Euc 2)))
      let p₂ := swarmW12SphereFlipHomeo (D.u_g l b') (D.flip_b l b')
        (swarmW10StereoAtInv (D.u_g l b') (D.c_scale l b' • (y : Euc 2)))
      manifoldTransverseSign4D P.orient
        (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc)
        (if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc) x.1 y.1 =
      (σ k b * σ l b') *
        manifoldTransverseSign4D P.orient
          (fun u : Euc 2 => (B.S3.S.G' i).extMap (sphereLocalParam4D p₁ u, (D.off k b).1))
          (fun u : Euc 2 => (B.S3.S.G' j).extMap (sphereLocalParam4D p₂ u, (D.off l b').1))
          (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := fun k l b b' x y hx hy hEq => by
    have hEq' : (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc) x.1 =
        (if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc) y.1 := by
      rw [hcore_eq_map, hcore_eq_map]; exact hEq
    exact swarmW12_inner_cap_transverseSign_eq P.orient (hσ_spec k b) (hσ_spec l b')
      (B.S3.S.G' (swarmW09CCapDualIdx B k b)) (B.S3.S.G' (swarmW09CCapDualIdx B l b'))
      (D.off k b).1 (D.off l b').1 (D.hc_scale_pos k b) (D.hc_scale_pos l b')
      _ _ x.1 y.1 hEq' (swarmW09C_inner_core_ev_extMap D k b hx) (swarmW09C_inner_core_ev_extMap D l b' hy)
  -- Helper: segment lies inside `‖·‖ ≤ r_in` by convexity!
  have hSeg_in : ∀ {r_in : ℝ} {x₁ x₂ : ClosedD2}, ‖(x₁ : Euc 2)‖ < r_in → ‖(x₂ : Euc 2)‖ < r_in →
      ∀ t : Set.Icc (0 : ℝ) 1, ‖(closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2 : Euc 2)‖ ≤ r_in := by
    intro r_in x₁ x₂ hx₁ hx₂ t
    change ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖ ≤ _
    calc ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖
        ≤ ‖(1 - t.1) • (x₁ : Euc 2)‖ + ‖t.1 • (x₂ : Euc 2)‖ := norm_add_le _ _
      _ = (1 - t.1) * ‖(x₁ : Euc 2)‖ + t.1 * ‖(x₂ : Euc 2)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1]
      _ ≤ (1 - t.1) * r_in + t.1 * r_in := by
            nlinarith [t.2.1, t.2.2]
      _ = r_in := by ring
  -- Part 1 + 2 + 3 + 4:
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `cap_transverse`
    intro k l b b' x y hne
    by_cases hEq : (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc) x.1 =
        (if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc) y.1
    · have hEqC : (if b then (D.capB k).disc.core else (D.capA k).disc.core) x =
          (if b' then (D.capB l).disc.core else (D.capA l).disc.core) y := by
        rwa [hcore_eq_map, hcore_eq_map] at hEq
      obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' x y hne hEqC
      have hsgn := hSign_eq k l b b' x y hx hy hEqC
      set p₁ := swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
        (swarmW10StereoAtInv (D.u_g k b) (D.c_scale k b • (x : Euc 2)))
      set p₂ := swarmW12SphereFlipHomeo (D.u_g l b') (D.flip_b l b')
        (swarmW10StereoAtInv (D.u_g l b') (D.c_scale l b' • (y : Euc 2)))
      have hp_eq : (B.S3.S.G' (swarmW09CCapDualIdx B k b)).parallelPushoff (D.off k b) p₁ =
          (B.S3.S.G' (swarmW09CCapDualIdx B l b')).parallelPushoff (D.off l b') p₂ := by
        rw [← D.hcore_inner k b x hx.le, ← D.hcore_inner l b' y hy.le]; exact hEqC
      have hsgn_ne : manifoldTransverseSign4D P.orient
          (if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc)
          (if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc) x.1 y.1 ≠ 0 := by
        rw [hsgn]
        refine mul_ne_zero (mul_ne_zero (hσ_ne k b) (hσ_ne l b')) ?_
        by_cases hij : swarmW09CCapDualIdx B k b = swarmW09CCapDualIdx B l b'
        · have htr_helper : ∀ (i₀ : ι) (hi : swarmW09CCapDualIdx B k b = i₀)
              (hj : swarmW09CCapDualIdx B l b' = i₀),
              manifoldTransverseSign4D P.orient
                (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap
                  (sphereLocalParam4D p₁ u, (D.off k b).1))
                (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap
                  (sphereLocalParam4D p₂ u, (D.off l b').1))
                (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) ≠ 0 := by
            intro i₀ hi hj
            obtain ⟨_, _, _, _, htr_s, _, _⟩ := R.stab_same i₀ (D.off k b) (D.off l b')
              (hi ▸ D.hoff_lt k b) (hj ▸ D.hoff_lt l b') (D.u_g k b) (D.u_g l b')
              (hi ▸ D.hu_g_avoid k b) (hj ▸ D.hu_g_avoid l b')
              (hi ▸ D.hu_g_hit k b) (hj ▸ D.hu_g_hit l b')
            have hcond : p₁ ≠ p₂ ∨ (D.off k b).1 ≠ (D.off l b').1 := by
              by_cases hkb : (k, b) = (l, b')
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
                have hxy : x ≠ y := fun h => hne (by rw [h])
                left; intro hpeq
                exact hxy (Subtype.ext (swarmW09C_inner_map_inj (D.u_g k b) (D.flip_b k b)
                  (D.hc_scale_pos k b) hpeq))
              · exact Or.inr (D.hoff_distinct k l b b' hkb (hi.trans hj.symm))
            have hH1 : (normalShearSphere (B.S3.S.G' i₀) (fun _ => (D.off k b).1) contDiff_const
                (fun _ => by linarith [R.hε_le i₀, hi ▸ D.hoff_lt k b]) (B.hG_bij i₀)).core p₁ =
                (normalShearSphere (B.S3.S.G' i₀) (fun _ => (D.off l b').1) contDiff_const
                (fun _ => by linarith [R.hε_le i₀, hj ▸ D.hoff_lt l b']) (B.hG_bij i₀)).core p₂ := by
              rw [normalShearSphere_core, normalShearSphere_core,
                (B.S3.S.G' i₀).extMap_eq, (B.S3.S.G' i₀).extMap_eq]
              have hp_eq' := hp_eq; rw [hi, hj] at hp_eq'; exact hp_eq'
            have h := htr_s ⟨(p₁, p₂), hcond, hH1⟩
            simp only [swarmW09C_normalShear_localCoreMap] at h
            rw [hi, hj]; exact h
          exact htr_helper (swarmW09CCapDualIdx B k b) rfl hij.symm
        · obtain ⟨_, _, _, _, htr_n, _, _⟩ := R.stab_ne (swarmW09CCapDualIdx B k b)
            (swarmW09CCapDualIdx B l b') hij (D.off k b) (D.off l b')
            (D.hoff_lt k b) (D.hoff_lt l b') (D.u_g k b) (D.u_g l b')
            (D.hu_g_avoid k b) (D.hu_g_avoid l b') (D.hu_g_hit k b) (D.hu_g_hit l b')
          have hH1 : (normalShearSphere (B.S3.S.G' (swarmW09CCapDualIdx B k b)) (fun _ => (D.off k b).1) contDiff_const
              (fun _ => by linarith [R.hε_le (swarmW09CCapDualIdx B k b), D.hoff_lt k b])
              (B.hG_bij (swarmW09CCapDualIdx B k b))).core p₁ =
              (normalShearSphere (B.S3.S.G' (swarmW09CCapDualIdx B l b')) (fun _ => (D.off l b').1) contDiff_const
              (fun _ => by linarith [R.hε_le (swarmW09CCapDualIdx B l b'), D.hoff_lt l b'])
              (B.hG_bij (swarmW09CCapDualIdx B l b'))).core p₂ := by
            rw [normalShearSphere_core, normalShearSphere_core,
              (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap_eq,
              (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap_eq]; exact hp_eq
          have h := htr_n ⟨(p₁, p₂), hH1⟩
          simpa only [swarmW09C_normalShear_localCoreMap] using h
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp hsgn_ne
    · exact fun h => False.elim (hEq h)
  · -- 2. `cap_inter_central`
    intro k l b b' x y hne hEq
    obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' x y hne hEq
    exact ⟨hx.trans (D.hr_in_lt_half k b), hy.trans (D.hr_in_lt_half l b')⟩
  · -- 3. `distinct_pair_fill`
    intro k l b b' hkb
    dsimp only
    let f : C(ClosedD2, M) := if b then (D.capB k).disc.core else (D.capA k).disc.core
    let g : C(ClosedD2, M) := if b' then (D.capB l).disc.core else (D.capA l).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc
    let gMap : Euc 2 → M := if b' then discCoreMap4D (D.capB l).disc else discCoreMap4D (D.capA l).disc
    let H₁ := normalShearSphere (B.S3.S.G' (swarmW09CCapDualIdx B k b)) (fun _ => (D.off k b).1) contDiff_const
      (fun _ => by linarith [R.hε_le (swarmW09CCapDualIdx B k b), D.hoff_lt k b]) (B.hG_bij (swarmW09CCapDualIdx B k b))
    let H₂ := normalShearSphere (B.S3.S.G' (swarmW09CCapDualIdx B l b')) (fun _ => (D.off l b').1) contDiff_const
      (fun _ => by linarith [R.hε_le (swarmW09CCapDualIdx B l b'), D.hoff_lt l b']) (B.hG_bij (swarmW09CCapDualIdx B l b'))
    let φ₁ : Euc 2 → SphereS2 := fun x =>
      swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
        (swarmW10StereoAtInv (D.u_g k b) (D.c_scale k b • x))
    let φ₂ : Euc 2 → SphereS2 := fun y =>
      swarmW12SphereFlipHomeo (D.u_g l b') (D.flip_b l b')
        (swarmW10StereoAtInv (D.u_g l b') (D.c_scale l b' • y))
    have hinv_back : ∀ (p : SphereS2 × SphereS2),
        R.δ_pole (swarmW09CCapDualIdx B k b) ≤ dist p.1 (D.u_g k b) →
        R.δ_pole (swarmW09CCapDualIdx B l b') ≤ dist p.2 (D.u_g l b') →
        H₁.core p.1 = H₂.core p.2 →
        ∃ q : {q : ClosedD2 × ClosedD2 | f q.1 = g q.2},
          φ₁ q.1.1 = p.1 ∧ φ₂ q.1.2 = p.2 ∧ ‖(q.1.1 : Euc 2)‖ < D.r_in k b ∧ ‖(q.1.2 : Euc 2)‖ < D.r_in l b' := by
      intro p hp1 hp2 hEq
      have hne1 : p.1 ≠ D.u_g k b := fun h => by
        rw [h, dist_self] at hp1; linarith [R.hδ_pole_pos (swarmW09CCapDualIdx B k b)]
      have hne2 : p.2 ≠ D.u_g l b' := fun h => by
        rw [h, dist_self] at hp2; linarith [R.hδ_pole_pos (swarmW09CCapDualIdx B l b')]
      let x0 : Euc 2 := (D.c_scale k b)⁻¹ • flipEuc2 (D.flip_b k b) (swarmW10StereoAt (D.u_g k b) p.1)
      let y0 : Euc 2 := (D.c_scale l b')⁻¹ • flipEuc2 (D.flip_b l b') (swarmW10StereoAt (D.u_g l b') p.2)
      have hx0 : ‖x0‖ < D.r_in k b := D.hpole_inv_lt k b p.1 hp1
      have hy0 : ‖y0‖ < D.r_in l b' := D.hpole_inv_lt l b' p.2 hp2
      let xc : ClosedD2 := ⟨x0, mem_closedBall_zero_iff.mpr (hx0.le.trans ((D.hr_in_lt_half k b).le.trans (by norm_num)))⟩
      let yc : ClosedD2 := ⟨y0, mem_closedBall_zero_iff.mpr (hy0.le.trans ((D.hr_in_lt_half l b').le.trans (by norm_num)))⟩
      have hφ1 : φ₁ xc.1 = p.1 := swarmW09C_inner_map_right_inv _ _ (D.hc_scale_pos k b) hne1
      have hφ2 : φ₂ yc.1 = p.2 := swarmW09C_inner_map_right_inv _ _ (D.hc_scale_pos l b') hne2
      have hfg : f xc = g yc := by
        rw [D.hcore_inner k b xc hx0.le, D.hcore_inner l b' yc hy0.le]
        change (B.S3.S.G' (swarmW09CCapDualIdx B k b)).parallelPushoff (D.off k b) (φ₁ xc.1) =
          (B.S3.S.G' (swarmW09CCapDualIdx B l b')).parallelPushoff (D.off l b') (φ₂ yc.1)
        rw [hφ1, hφ2]
        have hEq' := hEq
        rw [normalShearSphere_core, normalShearSphere_core,
          (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap_eq,
          (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap_eq] at hEq'
        exact hEq'
      exact ⟨⟨(xc, yc), hfg⟩, hφ1, hφ2, hx0, hy0⟩
    by_cases hij : swarmW09CCapDualIdx B k b = swarmW09CCapDualIdx B l b'
    · have hsame_helper : ∀ (i₀ : ι) (hi : swarmW09CCapDualIdx B k b = i₀)
          (hj : swarmW09CCapDualIdx B l b' = i₀),
          ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
            Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
            (∀ p,
              decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
              !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
            (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D_fill : C(ClosedD2, M),
              (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) =
                whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
              Disjoint (Set.range D_fill) B.S3.pkg.bodyObstacle_v4 ∧
              HasControlDiameter r η_fill (Set.range D_fill)) := by
        intro i₀ hi hj
        let H₁' := normalShearSphere (B.S3.S.G' i₀) (fun _ => (D.off k b).1) contDiff_const
          (fun _ => by linarith [R.hε_le i₀, hi ▸ D.hoff_lt k b]) (B.hG_bij i₀)
        let H₂' := normalShearSphere (B.S3.S.G' i₀) (fun _ => (D.off l b').1) contDiff_const
          (fun _ => by linarith [R.hε_le i₀, hj ▸ D.hoff_lt l b']) (B.hG_bij i₀)
        obtain ⟨invS, hinvS_invol, hinvS_nofix, hinvS_pole, hinvS_tr, hinvS_opp, hinvS_fill⟩ :=
          R.stab_same i₀ (D.off k b) (D.off l b') (hi ▸ D.hoff_lt k b) (hj ▸ D.hoff_lt l b')
            (D.u_g k b) (D.u_g l b') (hi ▸ D.hu_g_avoid k b) (hj ▸ D.hu_g_avoid l b')
            (hi ▸ D.hu_g_hit k b) (hj ▸ D.hu_g_hit l b')
        have hoff_ne : (D.off k b).1 ≠ (D.off l b').1 := D.hoff_distinct k l b b' hkb (hi.trans hj.symm)
        let toS : {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} →
            {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ (D.off k b).1 ≠ (D.off l b').1) ∧ H₁'.core p.1 = H₂'.core p.2} :=
          fun q =>
            have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
              rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
            have hxy := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
            ⟨(φ₁ q.1.1.1, φ₂ q.1.2.1), Or.inr hoff_ne, by
              rw [normalShearSphere_core, normalShearSphere_core,
                (B.S3.S.G' i₀).extMap_eq, (B.S3.S.G' i₀).extMap_eq]
              have h1 := D.hcore_inner k b q.1.1 hxy.1.le
              have h2 := D.hcore_inner l b' q.1.2 hxy.2.le
              rw [hi] at h1; rw [hj] at h2
              exact h1.symm.trans (q.2.trans h2)⟩
        have htoS_inj : Function.Injective toS := fun q₁ q₂ h => by
          have h1 : φ₁ q₁.1.1.1 = φ₁ q₂.1.1.1 := congrArg (fun p => p.1.1) h
          have h2 : φ₂ q₁.1.2.1 = φ₂ q₂.1.2.1 := congrArg (fun p => p.1.2) h
          exact Subtype.ext (Prod.ext
            (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos k b) h1))
            (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos l b') h2)))
        have htoS_surj : Function.Surjective toS := fun p => by
          have hEq12 : H₁.core p.1.1 = H₂.core p.1.2 := by
            have hp2 := p.2.2
            rw [normalShearSphere_core, normalShearSphere_core,
              (B.S3.S.G' i₀).extMap_eq, (B.S3.S.G' i₀).extMap_eq] at hp2
            rw [normalShearSphere_core, normalShearSphere_core,
              (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap_eq,
              (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap_eq]
            rw [hi, hj]; exact hp2
          obtain ⟨q, hq1, hq2, _, _⟩ := hinv_back p.1 (hi ▸ (hinvS_pole p).1) (hj ▸ (hinvS_pole p).2) hEq12
          exact ⟨q, Subtype.ext (Prod.ext hq1 hq2)⟩
        let e := Equiv.ofBijective toS ⟨htoS_inj, htoS_surj⟩
        let inv : {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} → {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} :=
          fun q => e.symm (invS (e q))
        refine ⟨inv, fun q => by dsimp only [inv]; rw [e.apply_symm_apply, hinvS_invol, e.symm_apply_apply],
          fun q h => hinvS_nofix (e q) (by simpa [inv] using congrArg e h), ?_, ?_⟩
        · intro q
          have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
            rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
          have hkbq' : (k, b, (inv q).1.1) ≠ (l, b', (inv q).1.2) := fun h => hkb (by
            rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
          obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
          obtain ⟨hx', hy'⟩ := D.hinter_in_inner k l b b' (inv q).1.1 (inv q).1.2 hkbq' (inv q).2
          rw [hSign_eq k l b b' (inv q).1.1 (inv q).1.2 hx' hy' (inv q).2,
            hSign_eq k l b b' q.1.1 q.1.2 hx hy q.2]
          have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
          have hp1_eq : φ₁ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
          have hp2_eq : φ₂ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
          have htr_q := hinvS_tr (toS q)
          have hopp_q := hinvS_opp (toS q)
          simp only [swarmW09C_normalShear_localCoreMap] at htr_q hopp_q
          have htr_q' : manifoldTransverseSign4D P.orient
              (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap
                (sphereLocalParam4D (φ₁ q.1.1.1) u, (D.off k b).1))
              (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap
                (sphereLocalParam4D (φ₂ q.1.2.1) u, (D.off l b').1))
              (sphereLocalCoord4D (φ₁ q.1.1.1)) (sphereLocalCoord4D (φ₂ q.1.2.1)) ≠ 0 := by
            rw [hi, hj]; exact htr_q
          refine swarmW09C_decide_neg_int (mul_ne_zero (mul_ne_zero (hσ_ne k b) (hσ_ne l b')) htr_q') ?_
          change (σ k b * σ l b') * manifoldTransverseSign4D P.orient
            (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap
              (sphereLocalParam4D (φ₁ (inv q).1.1.1) u, (D.off k b).1))
            (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap
              (sphereLocalParam4D (φ₂ (inv q).1.2.1) u, (D.off l b').1))
            (sphereLocalCoord4D (φ₁ (inv q).1.1.1)) (sphereLocalCoord4D (φ₂ (inv q).1.2.1)) = _
          rw [hi, hj, hp1_eq, hp2_eq, hopp_q]; ring
        · intro q
          have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
            rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
          have hkbq' : (k, b, (inv q).1.1) ≠ (l, b', (inv q).1.2) := fun h => hkb (by
            rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
          obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
          obtain ⟨hx', hy'⟩ := D.hinter_in_inner k l b b' (inv q).1.1 (inv q).1.2 hkbq' (inv q).2
          have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
          have hp1_eq : φ₁ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
          have hp2_eq : φ₂ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
          exact hinvS_fill (toS q)
            (swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b))
            (swarmW12SphereFlipHomeo (D.u_g l b') (D.flip_b l b'))
            f g q.1.1 (inv q).1.1 q.1.2 (inv q).1.2
            (D.c_scale k b • q.1.1.1) (D.c_scale k b • (inv q).1.1.1)
            (D.c_scale l b' • q.1.2.1) (D.c_scale l b' • (inv q).1.2.1)
            q.2 (inv q).2
            (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
            rfl hp1_eq rfl hp2_eq
            (fun t => by
              have h1 := D.hcore_inner k b _ (hSeg_in hx hx' t)
              rw [hi] at h1; rw [h1]
              congr 3; change D.c_scale k b • ((1 - t.1) • q.1.1.1 + t.1 • (inv q).1.1.1) = _
              rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale k b) (1 - t.1),
                mul_comm (D.c_scale k b) t.1, ← smul_smul, ← smul_smul])
            (fun t => by
              have h2 := D.hcore_inner l b' _ (hSeg_in hy hy' t)
              rw [hj] at h2; rw [h2]
              congr 3; change D.c_scale l b' • ((1 - t.1) • q.1.2.1 + t.1 • (inv q).1.2.1) = _
              rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale l b') (1 - t.1),
                mul_comm (D.c_scale l b') t.1, ← smul_smul, ← smul_smul])
      exact hsame_helper (swarmW09CCapDualIdx B k b) rfl hij.symm
    · obtain ⟨invS, hinvS_invol, hinvS_nofix, hinvS_pole, hinvS_tr, hinvS_opp, hinvS_fill⟩ :=
        R.stab_ne (swarmW09CCapDualIdx B k b) (swarmW09CCapDualIdx B l b') hij
          (D.off k b) (D.off l b') (D.hoff_lt k b) (D.hoff_lt l b')
          (D.u_g k b) (D.u_g l b') (D.hu_g_avoid k b) (D.hu_g_avoid l b')
          (D.hu_g_hit k b) (D.hu_g_hit l b')
      let toS : {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} →
          {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2} :=
        fun q =>
          have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
            rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
          have hxy := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
          ⟨(φ₁ q.1.1.1, φ₂ q.1.2.1), by
            change H₁.core (φ₁ q.1.1.1) = H₂.core (φ₂ q.1.2.1)
            rw [normalShearSphere_core, normalShearSphere_core,
              (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap_eq,
              (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap_eq]
            exact (D.hcore_inner k b q.1.1 hxy.1.le).symm.trans (q.2.trans (D.hcore_inner l b' q.1.2 hxy.2.le))⟩
      have htoS_inj : Function.Injective toS := fun q₁ q₂ h => by
        have h1 : φ₁ q₁.1.1.1 = φ₁ q₂.1.1.1 := congrArg (fun p => p.1.1) h
        have h2 : φ₂ q₁.1.2.1 = φ₂ q₂.1.2.1 := congrArg (fun p => p.1.2) h
        exact Subtype.ext (Prod.ext
          (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos k b) h1))
          (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos l b') h2)))
      have htoS_surj : Function.Surjective toS := fun p => by
        obtain ⟨q, hq1, hq2, _, _⟩ := hinv_back p.1 (hinvS_pole p).1 (hinvS_pole p).2 p.2
        exact ⟨q, Subtype.ext (Prod.ext hq1 hq2)⟩
      let e := Equiv.ofBijective toS ⟨htoS_inj, htoS_surj⟩
      let inv : {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} → {q : ClosedD2 × ClosedD2 | f q.1 = g q.2} :=
        fun q => e.symm (invS (e q))
      refine ⟨inv, fun q => by dsimp only [inv]; rw [e.apply_symm_apply, hinvS_invol, e.symm_apply_apply],
        fun q h => hinvS_nofix (e q) (by simpa [inv] using congrArg e h), ?_, ?_⟩
      · intro q
        have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
        have hkbq' : (k, b, (inv q).1.1) ≠ (l, b', (inv q).1.2) := fun h => hkb (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
        obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
        obtain ⟨hx', hy'⟩ := D.hinter_in_inner k l b b' (inv q).1.1 (inv q).1.2 hkbq' (inv q).2
        rw [hSign_eq k l b b' (inv q).1.1 (inv q).1.2 hx' hy' (inv q).2,
          hSign_eq k l b b' q.1.1 q.1.2 hx hy q.2]
        have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
        have hp1_eq : φ₁ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
        have hp2_eq : φ₂ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
        have htr_q := hinvS_tr (toS q)
        have hopp_q := hinvS_opp (toS q)
        simp only [swarmW09C_normalShear_localCoreMap] at htr_q hopp_q
        refine swarmW09C_decide_neg_int (mul_ne_zero (mul_ne_zero (hσ_ne k b) (hσ_ne l b')) htr_q) ?_
        change (σ k b * σ l b') * manifoldTransverseSign4D P.orient
          (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B k b)).extMap
            (sphereLocalParam4D (φ₁ (inv q).1.1.1) u, (D.off k b).1))
          (fun u : Euc 2 => (B.S3.S.G' (swarmW09CCapDualIdx B l b')).extMap
            (sphereLocalParam4D (φ₂ (inv q).1.2.1) u, (D.off l b').1))
          (sphereLocalCoord4D (φ₁ (inv q).1.1.1)) (sphereLocalCoord4D (φ₂ (inv q).1.2.1)) = _
        rw [hp1_eq, hp2_eq, hopp_q]; ring
      · intro q
        have hkbq : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
        have hkbq' : (k, b, (inv q).1.1) ≠ (l, b', (inv q).1.2) := fun h => hkb (by
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl)
        obtain ⟨hx, hy⟩ := D.hinter_in_inner k l b b' q.1.1 q.1.2 hkbq q.2
        obtain ⟨hx', hy'⟩ := D.hinter_in_inner k l b b' (inv q).1.1 (inv q).1.2 hkbq' (inv q).2
        have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
        have hp1_eq : φ₁ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
        have hp2_eq : φ₂ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
        exact hinvS_fill (toS q)
          (swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b))
          (swarmW12SphereFlipHomeo (D.u_g l b') (D.flip_b l b'))
          f g q.1.1 (inv q).1.1 q.1.2 (inv q).1.2
          (D.c_scale k b • q.1.1.1) (D.c_scale k b • (inv q).1.1.1)
          (D.c_scale l b' • q.1.2.1) (D.c_scale l b' • (inv q).1.2.1)
          q.2 (inv q).2
          (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
          rfl hp1_eq rfl hp2_eq
          (fun t => by
            rw [D.hcore_inner k b _ (hSeg_in hx hx' t)]
            congr 3; change D.c_scale k b • ((1 - t.1) • q.1.1.1 + t.1 • (inv q).1.1.1) = _
            rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale k b) (1 - t.1),
              mul_comm (D.c_scale k b) t.1, ← smul_smul, ← smul_smul])
          (fun t => by
            rw [D.hcore_inner l b' _ (hSeg_in hy hy' t)]
            congr 3; change D.c_scale l b' • ((1 - t.1) • q.1.2.1 + t.1 • (inv q).1.2.1) = _
            rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale l b') (1 - t.1),
              mul_comm (D.c_scale l b') t.1, ← smul_smul, ← smul_smul])
  · -- 4. `self_pair_fill`
    intro k b
    dsimp only
    let f : C(ClosedD2, M) := if b then (D.capB k).disc.core else (D.capA k).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D.capB k).disc else discCoreMap4D (D.capA k).disc
    set i := swarmW09CCapDualIdx B k b
    let H₁ := normalShearSphere (B.S3.S.G' i) (fun _ => (D.off k b).1) contDiff_const
      (fun _ => by linarith [R.hε_le i, D.hoff_lt k b]) (B.hG_bij i)
    let φ : Euc 2 → SphereS2 := fun x =>
      swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b)
        (swarmW10StereoAtInv (D.u_g k b) (D.c_scale k b • x))
    obtain ⟨invS, hinvS_invol, hinvS_nofix, hinvS_pole, hinvS_tr, hinvS_opp, hinvS_fill⟩ :=
      R.stab_same i (D.off k b) (D.off k b) (D.hoff_lt k b) (D.hoff_lt k b)
        (D.u_g k b) (D.u_g k b) (D.hu_g_avoid k b) (D.hu_g_avoid k b)
        (D.hu_g_hit k b) (D.hu_g_hit k b)
    let toS : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ f q.1 = f q.2} →
        {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ (D.off k b).1 ≠ (D.off k b).1) ∧ H₁.core p.1 = H₁.core p.2} :=
      fun q =>
        have hkbq : (k, b, q.1.1) ≠ (k, b, q.1.2) := fun h => q.2.1 (congrArg (fun t => t.2.2) h)
        have hxy := D.hinter_in_inner k k b b q.1.1 q.1.2 hkbq q.2.2
        ⟨(φ q.1.1.1, φ q.1.2.1),
          Or.inl (fun h => q.2.1 (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos k b) h))), by
          rw [normalShearSphere_core, normalShearSphere_core,
            (B.S3.S.G' i).extMap_eq, (B.S3.S.G' i).extMap_eq]
          exact (D.hcore_inner k b q.1.1 hxy.1.le).symm.trans (q.2.2.trans (D.hcore_inner k b q.1.2 hxy.2.le))⟩
    have htoS_inj : Function.Injective toS := fun q₁ q₂ h => by
      have h1 : φ q₁.1.1.1 = φ q₂.1.1.1 := congrArg (fun p => p.1.1) h
      have h2 : φ q₁.1.2.1 = φ q₂.1.2.1 := congrArg (fun p => p.1.2) h
      exact Subtype.ext (Prod.ext
        (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos k b) h1))
        (Subtype.ext (swarmW09C_inner_map_inj _ _ (D.hc_scale_pos k b) h2)))
    have htoS_surj : Function.Surjective toS := fun p => by
      have hp1 := (hinvS_pole p).1
      have hp2 := (hinvS_pole p).2
      have hne1 : p.1.1 ≠ D.u_g k b := fun h => by rw [h, dist_self] at hp1; linarith [R.hδ_pole_pos i]
      have hne2 : p.1.2 ≠ D.u_g k b := fun h => by rw [h, dist_self] at hp2; linarith [R.hδ_pole_pos i]
      let x0 : Euc 2 := (D.c_scale k b)⁻¹ • flipEuc2 (D.flip_b k b) (swarmW10StereoAt (D.u_g k b) p.1.1)
      let y0 : Euc 2 := (D.c_scale k b)⁻¹ • flipEuc2 (D.flip_b k b) (swarmW10StereoAt (D.u_g k b) p.1.2)
      have hx0 : ‖x0‖ < D.r_in k b := D.hpole_inv_lt k b p.1.1 hp1
      have hy0 : ‖y0‖ < D.r_in k b := D.hpole_inv_lt k b p.1.2 hp2
      let xc : ClosedD2 := ⟨x0, mem_closedBall_zero_iff.mpr (hx0.le.trans ((D.hr_in_lt_half k b).le.trans (by norm_num)))⟩
      let yc : ClosedD2 := ⟨y0, mem_closedBall_zero_iff.mpr (hy0.le.trans ((D.hr_in_lt_half k b).le.trans (by norm_num)))⟩
      have hφ1 : φ xc.1 = p.1.1 := swarmW09C_inner_map_right_inv _ _ (D.hc_scale_pos k b) hne1
      have hφ2 : φ yc.1 = p.1.2 := swarmW09C_inner_map_right_inv _ _ (D.hc_scale_pos k b) hne2
      have hxy_ne : xc ≠ yc := fun h => by
        have hpne : p.1.1 ≠ p.1.2 := p.2.1.resolve_right (not_not.mpr rfl)
        exact hpne (by rw [← hφ1, ← hφ2, h])
      have hff : f xc = f yc := by
        rw [D.hcore_inner k b xc hx0.le, D.hcore_inner k b yc hy0.le]
        change (B.S3.S.G' i).parallelPushoff (D.off k b) (φ xc.1) =
          (B.S3.S.G' i).parallelPushoff (D.off k b) (φ yc.1)
        rw [hφ1, hφ2]
        have hp22 := p.2.2
        rw [normalShearSphere_core, normalShearSphere_core,
          (B.S3.S.G' i).extMap_eq, (B.S3.S.G' i).extMap_eq] at hp22
        exact hp22
      exact ⟨⟨(xc, yc), hxy_ne, hff⟩, Subtype.ext (Prod.ext hφ1 hφ2)⟩
    let e := Equiv.ofBijective toS ⟨htoS_inj, htoS_surj⟩
    let inv : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ f q.1 = f q.2} →
        {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ f q.1 = f q.2} :=
      fun q => e.symm (invS (e q))
    refine ⟨inv, fun q => by dsimp only [inv]; rw [e.apply_symm_apply, hinvS_invol, e.symm_apply_apply],
      fun q h => hinvS_nofix (e q) (by simpa [inv] using congrArg e h), ?_, ?_⟩
    · intro q
      have hkbq : (k, b, q.1.1) ≠ (k, b, q.1.2) := fun h => q.2.1 (congrArg (fun t => t.2.2) h)
      have hkbq' : (k, b, (inv q).1.1) ≠ (k, b, (inv q).1.2) := fun h => (inv q).2.1 (congrArg (fun t => t.2.2) h)
      obtain ⟨hx, hy⟩ := D.hinter_in_inner k k b b q.1.1 q.1.2 hkbq q.2.2
      obtain ⟨hx', hy'⟩ := D.hinter_in_inner k k b b (inv q).1.1 (inv q).1.2 hkbq' (inv q).2.2
      rw [hSign_eq k k b b (inv q).1.1 (inv q).1.2 hx' hy' (inv q).2.2,
        hSign_eq k k b b q.1.1 q.1.2 hx hy q.2.2]
      have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
      have hp1_eq : φ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
      have hp2_eq : φ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
      have htr_q := hinvS_tr (toS q)
      have hopp_q := hinvS_opp (toS q)
      simp only [swarmW09C_normalShear_localCoreMap] at htr_q hopp_q
      refine swarmW09C_decide_neg_int (mul_ne_zero (mul_ne_zero (hσ_ne k b) (hσ_ne k b)) htr_q) ?_
      change (σ k b * σ k b) * manifoldTransverseSign4D P.orient
        (fun u : Euc 2 => (B.S3.S.G' i).extMap (sphereLocalParam4D (φ (inv q).1.1.1) u, (D.off k b).1))
        (fun u : Euc 2 => (B.S3.S.G' i).extMap (sphereLocalParam4D (φ (inv q).1.2.1) u, (D.off k b).1))
        (sphereLocalCoord4D (φ (inv q).1.1.1)) (sphereLocalCoord4D (φ (inv q).1.2.1)) = _
      rw [hp1_eq, hp2_eq, hopp_q]; ring
    · intro q
      have hkbq : (k, b, q.1.1) ≠ (k, b, q.1.2) := fun h => q.2.1 (congrArg (fun t => t.2.2) h)
      have hkbq' : (k, b, (inv q).1.1) ≠ (k, b, (inv q).1.2) := fun h => (inv q).2.1 (congrArg (fun t => t.2.2) h)
      obtain ⟨hx, hy⟩ := D.hinter_in_inner k k b b q.1.1 q.1.2 hkbq q.2.2
      obtain ⟨hx', hy'⟩ := D.hinter_in_inner k k b b (inv q).1.1 (inv q).1.2 hkbq' (inv q).2.2
      have heq_inv : toS (inv q) = invS (toS q) := e.apply_symm_apply (invS (e q))
      have hp1_eq : φ (inv q).1.1.1 = (invS (toS q)).1.1 := congrArg (fun p => p.1.1) heq_inv
      have hp2_eq : φ (inv q).1.2.1 = (invS (toS q)).1.2 := congrArg (fun p => p.1.2) heq_inv
      exact hinvS_fill (toS q)
        (swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b))
        (swarmW12SphereFlipHomeo (D.u_g k b) (D.flip_b k b))
        f f q.1.1 (inv q).1.1 q.1.2 (inv q).1.2
        (D.c_scale k b • q.1.1.1) (D.c_scale k b • (inv q).1.1.1)
        (D.c_scale k b • q.1.2.1) (D.c_scale k b • (inv q).1.2.1)
        q.2.2 (inv q).2.2
        (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
        rfl hp1_eq rfl hp2_eq
        (fun t => by
          rw [D.hcore_inner k b _ (hSeg_in hx hx' t)]
          congr 3; change D.c_scale k b • ((1 - t.1) • q.1.1.1 + t.1 • (inv q).1.1.1) = _
          rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale k b) (1 - t.1),
            mul_comm (D.c_scale k b) t.1, ← smul_smul, ← smul_smul])
        (fun t => by
          rw [D.hcore_inner k b _ (hSeg_in hy hy' t)]
          congr 3; change D.c_scale k b • ((1 - t.1) • q.1.2.1 + t.1 • (inv q).1.2.1) = _
          rw [smul_add, smul_smul, smul_smul, mul_comm (D.c_scale k b) (1 - t.1),
            mul_comm (D.c_scale k b) t.1, ← smul_smul, ← smul_smul])

end UnifiedClause6Closure

#print axioms swarmW09C_thin_pipeReplacement_central
#print axioms swarmW09C_thin_pipeReplacement_avoid_closed
#print axioms swarmW09C_exists_uniform_G'_pushoff_radii
#print axioms swarmW09C_clause6_of_innerCapData

end Poincare4DModern.Core
