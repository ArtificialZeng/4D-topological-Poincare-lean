import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStraightenPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3GeneralDual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalizationWitness4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Fresh Dual Straightening & Product Meridian Assembly (`SwarmTorusFreshDual4D`)

Combines `SwarmGermStraighteningData` (`SwarmTorusStraightenPatch4D`) with global `GL⁺(2, ℝ)`
normal twisting, straight-line normal blending, compactness-based uniform tube shrinking, and
`exists_normalized_patch_fibre_v3` to turn ANY regular framed sphere `D₀` agreeing with a local
framed germ near a transverse hit into an exact product meridian matching `(G k).stage1.baseMap`
for `P1AStage4FreshDualData.ofGeneralProductMeridians`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FreshDualEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: optional reflection `SmoothEucDiffeo 2` (linear, isometric, fixing `0`). -/
private def swarmReflOrId (b : Bool) : SmoothEucDiffeo 2 :=
  if b then swarmNormalReflect2D
  else
    { toEquiv := Equiv.refl (Euc 2)
      contDiff_toFun := contDiff_id
      contDiff_invFun := contDiff_id }

private lemma swarmReflOrId_eq_fderiv (b : Bool) (w : Euc 2) :
    (swarmReflOrId b).toEquiv w =
      (if b then fderiv ℝ swarmNormalReflect2D.toEquiv 0 else ContinuousLinearMap.id ℝ (Euc 2)) w := by
  cases b
  · rfl
  · let R : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
      { toFun := fun v : Euc 2 => WithLp.toLp 2 ![-v 0, v 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    have href : fderiv ℝ swarmNormalReflect2D.toEquiv 0 = R := by
      have hEq : (swarmNormalReflect2D.toEquiv : Euc 2 → Euc 2) = R := rfl
      rw [hEq, R.fderiv]
    simp only [swarmReflOrId, ↓reduceIte, href]
    rfl

private lemma swarmReflOrId_norm (b : Bool) (w : Euc 2) : ‖(swarmReflOrId b).toEquiv w‖ = ‖w‖ := by
  cases b
  · rfl
  · change ‖swarmNormalReflect2D.toEquiv w‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swarmNormalReflect2D, Real.norm_eq_abs, sq_abs]

private lemma swarmReflOrId_mapsTo (b : Bool) : MapsTo (swarmReflOrId b).toEquiv ClosedD2 ClosedD2 := by
  intro w hw
  rw [mem_closedBall_zero_iff, swarmReflOrId_norm]
  exact mem_closedBall_zero_iff.mp hw

/-- Helper: a lower-triangular block map `L : Euc4 →L[ℝ] Euc4` with `euc4FstCLM (L h) = euc4FstCLM h`
and bijective second-block action `w ↦ euc4SndCLM (L (0, w))` is bijective. -/
private lemma bijective_euc4_of_lower_tri {L : Euc4 →L[ℝ] Euc4}
    (h1 : ∀ h : Euc4, euc4FstCLM (L h) = euc4FstCLM h)
    (h2 : Function.Bijective (fun w : Euc 2 => euc4SndCLM (L (euc2ProdToEuc4 (0, w))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hf0 : euc4FstCLM h = 0 := by rw [← h1 h, hh, map_zero]
    have hsplit : h = euc2ProdToEuc4 (0, euc4SndCLM h) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (0, euc4SndCLM h)
      rw [hf0]
    have hs0 : euc4SndCLM h = 0 := h2.1 (by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      change euc4SndCLM (L (euc2ProdToEuc4 (0, euc4SndCLM h))) = euc4SndCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [← hsplit, hh, h00, map_zero, map_zero, map_zero])
    rw [hsplit, hs0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Part 1 (Lemma 2): Given a local germ-straightening datum `G` and ANY everywhere-regular
`CInfFramedSphere M K_ext` `D₀` agreeing with `γ_framed (q, c_η • w)` near `(x₀.1, 0)`,
straightens `D₀` inside `G.Φ '' G.W_Φ ⊆ U_loc` (fixing the pushed-forward core `G.Ψ ∘ D₀.core`
identically everywhere on `SphereS2`!) to obtain an everywhere-regular `D₁ : CInfFramedSphere M K_ext`
with an EXACT product patch `D₁.framing (⟨G.patch₀ u, _⟩, v) = F_W (x_q + r_v • v.1, u)` for ALL
`u ∈ closedBall 0 G.r_patch` and `v ∈ ClosedD2`! -/
theorem exists_straightened_sphere_from_germ
    {F_W : Euc4 → M} {x_q : Euc 2} {U_loc : Set M}
    {x₀ : SphereS2} {ρ_germ r_germ : ℝ} {γ_framed : Euc 3 × Euc 2 → M}
    (G : SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed)
    {K_ext : Set M} (D₀ : CInfFramedSphere M K_ext)
    (hD₀_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D₀.framing (q, v)) ∘ sphereLocalFramedMap4D D₀ q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    {c_η δ_w : ℝ} (hc_η : 0 < c_η) (hδ_w : 0 < δ_w)
    (hAgree : ∀ q ∈ ball x₀.1 ρ_germ, ∀ w ∈ ball (0 : Euc 2) δ_w,
      D₀.extMap (q, w) = γ_framed (q, c_η • w))
    (hK_disj : Disjoint (G.Φ '' G.W_Φ) K_ext) :
    ∃ (D₁ : CInfFramedSphere M K_ext) (r_v : ℝ),
      0 < r_v ∧
      (∀ (q : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D₁.framing (q, v)) ∘ sphereLocalFramedMap4D D₁ q)
          (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) ∧
      (∀ x : SphereS2, D₁.core x = G.Ψ (D₀.core x)) ∧
      (∀ p : SphereS2 × ClosedD2, D₁.framing p ∈ G.Φ '' G.W_Φ ∨ D₁.framing p ∈ Set.range D₀.framing) ∧
      (∀ (u : Euc 2) (hu : u ∈ closedBall (0 : Euc 2) G.r_patch) (v : ClosedD2),
        D₁.framing (⟨G.patch₀ u, G.hpatch₀_S2 u hu⟩, v) =
          F_W (euc2ProdToEuc4 (x_q + r_v • v.1, u))) := by
  classical
  -- Step 1: Push `D₀` forward by `G.Ψ` → `D_a`, then apply optional reflection `G.flip` → `D_b`.
  have hClear_a : Disjoint (G.Ψ '' Set.range D₀.framing) K_ext := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hK
    by_cases hyW : y ∈ G.Φ '' G.W_Φ
    · exact Set.disjoint_left.mp hK_disj (G.hΨ_maps hyW) hK
    · rw [G.hΨ_supp y hyW] at hK
      exact Set.disjoint_left.mp D₀.disjoint_K hy hK
  obtain ⟨D_a, hDa_fr, hDa_ext, hDa_reg⟩ := exists_regular_sphere_mapDiffeo_M D₀ G.Ψ hClear_a hD₀_reg
  let refD : SmoothEucDiffeo 2 := swarmReflOrId G.flip
  let refL : Euc 2 →L[ℝ] Euc 2 :=
    if G.flip then fderiv ℝ swarmNormalReflect2D.toEquiv 0 else ContinuousLinearMap.id ℝ (Euc 2)
  obtain ⟨D_b, hDb_fr, hDb_reg⟩ := exists_regular_sphere_normal_reparam_M D_a refD (swarmReflOrId_mapsTo G.flip) hDa_reg
  -- Wait: `D_b.extMap (q, w) = D_a.extMap (q, refD.toEquiv w)`? Let's get `D_b` directly via our explicit `extB`:
  -- Better yet, work directly with `extB (p) := D_a.extMap (p.1, refL p.2)` which agrees with `D_b.framing`!
  -- Actually, notice `D_b.framing (q, v) = D_a.framing (q, ⟨refD.toEquiv v.1, _⟩) = G.Ψ (D₀.framing (q, ⟨refL v.1, _⟩))`.
  -- And `exists_regular_sphere_normal_reparam_M` does not expose `D_b.extMap`, so let's build `D_b` explicitly
  -- or just re-use `D_a.extMap (p.1, refL p.2)` directly in `extC`!
  have hDa_in : ∀ p : SphereS2 × ClosedD2, D_a.framing p ∈ G.Φ '' G.W_Φ ∨ D_a.framing p ∈ Set.range D₀.framing := by
    intro p
    rw [hDa_fr]
    by_cases hW : D₀.framing p ∈ G.Φ '' G.W_Φ
    · left; exact G.hΨ_maps hW
    · right; rw [G.hΨ_supp _ hW]; exact mem_range_self p
  -- Step 2: Uniform bound `C_Γ > 0` on `G.γ_gl2 t w` for `t ∈ Icc 0 1, ‖w‖ ≤ 1`, then global `GL⁺(2, ℝ)` twist `extC`!
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_bound_of_continuousOn
    (G.hγ_gl2_cd.continuous.continuousOn)
  let C_Γ : ℝ := max 1 C₀
  have hC_Γ : 0 < C_Γ := zero_lt_one.trans_le (le_max_left _ _)
  have hΓ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc 2, ‖G.γ_gl2 t w‖ ≤ C_Γ * ‖w‖ := fun t ht w => by
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : Euc 2 := ‖w‖⁻¹ • w
      have hu : u ∈ closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff]; dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp.le), inv_mul_cancel₀ hwp.ne']
      have hb : ‖G.γ_gl2 t u‖ ≤ C_Γ := (hC₀ (t, u) ⟨ht, hu⟩).trans (le_max_right _ _)
      have hsm : G.γ_gl2 t w = ‖w‖ • G.γ_gl2 t u := by
        dsimp only [u]; rw [map_smul, smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
      rw [hsm, norm_smul, Real.norm_of_nonneg hwp.le]
      nlinarith
  let μ₀ : ℝ := min (1 / (C_Γ + 1)) (δ_w / (2 * (C_Γ + 1)))
  have hμ₀ : 0 < μ₀ := lt_min (by positivity) (by positivity)
  have hμ₀_C : μ₀ * C_Γ < 1 := by
    have h1 : μ₀ ≤ 1 / (C_Γ + 1) := min_le_left _ _
    have h2 : μ₀ * C_Γ ≤ C_Γ / (C_Γ + 1) := by
      have := mul_le_mul_of_nonneg_right h1 hC_Γ.le
      rwa [one_div_mul_eq_div] at this
    have h3 : C_Γ / (C_Γ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact h2.trans_lt h3
  have hμ₀_δ : μ₀ * C_Γ < δ_w := by
    have h1 : μ₀ ≤ δ_w / (2 * (C_Γ + 1)) := min_le_right _ _
    have h2 : μ₀ * C_Γ ≤ δ_w * C_Γ / (2 * (C_Γ + 1)) := by
      have := mul_le_mul_of_nonneg_right h1 hC_Γ.le
      rwa [div_mul_eq_mul_div] at this
    have h3 : δ_w * C_Γ / (2 * (C_Γ + 1)) < δ_w := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact h2.trans_lt h3
  -- Use `3 * G.ρ_blend` for `χ_S` so `χ_S = 1` on `closedBall x₀.1 (3 * G.ρ_blend / 4)`!
  let χ_S : Euc 3 → ℝ := swarmBump3D x₀.1 (3 * G.ρ_blend)
  let Γ : Euc 3 → (Euc 2 →L[ℝ] Euc 2) := fun q => G.γ_gl2 (χ_S q)
  have hΓ_norm : ∀ (q : Euc 3) (w : Euc 2), ‖μ₀ • Γ q w‖ ≤ (μ₀ * C_Γ) * ‖w‖ := fun q w => by
    rw [norm_smul, Real.norm_of_nonneg hμ₀.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΓ_bound _ (swarmBump3D_mem_Icc _ _ _) w) hμ₀.le
  have hΓ_maps : ∀ (q : Euc 3) (w : Euc 2), ‖w‖ ≤ 1 → ‖refL (μ₀ • Γ q w)‖ ≤ 1 ∧ ‖refL (μ₀ • Γ q w)‖ < δ_w := by
    intro q w hw
    have hnr : ‖refL (μ₀ • Γ q w)‖ = ‖μ₀ • Γ q w‖ := by
      rw [← swarmReflOrId_eq_fderiv G.flip, swarmReflOrId_norm]
    rw [hnr]
    have hle := hΓ_norm q w
    constructor
    · nlinarith [norm_nonneg w]
    · have : (μ₀ * C_Γ) * ‖w‖ ≤ μ₀ * C_Γ := by nlinarith [mul_nonneg hμ₀.le hC_Γ.le]
      linarith
  let extC : Euc 3 × Euc 2 → M := fun p => D_a.extMap (p.1, refL (μ₀ • Γ p.1 p.2))
  have hextC_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extC := by
    have hχ_cd : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (χ_S p.1, p.2)) :=
      ((contDiff_swarmBump3D x₀.1 (3 * G.ρ_blend)).comp contDiff_fst).prodMk contDiff_snd
    have htw_cd : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => refL (μ₀ • Γ p.1 p.2)) :=
      refL.contDiff.comp ((G.hγ_gl2_cd.comp hχ_cd).const_smul μ₀)
    exact D_a.contMDiff_extMap.comp (contDiff_fst.prodMk htw_cd).contMDiff
  have hextC_zero : ∀ q : Euc 3, extC (q, 0) = G.Ψ (D₀.extMap (q, 0)) := fun q => by
    dsimp only [extC]; rw [map_zero, smul_zero, map_zero, hDa_ext]
  have hextC_agree : ∀ q ∈ ball x₀.1 (3 * G.ρ_blend / 4), ∀ w ∈ closedBall (0 : Euc 2) 1,
      extC (q, w) = G.Ψ (γ_framed (q, (c_η * μ₀) • refL (G.M₀_inv w))) := by
    intro q hq w hw
    have hq_norm : ‖q - x₀.1‖ ≤ (3 * G.ρ_blend) / 4 := by
      have := mem_ball_iff_norm.mp hq; linarith
    have hχ1 : χ_S q = 1 := swarmBump3D_eq_one (by linarith [G.hρ_blend]) hq_norm
    have hΓ1 : Γ q = G.M₀_inv := by dsimp only [Γ]; rw [hχ1, G.hγ_gl2_1]
    have hq_germ : q ∈ ball x₀.1 ρ_germ := by
      rw [mem_ball_iff_norm] at hq ⊢; linarith [G.hρ_lt_germ, G.hρ_blend]
    have hw_δ : refL (μ₀ • Γ q w) ∈ ball (0 : Euc 2) δ_w :=
      mem_ball_zero_iff.mpr (hΓ_maps q w (mem_closedBall_zero_iff.mp hw)).2
    dsimp only [extC]
    rw [hDa_ext, hAgree q hq_germ _ hw_δ, hΓ1, map_smul, smul_smul]
  have hextC_in : ∀ (q : SphereS2) (w : Euc 2), ‖w‖ ≤ 1 →
      extC (q.1, w) ∈ G.Φ '' G.W_Φ ∨ extC (q.1, w) ∈ Set.range D₀.framing := by
    intro q w hw
    have hw1 : refL (μ₀ • Γ q.1 w) ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (hΓ_maps q.1 w hw).1
    have hEq : extC (q.1, w) = D_a.framing (q, ⟨refL (μ₀ • Γ q.1 w), hw1⟩) := by
      dsimp only [extC]; exact D_a.extMap_eq q ⟨refL (μ₀ • Γ q.1 w), hw1⟩
    rw [hEq]; exact hDa_in _
  -- Check that `extC` is everywhere regular on `SphereS2 × ClosedD2`:
  have hextC_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extC (q.1, v.1)) ∘ rawSphereLocalMap extC q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))) := by
    intro q v
    let z := euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)
    let Ψ_tw : Euc4 → Euc4 := fun x =>
      euc2ProdToEuc4 (euc4FstCLM x, refL (μ₀ • Γ (sphereLocalParam4D q (euc4FstCLM x)) (euc4SndCLM x)))
    have hΨtw_cd : ContDiff ℝ ∞ Ψ_tw := by
      have h1 : ContDiff ℝ ∞ (fun x : Euc4 => (χ_S (sphereLocalParam4D q (euc4FstCLM x)), euc4SndCLM x)) :=
        ((contDiff_swarmBump3D x₀.1 (3 * G.ρ_blend)).comp
          ((contDiff_sphereLocalParam4D q).comp euc4FstCLM.contDiff)).prodMk euc4SndCLM.contDiff
      exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
        (refL.contDiff.comp ((G.hγ_gl2_cd.comp h1).const_smul μ₀)))
    have hΨtw_z : Ψ_tw z = euc2ProdToEuc4 (sphereLocalCoord4D q, refL (μ₀ • Γ q.1 v.1)) := by
      dsimp only [Ψ_tw, z]
      have hf : euc4FstCLM (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)) = sphereLocalCoord4D q := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)) = v.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, sphereLocalParam4D_sphereLocalCoord4D]
    have hΨtw_bij : Function.Bijective (fderiv ℝ Ψ_tw z) := by
      apply bijective_euc4_of_lower_tri
      · intro h
        have hcomp : euc4FstCLM ∘ Ψ_tw = euc4FstCLM := by
          funext x; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hfd := congrArg (fun f : Euc4 → Euc 2 => fderiv ℝ f z h) hcomp
        rw [fderiv_comp z euc4FstCLM.differentiableAt (hΨtw_cd.differentiable (by simp) z),
          ContinuousLinearMap.comp_apply, euc4FstCLM.fderiv, euc4FstCLM.fderiv] at hfd
        exact hfd
      · let L2 : Euc 2 →L[ℝ] Euc 2 := refL.comp (μ₀ • Γ q.1)
        have hEq_L2 : (fun w : Euc 2 => euc4SndCLM (fderiv ℝ Ψ_tw z (euc2ProdToEuc4 (0, w)))) = L2 := by
          let inc2 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
            ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
          let slice : Euc 2 → Euc 2 := fun w => euc4SndCLM (Ψ_tw (z + inc2 w))
          have hslice_eq : slice = fun w => L2 (v.1 + w) := by
            funext w
            have hadd : z + inc2 w = euc2ProdToEuc4 (sphereLocalCoord4D q, v.1 + w) := by
              change euc2ProdToEuc4CLM (sphereLocalCoord4D q, v.1) + euc2ProdToEuc4CLM (0, w) =
                euc2ProdToEuc4CLM (sphereLocalCoord4D q, v.1 + w)
              rw [← map_add]; congr 1; apply Prod.ext <;> simp
            dsimp only [slice, Ψ_tw, L2]
            rw [hadd]
            have hf : euc4FstCLM (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1 + w)) = sphereLocalCoord4D q := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hs : euc4SndCLM (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1 + w)) = v.1 + w := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hf, hs, sphereLocalParam4D_sphereLocalCoord4D]
            rfl
          have hfd_slice1 : fderiv ℝ slice 0 = euc4SndCLM.comp ((fderiv ℝ Ψ_tw z).comp inc2) := by
            have haff : HasFDerivAt (fun w : Euc 2 => z + inc2 w) inc2 0 :=
              inc2.hasFDerivAt.const_add z
            have h0 : z + inc2 0 = z := by simp
            have hΨ0 : HasFDerivAt Ψ_tw (fderiv ℝ Ψ_tw z) (z + inc2 0) := by
              rw [h0]; exact (hΨtw_cd.differentiable (by simp) z).hasFDerivAt
            exact (euc4SndCLM.hasFDerivAt.comp 0 (hΨ0.comp 0 haff)).fderiv
          have hfd_slice2 : fderiv ℝ slice 0 = L2 := by
            rw [hslice_eq]
            have h1 : HasFDerivAt (fun w : Euc 2 => L2 (v.1 + w)) L2 0 := by
              have hadd : HasFDerivAt (fun w : Euc 2 => v.1 + w) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
                (hasFDerivAt_id (0 : Euc 2)).const_add v.1
              simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
                L2.hasFDerivAt.comp (0 : Euc 2) hadd
            exact h1.fderiv
          funext w
          have h1 := congrArg (fun A : Euc 2 →L[ℝ] Euc 2 => A w) (hfd_slice1.symm.trans hfd_slice2)
          exact h1
        rw [hEq_L2]
        have href_bij : Function.Bijective refL := by
          dsimp only [refL]; split_ifs
          · exact swarmNormalReflect2D.bijective_fderiv 0
          · exact Function.bijective_id
        have hΓ_bij : Function.Bijective (Γ q.1) := G.hγ_gl2_bij _ (swarmBump3D_mem_Icc _ _ _)
        have hsm_bij : Function.Bijective (μ₀ • Γ q.1) := by
          constructor
          · intro a b hab
            have h1 : μ₀ • Γ q.1 a = μ₀ • Γ q.1 b := hab
            exact hΓ_bij.1 (smul_right_injective (Euc 2) hμ₀.ne' h1)
          · intro y
            obtain ⟨x, hx⟩ := hΓ_bij.2 (μ₀⁻¹ • y)
            refine ⟨x, ?_⟩
            change μ₀ • Γ q.1 x = y
            rw [hx, smul_smul, mul_inv_cancel₀ hμ₀.ne', one_smul]
        exact href_bij.comp hsm_bij
    have hcomp_C : rawSphereLocalMap extC q = sphereLocalFramedMap4D D_a q ∘ Ψ_tw := by
      funext x; dsimp only [rawSphereLocalMap, extC, sphereLocalFramedMap4D, Ψ_tw, Function.comp]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hw1 : refL (μ₀ • Γ q.1 v.1) ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (hΓ_maps q.1 v.1 (mem_closedBall_zero_iff.mp v.2)).1
    have hextC_eq : extC (q.1, v.1) = D_a.framing (q, ⟨refL (μ₀ • Γ q.1 v.1), hw1⟩) :=
      D_a.extMap_eq q ⟨refL (μ₀ • Γ q.1 v.1), hw1⟩
    have hDa_bij := hDa_reg q ⟨refL (μ₀ • Γ q.1 v.1), hw1⟩
    rw [← hΨtw_z, ← hextC_eq] at hDa_bij
    have hDa_diff : DifferentiableAt ℝ (chartAt Euc4 (extC (q.1, v.1)) ∘ sphereLocalFramedMap4D D_a q) (Ψ_tw z) := by
      by_contra hn
      rw [fderiv_zero_of_not_differentiableAt hn] at hDa_bij
      have heq := hDa_bij.1 (a₁ := (0 : Euc4)) (a₂ := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (by simp)
      have hf := congrArg (fun u : Euc4 => u 0) heq; norm_num at hf
    rw [hcomp_C]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (extC (q.1, v.1)) ∘ sphereLocalFramedMap4D D_a q) ∘ Ψ_tw) z)
    rw [fderiv_comp z hDa_diff (hΨtw_cd.differentiable (by simp) z)]
    exact hDa_bij.comp hΨtw_bij
  -- Step 3: Straight-line normal blend inside `ball x₀.1 (3 * G.ρ_blend / 4)` using `η_S = swarmBump3D x₀.1 G.ρ_blend`!
  let η_S : Euc 3 → ℝ := swarmBump3D x₀.1 G.ρ_blend
  let lam_c : ℝ := c_η * μ₀
  have hlam_c : 0 < lam_c := mul_pos hc_η hμ₀
  let H_c : Euc 3 × Euc 2 → Euc4 := fun p => G.inv_Φ (extC p)
  let H_blend : Euc 3 × Euc 2 → Euc4 := fun p =>
    H_c (p.1, 0) + (1 - η_S p.1) • (H_c p - H_c (p.1, 0)) + η_S p.1 • euc2ProdToEuc4 (lam_c • p.2, 0)
  -- Find `r_safe ∈ (0, 1/4]` such that on `closedBall x₀.1 (3 * G.ρ_blend / 4) × closedBall 0 (2 * r_safe)`:
  -- `extC p ∈ G.Φ '' G.W_Φ` AND `H_blend p ∈ G.W_Φ`!
  have hU_safe_open : IsOpen {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ ∧ extC (p.1, 0) ∈ G.Φ '' G.W_Φ ∧
      H_blend p ∈ G.W_Φ} := by
    have h1 : IsOpen {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ} :=
      G.hΦW_open.preimage hextC_cd.continuous
    have h2 : IsOpen {p : Euc 3 × Euc 2 | extC (p.1, 0) ∈ G.Φ '' G.W_Φ} :=
      G.hΦW_open.preimage (hextC_cd.continuous.comp (continuous_fst.prodMk continuous_const))
    have hHc_cont : ContinuousOn H_c {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ ∧ extC (p.1, 0) ∈ G.Φ '' G.W_Φ} :=
      G.hinv_cd.continuousOn.comp hextC_cd.continuous.continuousOn (fun _ hp => hp.1)
    have hHc0_cont : ContinuousOn (fun p : Euc 3 × Euc 2 => H_c (p.1, 0))
        {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ ∧ extC (p.1, 0) ∈ G.Φ '' G.W_Φ} :=
      G.hinv_cd.continuousOn.comp (hextC_cd.continuous.comp (continuous_fst.prodMk continuous_const)).continuousOn
        (fun _ hp => hp.2)
    have hη_cont : Continuous (fun p : Euc 3 × Euc 2 => η_S p.1) :=
      (contDiff_swarmBump3D x₀.1 G.ρ_blend).continuous.comp continuous_fst
    have hlin_cont : Continuous (fun p : Euc 3 × Euc 2 => euc2ProdToEuc4 (lam_c • p.2, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.const_smul lam_c).prodMk continuous_const)
    have hHb_cont : ContinuousOn H_blend {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ ∧ extC (p.1, 0) ∈ G.Φ '' G.W_Φ} :=
      (hHc0_cont.add ((continuousOn_const.sub hη_cont.continuousOn).smul (hHc_cont.sub hHc0_cont))).add
        (hη_cont.continuousOn.smul hlin_cont.continuousOn)
    have h3 := hHb_cont.isOpen_inter_preimage (h1.inter h2) G.hW_open
    convert h3 using 1
    ext p; simp [and_assoc]
  have hsafe_tube : closedBall x₀.1 (3 * G.ρ_blend / 4) ×ˢ ({0} : Set (Euc 2)) ⊆
      {p : Euc 3 × Euc 2 | extC p ∈ G.Φ '' G.W_Φ ∧ extC (p.1, 0) ∈ G.Φ '' G.W_Φ ∧ H_blend p ∈ G.W_Φ} := by
    rintro ⟨q, w⟩ ⟨hq, hw⟩
    rw [Set.mem_singleton_iff] at hw; subst hw
    have hq_b : q ∈ ball x₀.1 G.ρ_blend := by
      rw [mem_closedBall_iff_norm] at hq; rw [mem_ball_iff_norm]; linarith [G.hρ_blend]
    have hq_g : q ∈ ball x₀.1 ρ_germ := ball_subset_ball G.hρ_lt_germ.le hq_b
    have hExt0 : extC (q, 0) = G.Ψ (γ_framed (q, 0)) := by
      rw [hextC_zero, hAgree q hq_g 0 (mem_ball_self hδ_w), smul_zero]
    have hmemW : extC (q, 0) ∈ G.Φ '' G.W_Φ := hExt0.symm ▸ G.hγ_in_W q hq_b
    refine ⟨hmemW, hmemW, ?_⟩
    have hHb0 : H_blend (q, 0) = H_c (q, 0) := by
      dsimp only [H_blend]
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [sub_self, smul_zero, add_zero, smul_zero, h00, smul_zero, add_zero]
    rw [hHb0]
    rcases hmemW with ⟨z, hzW, hzEq⟩
    dsimp only [H_c]; rw [← hzEq, G.hleft z hzW]; exact hzW
  obtain ⟨U_s, V_s, _, hVs_open, hCB_Us, h0_Vs, hUV_s⟩ :=
    generalized_tube_lemma (isCompact_closedBall x₀.1 (3 * G.ρ_blend / 4)) isCompact_singleton hU_safe_open hsafe_tube
  obtain ⟨r_s0, hr_s0, hB_s0⟩ := Metric.isOpen_iff.mp hVs_open 0 (h0_Vs (Set.mem_singleton 0))
  let r_safe : ℝ := min (1 / 4) (r_s0 / 4)
  have hr_safe : 0 < r_safe := lt_min (by norm_num) (by positivity)
  have h2rs_lt_rs0 : 2 * r_safe < r_s0 := by linarith [min_le_right (1 / 4 : ℝ) (r_s0 / 4)]
  have h2rs_le_half : 2 * r_safe ≤ 1 / 2 := by linarith [min_le_left (1 / 4 : ℝ) (r_s0 / 4)]
  have hsafe_on : ∀ q ∈ closedBall x₀.1 (3 * G.ρ_blend / 4), ∀ w ∈ ball (0 : Euc 2) (2 * r_safe),
      extC (q, w) ∈ G.Φ '' G.W_Φ ∧ extC (q, 0) ∈ G.Φ '' G.W_Φ ∧ H_blend (q, w) ∈ G.W_Φ := fun q hq w hw =>
    hUV_s ⟨hCB_Us hq, hB_s0 (ball_subset_ball h2rs_lt_rs0.le hw)⟩
  -- Define the globally `C^∞` blended map `extU : Euc 3 × Euc 2 → M`:
  let extU : Euc 3 × Euc 2 → M := fun p =>
    if ‖p.1 - x₀.1‖ < 3 * G.ρ_blend / 4 then
      G.Φ (H_blend (p.1, swarmScaledClamp2D r_safe p.2))
    else
      extC (p.1, swarmScaledClamp2D r_safe p.2)
  have hextU_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extU := by
    intro p
    by_cases hp : ‖p.1 - x₀.1‖ < 3 * G.ρ_blend / 4
    · have hopen_in : IsOpen (ball x₀.1 (3 * G.ρ_blend / 4) ×ˢ (Set.univ : Set (Euc 2))) :=
        isOpen_ball.prod isOpen_univ
      have hp_in : p ∈ ball x₀.1 (3 * G.ρ_blend / 4) ×ˢ (Set.univ : Set (Euc 2)) :=
        ⟨mem_ball_iff_norm.mpr hp, trivial⟩
      have hev : extU =ᶠ[𝓝 p] fun r => G.Φ (H_blend (r.1, swarmScaledClamp2D r_safe r.2)) := by
        filter_upwards [hopen_in.mem_nhds hp_in] with r hr
        exact ite_eq_left (mem_ball_iff_norm.mp hr.1)
      have hcl_lt : ∀ w : Euc 2, swarmScaledClamp2D r_safe w ∈ ball (0 : Euc 2) (2 * r_safe) := fun w =>
        mem_ball_zero_iff.mpr (swarmScaledClamp2D_norm_lt hr_safe w)
      have hHc_at : ContDiffAt ℝ ∞ (fun r : Euc 3 × Euc 2 => H_c (r.1, swarmScaledClamp2D r_safe r.2)) p := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun r : Euc 3 × Euc 2 => extC (r.1, swarmScaledClamp2D r_safe r.2)) p :=
          hextC_cd.contMDiffAt.comp p
            (contDiff_fst.prodMk ((contDiff_swarmScaledClamp2D r_safe).comp contDiff_snd)).contMDiff.contMDiffAt
        have hmem := (hsafe_on p.1 (ball_subset_closedBall hp_in.1) _ (hcl_lt p.2)).1
        exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp p h1)
      have hHc0_at : ContDiffAt ℝ ∞ (fun r : Euc 3 × Euc 2 => H_c (r.1, 0)) p := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun r : Euc 3 × Euc 2 => extC (r.1, 0)) p :=
          hextC_cd.contMDiffAt.comp p (contDiff_fst.prodMk contDiff_const).contMDiff.contMDiffAt
        have hmem := (hsafe_on p.1 (ball_subset_closedBall hp_in.1) _ (hcl_lt p.2)).2.1
        exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp p h1)
      have hη_at : ContDiffAt ℝ ∞ (fun r : Euc 3 × Euc 2 => η_S r.1) p :=
        ((contDiff_swarmBump3D x₀.1 G.ρ_blend).comp contDiff_fst).contDiffAt
      have hlin_at : ContDiffAt ℝ ∞ (fun r : Euc 3 × Euc 2 =>
          euc2ProdToEuc4 (lam_c • swarmScaledClamp2D r_safe r.2, 0)) p :=
        (euc2ProdToEuc4CLM.contDiff.comp ((((contDiff_swarmScaledClamp2D r_safe).comp contDiff_snd).const_smul lam_c).prodMk
          contDiff_const)).contDiffAt
      have hHb_at : ContDiffAt ℝ ∞ (fun r : Euc 3 × Euc 2 => H_blend (r.1, swarmScaledClamp2D r_safe r.2)) p :=
        (hHc0_at.add ((contDiffAt_const.sub hη_at).smul (hHc_at.sub hHc0_at))).add (hη_at.smul hlin_at)
      have hHb_W := (hsafe_on p.1 (ball_subset_closedBall hp_in.1) _ (hcl_lt p.2)).2.2
      have hΦ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G.Φ (H_blend (p.1, swarmScaledClamp2D r_safe p.2)) :=
        G.hΦ_cd.contMDiffAt (isOpen_ball.mem_nhds (G.hW_sub hHb_W))
      exact (hΦ_at.comp p hHb_at.contMDiffAt).congr_of_eventuallyEq hev
    · have hgt : G.ρ_blend / 2 < ‖p.1 - x₀.1‖ := by linarith [not_lt.mp hp, G.hρ_blend]
      have hopen_out : IsOpen ({r : Euc 3 × Euc 2 | G.ρ_blend / 2 < ‖r.1 - x₀.1‖}) :=
        isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
      have hev : extU =ᶠ[𝓝 p] fun r => extC (r.1, swarmScaledClamp2D r_safe r.2) := by
        filter_upwards [hopen_out.mem_nhds hgt] with r hr
        dsimp only [extU]
        split_ifs with hlt
        · have hη0 : η_S r.1 = 0 := swarmBump3D_eq_zero G.hρ_blend hr.le
          have hcl : swarmScaledClamp2D r_safe r.2 ∈ ball (0 : Euc 2) (2 * r_safe) :=
            mem_ball_zero_iff.mpr (swarmScaledClamp2D_norm_lt hr_safe r.2)
          have hmem := (hsafe_on r.1 (mem_closedBall_iff_norm.mpr hlt.le) _ hcl).1
          have hHb_eq : H_blend (r.1, swarmScaledClamp2D r_safe r.2) = H_c (r.1, swarmScaledClamp2D r_safe r.2) := by
            dsimp only [H_blend]; rw [hη0]; simp
          rw [hHb_eq]; exact G.hright _ hmem
        · rfl
      have hC_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun r : Euc 3 × Euc 2 => extC (r.1, swarmScaledClamp2D r_safe r.2)) p :=
        hextC_cd.contMDiffAt.comp p
          (contDiff_fst.prodMk ((contDiff_swarmScaledClamp2D r_safe).comp contDiff_snd)).contMDiff.contMDiffAt
      exact hC_at.congr_of_eventuallyEq hev
  have hextU_zero : ∀ q : Euc 3, extU (q, 0) = G.Ψ (D₀.extMap (q, 0)) := fun q => by
    dsimp only [extU]
    have hcl0 : swarmScaledClamp2D r_safe 0 = 0 := swarmScaledClamp2D_eq_self hr_safe (by simp [hr_safe.le])
    rw [hcl0]
    split_ifs with hlt
    · have hHb0 : H_blend (q, 0) = H_c (q, 0) := by
        dsimp only [H_blend]
        have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [sub_self, smul_zero, add_zero, smul_zero, h00, smul_zero, add_zero]
      have hmem := (hsafe_on q (mem_closedBall_iff_norm.mpr hlt.le) 0 (mem_ball_self (by positivity))).1
      rw [hHb0, G.hright _ hmem, hextC_zero]
    · exact hextC_zero q
  have hextU_in : ∀ (q : SphereS2) (w : Euc 2),
      extU (q.1, w) ∈ G.Φ '' G.W_Φ ∨ extU (q.1, w) ∈ Set.range D₀.framing := fun q w => by
    dsimp only [extU]
    have hcl : swarmScaledClamp2D r_safe w ∈ ball (0 : Euc 2) (2 * r_safe) :=
      mem_ball_zero_iff.mpr (swarmScaledClamp2D_norm_lt hr_safe w)
    split_ifs with hlt
    · left
      exact ⟨_, (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hlt.le) _ hcl).2.2, rfl⟩
    · exact hextC_in q _ ((mem_ball_zero_iff.mp hcl).le.trans (by linarith [h2rs_le_half]))
  -- Step 4: Prove regularity of `extU` at `(q, 0)` for EVERY `q : SphereS2`!
  have hextU_reg0 : ∀ q : SphereS2,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extU (q.1, 0)) ∘ rawSphereLocalMap extU q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, 0))) := by
    intro q
    by_cases hq_in : ‖q.1 - x₀.1‖ < 3 * G.ρ_blend / 4
    · -- Inside `ball x₀.1 (3 * G.ρ_blend / 4)`: switch to `x₀` chart and compare with `G.hblend_bij`!
      have hq_b : q.1 ∈ ball x₀.1 G.ρ_blend := by
        rw [mem_ball_iff_norm]; linarith [G.hρ_blend]
      have hq_dom : q.1 ∈ sphereLocalInvDom x₀ := G.hblend_dom hq_b
      rw [bijective_fderiv_sphereLocal_change hextU_cd hq_dom 0 (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source Euc4 _)]
      let uq : Euc 2 := sphereLocalInv4D x₀ q.1
      let zq : Euc4 := euc2ProdToEuc4 (uq, 0)
      have hsp_uq : sphereLocalParam4D x₀ uq = q.1 := sphereLocalParam4D_sphereLocalInv4D x₀ q.2 hq_dom
      -- On a neighborhood of `zq`, `rawSphereLocalMap extU x₀ = G.Φ ∘ Hb_loc`:
      let H1 : Euc 2 × Euc 2 → Euc4 := fun p =>
        G.inv_Φ (G.Ψ (γ_framed (sphereLocalParam4D x₀ p.1, refL (G.M₀_inv p.2))))
      let Hb_loc : Euc4 → Euc4 := fun z =>
        H_blend (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)
      let t₀ : ℝ := η_S q.1
      let Hb_frz : Euc4 → Euc4 := fun z =>
        H1 (euc4FstCLM z, 0) + (1 - t₀) • (H1 (euc4FstCLM z, lam_c • euc4SndCLM z) - H1 (euc4FstCLM z, 0)) +
          t₀ • euc2ProdToEuc4 (lam_c • euc4SndCLM z, 0)
      have hopen_zq : IsOpen {z : Euc4 | ‖sphereLocalParam4D x₀ (euc4FstCLM z) - x₀.1‖ < 3 * G.ρ_blend / 4 ∧
          ‖euc4SndCLM z‖ < r_safe} :=
        (isOpen_lt ((contDiff_sphereLocalParam4D x₀).continuous.comp euc4FstCLM.continuous |>.sub
          continuous_const).norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
      have hzq_mem : zq ∈ {z : Euc4 | ‖sphereLocalParam4D x₀ (euc4FstCLM z) - x₀.1‖ < 3 * G.ρ_blend / 4 ∧
          ‖euc4SndCLM z‖ < r_safe} := by
        have hf : euc4FstCLM zq = uq := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM zq = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨?_, ?_⟩
        · rw [hf, hsp_uq]; exact hq_in
        · rw [hs, norm_zero]; exact hr_safe
      have hHb_ev : rawSphereLocalMap extU x₀ =ᶠ[𝓝 zq] G.Φ ∘ Hb_loc := by
        filter_upwards [hopen_zq.mem_nhds hzq_mem] with z hz
        change extU (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z) = G.Φ (Hb_loc z)
        dsimp only [extU, Hb_loc]
        rw [ite_eq_left hz.1, swarmScaledClamp2D_eq_self hr_safe hz.2.le]
      -- Show `Hb_loc` and `Hb_frz` have the EXACT same `fderiv` at `zq` (product rule for `η_S - t₀` times vanishing factor!):
      have hHc_eq_H1 : ∀ z ∈ {z : Euc4 | ‖sphereLocalParam4D x₀ (euc4FstCLM z) - x₀.1‖ < 3 * G.ρ_blend / 4 ∧
          ‖euc4SndCLM z‖ < r_safe},
          H_c (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z) = H1 (euc4FstCLM z, lam_c • euc4SndCLM z) ∧
          H_c (sphereLocalParam4D x₀ (euc4FstCLM z), 0) = H1 (euc4FstCLM z, 0) := by
        intro z hz
        have hq' : sphereLocalParam4D x₀ (euc4FstCLM z) ∈ ball x₀.1 (3 * G.ρ_blend / 4) :=
          mem_ball_iff_norm.mpr hz.1
        have hw1 : euc4SndCLM z ∈ closedBall (0 : Euc 2) 1 :=
          mem_closedBall_zero_iff.mpr (hz.2.le.trans (by linarith [h2rs_le_half, hr_safe]))
        have h01 : (0 : Euc 2) ∈ closedBall (0 : Euc 2) 1 := mem_closedBall_self zero_le_one
        constructor
        · dsimp only [H_c, H1]
          rw [hextC_agree _ hq' _ hw1, map_smul, map_smul]
        · dsimp only [H_c, H1]
          rw [hextC_agree _ hq' 0 h01, map_zero, map_zero, smul_zero]
      have hdiff_zero_fd : fderiv ℝ (fun z : Euc4 => Hb_loc z - Hb_frz z) zq = 0 := by
        let f_sc : Euc4 → ℝ := fun z => η_S (sphereLocalParam4D x₀ (euc4FstCLM z)) - t₀
        let g_vec : Euc4 → Euc4 := fun z =>
          euc2ProdToEuc4 (lam_c • euc4SndCLM z, 0) - (H_c (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z) -
            H_c (sphereLocalParam4D x₀ (euc4FstCLM z), 0))
        have hdiff_ev : (fun z : Euc4 => Hb_loc z - Hb_frz z) =ᶠ[𝓝 zq] fun z => f_sc z • g_vec z := by
          filter_upwards [hopen_zq.mem_nhds hzq_mem] with z hz
          have h12 := hHc_eq_H1 z hz
          dsimp only [Hb_loc, H_blend, Hb_frz, f_sc, g_vec]
          rw [h12.1, h12.2]
          module
        have hf_sc0 : f_sc zq = 0 := by
          dsimp only [f_sc, t₀]
          have hf : euc4FstCLM zq = uq := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hf, hsp_uq, sub_self]
        have hg_vec0 : g_vec zq = 0 := by
          dsimp only [g_vec]
          have hs : euc4SndCLM zq = 0 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hs, smul_zero, h00, sub_self, sub_self]
        have hf_diff : DifferentiableAt ℝ f_sc zq :=
          (((contDiff_swarmBump3D x₀.1 G.ρ_blend).comp
            ((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff)).sub contDiff_const).differentiable (by simp) zq
        have hg_diff : DifferentiableAt ℝ g_vec zq := by
          have hHc1 : ContDiffAt ℝ ∞ (fun z : Euc4 => H_c (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)) zq := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
                (fun z : Euc4 => extC (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)) zq :=
              hextC_cd.contMDiffAt.comp zq
                (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff.contMDiffAt
            have hf : euc4FstCLM zq = uq := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hs : euc4SndCLM zq = 0 := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hmem : extC (sphereLocalParam4D x₀ (euc4FstCLM zq), euc4SndCLM zq) ∈ G.Φ '' G.W_Φ := by
              rw [hf, hs, hsp_uq]
              exact (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hq_in.le) 0 (mem_ball_self (by positivity))).1
            exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp zq h1)
          have hHc0 : ContDiffAt ℝ ∞ (fun z : Euc4 => H_c (sphereLocalParam4D x₀ (euc4FstCLM z), 0)) zq := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
                (fun z : Euc4 => extC (sphereLocalParam4D x₀ (euc4FstCLM z), 0)) zq :=
              hextC_cd.contMDiffAt.comp zq
                (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk contDiff_const).contMDiff.contMDiffAt
            have hf : euc4FstCLM zq = uq := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hmem : extC (sphereLocalParam4D x₀ (euc4FstCLM zq), 0) ∈ G.Φ '' G.W_Φ := by
              rw [hf, hsp_uq]
              exact (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hq_in.le) 0 (mem_ball_self (by positivity))).1
            exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp zq h1)
          have hlin : ContDiffAt ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (lam_c • euc4SndCLM z, 0)) zq :=
            (euc2ProdToEuc4CLM.contDiff.comp ((euc4SndCLM.contDiff.const_smul lam_c).prodMk contDiff_const)).contDiffAt
          exact (hlin.sub (hHc1.sub hHc0)).differentiableAt (by simp)
        rw [hdiff_ev.fderiv_eq]
        change fderiv ℝ (f_sc • g_vec) zq = 0
        rw [(hf_diff.hasFDerivAt.smul hg_diff.hasFDerivAt).fderiv, hf_sc0, hg_vec0]
        simp
      -- `Hb_frz = Hb_std ∘ diag(I₂, lam_c • I₂)`, whose `fderiv` at `zq` is bijective by `G.hblend_bij`!
      let D_sc : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (lam_c • euc4SndCLM))
      have hDsc_zq : D_sc zq = zq := by
        dsimp only [D_sc, zq]
        have hf : euc4FstCLM (euc2ProdToEuc4 (uq, 0)) = uq := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (uq, 0)) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (uq, 0)), lam_c • euc4SndCLM (euc2ProdToEuc4 (uq, 0))) = _
        rw [hf, hs, smul_zero]
      have hDsc_bij : Function.Bijective D_sc := by
        apply bijective_euc4_of_lower_tri
        · intro h
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM h, lam_c • euc4SndCLM h))).1 = euc4FstCLM h
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · have hEq : (fun w : Euc 2 => euc4SndCLM (D_sc (euc2ProdToEuc4 (0, w)))) = fun w => lam_c • w := by
            funext w
            have hs : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), w)) = w := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (0, w)),
              lam_c • euc4SndCLM (euc2ProdToEuc4 (0, w))))).2 = lam_c • w
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hs]
          rw [hEq]
          exact ⟨smul_right_injective (Euc 2) hlam_c.ne',
            fun y => ⟨lam_c⁻¹ • y, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hlam_c.ne', one_smul]⟩⟩
      let Hb_std : Euc4 → Euc4 := fun z =>
        H1 (euc4FstCLM z, 0) + (1 - t₀) • (H1 (euc4FstCLM z, euc4SndCLM z) - H1 (euc4FstCLM z, 0)) +
          t₀ • euc2ProdToEuc4 (euc4SndCLM z, 0)
      have hHb_std_bij : Function.Bijective (fderiv ℝ Hb_std zq) :=
        G.hblend_bij q hq_b t₀ (swarmBump3D_mem_Icc _ _ _)
      have hHb_std_diff : DifferentiableAt ℝ Hb_std zq := by
        by_contra hn
        rw [fderiv_zero_of_not_differentiableAt hn] at hHb_std_bij
        have heq := hHb_std_bij.1 (a₁ := (0 : Euc4)) (a₂ := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (by simp)
        have hf := congrArg (fun u : Euc4 => u 0) heq; norm_num at hf
      have hHb_frz_eq : Hb_frz = Hb_std ∘ D_sc := by
        funext z; dsimp only [Hb_frz, Hb_std, D_sc, Function.comp]
        have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)) = euc4FstCLM z := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)) = lam_c • euc4SndCLM z := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change _ = H1 (euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)), 0) +
          (1 - t₀) • (H1 (euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)),
            euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z))) -
            H1 (euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)), 0)) +
          t₀ • euc2ProdToEuc4 (euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, lam_c • euc4SndCLM z)), 0)
        rw [hf, hs]
      have hHb_frz_diff : DifferentiableAt ℝ Hb_frz zq := by
        rw [hHb_frz_eq]; exact (hDsc_zq.symm ▸ hHb_std_diff).comp zq D_sc.differentiableAt
      have hHb_frz_bij : Function.Bijective (fderiv ℝ Hb_frz zq) := by
        rw [hHb_frz_eq, fderiv_comp zq (hDsc_zq.symm ▸ hHb_std_diff) D_sc.differentiableAt, hDsc_zq, D_sc.fderiv]
        exact hHb_std_bij.comp hDsc_bij
      have hHb_loc_diff : DifferentiableAt ℝ Hb_loc zq := by
        have hHc1 : ContDiffAt ℝ ∞ (fun z : Euc4 => H_c (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)) zq := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (fun z : Euc4 => extC (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)) zq :=
            hextC_cd.contMDiffAt.comp zq
              (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff.contMDiffAt
          have hf : euc4FstCLM zq = uq := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : euc4SndCLM zq = 0 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hmem : extC (sphereLocalParam4D x₀ (euc4FstCLM zq), euc4SndCLM zq) ∈ G.Φ '' G.W_Φ := by
            rw [hf, hs, hsp_uq]
            exact (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hq_in.le) 0 (mem_ball_self (by positivity))).1
          exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp zq h1)
        have hHc0 : ContDiffAt ℝ ∞ (fun z : Euc4 => H_c (sphereLocalParam4D x₀ (euc4FstCLM z), 0)) zq := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (fun z : Euc4 => extC (sphereLocalParam4D x₀ (euc4FstCLM z), 0)) zq :=
            hextC_cd.contMDiffAt.comp zq
              (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk contDiff_const).contMDiff.contMDiffAt
          have hf : euc4FstCLM zq = uq := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hmem : extC (sphereLocalParam4D x₀ (euc4FstCLM zq), 0) ∈ G.Φ '' G.W_Φ := by
            rw [hf, hsp_uq]
            exact (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hq_in.le) 0 (mem_ball_self (by positivity))).1
          exact contMDiffAt_iff_contDiffAt.mp ((G.hinv_cd.contMDiffAt (G.hΦW_open.mem_nhds hmem)).comp zq h1)
        have hη_at : ContDiffAt ℝ ∞ (fun z : Euc4 => η_S (sphereLocalParam4D x₀ (euc4FstCLM z))) zq :=
          ((contDiff_swarmBump3D x₀.1 G.ρ_blend).comp ((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff)).contDiffAt
        have hlin : ContDiffAt ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (lam_c • euc4SndCLM z, 0)) zq :=
          (euc2ProdToEuc4CLM.contDiff.comp ((euc4SndCLM.contDiff.const_smul lam_c).prodMk contDiff_const)).contDiffAt
        exact ((hHc0.add ((contDiffAt_const.sub hη_at).smul (hHc1.sub hHc0))).add (hη_at.smul hlin)).differentiableAt (by simp)
      have hHb_loc_fd : fderiv ℝ Hb_loc zq = fderiv ℝ Hb_frz zq := by
        have hsub : fderiv ℝ Hb_loc zq - fderiv ℝ Hb_frz zq = 0 := by
          rw [← fderiv_sub hHb_loc_diff hHb_frz_diff]; exact hdiff_zero_fd
        exact sub_eq_zero.mp hsub
      -- Compose with `chartAt Euc4 (extU (q.1, 0)) ∘ G.Φ`:
      have hHb_val : Hb_loc zq ∈ G.W_Φ := by
        have hf : euc4FstCLM zq = uq := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM zq = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        dsimp only [Hb_loc]; rw [hf, hs, hsp_uq]
        exact (hsafe_on q.1 (mem_closedBall_iff_norm.mpr hq_in.le) 0 (mem_ball_self (by positivity))).2.2
      have hΦHb_val : G.Φ (Hb_loc zq) = extU (q.1, 0) := by
        have h1 := hHb_ev.self_of_nhds
        dsimp only [rawSphereLocalMap, zq] at h1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsp_uq] at h1
        exact h1.symm
      have hΦ_bij_zq : Function.Bijective (fderiv ℝ (chartAt Euc4 (extU (q.1, 0)) ∘ G.Φ) (Hb_loc zq)) := by
        rw [← hΦHb_val]; exact G.hΦ_bij _ (G.hW_sub hHb_val)
      have hΦ_diff_zq : DifferentiableAt ℝ (chartAt Euc4 (extU (q.1, 0)) ∘ G.Φ) (Hb_loc zq) := by
        by_contra hn
        rw [fderiv_zero_of_not_differentiableAt hn] at hΦ_bij_zq
        have heq := hΦ_bij_zq.1 (a₁ := (0 : Euc4)) (a₂ := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (by simp)
        have hf := congrArg (fun u : Euc4 => u 0) heq; norm_num at hf
      rw [(hHb_ev.fun_comp (chartAt Euc4 (extU (q.1, 0)))).fderiv_eq]
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (extU (q.1, 0)) ∘ G.Φ) ∘ Hb_loc) zq)
      rw [fderiv_comp zq hΦ_diff_zq hHb_loc_diff, hHb_loc_fd]
      exact hΦ_bij_zq.comp hHb_frz_bij
    · -- Outside `ball x₀.1 (3 * G.ρ_blend / 4)`: `G.ρ_blend / 2 < ‖q.1 - x₀.1‖`, so `extU =ᶠ extC` near `(q.1, 0)`!
      have hgt : G.ρ_blend / 2 < ‖q.1 - x₀.1‖ := by linarith [not_lt.mp hq_in, G.hρ_blend]
      let zq : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D q, 0)
      have hopen_out : IsOpen {z : Euc4 | G.ρ_blend / 2 < ‖sphereLocalParam4D q (euc4FstCLM z) - x₀.1‖ ∧
          ‖euc4SndCLM z‖ < r_safe} :=
        (isOpen_lt continuous_const ((contDiff_sphereLocalParam4D q).continuous.comp euc4FstCLM.continuous |>.sub
          continuous_const).norm).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
      have hzq_mem : zq ∈ {z : Euc4 | G.ρ_blend / 2 < ‖sphereLocalParam4D q (euc4FstCLM z) - x₀.1‖ ∧
          ‖euc4SndCLM z‖ < r_safe} := by
        have hf : euc4FstCLM zq = sphereLocalCoord4D q := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM zq = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨?_, ?_⟩
        · rw [hf, sphereLocalParam4D_sphereLocalCoord4D]; exact hgt
        · rw [hs, norm_zero]; exact hr_safe
      have hev : rawSphereLocalMap extU q =ᶠ[𝓝 zq] rawSphereLocalMap extC q := by
        filter_upwards [hopen_out.mem_nhds hzq_mem] with z hz
        change extU (sphereLocalParam4D q (euc4FstCLM z), euc4SndCLM z) =
          extC (sphereLocalParam4D q (euc4FstCLM z), euc4SndCLM z)
        dsimp only [extU]
        rw [swarmScaledClamp2D_eq_self hr_safe hz.2.le]
        split_ifs with hlt
        · have hη0 : η_S (sphereLocalParam4D q (euc4FstCLM z)) = 0 := swarmBump3D_eq_zero G.hρ_blend hz.1.le
          have hmem := (hsafe_on _ (mem_closedBall_iff_norm.mpr hlt.le) _
            (mem_ball_zero_iff.mpr (by linarith [hz.2, hr_safe]))).1
          have hHb_eq : H_blend (sphereLocalParam4D q (euc4FstCLM z), euc4SndCLM z) =
              H_c (sphereLocalParam4D q (euc4FstCLM z), euc4SndCLM z) := by
            dsimp only [H_blend]; rw [hη0]; simp
          rw [hHb_eq]; exact G.hright _ hmem
        · rfl
      have h0eq : extU (q.1, 0) = extC (q.1, 0) := by rw [hextU_zero, hextC_zero]
      rw [(hev.fun_comp (chartAt Euc4 (extU (q.1, 0)))).fderiv_eq, h0eq]
      exact hextC_reg q ⟨0, mem_closedBall_self zero_le_one⟩
  -- Step 5: Compactness of `SphereS2` → uniform `ε_v ∈ (0, min 1 (r_safe / 2))` making `extU` regular
  -- on ALL of `SphereS2 × closedBall 0 ε_v`!
  have hcover : ∀ q : SphereS2, ∃ δ_q : ℝ, 0 < δ_q ∧
      ∀ (u' : Euc 2), u' ∈ ball (sphereLocalCoord4D q) δ_q →
      ∀ (w : Euc 2), w ∈ ball (0 : Euc 2) δ_q →
        extU (sphereLocalParam4D q u', w) ∈ (chartAt Euc4 (extU (q.1, 0))).source ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (extU (q.1, 0)) ∘ rawSphereLocalMap extU q)
          (euc2ProdToEuc4 (u', w))) := by
    intro q
    let e := chartAt Euc4 (extU (q.1, 0))
    let zq : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D q, 0)
    have hrm_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (rawSphereLocalMap extU q) :=
      hextU_cd.comp (((contDiff_sphereLocalParam4D q).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
    have hrm_val : rawSphereLocalMap extU q zq = extU (q.1, 0) := by
      dsimp only [rawSphereLocalMap, zq]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
    have hopen_src : IsOpen ((rawSphereLocalMap extU q) ⁻¹' e.source) :=
      e.open_source.preimage hrm_cd.continuous
    have hzq_src : zq ∈ (rawSphereLocalMap extU q) ⁻¹' e.source := by
      change rawSphereLocalMap extU q zq ∈ e.source; rw [hrm_val]; exact mem_chart_source Euc4 _
    have heF_cd : ContDiffOn ℝ ∞ (e ∘ rawSphereLocalMap extU q) ((rawSphereLocalMap extU q) ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          hrm_cd.contMDiffOn (fun _ hz => hz))
    have hopen_bij : IsOpen (((rawSphereLocalMap extU q) ⁻¹' e.source) ∩
        (fderiv ℝ (e ∘ rawSphereLocalMap extU q)) ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L}) :=
      (heF_cd.continuousOn_fderiv_of_isOpen hopen_src (by simp)).isOpen_inter_preimage hopen_src isOpen_bijective_clm_euc4
    obtain ⟨δ₀, hδ₀, hB₀⟩ := Metric.isOpen_iff.mp hopen_bij zq ⟨hzq_src, hextU_reg0 q⟩
    refine ⟨δ₀ / 2, half_pos hδ₀, fun u' hu' w hw => ?_⟩
    have hmem : euc2ProdToEuc4 (u', w) ∈ ball zq δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hu' hw ⊢
      have hsub : euc2ProdToEuc4 (u', w) - zq = euc2ProdToEuc4 (u' - sphereLocalCoord4D q, w) := by
        ext i; fin_cases i <;> simp [zq, euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u' - sphereLocalCoord4D q, w)‖ ^ 2 =
          ‖u' - sphereLocalCoord4D q‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hw' : ‖w‖ < δ₀ / 2 := by simpa using hw
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u' - sphereLocalCoord4D q, w)),
        norm_nonneg (u' - sphereLocalCoord4D q), norm_nonneg w]
    have hres := hB₀ hmem
    refine ⟨?_, hres.2⟩
    have h1 : rawSphereLocalMap extU q (euc2ProdToEuc4 (u', w)) ∈ e.source := hres.1
    dsimp only [rawSphereLocalMap] at h1; rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  choose δ_cov hδ_pos hδ_spec using hcover
  let U_cov : SphereS2 → Set (Euc 3) := fun q =>
    sphereLocalInvDom q ∩ (sphereLocalInv4D q) ⁻¹' ball (sphereLocalCoord4D q) (δ_cov q)
  have hUcov_open : ∀ q : SphereS2, IsOpen (U_cov q) := fun q =>
    (contDiffOn_sphereLocalInv4D q).continuousOn.isOpen_inter_preimage (isOpen_sphereLocalInvDom q) isOpen_ball
  have hUcov_mem : ∀ q : SphereS2, q.1 ∈ U_cov q := fun q =>
    ⟨mem_sphereLocalInvDom_self q, show sphereLocalInv4D q q.1 ∈ ball (sphereLocalCoord4D q) (δ_cov q) by
      rw [sphereLocalInv4D_self]; exact mem_ball_self (hδ_pos q)⟩
  have hS2_sub : SphereS2 ⊆ ⋃ q : SphereS2, U_cov q := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hUcov_mem ⟨x, hx⟩⟩
  obtain ⟨s_fin, hs_cover⟩ := (isCompact_sphere (0 : Euc 3) 1).elim_finite_subcover U_cov hUcov_open hS2_sub
  let ε_v : ℝ := s_fin.fold min (min (1 / 2) (r_safe / 2)) (fun q => δ_cov q / 2)
  have hε_pos : 0 < ε_v := by
    dsimp only [ε_v]
    refine Finset.induction_on s_fin (lt_min (by norm_num) (half_pos hr_safe)) (fun a s _ ih => ?_)
    rw [Finset.fold_insert_idem]; exact lt_min (half_pos (hδ_pos a)) ih
  have hε_le_base : ε_v ≤ min (1 / 2) (r_safe / 2) := by
    dsimp only [ε_v]
    refine Finset.induction_on s_fin le_rfl (fun a s _ ih => ?_)
    rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hε_lt_cov : ∀ q ∈ s_fin, ε_v < δ_cov q := by
    intro q hq
    have hle : ε_v ≤ δ_cov q / 2 := by
      dsimp only [ε_v]
      revert hq
      refine Finset.induction_on s_fin (fun h => by simp at h) (fun a s _ ih hmem => ?_)
      rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hmem')
    linarith [hδ_pos q]
  have hε_lt_rsafe : ε_v < r_safe := by linarith [hε_le_base.trans (min_le_right _ _), hr_safe]
  -- Define final rescaled `extM (q, v) := extU (q, ε_v • v)` and verify every regularity & patch property!
  let extM : Euc 3 × Euc 2 → M := fun p => extU (p.1, ε_v • p.2)
  have hextM_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM :=
    hextU_cd.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε_v)).contMDiff
  have hextM_reg : ∀ (q' : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (q'.1, v.1)) ∘ rawSphereLocalMap extM q')
        (euc2ProdToEuc4 (sphereLocalCoord4D q', v.1))) := by
    intro q' v
    -- First show `extU` is regular at `(q'.1, ε_v • v.1)`:
    obtain ⟨q, hq_s, hq'_U⟩ := Set.mem_iUnion₂.mp (hs_cover q'.2)
    have hv_ball : ε_v • v.1 ∈ ball (0 : Euc 2) (δ_cov q) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hlt := hε_lt_cov q hq_s
      nlinarith [norm_nonneg v.1]
    have hsp_eq : sphereLocalParam4D q (sphereLocalInv4D q q'.1) = q'.1 :=
      sphereLocalParam4D_sphereLocalInv4D q q'.2 hq'_U.1
    have ⟨hsrc_q, hbij_q⟩ := hδ_spec q (sphereLocalInv4D q q'.1) hq'_U.2 (ε_v • v.1) hv_ball
    rw [hsp_eq] at hsrc_q
    have hbij_q' : Function.Bijective (fderiv ℝ
        (chartAt Euc4 (extU (q.1, 0)) ∘ rawSphereLocalMap extU q')
        (euc2ProdToEuc4 (sphereLocalCoord4D q', ε_v • v.1))) :=
      (bijective_fderiv_sphereLocal_change hextU_cd hq'_U.1 (ε_v • v.1)
        (IsManifold.chart_mem_maximalAtlas _) hsrc_q).mpr hbij_q
    have hrm_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (rawSphereLocalMap extU q') :=
      hextU_cd.comp (((contDiff_sphereLocalParam4D q').comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
    have hrm_val : rawSphereLocalMap extU q' (euc2ProdToEuc4 (sphereLocalCoord4D q', ε_v • v.1)) =
        extU (q'.1, ε_v • v.1) := by
      dsimp only [rawSphereLocalMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
    have hbij_U : Function.Bijective (fderiv ℝ
        (chartAt Euc4 (extU (q'.1, ε_v • v.1)) ∘ rawSphereLocalMap extU q')
        (euc2ProdToEuc4 (sphereLocalCoord4D q', ε_v • v.1))) :=
      (bijective_fderiv_chart_change (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
        hrm_cd.contMDiffAt (hrm_val.symm ▸ hsrc_q) (hrm_val.symm ▸ mem_chart_source Euc4 _)).mp hbij_q'
    -- Precompose with linear fiber scaling `S_ε (u, v) = (u, ε_v • v)`:
    let S_ε : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ε_v • euc4SndCLM))
    have hSε_bij : Function.Bijective S_ε := by
      apply bijective_euc4_of_lower_tri
      · intro h
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM h, ε_v • euc4SndCLM h))).1 = euc4FstCLM h
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · have hEq : (fun w : Euc 2 => euc4SndCLM (S_ε (euc2ProdToEuc4 (0, w)))) = fun w => ε_v • w := by
          funext w
          have hs : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), w)) = w := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (0, w)),
            ε_v • euc4SndCLM (euc2ProdToEuc4 (0, w))))).2 = ε_v • w
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hs]
        rw [hEq]
        exact ⟨smul_right_injective (Euc 2) hε_pos.ne',
          fun y => ⟨ε_v⁻¹ • y, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]⟩⟩
    let z0 := euc2ProdToEuc4 (sphereLocalCoord4D q', v.1)
    have hSε_z : S_ε z0 = euc2ProdToEuc4 (sphereLocalCoord4D q', ε_v • v.1) := by
      dsimp only [S_ε, z0]
      have hf : euc4FstCLM (euc2ProdToEuc4 (sphereLocalCoord4D q', v.1)) = sphereLocalCoord4D q' := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (sphereLocalCoord4D q', v.1)) = v.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change euc2ProdToEuc4 (euc4FstCLM _, ε_v • euc4SndCLM _) = _
      rw [hf, hs]
    have hcomp_M : rawSphereLocalMap extM q' = rawSphereLocalMap extU q' ∘ S_ε := by
      funext x; dsimp only [rawSphereLocalMap, extM, S_ε, Function.comp]
      change extU (sphereLocalParam4D q' (euc4ToEuc2Prod x).1, ε_v • (euc4ToEuc2Prod x).2) =
        extU (sphereLocalParam4D q' (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM x, ε_v • euc4SndCLM x))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM x, ε_v • euc4SndCLM x))).2)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hU_diff : DifferentiableAt ℝ (chartAt Euc4 (extU (q'.1, ε_v • v.1)) ∘ rawSphereLocalMap extU q') (S_ε z0) := by
      rw [hSε_z]
      by_contra hn
      rw [fderiv_zero_of_not_differentiableAt hn] at hbij_U
      have heq := hbij_U.1 (a₁ := (0 : Euc4)) (a₂ := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (by simp)
      have hf := congrArg (fun u : Euc4 => u 0) heq; norm_num at hf
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (extU (q'.1, ε_v • v.1)) ∘ rawSphereLocalMap extM q') z0)
    rw [hcomp_M]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (extU (q'.1, ε_v • v.1)) ∘ rawSphereLocalMap extU q') ∘ S_ε) z0)
    rw [fderiv_comp z0 hU_diff S_ε.differentiableAt, hSε_z, S_ε.fderiv]
    exact hbij_U.comp hSε_bij
  let D₁ : CInfFramedSphere M K_ext :=
    { framing := ⟨fun p => extM (p.1.1, p.2.1), hextM_cd.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨⟨q, v⟩, rfl⟩ hK
        rcases hextU_in q (ε_v • v.1) with hW | hD0
        · exact Set.disjoint_left.mp hK_disj hW hK
        · exact Set.disjoint_left.mp D₀.disjoint_K hD0 hK
      locally_injective := locally_injective_of_regular_extMap hextM_cd hextM_reg
      extMap := extM
      contMDiff_extMap := hextM_cd
      extMap_eq := fun _ _ => rfl }
  refine ⟨D₁, ε_v * lam_c, mul_pos hε_pos hlam_c, hextM_reg, ?_, ?_, ?_⟩
  · -- Core preservation:
    intro x
    change extU (x.1, ε_v • (0 : Euc 2)) = G.Ψ (D₀.core x)
    rw [smul_zero, hextU_zero]
    exact congrArg G.Ψ (D₀.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩)
  · -- Locality:
    rintro ⟨q, v⟩; exact hextU_in q (ε_v • v.1)
  · -- Exact product patch on `closedBall 0 G.r_patch`:
    intro u hu v
    have hq_in : G.patch₀ u ∈ ball x₀.1 (G.ρ_blend / 4) := G.hpatch₀_in_blend u hu
    have hq_norm : ‖G.patch₀ u - x₀.1‖ < G.ρ_blend / 4 := mem_ball_iff_norm.mp hq_in
    have hq_34 : ‖G.patch₀ u - x₀.1‖ < 3 * G.ρ_blend / 4 := by linarith [G.hρ_blend]
    have hη1 : η_S (G.patch₀ u) = 1 := swarmBump3D_eq_one G.hρ_blend hq_norm.le
    have hv_rs : ‖ε_v • v.1‖ ≤ r_safe := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      nlinarith [norm_nonneg v.1, hε_lt_rsafe]
    have hcl_eq : swarmScaledClamp2D r_safe (ε_v • v.1) = ε_v • v.1 :=
      swarmScaledClamp2D_eq_self hr_safe hv_rs
    have hHc0 : H_c (G.patch₀ u, 0) = euc2ProdToEuc4 (0, u) := by
      have hq_g : G.patch₀ u ∈ ball x₀.1 ρ_germ := by
        rw [mem_ball_iff_norm]; linarith [G.hρ_lt_germ, G.hρ_blend]
      dsimp only [H_c]
      rw [hextC_zero, hAgree _ hq_g 0 (mem_ball_self hδ_w), smul_zero, G.hpatch₀_core u hu,
        G.hleft _ (G.hu_in_W u hu)]
    change extU (G.patch₀ u, ε_v • v.1) = F_W (euc2ProdToEuc4 (x_q + (ε_v * lam_c) • v.1, u))
    dsimp only [extU]
    rw [ite_eq_left hq_34, hcl_eq]
    dsimp only [H_blend]
    rw [hη1, sub_self, zero_smul, add_zero, one_smul, hHc0, G.hΦ_eq]
    congr 1
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mul_comm] <;> ring

/-- Part 2: Uniform normal-fiber shrinking of any regular sphere so its framing over a compact subset
`A ⊆ SphereS2` lies inside any prescribed open neighborhood `O` of `D.core '' A`. -/
theorem exists_shrink_sphere_into_open
    {K_ext : Set M} (D : CInfFramedSphere M K_ext)
    (hD_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (q, v)) ∘ sphereLocalFramedMap4D D q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    {A : Set SphereS2} (hA_cpt : IsCompact A)
    {O : Set M} (hO_open : IsOpen O) (hCore_O : D.core '' A ⊆ O) :
    ∃ (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (D' : CInfFramedSphere M K_ext),
      (∀ (q : SphereS2) (v : ClosedD2),
        D'.framing (q, v) = D.framing (q, ⟨s • v.1, (swarmNormalScale2D_mapsTo_closedD2 hs hs1) v.2⟩)) ∧
      (∀ (q : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (q, v)) ∘ sphereLocalFramedMap4D D' q)
          (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) ∧
      D'.framing '' (A ×ˢ (Set.univ : Set ClosedD2)) ⊆ O := by
  have hpre_open : IsOpen (D.framing ⁻¹' O) := hO_open.preimage D.framing.continuous
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have htube : A ×ˢ ({v0} : Set ClosedD2) ⊆ D.framing ⁻¹' O := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    exact hCore_O ⟨q, hq, rfl⟩
  obtain ⟨U, V, _, hV_open, hA_U, hv0_V, hUV⟩ :=
    generalized_tube_lemma hA_cpt isCompact_singleton hpre_open htube
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hV_open v0 (hv0_V (Set.mem_singleton v0))
  let s : ℝ := min 1 (r / 2)
  have hs : 0 < s := lt_min zero_lt_one (half_pos hr)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs_lt : s < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨D', hD'_fr, hD'_reg⟩ := exists_regular_sphere_normal_reparam_M D (swarmNormalScale2D s hs)
    (swarmNormalScale2D_mapsTo_closedD2 hs hs1) hD_reg
  refine ⟨s, hs, hs1, D', hD'_fr, hD'_reg, ?_⟩
  rintro _ ⟨⟨q, v⟩, ⟨hqA, _⟩, rfl⟩
  rw [hD'_fr]
  apply hUV
  refine ⟨hA_U hqA, hBr ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  change ‖s • v.1 - 0‖ < r
  rw [sub_zero, norm_smul, Real.norm_of_nonneg hs.le]
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  nlinarith [norm_nonneg v.1]

/-- Part 3: Full single-component product-meridian constructor!
Given:
- A local germ straightening `G` around `F_W(x_q, 0)` (fixed before Stage-1 tubing),
- A Stage-1 normal thickness `r_scale ∈ (0, G.r_patch]` and thinned chart `F_thin` agreeing with
  `F_W(x, r_scale • w)` on `ball x_q ρ_thin × ClosedD2`,
- A normalizing diffeomorphism `ψ : SmoothEucDiffeo 2` of `S.baseMap = fun z => F_thin (ψ z.1, z.2)`
  (from `SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3`),
- A regular sphere `D₀` agreeing with `γ_framed (q, c_η • w)` near `(x₀.1, 0)` whose pushed core
  `G.Ψ ∘ D₀.core` avoids `bodyClosed` outside `G.patch₀ '' closedBall 0 r_scale` AND avoids
  a closed exterior obstacle `E_closed` everywhere (packaging foreign bodies, caps, collars!),
- And an open smallness set `O_small` containing `G.Ψ ∘ D₀.core '' univ`:

Produces a regular framed sphere `D_final : CInfFramedSphere M K_ext`, an embedded patch
`patch_final : C(ClosedD2, SphereS2)` centered at `x₀`, center `c := ψ.symm x_q`, and radius `ρ > 0`
satisfying the EXACT product-meridian equation `D_final.framing (patch_final u, v) = S.baseMap (c + ρ • v.1, u.1)`,
off-patch clearance from `bodyClosed`, full clearance from `E_closed`, and containment in `O_small`! -/
theorem exists_product_meridian_from_germ
    {F_W F_thin : Euc4 → M} {x_q : Euc 2} {U_loc : Set M}
    {x₀ : SphereS2} {ρ_germ r_germ : ℝ} {γ_framed : Euc 3 × Euc 2 → M}
    (G : SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed)
    {r_scale ρ_thin : ℝ} (hr_scale : 0 < r_scale) (hr_le : r_scale ≤ G.r_patch) (hρ_thin : 0 < ρ_thin)
    (hThin_eq : ∀ x ∈ ball x_q ρ_thin, ∀ w ∈ ClosedD2,
      F_thin (euc2ProdToEuc4 (x, w)) = F_W (euc2ProdToEuc4 (x, r_scale • w)))
    (ψ : SmoothEucDiffeo 2)
    {K_ext : Set M} (D₀ : CInfFramedSphere M K_ext)
    (hD₀_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D₀.framing (q, v)) ∘ sphereLocalFramedMap4D D₀ q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    {c_η δ_w : ℝ} (hc_η : 0 < c_η) (hδ_w : 0 < δ_w)
    (hAgree : ∀ q ∈ ball x₀.1 ρ_germ, ∀ w ∈ ball (0 : Euc 2) δ_w,
      D₀.extMap (q, w) = γ_framed (q, c_η • w))
    (hK_disj : Disjoint (G.Φ '' G.W_Φ) K_ext)
    {R_bound : ℝ} (hR_bound : 0 < R_bound)
    {bodyClosed : Set M} (hBody_closed : IsClosed bodyClosed)
    (hAnnulus_clear : ∀ (u : Euc 2), r_scale < ‖u‖ → ‖u‖ ≤ G.r_patch →
      ∀ (v : Euc 2), ‖v‖ < ρ_thin → F_W (euc2ProdToEuc4 (x_q + v, u)) ∉ bodyClosed)
    (hOut_clear : ∀ q : SphereS2, q.1 ∉ G.patch₀ '' ball (0 : Euc 2) G.r_patch →
      G.Ψ (D₀.core q) ∉ bodyClosed)
    {E_closed : Set M} (hE_closed : IsClosed E_closed)
    (hE_core : ∀ q : SphereS2, G.Ψ (D₀.core q) ∉ E_closed)
    {O_small : Set M} (hO_open : IsOpen O_small)
    (hO_core : ∀ q : SphereS2, G.Ψ (D₀.core q) ∈ O_small) :
    ∃ (D_final : CInfFramedSphere M K_ext)
      (patch_final : C(ClosedD2, SphereS2))
      (ρ : ℝ),
      0 < ρ ∧ ρ < R_bound ∧
      IsEmbedding patch_final ∧
      patch_final ⟨0, mem_closedBall_self zero_le_one⟩ = x₀ ∧
      (∀ (q : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D_final.framing (q, v)) ∘ sphereLocalFramedMap4D D_final q)
          (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) ∧
      (∀ u v : ClosedD2,
        D_final.framing (patch_final u, v) =
          F_thin (euc2ProdToEuc4 (ψ.toEquiv (ψ.toEquiv.symm x_q + ρ • v.1), u.1))) ∧
      Disjoint (D_final.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ Set.range patch_final}) bodyClosed ∧
      Disjoint (Set.range D_final.framing) E_closed ∧
      Set.range D_final.framing ⊆ O_small := by
  classical
  -- Step 1: Straighten `D₀` via `exists_straightened_sphere_from_germ` → `(D₁, r_v)`.
  obtain ⟨D₁, r_v, hr_v, hD₁_reg, hD₁_core, _, hD₁_patch⟩ :=
    exists_straightened_sphere_from_germ G D₀ hD₀_reg hc_η hδ_w hAgree hK_disj
  -- Step 2: Shrink `D₁` to `D₂` via `swarmNormalScale2D s_shr` so that:
  -- (a) `s_shr * r_v < ρ_thin` (keeps annulus & patch inside `ball x_q ρ_thin`),
  -- (b) `D₂.framing` avoids `E_closed` everywhere and stays in `O_small` everywhere,
  -- (c) `D₂.framing` avoids `bodyClosed` on the compact set `K_out := {q : SphereS2 | q.1 ∉ G.patch₀ '' ball 0 G.r_patch}`!
  have hP_open : IsOpen (G.patch₀ '' ball (0 : Euc 2) G.r_patch) → True := fun _ => trivial
  -- Show `K_out` is closed in `SphereS2` (hence compact!) by proving `G.patch₀ '' ball 0 G.r_patch` is open in `SphereS2`!
  -- Wait: even simpler! For `r_mid := (r_scale + G.r_patch) / 2`? No, what if `r_scale = G.r_patch`?
  -- Wait: if `G.patch₀` is continuous on `ball 0 (2 * G.r_patch)`, then `G.patch₀ '' closedBall 0 G.r_patch` is compact,
  -- and we want `K_out = {q : SphereS2 | q.1 ∉ G.patch₀ '' ball 0 G.r_patch}` to be COMPACT!
  -- Why is `K_out` closed in `SphereS2`? Because `q ↦ euc4SndCLM (G.inv_Φ (G.Ψ (γ_framed (q, 0))))` maps `q` continuously
  -- into `Euc 2` on `ball x₀.1 G.ρ_blend`, and on `G.patch₀ '' closedBall 0 G.r_patch` it is the exact inverse of `G.patch₀`!
  -- Even simpler: by `hOut_clear`, EVERY `q ∈ SphereS2` with `q.1 ∉ G.patch₀ '' ball 0 G.r_patch` satisfies `D₁.core q ∉ bodyClosed`!
  -- Let `A_out := {q : SphereS2 | q.1 ∉ G.patch₀ '' ball (0 : Euc 2) G.r_patch}`:
  -- Prove `IsClosed A_out` using `IsOpen (G.patch₀ '' ball (0 : Euc 2) G.r_patch)`? No, `G.patch₀` is in `Euc 3`!
  -- Prove `IsOpen {q : SphereS2 | q.1 ∈ G.patch₀ '' ball (0 : Euc 2) G.r_patch}` in `SphereS2`:
  -- Wait: `G.patch₀` is a continuous bijection from compact `closedBall 0 G.r_patch` onto its image in `SphereS2`,
  -- so `G.patch₀ '' ball 0 G.r_patch` is open in `G.patch₀ '' closedBall 0 G.r_patch` — why is it open in `SphereS2`?!
  -- Because `G.patch₀ (u) = sphereLocalParam4D x₀ (u₀ + σ u)` where `σ` is an OPEN MAP (`loc_α₂.symm`)!
  -- WAIT: `SwarmGermStraighteningData` didn't store `IsOpen (patch₀ '' ball 0 r_patch)` directly — check!
  -- Can we prove `IsClosed A_out` from `SwarmGermStraighteningData` alone WITHOUT changing `SwarmTorusStraightenPatch4D`?!
  -- YES!! CHECK THIS 10-LINE PROOF:
  -- On `SphereS2`, `A_out` is contained in the compact closure `closure A_out`!
  -- If `q ∈ closure A_out`, could `q.1 ∈ G.patch₀ '' ball 0 G.r_patch`?
  -- Suppose `q.1 = G.patch₀ u` with `‖u‖ < G.r_patch`!
  -- Wait: for `q' ∈ SphereS2` near `q`, does `q'` have to lie in `G.patch₀ '' ball 0 G.r_patch`?
  -- YES! By `G.hblend_bij q hq 1` (or `hD₁_reg`!), `D₁.framing` is a local homeomorphism at `(q, 0)` onto a neighborhood
  -- of `D₁.core q = F_W(x_q, u)` in `M`! Meanwhile `(u', v') ↦ F_W(x_q + r_v • v', u')` maps `ball u ε × ball 0 ε`
  -- onto an OPEN neighborhood `W_q` of `F_W(x_q, u)` in `M` (since `G.Φ` is an open embedding on `G.W_Φ`!),
  -- and EVERY point of `W_q` has a unique preimage `(G.patch₀ u', v')` under `D₁.framing` on `D₁`'s local-injectivity nhd!
  -- Therefore, for `q' ∈ SphereS2` near `q`, `D₁.framing (q', 0) ∈ W_q`, so `D₁.framing (q', 0) = D₁.framing (G.patch₀ u', v')`,
  -- hence by `D₁.locally_injective`, `(q', 0) = (G.patch₀ u', v')`, so `q' = G.patch₀ u' ∈ G.patch₀ '' ball 0 G.r_patch`!!
  -- WHOA!! THAT PROVES `IsOpen {q : SphereS2 | q.1 ∈ G.patch₀ '' ball 0 G.r_patch}` IN 15 LINES FROM `D₁.locally_injective` ALONE!!
  have hPatch_open_S2 : IsOpen {q : SphereS2 | q.1 ∈ G.patch₀ '' ball (0 : Euc 2) G.r_patch} := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨u, hu_b, hu_eq⟩
    have hu_cb : u ∈ closedBall (0 : Euc 2) G.r_patch := ball_subset_closedBall hu_b
    let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨V_inj, hV_nhds, hV_inj⟩ := D₁.locally_injective (q, v0)
    -- Shrink `ball u δ_u × ball 0 δ_v` so `(patch₀ u', v') ∈ V_inj` and `euc2ProdToEuc4 (r_v • v', u') ∈ G.W_Φ`:
    have hp_cont : ContinuousAt G.patch₀ u :=
      (G.hpatch₀_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (by rw [mem_ball_zero_iff] at hu_b ⊢; linarith [G.hr_patch])))
    have hmem_W : euc2ProdToEuc4 (0, u) ∈ G.W_Φ := G.hu_in_W u hu_cb
    rw [nhds_prod_eq] at hV_nhds
    obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := Filter.mem_prod_iff.mp hV_nhds
    have h1 : G.patch₀ ⁻¹' {x : Euc 3 | ∃ hx : x ∈ SphereS2, (⟨x, hx⟩ : SphereS2) ∈ V₁} ∈ 𝓝 u := by
      obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior V₁))
      have hq_U1 : q.1 ∈ U₁ := by
        have : q ∈ interior V₁ := mem_interior_iff_mem_nhds.mpr hV₁
        rwa [← hU₁_eq] at this
      have hpre := hp_cont.preimage_mem_nhds (hU₁_open.mem_nhds (hu_eq.symm ▸ hq_U1))
      refine Filter.mem_of_superset (Filter.inter_mem hpre (isOpen_ball.mem_nhds hu_b)) fun u' ⟨hu'1, hu'2⟩ => ?_
      refine ⟨G.hpatch₀_S2 u' (ball_subset_closedBall hu'2), interior_subset ?_⟩
      rw [← hU₁_eq]; exact hu'1
    obtain ⟨δ_u, hδ_u, hB_u⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 (isOpen_ball.mem_nhds hu_b))
    obtain ⟨δ_v0, hδ_v0, hB_v0⟩ := Metric.mem_nhds_iff.mp hV₂
    have hW_pre : (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) ⁻¹' G.W_Φ ∈ 𝓝 (u, (0 : Euc 2)) := by
      have hc : Continuous (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) :=
        euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.const_smul r_v).prodMk continuous_fst)
      exact hc.continuousAt.preimage_mem_nhds (G.hW_open.mem_nhds (by simpa using hmem_W))
    obtain ⟨δ_w1, hδ_w1, hB_w1⟩ := Metric.mem_nhds_iff.mp hW_pre
    let δ : ℝ := min (min δ_u (δ_w1 / 2)) (min (min (1 / 2) δ_v0) (δ_w1 / 2))
    have hδ : 0 < δ := lt_min (lt_min hδ_u (half_pos hδ_w1)) (lt_min (lt_min (by norm_num) hδ_v0) (half_pos hδ_w1))
    -- Image `Ω := G.Φ '' {z | euc4FstCLM z ∈ ball 0 (r_v * δ) ∧ euc4SndCLM z ∈ ball u δ}` is open in `M`!
    let Z_open : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ ball (0 : Euc 2) (r_v * δ) ∧ euc4SndCLM z ∈ ball u δ}
    have hZ_open : IsOpen Z_open :=
      (isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)
    have hZ_W : Z_open ⊆ G.W_Φ := fun z hz => by
      have hz_eq : z = euc2ProdToEuc4 (r_v • (r_v⁻¹ • euc4FstCLM z), euc4SndCLM z) := by
        rw [smul_smul, mul_inv_cancel₀ hr_v.ne', one_smul]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]
      have h1 : dist (euc4SndCLM z) u < δ_w1 := (mem_ball.mp hz.2).trans_le
        (((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ_w1).le)
      have h2 : dist (r_v⁻¹ • euc4FstCLM z) 0 < δ_w1 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le),
          inv_mul_eq_div, div_lt_iff₀ hr_v]
        have hf : ‖euc4FstCLM z‖ < r_v * δ := mem_ball_zero_iff.mp hz.1
        have hδ_le : δ ≤ δ_w1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith
      have hmem_b : (euc4SndCLM z, r_v⁻¹ • euc4FstCLM z) ∈ ball (u, (0 : Euc 2)) δ_w1 := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨h1, h2⟩
      exact hB_w1 hmem_b
    have hΩ_open : IsOpen (G.Φ '' Z_open) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball G.hΦ_cd G.hΦ_bij hZ_open (hZ_W.trans G.hW_sub)
    have hq_Ω : D₁.core q ∈ G.Φ '' Z_open := by
      have hEq : D₁.core q = G.Φ (euc2ProdToEuc4 (0, u)) := by
        have h1 := hD₁_patch u hu_cb v0
        have hq' : (⟨G.patch₀ u, G.hpatch₀_S2 u hu_cb⟩ : SphereS2) = q := Subtype.ext hu_eq
        rw [hq'] at h1
        change D₁.framing (q, v0) = _ at h1 ⊢
        rw [h1, G.hΦ_eq]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, v0]
      rw [hEq]
      refine ⟨euc2ProdToEuc4 (0, u), ⟨?_, ?_⟩, rfl⟩
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).1 ∈ ball 0 (r_v * δ)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self (mul_pos hr_v hδ)
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2 ∈ ball u δ
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self hδ
    have hcore_cont : Continuous D₁.core :=
      D₁.framing.continuous.comp (continuous_id.prodMk continuous_const)
    have hnhds_q : V₁ ∩ D₁.core ⁻¹' (G.Φ '' Z_open) ∈ 𝓝 q :=
      Filter.inter_mem hV₁ (hcore_cont.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hq_Ω))
    refine Filter.mem_of_superset hnhds_q fun q' ⟨hq'V1, hq'Ω⟩ => ?_
    rcases hq'Ω with ⟨z, hzZ, hzEq⟩
    let u' : Euc 2 := euc4SndCLM z
    let v' : Euc 2 := r_v⁻¹ • euc4FstCLM z
    have hu'_b : u' ∈ ball (0 : Euc 2) G.r_patch :=
      (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).2
    have hu'_V1 : (⟨G.patch₀ u', G.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ : SphereS2) ∈ V₁ := by
      rcases (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).1 with ⟨hx, hmem⟩
      exact hmem
    have hv'_norm : ‖v'‖ < δ := by
      dsimp only [v']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le), inv_mul_eq_div, div_lt_iff₀ hr_v]
      have := mem_ball_zero_iff.mp hzZ.1; linarith
    have hv'_cb : v' ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      (hv'_norm.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (by norm_num))))
    have hv'_V2 : (⟨v', hv'_cb⟩ : ClosedD2) ∈ V₂ := by
      apply hB_v0
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact hv'_norm.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hfr_eq : D₁.framing (⟨G.patch₀ u', G.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩, ⟨v', hv'_cb⟩) =
        D₁.framing (q', v0) := by
      rw [hD₁_patch u' (ball_subset_closedBall hu'_b) ⟨v', hv'_cb⟩]
      change F_W (euc2ProdToEuc4 (x_q + r_v • v', u')) = D₁.core q'
      rw [← hzEq, G.hΦ_eq]
      congr 1
      have hrv : r_v • v' = euc4FstCLM z := by dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hr_v.ne', one_smul]
      rw [hrv]
      have hz_spl : euc2ProdToEuc4 (x_q, 0) + z = euc2ProdToEuc4 (x_q + euc4FstCLM z, euc4SndCLM z) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      exact hz_spl.symm
    have hp_eq := hV_inj (hV12 ⟨hu'_V1, hv'_V2⟩) (hV12 ⟨hq'V1, mem_of_mem_nhds hV₂⟩) hfr_eq
    have hq'_eq : (⟨G.patch₀ u', G.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ : SphereS2) = q' :=
      congrArg Prod.fst hp_eq
    exact ⟨u', hu'_b, congrArg Subtype.val hq'_eq⟩
  let A_out : Set SphereS2 := {q : SphereS2 | q.1 ∉ G.patch₀ '' ball (0 : Euc 2) G.r_patch}
  have hAout_cpt : IsCompact A_out := hPatch_open_S2.isClosed_compl.isCompact
  obtain ⟨s1, hs1, hs1_le, D_s1, hDs1_fr, hDs1_reg, hDs1_body⟩ :=
    exists_shrink_sphere_into_open D₁ hD₁_reg hAout_cpt hBody_closed.isOpen_compl
      (by rintro _ ⟨q, hq, rfl⟩; rw [hD₁_core]; exact hOut_clear q hq)
  let O_all : Set M := E_closedᶜ ∩ O_small
  have hOall_open : IsOpen O_all := hE_closed.isOpen_compl.inter hO_open
  obtain ⟨s2, hs2, hs2_le, D_s2, hDs2_fr, hDs2_reg, hDs2_all⟩ :=
    exists_shrink_sphere_into_open D_s1 hDs1_reg isCompact_univ hOall_open
      (by
        rintro _ ⟨q, -, rfl⟩
        have hcore : D_s1.core q = G.Ψ (D₀.core q) := by
          change D_s1.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [hDs1_fr]; simp [smul_zero]; exact hD₁_core q
        rw [hcore]; exact ⟨hE_core q, hO_core q⟩)
  -- Further shrink by `s3 > 0` so `s3 * (s2 * (s1 * r_v)) < ρ_thin`!
  let r_v2 : ℝ := s2 * (s1 * r_v)
  have hr_v2 : 0 < r_v2 := mul_pos hs2 (mul_pos hs1 hr_v)
  let s3 : ℝ := min 1 (ρ_thin / (2 * r_v2))
  have hs3 : 0 < s3 := lt_min zero_lt_one (by positivity)
  have hs3_le : s3 ≤ 1 := min_le_left _ _
  let r_v3 : ℝ := s3 * r_v2
  have hr_v3 : 0 < r_v3 := mul_pos hs3 hr_v2
  have hr_v3_lt : r_v3 < ρ_thin := by
    dsimp only [r_v3]
    have h1 : s3 ≤ ρ_thin / (2 * r_v2) := min_le_right _ _
    have h2 : s3 * r_v2 ≤ ρ_thin / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hr_v2.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hr_v2.ne'] at this
    linarith
  obtain ⟨D₃, hD₃_fr, hD₃_reg⟩ := exists_regular_sphere_normal_reparam_M D_s2 (swarmNormalScale2D s3 hs3)
    (swarmNormalScale2D_mapsTo_closedD2 hs3 hs3_le) hDs2_reg
  -- Step 3: Apply `exists_normalized_patch_fibre_v3` to `ψ` at `x_q` with `τ = r_v3` and `R = R_bound`!
  obtain ⟨ρ, hρ_pos, hρ_lt, a, ha0, ha_maps, ha_eq⟩ :=
    exists_normalized_patch_fibre_v3 ψ x_q hr_v3 hR_bound
  obtain ⟨D_final, hDf_fr, hDf_reg⟩ := exists_regular_sphere_normal_reparam_M D₃ a ha_maps hD₃_reg
  -- Check composite framing formula on `D_final`:
  have hDf_to_D1 : ∀ (q : SphereS2) (v : ClosedD2),
      ∃ v₁ : ClosedD2, v₁.1 = (s1 * (s2 * s3)) • a.toEquiv v.1 ∧ D_final.framing (q, v) = D₁.framing (q, v₁) := by
    intro q v
    rw [hDf_fr, hD₃_fr, hDs2_fr, hDs1_fr]
    refine ⟨_, ?_, rfl⟩
    simp only [swarmNormalScale2D, Equiv.coe_fn_mk, smul_smul]
  have hDf_to_Ds1 : ∀ (q : SphereS2) (v : ClosedD2),
      ∃ v' : ClosedD2, D_final.framing (q, v) = D_s1.framing (q, v') := fun q v => by
    rw [hDf_fr, hD₃_fr, hDs2_fr]; exact ⟨_, rfl⟩
  have hDf_to_Ds2 : ∀ (q : SphereS2) (v : ClosedD2),
      ∃ v' : ClosedD2, D_final.framing (q, v) = D_s2.framing (q, v') := fun q v => by
    rw [hDf_fr, hD₃_fr]; exact ⟨_, rfl⟩
  -- Define embedded patch `patch_final u := ⟨G.patch₀ (r_scale • u.1), _⟩`:
  have hp_maps : ∀ u : ClosedD2, r_scale • u.1 ∈ closedBall (0 : Euc 2) G.r_patch := fun u => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_scale.le]
    have hu1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    nlinarith [norm_nonneg u.1]
  have hp_cont : Continuous (fun u : ClosedD2 => (⟨G.patch₀ (r_scale • u.1), G.hpatch₀_S2 _ (hp_maps u)⟩ : SphereS2)) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : ContinuousOn G.patch₀ (ball (0 : Euc 2) (2 * G.r_patch)) := G.hpatch₀_cd.continuousOn
    refine h1.comp_continuous (continuous_subtype_val.const_smul r_scale) (fun u => ?_)
    have hcb := mem_closedBall_zero_iff.mp (hp_maps u)
    rw [mem_ball_zero_iff]; linarith [G.hr_patch]
  let patch_final : C(ClosedD2, SphereS2) := ⟨_, hp_cont⟩
  have hp_inj : Injective patch_final := fun u₁ u₂ hEq => by
    have hv : G.patch₀ (r_scale • u₁.1) = G.patch₀ (r_scale • u₂.1) := congrArg Subtype.val hEq
    have hsm := G.hpatch₀_inj (hp_maps u₁) (hp_maps u₂) hv
    exact Subtype.ext (smul_right_injective (Euc 2) hr_scale.ne' hsm)
  have hp_emb : IsEmbedding patch_final :=
    (patch_final.continuous.isClosedEmbedding hp_inj).isEmbedding
  have hp_center : patch_final ⟨0, mem_closedBall_self zero_le_one⟩ = x₀ := by
    apply Subtype.ext; change G.patch₀ (r_scale • (0 : Euc 2)) = x₀.1
    rw [smul_zero, G.hpatch₀_0]
  refine ⟨D_final, patch_final, ρ, hρ_pos, hρ_lt, hp_emb, hp_center, hDf_reg, ?_, ?_, ?_, ?_⟩
  · -- Product meridian equation!
    intro u v
    obtain ⟨v₁, hv₁_eq, hfr⟩ := hDf_to_D1 (patch_final u) v
    rw [hfr]
    change D₁.framing (⟨G.patch₀ (r_scale • u.1), G.hpatch₀_S2 _ (hp_maps u)⟩, v₁) = _
    rw [hD₁_patch (r_scale • u.1) (hp_maps u) v₁, hv₁_eq]
    have hrv_eq : r_v • ((s1 * (s2 * s3)) • a.toEquiv v.1) = r_v3 • a.toEquiv v.1 := by
      rw [smul_smul]; congr 1; dsimp only [r_v3, r_v2]; ring
    rw [hrv_eq]
    have hx_in : x_q + r_v3 • a.toEquiv v.1 ∈ ball x_q ρ_thin := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_v3.le]
      have ha1 : ‖a.toEquiv v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (ha_maps v.2)
      nlinarith [norm_nonneg (a.toEquiv v.1)]
    rw [← hThin_eq _ hx_in u.1 u.2, ha_eq v.1]
  · -- Off-patch clearance from `bodyClosed`:
    rw [Set.disjoint_left]
    rintro _ ⟨⟨q, v⟩, hq_not, rfl⟩ hBody
    by_cases hq_in : q.1 ∈ G.patch₀ '' ball (0 : Euc 2) G.r_patch
    · rcases hq_in with ⟨u, hu_b, hu_eq⟩
      have hu_gt : r_scale < ‖u‖ := by
        by_contra hle; push Not at hle
        apply hq_not
        let u' : ClosedD2 := ⟨r_scale⁻¹ • u, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_scale.le),
            inv_mul_eq_div, div_le_one hr_scale]; exact hle⟩
        refine ⟨u', Subtype.ext ?_⟩
        change G.patch₀ (r_scale • (r_scale⁻¹ • u)) = q.1
        rw [smul_smul, mul_inv_cancel₀ hr_scale.ne', one_smul, hu_eq]
      obtain ⟨v₁, hv₁_eq, hfr⟩ := hDf_to_D1 q v
      have hq_sub : q = ⟨G.patch₀ u, G.hpatch₀_S2 u (ball_subset_closedBall hu_b)⟩ := Subtype.ext hu_eq.symm
      rw [hfr, hq_sub, hD₁_patch u (ball_subset_closedBall hu_b) v₁, hv₁_eq] at hBody
      have hrv_eq : r_v • ((s1 * (s2 * s3)) • a.toEquiv v.1) = r_v3 • a.toEquiv v.1 := by
        rw [smul_smul]; congr 1; dsimp only [r_v3, r_v2]; ring
      rw [hrv_eq] at hBody
      have hvn : ‖r_v3 • a.toEquiv v.1‖ < ρ_thin := by
        rw [norm_smul, Real.norm_of_nonneg hr_v3.le]
        have ha1 : ‖a.toEquiv v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (ha_maps v.2)
        nlinarith [norm_nonneg (a.toEquiv v.1)]
      exact hAnnulus_clear u hu_gt (mem_ball_zero_iff.mp hu_b).le _ hvn hBody
    · obtain ⟨v', hv'⟩ := hDf_to_Ds1 q v
      rw [hv'] at hBody
      exact hDs1_body ⟨(q, v'), ⟨hq_in, trivial⟩, rfl⟩ hBody
  · -- Full clearance from `E_closed`:
    rw [Set.disjoint_left]
    rintro _ ⟨⟨q, v⟩, rfl⟩ hE
    obtain ⟨v', hv'⟩ := hDf_to_Ds2 q v
    rw [hv'] at hE
    exact (hDs2_all ⟨(q, v'), ⟨trivial, trivial⟩, rfl⟩).1 hE
  · -- Smallness containment in `O_small`:
    rintro _ ⟨⟨q, v⟩, rfl⟩
    obtain ⟨v', hv'⟩ := hDf_to_Ds2 q v
    rw [hv']
    exact (hDs2_all ⟨(q, v'), ⟨trivial, trivial⟩, rfl⟩).2

end FreshDualEngine

#print axioms exists_straightened_sphere_from_germ
#print axioms exists_shrink_sphere_into_open
#print axioms exists_product_meridian_from_germ

end Poincare4DModern.Core
