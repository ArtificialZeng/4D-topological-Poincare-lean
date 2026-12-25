import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStage4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Part (b) Module 2B — Global Intrinsic OAI Stage Embedding & Chart-Cancellation Bridge (`OAI_A9_IntrinsicStageGlue4D`)

Assembles the local seam gluings from `OAI_A9_IntrinsicStage4D` into:
1. **`localDiffeoAt_complexTwoSpace_contDiffAt_and_bij_A9`**: bridges OAI `LocalDiffeoAt` on
   `complexTwoSpace` to Mathlib `ContDiffAt ℝ ∞` and `Bijective (fderiv ℝ ...)`.
2. **`IntrinsicOAIStageEmbedding_A9` & `exists_intrinsic_oai_stage_embedding_A9`**:
   For ANY `S : SmoothModelSurfaceStage4D b` on ANY smooth 4-manifold `M`, ANY `scale ∈ (0, 1/2]`,
   optional base reflection `reflBase`, outer circle diffeomorphism `G_outer` fixing `{‖z‖ ≤ 1/2}`,
   and smooth normal-fiber family `N_norm : ℝ → ℂ → Euc2` constant `= N_in` on `{r ≤ 1/2}`,
   produces a smooth intrinsic embedding `Ψ : C.ambientSurface × ℂ → M` on an open neighborhood
   `U_open` of `C.zeroSection`, matching `S.baseMap` near `‖z‖ = 1`, matching `S.torusMap j` near
   both OAI torus axes, injective on `C.zeroSection`, with `Ψ '' C.zeroSection ⊆ S.toThickened.thickening`
   and explicit seam-collar distance control.
3. **`pullback_by_oai_framedSurface_A9`**: universal chart-cancellation lemma pulling `E.Ψ` back
   along ANY OAI `FramedSurface` `r` with `r.sites = C`, producing a `C^∞` local diffeomorphism
   `Φ = E.Ψ ∘ e_r.symm` on an open neighborhood `W_r` of `r.image` in `complexTwoSpace` that
   satisfies `Φ ∘ r.attachingBoundary.chart =ᶠ E.Ψ ∘ C.thickenedBase` and
   `Φ ∘ (r.outgoingBoundary i).chart =ᶠ E.Ψ ∘ C.outletChart i.1 i.2 (r.twists i.1 i.2)`.

Zero `sorry`, zero non-standard axioms, zero `instance` declarations (Decision 11).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

/-! ## Section 1 — OAI `LocalDiffeoAt` ↔ Mathlib `ContDiffAt` / `Bijective fderiv` Bridge -/

lemma localDiffeoAt_euc_contDiffAt_and_bij_A9
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (hf : LocalDiffeoAt f x) :
    ContDiffAt ℝ ∞ f x ∧ Function.Bijective (fderiv ℝ f x) := by
  obtain ⟨g, hg⟩ := hf.inverseGerms
  have hf_cd : ContDiffAt ℝ ∞ f x := (smoothAt_iff.mp hg.smoothAt).self_of_nhds
  have hg_cd : ContDiffAt ℝ ∞ g (f x) := (smoothAt_iff.mp hg.inverseSmoothAt).self_of_nhds
  have hf_d : DifferentiableAt ℝ f x := hf_cd.differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ g (f x) := hg_cd.differentiableAt (by simp)
  have hL := hg.leftInverseNear.fderiv_eq (𝕜 := ℝ)
  have hR := hg.rightInverseNear.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg_d hf_d, fderiv_id] at hL
  rw [fderiv_comp (f x) (by rw [hg.leftInverse_apply]; exact hf_d) hg_d, hg.leftInverse_apply, fderiv_id] at hR
  refine ⟨hf_cd, ?_, ?_⟩
  · intro u v huv
    have ha (w : E) : fderiv ℝ g (f x) (fderiv ℝ f x w) = w := congrArg (fun L : E →L[ℝ] E => L w) hL
    rw [← ha u, ← ha v, huv]
  · intro w
    exact ⟨fderiv ℝ g (f x) w, congrArg (fun L : F →L[ℝ] F => L w) hR⟩

private lemma sphereInversion_contDiffAt_glue_A9 {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ sphereInversion z := by
  have hsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := funext fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (hsq.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).smul contDiffAt_id

lemma contMDiffAt_euc4_of_complexTwoSpace_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : complexTwoSpace → M} {g : complexTwoSpace → complexTwoSpace} {y : complexTwoSpace}
    (hf_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (g y)))
    (hf_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (f (g y)) ∘ (f ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (g y))))
    (hg_ld : LocalDiffeoAt g y) :
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((f ∘ g) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((f ∘ g) y) ∘ ((f ∘ g) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y)) := by
  obtain ⟨hg_cd, hg_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hg_ld
  let G : Euc4 → Euc4 := fun q => oaiComplexToEuc4_A9 (g (oaiEuc4ToComplex_A9 q))
  have hG_at : G (oaiComplexToEuc4_A9 y) = oaiComplexToEuc4_A9 (g y) := by simp [G]
  have hG_cd : ContDiffAt ℝ ∞ G (oaiComplexToEuc4_A9 y) := by
    have hg_cd' : ContDiffAt ℝ ∞ g (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)) := by simpa using hg_cd
    have h1 : ContDiffAt ℝ ∞ (g ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) :=
      hg_cd'.comp (oaiComplexToEuc4_A9 y) oaiEuc4ToComplex_A9.contDiff.contDiffAt
    exact oaiComplexToEuc4_A9.contDiff.contDiffAt.comp (oaiComplexToEuc4_A9 y) h1
  have hG_bij : Function.Bijective (fderiv ℝ G (oaiComplexToEuc4_A9 y)) := by
    have hd1 := oaiEuc4ToComplex_A9.differentiableAt (x := oaiComplexToEuc4_A9 y)
    have hd2 : DifferentiableAt ℝ g (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)) := by
      simpa using hg_cd.differentiableAt (by simp)
    have hd3 := oaiComplexToEuc4_A9.differentiableAt (x := g (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)))
    change Function.Bijective (fderiv ℝ (oaiComplexToEuc4_A9 ∘ (g ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y))
    rw [fderiv_comp (oaiComplexToEuc4_A9 y) hd3 (hd2.comp (oaiComplexToEuc4_A9 y) hd1),
      fderiv_comp (oaiComplexToEuc4_A9 y) hd2 hd1,
      oaiComplexToEuc4_A9.fderiv, oaiEuc4ToComplex_A9.fderiv]
    have hgb : Function.Bijective (fderiv ℝ g (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y))) := by simpa using hg_bij
    exact (oaiComplexToEuc4_A9.bijective.comp hgb).comp oaiEuc4ToComplex_A9.bijective
  have hcomp_eq : (f ∘ g) ∘ oaiEuc4ToComplex_A9 = (f ∘ oaiEuc4ToComplex_A9) ∘ G := by
    funext q; simp [G]
  rw [hcomp_eq]
  refine ⟨?_, ?_⟩
  · have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f ∘ oaiEuc4ToComplex_A9) (G (oaiComplexToEuc4_A9 y)) := by
      rwa [hG_at]
    exact h1.comp (oaiComplexToEuc4_A9 y) hG_cd.contMDiffAt
  · have h2 : DifferentiableAt ℝ (chartAt Euc4 (f (g y)) ∘ (f ∘ oaiEuc4ToComplex_A9)) (G (oaiComplexToEuc4_A9 y)) := by
      have hfg : (f ∘ oaiEuc4ToComplex_A9) (G (oaiComplexToEuc4_A9 y)) = f (g y) := by simp [G]
      have hchart : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (f (g y)))
          ((f ∘ oaiEuc4ToComplex_A9) (G (oaiComplexToEuc4_A9 y))) := by
        rw [hfg]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f (g y))).contMDiffAt
          ((chartAt Euc4 (f (g y))).open_source.mem_nhds (mem_chart_source _ _))
      have hf' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f ∘ oaiEuc4ToComplex_A9) (G (oaiComplexToEuc4_A9 y)) := by
        rwa [hG_at]
      exact ((hchart.comp (G (oaiComplexToEuc4_A9 y)) hf').mdifferentiableAt (by simp)).differentiableAt
    have h1 : DifferentiableAt ℝ G (oaiComplexToEuc4_A9 y) := hG_cd.differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (f (g y)) ∘ (f ∘ oaiEuc4ToComplex_A9)) ∘ G) (oaiComplexToEuc4_A9 y))
    rw [fderiv_comp (oaiComplexToEuc4_A9 y) h2 h1, hG_at]
    exact hf_bij.comp hG_bij

/-! ## Section 2 — Torus Parametrization Regularity Lemma -/

/-- Smoothness and bijective `fderiv` of `(q, v) ↦ torusThickMap (torusBridgeSigned_A9 oriPos (torusParam q)) v`
on `{‖v‖ < 3/2}`. -/
lemma torusBridgeSigned_torusThickMap_regular_A9 (oriPos : Bool) :
    let F : Euc4 → Euc4 := fun z =>
      let q : ℂ := euc2ToComplex_A9 (euc4ToEuc2Prod z).1
      let p := torusBridgeSigned_A9 oriPos (torusParam q)
      torusThickMap p.1.1 p.2.1 (euc4ToEuc2Prod z).2
    ContDiffOn ℝ ∞ F {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} ∧
    ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 → Function.Bijective (fderiv ℝ F z) := by
  intro F
  let s₂ : ℝ := if oriPos then 1 else -1
  have hs₂_ne : s₂ ≠ 0 := by dsimp [s₂]; cases oriPos <;> norm_num
  have hF_form : F = fun z : Euc4 =>
      let u := (euc4ToEuc2Prod z).1
      let v := (euc4ToEuc2Prod z).2
      torusThickMap
        (rotAngle2D (2 * Real.pi * turnBridge_A9 (u 0 + 1 / 2)) torusBaseE0)
        (rotAngle2D (s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + 1 / 2))) torusBaseE0) v := by
    funext z
    dsimp only [F, torusBridgeSigned_A9, R_torus_A9, oaiTorusBridge_A9, torusParam]
    have h1 : (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam (euc2ToComplex_A9 (euc4ToEuc2Prod z).1).re))).1 =
        rotAngle2D (2 * Real.pi * turnBridge_A9 ((euc4ToEuc2Prod z).1 0 + 1 / 2)) torusBaseE0 := by
      change euc2ToComplex_A9.symm (oaiCircleBridge_A9 (circleParam ((euc4ToEuc2Prod z).1 0))).val = _
      rw [oaiCircleBridge_A9_circleParam, circleParam_val, euc2ToComplex_A9_symm_exp]
    have h2 : (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam (euc2ToComplex_A9 (euc4ToEuc2Prod z).1).im))).1 =
        rotAngle2D (2 * Real.pi * turnBridge_A9 ((euc4ToEuc2Prod z).1 1 + 1 / 2)) torusBaseE0 := by
      change euc2ToComplex_A9.symm (oaiCircleBridge_A9 (circleParam ((euc4ToEuc2Prod z).1 1))).val = _
      rw [oaiCircleBridge_A9_circleParam, circleParam_val, euc2ToComplex_A9_symm_exp]
    cases oriPos
    · simp only [Bool.false_eq_true, ↓reduceIte, s₂, neg_one_mul]
      rw [h1, h2, euc2Refl1_A9_rotAngle2D_base]
    · simp only [↓reduceIte, s₂, one_mul]
      rw [h1, h2]
  have hrot_cd : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    simp_rw [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [hF_form]
    have hu (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4FstCLM.contDiff
    have hv (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
    have ha1 : ContDiff ℝ ∞ (fun z : Euc4 => 2 * Real.pi * turnBridge_A9 ((euc4ToEuc2Prod z).1 0 + 1 / 2)) :=
      contDiff_const.mul (turnBridge_A9_contDiff.comp ((hu 0).add contDiff_const))
    have ha2 : ContDiff ℝ ∞ (fun z : Euc4 => s₂ * (2 * Real.pi * turnBridge_A9 ((euc4ToEuc2Prod z).1 1 + 1 / 2))) :=
      contDiff_const.mul (contDiff_const.mul (turnBridge_A9_contDiff.comp ((hu 1).add contDiff_const)))
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul (hv 0))).smul (hrot_cd.comp ha1)).prodMk
        ((contDiff_const.add (contDiff_const.mul (hv 1))).smul (hrot_cd.comp ha2)))
  refine ⟨hF_cd.contDiffOn, fun z hz => ?_⟩
  -- Compute directional derivatives along the 4 standard basis vectors of `Euc4` via `hF_form`!
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let α₁ : ℝ := 2 * Real.pi * turnBridge_A9 (u 0 + 1 / 2)
  let α₂ : ℝ := s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + 1 / 2))
  let c₁ : ℝ := 2 * Real.pi * turnBridgeDeriv_A9 (u 0 + 1 / 2)
  let c₂ : ℝ := s₂ * (2 * Real.pi * turnBridgeDeriv_A9 (u 1 + 1 / 2))
  let r₁ : ℝ := 1 + (1 / 4 : ℝ) * v 0
  let r₂ : ℝ := 1 + (1 / 4 : ℝ) * v 1
  have hr1_pos : 0 < r₁ := by
    have hv0 : |v 0| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hz
    dsimp [r₁]; linarith [(abs_lt.mp hv0).1]
  have hr2_pos : 0 < r₂ := by
    have hv1 : |v 1| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hz
    dsimp [r₂]; linarith [(abs_lt.mp hv1).1]
  have hc1_ne : c₁ ≠ 0 := by
    dsimp [c₁]; exact (mul_pos (by positivity) (by linarith [turnBridgeDeriv_A9_ge (u 0 + 1 / 2)])).ne'
  have hc2_ne : c₂ ≠ 0 :=
    mul_ne_zero hs₂_ne (mul_pos (by positivity) (by linarith [turnBridgeDeriv_A9_ge (u 1 + 1 / 2)])).ne'
  -- In `euc4ToEuc2Prod` coordinates, `F(u₀, u₁, v₀, v₁) = (r₁ • rotAngle2D α₁ e₀, r₂ • rotAngle2D α₂ e₀)`
  -- splits as a product of two independent 2D polar maps `(u₀, v₀) ↦ r₁ • (cos α₁, sin α₁)` and `(u₁, v₁) ↦ r₂ • (cos α₂, sin α₂)`!
  let e_r1 : Euc2 := WithLp.toLp 2 ![Real.cos α₁, Real.sin α₁]
  let e_t1 : Euc2 := WithLp.toLp 2 ![-Real.sin α₁, Real.cos α₁]
  let e_r2 : Euc2 := WithLp.toLp 2 ![Real.cos α₂, Real.sin α₂]
  let e_t2 : Euc2 := WithLp.toLp 2 ![-Real.sin α₂, Real.cos α₂]
  have hrot_d : ∀ t : ℝ, HasDerivAt (fun s => rotAngle2D s torusBaseE0) (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t := fun t => by
    have hpi : HasDerivAt (fun s => ![Real.cos s, Real.sin s]) ![-Real.sin t, Real.cos t] t := by
      refine hasDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_sin t
    have heq : (fun s => rotAngle2D s torusBaseE0) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun s => ![Real.cos s, Real.sin s]) :=
      funext fun s => by rw [Function.comp_apply, rotAngle2D_torusBaseE0]; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hpi
  have hf_diff : DifferentiableAt ℝ F z := hF_cd.differentiable (by decide) z
  let b0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)
  let b1 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![0, 1], 0)
  let b2 : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])
  let b3 : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 1])
  have hF_d0 : fderiv ℝ F z b0 = euc2ProdToEuc4 ((r₁ * c₁) • e_t1, 0) := by
    let γ : ℝ → Euc4 := fun s => z + s • b0
    have hγ0 : γ 0 = z := by simp [γ]
    have hγd : HasDerivAt γ b0 (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const b0).const_add z).congr_deriv (one_smul ℝ b0)
    have hcomp : F ∘ γ = fun s => euc2ProdToEuc4 (r₁ • rotAngle2D (2 * Real.pi * turnBridge_A9 (u 0 + s + 1 / 2)) torusBaseE0,
        r₂ • rotAngle2D α₂ torusBaseE0) := by
      funext s; rw [Function.comp_apply, hF_form]
      have hfst : (euc4ToEuc2Prod (γ s)).1 = u + s • WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> simp [γ, b0, u, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      have hsnd : (euc4ToEuc2Prod (γ s)).2 = v := by
        ext i; fin_cases i <;> simp [γ, b0, v, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      simp only [torusThickMap, hfst, hsnd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]; rfl
    have hα_d : HasDerivAt (fun s : ℝ => 2 * Real.pi * turnBridge_A9 (u 0 + s + 1 / 2)) c₁ (0 : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ => u 0 + s + 1 / 2) 1 (0 : ℝ) :=
        ((hasDerivAt_id' (0 : ℝ)).const_add (u 0)).add_const (1 / 2 : ℝ)
      have htb := (turnBridge_A9_hasDerivAt (u 0 + (0 : ℝ) + 1 / 2)).comp (0 : ℝ) hs
      rw [add_zero, mul_one] at htb
      exact htb.const_mul (2 * Real.pi)
    have hα0 : 2 * Real.pi * turnBridge_A9 (u 0 + (0 : ℝ) + 1 / 2) = α₁ := by simp [α₁]
    have h1 : HasDerivAt (fun s : ℝ => r₁ • rotAngle2D (2 * Real.pi * turnBridge_A9 (u 0 + s + 1 / 2)) torusBaseE0)
        (r₁ • (c₁ • e_t1)) (0 : ℝ) := by
      have hr0 := (hrot_d (2 * Real.pi * turnBridge_A9 (u 0 + (0 : ℝ) + 1 / 2))).scomp (0 : ℝ) hα_d
      rw [hα0] at hr0
      exact hr0.const_smul r₁
    have hrhs := (euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk (hasDerivAt_const (0 : ℝ) (r₂ • rotAngle2D α₂ torusBaseE0)))).congr_deriv (by
      change euc2ProdToEuc4 (r₁ • (c₁ • e_t1), 0) = euc2ProdToEuc4 ((r₁ * c₁) • e_t1, 0)
      rw [smul_smul])
    have hlhs := (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F z) (γ 0)).comp_hasDerivAt (0 : ℝ) hγd
    exact hlhs.unique (hcomp.symm ▸ hrhs)
  have hF_d1 : fderiv ℝ F z b1 = euc2ProdToEuc4 (0, (r₂ * c₂) • e_t2) := by
    let γ : ℝ → Euc4 := fun s => z + s • b1
    have hγ0 : γ 0 = z := by simp [γ]
    have hγd : HasDerivAt γ b1 (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const b1).const_add z).congr_deriv (one_smul ℝ b1)
    have hcomp : F ∘ γ = fun s => euc2ProdToEuc4 (r₁ • rotAngle2D α₁ torusBaseE0,
        r₂ • rotAngle2D (s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + s + 1 / 2))) torusBaseE0) := by
      funext s; rw [Function.comp_apply, hF_form]
      have hfst : (euc4ToEuc2Prod (γ s)).1 = u + s • WithLp.toLp 2 ![0, 1] := by
        ext i; fin_cases i <;> simp [γ, b1, u, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      have hsnd : (euc4ToEuc2Prod (γ s)).2 = v := by
        ext i; fin_cases i <;> simp [γ, b1, v, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      simp only [torusThickMap, hfst, hsnd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]; rfl
    have hα_d : HasDerivAt (fun s : ℝ => s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + s + 1 / 2))) c₂ (0 : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ => u 1 + s + 1 / 2) 1 (0 : ℝ) :=
        ((hasDerivAt_id' (0 : ℝ)).const_add (u 1)).add_const (1 / 2 : ℝ)
      have htb := (turnBridge_A9_hasDerivAt (u 1 + (0 : ℝ) + 1 / 2)).comp (0 : ℝ) hs
      rw [add_zero, mul_one] at htb
      exact (htb.const_mul (2 * Real.pi)).const_mul s₂
    have hα0 : s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + (0 : ℝ) + 1 / 2)) = α₂ := by simp [α₂]
    have h2 : HasDerivAt (fun s : ℝ => r₂ • rotAngle2D (s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + s + 1 / 2))) torusBaseE0)
        (r₂ • (c₂ • e_t2)) (0 : ℝ) := by
      have hr0 := (hrot_d (s₂ * (2 * Real.pi * turnBridge_A9 (u 1 + (0 : ℝ) + 1 / 2)))).scomp (0 : ℝ) hα_d
      rw [hα0] at hr0
      exact hr0.const_smul r₂
    have hrhs := (euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (r₁ • rotAngle2D α₁ torusBaseE0)).prodMk h2)).congr_deriv (by
      change euc2ProdToEuc4 (0, r₂ • (c₂ • e_t2)) = euc2ProdToEuc4 (0, (r₂ * c₂) • e_t2)
      rw [smul_smul])
    have hlhs := (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F z) (γ 0)).comp_hasDerivAt (0 : ℝ) hγd
    exact hlhs.unique (hcomp.symm ▸ hrhs)
  have hF_d2 : fderiv ℝ F z b2 = euc2ProdToEuc4 ((1 / 4 : ℝ) • e_r1, 0) := by
    let γ : ℝ → Euc4 := fun s => z + s • b2
    have hγ0 : γ 0 = z := by simp [γ]
    have hγd : HasDerivAt γ b2 (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const b2).const_add z).congr_deriv (one_smul ℝ b2)
    have hcomp : F ∘ γ = fun s => euc2ProdToEuc4 ((r₁ + (1 / 4 : ℝ) * s) • e_r1, r₂ • e_r2) := by
      funext s; rw [Function.comp_apply, hF_form]
      have hfst : (euc4ToEuc2Prod (γ s)).1 = u := by
        ext i; fin_cases i <;> simp [γ, b2, u, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      have hsnd : (euc4ToEuc2Prod (γ s)).2 = v + s • WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> simp [γ, b2, v, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      simp only [torusThickMap, hfst, hsnd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        rotAngle2D_torusBaseE0]
      have h1 : 1 + (1 / 4 : ℝ) * (v 0 + s) = r₁ + (1 / 4 : ℝ) * s := by dsimp [r₁]; ring
      rw [h1]
    have h1 : HasDerivAt (fun s : ℝ => (r₁ + (1 / 4 : ℝ) * s) • e_r1) ((1 / 4 : ℝ) • e_r1) (0 : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ => r₁ + (1 / 4 : ℝ) * s) (1 / 4 : ℝ) (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 4 : ℝ)).const_add r₁
      exact hs.smul_const e_r1
    have hrhs := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk (hasDerivAt_const (0 : ℝ) (r₂ • e_r2)))
    have hlhs := (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F z) (γ 0)).comp_hasDerivAt (0 : ℝ) hγd
    exact hlhs.unique (hcomp.symm ▸ hrhs)
  have hF_d3 : fderiv ℝ F z b3 = euc2ProdToEuc4 (0, (1 / 4 : ℝ) • e_r2) := by
    let γ : ℝ → Euc4 := fun s => z + s • b3
    have hγ0 : γ 0 = z := by simp [γ]
    have hγd : HasDerivAt γ b3 (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const b3).const_add z).congr_deriv (one_smul ℝ b3)
    have hcomp : F ∘ γ = fun s => euc2ProdToEuc4 (r₁ • e_r1, (r₂ + (1 / 4 : ℝ) * s) • e_r2) := by
      funext s; rw [Function.comp_apply, hF_form]
      have hfst : (euc4ToEuc2Prod (γ s)).1 = u := by
        ext i; fin_cases i <;> simp [γ, b3, u, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      have hsnd : (euc4ToEuc2Prod (γ s)).2 = v + s • WithLp.toLp 2 ![0, 1] := by
        ext i; fin_cases i <;> simp [γ, b3, v, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
      simp only [torusThickMap, hfst, hsnd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        rotAngle2D_torusBaseE0]
      have h2 : 1 + (1 / 4 : ℝ) * (v 1 + s) = r₂ + (1 / 4 : ℝ) * s := by dsimp [r₂]; ring
      rw [h2]
    have h2 : HasDerivAt (fun s : ℝ => (r₂ + (1 / 4 : ℝ) * s) • e_r2) ((1 / 4 : ℝ) • e_r2) (0 : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ => r₂ + (1 / 4 : ℝ) * s) (1 / 4 : ℝ) (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 4 : ℝ)).const_add r₂
      exact hs.smul_const e_r2
    have hrhs := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (r₁ • e_r1)).prodMk h2)
    have hlhs := (hγ0 ▸ hf_diff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F z) (γ 0)).comp_hasDerivAt (0 : ℝ) hγd
    exact hlhs.unique (hcomp.symm ▸ hrhs)
  -- Injectivity of `fderiv ℝ F z`:
  have hi : Function.Injective (fderiv ℝ F z) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_split : w = (w 0) • b0 + (w 1) • b1 + (w 2) • b2 + (w 3) • b3 := by
      ext i; fin_cases i <;> simp [b0, b1, b2, b3, euc2ProdToEuc4, mkEuc4]
    rw [hw_split, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hF_d0, hF_d1, hF_d2, hF_d3] at hw
    have hf_e (a b : Euc2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs_e (a b : Euc2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hp1 : (w 0 * (r₁ * c₁)) • e_t1 + (w 2 * (1 / 4 : ℝ)) • e_r1 = 0 := by
      have h := congrArg euc4FstCLM hw
      simp only [map_add, map_smul, map_zero, hf_e, smul_zero, add_zero, smul_smul] at h
      exact h
    have hp2 : (w 1 * (r₂ * c₂)) • e_t2 + (w 3 * (1 / 4 : ℝ)) • e_r2 = 0 := by
      have h := congrArg euc4SndCLM hw
      simp only [map_add, map_smul, map_zero, hs_e, smul_zero, add_zero, zero_add, smul_smul] at h
      exact h
    have horth (α a b : ℝ) (h0 : a • (WithLp.toLp 2 ![-Real.sin α, Real.cos α] : Euc2) +
        b • (WithLp.toLp 2 ![Real.cos α, Real.sin α] : Euc2) = 0) : a = 0 ∧ b = 0 := by
      have hc0 := congrArg (fun x : Euc2 => x 0) h0
      have hc1 := congrArg (fun x : Euc2 => x 1) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply] at hc0 hc1
      have hcs := Real.cos_sq_add_sin_sq α
      constructor
      · calc a = a * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hcs, mul_one]
          _ = -Real.sin α * (a * -Real.sin α + b * Real.cos α) + Real.cos α * (a * Real.cos α + b * Real.sin α) := by ring
          _ = 0 := by rw [hc0, hc1]; ring
      · calc b = b * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hcs, mul_one]
          _ = Real.cos α * (a * -Real.sin α + b * Real.cos α) + Real.sin α * (a * Real.cos α + b * Real.sin α) := by ring
          _ = 0 := by rw [hc0, hc1]; ring
    obtain ⟨h0a, h2a⟩ := horth α₁ _ _ hp1
    obtain ⟨h1a, h3a⟩ := horth α₂ _ _ hp2
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h0a).resolve_right (mul_ne_zero hr1_pos.ne' hc1_ne)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp h1a).resolve_right (mul_ne_zero hr2_pos.ne' hc2_ne)
    have hw2 : w 2 = 0 := (mul_eq_zero.mp h2a).resolve_right (by norm_num)
    have hw3 : w 3 = 0 := (mul_eq_zero.mp h3a).resolve_right (by norm_num)
    rw [hw_split, hw0, hw1, hw2, hw3]; simp
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-! ## Section 3 — `IntrinsicOAIStageEmbedding_A9` & Construction for Any `SmoothModelSurfaceStage4D` -/

/-- Intrinsic smooth embedding of an abstract OAI surface `C.ambientSurface × ℂ` into a smooth
4-manifold `M` realizing a `SmoothModelSurfaceStage4D b`. -/
structure IntrinsicOAIStageEmbedding_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (scale : ℝ) (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2)
    (reflBase : Bool)
    (G_outer : ℂ → ℂ)
    (N_norm : ℝ → ℂ → Euc2)
    (N_in : ℂ → Euc2) where
  Ψ : (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).ambientSurface × ℂ → M
  oriPos : Fin S.toThickened.genus → Bool
  δ_seam : Fin S.toThickened.genus → ℝ
  δ_seam_pos : ∀ j, 0 < δ_seam j
  δ_seam_lt : ∀ j, 1 / 2 < 1 - 2 * δ_seam j
  O_base : Set ℂ
  O_tor : Set twoTorus
  R_dom : ℝ
  R_dom_pos : 0 < R_dom
  open_O_base : IsOpen O_base
  open_O_tor : IsOpen O_tor
  puncturedDisk_sub_O_base :
    (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).puncturedDisk ⊆ O_base
  O_base_sub_chart :
    O_base ⊆ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeChartSource
  puncturedTorus_sub_O_tor : puncturedTorus ⊆ O_tor
  O_tor_sub_chart : O_tor ⊆ torusChartSource
  base_smooth :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∘ oaiEuc4ToComplex_A9)
      (oaiEuc4ToComplex_A9 ⁻¹' (O_base ×ˢ ball 0 R_dom))
  base_bij :
    ∀ p ∈ O_base ×ˢ ball 0 R_dom,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase p)) ∘
          ((Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p))
  torus_smooth :
    ∀ j : Fin S.toThickened.genus,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
        (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' O_tor) ×ˢ ball 0 R_dom))
  torus_bij :
    ∀ (j : Fin S.toThickened.genus), ∀ p ∈ (torusParam ⁻¹' O_tor) ×ˢ ball 0 R_dom,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) (torusParam p.1), p.2)) ∘
          ((Ψ ∘ Prod.map ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
            (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          (oaiComplexToEuc4_A9 p))
  outer_base_eq :
    ∀ z : ℂ, 7 / 8 ≤ ‖z‖ → z ∈ O_base → ∀ w ∈ ball (0 : ℂ) R_dom,
      Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeInclusion z, w) =
        S.baseMap (euc2ProdToEuc4 ((if reflBase then ⇑euc2Refl1_A9 else id) (oaiEuc2Iso.symm (G_outer z)), N_norm ‖z‖ w))
  torus_away_from_seam_eq :
    ∀ (j : Fin S.toThickened.genus) (q : twoTorus),
      q ∈ O_tor → q ∉ diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)) → ∀ w ∈ ball (0 : ℂ) R_dom,
      Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) q, w) =
        S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (oriPos j) q).1.1
          (torusBridgeSigned_A9 (oriPos j) q).2.1 (N_in w))
  zeroSection_sub_thickening :
    Ψ '' (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection ⊆
      S.toThickened.thickening
  zeroSection_torus_or_seam :
    ∀ (j : Fin S.toThickened.genus) (q : twoTorus),
      q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧ θφ ∉ torusPuncturedBdry ∧ ‖v‖ ≤ 1 ∧
        (v = 0 ∨ ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4) ∧
        Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
          (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) q, 0) =
          S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)
  zeroSection_base_sub :
    ∀ z ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).puncturedDisk,
      Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeInclusion z, 0) ∈
        S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  injOn_zeroSection :
    InjOn Ψ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection

/-- Open domain of `E.Ψ` in `C.ambientSurface × ℂ`. -/
def IntrinsicOAIStageEmbedding_A9.openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {reflBase : Bool} {G_outer : ℂ → ℂ} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (E : IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm N_in) :
    Set ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).ambientSurface × ℂ) :=
  ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).planeInclusion '' E.O_base ∪
    ⋃ j : Fin S.toThickened.genus,
      (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).torusInclusion
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j) '' E.O_tor) ×ˢ
    ball 0 E.R_dom

lemma IntrinsicOAIStageEmbedding_A9.isOpen_openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {reflBase : Bool} {G_outer : ℂ → ℂ} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (E : IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm N_in) :
    IsOpen E.openDomain := by
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  refine (IsOpen.union ?_ ?_).prod isOpen_ball
  · exact (C.diffeoOn_planeInclusion.mono E.O_base_sub_chart).image E.open_O_base
  · exact isOpen_iUnion fun j =>
      ((C.diffeoOn_torusInclusion (show oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j ∈ C.sites from ⟨j, rfl⟩)).mono
        E.O_tor_sub_chart).image E.open_O_tor

lemma IntrinsicOAIStageEmbedding_A9.zeroSection_sub_openDomain
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {reflBase : Bool} {G_outer : ℂ → ℂ} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (E : IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm N_in) :
    (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection ⊆ E.openDomain := by
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  rintro ⟨a, w⟩ ⟨ha, rfl⟩
  refine ⟨?_, mem_ball_self E.R_dom_pos⟩
  rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
  · exact Or.inl ⟨z, E.puncturedDisk_sub_O_base hz, rfl⟩
  · rcases hp with ⟨j, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j, q, E.puncturedTorus_sub_O_tor hq, rfl⟩)

/-- **Chart-Cancellation Bridge (`pullback_by_oai_framedSurface_A9`)**:
Pulls ANY intrinsic stage embedding `E` back along ANY OAI `FramedSurface` `r` with
`r.sites = oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2`,
producing a smooth local diffeomorphism `Φ : W_r ⊆ complexTwoSpace → M` injective on `r.image`,
agreeing with `E.Ψ ∘ C.thickenedBase` near `attachingCircle`, and agreeing with
`E.Ψ ∘ C.outletChart` near every outgoing circle! -/
theorem pullback_by_oai_framedSurface_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {S : SmoothModelSurfaceStage4D b} {scale : ℝ} {hs0 : 0 < scale} {hs2 : scale ≤ 1 / 2}
    {reflBase : Bool} {G_outer : ℂ → ℂ} {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (E : IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm N_in)
    (r : FramedSurface)
    (hSites : r.sites = oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2) :
    ∃ (W_r : Set complexTwoSpace) (Φ : complexTwoSpace → M),
      IsOpen W_r ∧
      r.image ⊆ W_r ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ oaiEuc4ToComplex_A9) (oaiEuc4ToComplex_A9 ⁻¹' W_r) ∧
      (∀ y ∈ W_r, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y))) ∧
      InjOn Φ r.image ∧
      (∀ x ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection,
        Φ (r.chart (hSites.symm ▸ x)) = E.Ψ x) ∧
      (Φ '' r.image = E.Ψ '' (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).zeroSection) ∧
      (Φ ∘ r.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
        E.Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).thickenedBase) ∧
      (∀ (j : Fin S.toThickened.genus) (f : TorusFactor),
        let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
        let o : r.Outlet := (⟨p_j, hSites.symm ▸ ⟨j, rfl⟩⟩, f)
        Φ ∘ (r.outgoingBoundary o).chart =ᶠ[𝓝ˢ attachingCircle]
          E.Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2).outletChart p_j f (r.twists p_j f)) := by
  classical
  cases r with
  | mk sites chart diffeoOn boundaryFraming twists smoothTwists outletFraming =>
  dsimp only at hSites
  subst hSites
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 hs2
  obtain ⟨e_r, hzero_src, he_dif, he_eq⟩ := diffeoOn.extends_to_partialHomeomorph C.isCompact_zeroSection
  have he_symm_dif : DiffeoOn (⇑e_r.symm) e_r.target := he_dif.symm
  let W_r : Set complexTwoSpace := e_r.target ∩ e_r.symm ⁻¹' E.openDomain
  let Φ : complexTwoSpace → M := E.Ψ ∘ e_r.symm
  have hWr_open : IsOpen W_r :=
    e_r.symm.continuousOn.isOpen_inter_preimage e_r.open_target E.isOpen_openDomain
  have himg_sub : chart '' C.zeroSection ⊆ W_r := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_src : x ∈ e_r.source := hzero_src hx
    have he_x : e_r x = chart x := congrFun he_eq x
    refine ⟨he_x ▸ e_r.map_source hx_src, ?_⟩
    rw [mem_preimage, ← he_x, e_r.left_inv hx_src]
    exact E.zeroSection_sub_openDomain hx
  -- Smoothness and bijective `fderiv` at every `y ∈ W_r`!
  have hreg : ∀ y ∈ W_r,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 y)) := by
    intro y ⟨hy_tgt, hy_dom⟩
    have hxy_src : e_r.symm y ∈ e_r.source := e_r.map_target hy_tgt
    have hxy_eq : e_r (e_r.symm y) = y := e_r.right_inv hy_tgt
    rcases hy_dom with ⟨⟨z, hzO, hzEq⟩ | htor, hwB⟩
    · -- Base chart point `e_r.symm y = C.thickenedBase (z, (e_r.symm y).2)`!
      let p₀ : complexTwoSpace := (z, (e_r.symm y).2)
      have hp₀_eq : C.thickenedBase p₀ = e_r.symm y := Prod.ext hzEq rfl
      have hld_tb : LocalDiffeoAt C.thickenedBase p₀ :=
        ((C.diffeoOn_planeInclusion.localDiffeoAt z (E.O_base_sub_chart hzO)).prodMap (LocalDiffeoAt.id _))
      have hld_comp : LocalDiffeoAt (chart ∘ C.thickenedBase) p₀ := by
        have h1 : LocalDiffeoAt (⇑e_r) (C.thickenedBase p₀) := he_dif.localDiffeoAt _ (hp₀_eq ▸ hxy_src)
        rw [he_eq] at h1
        exact hld_tb.join h1
      obtain ⟨g_loc, hg_inv⟩ := hld_comp.inverseGerms
      have hval_y : (chart ∘ C.thickenedBase) p₀ = y := by
        change chart (C.thickenedBase p₀) = y
        rw [hp₀_eq, ← congrFun he_eq (e_r.symm y), hxy_eq]
      have hg_ld : LocalDiffeoAt g_loc y := hval_y ▸ hg_inv.flip.localDiffeoAt
      have hg_y : g_loc y = p₀ := by rw [← hval_y]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
      have hev_Φ : Φ =ᶠ[𝓝 y] (E.Ψ ∘ C.thickenedBase) ∘ g_loc := by
        have hopen_src : e_r.source ∈ 𝓝 (C.thickenedBase p₀) := e_r.open_source.mem_nhds (hp₀_eq ▸ hxy_src)
        have h1 : ∀ᶠ q in 𝓝 y, C.thickenedBase (g_loc q) ∈ e_r.source := by
          have hc : ContinuousAt (C.thickenedBase ∘ g_loc) y :=
            (hg_y.symm ▸ hld_tb.smoothAt.continuousAt).comp hg_ld.smoothAt.continuousAt
          exact hc.eventually (by rw [Function.comp_apply, hg_y]; exact hopen_src)
        have h2 : ∀ᶠ q in 𝓝 y, (chart ∘ C.thickenedBase) (g_loc q) = q :=
          hval_y ▸ hg_inv.rightInverseNear
        filter_upwards [h1, h2] with q hq1 hq2
        have h3 : e_r (C.thickenedBase (g_loc q)) = q := (congrFun he_eq _).trans hq2
        change E.Ψ (e_r.symm q) = E.Ψ (C.thickenedBase (g_loc q))
        conv_lhs => rw [← h3]
        rw [e_r.left_inv hq1]
      have hp₀_mem : p₀ ∈ E.O_base ×ˢ ball 0 E.R_dom := ⟨hzO, hwB⟩
      have hcd_base : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E.Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (g_loc y)) := by
        rw [hg_y]
        exact E.base_smooth.contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ (E.open_O_base.prod isOpen_ball)).mem_nhds
            (by simpa using hp₀_mem))
      have hbij_base : Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((E.Ψ ∘ C.thickenedBase) (g_loc y)) ∘
            ((E.Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (g_loc y))) := by
        rw [hg_y]; exact E.base_bij p₀ hp₀_mem
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_base hbij_base hg_ld
      have hev_euc : (Φ ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)] (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) ∘ oaiEuc4ToComplex_A9) := by
        have hc : ContinuousAt (⇑oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) := oaiEuc4ToComplex_A9.continuous.continuousAt
        have hev_y : ∀ᶠ p in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)),
            Φ p = ((E.Ψ ∘ C.thickenedBase) ∘ g_loc) p := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev_Φ
        exact hc.eventually hev_y
      have hΦy_eq : Φ y = ((E.Ψ ∘ C.thickenedBase) ∘ g_loc) y := hev_Φ.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)]
          (chartAt Euc4 (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) y) ∘ (((E.Ψ ∘ C.thickenedBase) ∘ g_loc) ∘ oaiEuc4ToComplex_A9)) := by
        rw [hΦy_eq]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      exact hres.2
    · -- Torus chart point `e_r.symm y = (C.torusInclusion p_j q_t, w)`!
      rcases mem_iUnion.mp htor with ⟨j, q_t, hqO, hqEq⟩
      let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
      -- Pick `u_t : ℂ` with `torusParam u_t = q_t`!
      obtain ⟨t₁, _, ht₁⟩ := circleParam_Ico 0 q_t.1
      obtain ⟨t₂, _, ht₂⟩ := circleParam_Ico 0 q_t.2
      let u_t : ℂ := ⟨t₁, t₂⟩
      have hu_t : torusParam u_t = q_t := Prod.ext ht₁ ht₂
      let p₀ : complexTwoSpace := (u_t, (e_r.symm y).2)
      let Tmap : complexTwoSpace → C.ambientSurface × ℂ :=
        Prod.map (C.torusInclusion p_j ∘ torusParam) id
      have hp₀_eq : Tmap p₀ = e_r.symm y := by
        apply Prod.ext
        · change C.torusInclusion p_j (torusParam u_t) = (e_r.symm y).1; rw [hu_t, hqEq]
        · rfl
      have hld_T : LocalDiffeoAt Tmap p₀ :=
        ((localDiffeoAt_torusParam u_t).join
          ((C.diffeoOn_torusInclusion (show p_j ∈ C.sites from ⟨j, rfl⟩)).localDiffeoAt _
            (hu_t.symm ▸ E.O_tor_sub_chart hqO))).prodMap (LocalDiffeoAt.id _)
      have hld_comp : LocalDiffeoAt (chart ∘ Tmap) p₀ := by
        have h1 : LocalDiffeoAt (⇑e_r) (Tmap p₀) := he_dif.localDiffeoAt _ (hp₀_eq ▸ hxy_src)
        rw [he_eq] at h1
        exact hld_T.join h1
      obtain ⟨g_loc, hg_inv⟩ := hld_comp.inverseGerms
      have hval_y : (chart ∘ Tmap) p₀ = y := by
        change chart (Tmap p₀) = y
        rw [hp₀_eq, ← congrFun he_eq (e_r.symm y), hxy_eq]
      have hg_ld : LocalDiffeoAt g_loc y := hval_y ▸ hg_inv.flip.localDiffeoAt
      have hg_y : g_loc y = p₀ := by rw [← hval_y]; exact hg_inv.toLeftInverseGerm.leftInverse_apply
      have hev_Φ : Φ =ᶠ[𝓝 y] (E.Ψ ∘ Tmap) ∘ g_loc := by
        have hopen_src : e_r.source ∈ 𝓝 (Tmap p₀) := e_r.open_source.mem_nhds (hp₀_eq ▸ hxy_src)
        have h1 : ∀ᶠ q in 𝓝 y, Tmap (g_loc q) ∈ e_r.source := by
          have hc : ContinuousAt (Tmap ∘ g_loc) y :=
            (hg_y.symm ▸ hld_T.smoothAt.continuousAt).comp hg_ld.smoothAt.continuousAt
          exact hc.eventually (by rw [Function.comp_apply, hg_y]; exact hopen_src)
        have h2 : ∀ᶠ q in 𝓝 y, (chart ∘ Tmap) (g_loc q) = q :=
          hval_y ▸ hg_inv.rightInverseNear
        filter_upwards [h1, h2] with q hq1 hq2
        have h3 : e_r (Tmap (g_loc q)) = q := (congrFun he_eq _).trans hq2
        change E.Ψ (e_r.symm q) = E.Ψ (Tmap (g_loc q))
        conv_lhs => rw [← h3]
        rw [e_r.left_inv hq1]
      have hp₀_mem : p₀ ∈ (torusParam ⁻¹' E.O_tor) ×ˢ ball 0 E.R_dom := ⟨by simp [p₀, hu_t, hqO], hwB⟩
      have hcd_tor : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (g_loc y)) := by
        rw [hg_y]
        exact (E.torus_smooth j).contMDiffAt
          ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
            ((continuous_torusParam.isOpen_preimage _ E.open_O_tor).prod isOpen_ball)).mem_nhds
            (by simpa using hp₀_mem))
      have hbij_tor : Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((E.Ψ ∘ Tmap) (g_loc y)) ∘
            ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (g_loc y))) := by
        rw [hg_y]; exact E.torus_bij j p₀ hp₀_mem
      have hres := contMDiffAt_euc4_of_complexTwoSpace_A9 hcd_tor hbij_tor hg_ld
      have hev_euc : (Φ ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)] (((E.Ψ ∘ Tmap) ∘ g_loc) ∘ oaiEuc4ToComplex_A9) := by
        have hc : ContinuousAt (⇑oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 y) := oaiEuc4ToComplex_A9.continuous.continuousAt
        have hev_y : ∀ᶠ p in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 y)),
            Φ p = ((E.Ψ ∘ Tmap) ∘ g_loc) p := by
          rw [ContinuousLinearEquiv.apply_symm_apply]; exact hev_Φ
        exact hc.eventually hev_y
      have hΦy_eq : Φ y = ((E.Ψ ∘ Tmap) ∘ g_loc) y := hev_Φ.self_of_nhds
      refine ⟨hres.1.congr_of_eventuallyEq hev_euc, ?_⟩
      have hev_c : (chartAt Euc4 (Φ y) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 y)]
          (chartAt Euc4 (((E.Ψ ∘ Tmap) ∘ g_loc) y) ∘ (((E.Ψ ∘ Tmap) ∘ g_loc) ∘ oaiEuc4ToComplex_A9)) := by
        rw [hΦy_eq]
        exact hev_euc.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      exact hres.2
  have hΦ_chart : ∀ x ∈ e_r.source, Φ (chart x) = E.Ψ x := fun x hx => by
    change E.Ψ (e_r.symm (chart x)) = E.Ψ x
    rw [← congrFun he_eq x, e_r.left_inv hx]
  refine ⟨W_r, Φ, hWr_open, ?_, ?_, fun y hy => (hreg y hy).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FramedSurface.image_eq]; exact himg_sub
  · intro q hq
    have hy : oaiEuc4ToComplex_A9 q ∈ W_r := hq
    have h := (hreg (oaiEuc4ToComplex_A9 q) hy).1
    simpa using h.contMDiffWithinAt
  · rw [FramedSurface.image_eq]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    rw [hΦ_chart x₁ (hzero_src hx₁), hΦ_chart x₂ (hzero_src hx₂)] at hEq
    rw [E.injOn_zeroSection hx₁ hx₂ hEq]
  · intro x hx; exact hΦ_chart x (hzero_src hx)
  · rw [FramedSurface.image_eq]
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hΦ_chart x (hzero_src hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨chart x, ⟨x, hx, rfl⟩, hΦ_chart x (hzero_src hx)⟩
  · -- `Φ ∘ r.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C.thickenedBase`
    have hcont : ContinuousOn C.thickenedBase (C.planeChartSource ×ˢ univ) :=
      (C.diffeoOn_planeInclusion.cont).prodMap continuousOn_id
    have hopen : IsOpen ((C.planeChartSource ×ˢ (univ : Set ℂ)) ∩ C.thickenedBase ⁻¹' e_r.source) :=
      hcont.isOpen_inter_preimage (C.open_planeChartSource.prod isOpen_univ) e_r.open_source
    have hsub : attachingCircle ⊆ (C.planeChartSource ×ˢ (univ : Set ℂ)) ∩ C.thickenedBase ⁻¹' e_r.source := by
      rintro ⟨z, w⟩ hp
      have hz : z ∈ unitCircleSet := by
        rw [attachingCircle_iff] at hp; exact mem_unitCircleSet.mpr hp.1
      have hw : w = 0 := (attachingCircle_iff.mp hp).2
      refine ⟨⟨C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz), trivial⟩, ?_⟩
      rw [mem_preimage]
      exact hzero_src (C.thickenedBase_mapsTo_zeroSection (by subst hw; exact hp))
    exact Filter.eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun q hq => hΦ_chart _ hq.2
  · intro j f
    let p_j := oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos scale hs0 j
    have hp_j : p_j ∈ C.sites := ⟨j, rfl⟩
    have hdif := C.outletChart_diffeoOn f hp_j (smoothTwists p_j hp_j f)
    have hev : ∀ x ∈ attachingCircle,
        ∀ᶠ q in 𝓝 x, C.outletChart p_j f (twists p_j f) q ∈ e_r.source := fun x hx =>
      (hdif.localDiffeoAt x hx).smoothAt.continuousAt.eventually
        (e_r.open_source.mem_nhds (hzero_src (C.outletChart_maps f hp_j hx)))
    rw [EventuallyEq, eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [hev x hx] with q hq
    exact hΦ_chart _ hq

/-! ## Section 4 — Construction Theorem `exists_intrinsic_oai_stage_embedding_A9` -/

set_option maxHeartbeats 800000 in
/-- **Main Intrinsic Stage Realization Theorem**:
Realizes ANY `S : SmoothModelSurfaceStage4D b` on ANY smooth 4-manifold `M` as an
`IntrinsicOAIStageEmbedding_A9` over `C = oaiHandleSites_scaled_A9 g hg scale`. -/
theorem exists_intrinsic_oai_stage_embedding_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (scale : ℝ) (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2)
    (reflBase : Bool)
    {G_outer : ℂ → ℂ}
    (hG_cd : ContDiffOn ℝ ∞ G_outer {z : ℂ | 1 / 4 < ‖z‖})
    (hG_norm : ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖G_outer z‖ = ‖z‖)
    (hG_id : ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖z‖ ≤ 1 / 2 → G_outer z = z)
    (hG_inj : InjOn G_outer {z : ℂ | 1 / 4 < ‖z‖})
    (hG_bij : ∀ z : ℂ, 1 / 4 < ‖z‖ → Function.Bijective (fderiv ℝ G_outer z))
    {R_v : ℝ} (hRv_pos : 0 < R_v)
    {N_norm : ℝ → ℂ → Euc2} {N_in : ℂ → Euc2}
    (hN_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N_norm p.1 p.2) (Set.univ ×ˢ ball 0 R_v))
    (hN_zero : ∀ r : ℝ, N_norm r 0 = 0)
    (hN_in : ∀ r : ℝ, r ≤ 1 / 2 → ∀ w ∈ ball (0 : ℂ) R_v, N_norm r w = N_in w)
    (hN_le1 : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) R_v, ‖N_norm r w‖ ≤ 1)
    (hN_bij : ∀ r : ℝ, ∀ w ∈ ball (0 : ℂ) R_v, Function.Bijective (fderiv ℝ (N_norm r) w)) :
    Nonempty (IntrinsicOAIStageEmbedding_A9 S scale hs0 hs2 reflBase G_outer N_norm N_in) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  have hsr : 0 < scale * punctureRadius g := mul_pos hs0 hr
  let C := oaiHandleSites_scaled_A9 g hg scale hs0 hs2
  let p_site : Fin g → ScaledDisk := oaiHandleSite_scaled_A9 g hg scale hs0
  let Q_base : Euc2 ≃ₗᵢ[ℝ] Euc2 := if reflBase then euc2Refl1_A9 else LinearIsometryEquiv.refl ℝ Euc2
  have hQ_eq : (⇑Q_base : Euc2 → Euc2) = if reflBase then ⇑euc2Refl1_A9 else id := by
    dsimp [Q_base]; cases reflBase <;> rfl
  have hQ_cd : ContDiff ℝ ∞ (⇑Q_base : Euc2 → Euc2) := by
    dsimp [Q_base]; cases reflBase
    · exact (LinearIsometryEquiv.refl ℝ Euc2).toContinuousLinearEquiv.contDiff
    · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff
  have hQ_cent (k : Fin g) : Q_base (punctureCenter g k) = punctureCenter g k := by
    dsimp [Q_base]; cases reflBase
    · rfl
    · exact euc2Refl1_A9_punctureCenter g k
  -- Step 1: Global extended-annulus base reparametrization `ψ` and per-handle seam gluings `F_j`:
  obtain ⟨ψ, hψ_fix, hψ_map, hψ_unit, hψ_punc, hψ_sph, hψ_158⟩ :=
    exists_oaiHandleSites_scaledReparam_A9 g hg hs0 hs2
  choose oriPos H_pos δ_seam ε_hi W_j F_j hH_cd hH_pos hH_per
    hδ0 hδ8 hδlo hε0 hεhi hWj_o hK_Wj hFj_cd hFj_bij hFj_inj hFj_in hFj_out hFj_core hFj_out_base using
    fun j : Fin g => exists_stage_seam_glued_A9 S reflBase j
  -- Step 2: Global extension `G_ext : ℂ → ℂ` of `G_outer` fixing `{‖z‖ ≤ 1/2}`:
  let G_ext : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 / 2 then z else G_outer z
  have hGext_eq_id : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → G_ext z = z := fun z hz => by
    simp only [G_ext, hz, ↓reduceIte]
  have hGext_eq_outer : ∀ z : ℂ, 1 / 4 < ‖z‖ → G_ext z = G_outer z := fun z hz => by
    by_cases h : ‖z‖ ≤ 1 / 2
    · simp only [G_ext, h, ↓reduceIte]; exact (hG_id z hz h).symm
    · simp only [G_ext, h, ↓reduceIte]
  have hGext_norm : ∀ z : ℂ, ‖G_ext z‖ = ‖z‖ := fun z => by
    by_cases h : ‖z‖ ≤ 1 / 2
    · rw [hGext_eq_id z h]
    · rw [hGext_eq_outer z (by linarith), hG_norm z (by linarith)]
  have hGext_cd : ContDiff ℝ ∞ G_ext := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : ‖z‖ < 1 / 2
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
          fun w (hw : ‖w‖ < 1 / 2) => hGext_eq_id w hw.le)
    · have h14 : 1 / 4 < ‖z‖ := by linarith
      exact (hG_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds h14)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h14)
          fun w (hw : 1 / 4 < ‖w‖) => hGext_eq_outer w hw)
  have hGext_bij : ∀ z : ℂ, Function.Bijective (fderiv ℝ G_ext z) := fun z => by
    by_cases h : ‖z‖ < 1 / 2
    · have hev : G_ext =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
          fun w (hw : ‖w‖ < 1 / 2) => hGext_eq_id w hw.le
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
    · have h14 : 1 / 4 < ‖z‖ := by linarith
      have hev : G_ext =ᶠ[𝓝 z] G_outer :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h14)
          fun w (hw : 1 / 4 < ‖w‖) => hGext_eq_outer w hw
      rw [hev.fderiv_eq]; exact hG_bij z h14
  have hGext_inj : Function.Injective G_ext := by
    intro z₁ z₂ hEq
    have hnm : ‖z₁‖ = ‖z₂‖ := by rw [← hGext_norm z₁, ← hGext_norm z₂, hEq]
    by_cases h1 : ‖z₁‖ ≤ 1 / 2
    · have h2 : ‖z₂‖ ≤ 1 / 2 := by linarith
      rwa [hGext_eq_id z₁ h1, hGext_eq_id z₂ h2] at hEq
    · have h14 : 1 / 4 < ‖z₁‖ := by linarith
      have h24 : 1 / 4 < ‖z₂‖ := by linarith
      rw [hGext_eq_outer z₁ h14, hGext_eq_outer z₂ h24] at hEq
      exact hG_inj h14 h24 hEq
  -- Properties of `N_in`:
  have hNin_zero : N_in 0 = 0 := by rw [← hN_in 0 (by norm_num) 0 (mem_ball_self hRv_pos)]; exact hN_zero 0
  have hNin_cd : ContDiffOn ℝ ∞ N_in (ball 0 R_v) := by
    intro w hw
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ => N_norm 0 q) w :=
      (hN_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).comp w
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun q hq => (hN_in 0 (by norm_num) q hq).symm)).contDiffWithinAt
  have hNin_le1 : ∀ w ∈ ball (0 : ℂ) R_v, ‖N_in w‖ ≤ 1 := fun w hw => by
    rw [← hN_in 0 (by norm_num) w hw]; exact hN_le1 0 w hw
  have hNin_bij : ∀ w ∈ ball (0 : ℂ) R_v, Function.Bijective (fderiv ℝ N_in w) := fun w hw => by
    have hev : N_in =ᶠ[𝓝 w] N_norm 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun q hq => (hN_in 0 (by norm_num) q hq).symm
    rw [hev.fderiv_eq]; exact hN_bij 0 w hw
  -- Step 3: Smooth outer base map `Φ_base_out : ℂ × ℂ → Euc4`:
  let Φ_base_out : ℂ × ℂ → Euc4 := fun p =>
    euc2ProdToEuc4 (Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext p.1))), N_norm ‖p.1‖ p.2)
  have hΦbo_cd : ContDiffOn ℝ ∞ Φ_base_out (Set.univ ×ˢ ball 0 R_v) := by
    intro ⟨z, w⟩ ⟨_, hw⟩
    have hfst : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext p.1)))) (z, w) :=
      hQ_cd.contDiffAt.comp (z, w)
        (ψ.contDiff_toFun.contDiffAt.comp (z, w)
          (oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (z, w)
            (hGext_cd.contDiffAt.comp (z, w) contDiffAt_fst)))
    have hsnd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => N_norm ‖p.1‖ p.2) (z, w) := by
      by_cases hz : ‖z‖ < 1 / 2
      · have hev : (fun p : ℂ × ℂ => N_norm ‖p.1‖ p.2) =ᶠ[𝓝 (z, w)] (fun p : ℂ × ℂ => N_in p.2) := by
          filter_upwards [((isOpen_lt continuous_norm continuous_const).prod isOpen_ball).mem_nhds ⟨hz, hw⟩] with q ⟨hq1, hq2⟩
          exact hN_in ‖q.1‖ hq1.le q.2 hq2
        exact ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hw)).comp (z, w) contDiffAt_snd).congr_of_eventuallyEq hev
      · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hnr : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) (z, w) :=
          (contDiffAt_norm ℝ hz0).comp (z, w) contDiffAt_fst
        exact (hN_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).comp (z, w)
          (hnr.prodMk contDiffAt_snd)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (z, w) (hfst.prodMk hsnd)).contDiffWithinAt
  have hΦbo_bij : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) R_v, Function.Bijective (fderiv ℝ (Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨_, hw⟩
    -- Prove `fderiv ℝ Φ_base_out (z, w)` is bijective (block lower-triangular in `(z, w)`!):
    let F1 : ℂ → Euc2 := fun u => Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext u)))
    have hF1_cd : ContDiff ℝ ∞ F1 :=
      hQ_cd.comp (ψ.contDiff_toFun.comp (oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.comp hGext_cd))
    have hF1_bij : Function.Bijective (fderiv ℝ F1 z) := by
      have h1 : DifferentiableAt ℝ G_ext z := hGext_cd.differentiable (by decide) z
      have h2 : DifferentiableAt ℝ (⇑oaiEuc2Iso.symm) (G_ext z) := oaiEuc2Iso.symm.toContinuousLinearEquiv.differentiableAt
      have h3 : DifferentiableAt ℝ ψ.toEquiv (oaiEuc2Iso.symm (G_ext z)) := ψ.contDiff_toFun.differentiable (by decide) _
      have h4 : DifferentiableAt ℝ (⇑Q_base) (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))) := hQ_cd.differentiable (by decide) _
      have hψ_bij : Function.Bijective (fderiv ℝ ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))) := by
        have hcomp : (ψ.toEquiv.symm ∘ ψ.toEquiv) =ᶠ[𝓝 (oaiEuc2Iso.symm (G_ext z))] id :=
          Eventually.of_forall fun u => ψ.toEquiv.symm_apply_apply u
        have hfd := hcomp.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp _ (ψ.contDiff_invFun.differentiable (by decide) _) h3, fderiv_id] at hfd
        have hi : Function.Injective (fderiv ℝ ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))) := fun u v huv => by
          have ha (x : Euc2) : fderiv ℝ ψ.toEquiv.symm _ (fderiv ℝ ψ.toEquiv _ x) = x :=
            congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hfd
          rw [← ha u, ← ha v, huv]
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
      have hQ_bij : Function.Bijective (fderiv ℝ (⇑Q_base) (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z)))) := by
        have hfd : fderiv ℝ (⇑Q_base) (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))) =
            Q_base.toContinuousLinearEquiv.toContinuousLinearMap :=
          Q_base.toContinuousLinearEquiv.hasFDerivAt.fderiv
        rw [hfd]; exact Q_base.toContinuousLinearEquiv.bijective
      have hoai_bij : Function.Bijective (fderiv ℝ (⇑oaiEuc2Iso.symm) (G_ext z)) := by
        have hfd : fderiv ℝ (⇑oaiEuc2Iso.symm) (G_ext z) =
            oaiEuc2Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
          oaiEuc2Iso.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
        rw [hfd]; exact oaiEuc2Iso.symm.toContinuousLinearEquiv.bijective
      change Function.Bijective (fderiv ℝ ((⇑Q_base) ∘ (ψ.toEquiv ∘ ((⇑oaiEuc2Iso.symm) ∘ G_ext))) z)
      rw [fderiv_comp z h4 (h3.comp z (h2.comp z h1)), fderiv_comp z h3 (h2.comp z h1), fderiv_comp z h2 h1]
      exact ((hQ_bij.comp hψ_bij).comp hoai_bij).comp (hGext_bij z)
    have hΦ_diff : DifferentiableAt ℝ Φ_base_out (z, w) :=
      (hΦbo_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hw⟩)).differentiableAt (by simp)
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ_base_out (z, w)) := by
      have hi : Function.Injective (fderiv ℝ Φ_base_out (z, w)) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨dz, dw⟩ h0
        -- First component of `fderiv ℝ Φ_base_out (z, w) (dz, dw)` is `fderiv ℝ F1 z dz`:
        have hfst_eq : euc4FstCLM (fderiv ℝ Φ_base_out (z, w) (dz, dw)) = fderiv ℝ F1 z dz := by
          have h1 : (euc4FstCLM ∘ Φ_base_out) = F1 ∘ ⇑(ContinuousLinearMap.fst ℝ ℂ ℂ) := funext fun q => by
            simp [Φ_base_out, F1, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hd1 := (euc4FstCLM.hasFDerivAt.comp (z, w) hΦ_diff.hasFDerivAt).fderiv
          have hd2 := ((hF1_cd.differentiable (by decide) z).hasFDerivAt.comp (z, w)
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).fderiv
          have heq : fderiv ℝ (euc4FstCLM ∘ Φ_base_out) (z, w) =
              fderiv ℝ (F1 ∘ ⇑(ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, w) := by rw [h1]
          rw [hd1, hd2] at heq
          exact congrArg (fun L : complexTwoSpace →L[ℝ] Euc2 => L (dz, dw)) heq
        have hdz0 : dz = 0 := hF1_bij.1 (by rw [← hfst_eq, h0, map_zero, map_zero])
        -- With `dz = 0`, second component is `fderiv ℝ (N_norm ‖z‖) w dw`:
        have hsnd_eq : euc4SndCLM (fderiv ℝ Φ_base_out (z, w) (0, dw)) = fderiv ℝ (N_norm ‖z‖) w dw := by
          let incl : ℂ → complexTwoSpace := fun q => (z, q)
          have hincl_d : HasFDerivAt incl (ContinuousLinearMap.inr ℝ ℂ ℂ) w :=
            (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
          have hcomp : euc4SndCLM ∘ Φ_base_out ∘ incl = N_norm ‖z‖ := funext fun q => by
            simp [Φ_base_out, incl, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hd := (euc4SndCLM.hasFDerivAt.comp w (hΦ_diff.hasFDerivAt.comp w hincl_d)).fderiv
          rw [hcomp] at hd
          have h2 := congrArg (fun L : ℂ →L[ℝ] Euc2 => L dw) hd.symm
          simpa using h2
        rw [hdz0] at h0
        have hdw0 : dw = 0 := (hN_bij ‖z‖ w hw).1 (by rw [← hsnd_eq, h0, map_zero, map_zero])
        exact Prod.ext hdz0 hdw0
      have hfr : Module.finrank ℝ complexTwoSpace = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hi⟩
    have hd_euc := oaiEuc4ToComplex_A9.differentiableAt (x := oaiComplexToEuc4_A9 (z, w))
    have hd_Φ : DifferentiableAt ℝ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))) := by simpa using hΦ_diff
    rw [fderiv_comp _ hd_Φ hd_euc, oaiEuc4ToComplex_A9.fderiv]
    exact (by simpa using hΦ_bij : Function.Bijective (fderiv ℝ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))))).comp
      oaiEuc4ToComplex_A9.bijective
  -- Step 4: Choose `R_dom ∈ (0, R_v]` and open `O_base ⊇ C.puncturedDisk` so ALL pieces stay inside their open domains!
  -- First, check that on `C.puncturedDisk`, `Φ_base_out (z, 0) ∈ handleToEuc4 '' puncturedDiscBase g hg ⊆ S.baseOpenDom`!
  have hKbase_mem : ∀ z ∈ C.puncturedDisk, Φ_base_out (z, 0) ∈ handleToEuc4 '' puncturedDiscBase g hg := by
    intro z hz
    have hz_u : oaiEuc2Iso (oaiEuc2Iso.symm z) = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hz_u, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff] at hz
    have hnorm_g : ‖oaiEuc2Iso.symm (G_ext z)‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map, hGext_norm, ← hz_u, LinearIsometryEquiv.norm_map]; exact hz.1
    have hψ_le1 : ‖Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z)))‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact (hψ_unit _).mpr hnorm_g
    refine ⟨(⟨Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))), mem_closedBall_zero_iff.mpr hψ_le1⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), ?_, by simp [Φ_base_out, hN_zero, handleToEuc4]⟩
    intro j
    change punctureRadius g ≤ ‖Q_base (ψ.toEquiv (oaiEuc2Iso.symm (G_ext z))) - punctureCenter g j‖
    conv_rhs => rw [← hQ_cent j]
    rw [← map_sub, LinearIsometryEquiv.norm_map, hψ_punc j]
    by_cases h12 : ‖z‖ ≤ 1 / 2
    · rw [hGext_eq_id z h12]; exact hz.2 j
    · -- `‖G_ext z‖ = ‖z‖ > 1/2`, while `‖punctureCenter g j‖ + scale * punctureRadius g < 1/4`!
      have hc := punctureCenter_norm_add_radius_lt_quarter hg j
      have htri : ‖oaiEuc2Iso.symm (G_ext z)‖ ≤ ‖oaiEuc2Iso.symm (G_ext z) - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
        have h1 : oaiEuc2Iso.symm (G_ext z) = (oaiEuc2Iso.symm (G_ext z) - punctureCenter g j) + punctureCenter g j := by abel
        conv_lhs => rw [h1]
        exact norm_add_le _ _
      rw [LinearIsometryEquiv.norm_map, hGext_norm] at htri
      nlinarith
  -- Compact tube lemma on `C.puncturedDisk ×ˢ {0} ⊆ (C.planeChartSource ×ˢ ball 0 R_v) ∩ Φ_base_out ⁻¹' S.baseOpenDom`!
  let U_bo : Set (ℂ × ℂ) := (C.planeChartSource ×ˢ ball 0 R_v) ∩ Φ_base_out ⁻¹' S.baseOpenDom
  have hUbo_open : IsOpen U_bo :=
    (hΦbo_cd.continuousOn.mono (by exact fun _ h => ⟨trivial, h.2⟩)).isOpen_inter_preimage
      (C.open_planeChartSource.prod isOpen_ball) S.isOpen_baseOpenDom
  have hK_Ubo : C.puncturedDisk ×ˢ ({0} : Set ℂ) ⊆ U_bo := by
    rintro ⟨z, w⟩ ⟨hz, rfl⟩
    exact ⟨⟨C.puncturedDisk_subset_chart hz, mem_ball_self hRv_pos⟩, S.base_subset_dom (hKbase_mem z hz)⟩
  obtain ⟨O_base0, O_w0, hOb0_o, hOw0_o, hK_Ob0, h0_Ow0, hprod_Ubo⟩ :=
    generalized_tube_lemma C.isCompact_puncturedDisk isCompact_singleton hUbo_open hK_Ubo
  obtain ⟨R_dom, hRdom_pos, hBall_Ow0⟩ := Metric.isOpen_iff.mp hOw0_o 0 (h0_Ow0 rfl)
  let R_fin : ℝ := min R_dom R_v
  have hRfin_pos : 0 < R_fin := lt_min hRdom_pos hRv_pos
  have hRfin_le_Rv : R_fin ≤ R_v := min_le_right _ _
  have hBall_Rfin_sub_Ow0 : ball (0 : ℂ) R_fin ⊆ O_w0 :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hBall_Ow0
  -- Intersect `O_base0` with `C.planeChartSource` so `O_base ⊆ C.planeChartSource`:
  let O_base : Set ℂ := O_base0 ∩ C.planeChartSource
  have hOb_open : IsOpen O_base := hOb0_o.inter C.open_planeChartSource
  have hK_Ob : C.puncturedDisk ⊆ O_base := fun z hz => ⟨hK_Ob0 hz, C.puncturedDisk_subset_chart hz⟩
  have hOb_sub : O_base ⊆ C.planeChartSource := inter_subset_right
  have hOb_Ubo : O_base ×ˢ ball (0 : ℂ) R_fin ⊆ U_bo :=
    fun p hp => hprod_Ubo ⟨hp.1.1, hBall_Rfin_sub_Ow0 hp.2⟩
  -- Define `O_tor := (diskInTorus '' closedDisk (8/15))ᶜ` (open, contains `puncturedTorus`, `⊆ torusChartSource`,
  -- AND `diskInTorus (sphereInversion x) ∈ O_tor ↔ ‖x‖ < 15/8`!):
  let O_tor : Set twoTorus := (diskInTorus '' closedDisk (8 / 15 : ℝ))ᶜ
  have hOtor_open : IsOpen O_tor :=
    ((isCompact_closedDisk (8 / 15 : ℝ)).image continuous_diskInTorus).isClosed.isOpen_compl
  have hPtor_Otor : puncturedTorus ⊆ O_tor := compl_subset_compl.mpr
    (image_mono (closedBall_subset_ball (by norm_num : (8 / 15 : ℝ) < 1)))
  have hOtor_chart : O_tor ⊆ torusChartSource := compl_subset_compl.mpr
    (image_mono (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 8 / 15)))
  have hOtor_diskInTorus : ∀ {y : ℂ}, ‖y‖ ≤ 2 → (diskInTorus y ∈ O_tor ↔ 8 / 15 < ‖y‖) := fun {y} hy => by
    refine ⟨fun h => lt_of_not_ge fun hle => h ⟨y, closedDisk_mem.mpr hle, rfl⟩, fun hlt ⟨z, hz, hEq⟩ => ?_⟩
    have hz2 : ‖z‖ ≤ 2 := (closedDisk_mem.mp hz).trans (by norm_num)
    cases diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr hz2) (closedDisk_mem.mpr hy) hEq
    exact hlt.not_ge (closedDisk_mem.mp hz)
  -- Step 5: Define `Ψ_base : ℂ × ℂ → M` and `Ψ_tor : Fin g → twoTorus × ℂ → M`!
  -- For `z ∈ C.planeChartSource`, at most one `j` has `‖(p_site j).inverse.parametrize z‖ ≤ 2`:
  have hsite_uniq : ∀ {z : ℂ} {j₁ j₂ : Fin g},
      ‖(p_site j₁).inverse.parametrize z‖ ≤ 2 → ‖(p_site j₂).inverse.parametrize z‖ ≤ 2 → j₁ = j₂ := by
    intro z j₁ j₂ h1 h2
    have hm1 : z ∈ (p_site j₁).doubleDisk := ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h1)
    have hm2 : z ∈ (p_site j₂).doubleDisk := ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h2)
    have hpeq := C.doubleDisk_eq ⟨j₁, rfl⟩ ⟨j₂, rfl⟩ hm1 hm2
    exact oaiHandleSite_scaled_A9_injective g hg scale hs0 hpeq
  let Ψ_base : ℂ × ℂ → M := fun p =>
    if h : ∃ j : Fin g, ‖(p_site j).inverse.parametrize p.1‖ < 15 / 8 then
      let j := Classical.choose h
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize p.1), N_in p.2))
    else
      S.baseMap (Φ_base_out p)
  let Ψ_tor : Fin g → twoTorus × ℂ → M := fun j p =>
    if h : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = p.1 then
      let y := Classical.choose h
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in p.2))
    else
      S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) p.1).1.1
        (torusBridgeSigned_A9 (oriPos j) p.1).2.1 (N_in p.2))
  -- Exact evaluation formulas for `Ψ_base` and `Ψ_tor`:
  have hΨbase_near : ∀ (j : Fin g) (z w : ℂ), ‖(p_site j).inverse.parametrize z‖ < 15 / 8 →
      Ψ_base (z, w) = F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in w)) := by
    intro j z w hj
    have hex : ∃ k : Fin g, ‖(p_site k).inverse.parametrize z‖ < 15 / 8 := ⟨j, hj⟩
    simp only [Ψ_base, hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j :=
      hsite_uniq ((Classical.choose_spec hex).le.trans (by norm_num)) (hj.le.trans (by norm_num))
    rw [hjeq]
  have hΨbase_far : ∀ (z w : ℂ), (∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖) →
      Ψ_base (z, w) = S.baseMap (Φ_base_out (z, w)) := by
    intro z w hfar
    have hnot : ¬ ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8 := by
      rintro ⟨j, hj⟩; exact (hfar j).not_gt hj
    simp only [Ψ_base, hnot, ↓reduceDIte]
  -- Key overlap equality for `Ψ_base`: when `max (7/4) (1 + ε_hi j) < ‖x‖ < 15/8` and `w ∈ ball 0 R_v`,
  -- BOTH branches of `Ψ_base` equal `S.baseMap (Φ_base_out (z, w))`!
  have hΨbase_overlap : ∀ (j : Fin g) (z w : ℂ), w ∈ ball 0 R_v →
      max (7 / 4 : ℝ) (1 + ε_hi j) ≤ ‖(p_site j).inverse.parametrize z‖ →
      ‖(p_site j).inverse.parametrize z‖ ≤ 15 / 8 →
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in w)) =
        S.baseMap (Φ_base_out (z, w)) := by
    intro j z w hw hlo hhi
    let x : Euc2 := oaiEuc2Iso.symm ((p_site j).inverse.parametrize z)
    have hx_norm : ‖x‖ = ‖(p_site j).inverse.parametrize z‖ := LinearIsometryEquiv.norm_map _ _
    have hmem_W : euc2ProdToEuc4 (x, N_in w) ∈ W_j j :=
      hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; linarith [le_max_left (7 / 4 : ℝ) (1 + ε_hi j)],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; exact hhi,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hw⟩
    rw [hFj_out j _ hmem_W (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; exact (le_max_right _ _).trans hlo)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [circleCollarIso_A9_eq_id (by rw [LinearIsometryEquiv.norm_map, hx_norm]; exact (le_max_left _ _).trans hlo),
      LinearIsometryEquiv.symm_apply_apply]
    -- Show `‖z‖ < 1/4 < 1/2`, `G_ext z = z`, `N_norm ‖z‖ w = N_in w`, and `ψ (oaiEuc2Iso.symm z) = c j + r • x`!
    have hz_eq : oaiEuc2Iso.symm z = punctureCenter g j + (scale * punctureRadius g) • x := by
      have h1 : (p_site j).parametrize (oaiEuc2Iso x) = z := by
        dsimp [x]; rw [LinearIsometryEquiv.apply_symm_apply, ScaledDisk.parametrize_op]
      rw [oaiHandleSite_scaled_A9_parametrize] at h1
      exact oaiEuc2Iso.injective (by rw [oaiEuc2Iso.apply_symm_apply, ← h1])
    have hz_norm_lt : ‖z‖ < 1 / 2 := by
      have hc := punctureCenter_norm_add_radius_lt_quarter hg j
      have htri : ‖oaiEuc2Iso.symm z‖ ≤ ‖punctureCenter g j‖ + (scale * punctureRadius g) * ‖x‖ := by
        rw [hz_eq]
        calc ‖punctureCenter g j + (scale * punctureRadius g) • x‖
            ≤ ‖punctureCenter g j‖ + ‖(scale * punctureRadius g) • x‖ := norm_add_le _ _
          _ = ‖punctureCenter g j‖ + (scale * punctureRadius g) * ‖x‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsr]
      rw [LinearIsometryEquiv.norm_map] at htri
      have hx158 : ‖x‖ ≤ 15 / 8 := by linarith
      nlinarith
    dsimp only [Φ_base_out]
    rw [hGext_eq_id z hz_norm_lt.le, hN_in ‖z‖ hz_norm_lt.le w hw, hz_eq,
      hψ_map j x (by linarith), hQ_eq]
  have hΨtor_near : ∀ (j : Fin g) (y w : ℂ), 8 / 15 < ‖y‖ → ‖y‖ < 2 →
      Ψ_tor j (diskInTorus y, w) = F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w)) := by
    intro j y w hlo hhi
    have hex : ∃ y' : ℂ, 8 / 15 < ‖y'‖ ∧ ‖y'‖ < 2 ∧ diskInTorus y' = diskInTorus y := ⟨y, hlo, hhi, rfl⟩
    simp only [Ψ_tor, hex, ↓reduceDIte]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
    have hyeq : Classical.choose hex = y :=
      diffeoOn_diskInTorus.injOn (closedDisk_mem.mpr h2.le) (closedDisk_mem.mpr hhi.le) h3
    rw [hyeq]
  have hΨtor_far : ∀ (j : Fin g) (q : twoTorus) (w : ℂ), q ∈ O_tor →
      q ∉ diskInTorus '' ball 0 2 →
      Ψ_tor j (q, w) = S.torusMap j (torusThickMap
        (torusBridgeSigned_A9 (oriPos j) q).1.1 (torusBridgeSigned_A9 (oriPos j) q).2.1 (N_in w)) := by
    intro j q w _ hnot
    have hn : ¬ ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q := by
      rintro ⟨y, _, hy2, hyEq⟩; exact hnot ⟨y, mem_ball_zero_iff.mpr hy2, hyEq⟩
    simp only [Ψ_tor, hn, ↓reduceDIte]
  have hΨtor_overlap : ∀ (j : Fin g) (y w : ℂ), w ∈ ball 0 R_v →
      1 / (1 - 2 * δ_seam j) ≤ ‖y‖ → ‖y‖ ≤ 2 →
      F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w)) =
        S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).1.1
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus y)).2.1 (N_in w)) := by
    intro j y w hw hlo hhi
    have hypos : 0 < ‖y‖ := by linarith [div_pos zero_lt_one (show 0 < 1 - 2 * δ_seam j by linarith [hδlo j])]
    have hinv_lo : 1 / 2 ≤ ‖sphereInversion y‖ := by
      rw [norm_inversion, le_inv_comm₀ (by norm_num) hypos]; linarith
    have hinv_hi : ‖sphereInversion y‖ ≤ 1 - 2 * δ_seam j := by
      rw [norm_inversion, inv_le_comm₀ hypos (by linarith [hδlo j])]; simpa [one_div] using hlo
    have hmem_W : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in w) ∈ W_j j :=
      hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith [hδ0 j],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hw⟩
    rw [hFj_in j _ hmem_W (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_hi)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply, inversion_inversion]
  -- Exact agreement between `Ψ_base` and `Ψ_tor` on ALL overlap points of `O_base` and `O_tor`!
  have hΨ_overlap : ∀ (j : Fin g) (z : ℂ) (q : twoTorus) (w : ℂ),
      z ∈ O_base → q ∈ O_tor → C.planeInclusion z = C.torusInclusion (p_site j) q →
      Ψ_base (z, w) = Ψ_tor j (q, w) := by
    intro j z q w hzO hqO hEq
    obtain ⟨x, hx_ann, rfl, rfl⟩ := C.exists_seam_coordinates ⟨j, rfl⟩ (hOb_sub hzO) (hOtor_chart hqO) hEq
    have hinv_norm_le : ‖sphereInversion x‖ ≤ 2 := (inversion_mem_openSeamAnnulus hx_ann).2.le
    have hinv_gt : 8 / 15 < ‖sphereInversion x‖ := (hOtor_diskInTorus hinv_norm_le).mp hqO
    have hx_lt : ‖x‖ < 15 / 8 := by
      have hxpos : 0 < ‖x‖ := by linarith [hx_ann.1]
      rw [norm_inversion, lt_inv_comm₀ (by norm_num) hxpos] at hinv_gt; linarith
    have hinv_lt : ‖sphereInversion x‖ < 2 := (inversion_mem_openSeamAnnulus hx_ann).2
    rw [hΨbase_near j ((p_site j).parametrize x) w (by rw [ScaledDisk.op_parametrize]; exact hx_lt),
      hΨtor_near j (sphereInversion x) w hinv_gt hinv_lt,
      ScaledDisk.op_parametrize, inversion_inversion]
  -- Step 6: Define `Ψ : C.ambientSurface × ℂ → M`!
  let Ψ : C.ambientSurface × ℂ → M := fun p =>
    if h1 : ∃ z ∈ O_base, C.planeInclusion z = p.1 then
      Ψ_base (Classical.choose h1, p.2)
    else if h2 : ∃ j : Fin g, ∃ q ∈ O_tor, C.torusInclusion (p_site j) q = p.1 then
      let j := Classical.choose h2
      Ψ_tor j (Classical.choose (Classical.choose_spec h2), p.2)
    else
      S.baseMap (euc2ProdToEuc4 (0, 0))
  have hΨ_on_base : ∀ z ∈ O_base, ∀ w : ℂ, Ψ (C.planeInclusion z, w) = Ψ_base (z, w) := by
    intro z hz w
    have h1 : ∃ z' ∈ O_base, C.planeInclusion z' = C.planeInclusion z := ⟨z, hz, rfl⟩
    simp only [Ψ, h1, ↓reduceDIte]
    obtain ⟨hz', hEq⟩ := Classical.choose_spec h1
    rw [C.diffeoOn_planeInclusion.injOn (hOb_sub hz') (hOb_sub hz) hEq]
  have hΨ_on_tor : ∀ (j : Fin g), ∀ q ∈ O_tor, ∀ w : ℂ, Ψ (C.torusInclusion (p_site j) q, w) = Ψ_tor j (q, w) := by
    intro j q hq w
    by_cases h1 : ∃ z ∈ O_base, C.planeInclusion z = C.torusInclusion (p_site j) q
    · simp only [Ψ, h1, ↓reduceDIte]
      obtain ⟨hzO, hEq⟩ := Classical.choose_spec h1
      exact hΨ_overlap j _ q w hzO hq hEq
    · have h2 : ∃ k : Fin g, ∃ q' ∈ O_tor, C.torusInclusion (p_site k) q' = C.torusInclusion (p_site j) q :=
        ⟨j, q, hq, rfl⟩
      simp only [Ψ, h1, h2, ↓reduceDIte]
      obtain ⟨hq', hEq⟩ := Classical.choose_spec (Classical.choose_spec h2)
      obtain ⟨hp_eq, hq_eq⟩ := C.torusInclusion_eq ⟨Classical.choose h2, rfl⟩ ⟨j, rfl⟩ (hOtor_chart hq') (hOtor_chart hq) hEq
      have hjeq : Classical.choose h2 = j := oaiHandleSite_scaled_A9_injective g hg scale hs0 hp_eq
      exact congrArg₂ Ψ_tor hjeq (Prod.ext hq_eq rfl)
  -- Step 7: Verify smoothness & bijective `fderiv` on `O_base ×ˢ ball 0 R_fin` and `(torusParam ⁻¹' O_tor) ×ˢ ball 0 R_fin`!
  have hbase_reg : ∀ p ∈ O_base ×ˢ ball (0 : ℂ) R_fin,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (C.thickenedBase p)) ∘
        ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    rintro ⟨z, w⟩ ⟨hzO, hwR⟩
    have hwRv : w ∈ ball (0 : ℂ) R_v := Metric.ball_subset_ball hRfin_le_Rv hwR
    -- Either `∃ j, ‖(p_site j).inverse.parametrize z‖ < 15/8` (open!), OR `∀ j, max (7/4) (1 + ε_hi j) < ‖(p_site j).inverse.parametrize z‖` (open!)!
    by_cases hnear : ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8
    · obtain ⟨j, hj⟩ := hnear
      have hgt12 : 1 / 2 < ‖(p_site j).inverse.parametrize z‖ := by
        have h1 := (C.mem_planeChartSource_iff (show p_site j ∈ C.sites from ⟨j, rfl⟩)
          (hj.le.trans (by norm_num))).mp (by rw [ScaledDisk.parametrize_op]; exact hOb_sub hzO)
        exact h1
      let A_j : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1), N_in (oaiEuc4ToComplex_A9 q).2)
      let O_j : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
        ((O_base ∩ {u : ℂ | 1 / 2 < ‖(p_site j).inverse.parametrize u‖ ∧ ‖(p_site j).inverse.parametrize u‖ < 15 / 8}) ×ˢ
          ball 0 R_fin)
      have hOj_open : IsOpen O_j := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((hOb_open.inter ((isOpen_lt continuous_const (continuous_norm.comp (p_site j).inverse.continuous_parametrize)).inter
          (isOpen_lt (continuous_norm.comp (p_site j).inverse.continuous_parametrize) continuous_const))).prod isOpen_ball)
      have hp_Oj : oaiComplexToEuc4_A9 (z, w) ∈ O_j := by
        simp only [O_j, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨⟨hzO, hgt12, hj⟩, hwR⟩
      have hev : ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))] (F_j j ∘ A_j) := by
        filter_upwards [hOj_open.mem_nhds hp_Oj] with q hq
        change Ψ (C.planeInclusion (oaiEuc4ToComplex_A9 q).1, (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_base _ hq.1.1 _, hΨbase_near j _ _ hq.1.2.2]; rfl
      have hAj_mem : A_j (oaiComplexToEuc4_A9 (z, w)) ∈ W_j j := by
        refine hK_Wj j ?_
        dsimp only [A_j]; rw [ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hgt12.le,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj.le,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hwRv⟩
      have hAj_cd : ContDiffAt ℝ ∞ A_j (oaiComplexToEuc4_A9 (z, w)) := by
        have hlin : ContDiff ℝ ∞ (fun q : Euc4 => oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1)) := by
          have heq : (fun q : Euc4 => oaiEuc2Iso.symm ((p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1)) =
              fun q : Euc4 => oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) +
                (p_site j).radius⁻¹ • (euc4ToEuc2Prod q).1 := funext fun q => by
            change oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center + (p_site j).radius⁻¹ • oaiEuc2Iso (euc4ToEuc2Prod q).1) = _
            rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]
          rw [heq]
          exact contDiff_const.add (euc4FstCLM.contDiff.const_smul _)
        have hN_at : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (z, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (z, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hlin.contDiffAt.prodMk hN_at)
      have hAj_bij : Function.Bijective (fderiv ℝ A_j (oaiComplexToEuc4_A9 (z, w))) := by
        -- `A_j q = (const + r⁻¹ • q.1, N_in (oaiEuc2Iso q.2))`: product of two bijective 2D maps!
        have hAj_form : A_j = fun q : Euc4 =>
            euc2ProdToEuc4 (oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) + (p_site j).radius⁻¹ • euc4FstCLM q,
              N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2)) := funext fun q => by
          dsimp only [A_j]; congr 1
          change (oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center + (p_site j).radius⁻¹ • oaiEuc2Iso (euc4ToEuc2Prod q).1), _) = _
          rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]; rfl
        have h1_d : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso.symm (-(p_site j).radius⁻¹ • (p_site j).center) + (p_site j).radius⁻¹ • euc4FstCLM q)
            ((p_site j).radius⁻¹ • euc4FstCLM) (oaiComplexToEuc4_A9 (z, w)) :=
          (euc4FstCLM.hasFDerivAt.const_smul (p_site j).radius⁻¹).const_add _
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2))
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (z, w)) := by
          have ha : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso (euc4ToEuc2Prod q).2)
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM) (oaiComplexToEuc4_A9 (z, w)) :=
            oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp _ euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (z, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (z, w)) ha
        have hfd : fderiv ℝ A_j (oaiComplexToEuc4_A9 (z, w)) =
            euc2ProdToEuc4CLM.comp (((p_site j).radius⁻¹ • euc4FstCLM).prod
              ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) := by
          rw [hAj_form]; exact (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (h1_d.prodMk h2_d)).fderiv
        rw [hfd]
        have hi : Function.Injective (euc2ProdToEuc4CLM.comp (((p_site j).radius⁻¹ • euc4FstCLM).prod
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM)))) := by
          intro u v huv
          have hp := congrArg euc4ToEuc2Prod huv
          change euc4ToEuc2Prod (euc2ProdToEuc4 ((p_site j).radius⁻¹ • (euc4ToEuc2Prod u).1, fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod u).2))) =
            euc4ToEuc2Prod (euc2ProdToEuc4 ((p_site j).radius⁻¹ • (euc4ToEuc2Prod v).1, fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod v).2))) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          apply euc4HomeoEuc2Prod.injective
          exact Prod.ext (smul_right_injective Euc2 (inv_ne_zero (p_site j).radius_pos.ne') hp.1)
            (oaiEuc2Iso.injective ((hNin_bij w hwRv).1 hp.2))
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_j j ∘ A_j) (oaiComplexToEuc4_A9 (z, w)) :=
        ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hAj_mem)).comp _ hAj_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.thickenedBase (z, w)) = F_j j (A_j (oaiComplexToEuc4_A9 (z, w))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.thickenedBase (z, w))) ∘ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          ((chartAt Euc4 (F_j j (A_j (oaiComplexToEuc4_A9 (z, w)))) ∘ F_j j) ∘ A_j) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hAj_cd.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (F_j j (A_j (oaiComplexToEuc4_A9 (z, w)))) ∘ F_j j) (A_j (oaiComplexToEuc4_A9 (z, w))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_j j (A_j (oaiComplexToEuc4_A9 (z, w))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hAj_mem))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp _ hd2 hd1]
      exact (hFj_bij j _ hAj_mem).comp hAj_bij
    · -- Far from every puncture (`∀ j, 15/8 ≤ ‖(p_site j).inverse.parametrize z‖`):
      -- On the open set `{∀ j, max (7/4) (1 + ε_hi j) < ‖(p_site j).inverse.parametrize u‖}`,
      -- `Ψ (C.planeInclusion u, v) = S.baseMap (Φ_base_out (u, v))` identically (using `hΨbase_overlap`)!
      have hfar : ∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖ := fun j => not_lt.mp fun h => hnear ⟨j, h⟩
      let O_far : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
        ((O_base ∩ ⋂ j : Fin g, {u : ℂ | max (7 / 4 : ℝ) (1 + ε_hi j) < ‖(p_site j).inverse.parametrize u‖}) ×ˢ
          ball 0 R_fin)
      have hOfar_open : IsOpen O_far := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
        ((hOb_open.inter (isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const (continuous_norm.comp (p_site j).inverse.continuous_parametrize))).prod isOpen_ball)
      have hp_Ofar : oaiComplexToEuc4_A9 (z, w) ∈ O_far := by
        simp only [O_far, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
        refine ⟨⟨hzO, mem_iInter.mpr fun j => ?_⟩, hwR⟩
        have h1 : max (7 / 4 : ℝ) (1 + ε_hi j) < 15 / 8 := max_lt (by norm_num) (hεhi j)
        exact h1.trans_le (hfar j)
      have hev : ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          (S.baseMap ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) := by
        filter_upwards [hOfar_open.mem_nhds hp_Ofar] with q hq
        change Ψ (C.planeInclusion (oaiEuc4ToComplex_A9 q).1, (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_base _ hq.1.1 _]
        by_cases h1 : ∃ j : Fin g, ‖(p_site j).inverse.parametrize (oaiEuc4ToComplex_A9 q).1‖ < 15 / 8
        · obtain ⟨j, hj⟩ := h1
          rw [hΨbase_near j _ _ hj]
          exact hΨbase_overlap j _ _ (Metric.ball_subset_ball hRfin_le_Rv hq.2)
            (le_of_lt (mem_iInter.mp hq.1.2 j)) hj.le
        · exact hΨbase_far _ _ fun j => not_lt.mp fun h => h1 ⟨j, h⟩
      have hmem_dom : Φ_base_out (z, w) ∈ S.baseOpenDom := (hOb_Ubo ⟨hzO, hwR⟩).2
      have hΦbo_at : ContDiffAt ℝ ∞ (Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)) := by
        have hΦ0 : ContDiffAt ℝ ∞ Φ_base_out (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, w))) := by
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact hΦbo_cd.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hwRv⟩)
        exact hΦ0.comp (oaiComplexToEuc4_A9 (z, w)) oaiEuc4ToComplex_A9.contDiff.contDiffAt
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (S.baseMap ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 (z, w)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
          simpa using S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hmem_dom)
        exact h1.comp _ hΦbo_at.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.thickenedBase (z, w)) = S.baseMap (Φ_base_out (z, w)) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.thickenedBase (z, w))) ∘ ((Ψ ∘ C.thickenedBase) ∘ oaiEuc4ToComplex_A9)) =ᶠ[𝓝 (oaiComplexToEuc4_A9 (z, w))]
          ((chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap) ∘ (Φ_base_out ∘ oaiEuc4ToComplex_A9)) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hΦbo_at.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap)
          ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
        have hbase_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w))) := by
          simpa using S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hmem_dom)
        have hchart_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))))
            (S.baseMap ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)))) := by
          simpa using (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.baseMap (Φ_base_out (z, w)))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
        exact ((hchart_at.comp _ hbase_at).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp (oaiComplexToEuc4_A9 (z, w)) hd2 hd1]
      have hb : Function.Bijective (fderiv ℝ (chartAt Euc4 (S.baseMap (Φ_base_out (z, w))) ∘ S.baseMap)
          ((Φ_base_out ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, w)))) := by
        simpa using S.bij_fderiv_baseMap (Φ_base_out (z, w)) hmem_dom
      exact hb.comp (hΦbo_bij (z, w) ⟨trivial, hwRv⟩)
  -- Torus regularity on `(torusParam ⁻¹' O_tor) ×ˢ ball 0 R_fin`!
  have htor_reg : ∀ (j : Fin g), ∀ p ∈ (torusParam ⁻¹' O_tor) ×ˢ ball (0 : ℂ) R_fin,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 p) ∧
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam p.1), p.2)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 p)) := by
    intro j ⟨u, w⟩ ⟨huO, hwR⟩
    have hwRv : w ∈ ball (0 : ℂ) R_v := Metric.ball_subset_ball hRfin_le_Rv hwR
    have hqO : torusParam u ∈ O_tor := huO
    by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = torusParam u
    · obtain ⟨y, hy1, hy2, hyEq⟩ := hnear
      -- Use the local diffeomorphism `g_y : ℂ → ℂ` with `diskInTorus ∘ g_y = torusParam` near `u`!
      obtain ⟨h_inv, hh_inv⟩ := (localDiffeoAt_diskInTorus y).inverseGerms
      have hld_g : LocalDiffeoAt (h_inv ∘ torusParam) u :=
        (localDiffeoAt_torusParam u).join (hyEq ▸ hh_inv.flip.localDiffeoAt)
      obtain ⟨hg_cd, hg_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_g
      have hg_u : (h_inv ∘ torusParam) u = y := by
        change h_inv (torusParam u) = y; rw [← hyEq]; exact hh_inv.toLeftInverseGerm.leftInverse_apply
      have hdisk_g : ∀ᶠ u' in 𝓝 u, diskInTorus ((h_inv ∘ torusParam) u') = torusParam u' ∧
          8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 := by
        have h1 : ∀ᶠ u' in 𝓝 u, diskInTorus (h_inv (torusParam u')) = torusParam u' :=
          (continuous_torusParam.continuousAt).eventually (hyEq ▸ hh_inv.rightInverseNear)
        have h2 : ∀ᶠ u' in 𝓝 u, 8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 :=
          ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            (by rw [hg_u]; exact ⟨hy1, hy2⟩) |> (hg_cd.continuousAt).eventually
        filter_upwards [h1, h2] with u' ha hb; exact ⟨ha, hb.1, hb.2⟩
      let B_j : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion ((h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1)),
          N_in (oaiEuc4ToComplex_A9 q).2)
      have hev : ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))] (F_j j ∘ B_j) := by
        have h_nhds : ∀ᶠ q in 𝓝 (oaiComplexToEuc4_A9 (u, w)),
            (diskInTorus ((h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1) = torusParam (oaiEuc4ToComplex_A9 q).1 ∧
              8 / 15 < ‖(h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1‖ ∧
              ‖(h_inv ∘ torusParam) (oaiEuc4ToComplex_A9 q).1‖ < 2) ∧
            torusParam (oaiEuc4ToComplex_A9 q).1 ∈ O_tor := by
          have hc1 : ContinuousAt (fun q : Euc4 => (oaiEuc4ToComplex_A9 q).1) (oaiComplexToEuc4_A9 (u, w)) :=
            continuous_fst.continuousAt.comp oaiEuc4ToComplex_A9.continuous.continuousAt
          have hc2 : ContinuousAt (fun q : Euc4 => torusParam (oaiEuc4ToComplex_A9 q).1) (oaiComplexToEuc4_A9 (u, w)) :=
            continuous_torusParam.continuousAt.comp hc1
          have hdg_ev : ∀ᶠ u' in 𝓝 (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).1,
              diskInTorus ((h_inv ∘ torusParam) u') = torusParam u' ∧
                8 / 15 < ‖(h_inv ∘ torusParam) u'‖ ∧ ‖(h_inv ∘ torusParam) u'‖ < 2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hdisk_g
          have hqO_ev : torusParam (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).1 ∈ O_tor := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hqO
          filter_upwards [hc1.eventually hdg_ev, hc2.eventually (hOtor_open.mem_nhds hqO_ev)] with q h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [h_nhds] with q ⟨⟨hdq, h1, h2⟩, hqO'⟩
        change Ψ (C.torusInclusion (p_site j) (torusParam (oaiEuc4ToComplex_A9 q).1), (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_tor j _ hqO' _, ← hdq, hΨtor_near j _ _ h1 h2]; rfl
      have hBj_mem : B_j (oaiComplexToEuc4_A9 (u, w)) ∈ W_j j := by
        refine hK_Wj j ?_
        dsimp only [B_j]; rw [ContinuousLinearEquiv.apply_symm_apply, hg_u]
        have hypos : 0 < ‖y‖ := by linarith
        exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) hypos]; linarith,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, inv_le_comm₀ hypos (by norm_num)]; linarith,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hNin_le1 w hwRv⟩
      -- Smoothness & bijective `fderiv` of `B_j` at `oaiComplexToEuc4_A9 (u, w)` (product of two bijective 2D maps!):
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let f1_loc : Euc2 → Euc2 := fun v => oaiEuc2Iso.symm (sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso v)))
      have hf1_cd : ContDiffAt ℝ ∞ f1_loc (oaiEuc2Iso.symm u) := by
        have h1 : ContDiffAt ℝ ∞ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u)) := by
          change ContDiffAt ℝ ∞ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_cd
        have h12 : ContDiffAt ℝ ∞ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u) :=
          h1.comp (oaiEuc2Iso.symm u) oaiEuc2Iso.toContinuousLinearEquiv.contDiff.contDiffAt
        have h2 : ContDiffAt ℝ ∞ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u)) := by
          change ContDiffAt ℝ ∞ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact sphereInversion_contDiffAt_glue_A9 hy_ne
        have h123 : ContDiffAt ℝ ∞ (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv)) (oaiEuc2Iso.symm u) :=
          ContDiffAt.comp (g := sphereInversion) (oaiEuc2Iso.symm u) h2 h12
        exact oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (oaiEuc2Iso.symm u) h123
      have hf1_bij : Function.Bijective (fderiv ℝ f1_loc (oaiEuc2Iso.symm u)) := by
        have hinv_bij : Function.Bijective (fderiv ℝ sphereInversion y) := by
          have hinv_y : sphereInversion y ≠ 0 := by
            rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hy_ne)
          have hd1 := (sphereInversion_contDiffAt_glue_A9 hy_ne).differentiableAt (by simp)
          have hd2 := (sphereInversion_contDiffAt_glue_A9 hinv_y).differentiableAt (by simp)
          have hinv_eq : (sphereInversion ∘ sphereInversion) =ᶠ[𝓝 y] id :=
            Eventually.of_forall fun q => inversion_inversion q
          have hfd := hinv_eq.fderiv_eq (𝕜 := ℝ)
          rw [fderiv_comp y hd2 hd1, fderiv_id] at hfd
          have hi : Function.Injective (fderiv ℝ sphereInversion y) := fun a b hab => by
            have ha (x : ℂ) : fderiv ℝ sphereInversion (sphereInversion y) (fderiv ℝ sphereInversion y x) = x :=
              congrArg (fun L : ℂ →L[ℝ] ℂ => L x) hfd
            rw [← ha a, ← ha b, hab]
          exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
        have hd1 := oaiEuc2Iso.toContinuousLinearEquiv.differentiableAt (x := oaiEuc2Iso.symm u)
        have hd2 : DifferentiableAt ℝ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u)) := by
          change DifferentiableAt ℝ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_cd.differentiableAt (by simp)
        have h12 : DifferentiableAt ℝ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u) :=
          hd2.comp (oaiEuc2Iso.symm u) hd1
        have hd3 : DifferentiableAt ℝ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u)) := by
          change DifferentiableAt ℝ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact (sphereInversion_contDiffAt_glue_A9 hy_ne).differentiableAt (by simp)
        have h123 : DifferentiableAt ℝ (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv)) (oaiEuc2Iso.symm u) :=
          DifferentiableAt.comp (g := sphereInversion) (oaiEuc2Iso.symm u) hd3 h12
        have hd4 := oaiEuc2Iso.symm.toContinuousLinearEquiv.differentiableAt
          (x := (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv)) (oaiEuc2Iso.symm u))
        have hfd_o1 : fderiv ℝ (⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u) =
            oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap :=
          oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.fderiv
        have hfd_o2 : fderiv ℝ (⇑oaiEuc2Iso.symm.toContinuousLinearEquiv)
            ((sphereInversion ∘ ((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv)) (oaiEuc2Iso.symm u)) =
            oaiEuc2Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
          oaiEuc2Iso.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
        change Function.Bijective (fderiv ℝ ((⇑oaiEuc2Iso.symm.toContinuousLinearEquiv) ∘
          (sphereInversion ∘ ((h_inv ∘ torusParam) ∘ (⇑oaiEuc2Iso.toContinuousLinearEquiv)))) (oaiEuc2Iso.symm u))
        rw [fderiv_comp (oaiEuc2Iso.symm u) hd4 h123,
          fderiv_comp (g := sphereInversion) (oaiEuc2Iso.symm u) hd3 h12,
          fderiv_comp (oaiEuc2Iso.symm u) hd2 hd1,
          hfd_o1, hfd_o2]
        have hb2 : Function.Bijective (fderiv ℝ (h_inv ∘ torusParam) (oaiEuc2Iso.toContinuousLinearEquiv (oaiEuc2Iso.symm u))) := by
          change Function.Bijective (fderiv ℝ (h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u)))
          rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_bij
        have hb3 : Function.Bijective (fderiv ℝ sphereInversion (((h_inv ∘ torusParam) ∘ ⇑oaiEuc2Iso.toContinuousLinearEquiv) (oaiEuc2Iso.symm u))) := by
          change Function.Bijective (fderiv ℝ sphereInversion ((h_inv ∘ torusParam) (oaiEuc2Iso (oaiEuc2Iso.symm u))))
          rw [LinearIsometryEquiv.apply_symm_apply, hg_u]; exact hinv_bij
        exact ((oaiEuc2Iso.symm.toContinuousLinearEquiv.bijective.comp hb3).comp hb2).comp
          oaiEuc2Iso.toContinuousLinearEquiv.bijective
      have hfst_pt : euc4FstCLM (oaiComplexToEuc4_A9 (u, w)) = oaiEuc2Iso.symm u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (oaiEuc2Iso.symm u, oaiEuc2Iso.symm w))).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hBj_cd : ContDiffAt ℝ ∞ B_j (oaiComplexToEuc4_A9 (u, w)) := by
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 => f1_loc (euc4ToEuc2Prod q).1) (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : ContDiffAt ℝ ∞ f1_loc (euc4FstCLM (oaiComplexToEuc4_A9 (u, w))) := by rw [hfst_pt]; exact hf1_cd
          exact ha.comp (oaiComplexToEuc4_A9 (u, w)) euc4FstCLM.contDiff.contDiffAt
        have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (u, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (u, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (oaiComplexToEuc4_A9 (u, w)) (h1.prodMk h2)
      have hBj_bij : Function.Bijective (fderiv ℝ B_j (oaiComplexToEuc4_A9 (u, w))) := by
        have h1_d : HasFDerivAt (fun q : Euc4 => f1_loc (euc4ToEuc2Prod q).1)
            ((fderiv ℝ f1_loc (oaiEuc2Iso.symm u)).comp euc4FstCLM) (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : HasFDerivAt f1_loc (fderiv ℝ f1_loc (oaiEuc2Iso.symm u)) (euc4FstCLM (oaiComplexToEuc4_A9 (u, w))) := by
            rw [hfst_pt]; exact (hf1_cd.differentiableAt (by simp)).hasFDerivAt
          exact ha.comp (oaiComplexToEuc4_A9 (u, w)) euc4FstCLM.hasFDerivAt
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc2Iso (euc4ToEuc2Prod q).2))
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso (euc4ToEuc2Prod q).2)
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM) (oaiComplexToEuc4_A9 (u, w)) :=
            oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp (oaiComplexToEuc4_A9 (u, w)) euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (u, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (u, w)) ha
        have hfd : fderiv ℝ B_j (oaiComplexToEuc4_A9 (u, w)) =
            euc2ProdToEuc4CLM.comp (((fderiv ℝ f1_loc (oaiEuc2Iso.symm u)).comp euc4FstCLM).prod
              ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (h1_d.prodMk h2_d)).fderiv
        rw [hfd]
        have hi : Function.Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ f1_loc (oaiEuc2Iso.symm u)).comp euc4FstCLM).prod
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM)))) := by
          intro a b hab
          have hp := congrArg euc4ToEuc2Prod hab
          change euc4ToEuc2Prod (euc2ProdToEuc4 (fderiv ℝ f1_loc (oaiEuc2Iso.symm u) (euc4ToEuc2Prod a).1, fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod a).2))) =
            euc4ToEuc2Prod (euc2ProdToEuc4 (fderiv ℝ f1_loc (oaiEuc2Iso.symm u) (euc4ToEuc2Prod b).1, fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod b).2))) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          apply euc4HomeoEuc2Prod.injective
          exact Prod.ext (hf1_bij.1 hp.1) (oaiEuc2Iso.injective ((hNin_bij w hwRv).1 hp.2))
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_j j ∘ B_j) (oaiComplexToEuc4_A9 (u, w)) :=
        ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hBj_mem)).comp _ hBj_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.torusInclusion (p_site j) (torusParam u), w) = F_j j (B_j (oaiComplexToEuc4_A9 (u, w))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam u), w)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))]
          ((chartAt Euc4 (F_j j (B_j (oaiComplexToEuc4_A9 (u, w)))) ∘ F_j j) ∘ B_j) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hBj_cd.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 (F_j j (B_j (oaiComplexToEuc4_A9 (u, w)))) ∘ F_j j) (B_j (oaiComplexToEuc4_A9 (u, w))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_j j (B_j (oaiComplexToEuc4_A9 (u, w))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((hFj_cd j).contMDiffAt ((hWj_o j).mem_nhds hBj_mem))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp _ hd2 hd1]
      exact (hFj_bij j _ hBj_mem).comp hBj_bij
    · -- Away from the seam (`torusParam u ∉ diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j))`!):
      have hnot_ball2 : torusParam u ∉ diskInTorus '' ball 0 2 := by
        rintro ⟨y, hy2, hyEq⟩
        have hy_gt : 8 / 15 < ‖y‖ := (hOtor_diskInTorus ((mem_ball_zero_iff.mp hy2).le)).mp (hyEq.symm ▸ hqO)
        exact hnear ⟨y, hy_gt, mem_ball_zero_iff.mp hy2, hyEq⟩
      have hnot_closed : torusParam u ∉ diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)) := by
        intro hmem
        apply hnot_ball2
        rcases hmem with ⟨y, hy, hyEq⟩
        have hlt2 : 1 / (1 - 2 * δ_seam j) < 2 := by
          rw [div_lt_iff₀ (by linarith [hδlo j])]; linarith [hδlo j]
        exact ⟨y, mem_ball_zero_iff.mpr ((closedDisk_mem.mp hy).trans_lt hlt2), hyEq⟩
      have hO_away_open : IsOpen (O_tor ∩ (diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)))ᶜ) :=
        hOtor_open.inter ((isCompact_closedDisk _).image continuous_diskInTorus).isClosed.isOpen_compl
      let T_std : Euc4 → Euc4 := fun q =>
        let p := torusBridgeSigned_A9 (oriPos j) (torusParam (euc2ToComplex_A9 (euc4ToEuc2Prod q).1))
        torusThickMap p.1.1 p.2.1 (euc4ToEuc2Prod q).2
      let M_in : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (euc2ToComplex_A9.symm (oaiEuc4ToComplex_A9 q).1, N_in (oaiEuc4ToComplex_A9 q).2)
      have hev : ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9)
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))] (S.torusMap j ∘ (T_std ∘ M_in)) := by
        let O_q : Set Euc4 := oaiEuc4ToComplex_A9 ⁻¹'
          ((torusParam ⁻¹' (O_tor ∩ (diskInTorus '' closedDisk (1 / (1 - 2 * δ_seam j)))ᶜ)) ×ˢ ball 0 R_fin)
        have hOq_open : IsOpen O_q := oaiEuc4ToComplex_A9.continuous.isOpen_preimage _
          ((continuous_torusParam.isOpen_preimage _ hO_away_open).prod isOpen_ball)
        have hp_Oq : oaiComplexToEuc4_A9 (u, w) ∈ O_q := by
          simp only [O_q, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
          exact ⟨⟨hqO, hnot_closed⟩, hwR⟩
        filter_upwards [hOq_open.mem_nhds hp_Oq] with q ⟨⟨hqO', hqNot⟩, hqwR⟩
        change Ψ (C.torusInclusion (p_site j) (torusParam (oaiEuc4ToComplex_A9 q).1), (oaiEuc4ToComplex_A9 q).2) = _
        rw [hΨ_on_tor j _ hqO' _]
        by_cases h1 : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = torusParam (oaiEuc4ToComplex_A9 q).1
        · obtain ⟨y, hy1, hy2, hyEq⟩ := h1
          have hy_ge : 1 / (1 - 2 * δ_seam j) ≤ ‖y‖ := by
            by_contra hlt; push Not at hlt
            exact hqNot ⟨y, closedDisk_mem.mpr hlt.le, hyEq⟩
          rw [← hyEq, hΨtor_near j y _ hy1 hy2, hΨtor_overlap j y _ (Metric.ball_subset_ball hRfin_le_Rv hqwR) hy_ge hy2.le]
          simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply, hyEq]
        · have hnot2 : torusParam (oaiEuc4ToComplex_A9 q).1 ∉ diskInTorus '' ball 0 2 := by
            rintro ⟨y, hy2, hyEq⟩
            exact h1 ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hqO'), mem_ball_zero_iff.mp hy2, hyEq⟩
          rw [hΨtor_far j _ _ hqO' hnot2]
          simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply]
      have hMin_norm : ‖(euc4ToEuc2Prod (M_in (oaiComplexToEuc4_A9 (u, w)))).2‖ < 3 / 2 := by
        simp only [M_in, ContinuousLinearEquiv.apply_symm_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [hNin_le1 w hwRv]
      have hT_mem : T_std (M_in (oaiComplexToEuc4_A9 (u, w))) ∈ modelPuncturedTorus4D := by
        have hp_tor : torusParam u ∈ puncturedTorus := by
          intro hmem; apply hnot_ball2
          rcases hmem with ⟨y, hy1, hyEq⟩
          exact ⟨y, Metric.ball_subset_ball one_le_two hy1, hyEq⟩
        refine ⟨(torusBridgeSigned_A9 (oriPos j) (torusParam u), ⟨N_in w, mem_closedBall_zero_iff.mpr (hNin_le1 w hwRv)⟩),
          ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) _).mp hp_tor, mem_univ _⟩, ?_⟩
        simp [T_std, M_in, euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply]
      obtain ⟨hT_cd, hT_bij⟩ := torusBridgeSigned_torusThickMap_regular_A9 (oriPos j)
      have hMin_cd : ContDiffAt ℝ ∞ M_in (oaiComplexToEuc4_A9 (u, w)) := by
        have h1 : ContDiff ℝ ∞ (fun q : Euc4 => euc2ToComplex_A9.symm (oaiEuc4ToComplex_A9 q).1) :=
          euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff
        have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2) (oaiComplexToEuc4_A9 (u, w)) := by
          have hN0 : ContDiffAt ℝ ∞ N_in (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u, w))).2 := by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)
          exact hN0.comp (oaiComplexToEuc4_A9 (u, w))
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp oaiEuc4ToComplex_A9.toContinuousLinearMap).contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (oaiComplexToEuc4_A9 (u, w)) (h1.contDiffAt.prodMk h2)
      have hMin_bij : Function.Bijective (fderiv ℝ M_in (oaiComplexToEuc4_A9 (u, w))) := by
        let L1 : Euc4 →L[ℝ] Euc2 :=
          euc2ToComplex_A9.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM)
        have h1_d : HasFDerivAt (fun q : Euc4 => euc2ToComplex_A9.symm (oaiEuc4ToComplex_A9 q).1) L1 (oaiComplexToEuc4_A9 (u, w)) :=
          L1.hasFDerivAt
        have h2_d : HasFDerivAt (fun q : Euc4 => N_in (oaiEuc4ToComplex_A9 q).2)
            ((fderiv ℝ N_in w).comp (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))
            (oaiComplexToEuc4_A9 (u, w)) := by
          have ha : HasFDerivAt (fun q : Euc4 => oaiEuc2Iso (euc4ToEuc2Prod q).2)
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM) (oaiComplexToEuc4_A9 (u, w)) :=
            oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.comp (oaiComplexToEuc4_A9 (u, w)) euc4SndCLM.hasFDerivAt
          have hb : HasFDerivAt N_in (fderiv ℝ N_in w) (oaiEuc2Iso (euc4ToEuc2Prod (oaiComplexToEuc4_A9 (u, w))).2) := by
            simpa using ((hNin_cd.contDiffAt (isOpen_ball.mem_nhds hwRv)).differentiableAt (by simp)).hasFDerivAt
          exact hb.comp (oaiComplexToEuc4_A9 (u, w)) ha
        have hfd : fderiv ℝ M_in (oaiComplexToEuc4_A9 (u, w)) =
            euc2ProdToEuc4CLM.comp (L1.prod ((fderiv ℝ N_in w).comp
              (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM))) :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp _ (h1_d.prodMk h2_d)).fderiv
        rw [hfd]
        have hi : Function.Injective (euc2ProdToEuc4CLM.comp (L1.prod ((fderiv ℝ N_in w).comp
            (oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4SndCLM)))) := by
          intro a b hab
          have hp := congrArg euc4ToEuc2Prod hab
          change euc4ToEuc2Prod (euc2ProdToEuc4 (euc2ToComplex_A9.symm (oaiEuc2Iso (euc4ToEuc2Prod a).1),
              fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod a).2))) =
            euc4ToEuc2Prod (euc2ProdToEuc4 (euc2ToComplex_A9.symm (oaiEuc2Iso (euc4ToEuc2Prod b).1),
              fderiv ℝ N_in w (oaiEuc2Iso (euc4ToEuc2Prod b).2))) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          apply euc4HomeoEuc2Prod.injective
          exact Prod.ext (oaiEuc2Iso.injective (euc2ToComplex_A9.symm.injective hp.1))
            (oaiEuc2Iso.injective ((hNin_bij w hwRv).1 hp.2))
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
      have hTM_cd : ContDiffAt ℝ ∞ (T_std ∘ M_in) (oaiComplexToEuc4_A9 (u, w)) :=
        (hT_cd.contDiffAt ((isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const).mem_nhds hMin_norm)).comp
          (oaiComplexToEuc4_A9 (u, w)) hMin_cd
      have hcd_res : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j ∘ (T_std ∘ M_in)) (oaiComplexToEuc4_A9 (u, w)) :=
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j hT_mem))).comp
          (oaiComplexToEuc4_A9 (u, w)) hTM_cd.contMDiffAt
      refine ⟨hcd_res.congr_of_eventuallyEq hev, ?_⟩
      have hval_eq : Ψ (C.torusInclusion (p_site j) (torusParam u), w) = S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))) := by
        simpa using hev.self_of_nhds
      have hev_c : (chartAt Euc4 (Ψ (C.torusInclusion (p_site j) (torusParam u), w)) ∘
          ((Ψ ∘ Prod.map (C.torusInclusion (p_site j) ∘ torusParam) id) ∘ oaiEuc4ToComplex_A9))
          =ᶠ[𝓝 (oaiComplexToEuc4_A9 (u, w))]
          ((chartAt Euc4 (S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w))))) ∘ S.torusMap j) ∘ (T_std ∘ M_in)) := by
        rw [hval_eq]; exact hev.mono fun q hq => congrArg _ hq
      rw [hev_c.fderiv_eq]
      have hd1 := hMin_cd.differentiableAt (by simp)
      have hd2 := (hT_cd.contDiffAt ((isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const).mem_nhds hMin_norm)).differentiableAt (by simp)
      have hd3 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w))))) ∘ S.torusMap j)
          (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))) :=
        ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (T_std (M_in (oaiComplexToEuc4_A9 (u, w)))))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j hT_mem)))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp (oaiComplexToEuc4_A9 (u, w)) hd3 (hd2.comp (oaiComplexToEuc4_A9 (u, w)) hd1),
        fderiv_comp (oaiComplexToEuc4_A9 (u, w)) hd2 hd1]
      exact ((S.bij_fderiv_torusMap j _ (S.torus_subset_dom j hT_mem)).comp (hT_bij _ hMin_norm)).comp hMin_bij
  -- Step 8: Zero-section containment, seam-distance control, and global `InjOn Ψ C.zeroSection`!
  have hzero_base : ∀ z ∈ C.puncturedDisk, Ψ (C.planeInclusion z, 0) ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    intro z hz
    rw [hΨ_on_base z (hK_Ob hz) 0]
    by_cases hnear : ∃ j : Fin g, ‖(p_site j).inverse.parametrize z‖ < 15 / 8
    · obtain ⟨j, hj⟩ := hnear
      rw [hΨbase_near j z 0 hj]
      have hge1 : 1 ≤ ‖(p_site j).inverse.parametrize z‖ := (C.mem_puncturedPlane_iff.mp hz.2) _ ⟨j, rfl⟩
      obtain ⟨w, _, _, _, hu_mem, hwEq⟩ := hFj_out_base j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z), N_in 0))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj.le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
      exact ⟨_, hu_mem, hwEq.symm⟩
    · rw [hΨbase_far z 0 fun j => not_lt.mp fun h => hnear ⟨j, h⟩]
      exact ⟨Φ_base_out (z, 0), hKbase_mem z hz, rfl⟩
  have hzero_tor_strict : ∀ (j : Fin g) (q : twoTorus), q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧ θφ ∉ torusPuncturedBdry ∧ ‖v‖ ≤ 1 ∧
        (v = 0 ∨ ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4) ∧
        Ψ (C.torusInclusion (p_site j) q, 0) = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
    intro j q hq hq_nc
    rw [hΨ_on_tor j q (hPtor_Otor hq) 0]
    by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q
    · obtain ⟨y, hy1, hy2, rfl⟩ := hnear
      have hy_ge1 : 1 ≤ ‖y‖ := (puncturedTorus_diskInTorus hy2.le).mp hq
      have hy_gt1 : 1 < ‖y‖ := lt_of_le_of_ne hy_ge1 fun heq => hq_nc ⟨y, mem_unitCircleSet.mpr heq.symm, rfl⟩
      rw [hΨtor_near j y 0 hy1 hy2]
      have hinv_lo : 1 / 2 ≤ ‖sphereInversion y‖ := by
        rw [norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have hinv_lt1 : ‖sphereInversion y‖ < 1 := by
        rw [norm_inversion, inv_lt_one_iff₀]; exact Or.inr hy_gt1
      obtain ⟨w, hw1, hw2, hw3, hwEq⟩ := hFj_core j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y), N_in 0))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lt1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero])
      let yw : ℂ := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)
      have hyw_gt1 : 1 < ‖yw‖ := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, one_lt_inv₀ (by linarith)]; exact hw2
      have hyw_le2 : ‖yw‖ ≤ 2 := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      let θφ := torusBridgeSigned_A9 (oriPos j) (diskInTorus yw)
      have hbr := torusBridgeSigned_A9_diskInTorus (oriPos j) hyw_le2
      let x' := if oriPos j then yw else star yw
      let q' := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
      have hq'_gt : 1 / 4 < ‖q'‖ := by
        dsimp [q', x']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
        cases oriPos j <;> simp <;> linarith
      have hq'_le : ‖q'‖ ≤ 1 / 2 := by
        dsimp [q', x']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
        cases oriPos j <;> simp <;> linarith
      have hi (i : Fin 2) : |q' i| ≤ 2 := by
        have h1 := PiLp.norm_apply_le q' i; rw [Real.norm_eq_abs] at h1; linarith
      have hdist_sq : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = ‖q'‖ ^ 2 := by
        dsimp [θφ]; rw [hbr]
        change ‖chordS1 (q' 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q' 1) - torusBaseE0‖ ^ 2 = _
        rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1), euc2_norm_sq_expand]
      refine ⟨θφ, (euc4ToEuc2Prod w).2, ?_, ?_, hw3, Or.inr (by rw [hdist_sq]; nlinarith [norm_nonneg q']), hwEq⟩
      · exact (torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) _).mp ((puncturedTorus_diskInTorus hyw_le2).mpr hyw_gt1.le)
      · intro hbdry
        have h1 : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        rw [hdist_sq] at h1; nlinarith [norm_nonneg q']
    · have hnot2 : q ∉ diskInTorus '' ball 0 2 := by
        rintro ⟨y, hy2, hyEq⟩
        exact hnear ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hPtor_Otor hq), mem_ball_zero_iff.mp hy2, hyEq⟩
      rw [hΨtor_far j q 0 (hPtor_Otor hq) hnot2, hNin_zero]
      let θφ := torusBridgeSigned_A9 (oriPos j) q
      refine ⟨θφ, 0, (torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) q).mp hq, ?_, by simp, Or.inl rfl, rfl⟩
      intro hbdry
      -- If `θφ ∈ torusPuncturedBdry`, then `q ∈ diskInTorus '' unitCircleSet`, contradicting `hq_nc`!
      have hlt1 : ‖θφ.1.1 - torusBaseE0‖ ≤ 1 / 4 := by
        have h : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        nlinarith [sq_nonneg ‖θφ.2.1 - torusBaseE0‖, norm_nonneg (θφ.1.1 - torusBaseE0)]
      have hlt2 : ‖θφ.2.1 - torusBaseE0‖ ≤ 1 / 4 := by
        have h : ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbdry
        nlinarith [sq_nonneg ‖θφ.1.1 - torusBaseE0‖, norm_nonneg (θφ.2.1 - torusBaseE0)]
      have ha1 : -1 < θφ.1.1 0 := by
        have hc := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (θφ.1.1 - torusBaseE0) 0).trans hlt1
        have := (abs_le.mp hc).1; change -(1 / 4 : ℝ) ≤ θφ.1.1 0 - 1 at this; linarith
      have ha2 : -1 < θφ.2.1 0 := by
        have hc := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (θφ.2.1 - torusBaseE0) 0).trans hlt2
        have := (abs_le.mp hc).1; change -(1 / 4 : ℝ) ≤ θφ.2.1 0 - 1 at this; linarith
      let vq : Euc2 := WithLp.toLp 2 ![chordInv θφ.1.1, chordInv θφ.2.1]
      have hcs (a : BoundaryS1) (ha : -1 < a.1 0) : chordInv a.1 ^ 2 = ‖a.1 - torusBaseE0‖ ^ 2 := by
        have hu := euc2_norm_sq_expand a.1; rw [mem_sphere_zero_iff_norm.mp a.2] at hu
        have hpos : 0 < (1 + a.1 0) / 2 := by linarith
        rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have h1 : a.1 1 ^ 2 = (1 - a.1 0) * (1 + a.1 0) := by nlinarith
        rw [h1]; field_simp [show 1 + a.1 0 ≠ 0 by linarith]; ring
      have hvq_norm : ‖vq‖ = 1 / 4 := by
        have hsq : ‖vq‖ ^ 2 = 1 / 16 := by
          rw [euc2_norm_sq_expand]; simp only [vq, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hcs θφ.1 ha1, hcs θφ.2 ha2]; exact hbdry
        nlinarith [norm_nonneg vq]
      let z' : ℂ := (4 : ℂ) * euc2ToComplex_A9 vq
      let z : ℂ := if oriPos j then z' else star z'
      have hz'_norm : ‖z'‖ = 1 := by
        dsimp [z']; rw [norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, LinearIsometryEquiv.norm_map, hvq_norm]; norm_num
      have hz_norm : ‖z‖ = 1 := by dsimp [z]; cases oriPos j <;> simp [hz'_norm]
      have hEq_tor : torusBridgeSigned_A9 (oriPos j) (diskInTorus z) = θφ := by
        rw [torusBridgeSigned_A9_diskInTorus (oriPos j) (by linarith)]
        have hz_rec : (if oriPos j then z else star z) = z' := by dsimp [z]; cases oriPos j <;> simp
        have hqeq : (1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos j then z else star z) = vq := by
          rw [hz_rec, show z' = (4 : ℝ) • euc2ToComplex_A9 vq by simp [z', Complex.real_smul],
            map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; norm_num
        apply Prod.ext <;> apply Subtype.ext
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos j then z else star z)) 0) = θφ.1.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp θφ.1.2) ha1
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos j then z else star z)) 1) = θφ.2.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp θφ.2.2) ha2
      exact hq_nc ⟨z, mem_unitCircleSet.mpr hz_norm, (torusBridgeSigned_A9_bijective (oriPos j)).1 hEq_tor⟩
  have hzero_tor_not_base : ∀ (j : Fin g) (q : twoTorus), q ∈ puncturedTorus → q ∉ diskInTorus '' unitCircleSet →
      Ψ (C.torusInclusion (p_site j) q, 0) ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    intro j q hq hq_nc hmem_base
    obtain ⟨θφ, v, hθφ, hnot_bdry, hv, _, hEq⟩ := hzero_tor_strict j q hq hq_nc
    have hmem_inter : Ψ (C.torusInclusion (p_site j) q, 0) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hmem_base, ⟨torusThickMap θφ.1.1 θφ.2.1 v, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, hEq.symm⟩⟩
    rw [S.base_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hp_seam, rfl⟩, hp_eq⟩
    have hp_att : (p.1 : Euc2) ∈ Metric.sphere (punctureCenter g j) (punctureRadius g) := hp_seam
    let u_p : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
    have hup_norm : ‖u_p‖ = 1 := by
      dsimp [u_p]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have hdist : ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := by
        simpa [dist_eq_norm] using mem_sphere.mp hp_att
      rw [hdist, inv_mul_cancel₀ hr.ne']
    let p_att : attachingRegion := ⟨(⟨u_p, mem_closedBall_zero_iff.mpr hup_norm.le⟩, p.2),
      mem_sphere_zero_iff_norm.mpr hup_norm⟩
    have hp_eq_seam : punctureSeamMap g hg j p_att = p := by
      apply Prod.ext <;> apply Subtype.ext
      · change punctureCenter g j + punctureRadius g • u_p = (p.1 : Euc2)
        dsimp [u_p]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      · rfl
    have htor_eq : S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) =
        S.torusMap j (torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
          (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1) := by
      rw [← hEq, ← hp_eq, ← hp_eq_seam]; exact S.seam_glue j p_att
    have hmem_b : torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
        (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2),
       ⟨le_of_eq (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2.symm, mem_univ _⟩, rfl⟩
    have htc := S.injOn_torus j
      ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩ hmem_b htor_eq
    have hpair_eq := congrArg Prod.fst (torusThickMap_injOn
      (a₁ := (θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩))
      (a₂ := ((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2)) htc)
    dsimp only at hpair_eq
    exact hnot_bdry (hpair_eq ▸ (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2)
  -- Global `InjOn Ψ C.zeroSection`!
  have hinj_base : InjOn (fun z => Ψ (C.planeInclusion z, 0)) C.puncturedDisk := by
    have hno_cross : ∀ (z_n z_f : ℂ) (j : Fin g), z_n ∈ C.puncturedDisk → z_f ∈ C.puncturedDisk →
        ‖(p_site j).inverse.parametrize z_n‖ < 15 / 8 →
        (∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z_f‖) →
        F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z_n), N_in 0)) ≠
          S.baseMap (Φ_base_out (z_f, 0)) := by
      intro z_n z_f j hzn hzf hjn hfar hE
      have hge1 : 1 ≤ ‖(p_site j).inverse.parametrize z_n‖ := (C.mem_puncturedPlane_iff.mp hzn.2) _ ⟨j, rfl⟩
      let x_n : Euc4 := euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j).inverse.parametrize z_n), N_in 0)
      obtain ⟨w, hw1, hw2, hw3, hu_mem, hwEq⟩ := hFj_out_base j x_n
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hjn.le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
      let u_w : Euc4 := euc2ProdToEuc4
        ((if reflBase then ⇑euc2Refl1_A9 else id)
          (punctureCenter g j +
            punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1))),
         (euc4ToEuc2Prod w).2)
      have hu_eq : u_w = Φ_base_out (z_f, 0) := S.injOn_base hu_mem (hKbase_mem z_f hzf) (hwEq.symm.trans hE)
      have hpair := congrArg euc4ToEuc2Prod hu_eq
      simp only [u_w, Φ_base_out, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq, hN_zero] at hpair
      have hψ_eq : ψ.toEquiv (oaiEuc2Iso.symm (G_ext z_f)) =
          punctureCenter g j + punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j) (oaiEuc2Iso (euc4ToEuc2Prod w).1)) := by
        rw [← hQ_eq] at hpair
        exact (Q_base.injective hpair.1).symm
      have hdist_w : ‖ψ.toEquiv (oaiEuc2Iso.symm (G_ext z_f)) - punctureCenter g j‖ =
          punctureRadius g * ‖(euc4ToEuc2Prod w).1‖ := by
        rw [hψ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]
      have hdist_le : ‖ψ.toEquiv (oaiEuc2Iso.symm (G_ext z_f)) - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * punctureRadius g := by
        rw [hdist_w]; nlinarith
      have hgz_le : ‖oaiEuc2Iso.symm (G_ext z_f) - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * (scale * punctureRadius g) :=
        (hψ_158 j _).mp hdist_le
      have hzf12 : ‖z_f‖ ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hc := punctureCenter_norm_add_radius_lt_quarter hg j
        have htri : ‖oaiEuc2Iso.symm (G_ext z_f)‖ ≤ ‖oaiEuc2Iso.symm (G_ext z_f) - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
          have h1 : oaiEuc2Iso.symm (G_ext z_f) = (oaiEuc2Iso.symm (G_ext z_f) - punctureCenter g j) + punctureCenter g j := by abel
          conv_lhs => rw [h1]
          exact norm_add_le _ _
        rw [LinearIsometryEquiv.norm_map, hGext_norm] at htri
        nlinarith [norm_nonneg (punctureCenter g j)]
      rw [hGext_eq_id z_f hzf12] at hgz_le hdist_w
      have hzf_ge : (15 / 8 : ℝ) * (scale * punctureRadius g) ≤ ‖oaiEuc2Iso.symm z_f - punctureCenter g j‖ := by
        have h1 := oaiHandleSite_scaled_A9_inverse_norm g hg scale hs0 j (oaiEuc2Iso.symm z_f)
        rw [oaiEuc2Iso.apply_symm_apply] at h1
        have h2 := hfar j
        rw [h1, le_div_iff₀ hsr] at h2; exact h2
      have hzf_eq_norm : ‖oaiEuc2Iso.symm z_f - punctureCenter g j‖ = (15 / 8 : ℝ) * (scale * punctureRadius g) :=
        le_antisymm hgz_le hzf_ge
      let v_f : Euc2 := (scale * punctureRadius g)⁻¹ • (oaiEuc2Iso.symm z_f - punctureCenter g j)
      have hvf_norm : ‖v_f‖ = 15 / 8 := by
        dsimp [v_f]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsr, hzf_eq_norm]
        field_simp [hsr.ne']
      have hzf_repr : oaiEuc2Iso.symm z_f = punctureCenter g j + (scale * punctureRadius g) • v_f := by
        dsimp [v_f]; rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, add_sub_cancel]
      have hψ_zf : ψ.toEquiv (oaiEuc2Iso.symm z_f) = punctureCenter g j + punctureRadius g • v_f := by
        rw [hzf_repr]; exact hψ_map j v_f hvf_norm.le
      have hdist_zf : ‖ψ.toEquiv (oaiEuc2Iso.symm z_f) - punctureCenter g j‖ = (15 / 8 : ℝ) * punctureRadius g := by
        rw [hψ_zf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hvf_norm]; ring
      have hw1_eq : ‖(euc4ToEuc2Prod w).1‖ = 15 / 8 := by nlinarith [hdist_w, hdist_zf, hr]
      have hw_W : w ∈ W_j j := hK_Wj j ⟨by linarith, by linarith, hw3⟩
      have hxn_W : x_n ∈ W_j j := hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hjn.le,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
      have hFw : F_j j w = S.baseMap u_w := hFj_out j w hw_W (by linarith [hεhi j, hw1_eq])
      have hx_eq_w : x_n = w := hFj_inj j hxn_W hw_W (hwEq.trans hFw.symm)
      have hnorm_eq : ‖(euc4ToEuc2Prod x_n).1‖ = ‖(euc4ToEuc2Prod w).1‖ := by rw [hx_eq_w]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, hw1_eq] at hnorm_eq
      linarith
    intro z₁ hz₁ z₂ hz₂ hEq
    dsimp only at hEq
    rw [hΨ_on_base z₁ (hK_Ob hz₁) 0, hΨ_on_base z₂ (hK_Ob hz₂) 0] at hEq
    by_cases h1 : ∃ j₁ : Fin g, ‖(p_site j₁).inverse.parametrize z₁‖ < 15 / 8
    · obtain ⟨j₁, hj₁⟩ := h1
      rw [hΨbase_near j₁ z₁ 0 hj₁] at hEq
      by_cases h2 : ∃ j₂ : Fin g, ‖(p_site j₂).inverse.parametrize z₂‖ < 15 / 8
      · obtain ⟨j₂, hj₂⟩ := h2
        rw [hΨbase_near j₂ z₂ 0 hj₂] at hEq
        by_cases hj : j₁ = j₂
        · subst hj
          have hge1 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₁‖ := (C.mem_puncturedPlane_iff.mp hz₁.2) _ ⟨j₁, rfl⟩
          have hge2 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₂‖ := (C.mem_puncturedPlane_iff.mp hz₂.2) _ ⟨j₁, rfl⟩
          have hW1 : euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₁), N_in 0) ∈ W_j j₁ :=
            hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₁.le,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
          have hW2 : euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₂), N_in 0) ∈ W_j j₁ :=
            hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₂.le,
              by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
          have hpair := congrArg euc4ToEuc2Prod (hFj_inj j₁ hW1 hW2 hEq)
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
          have hinv_eq := oaiEuc2Iso.symm.injective hpair.1
          have hz := congrArg (p_site j₁).parametrize hinv_eq
          rwa [ScaledDisk.parametrize_op, ScaledDisk.parametrize_op] at hz
        · -- `j₁ ≠ j₂`: disjoint `(15/8) * r`-balls around `punctureCenter g j₁` and `punctureCenter g j₂` (`15/4 < 4`)!
          have hge1 : 1 ≤ ‖(p_site j₁).inverse.parametrize z₁‖ := (C.mem_puncturedPlane_iff.mp hz₁.2) _ ⟨j₁, rfl⟩
          have hge2 : 1 ≤ ‖(p_site j₂).inverse.parametrize z₂‖ := (C.mem_puncturedPlane_iff.mp hz₂.2) _ ⟨j₂, rfl⟩
          obtain ⟨w₁, hw1a, hw1b, hw1c, hu1_mem, hw1Eq⟩ := hFj_out_base j₁
            (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₁).inverse.parametrize z₁), N_in 0))
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₁.le)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
          obtain ⟨w₂, hw2a, hw2b, hw2c, hu2_mem, hw2Eq⟩ := hFj_out_base j₂
            (euc2ProdToEuc4 (oaiEuc2Iso.symm ((p_site j₂).inverse.parametrize z₂), N_in 0))
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hge2)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hj₂.le)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one)
          have hu_eq := S.injOn_base hu1_mem hu2_mem (hw1Eq.symm.trans (hEq.trans hw2Eq))
          have hpair := congrArg euc4ToEuc2Prod hu_eq
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
          rw [← hQ_eq] at hpair
          have hc_eq := Q_base.injective hpair.1
          let u₁' := oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j₁) (oaiEuc2Iso (euc4ToEuc2Prod w₁).1))
          let u₂' := oaiEuc2Iso.symm (circleCollarIso_A9 (H_pos j₂) (oaiEuc2Iso (euc4ToEuc2Prod w₂).1))
          have hsub : punctureCenter g j₁ - punctureCenter g j₂ = punctureRadius g • u₂' - punctureRadius g • u₁' := by
            calc punctureCenter g j₁ - punctureCenter g j₂
                = (punctureCenter g j₁ + punctureRadius g • u₁') - punctureRadius g • u₁' - punctureCenter g j₂ := by abel
              _ = (punctureCenter g j₂ + punctureRadius g • u₂') - punctureRadius g • u₁' - punctureCenter g j₂ := by rw [hc_eq]
              _ = punctureRadius g • u₂' - punctureRadius g • u₁' := by abel
          have hsep : 4 * punctureRadius g ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ := punctureCenter_sep hg hj
          have htri : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤ punctureRadius g * ‖u₂'‖ + punctureRadius g * ‖u₁'‖ := by
            rw [hsub]
            calc ‖punctureRadius g • u₂' - punctureRadius g • u₁'‖
                ≤ ‖punctureRadius g • u₂'‖ + ‖punctureRadius g • u₁'‖ := norm_sub_le _ _
              _ = punctureRadius g * ‖u₂'‖ + punctureRadius g * ‖u₁'‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          have hn1 : ‖u₁'‖ ≤ 15 / 8 := by
            dsimp [u₁']; rw [LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]; exact hw1b
          have hn2 : ‖u₂'‖ ≤ 15 / 8 := by
            dsimp [u₂']; rw [LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]; exact hw2b
          exfalso; nlinarith
      · have hfar2 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₂‖ := fun k => not_lt.mp fun h => h2 ⟨k, h⟩
        rw [hΨbase_far z₂ 0 hfar2] at hEq
        exact absurd hEq (hno_cross z₁ z₂ j₁ hz₁ hz₂ hj₁ hfar2)
    · have hfar1 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₁‖ := fun k => not_lt.mp fun h => h1 ⟨k, h⟩
      rw [hΨbase_far z₁ 0 hfar1] at hEq
      by_cases h2 : ∃ j₂ : Fin g, ‖(p_site j₂).inverse.parametrize z₂‖ < 15 / 8
      · obtain ⟨j₂, hj₂⟩ := h2
        rw [hΨbase_near j₂ z₂ 0 hj₂] at hEq
        exact absurd hEq.symm (hno_cross z₂ z₁ j₂ hz₂ hz₁ hj₂ hfar1)
      · have hfar2 : ∀ k : Fin g, 15 / 8 ≤ ‖(p_site k).inverse.parametrize z₂‖ := fun k => not_lt.mp fun h => h2 ⟨k, h⟩
        rw [hΨbase_far z₂ 0 hfar2] at hEq
        have hΦ := S.injOn_base (hKbase_mem z₁ hz₁) (hKbase_mem z₂ hz₂) hEq
        have hpair := congrArg euc4ToEuc2Prod hΦ
        simp only [Φ_base_out, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
        exact hGext_inj (oaiEuc2Iso.symm.injective (ψ.toEquiv.injective (Q_base.injective hpair.1)))
  have hinj_zero : InjOn Ψ C.zeroSection := by
    have hno_tor_cross : ∀ (j : Fin g) (y_n : ℂ) (q_f : twoTorus),
        1 < ‖y_n‖ → ‖y_n‖ < 2 → q_f ∈ puncturedTorus → q_f ∉ diskInTorus '' ball 0 2 →
        F_j j (euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y_n), N_in 0)) ≠
          S.torusMap j (torusThickMap
            (torusBridgeSigned_A9 (oriPos j) q_f).1.1
            (torusBridgeSigned_A9 (oriPos j) q_f).2.1 (N_in 0)) := by
      intro j y_n q_f hyn1 hyn2 hqf hqf_far hE
      have hinv_lo : 1 / 2 ≤ ‖sphereInversion y_n‖ := by
        rw [norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have hinv_lt1 : ‖sphereInversion y_n‖ < 1 := by
        rw [norm_inversion, inv_lt_one_iff₀]; exact Or.inr hyn1
      let x_n : Euc4 := euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y_n), N_in 0)
      obtain ⟨w, hw1, hw2, hw3, hwEq⟩ := hFj_core j x_n
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lt1)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero])
      let yw : ℂ := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)
      have hyw_gt1 : 1 < ‖yw‖ := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, one_lt_inv₀ (by linarith)]; exact hw2
      have hyw_le2 : ‖yw‖ ≤ 2 := by
        dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hmem1 : torusThickMap
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus yw)).1.1
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus yw)).2.1 (euc4ToEuc2Prod w).2 ∈ modelPuncturedTorus4D :=
        ⟨(torusBridgeSigned_A9 (oriPos j) (diskInTorus yw), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw3⟩),
         ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) _).mp ((puncturedTorus_diskInTorus hyw_le2).mpr hyw_gt1.le), mem_univ _⟩, rfl⟩
      have hmem2 : torusThickMap
          (torusBridgeSigned_A9 (oriPos j) q_f).1.1
          (torusBridgeSigned_A9 (oriPos j) q_f).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
        ⟨(torusBridgeSigned_A9 (oriPos j) q_f, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
         ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j) _).mp hqf, mem_univ _⟩, rfl⟩
      have htc := S.injOn_torus j hmem1 hmem2 (hwEq.symm.trans hE)
      have hp := torusThickMap_injOn
        (a₁ := (torusBridgeSigned_A9 (oriPos j) (diskInTorus yw), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw3⟩))
        (a₂ := (torusBridgeSigned_A9 (oriPos j) q_f, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩)) htc
      have hq_eq : diskInTorus yw = q_f := (torusBridgeSigned_A9_bijective (oriPos j)).1 (congrArg Prod.fst hp)
      have hyw_ge2 : 2 ≤ ‖yw‖ := by
        by_contra hlt; push Not at hlt
        exact hqf_far ⟨yw, mem_ball_zero_iff.mpr hlt, hq_eq⟩
      have hyw_eq2 : ‖yw‖ = 2 := le_antisymm hyw_le2 hyw_ge2
      have hw1_eq : ‖(euc4ToEuc2Prod w).1‖ = 1 / 2 := by
        have h1 : ‖yw‖ = ‖(euc4ToEuc2Prod w).1‖⁻¹ := by dsimp [yw]; rw [norm_inversion, LinearIsometryEquiv.norm_map]
        rw [h1] at hyw_eq2
        have hpos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith
        have := congrArg (· * ‖(euc4ToEuc2Prod w).1‖) hyw_eq2
        rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
      have hw_W : w ∈ W_j j := hK_Wj j ⟨hw1, by linarith, hw3⟩
      have hxn_W : x_n ∈ W_j j := hK_Wj j ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; exact hinv_lo,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
      have hFw : F_j j w = S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus yw)).1.1
          (torusBridgeSigned_A9 (oriPos j) (diskInTorus yw)).2.1 (euc4ToEuc2Prod w).2) :=
        hFj_in j w hw_W hw1 (by linarith [hδlo j, hw1_eq])
      have hx_eq_w : x_n = w := hFj_inj j hxn_W hw_W (hwEq.trans hFw.symm)
      have hnorm_eq : ‖(euc4ToEuc2Prod x_n).1‖ = ‖(euc4ToEuc2Prod w).1‖ := by rw [hx_eq_w]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, hw1_eq] at hnorm_eq
      have := congrArg (· * ‖y_n‖) hnorm_eq
      rw [inv_mul_cancel₀ (by linarith : ‖y_n‖ ≠ 0)] at this; linarith
    have hsplit (a : C.ambientSurface) (ha : a ∈ C.surface) :
        (∃ z ∈ C.puncturedDisk, C.planeInclusion z = a) ∨
        (∃ j : Fin g, ∃ q ∈ puncturedTorus, q ∉ diskInTorus '' unitCircleSet ∧ C.torusInclusion (p_site j) q = a) := by
      rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · rcases hp with ⟨j, rfl⟩
        by_cases hc : q ∈ diskInTorus '' unitCircleSet
        · rcases hc with ⟨u, hu, rfl⟩
          exact Or.inl ⟨(p_site j).parametrize u, C.circle_mem_puncturedDisk ⟨j, rfl⟩ hu,
            C.circle_identification ⟨j, rfl⟩ hu⟩
        · exact Or.inr ⟨j, q, hq, hc, rfl⟩
    rintro ⟨a₁, w₁⟩ ⟨ha₁, rfl⟩ ⟨a₂, w₂⟩ ⟨ha₂, rfl⟩ hEq
    refine Prod.ext ?_ rfl
    rcases hsplit a₁ ha₁ with ⟨z₁, hz₁, rfl⟩ | ⟨j₁, q₁, hq₁, hnc₁, rfl⟩
    · rcases hsplit a₂ ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨j₂, q₂, hq₂, hnc₂, rfl⟩
      · exact congrArg C.planeInclusion (hinj_base hz₁ hz₂ hEq)
      · exact absurd (hEq ▸ hzero_base z₁ hz₁) (hzero_tor_not_base j₂ q₂ hq₂ hnc₂)
    · rcases hsplit a₂ ha₂ with ⟨z₂, hz₂, rfl⟩ | ⟨j₂, q₂, hq₂, hnc₂, rfl⟩
      · exact absurd (hEq.symm ▸ hzero_base z₂ hz₂) (hzero_tor_not_base j₁ q₁ hq₁ hnc₁)
      · have hj_eq : j₁ = j₂ := by
          by_contra hne
          obtain ⟨θφ₁, v₁, hθ₁, _, hv₁, _, hE₁⟩ := hzero_tor_strict j₁ q₁ hq₁ hnc₁
          obtain ⟨θφ₂, v₂, hθ₂, _, hv₂, _, hE₂⟩ := hzero_tor_strict j₂ q₂ hq₂ hnc₂
          have hm1 : Ψ (C.torusInclusion (p_site j₁) q₁, 0) ∈ S.torusMap j₁ '' modelPuncturedTorus4D :=
            ⟨torusThickMap θφ₁.1.1 θφ₁.2.1 v₁, ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθ₁, mem_univ _⟩, rfl⟩, hE₁.symm⟩
          have hm2 : Ψ (C.torusInclusion (p_site j₁) q₁, 0) ∈ S.torusMap j₂ '' modelPuncturedTorus4D :=
            ⟨torusThickMap θφ₂.1.1 θφ₂.2.1 v₂, ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂⟩), ⟨hθ₂, mem_univ _⟩, rfl⟩, (hEq.trans hE₂).symm⟩
          exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hm1 hm2
        subst hj_eq
        apply congrArg (C.torusInclusion (p_site j₁))
        rw [hΨ_on_tor j₁ q₁ (hPtor_Otor hq₁) 0, hΨ_on_tor j₁ q₂ (hPtor_Otor hq₂) 0] at hEq
        by_cases h1 : ∃ y₁ : ℂ, 8 / 15 < ‖y₁‖ ∧ ‖y₁‖ < 2 ∧ diskInTorus y₁ = q₁
        · obtain ⟨y₁, hy1a, hy1b, rfl⟩ := h1
          have hy1_gt : 1 < ‖y₁‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy1b.le).mp hq₁)
            fun heq => hnc₁ ⟨y₁, mem_unitCircleSet.mpr heq.symm, rfl⟩
          rw [hΨtor_near j₁ y₁ 0 hy1a hy1b] at hEq
          by_cases h2 : ∃ y₂ : ℂ, 8 / 15 < ‖y₂‖ ∧ ‖y₂‖ < 2 ∧ diskInTorus y₂ = q₂
          · obtain ⟨y₂, hy2a, hy2b, rfl⟩ := h2
            have hy2_gt : 1 < ‖y₂‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy2b.le).mp hq₂)
              fun heq => hnc₂ ⟨y₂, mem_unitCircleSet.mpr heq.symm, rfl⟩
            rw [hΨtor_near j₁ y₂ 0 hy2a hy2b] at hEq
            have hW1 : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y₁), N_in 0) ∈ W_j j₁ :=
              hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion]; have : ‖y₁‖⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hy1_gt); linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
            have hW2 : euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion y₂), N_in 0) ∈ W_j j₁ :=
              hK_Wj j₁ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion, le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map, norm_inversion]; have : ‖y₂‖⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hy2_gt); linarith,
                by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hNin_zero, norm_zero]; exact zero_le_one⟩
            have hpair := congrArg euc4ToEuc2Prod (hFj_inj j₁ hW1 hW2 hEq)
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
            have hsi := oaiEuc2Iso.symm.injective hpair.1
            have hy_eq : y₁ = y₂ := by rw [← inversion_inversion y₁, ← inversion_inversion y₂, hsi]
            rw [hy_eq]
          · have hnot2 : q₂ ∉ diskInTorus '' ball 0 2 := by
              rintro ⟨y, hy2, hyEq⟩
              exact h2 ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hPtor_Otor hq₂), mem_ball_zero_iff.mp hy2, hyEq⟩
            rw [hΨtor_far j₁ q₂ 0 (hPtor_Otor hq₂) hnot2] at hEq
            exact absurd hEq (hno_tor_cross j₁ y₁ q₂ hy1_gt hy1b hq₂ hnot2)
        · have hnot1 : q₁ ∉ diskInTorus '' ball 0 2 := by
            rintro ⟨y, hy2, hyEq⟩
            exact h1 ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hPtor_Otor hq₁), mem_ball_zero_iff.mp hy2, hyEq⟩
          rw [hΨtor_far j₁ q₁ 0 (hPtor_Otor hq₁) hnot1] at hEq
          by_cases h2 : ∃ y₂ : ℂ, 8 / 15 < ‖y₂‖ ∧ ‖y₂‖ < 2 ∧ diskInTorus y₂ = q₂
          · obtain ⟨y₂, hy2a, hy2b, rfl⟩ := h2
            have hy2_gt : 1 < ‖y₂‖ := lt_of_le_of_ne ((puncturedTorus_diskInTorus hy2b.le).mp hq₂)
              fun heq => hnc₂ ⟨y₂, mem_unitCircleSet.mpr heq.symm, rfl⟩
            rw [hΨtor_near j₁ y₂ 0 hy2a hy2b] at hEq
            exact absurd hEq.symm (hno_tor_cross j₁ y₂ q₁ hy2_gt hy2b hq₁ hnot1)
          · have hnot2 : q₂ ∉ diskInTorus '' ball 0 2 := by
              rintro ⟨y, hy2, hyEq⟩
              exact h2 ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hPtor_Otor hq₂), mem_ball_zero_iff.mp hy2, hyEq⟩
            rw [hΨtor_far j₁ q₂ 0 (hPtor_Otor hq₂) hnot2] at hEq
            have hmem1 : torusThickMap (torusBridgeSigned_A9 (oriPos j₁) q₁).1.1 (torusBridgeSigned_A9 (oriPos j₁) q₁).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
              ⟨(torusBridgeSigned_A9 (oriPos j₁) q₁, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
               ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j₁) _).mp hq₁, mem_univ _⟩, rfl⟩
            have hmem2 : torusThickMap (torusBridgeSigned_A9 (oriPos j₁) q₂).1.1 (torusBridgeSigned_A9 (oriPos j₁) q₂).2.1 (N_in 0) ∈ modelPuncturedTorus4D :=
              ⟨(torusBridgeSigned_A9 (oriPos j₁) q₂, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩),
               ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos j₁) _).mp hq₂, mem_univ _⟩, rfl⟩
            have htc := S.injOn_torus j₁ hmem1 hmem2 hEq
            have hp := torusThickMap_injOn
              (a₁ := (torusBridgeSigned_A9 (oriPos j₁) q₁, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩))
              (a₂ := (torusBridgeSigned_A9 (oriPos j₁) q₂, ⟨N_in 0, mem_closedBall_zero_iff.mpr (by rw [hNin_zero, norm_zero]; exact zero_le_one)⟩)) htc
            exact (torusBridgeSigned_A9_bijective (oriPos j₁)).1 (congrArg Prod.fst hp)
  refine ⟨⟨Ψ, oriPos, δ_seam, hδ0, hδlo, O_base, O_tor, R_fin, hRfin_pos, hOb_open, hOtor_open,
    hK_Ob, hOb_sub, hPtor_Otor, hOtor_chart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzero_tor_strict, hzero_base, hinj_zero⟩⟩
  · intro q hq
    have h := (hbase_reg (oaiEuc4ToComplex_A9 q) hq).1
    simpa using h.contMDiffWithinAt
  · exact fun p hp => (hbase_reg p hp).2
  · intro j q hq
    have h := (htor_reg j (oaiEuc4ToComplex_A9 q) hq).1
    simpa using h.contMDiffWithinAt
  · exact fun j p hp => (htor_reg j p hp).2
  · intro z hz78 hzO w hwR
    rw [hΨ_on_base z hzO w]
    have hfar : ∀ j : Fin g, 15 / 8 ≤ ‖(p_site j).inverse.parametrize z‖ := fun j => by
      have hc := punctureCenter_norm_add_radius_lt_quarter hg j
      have htri : ‖oaiEuc2Iso.symm z‖ ≤ ‖oaiEuc2Iso.symm z - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
        have h1 : oaiEuc2Iso.symm z = (oaiEuc2Iso.symm z - punctureCenter g j) + punctureCenter g j := by abel
        conv_lhs => rw [h1]
        exact norm_add_le _ _
      rw [LinearIsometryEquiv.norm_map] at htri
      have hn : ‖(p_site j).inverse.parametrize z‖ = ‖oaiEuc2Iso.symm z - punctureCenter g j‖ / (scale * punctureRadius g) := by
        have h1 := oaiHandleSite_scaled_A9_inverse_norm g hg scale hs0 j (oaiEuc2Iso.symm z)
        rwa [oaiEuc2Iso.apply_symm_apply] at h1
      rw [hn, le_div_iff₀ hsr]; nlinarith
    rw [hΨbase_far z w hfar]; dsimp only [Φ_base_out]
    rw [hGext_eq_outer z (by linarith),
      hψ_fix _ (by rw [LinearIsometryEquiv.norm_map, hG_norm z (by linarith)]; exact hz78), hQ_eq]
  · intro j q hqO hqNot w hwR
    rw [hΨ_on_tor j q hqO w]
    by_cases hnear : ∃ y : ℂ, 8 / 15 < ‖y‖ ∧ ‖y‖ < 2 ∧ diskInTorus y = q
    · obtain ⟨y, hy1, hy2, rfl⟩ := hnear
      have hy_ge : 1 / (1 - 2 * δ_seam j) ≤ ‖y‖ := by
        by_contra hlt; push Not at hlt; exact hqNot ⟨y, closedDisk_mem.mpr hlt.le, rfl⟩
      rw [hΨtor_near j y w hy1 hy2, hΨtor_overlap j y w (Metric.ball_subset_ball hRfin_le_Rv hwR) hy_ge hy2.le]
    · have hnot2 : q ∉ diskInTorus '' ball 0 2 := by
        rintro ⟨y, hy2, hyEq⟩
        exact hnear ⟨y, (hOtor_diskInTorus (mem_ball_zero_iff.mp hy2).le).mp (hyEq.symm ▸ hqO), mem_ball_zero_iff.mp hy2, hyEq⟩
      exact hΨtor_far j q w hqO hnot2
  · rintro _ ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
    rw [S.thickening_eq]
    rcases C.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · exact Or.inl (hzero_base z hz)
    · rcases hp with ⟨j, rfl⟩
      by_cases hc : q ∈ diskInTorus '' unitCircleSet
      · rcases hc with ⟨u, hu, rfl⟩
        rw [← C.circle_identification ⟨j, rfl⟩ hu]
        exact Or.inl (hzero_base _ (C.circle_mem_puncturedDisk ⟨j, rfl⟩ hu))
      · obtain ⟨θφ, v, hθφ, _, hv, _, hEq⟩ := hzero_tor_strict j q hq hc
        exact Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θφ.1.1 θφ.2.1 v,
          ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, hEq.symm⟩)

#print axioms pullback_by_oai_framedSurface_A9
#print axioms exists_intrinsic_oai_stage_embedding_A9

end Poincare4DModern.Core
