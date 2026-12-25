import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 15–16 Stage 3 — Local Moves: Fig. 15.9 Push-Off & Immersed Whitney Move

Provides the two self-contained local 4D moves operating on a glued framed Whitney disc
`W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col` (`exists_framed_whitney_disc_on_collar_4d`):

1. **Part 1 — Smooth Framing Thinning, Clamping & Local Patch Replacement**:
   - `smoothClamp2DR`, `locally_injective_of_bij_fderiv_disc`, `locally_injective_of_bij_fderiv_sphere`,
   - `shrinkDiscFramingOnBall`, `replaceDiscByGlobalDiffeoOnBall`, `shrinkSphereFraming`,
   - `lift_diffeo_along_embedding_4d` (lifts any compactly supported `Φ : Euc4 ≃ₜ Euc4` through
     an arbitrary `C^∞` 4D embedding `E : U_E → M`).
2. **Part 2 — Explicit 1D Sigmoid `fig15_9Stretch`, Guiding-Arc Diffeo `parabGuidingArcDiffeo`,
   & Fig. 15.9 Push-Off (`exists_fig15_9_diffeo_on_whitney_4d`)**:
   - Straightens a transverse sheet `S_push` meeting `int(W)` along a clean guiding arc down to
     the bottom arc `α_F ⊂ F_bot`, lifts `fig15_9_diffeo_4d`, and pushes `S_push` completely off
     `int(W)` while creating exactly two opposite-sign transverse intersections with `F_bot`.
3. **Part 3 — `s`-Coordinate Separation of Self-Double Points & Variable-Width Immersed
   Whitney Move (`S_move ∘ K_B`)**:
   - Horizontal interior shear `Φ_c` making all self-double points of `W.wCore` have pairwise
     distinct `s`-coordinates while fixing `parabLensBdry4D`, `parabSheetF`, `parabSheetG`,
   - Exact framing-matching Whitney move `W.Ψ_W ∘ S_move ∘ K_B` replacing a local patch of `G`
     (sphere or disc) across `W`, eliminating `(p_+, p_-)` and replacing every transverse sheet
     (and every self-double point of `W`) by exact opposite-sign transverse pairs!
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

/-! ## Part 1 — Smooth Framing Thinning, Clamping, & Diffeomorphism Lifting -/

section LocalPatchAndLifting

/-- Rescaled smooth radial clamp `Euc 2 → Euc 2`: equals `id` on `closedBall 0 R` and
maps all of `Euc 2` strictly inside `Metric.ball 0 (2 * R)`. -/
def smoothClamp2DR (R : ℝ) (v : Euc 2) : Euc 2 :=
  R • smoothClamp2DUnit (R⁻¹ • v)

lemma smoothClamp2DR_contDiff (R : ℝ) : ContDiff ℝ ∞ (smoothClamp2DR R) :=
  (smoothClamp2DUnit_contDiff.comp (contDiff_id.const_smul R⁻¹)).const_smul R

lemma smoothClamp2DR_eq_self {R : ℝ} (hR : 0 < R) {v : Euc 2} (hv : ‖v‖ ≤ R) :
    smoothClamp2DR R v = v := by
  unfold smoothClamp2DR
  have h1 : ‖R⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
    exact hv
  rw [smoothClamp2DUnit_eq_self h1, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

lemma smoothClamp2DR_norm_lt {R : ℝ} (hR : 0 < R) (v : Euc 2) :
    ‖smoothClamp2DR R v‖ < 2 * R := by
  unfold smoothClamp2DR
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hlt := smoothClamp2DUnit_norm_lt_two (R⁻¹ • v)
  nlinarith only [hR, hlt]

lemma euc4ToEuc2Prod_contDiff : ContDiff ℝ ∞ euc4ToEuc2Prod := by
  have h1 : ContDiff ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 1] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff;
                       exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff])
  have h2 : ContDiff ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff;
                       exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff])
  exact h1.prodMk h2

lemma euc2ProdToEuc4_contDiff_local : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => fun k : Fin 4 => (![q.1 0, q.1 1, q.2 0, q.2 1] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Any `ContMDiff ∞` map `F : Euc4 → M` with bijective chart differential at `z₀` is injective
on an open neighborhood of `z₀`! -/
lemma exists_open_nhds_injOn_of_bij_fderiv_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hF_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    {z₀ : Euc4} (hz₀ : z₀ ∈ U)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀)) :
    ∃ W : Set Euc4, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧ Set.InjOn F W := by
  let e := chartAt Euc4 (F z₀)
  have he_src : F z₀ ∈ e.source := mem_chart_source Euc4 (F z₀)
  have hcd : ContDiffAt ℝ ∞ (e ∘ F) z₀ := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F z₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F z₀)) he_src
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp z₀ (hF_sm.contMDiffAt (hU.mem_nhds hz₀)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  refine ⟨ph.source ∩ U, ph.open_source.inter hU, ⟨hz₀_ph, hz₀⟩, Set.inter_subset_right, ?_⟩
  intro x hx y hy hEq
  exact ph.injOn hx.1 hy.1 (congrArg e hEq)

/-- Local injectivity on `StandardHandle` follows automatically from `ContMDiff ∞` + bijective `fderiv`. -/
lemma locally_injective_of_bij_fderiv_disc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} (hF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p))) :
    ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F (handleToEuc4 q)) U := by
  intro p
  obtain ⟨W, hW_open, hpW, _, hWinj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d isOpen_univ hF_sm.contMDiffOn (Set.mem_univ (handleToEuc4 p)) (hF_bij p)
  have hcont : Continuous handleToEuc4 := by
    have h1 : Continuous (fun q : StandardHandle => ((q.1 : Euc 2), (q.2 : Euc 2))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact euc2ProdToEuc4_contDiff_local.continuous.comp h1
  refine ⟨handleToEuc4 ⁻¹' W, (hW_open.preimage hcont).mem_nhds hpW, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hEq
  have h4 := hWinj hq₁ hq₂ hEq
  apply Prod.ext <;> apply Subtype.ext
  · have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  · have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) h4
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this

lemma sphereLocalParam4D_sphereLocalCoord4D (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with h
  · exact sphereS2HemispherePlus_uPlus (by linarith)
  · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)

/-- Local injectivity on `SphereS2 × ClosedD2` follows automatically from `ContMDiff ∞` + bijective `fderiv`. -/
lemma locally_injective_of_bij_fderiv_sphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc 3 × Euc 2 → M} (hF_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ F)
    (hF_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (x.1, v.1)) ∘ fun z : Euc4 => F (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => F (q.1.1, q.2.1)) U := by
  intro ⟨x, v⟩
  let locF : Euc4 → M := fun z => F (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hparam_sm : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hlocF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locF :=
    hF_sm.comp ((hparam_sm.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff
  have hloc_at : locF (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) = F (x.1, v.1) := by
    dsimp only [locF]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (locF (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) ∘ locF)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    rw [hloc_at]; exact hF_bij x v
  obtain ⟨W, hW_open, hzW, _, hWinj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d isOpen_univ hlocF_sm.contMDiffOn (Set.mem_univ _) hbij
  -- Map points `y ∈ SphereS2` near `x` smoothly into `Euc 2` via `sphereUPlus` or `sphereUMinus`!
  by_cases hx2 : 0 ≤ x.1 2
  · have hopen_hemi : IsOpen {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    have hcont_u : ContinuousOn (fun q : SphereS2 × ClosedD2 => euc2ProdToEuc4 (sphereUPlus q.1, q.2.1))
        ({y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} ×ˢ Set.univ) := by
      refine euc2ProdToEuc4_contDiff_local.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_subtype_val.comp continuous_snd).continuousOn)
      have hden_ne : ∀ q ∈ ({y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} ×ˢ (Set.univ : Set ClosedD2)),
          1 + q.1.1 2 ≠ 0 := fun q hq => by
        have hlt : -(1 / 2 : ℝ) < q.1.1 2 := hq.1
        linarith
      have hden : ContinuousOn (fun q : SphereS2 × ClosedD2 => 1 + q.1.1 2)
          ({y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} ×ˢ Set.univ) :=
        continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hpi : ContinuousOn (fun q : SphereS2 × ClosedD2 =>
          (![q.1.1 0 / (1 + q.1.1 2), q.1.1 1 / (1 + q.1.1 2)] : Fin 2 → ℝ))
          ({y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} ×ˢ Set.univ) :=
        continuousOn_pi.mpr fun k => by
          fin_cases k
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).continuousOn).div hden hden_ne
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).continuousOn).div hden hden_ne
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi
    let U : Set (SphereS2 × ClosedD2) :=
      ({y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} ×ˢ Set.univ) ∩
        (fun q : SphereS2 × ClosedD2 => euc2ProdToEuc4 (sphereUPlus q.1, q.2.1)) ⁻¹' W
    have hU_open : IsOpen U := hcont_u.isOpen_inter_preimage (hopen_hemi.prod isOpen_univ) hW_open
    have hx_coord : sphereLocalCoord4D x = sphereUPlus x := by unfold sphereLocalCoord4D; exact if_pos hx2
    have hxv_U : (x, v) ∈ U := ⟨⟨by change -(1 / 2 : ℝ) < x.1 2; linarith, trivial⟩, by simpa [← hx_coord] using hzW⟩
    refine ⟨U, hU_open.mem_nhds hxv_U, ?_⟩
    intro q₁ hq₁ q₂ hq₂ hEq
    have hloc_q : ∀ q ∈ U, locF (euc2ProdToEuc4 (sphereUPlus q.1, q.2.1)) = F (q.1.1, q.2.1) := fun q hq => by
      dsimp only [locF]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hpar : sphereLocalParam4D x (sphereUPlus q.1) = q.1.1 := by
        unfold sphereLocalParam4D; rw [if_pos hx2]
        have hlt : -(1 / 2 : ℝ) < q.1.1 2 := hq.1.1
        exact sphereS2HemispherePlus_uPlus (by linarith)
      rw [hpar]
    have h4 := hWinj hq₁.2 hq₂.2 ((hloc_q q₁ hq₁).trans (hEq.trans (hloc_q q₂ hq₂).symm))
    have hu : sphereUPlus q₁.1 = sphereUPlus q₂.1 := by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hv : q₁.2 = q₂.2 := Subtype.ext (by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) h4
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    have hq1_eq : q₁.1 = q₂.1 := Subtype.ext (by
      have hlt1 : -(1 / 2 : ℝ) < q₁.1.1 2 := hq₁.1.1
      have hlt2 : -(1 / 2 : ℝ) < q₂.1.1 2 := hq₂.1.1
      rw [← sphereS2HemispherePlus_uPlus (by linarith : -1 < q₁.1.1 2),
        ← sphereS2HemispherePlus_uPlus (by linarith : -1 < q₂.1.1 2), hu])
    exact Prod.ext hq1_eq hv
  · push Not at hx2
    have hopen_hemi : IsOpen {y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    have hcont_u : ContinuousOn (fun q : SphereS2 × ClosedD2 => euc2ProdToEuc4 (sphereUMinus q.1, q.2.1))
        ({y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} ×ˢ Set.univ) := by
      refine euc2ProdToEuc4_contDiff_local.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_subtype_val.comp continuous_snd).continuousOn)
      have hden_ne : ∀ q ∈ ({y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} ×ˢ (Set.univ : Set ClosedD2)),
          1 - q.1.1 2 ≠ 0 := fun q hq => by
        have hlt : q.1.1 2 < (1 / 2 : ℝ) := hq.1
        linarith
      have hden : ContinuousOn (fun q : SphereS2 × ClosedD2 => 1 - q.1.1 2)
          ({y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} ×ˢ Set.univ) :=
        continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hpi : ContinuousOn (fun q : SphereS2 × ClosedD2 =>
          (![q.1.1 0 / (1 - q.1.1 2), -(q.1.1 1 / (1 - q.1.1 2))] : Fin 2 → ℝ))
          ({y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} ×ˢ Set.univ) :=
        continuousOn_pi.mpr fun k => by
          fin_cases k
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).continuousOn).div hden hden_ne
          · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).continuousOn).div hden hden_ne).neg
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi
    let U : Set (SphereS2 × ClosedD2) :=
      ({y : SphereS2 | y.1 2 < (1 / 2 : ℝ)} ×ˢ Set.univ) ∩
        (fun q : SphereS2 × ClosedD2 => euc2ProdToEuc4 (sphereUMinus q.1, q.2.1)) ⁻¹' W
    have hU_open : IsOpen U := hcont_u.isOpen_inter_preimage (hopen_hemi.prod isOpen_univ) hW_open
    have hx_coord : sphereLocalCoord4D x = sphereUMinus x := by
      unfold sphereLocalCoord4D; exact if_neg (not_le.mpr hx2)
    have hxv_U : (x, v) ∈ U := ⟨⟨by change x.1 2 < (1 / 2 : ℝ); linarith, trivial⟩, by simpa [← hx_coord] using hzW⟩
    refine ⟨U, hU_open.mem_nhds hxv_U, ?_⟩
    intro q₁ hq₁ q₂ hq₂ hEq
    have hloc_q : ∀ q ∈ U, locF (euc2ProdToEuc4 (sphereUMinus q.1, q.2.1)) = F (q.1.1, q.2.1) := fun q hq => by
      dsimp only [locF]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hpar : sphereLocalParam4D x (sphereUMinus q.1) = q.1.1 := by
        unfold sphereLocalParam4D; rw [if_neg (not_le.mpr hx2)]
        have hlt : q.1.1 2 < (1 / 2 : ℝ) := hq.1.1
        exact sphereS2HemisphereMinusOriented_uMinus (by linarith)
      rw [hpar]
    have h4 := hWinj hq₁.2 hq₂.2 ((hloc_q q₁ hq₁).trans (hEq.trans (hloc_q q₂ hq₂).symm))
    have hu : sphereUMinus q₁.1 = sphereUMinus q₂.1 := by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hv : q₁.2 = q₂.2 := Subtype.ext (by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) h4
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    have hq1_eq : q₁.1 = q₂.1 := Subtype.ext (by
      have hlt1 : q₁.1.1 2 < (1 / 2 : ℝ) := hq₁.1.1
      have hlt2 : q₂.1.1 2 < (1 / 2 : ℝ) := hq₂.1.1
      rw [← sphereS2HemisphereMinusOriented_uMinus (by linarith : q₁.1.1 2 < 1),
        ← sphereS2HemisphereMinusOriented_uMinus (by linarith : q₂.1.1 2 < 1), hu])
    exact Prod.ext hq1_eq hv

/-- Smooth bump scale factor `= η` on `closedBall u₀ R`, `= 1` outside `ball u₀ (2 * R)`. -/
def discThinScale (u₀ : Euc 2) (R η : ℝ) (u : Euc 2) : ℝ :=
  η + (1 - η) * Real.smoothTransition ((‖u - u₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2))

lemma discThinScale_contDiff (u₀ : Euc 2) (R η : ℝ) : ContDiff ℝ ∞ (discThinScale u₀ R η) := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u - u₀‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u - u₀‖ ^ 2) = fun u => (u 0 - u₀ 0) ^ 2 + (u 1 - u₀ 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2))
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const (3 * R ^ 2))))

lemma discThinScale_eq_eta (u₀ : Euc 2) {R : ℝ} (hR : 0 < R) (η : ℝ) {u : Euc 2} (hu : ‖u - u₀‖ ≤ R) :
    discThinScale u₀ R η u = η := by
  unfold discThinScale
  have hsq : ‖u - u₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (u - u₀)]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
    mul_zero, add_zero]

lemma discThinScale_eq_one (u₀ : Euc 2) {R : ℝ} (hR : 0 < R) (η : ℝ) {u : Euc 2} (hu : 2 * R ≤ ‖u - u₀‖) :
    discThinScale u₀ R η u = 1 := by
  unfold discThinScale
  have hsq : 4 * R ^ 2 ≤ ‖u - u₀‖ ^ 2 := by nlinarith [norm_nonneg (u - u₀)]
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by positivity)]; linarith), mul_one]
  ring

lemma discThinScale_bounds (u₀ : Euc 2) (R : ℝ) {η : ℝ} (hη1 : η ≤ 1) (u : Euc 2) :
    η ≤ discThinScale u₀ R η u ∧ discThinScale u₀ R η u ≤ 1 := by
  unfold discThinScale
  have h0 := Real.smoothTransition.nonneg ((‖u - u₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  have h1 := Real.smoothTransition.le_one ((‖u - u₀‖ ^ 2 - R ^ 2) / (3 * R ^ 2))
  constructor <;> nlinarith

/-- Smoothly shrink the normal framing of a `CInfFramedDisc b` to scale `η` on `closedBall u₀ R`
(fixing the framing outside `ball u₀ (2 * R)` and preserving `core`, `range`, and bijective `fderiv`
everywhere, while clamping `v` outside `‖v‖ ≤ 3/2` so `‖v‖` stays `< 3` globally)! -/
def shrinkDiscFramingOnBall
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (u₀ : Euc 2) {R η : ℝ} (hR : 0 < R) (hBall : Metric.closedBall u₀ (2 * R) ⊆ OpenD2)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    { D' : CInfFramedDisc b //
      (∀ x : ClosedD2, D'.core x = D.core x) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ p : StandardHandle, 2 * R ≤ ‖(p.1 : Euc 2) - u₀‖ → D'.framing p = D.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ R →
        D'.extMap z = D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
          η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) } := by
  let thinMap : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      discThinScale u₀ R η (euc4ToEuc2Prod z).1 • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)
  have hthin_cd : ContDiff ℝ ∞ thinMap :=
    euc2ProdToEuc4_contDiff_local.comp
      ((contDiff_fst.comp euc4ToEuc2Prod_contDiff).prodMk
        (((discThinScale_contDiff u₀ R η).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).smul
          ((smoothClamp2DR_contDiff (3 / 2)).comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff))))
  have hthin_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ thinMap (handleToEuc4 p)) := by
    intro p
    let z₀ := handleToEuc4 p
    let thinNoClamp : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, discThinScale u₀ R η (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
    have hnc_cd : ContDiff ℝ ∞ thinNoClamp :=
      euc2ProdToEuc4_contDiff_local.comp
        ((contDiff_fst.comp euc4ToEuc2Prod_contDiff).prodMk
          (((discThinScale_contDiff u₀ R η).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).smul
            (contDiff_snd.comp euc4ToEuc2Prod_contDiff)))
    have hev : thinMap =ᶠ[𝓝 z₀] thinNoClamp := by
      have hopen : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        isOpen_lt (contDiff_snd.comp euc4ToEuc2Prod_contDiff).continuous.norm continuous_const
      have hz₀_in : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
        change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        linarith
      filter_upwards [hopen.mem_nhds hz₀_in] with z hz
      dsimp only [thinMap, thinNoClamp]
      rw [smoothClamp2DR_eq_self (by norm_num) hz.le]
    rw [hev.fderiv_eq]
    have hdiff := hnc_cd.differentiable (by simp) z₀
    have hinj : Function.Injective (fderiv ℝ thinNoClamp z₀) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hproj : ∀ k : Fin 4, (fderiv ℝ thinNoClamp z₀ v) k = fderiv ℝ (fun w => thinNoClamp w k) z₀ v := fun k => by
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z₀ hdiff.hasFDerivAt).fderiv
        exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
      have hv0 : v 0 = 0 := by
        have hEq : (fun w : Euc4 => thinNoClamp w 0) = fun w => w 0 := funext fun _ => rfl
        have h0 := hproj 0; rw [hEq, hv] at h0
        change (0 : ℝ) = fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z₀ v at h0
        rw [ContinuousLinearMap.fderiv] at h0; exact h0.symm
      have hv1 : v 1 = 0 := by
        have hEq : (fun w : Euc4 => thinNoClamp w 1) = fun w => w 1 := funext fun _ => rfl
        have h1 := hproj 1; rw [hEq, hv] at h1
        change (0 : ℝ) = fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z₀ v at h1
        rw [ContinuousLinearMap.fderiv] at h1; exact h1.symm
      have hline : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hz0 : z₀ + (0 : ℝ) • v = z₀ := by simp
      have hsc_pos : 0 < discThinScale u₀ R η (euc4ToEuc2Prod z₀).1 :=
        lt_of_lt_of_le hη0 (discThinScale_bounds u₀ R hη1 _).1
      have hcoord : ∀ k : Fin 2, v ⟨k.1 + 2, by omega⟩ = 0 := fun k => by
        have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) ⟨k.1 + 2, by omega⟩).hasFDerivAt.comp z₀ hdiff.hasFDerivAt)
        rw [← hz0] at hfd
        have hcomp := hfd.comp_hasDerivAt 0 hline
        rw [hz0] at hcomp
        have hcomp' : HasDerivAt (fun t : ℝ => thinNoClamp (z₀ + t • v) ⟨k.1 + 2, by omega⟩)
            ((fderiv ℝ thinNoClamp z₀ v) ⟨k.1 + 2, by omega⟩) 0 :=
          hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        have hEq_t : (fun t : ℝ => thinNoClamp (z₀ + t • v) ⟨k.1 + 2, by omega⟩) =
            fun t => discThinScale u₀ R η (euc4ToEuc2Prod z₀).1 * (z₀ ⟨k.1 + 2, by omega⟩ + t * v ⟨k.1 + 2, by omega⟩) := by
          funext t
          have h1eq : (euc4ToEuc2Prod (z₀ + t • v)).1 = (euc4ToEuc2Prod z₀).1 := by
            ext i; fin_cases i <;> simp [euc4ToEuc2Prod, hv0, hv1]
          fin_cases k
          · change (discThinScale u₀ R η (euc4ToEuc2Prod (z₀ + t • v)).1 • (euc4ToEuc2Prod (z₀ + t • v)).2) 0 = _
            rw [h1eq]; simp [euc4ToEuc2Prod]
          · change (discThinScale u₀ R η (euc4ToEuc2Prod (z₀ + t • v)).1 • (euc4ToEuc2Prod (z₀ + t • v)).2) 1 = _
            rw [h1eq]; simp [euc4ToEuc2Prod]
        have hlin_t : HasDerivAt (fun t : ℝ => discThinScale u₀ R η (euc4ToEuc2Prod z₀).1 *
            (z₀ ⟨k.1 + 2, by omega⟩ + t * v ⟨k.1 + 2, by omega⟩))
            (discThinScale u₀ R η (euc4ToEuc2Prod z₀).1 * v ⟨k.1 + 2, by omega⟩) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (z₀ ⟨k.1 + 2, by omega⟩)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (v ⟨k.1 + 2, by omega⟩))).const_mul _
        rw [hEq_t] at hcomp'
        have hval := hcomp'.unique hlin_t
        rw [hv] at hval
        exact (mul_eq_zero.mp hval.symm).resolve_left hsc_pos.ne'
      have hv2 : v 2 = 0 := hcoord 0
      have hv3 : v 3 = 0 := hcoord 1
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F' : Euc4 → M := D.extMap ∘ thinMap
  have hF'_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F' := D.contMDiff_extMap.comp hthin_cd.contMDiff
  have hthin_handle : ∀ p : StandardHandle,
      ∃ v' : ClosedD2, ‖(v' : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ ∧
        thinMap (handleToEuc4 p) = handleToEuc4 (p.1, v') := fun p => by
    have hsc := discThinScale_bounds u₀ R hη1 p.1.1
    have hcl : smoothClamp2DR (3 / 2) p.2.1 = p.2.1 :=
      smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    let v' : ClosedD2 := ⟨discThinScale u₀ R η p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hη0 hsc.1)]
      have hp2 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith only [hsc.2, hp2, norm_nonneg (p.2 : Euc 2)]⟩
    refine ⟨v', ?_, ?_⟩
    · change ‖discThinScale u₀ R η p.1.1 • p.2.1‖ ≤ ‖(p.2 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hη0 hsc.1)]
      nlinarith only [hsc.2, norm_nonneg (p.2 : Euc 2)]
    · dsimp only [thinMap, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcl]
  have hF'_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ (chartAt Euc4 (F' (handleToEuc4 p)) ∘ F') (handleToEuc4 p)) := by
    intro p
    obtain ⟨v', _, hth⟩ := hthin_handle p
    have hF_eq : F' (handleToEuc4 p) = D.extMap (handleToEuc4 (p.1, v')) := by
      change D.extMap (thinMap (handleToEuc4 p)) = _; rw [hth]
    have hd_D : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 (p.1, v'))) ∘ D.extMap) (handleToEuc4 (p.1, v')) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (D.extMap (handleToEuc4 (p.1, v')))) (D.extMap (handleToEuc4 (p.1, v'))) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hch : fderiv ℝ (chartAt Euc4 (F' (handleToEuc4 p)) ∘ F') (handleToEuc4 p) =
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 (p.1, v'))) ∘ D.extMap) (handleToEuc4 (p.1, v'))).comp
          (fderiv ℝ thinMap (handleToEuc4 p)) := by
      have hd_D' : HasFDerivAt (chartAt Euc4 (D.extMap (handleToEuc4 (p.1, v'))) ∘ D.extMap)
          (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 (p.1, v'))) ∘ D.extMap) (handleToEuc4 (p.1, v')))
          (thinMap (handleToEuc4 p)) := hth.symm ▸ hd_D.hasFDerivAt
      rw [hF_eq]
      exact (hd_D'.comp (handleToEuc4 p) (hthin_cd.differentiable (by simp) _).hasFDerivAt).fderiv
    rw [hch]
    exact (hD_bij (p.1, v')).comp (hthin_bij p)
  have hcont_h : Continuous handleToEuc4 :=
    euc2ProdToEuc4_contDiff_local.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hbdy_ge : ∀ p : attachingRegion, 2 * R ≤ ‖(p.1.1 : Euc 2) - u₀‖ := by
    intro p; by_contra hlt; push Not at hlt
    have hopen : (p.1.1 : Euc 2) ∈ OpenD2 := hBall (mem_closedBall_iff_norm.mpr hlt.le)
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hlt1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen
    linarith
  let D' : CInfFramedDisc b :=
    { framing := ⟨fun p => F' (handleToEuc4 p), hF'_sm.continuous.comp hcont_h⟩
      agrees_boundary := fun p => by
        change D.extMap (thinMap (handleToEuc4 p.1)) = b.map p
        have hcl : smoothClamp2DR (3 / 2) p.1.2.1 = p.1.2.1 :=
          smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp p.1.2.2).trans (by norm_num))
        have hth : thinMap (handleToEuc4 p.1) = handleToEuc4 p.1 := by
          dsimp only [thinMap, handleToEuc4]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcl, discThinScale_eq_one u₀ hR η (hbdy_ge p), one_smul]
        rw [hth, D.extMap_eq p.1, D.agrees_boundary p]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
        obtain ⟨v', _, hth⟩ := hthin_handle p
        have hmem : F' (handleToEuc4 p) ∈ Set.range D.framing := by
          change D.extMap (thinMap (handleToEuc4 p)) ∈ _
          rw [hth, D.extMap_eq (p.1, v')]; exact ⟨(p.1, v'), rfl⟩
        exact Set.disjoint_left.mp D.disjoint_K hmem hyK
      locally_injective := locally_injective_of_bij_fderiv_disc hF'_sm hF'_bij
      extMap := F'
      contMDiff_extMap := hF'_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D', ?_, ?_, ?_, ?_, ?_, hF'_bij⟩
  · intro x
    change D.extMap (thinMap (handleToEuc4 (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩))) = D.core x
    have hcl : smoothClamp2DR (3 / 2) (0 : Euc 2) = 0 := smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num)
    have hth : thinMap (handleToEuc4 (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
      dsimp only [thinMap, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcl, smul_zero]
    rw [hth, D.extMap_eq]; rfl
  · rintro _ ⟨p, rfl⟩
    obtain ⟨v', _, hth⟩ := hthin_handle p
    change D.extMap (thinMap (handleToEuc4 p)) ∈ Set.range D.framing
    rw [hth, D.extMap_eq]; exact ⟨(p.1, v'), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v', hv', hth⟩ := hthin_handle p
    change D.extMap (thinMap (handleToEuc4 p)) ∈ D.framing '' handleInterior
    rw [hth, D.extMap_eq]
    exact ⟨(p.1, v'), ⟨hp.1, mem_ball_zero_iff.mpr (lt_of_le_of_lt hv' (mem_ball_zero_iff.mp hp.2))⟩, rfl⟩
  · intro p hp
    change D.extMap (thinMap (handleToEuc4 p)) = D.framing p
    have hcl : smoothClamp2DR (3 / 2) p.2.1 = p.2.1 :=
      smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    have hth : thinMap (handleToEuc4 p) = handleToEuc4 p := by
      dsimp only [thinMap, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcl, discThinScale_eq_one u₀ hR η hp, one_smul]
    rw [hth, D.extMap_eq p]
  · intro z hz
    change D.extMap (thinMap z) = _
    dsimp only [thinMap]; rw [discThinScale_eq_eta u₀ hR η hz]

/-- Replace a `CInfFramedDisc b` on `ball u₀ R ⊂ closedBall u₀ (2 * R) ⊆ OpenD2` by applying a
global `C^∞` diffeomorphism `Ψ : M ≃ₜ M` supported inside a closed set `U_supp` that avoids
`D.core '' {R/2 ≤ ‖u - u₀‖ ≤ R}`! Automatically thins the normal framing inside `ball u₀ (2 * R)`
so the patch glues smoothly across `∂ball u₀ R × Euc 2` with ZERO movement outside `ball u₀ R`! -/
theorem replaceDiscByGlobalDiffeoOnBall
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {u₀ : Euc 2} {R : ℝ} (hR : 0 < R) (hBall : Metric.closedBall u₀ (2 * R) ⊆ OpenD2)
    (Ψ : M ≃ₜ M)
    (hΨ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    (hΨ_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm)
    {U_supp : Set M} (hUsupp_cl : IsClosed U_supp)
    (hΨ_out : ∀ y, y ∉ U_supp → Ψ y = y)
    (hUsupp_K : Disjoint U_supp K)
    (hAnn_avoid : ∀ u : Euc 2, R / 2 ≤ ‖u - u₀‖ → ‖u - u₀‖ ≤ R →
      D.extMap (euc2ProdToEuc4 (u, 0)) ∉ U_supp) :
    ∃ D_new : CInfFramedDisc b,
      (∀ x : ClosedD2, D_new.core x = if ‖(x : Euc 2) - u₀‖ < R then Ψ (D.core x) else D.core x) ∧
      (∀ p : StandardHandle, 2 * R ≤ ‖(p.1 : Euc 2) - u₀‖ → D_new.framing p = D.framing p) ∧
      Set.range D_new.framing ⊆ Set.range D.framing ∪ U_supp ∧
      D_new.framing '' handleInterior ⊆ D.framing '' handleInterior ∪ U_supp ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_new.extMap (handleToEuc4 p)) ∘ D_new.extMap) (handleToEuc4 p))) := by
  -- Step 1: Choose `η ∈ (0, 1]` so `D.extMap (u, v) ∉ U_supp` for `R/2 ≤ ‖u - u₀‖ ≤ R` and `‖v‖ ≤ 3 * η`!
  let A_ann : Set (Euc 2) := {u : Euc 2 | R / 2 ≤ ‖u - u₀‖ ∧ ‖u - u₀‖ ≤ R}
  have hAann_cpt : IsCompact A_ann :=
    (isCompact_closedBall u₀ R).inter_left (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  let K_ann4 : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' A_ann
  have hKann4_cpt : IsCompact K_ann4 :=
    hAann_cpt.image (euc2ProdToEuc4_contDiff_local.continuous.comp (continuous_id.prodMk continuous_const))
  have hKann4_sub : K_ann4 ⊆ D.extMap ⁻¹' U_suppᶜ := by
    rintro _ ⟨u, hu, rfl⟩; exact hAnn_avoid u hu.1 hu.2
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hKann4_cpt.exists_thickening_subset_open (hUsupp_cl.isOpen_compl.preimage D.contMDiff_extMap.continuous) hKann4_sub
  let η : ℝ := min 1 (r_th / 4)
  have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_th : 3 * η < r_th := by have : η ≤ r_th / 4 := min_le_right _ _; linarith only [this, hrth_pos]
  obtain ⟨D_thin, hDt_core, hDt_rng, hDt_int, hDt_out, hDt_in, hDt_bij⟩ :=
    shrinkDiscFramingOnBall D hD_bij u₀ hR hBall hη0 hη1
  have hDt_ann_avoid : ∀ z : Euc4, R / 2 ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ → ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ R →
      D_thin.extMap z ∉ U_supp := by
    intro z h1 h2
    rw [hDt_in z h2]
    refine hrth_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
      ⟨(euc4ToEuc2Prod z).1, ⟨h1, h2⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 =
        ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hEq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ =
        ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ := by
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have hlt3 : ‖smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ < 3 := by
      have := smoothClamp2DR_norm_lt (by norm_num : (0 : ℝ) < 3 / 2) (euc4ToEuc2Prod z).2
      linarith
    nlinarith only [hη0, hlt3, hη_th]
  -- Step 2: Patch `D_thin` by `Ψ` strictly inside `‖u - u₀‖ < R`!
  let F_new : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - u₀‖ < R then Ψ (D_thin.extMap z) else D_thin.extMap z
  have hFnew_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_new := by
    intro z
    by_cases hz : ‖(euc4ToEuc2Prod z).1 - u₀‖ < R
    · have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - u₀‖ < R} :=
        isOpen_lt (((contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous.sub continuous_const).norm) continuous_const
      refine (hΨ_sm.comp D_thin.contMDiff_extMap).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      dsimp only [F_new, Function.comp_def]; rw [if_pos hw]
    · push Not at hz
      have hopen : IsOpen {w : Euc4 | R / 2 < ‖(euc4ToEuc2Prod w).1 - u₀‖} :=
        isOpen_lt continuous_const (((contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous.sub continuous_const).norm)
      refine D_thin.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (by change R / 2 < ‖(euc4ToEuc2Prod z).1 - u₀‖; linarith only [hz, hR])] with w hw
      dsimp only [F_new]; split_ifs with hwR
      · exact hΨ_out _ (hDt_ann_avoid w hw.le hwR.le)
      · rfl
  have hΨ_bij_at : ∀ y : M, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Ψ y) ∘ Ψ ∘ (chartAt Euc4 y).symm) (chartAt Euc4 y y)) := by
    intro y
    let e₁ := chartAt Euc4 y
    let e₂ := chartAt Euc4 (Ψ y)
    have hfwd : ContDiffAt ℝ ∞ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ y) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Ψ y) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ y)) (mem_chart_source Euc4 (Ψ y))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ y) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (e₁.map_source (mem_chart_source Euc4 y))
      have hinv : e₁.symm (e₁ y) = y := e₁.left_inv (mem_chart_source Euc4 y)
      have hΨe1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ e₁.symm) (e₁ y) :=
        (hΨ_sm (e₁.symm (e₁ y))).comp (e₁ y) h2
      have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ ((Ψ ∘ e₁.symm) (e₁ y)) := by
        simpa [Function.comp_def, hinv] using h1
      exact contMDiffAt_iff_contDiffAt.mp (h1'.comp (e₁ y) hΨe1)
    have hinv : ContDiffAt ℝ ∞ (e₁ ∘ Ψ.symm ∘ e₂.symm) (e₂ (Ψ y)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ y :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source Euc4 y)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Ψ y)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ y)) (e₂.map_source (mem_chart_source Euc4 (Ψ y)))
      have hinv2 : e₂.symm (e₂ (Ψ y)) = Ψ y := e₂.left_inv (mem_chart_source Euc4 (Ψ y))
      have hsym : Ψ.symm (Ψ y) = y := Ψ.symm_apply_apply y
      have hΨe2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ.symm ∘ e₂.symm) (e₂ (Ψ y)) :=
        (hΨ_symm_sm (e₂.symm (e₂ (Ψ y)))).comp (e₂ (Ψ y)) h2
      have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ ((Ψ.symm ∘ e₂.symm) (e₂ (Ψ y))) := by
        simpa [Function.comp_def, hinv2, hsym] using h1
      exact contMDiffAt_iff_contDiffAt.mp (h1'.comp (e₂ (Ψ y)) hΨe2)
    have hev_id : ((e₁ ∘ Ψ.symm ∘ e₂.symm) ∘ (e₂ ∘ Ψ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ y)] id := by
      have hU_open : IsOpen (e₁.target ∩ (e₁.symm ⁻¹' (e₁.source ∩ Ψ ⁻¹' e₂.source))) :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
          (e₁.open_source.inter (e₂.open_source.preimage hΨ_sm.continuous))
      have hy_U : e₁ y ∈ e₁.target ∩ (e₁.symm ⁻¹' (e₁.source ∩ Ψ ⁻¹' e₂.source)) := by
        refine ⟨e₁.map_source (mem_chart_source Euc4 y), ?_⟩
        rw [Set.mem_preimage, e₁.left_inv (mem_chart_source Euc4 y)]
        exact ⟨mem_chart_source Euc4 y, mem_chart_source Euc4 (Ψ y)⟩
      filter_upwards [hU_open.mem_nhds hy_U] with w hw
      simp only [Function.comp_def, id_eq]
      rw [e₂.left_inv hw.2.2, Ψ.symm_apply_apply, e₁.right_inv hw.1]
    have hval : (e₂ ∘ Ψ ∘ e₁.symm) (e₁ y) = e₂ (Ψ y) := by
      simp only [Function.comp_def]; rw [e₁.left_inv (mem_chart_source Euc4 y)]
    have hinv' : ContDiffAt ℝ ∞ (e₁ ∘ Ψ.symm ∘ e₂.symm) ((e₂ ∘ Ψ ∘ e₁.symm) (e₁ y)) := hval.symm ▸ hinv
    have hcomp := ((hinv'.differentiableAt (by simp)).hasFDerivAt.comp (e₁ y)
      (hfwd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hev_id.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ y)) := fun v₁ v₂ hEq => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFnew_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_new (handleToEuc4 p)) ∘ F_new) (handleToEuc4 p)) := by
    intro p
    let z₀ := handleToEuc4 p
    by_cases hz : ‖(euc4ToEuc2Prod z₀).1 - u₀‖ < R
    · have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - u₀‖ < R} :=
        isOpen_lt (((contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous.sub continuous_const).norm) continuous_const
      have hF_eq : F_new z₀ = Ψ (D_thin.extMap z₀) := if_pos hz
      let e₁ := chartAt Euc4 (D_thin.extMap z₀)
      let e₂ := chartAt Euc4 (Ψ (D_thin.extMap z₀))
      have hev : (chartAt Euc4 (F_new z₀) ∘ F_new) =ᶠ[𝓝 z₀]
          ((e₂ ∘ Ψ ∘ e₁.symm) ∘ (e₁ ∘ D_thin.extMap)) := by
        have hO : IsOpen ({w : Euc4 | ‖(euc4ToEuc2Prod w).1 - u₀‖ < R} ∩ D_thin.extMap ⁻¹' e₁.source) :=
          hopen.inter (e₁.open_source.preimage D_thin.contMDiff_extMap.continuous)
        filter_upwards [hO.mem_nhds ⟨hz, mem_chart_source Euc4 _⟩] with w hw
        have hw1 : ‖(euc4ToEuc2Prod w).1 - u₀‖ < R := hw.1
        simp only [Function.comp_def, hF_eq, F_new]
        rw [if_pos hw1, e₁.left_inv hw.2]
      rw [hev.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (e₁ ∘ D_thin.extMap) z₀ := by
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (D_thin.extMap z₀) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp z₀ D_thin.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (e₂ ∘ Ψ ∘ e₁.symm) (e₁ (D_thin.extMap z₀)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Ψ (D_thin.extMap z₀)) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ (D_thin.extMap z₀)) :=
          contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (e₁.map_source (mem_chart_source Euc4 _))
        have hinv := e₁.left_inv (mem_chart_source Euc4 (D_thin.extMap z₀))
        have hΨe1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ e₁.symm) (e₁ (D_thin.extMap z₀)) :=
          (hΨ_sm (e₁.symm (e₁ (D_thin.extMap z₀)))).comp (e₁ (D_thin.extMap z₀)) h2
        have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ ((Ψ ∘ e₁.symm) (e₁ (D_thin.extMap z₀))) := by
          simpa [Function.comp_def, hinv] using h1
        exact (contMDiffAt_iff_contDiffAt.mp (h1'.comp (e₁ (D_thin.extMap z₀)) hΨe1)).differentiableAt (by simp)
      rw [(hd2.hasFDerivAt.comp z₀ hd1.hasFDerivAt).fderiv]
      exact (hΨ_bij_at (D_thin.extMap z₀)).comp (hDt_bij p)
    · push Not at hz
      have hopen : IsOpen {w : Euc4 | R / 2 < ‖(euc4ToEuc2Prod w).1 - u₀‖} :=
        isOpen_lt continuous_const (((contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous.sub continuous_const).norm)
      have hF_eq : F_new z₀ = D_thin.extMap z₀ := if_neg (not_lt.mpr hz)
      have hev : (chartAt Euc4 (F_new z₀) ∘ F_new) =ᶠ[𝓝 z₀] (chartAt Euc4 (D_thin.extMap z₀) ∘ D_thin.extMap) := by
        filter_upwards [hopen.mem_nhds (by change R / 2 < ‖(euc4ToEuc2Prod z₀).1 - u₀‖; linarith only [hz, hR])] with w hw
        simp only [Function.comp_def, hF_eq, F_new]; split_ifs with hwR
        · rw [hΨ_out _ (hDt_ann_avoid w hw.le hwR.le)]
        · rfl
      rw [hev.fderiv_eq]; exact hDt_bij p
  have hcont_h : Continuous handleToEuc4 :=
    euc2ProdToEuc4_contDiff_local.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hbdy_ge : ∀ p : attachingRegion, 2 * R ≤ ‖(p.1.1 : Euc 2) - u₀‖ := by
    intro p; by_contra hlt; push Not at hlt
    have hopen : (p.1.1 : Euc 2) ∈ OpenD2 := hBall (mem_closedBall_iff_norm.mpr hlt.le)
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hlt1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen
    linarith
  have hΨ_mem_U : ∀ y : M, y ∈ U_supp → Ψ y ∈ U_supp := by
    intro y hy; by_contra hnot
    have h1 := hΨ_out (Ψ y) hnot
    exact hnot ((Ψ.injective h1).symm ▸ hy)
  let D_new : CInfFramedDisc b :=
    { framing := ⟨fun p => F_new (handleToEuc4 p), hFnew_sm.continuous.comp hcont_h⟩
      agrees_boundary := fun p => by
        change F_new (handleToEuc4 p.1) = b.map p
        dsimp only [F_new]
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
          if_neg (not_lt.mpr (by linarith only [hbdy_ge p, hR]))]
        exact (D_thin.extMap_eq p.1).trans (D_thin.agrees_boundary p)
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
        change F_new (handleToEuc4 p) ∈ K at hyK
        dsimp only [F_new] at hyK; split_ifs at hyK
        · by_cases hU : D_thin.extMap (handleToEuc4 p) ∈ U_supp
          · exact Set.disjoint_left.mp hUsupp_K (hΨ_mem_U _ hU) hyK
          · rw [hΨ_out _ hU, D_thin.extMap_eq] at hyK
            exact Set.disjoint_left.mp D_thin.disjoint_K ⟨p, rfl⟩ hyK
        · rw [D_thin.extMap_eq] at hyK
          exact Set.disjoint_left.mp D_thin.disjoint_K ⟨p, rfl⟩ hyK
      locally_injective := locally_injective_of_bij_fderiv_disc hFnew_sm hFnew_bij
      extMap := F_new
      contMDiff_extMap := hFnew_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D_new, ?_, ?_, ?_, ?_, hFnew_bij⟩
  · intro x
    let p₀ : StandardHandle := (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    change F_new (handleToEuc4 p₀) = _
    have hp1 : (euc4ToEuc2Prod (handleToEuc4 p₀)).1 = x.1 := by simp [handleToEuc4, p₀]
    dsimp only [F_new]; rw [hp1]
    split_ifs <;> rw [D_thin.extMap_eq]
    · exact congrArg _ (hDt_core x)
    · exact hDt_core x
  · intro p hp
    change F_new (handleToEuc4 p) = D.framing p
    have hp1 : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by simp [handleToEuc4]
    dsimp only [F_new]; rw [hp1, if_neg (not_lt.mpr (by linarith only [hp, hR])), D_thin.extMap_eq]
    exact hDt_out p hp
  · rintro _ ⟨p, rfl⟩
    change F_new (handleToEuc4 p) ∈ Set.range D.framing ∪ U_supp
    dsimp only [F_new]; split_ifs
    · by_cases hU : D_thin.extMap (handleToEuc4 p) ∈ U_supp
      · exact Or.inr (hΨ_mem_U _ hU)
      · rw [hΨ_out _ hU, D_thin.extMap_eq]; exact Or.inl (hDt_rng ⟨p, rfl⟩)
    · rw [D_thin.extMap_eq]; exact Or.inl (hDt_rng ⟨p, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    change F_new (handleToEuc4 p) ∈ D.framing '' handleInterior ∪ U_supp
    dsimp only [F_new]; split_ifs
    · by_cases hU : D_thin.extMap (handleToEuc4 p) ∈ U_supp
      · exact Or.inr (hΨ_mem_U _ hU)
      · rw [hΨ_out _ hU, D_thin.extMap_eq]; exact Or.inl (hDt_int ⟨p, hp, rfl⟩)
    · rw [D_thin.extMap_eq]; exact Or.inl (hDt_int ⟨p, hp, rfl⟩)

/-- Globally shrink the normal framing of a `CInfFramedSphere M K` by `η ∈ (0, 1]` (clamping
`v` outside `‖v‖ ≤ 3/2` so `‖v‖ < 3` everywhere, preserving `core`, `range`, and bijective `fderiv`). -/
def shrinkSphereFraming
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    { G' : CInfFramedSphere M K //
      (∀ x : SphereS2, G'.core x = G.core x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∧
      (∀ (x : Euc 3) (v : Euc 2), G'.extMap (x, v) = G.extMap (x, η • smoothClamp2DR (3 / 2) v)) ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) } := by
  let F' : Euc 3 × Euc 2 → M := fun p => G.extMap (p.1, η • smoothClamp2DR (3 / 2) p.2)
  have hF'_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ F' :=
    G.contMDiff_extMap.comp (contDiff_fst.prodMk
      (((smoothClamp2DR_contDiff (3 / 2)).comp contDiff_snd).const_smul η)).contMDiff
  have hF'_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F' (x.1, v.1)) ∘
          fun z : Euc4 => F' (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    let v' : ClosedD2 := ⟨η • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      have hv1 := mem_closedBall_zero_iff.mp v.2
      nlinarith only [hη0, hη1, hv1, norm_nonneg (v : Euc 2)]⟩
    let sc : Euc4 →L[ℝ] Euc4 :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin 4 =>
          match k with
          | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
          | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
          | ⟨2, _⟩ => η • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
          | ⟨3, _⟩ => η • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
    have hsc_bij : Function.Bijective sc := by
      have hinj : Function.Injective sc := fun a b hEq => by
        have h0 : sc a 0 = sc b 0 := congrArg (fun w : Euc4 => w 0) hEq
        have h1 : sc a 1 = sc b 1 := congrArg (fun w : Euc4 => w 1) hEq
        have h2 : sc a 2 = sc b 2 := congrArg (fun w : Euc4 => w 2) hEq
        have h3 : sc a 3 = sc b 3 := congrArg (fun w : Euc4 => w 3) hEq
        change a 0 = b 0 at h0
        change a 1 = b 1 at h1
        change η * a 2 = η * b 2 at h2
        change η * a 3 = η * b 3 at h3
        ext k; fin_cases k
        · exact h0
        · exact h1
        · exact mul_left_cancel₀ hη0.ne' h2
        · exact mul_left_cancel₀ hη0.ne' h3
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hF_eq : F' (x.1, v.1) = G.framing (x, v') := by
      dsimp only [F']
      rw [smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))]
      exact G.extMap_eq x v'
    have hev : (chartAt Euc4 (F' (x.1, v.1)) ∘ fun z : Euc4 => F' (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =ᶠ[𝓝 z₀]
        ((chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) ∘ sc) := by
      have hopen : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        isOpen_lt (contDiff_snd.comp euc4ToEuc2Prod_contDiff).continuous.norm continuous_const
      have hz₀_in : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
        change ‖(euc4ToEuc2Prod z₀).2‖ < 3 / 2
        dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith only [mem_closedBall_zero_iff.mp v.2]
      filter_upwards [hopen.mem_nhds hz₀_in] with z hz
      simp only [Function.comp_def, hF_eq, F', sphereLocalFramedMap4D]
      rw [smoothClamp2DR_eq_self (by norm_num) hz.le]
      congr 1; congr 1
      exact Prod.ext (congrArg (sphereLocalParam4D x) (by ext i; fin_cases i <;> rfl))
        (by ext i; fin_cases i <;> rfl)
    rw [hev.fderiv_eq]
    have hparam_sm : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hGloc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G x) :=
      G.contMDiff_extMap.comp ((hparam_sm.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff
    have hsc_z0 : sc z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1) := by
      ext k; fin_cases k <;> simp [sc, z₀, v', euc2ProdToEuc4]
    have hdG : DifferentiableAt ℝ (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) (sc z₀) := by
      rw [hsc_z0]
      have hval : sphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) = G.framing (x, v') := by
        dsimp only [sphereLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [sphereLocalParam4D_sphereLocalCoord4D, G.extMap_eq]
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G.framing (x, v'))) (G.framing (x, v')) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 (G.framing (x, v')))
      have hc' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G.framing (x, v')))
          (sphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1))) := hval.symm ▸ hc
      exact (contMDiffAt_iff_contDiffAt.mp (hc'.comp _ hGloc_sm.contMDiffAt)).differentiableAt (by simp)
    rw [(hdG.hasFDerivAt.comp z₀ sc.hasFDerivAt).fderiv, hsc_z0]
    exact (hG_bij x v').comp hsc_bij
  let G' : CInfFramedSphere M K :=
    { framing := ⟨fun p => F' (p.1.1, p.2.1),
        hF'_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨⟨x, v⟩, rfl⟩ hyK
        let v' : ClosedD2 := ⟨η • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
          nlinarith only [hη0, hη1, mem_closedBall_zero_iff.mp v.2, norm_nonneg (v : Euc 2)]⟩
        have hmem : F' (x.1, v.1) ∈ Set.range G.framing := by
          dsimp only [F']
          rw [smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num)),
            G.extMap_eq x v']
          exact ⟨(x, v'), rfl⟩
        exact Set.disjoint_left.mp G.disjoint_K hmem hyK
      locally_injective := locally_injective_of_bij_fderiv_sphere hF'_sm hF'_bij
      extMap := F'
      contMDiff_extMap := hF'_sm
      extMap_eq := fun _ _ => rfl }
  refine ⟨G', ?_, ?_, fun _ _ => rfl, hF'_bij⟩
  · intro x
    change G.extMap (x.1, η • smoothClamp2DR (3 / 2) 0) = G.core x
    rw [smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num), smul_zero]
    exact G.extMap_eq x ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  · rintro _ ⟨⟨x, v⟩, rfl⟩
    let v' : ClosedD2 := ⟨η • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      nlinarith only [hη0, hη1, mem_closedBall_zero_iff.mp v.2, norm_nonneg (v : Euc 2)]⟩
    change G.extMap (x.1, η • smoothClamp2DR (3 / 2) v.1) ∈ Set.range G.framing
    rw [smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num)),
      G.extMap_eq x v']
    exact ⟨(x, v'), rfl⟩

/-- **Universal Global `C^∞` Diffeomorphism Lifting Along ANY 4D Smooth Embedding `E : U_E → M`**:
Lifts ANY compactly supported `C^∞` diffeomorphism `Φ : Euc4 ≃ₜ Euc4` (`= id` outside `closedBall 0 R`,
`0 < R < R_big`) across ANY `C^∞` 4D embedding `E` on open `U_E ⊇ closedBall 0 R_big` into a
global `C^∞` manifold diffeomorphism `Ψ : M ≃ₜ M` (`= id` outside `E '' closedBall 0 R`)! -/
theorem lift_diffeo_along_embedding_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_E : Set Euc4} (hUE_open : IsOpen U_E)
    {R R_big : ℝ} (hR : 0 < R) (hRR : R < R_big) (hBall_sub : Metric.closedBall (0 : Euc4) R_big ⊆ U_E)
    {E : Euc4 → M}
    (hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_inj : Set.InjOn E U_E)
    (hE_bij : ∀ z ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (Φ : Euc4 ≃ₜ Euc4)
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_symm_cd : ContDiff ℝ ∞ Φ.symm)
    (hΦ_supp : ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → Φ z = z) :
    ∃ Ψ : M ≃ₜ M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) R_big, Ψ (E z) = E (Φ z)) ∧
      (∀ y, y ∉ E '' Metric.closedBall (0 : Euc4) R → Ψ y = y ∧ Ψ.symm y = y) := by
  have hΦ_symm_supp : ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → Φ.symm z = z := fun z hz => by
    calc Φ.symm z = Φ.symm (Φ z) := by rw [hΦ_supp z hz]
      _ = z := Φ.symm_apply_apply z
  have hΦ_maps : ∀ z ∈ Metric.ball (0 : Euc4) R_big, Φ z ∈ Metric.ball (0 : Euc4) R_big := fun z hz => by
    by_cases hR_in : z ∈ Metric.closedBall (0 : Euc4) R
    · have hΦ_in : Φ z ∈ Metric.closedBall (0 : Euc4) R := by
        by_contra hnot
        have := hΦ_symm_supp (Φ z) hnot; rw [Φ.symm_apply_apply] at this; exact hnot (this ▸ hR_in)
      exact Metric.closedBall_subset_ball hRR hΦ_in
    · rwa [hΦ_supp z hR_in]
  have hΦ_symm_maps : ∀ z ∈ Metric.ball (0 : Euc4) R_big, Φ.symm z ∈ Metric.ball (0 : Euc4) R_big := fun z hz => by
    by_cases hR_in : z ∈ Metric.closedBall (0 : Euc4) R
    · have hΦ_in : Φ.symm z ∈ Metric.closedBall (0 : Euc4) R := by
        by_contra hnot
        have := hΦ_supp (Φ.symm z) hnot; rw [Φ.apply_symm_apply] at this; exact hnot (this ▸ hR_in)
      exact Metric.closedBall_subset_ball hRR hΦ_in
    · rwa [hΦ_symm_supp z hR_in]
  obtain ⟨E_inv, hV_open, hEinv_sm, hEinv_left, hEinv_right, _⟩ :=
    exists_smooth_inverse_of_injOn_immersion hUE_open hE_sm hE_bij hE_inj
  let B_big : Set Euc4 := Metric.ball (0 : Euc4) R_big
  have hBbig_sub : B_big ⊆ U_E := Metric.ball_subset_closedBall.trans hBall_sub
  let φ : B_big → M := fun z => E z.1
  have hφ_open : Topology.IsOpenEmbedding φ := by
    have hcont : Continuous φ := (hE_sm.continuousOn.mono hBbig_sub).comp_continuous continuous_subtype_val fun z => z.2
    have himg_open : IsOpen (E '' B_big) := by
      have hEq : E '' B_big = (E '' U_E) ∩ E_inv ⁻¹' B_big := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; refine ⟨⟨z, hBbig_sub hz, rfl⟩, ?_⟩
          rw [Set.mem_preimage, hEinv_left z (hBbig_sub hz)]; exact hz
        · rintro ⟨hyV, hinv⟩; exact ⟨E_inv y, hinv, hEinv_right y hyV⟩
      rw [hEq]; exact hEinv_sm.continuousOn.isOpen_inter_preimage hV_open Metric.isOpen_ball
    have hinj : Function.Injective φ := fun z₁ z₂ h => Subtype.ext (hE_inj (hBbig_sub z₁.2) (hBbig_sub z₂.2) h)
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_
    intro W hW
    -- Show `φ '' W` is open in `M` directly via `E_inv`!
    obtain ⟨W0, hW0_open, rfl⟩ := isOpen_induced_iff.mp hW
    have hEq : φ '' ((Subtype.val : B_big → Euc4) ⁻¹' W0) = (E '' U_E) ∩ E_inv ⁻¹' (W0 ∩ B_big) := by
      ext y; constructor
      · rintro ⟨z, hzW, rfl⟩
        refine ⟨⟨z.1, hBbig_sub z.2, rfl⟩, ?_⟩
        rw [Set.mem_preimage, hEinv_left z.1 (hBbig_sub z.2)]; exact ⟨hzW, z.2⟩
      · rintro ⟨hyV, hW0, hB⟩
        exact ⟨⟨E_inv y, hB⟩, hW0, hEinv_right y hyV⟩
    rw [hEq]
    exact hEinv_sm.continuousOn.isOpen_inter_preimage hV_open (hW0_open.inter Metric.isOpen_ball)
  let g_fwd : B_big ≃ₜ B_big :=
    { toFun := fun z => ⟨Φ z.1, hΦ_maps z.1 z.2⟩
      invFun := fun z => ⟨Φ.symm z.1, hΦ_symm_maps z.1 z.2⟩
      left_inv := fun z => Subtype.ext (Φ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (Φ.apply_symm_apply z.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let K' : Set B_big := (Subtype.val : B_big → Euc4) ⁻¹' Metric.closedBall (0 : Euc4) R
  have hK'_cpt : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : B_big → Euc4) '' K' = Metric.closedBall (0 : Euc4) R := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, Metric.closedBall_subset_ball hRR hz⟩, hz, rfl⟩
    rw [himg]; exact isCompact_closedBall _ _
  have hg_fix : ∀ z : B_big, z ∉ K' → g_fwd z = z := fun z hz => Subtype.ext (hΦ_supp z.1 hz)
  let Ψ : M ≃ₜ M := DiffTop.extendHomeoOfOpenEmbedding hφ_open g_fwd hK'_cpt hg_fix
  have hΨ_on_open : ∀ y ∈ E '' B_big, Ψ y = E (Φ (E_inv y)) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ_open g_fwd hK'_cpt hg_fix ⟨z, hz⟩
    change Ψ (E z) = E (Φ z) at h1
    rw [h1, hEinv_left z (hBbig_sub hz)]
  have hΨ_symm_on_open : ∀ y ∈ E '' B_big, Ψ.symm y = E (Φ.symm (E_inv y)) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ_open g_fwd hK'_cpt hg_fix (g_fwd.symm ⟨z, hz⟩)
    rw [g_fwd.apply_symm_apply] at h1
    have h2 : Ψ.symm (φ ⟨z, hz⟩) = φ (g_fwd.symm ⟨z, hz⟩) := Ψ.injective ((Ψ.apply_symm_apply _).trans h1.symm)
    change Ψ.symm (E z) = E (Φ.symm z) at h2
    rw [h2, hEinv_left z (hBbig_sub hz)]
  have hΨ_out : ∀ y, y ∉ E '' Metric.closedBall (0 : Euc4) R → Ψ y = y ∧ Ψ.symm y = y := fun y hy => by
    have hnot : y ∉ φ '' K' := by rintro ⟨z, hz, rfl⟩; exact hy ⟨z.1, hz, rfl⟩
    have h1 : Ψ y = y := DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ_open g_fwd hK'_cpt hg_fix hnot
    exact ⟨h1, by calc Ψ.symm y = Ψ.symm (Ψ y) := by rw [h1]
      _ = y := Ψ.symm_apply_apply y⟩
  have hKR_closed : IsClosed (E '' Metric.closedBall (0 : Euc4) R) :=
    ((isCompact_closedBall (0 : Euc4) R).image_of_continuousOn
      (hE_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall hRR.le).trans hBall_sub))).isClosed
  have hEB_open : IsOpen (E '' B_big) := by
    have hEq : E '' B_big = Set.range φ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
    rw [hEq]; exact hφ_open.isOpen_range
  have hΨ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ := by
    intro y
    by_cases hy : y ∈ E '' B_big
    · rcases hy with ⟨z, hz, rfl⟩
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E z) :=
        hEinv_sm.contMDiffAt (hV_open.mem_nhds ⟨z, hBbig_sub hz, rfl⟩)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (Φ (E_inv (E z))) :=
        hE_sm.contMDiffAt (hUE_open.mem_nhds (hBbig_sub (by rw [hEinv_left z (hBbig_sub hz)]; exact hΦ_maps z hz)))
      exact (h2.comp (E z) (hΦ_cd.contMDiff.contMDiffAt.comp (E z) h1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hEB_open.mem_nhds ⟨z, hz, rfl⟩) hΨ_on_open)
    · have hnotR : y ∉ E '' Metric.closedBall (0 : Euc4) R := fun h =>
        hy (Set.image_mono (Metric.closedBall_subset_ball hRR) h)
      exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKR_closed.isOpen_compl.mem_nhds hnotR) fun w hw => (hΨ_out w hw).1)
  have hΨ_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm := by
    intro y
    by_cases hy : y ∈ E '' B_big
    · rcases hy with ⟨z, hz, rfl⟩
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E z) :=
        hEinv_sm.contMDiffAt (hV_open.mem_nhds ⟨z, hBbig_sub hz, rfl⟩)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (Φ.symm (E_inv (E z))) :=
        hE_sm.contMDiffAt (hUE_open.mem_nhds (hBbig_sub (by rw [hEinv_left z (hBbig_sub hz)]; exact hΦ_symm_maps z hz)))
      exact (h2.comp (E z) (hΦ_symm_cd.contMDiff.contMDiffAt.comp (E z) h1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hEB_open.mem_nhds ⟨z, hz, rfl⟩) hΨ_symm_on_open)
    · have hnotR : y ∉ E '' Metric.closedBall (0 : Euc4) R := fun h =>
        hy (Set.image_mono (Metric.closedBall_subset_ball hRR) h)
      exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKR_closed.isOpen_compl.mem_nhds hnotR) fun w hw => (hΨ_out w hw).2)
  refine ⟨Ψ, hΨ_sm, hΨ_symm_sm, ?_, hΨ_out⟩
  intro z hz
  by_cases hzR : z ∈ Metric.closedBall (0 : Euc4) R
  · rw [hΨ_on_open (E z) ⟨z, Metric.closedBall_subset_ball hRR hzR, rfl⟩, hEinv_left z (hBall_sub hz)]
  · rw [hΦ_supp z hzR]
    refine (hΨ_out (E z) ?_).1
    rintro ⟨w, hw, hEq⟩
    exact hzR ((hE_inj (hBall_sub (Metric.closedBall_subset_closedBall hRR.le hw)) (hBall_sub hz) hEq) ▸ hw)

end LocalPatchAndLifting

/-! ## Part 2 — Explicit 1D Sigmoid `fig15_9Stretch`, Guiding Arcs, & Fig. 15.9 Push-Off -/

section Fig15_9OnWhitneyDisc

/-- Explicit globally `C^∞` strictly increasing sigmoid `ℝ → (-s/2, 1 + s/2)` sending
`0 ↦ 0` and `1 ↦ 1`, mapping all of `ℝ` (hence `[-36, 36]`) strictly inside `(-s/2, 1 + s/2)`! -/
def fig15_9Stretch (s t : ℝ) : ℝ :=
  1 / 2 + (1 / 2 + s / 2) * (t - 1 / 2) /
    Real.sqrt (((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2)

lemma fig15_9Stretch_A_pos {s : ℝ} (hs : 0 < s) : 0 < (1 / 2 + s / 2) ^ 2 - 1 / 4 := by
  nlinarith

lemma fig15_9Stretch_contDiff {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (fig15_9Stretch s) := by
  have hA := fig15_9Stretch_A_pos hs
  have hrad : ContDiff ℝ ∞ (fun t : ℝ => ((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)
  have hsq : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2)) :=
    hrad.sqrt fun t => by nlinarith [sq_nonneg (t - 1 / 2)]
  exact contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div hsq fun t =>
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (t - 1 / 2)])).ne')

lemma fig15_9Stretch_zero {s : ℝ} (hs : 0 < s) : fig15_9Stretch s 0 = 0 := by
  unfold fig15_9Stretch
  have h1 : ((1 / 2 + s / 2) ^ 2 - 1 / 4) + ((0 : ℝ) - 1 / 2) ^ 2 = (1 / 2 + s / 2) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by linarith)]
  have hne : (1 / 2 + s / 2 : ℝ) ≠ 0 := by linarith
  field_simp [hne]; ring

lemma fig15_9Stretch_one {s : ℝ} (hs : 0 < s) : fig15_9Stretch s 1 = 1 := by
  unfold fig15_9Stretch
  have h1 : ((1 / 2 + s / 2) ^ 2 - 1 / 4) + ((1 : ℝ) - 1 / 2) ^ 2 = (1 / 2 + s / 2) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by linarith)]
  have hne : (1 / 2 + s / 2 : ℝ) ≠ 0 := by linarith
  field_simp [hne]; ring

lemma fig15_9Stretch_bounds {s : ℝ} (hs : 0 < s) (t : ℝ) :
    -(s / 2) < fig15_9Stretch s t ∧ fig15_9Stretch s t < 1 + s / 2 := by
  unfold fig15_9Stretch
  have hA := fig15_9Stretch_A_pos hs
  have hrad : (t - 1 / 2) ^ 2 < ((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (t - 1 / 2)])
  have habs : |t - 1 / 2| < Real.sqrt (((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad
  have hfrac : |(1 / 2 + s / 2) * (t - 1 / 2) / Real.sqrt (((1 / 2 + s / 2) ^ 2 - 1 / 4) + (t - 1 / 2) ^ 2)| < 1 / 2 + s / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 / 2 + s / 2), abs_of_pos hsq_pos,
      div_lt_iff₀ hsq_pos]
    exact mul_lt_mul_of_pos_left habs (by linarith)
  rcases abs_lt.mp hfrac with ⟨hlo, hhi⟩
  constructor <;> linarith

lemma fig15_9Stretch_deriv_pos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < deriv (fig15_9Stretch s) t := by
  have hA := fig15_9Stretch_A_pos hs
  set A := (1 / 2 + s / 2) ^ 2 - 1 / 4
  set L := 1 / 2 + s / 2
  set u := t - 1 / 2
  set D := A + u ^ 2
  have hD_pos : 0 < D := by nlinarith [sq_nonneg u]
  have hsq_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hu_hd : HasDerivAt (fun τ : ℝ => τ - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  have hD_hd : HasDerivAt (fun τ : ℝ => A + (τ - 1 / 2) ^ 2) (2 * u) t := by
    have h1 := (hasDerivAt_const t A).fun_add (hu_hd.pow 2)
    convert h1 using 1; simp [u]
  have hsq_hd : HasDerivAt (fun τ : ℝ => Real.sqrt (A + (τ - 1 / 2) ^ 2)) (2 * u / (2 * Real.sqrt D)) t :=
    hD_hd.sqrt hD_pos.ne'
  have hnum_hd : HasDerivAt (fun τ : ℝ => L * (τ - 1 / 2)) L t := by
    simpa using hu_hd.const_mul L
  have hdiv_hd := hnum_hd.fun_div hsq_hd hsq_pos.ne'
  have htot : HasDerivAt (fig15_9Stretch s) ((L * Real.sqrt D - L * u * (2 * u / (2 * Real.sqrt D))) / (Real.sqrt D) ^ 2) t := by
    have h1 := (hasDerivAt_const t (1 / 2 : ℝ)).fun_add hdiv_hd
    rw [zero_add] at h1
    exact h1
  rw [htot.deriv]
  have hnum_eq : L * Real.sqrt D - L * u * (2 * u / (2 * Real.sqrt D)) = L * A / Real.sqrt D := by
    have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    field_simp [hsq_pos.ne']
    rw [hsq2]; dsimp only [D]; ring
  rw [hnum_eq]
  exact div_pos (div_pos (mul_pos (by dsimp [L]; linarith) hA) hsq_pos) (sq_pos_of_pos hsq_pos)

lemma fig15_9Stretch_strictMono {s : ℝ} (hs : 0 < s) : StrictMono (fig15_9Stretch s) :=
  strictMono_of_deriv_pos (fig15_9Stretch_deriv_pos hs)

lemma fig15_9Stretch_nonneg_iff {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 ≤ fig15_9Stretch s t ↔ 0 ≤ t := by
  conv_lhs => rw [← fig15_9Stretch_zero hs]
  exact (fig15_9Stretch_strictMono hs).le_iff_le

/-- Explicit 2D guiding-arc diffeomorphism `T_arc(w₀, w₁)` in `parabLens2D` with constant Jacobian
determinant `L = y_q - (s_q² - 1) > 0`, sending `{w₁ = 0}` onto `α_F`, `(0, 1)` to `(s_q, y_q)`,
and `{w₁ ≥ 0}` onto `{y ≥ s² - 1}`! -/
def parabGuidingArcDiffeo (s_q y_q c : ℝ) (w : Euc 2) : Euc 2 :=
  let s := s_q + c * (1 - w 1) + w 0
  let L := y_q - (s_q ^ 2 - 1)
  WithLp.toLp 2 ![s, s ^ 2 - 1 + w 1 * L]

def parabGuidingArcDiffeoInv (s_q y_q c : ℝ) (p : Euc 2) : Euc 2 :=
  let L := y_q - (s_q ^ 2 - 1)
  let w1 := (p 1 - (p 0 ^ 2 - 1)) / L
  WithLp.toLp 2 ![p 0 - s_q - c * (1 - w1), w1]

lemma parabGuidingArcDiffeo_contDiff (s_q y_q c : ℝ) : ContDiff ℝ ∞ (parabGuidingArcDiffeo s_q y_q c) := by
  have hw0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hw1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hs : ContDiff ℝ ∞ (fun w : Euc 2 => s_q + c * (1 - w 1) + w 0) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.sub hw1))).add hw0
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hs
  · exact ((hs.pow 2).sub contDiff_const).add (hw1.mul contDiff_const)

lemma parabGuidingArcDiffeoInv_contDiff (s_q y_q c : ℝ) : ContDiff ℝ ∞ (parabGuidingArcDiffeoInv s_q y_q c) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hw1 : ContDiff ℝ ∞ (fun p : Euc 2 => (p 1 - (p 0 ^ 2 - 1)) / (y_q - (s_q ^ 2 - 1))) :=
    (hp1.sub ((hp0.pow 2).sub contDiff_const)).div_const _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact (hp0.sub contDiff_const).sub (contDiff_const.mul (contDiff_const.sub hw1))
  · exact hw1

lemma parabGuidingArcDiffeo_left_inv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (w : Euc 2) :
    parabGuidingArcDiffeoInv s_q y_q c (parabGuidingArcDiffeo s_q y_q c w) = w := by
  have h1 : (s_q + c * (1 - w 1) + w 0) ^ 2 - 1 + w 1 * (y_q - (s_q ^ 2 - 1)) -
      ((s_q + c * (1 - w 1) + w 0) ^ 2 - 1) = w 1 * (y_q - (s_q ^ 2 - 1)) := by ring
  ext k; fin_cases k
  · simp [parabGuidingArcDiffeoInv, parabGuidingArcDiffeo, h1, mul_div_cancel_right₀ _ hL.ne']; ring
  · simp [parabGuidingArcDiffeoInv, parabGuidingArcDiffeo, h1, mul_div_cancel_right₀ _ hL.ne']

lemma parabGuidingArcDiffeo_right_inv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (p : Euc 2) :
    parabGuidingArcDiffeo s_q y_q c (parabGuidingArcDiffeoInv s_q y_q c p) = p := by
  have h0 : s_q + c * (1 - (p 1 - (p 0 ^ 2 - 1)) / (y_q - (s_q ^ 2 - 1))) +
      (p 0 - s_q - c * (1 - (p 1 - (p 0 ^ 2 - 1)) / (y_q - (s_q ^ 2 - 1)))) = p 0 := by ring
  ext k; fin_cases k
  · simp [parabGuidingArcDiffeo, parabGuidingArcDiffeoInv, h0]
  · simp [parabGuidingArcDiffeo, parabGuidingArcDiffeoInv, h0, div_mul_cancel₀ _ hL.ne']

lemma parabGuidingArcDiffeo_bijective_fderiv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (w : Euc 2) :
    Function.Bijective (fderiv ℝ (parabGuidingArcDiffeo s_q y_q c) w) := by
  have hcomp : parabGuidingArcDiffeoInv s_q y_q c ∘ parabGuidingArcDiffeo s_q y_q c = id :=
    funext (parabGuidingArcDiffeo_left_inv hL c)
  have hfd := ((parabGuidingArcDiffeoInv_contDiff s_q y_q c).differentiable (by simp) _).hasFDerivAt.comp w
    ((parabGuidingArcDiffeo_contDiff s_q y_q c).differentiable (by simp) w).hasFDerivAt
  have h1 := hfd.fderiv
  rw [hcomp, fderiv_id] at h1
  have hinj : Function.Injective (fderiv ℝ (parabGuidingArcDiffeo s_q y_q c) w) := fun v₁ v₂ hEq => by
    have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) h1
    have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [ha, hb, hEq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Choose a clean guiding slope `c` in `parabLens2D` so the ray `τ ↦ parabGuidingArcDiffeo s_q y_q c (0, τ)`
(`τ ∈ [0, 1]`) stays in `parabLens2D` (`parabLensInt2D` for `τ ∈ (0, 1]`, `|s(0)| < 1`) and completely
avoids ANY finite bad set `Z_W ⊂ Euc 2` with `(s_q, y_q) ∉ Z_W`! -/
lemma exists_clean_guiding_slope_in_parabLens
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W) :
    ∃ c : ℝ,
      |p_q 0 + c| < 1 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D) ∧
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ Z_W) := by
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  have hgap_top : 0 < 1 - p_q 0 ^ 2 - p_q 1 := by linarith [hpq.2.2]
  have hgap_s : 0 < 1 - |p_q 0| := by linarith [hpq.1]
  -- Pick `c_max > 0` small enough so every `|c| < c_max` keeps `|s_c(τ)| < 1` and `y_c(τ) < 1 - s_c(τ)^2`!
  let c_max : ℝ := min ((1 - |p_q 0|) / 2) ((1 - p_q 0 ^ 2 - p_q 1) / 8)
  have hcmax_pos : 0 < c_max := lt_min (by positivity) (by positivity)
  have hcmax_s : c_max ≤ (1 - |p_q 0|) / 2 := min_le_left _ _
  have hcmax_y : c_max ≤ (1 - p_q 0 ^ 2 - p_q 1) / 8 := min_le_right _ _
  have hcmax_lt1 : c_max < 1 := by
    have : 1 - |p_q 0| ≤ 1 := by linarith [abs_nonneg (p_q 0)]
    linarith only [hcmax_s, this]
  -- For any `c₁ ≠ c₂` and any `τ₁, τ₂ ∈ [0, 1)`, `β_{c₁}(τ₁) ≠ β_{c₂}(τ₂)`!
  have hdisj_c : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ τ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ τ₂ ∈ Set.Ico (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), τ₁]) ≠
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
    intro c₁ c₂ hne τ₁ hτ₁ τ₂ hτ₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [parabGuidingArcDiffeo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_zero] at h0 h1
    rw [h0] at h1
    have hτ_eq : τ₁ = τ₂ := by
      have : (τ₁ - τ₂) * (p_q 1 - (p_q 0 ^ 2 - 1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hL_pos.ne')
    subst hτ_eq
    have : (c₁ - c₂) * (1 - τ₁) = 0 := by linarith
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith only [hτ₁.2])))
  -- Hence the set of bad `c ∈ Ioo (-c_max) c_max` hitting `Z_W` is finite!
  let badC : Set ℝ := {c ∈ Set.Ioo (-c_max) c_max |
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ Z_W}
  have hbad_fin : badC.Finite := by
    let f_hit : badC → Z_W := fun ⟨c, hc⟩ =>
      ⟨parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), hc.2.choose]), hc.2.choose_spec.2⟩
    have hf_inj : Function.Injective f_hit := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      apply Subtype.ext
      by_contra hne
      have hval : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), hc₁.2.choose]) =
          parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), hc₂.2.choose]) :=
        congrArg Subtype.val hEq
      have hτ1_lt : hc₁.2.choose < 1 := lt_of_le_of_ne hc₁.2.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₁.2.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      have hτ2_lt : hc₂.2.choose < 1 := lt_of_le_of_ne hc₂.2.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₂.2.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      exact hdisj_c hne hc₁.2.choose ⟨hc₁.2.choose_spec.1.1, hτ1_lt⟩ hc₂.2.choose ⟨hc₂.2.choose_spec.1.1, hτ2_lt⟩ hval
    have : Finite Z_W := hZ_fin.to_subtype
    have : Finite badC := Finite.of_injective f_hit hf_inj
    exact Set.toFinite badC
  obtain ⟨c, hcI, hc_not⟩ := ((Set.Ioo_infinite (by linarith only [hcmax_pos] : -c_max < c_max)).sdiff hbad_fin).nonempty
  have hc_abs : |c| < c_max := abs_lt.mpr hcI
  have hs_lt1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |p_q 0 + c * (1 - τ)| < 1 := fun τ hτ => by
    have h1 : |c * (1 - τ)| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith only [abs_nonneg c, hτ.1]
    calc |p_q 0 + c * (1 - τ)| ≤ |p_q 0| + |c * (1 - τ)| := abs_add_le _ _
      _ ≤ |p_q 0| + |c| := by linarith only [h1]
      _ < |p_q 0| + c_max := by linarith only [hc_abs]
      _ < 1 := by linarith only [hcmax_s, hgap_s]
  have hy_lt_top : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (p_q 0 + c * (1 - τ)) ^ 2 - 1 + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) < 1 - (p_q 0 + c * (1 - τ)) ^ 2 := fun τ hτ => by
    set s := p_q 0 + c * (1 - τ)
    have hdiff_s : |s - p_q 0| < c_max := by
      have hsub : s - p_q 0 = c * (1 - τ) := by dsimp [s]; ring
      rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      nlinarith only [hc_abs, abs_nonneg c, hτ.1]
    have hsq_diff : |s ^ 2 - p_q 0 ^ 2| < 2 * c_max := by
      have hfac : s ^ 2 - p_q 0 ^ 2 = (s + p_q 0) * (s - p_q 0) := by ring
      have hsum : |s + p_q 0| < 2 :=
        lt_of_le_of_lt (abs_add_le s (p_q 0)) (by linarith only [hs_lt1 τ hτ, hpq.1])
      rw [hfac, abs_mul]
      calc |s + p_q 0| * |s - p_q 0| ≤ 2 * |s - p_q 0| := mul_le_mul_of_nonneg_right hsum.le (abs_nonneg _)
        _ < 2 * c_max := by linarith only [hdiff_s]
    have hsq_le : s ^ 2 < p_q 0 ^ 2 + 2 * c_max := by linarith only [(abs_lt.mp hsq_diff).2]
    have hbase : 2 * p_q 0 ^ 2 - 1 + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) ≤ p_q 0 ^ 2 + p_q 1 := by
      nlinarith only [hL_pos, hτ.2]
    linarith only [hsq_le, hbase, hcmax_y, hgap_top]
  refine ⟨c, by simpa using hs_lt1 0 ⟨le_rfl, zero_le_one⟩, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ hmem => hc_not ⟨hcI, τ, hτ, hmem⟩⟩
  · simp only [parabLens2D, Set.mem_setOf_eq, parabGuidingArcDiffeo, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine ⟨(hs_lt1 τ hτ).le, ?_, (hy_lt_top τ hτ).le⟩
    nlinarith only [hτ.1, hL_pos]
  · simp only [parabLensInt2D, Set.mem_setOf_eq, parabGuidingArcDiffeo, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine ⟨hs_lt1 τ ⟨hτ.1.le, hτ.2⟩, ?_, hy_lt_top τ ⟨hτ.1.le, hτ.2⟩⟩
    nlinarith only [hτ.1, hL_pos]

set_option maxHeartbeats 800000 in
/-- Any `C^∞` immersion `F : U → M` that is injective on a compact subset `K_c ⊆ U` is injective
on an open thickening `Metric.thickening ρ K_c ⊆ U`! -/
lemma exists_thickening_injOn_of_compact_injOn_immersion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K_c : Set Euc4} (hU_open : IsOpen U) (hKc_cpt : IsCompact K_c) (hKc_sub : K_c ⊆ U)
    {F : Euc4 → M} (hF_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F K_c) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.thickening ρ K_c ⊆ U ∧ Set.InjOn F (Metric.thickening ρ K_c) := by
  classical
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := hKc_cpt.exists_thickening_subset_open hU_open hKc_sub
  by_contra hno
  push Not at hno
  have hpair : ∀ n : ℕ, ∃ p : Euc4 × Euc4,
      p.1 ∈ Metric.thickening (min (ρ₀ / 2) (1 / ((n : ℝ) + 1))) K_c ∧
      p.2 ∈ Metric.thickening (min (ρ₀ / 2) (1 / ((n : ℝ) + 1))) K_c ∧
      p.1 ≠ p.2 ∧ F p.1 = F p.2 := fun n => by
    let ρn : ℝ := min (ρ₀ / 2) (1 / ((n : ℝ) + 1))
    have hρn_pos : 0 < ρn := lt_min (by positivity) (by positivity)
    have hρn_sub : Metric.thickening ρn K_c ⊆ U :=
      (Metric.thickening_mono (le_trans (min_le_left _ _) (half_le_self hρ₀_pos.le)) _).trans hρ₀_sub
    have hnot_inj := hno ρn hρn_pos hρn_sub
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    rcases hnot_inj with ⟨x, hx, y, hy, hFeq, hne⟩
    exact ⟨(x, y), hx, hy, hne, hFeq⟩
  obtain ⟨seq, hseq⟩ := Classical.axiomOfChoice hpair
  let xn : ℕ → Euc4 := fun n => (seq n).1
  let yn : ℕ → Euc4 := fun n => (seq n).2
  have hcl_cpt : IsCompact (Metric.cthickening (ρ₀ / 2) K_c) := hKc_cpt.cthickening
  have hmem_prod : ∀ n, (xn n, yn n) ∈ Metric.cthickening (ρ₀ / 2) K_c ×ˢ Metric.cthickening (ρ₀ / 2) K_c := fun n =>
    ⟨Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (min_le_left _ _) _ (hseq n).1),
     Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (min_le_left _ _) _ (hseq n).2.1)⟩
  obtain ⟨⟨x₀, y₀⟩, _, φ, hφ_mono, hφ_lim⟩ := (hcl_cpt.prod hcl_cpt).tendsto_subseq hmem_prod
  have hx_lim : Tendsto (xn ∘ φ) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hy_lim : Tendsto (yn ∘ φ) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hφ_lim
  have hmem_K : ∀ (u : ℕ → Euc4) (pt : Euc4),
      (∀ n : ℕ, u n ∈ Metric.thickening (min (ρ₀ / 2) (1 / ((n : ℝ) + 1))) K_c) →
      Tendsto (u ∘ φ) atTop (𝓝 pt) → pt ∈ K_c := fun u pt hu hlim => by
    by_contra hnot
    obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.isOpen_iff.mp hKc_cpt.isClosed.isOpen_compl pt hnot
    have hev1 : ∀ᶠ k in atTop, dist (u (φ k)) pt < δ / 2 :=
      (Metric.tendsto_nhds.mp hlim) (δ / 2) (half_pos hδ_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and (eventually_ge_atTop N)).exists
    have hφk_ge : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk2.trans (hφ_mono.id_le k)
    rcases Metric.mem_thickening_iff.mp (hu (φ k)) with ⟨z, hzK, hdz⟩
    have hdz_lt : dist (u (φ k)) z < δ / 2 := by
      have h1 : min (ρ₀ / 2) (1 / ((φ k : ℝ) + 1)) ≤ 1 / ((φ k : ℝ) + 1) := min_le_right _ _
      have h2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos, one_mul]
        have hN' : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
        nlinarith only [hN', hφk_ge, hδ_pos]
      linarith only [hdz, h1, h2]
    have hzp : z ∈ Metric.ball pt δ := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_lt (dist_triangle pt (u (φ k)) z) (by rw [dist_comm pt]; linarith only [hk1, hdz_lt])
    exact hδ_disj hzp hzK
  have hx₀_K : x₀ ∈ K_c := hmem_K xn x₀ (fun n => (hseq n).1) hx_lim
  have hy₀_K : y₀ ∈ K_c := hmem_K yn y₀ (fun n => (hseq n).2.1) hy_lim
  have hFx_lim : Tendsto (fun k => F (xn (φ k))) atTop (𝓝 (F x₀)) :=
    (hF_sm.continuousOn.continuousAt (hU_open.mem_nhds (hKc_sub hx₀_K))).tendsto.comp hx_lim
  have hFy_lim : Tendsto (fun k => F (yn (φ k))) atTop (𝓝 (F y₀)) :=
    (hF_sm.continuousOn.continuousAt (hU_open.mem_nhds (hKc_sub hy₀_K))).tendsto.comp hy_lim
  have hFeq_fun : (fun k => F (xn (φ k))) = (fun k => F (yn (φ k))) := funext fun k => (hseq (φ k)).2.2.2
  rw [hFeq_fun] at hFx_lim
  have hxy_eq : x₀ = y₀ := hF_inj hx₀_K hy₀_K (tendsto_nhds_unique hFx_lim hFy_lim)
  subst hxy_eq
  obtain ⟨W, hW_open, hx₀_W, _, hW_inj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d hU_open hF_sm (hKc_sub hx₀_K) (hF_bij x₀ (hKc_sub hx₀_K))
  have hev_x : ∀ᶠ k in atTop, xn (φ k) ∈ W := hx_lim.eventually (hW_open.mem_nhds hx₀_W)
  have hev_y : ∀ᶠ k in atTop, yn (φ k) ∈ W := hy_lim.eventually (hW_open.mem_nhds hx₀_W)
  obtain ⟨k, hkx, hky⟩ := (hev_x.and hev_y).exists
  exact (hseq (φ k)).2.2.1 (hW_inj hkx hky (hseq (φ k)).2.2.2)

/-- Exact opposite transverse signs (`+1` at `+fingerRoot`, `-1` at `-fingerRoot`) of the pushed
sheet `(x₁, x₃) ↦ fig15_9Shear4D (0, x₁, 1, x₃)` against `{z₂ = 0, z₃ = 0}`! -/
lemma transverseSign_fig15_9_sheets (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let sheetS : Euc 2 → Euc4 := fun p =>
      WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
    let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
    transverseSign (show 2 + 2 = 4 by norm_num) sheetS sheetF
      (WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]) =
      if sgn = 1 then 1 else -1 := by
  intro sheetS sheetF
  let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
  let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hS_cd : ContDiff ℝ ∞ sheetS := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have h2 : ContDiff ℝ ∞ (fun p : Euc 2 => 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) :=
      contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((hp0.pow 2).add (hp1.pow 2)))))
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact contDiff_const
    · exact hp0
    · exact h2
    · exact hp1
  have hF_cd : ContDiff ℝ ∞ sheetF := by
    have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hq0
    · exact hq1
    · exact contDiff_const
    · exact contDiff_const
  have hS_diff : DifferentiableAt ℝ sheetS pS := hS_cd.differentiable (by simp) pS
  have hF_diff : DifferentiableAt ℝ sheetF pF := hF_cd.differentiable (by simp) pF
  have hcolS : ∀ (k : Fin 4) (v : Euc 2), (fderiv ℝ sheetS pS v) k = fderiv ℝ (fun p => sheetS p k) pS v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp pS hS_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hcolF : ∀ (k : Fin 4) (v : Euc 2), (fderiv ℝ sheetF pF v) k = fderiv ℝ (fun q => sheetF q k) pF v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp pF hF_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hS0 : ∀ v : Euc 2, (fderiv ℝ sheetS pS v) 0 = 0 := fun v => by
    rw [hcolS 0 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) pS v = 0; simp
  have hS1 : ∀ v : Euc 2, (fderiv ℝ sheetS pS v) 1 = v 0 := fun v => by
    rw [hcolS 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) pS v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hS3 : ∀ v : Euc 2, (fderiv ℝ sheetS pS v) 3 = v 1 := fun v => by
    rw [hcolS 3 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) pS v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have hF0 : ∀ v : Euc 2, (fderiv ℝ sheetF pF v) 0 = v 0 := fun v => by
    rw [hcolF 0 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) pF v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hF1 : ∀ v : Euc 2, (fderiv ℝ sheetF pF v) 1 = v 1 := fun v => by
    rw [hcolF 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) pF v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have hF2 : ∀ v : Euc 2, (fderiv ℝ sheetF pF v) 2 = 0 := fun v => by
    rw [hcolF 2 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) pF v = 0; simp
  have hF3 : ∀ v : Euc 2, (fderiv ℝ sheetF pF v) 3 = 0 := fun v => by
    rw [hcolF 3 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) pF v = 0; simp
  set d := deriv Real.smoothTransition (1 / 2)
  have hd_pos : 0 < d := deriv_smoothTransition_pos (by norm_num) (by norm_num)
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have harg_half : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
    rw [mul_pow, hsgn_sq, one_mul, fingerRoot_sq]; norm_num
  have hS2_e0 : (fderiv ℝ sheetS pS e0) 2 = 4 * sgn * fingerRoot * d := by
    rw [hcolS 2 e0]
    have hline : HasDerivAt (fun t : ℝ => pS + t • e0) e0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) pS).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e0)
    have h0' : pS + (0 : ℝ) • e0 = pS := by simp
    have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp pS hS_diff.hasFDerivAt)
    rw [← h0'] at hfd
    have hcomp := (hfd.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [h0'] at hcomp
    change HasDerivAt (fun t : ℝ => sheetS (pS + t • e0) 2) ((fderiv ℝ sheetS pS e0) 2) 0 at hcomp
    have hEq_t : (fun t : ℝ => sheetS (pS + t • e0) 2) =
        fun t => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot + t) ^ 2 + 0 ^ 2)) := by
      funext t; simp [sheetS, pS, e0, EuclideanSpace.single]
    have hlin_in : HasDerivAt (fun t : ℝ => 1 - ((sgn * fingerRoot + t) ^ 2 + (0 : ℝ) ^ 2))
        (-(2 * (sgn * fingerRoot))) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (sgn * fingerRoot)).fun_add (hasDerivAt_id' (0 : ℝ))).pow 2
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (h1.fun_add (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)))
      convert h2 using 1; simp
    have hst_hd : HasDerivAt Real.smoothTransition d (1 - ((sgn * fingerRoot + 0) ^ 2 + (0 : ℝ) ^ 2)) := by
      rw [add_zero, harg_half]
      exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 / 2)).hasDerivAt
    have htot : HasDerivAt (fun t : ℝ => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot + t) ^ 2 + (0 : ℝ) ^ 2)))
        (4 * sgn * fingerRoot * d) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hst_hd.comp (0 : ℝ) hlin_in).const_mul 2)
      change HasDerivAt (fun t : ℝ => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot + t) ^ 2 + (0 : ℝ) ^ 2)))
        (0 - 2 * (d * -(2 * (sgn * fingerRoot)))) 0 at h1
      convert h1 using 1; ring
    rw [hEq_t] at hcomp
    have hu := hcomp.unique htot
    simpa [hcolS 2 e0] using hu
  have hS2_e1 : (fderiv ℝ sheetS pS e1) 2 = 0 := by
    rw [hcolS 2 e1]
    have hline : HasDerivAt (fun t : ℝ => pS + t • e1) e1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) pS).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e1)
    have h0' : pS + (0 : ℝ) • e1 = pS := by simp
    have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp pS hS_diff.hasFDerivAt)
    rw [← h0'] at hfd
    have hcomp := (hfd.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [h0'] at hcomp
    change HasDerivAt (fun t : ℝ => sheetS (pS + t • e1) 2) ((fderiv ℝ sheetS pS e1) 2) 0 at hcomp
    have hEq_t : (fun t : ℝ => sheetS (pS + t • e1) 2) =
        fun t => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot) ^ 2 + t ^ 2)) := by
      funext t; simp [sheetS, pS, e1, EuclideanSpace.single]
    have hlin_in : HasDerivAt (fun t : ℝ => 1 - ((sgn * fingerRoot) ^ 2 + t ^ 2)) 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) ((sgn * fingerRoot) ^ 2)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
      convert h2 using 1; simp
    have hst_hd : HasDerivAt Real.smoothTransition d (1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2)) := by
      rw [harg_half]
      exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 / 2)).hasDerivAt
    have htot : HasDerivAt (fun t : ℝ => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot) ^ 2 + t ^ 2))) 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hst_hd.comp (0 : ℝ) hlin_in).const_mul 2)
      change HasDerivAt (fun t : ℝ => 1 - 2 * Real.smoothTransition (1 - ((sgn * fingerRoot) ^ 2 + t ^ 2)))
        (0 - 2 * (d * 0)) 0 at h1
      convert h1 using 1; ring
    rw [hEq_t] at hcomp
    have hu := hcomp.unique htot
    simpa [hcolS 2 e1] using hu
  unfold transverseSign
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let L_tr := (transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF).toLinearMap
  have hdet : LinearMap.det L_tr = 4 * sgn * fingerRoot * d := by
    rw [← LinearMap.det_toMatrix b4.toBasis L_tr]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(0 : ℝ), 0, 1, 0], ![1, 0, 0, 1], ![4 * sgn * fingerRoot * d, 0, 0, 0], ![0, 1, 0, 0]]
    have hM_eq : LinearMap.toMatrix b4.toBasis b4.toBasis L_tr = M4 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun _ => rfl
      rw [hrepr]
      have hbj : ∀ k : Fin 4, b4.toBasis k = EuclideanSpace.single k (1 : ℝ) := fun k => by
        ext m; simp [b4, EuclideanSpace.single]
      rw [hbj j]
      have hprojL : ∀ k : Fin 4, projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 0 then e0 else if k = 1 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projLeft, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hprojR : ∀ k : Fin 4, projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 2 then e0 else if k = 3 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projRight, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hL_apply : L_tr (EuclideanSpace.single j (1 : ℝ)) i =
          (fderiv ℝ sheetS pS (projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i +
          (fderiv ℝ sheetF pF (projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i := by
        simp [L_tr, transverseDiffMap]
      rw [hL_apply, hprojL j, hprojR j]
      fin_cases i <;> fin_cases j <;>
        simp [M4, hS0, hS1, hS3, hS2_e0, hS2_e1, hF0, hF1, hF2, hF3, e0, e1, EuclideanSpace.single]
    rw [hM_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  change (if 0 < LinearMap.det L_tr then 1 else if LinearMap.det L_tr < 0 then -1 else 0) = _
  rw [hdet]
  rcases hsgn with rfl | rfl
  · have hpos : 0 < 4 * (1 : ℝ) * fingerRoot * d := by
      have := fingerRoot_pos; positivity
    rw [if_pos hpos]; simp
  · have hneg : 4 * (-1 : ℝ) * fingerRoot * d < 0 := by
      have := fingerRoot_pos; nlinarith [mul_pos this hd_pos]
    have hnpos : ¬ (0 < 4 * (-1 : ℝ) * fingerRoot * d) := not_lt.mpr hneg.le
    rw [if_neg hnpos, if_pos hneg]; norm_num

/-! ### Orientation Sign Transport, Reparametrization, & Local Transverse Graphs -/

lemma orient_chartSign_const_of_isPreconnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {S : Set M} (hS_conn : IsPreconnected S) (hS_sub : S ⊆ e.source)
    {p q : M} (hp : p ∈ S) (hq : q ∈ S) :
    orient.chartSign e p = orient.chartSign e q := by
  let U1 : Set M := {x ∈ e.source | orient.chartSign e x = orient.chartSign e p}
  let U2 : Set M := {x ∈ e.source | orient.chartSign e x ≠ orient.chartSign e p}
  have hU1_open : IsOpen U1 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, hy2.trans hx.2⟩
  have hU2_open : IsOpen U2 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, fun h => hx.2 (hy2.symm.trans h)⟩
  have hsub : S ⊆ U1 ∪ U2 := fun x hx => by
    by_cases h : orient.chartSign e x = orient.chartSign e p
    · exact Or.inl ⟨hS_sub hx, h⟩
    · exact Or.inr ⟨hS_sub hx, h⟩
  have hnot_u2 : ¬ (S ∩ U2).Nonempty := by
    intro hne
    have h1 : (S ∩ U1).Nonempty := ⟨p, hp, hS_sub hp, rfl⟩
    obtain ⟨x, _, hx1, hx2⟩ := hS_conn U1 U2 hU1_open hU2_open hsub h1 hne
    exact hx2.2 hx1.2
  by_contra hne
  exact hnot_u2 ⟨q, hq, hS_sub hq, Ne.symm hne⟩

private lemma signInt_mul_eq {a b : ℝ} (ha : a ≠ 0) :
    (if 0 < a * b then (1 : ℤ) else if a * b < 0 then -1 else 0) =
      (if 0 < a then (1 : ℤ) else -1) *
        (if 0 < b then (1 : ℤ) else if b < 0 then -1 else 0) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hna : ¬ 0 < a := not_lt.mpr ha_neg.le
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hnb : ¬ 0 < b := not_lt.mpr hb_neg.le
      have hab : 0 < a * b := mul_pos_of_neg_of_neg ha_neg hb_neg
      simp [hab, hna, hnb, hb_neg]
    · simp [hna]
    · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
      have hnab : ¬ 0 < a * b := not_lt.mpr hab.le
      simp [hab, hnab, hna, hb_pos]
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hnb : ¬ 0 < b := not_lt.mpr hb_neg.le
      have hab : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
      have hnab : ¬ 0 < a * b := not_lt.mpr hab.le
      simp [hab, hnab, ha_pos, hnb, hb_neg]
    · simp [ha_pos]
    · have hab : 0 < a * b := mul_pos ha_pos hb_pos
      simp [hab, ha_pos, hb_pos]

lemma transverseSign_comp_left_eq
    {f₁ f₂ : Euc 2 → Euc4} {T : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₁ : DifferentiableAt ℝ f₁ (T x₁)) (hT : DifferentiableAt ℝ T x₁)
    (hdetT : LinearMap.det (fderiv ℝ T x₁).toLinearMap ≠ 0) :
    transverseSign (show 2 + 2 = 4 by norm_num) (f₁ ∘ T) f₂ x₁ x₂ =
      (if 0 < LinearMap.det (fderiv ℝ T x₁).toLinearMap then (1 : ℤ) else -1) *
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ f₂ (T x₁) x₂ := by
  let blockT : Euc4 →L[ℝ] Euc4 :=
    (inlEuc (show 2 + 2 = 4 by norm_num)).comp ((fderiv ℝ T x₁).comp (projLeft (show 2 + 2 = 4 by norm_num))) +
    (inrEuc (show 2 + 2 = 4 by norm_num)).comp (projRight (show 2 + 2 = 4 by norm_num))
  have hcomp : transverseDiffMap (show 2 + 2 = 4 by norm_num) (f₁ ∘ T) f₂ x₁ x₂ =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ (T x₁) x₂).comp blockT := by
    ext v
    have hfd : fderiv ℝ (f₁ ∘ T) x₁ = (fderiv ℝ f₁ (T x₁)).comp (fderiv ℝ T x₁) :=
      (hf₁.hasFDerivAt.comp x₁ hT.hasFDerivAt).fderiv
    have hpL : projLeft (show 2 + 2 = 4 by norm_num) (blockT v) = fderiv ℝ T x₁ (projLeft (show 2 + 2 = 4 by norm_num) v) := by
      simp [blockT]
    have hpR : projRight (show 2 + 2 = 4 by norm_num) (blockT v) = projRight (show 2 + 2 = 4 by norm_num) v := by
      simp [blockT]
    simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hfd, hpL, hpR]
  have hdet_block : LinearMap.det blockT.toLinearMap = LinearMap.det (fderiv ℝ T x₁).toLinearMap := by
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b4.toBasis blockT.toLinearMap,
      ← LinearMap.det_toMatrix b2.toBasis (fderiv ℝ T x₁).toLinearMap]
    let MT := LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ T x₁).toLinearMap
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![MT 0 0, MT 0 1, 0, 0], ![MT 1 0, MT 1 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    have hMeq : LinearMap.toMatrix b4.toBasis b4.toBasis blockT.toLinearMap = M4 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrepr4 : ∀ w : Euc4, b4.toBasis.repr w i = w i := fun _ => rfl
      have hbj4 : b4.toBasis j = EuclideanSpace.single j (1 : ℝ) := by ext m; simp [b4, EuclideanSpace.single]
      rw [hrepr4, hbj4]
      have hMT : ∀ a b : Fin 2, MT a b = (fderiv ℝ T x₁ (EuclideanSpace.single b (1 : ℝ))) a := fun a b => by
        dsimp only [MT]; rw [LinearMap.toMatrix_apply]
        have hrepr2 : ∀ w : Euc 2, b2.toBasis.repr w a = w a := fun _ => rfl
        have hbb : b2.toBasis b = EuclideanSpace.single b (1 : ℝ) := by ext m; simp [b2, EuclideanSpace.single]
        rw [hrepr2, hbb]; rfl
      have hpL : projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)) =
          if j = 0 then EuclideanSpace.single 0 (1 : ℝ) else if j = 1 then EuclideanSpace.single 1 (1 : ℝ) else 0 := by
        fin_cases j <;> (ext m; fin_cases m <;> simp [projLeft, prodEucEquiv, EuclideanSpace.single])
      have hpR : projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)) =
          if j = 2 then EuclideanSpace.single 0 (1 : ℝ) else if j = 3 then EuclideanSpace.single 1 (1 : ℝ) else 0 := by
        fin_cases j <;> (ext m; fin_cases m <;> simp [projRight, prodEucEquiv, EuclideanSpace.single])
      change (blockT (EuclideanSpace.single j (1 : ℝ))) i = M4 i j
      simp only [blockT, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hpL, hpR]
      fin_cases i <;> fin_cases j <;>
        simp [M4, hMT, inlEuc, inrEuc, prodEucEquiv, EuclideanSpace.single, Fin.addCases]
    rw [hMeq, Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  unfold transverseSign
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (f₁ ∘ T) f₂ x₁ x₂).toLinearMap =
      LinearMap.det (fderiv ℝ T x₁).toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ (T x₁) x₂).toLinearMap := by
    rw [hcomp]
    change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ (T x₁) x₂).toLinearMap.comp blockT.toLinearMap) = _
    rw [LinearMap.det_comp, hdet_block, mul_comm]
  rw [hdet_eq]
  exact signInt_mul_eq hdetT

lemma transverseSign_comp_right_eq
    {f₁ f₂ : Euc 2 → Euc4} {T : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₂ : DifferentiableAt ℝ f₂ (T x₂)) (hT : DifferentiableAt ℝ T x₂)
    (hdetT : LinearMap.det (fderiv ℝ T x₂).toLinearMap ≠ 0) :
    transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (if 0 < LinearMap.det (fderiv ℝ T x₂).toLinearMap then (1 : ℤ) else -1) *
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂) := by
  let blockT : Euc4 →L[ℝ] Euc4 :=
    (inlEuc (show 2 + 2 = 4 by norm_num)).comp (projLeft (show 2 + 2 = 4 by norm_num)) +
    (inrEuc (show 2 + 2 = 4 by norm_num)).comp ((fderiv ℝ T x₂).comp (projRight (show 2 + 2 = 4 by norm_num)))
  have hcomp : transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).comp blockT := by
    ext v
    have hfd : fderiv ℝ (f₂ ∘ T) x₂ = (fderiv ℝ f₂ (T x₂)).comp (fderiv ℝ T x₂) :=
      (hf₂.hasFDerivAt.comp x₂ hT.hasFDerivAt).fderiv
    have hpL : projLeft (show 2 + 2 = 4 by norm_num) (blockT v) = projLeft (show 2 + 2 = 4 by norm_num) v := by
      simp [blockT]
    have hpR : projRight (show 2 + 2 = 4 by norm_num) (blockT v) = fderiv ℝ T x₂ (projRight (show 2 + 2 = 4 by norm_num) v) := by
      simp [blockT]
    simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hfd, hpL, hpR]
  have hdet_block : LinearMap.det blockT.toLinearMap = LinearMap.det (fderiv ℝ T x₂).toLinearMap := by
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b4.toBasis blockT.toLinearMap,
      ← LinearMap.det_toMatrix b2.toBasis (fderiv ℝ T x₂).toLinearMap]
    let MT := LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ T x₂).toLinearMap
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, MT 0 0, MT 0 1], ![0, 0, MT 1 0, MT 1 1]]
    have hMeq : LinearMap.toMatrix b4.toBasis b4.toBasis blockT.toLinearMap = M4 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrepr4 : ∀ w : Euc4, b4.toBasis.repr w i = w i := fun _ => rfl
      have hbj4 : b4.toBasis j = EuclideanSpace.single j (1 : ℝ) := by ext m; simp [b4, EuclideanSpace.single]
      rw [hrepr4, hbj4]
      have hMT : ∀ a b : Fin 2, MT a b = (fderiv ℝ T x₂ (EuclideanSpace.single b (1 : ℝ))) a := fun a b => by
        dsimp only [MT]; rw [LinearMap.toMatrix_apply]
        have hrepr2 : ∀ w : Euc 2, b2.toBasis.repr w a = w a := fun _ => rfl
        have hbb : b2.toBasis b = EuclideanSpace.single b (1 : ℝ) := by ext m; simp [b2, EuclideanSpace.single]
        rw [hrepr2, hbb]; rfl
      have hpL : projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)) =
          if j = 0 then EuclideanSpace.single 0 (1 : ℝ) else if j = 1 then EuclideanSpace.single 1 (1 : ℝ) else 0 := by
        fin_cases j <;> (ext m; fin_cases m <;> simp [projLeft, prodEucEquiv, EuclideanSpace.single])
      have hpR : projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)) =
          if j = 2 then EuclideanSpace.single 0 (1 : ℝ) else if j = 3 then EuclideanSpace.single 1 (1 : ℝ) else 0 := by
        fin_cases j <;> (ext m; fin_cases m <;> simp [projRight, prodEucEquiv, EuclideanSpace.single])
      change (blockT (EuclideanSpace.single j (1 : ℝ))) i = M4 i j
      simp only [blockT, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hpL, hpR]
      fin_cases i <;> fin_cases j <;>
        simp [M4, hMT, inlEuc, inrEuc, prodEucEquiv, EuclideanSpace.single, Fin.addCases]
    rw [hMeq, Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  unfold transverseSign
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂).toLinearMap =
      LinearMap.det (fderiv ℝ T x₂).toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap := by
    rw [hcomp]
    change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap.comp blockT.toLinearMap) = _
    rw [LinearMap.det_comp, hdet_block, mul_comm]
  rw [hdet_eq]
  exact signInt_mul_eq hdetT

/-- Universal local inverse of a `C^∞` projection `π : Euc 2 → Euc 2` (smooth on an open set
`U_π ∋ u₀`) with `π u₀ = 0` and bijective `fderiv ℝ π u₀`, including nonvanishing constant-sign
Jacobian determinant on `ball 0 r_v`! -/
lemma exists_local_inverse_2d_with_const_det_sign
    {π : Euc 2 → Euc 2} {U_π : Set (Euc 2)} {u₀ : Euc 2} {r_u0 : ℝ} (hru0 : 0 < r_u0)
    (hUπ_open : IsOpen U_π) (hu₀_U : u₀ ∈ U_π)
    (hπ_cd_on : ContDiffOn ℝ ∞ π U_π) (hπ_zero : π u₀ = 0)
    (hπ_bij : Function.Bijective (fderiv ℝ π u₀)) :
    ∃ (r_u r_v : ℝ) (u_inv : Euc 2 → Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧ 0 < r_v ∧
      ContDiffOn ℝ ∞ u_inv (Metric.ball (0 : Euc 2) r_v) ∧
      u_inv 0 = u₀ ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) r_v, u_inv v ∈ Metric.ball u₀ r_u) ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) r_v, π (u_inv v) = v) ∧
      (∀ u ∈ Metric.closedBall u₀ r_u, π u ∈ Metric.ball (0 : Euc 2) r_v → u_inv (π u) = u) ∧
      Set.InjOn π (Metric.closedBall u₀ r_u) ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) r_v, LinearMap.det (fderiv ℝ u_inv v).toLinearMap ≠ 0) ∧
      (∀ v₁ ∈ Metric.ball (0 : Euc 2) r_v, ∀ v₂ ∈ Metric.ball (0 : Euc 2) r_v,
        (0 < LinearMap.det (fderiv ℝ u_inv v₁).toLinearMap ↔
          0 < LinearMap.det (fderiv ℝ u_inv v₂).toLinearMap)) := by
  have hπ_cd : ContDiffAt ℝ ∞ π u₀ := hπ_cd_on.contDiffAt (hUπ_open.mem_nhds hu₀_U)
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ π u₀).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt π (L : Euc 2 →L[ℝ] Euc 2) u₀ := by
    have hLeq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π u₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hπ_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hπ_cd.toOpenPartialHomeomorph π hfd (by simp)
  have hu₀_src : u₀ ∈ ph.source := hπ_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hph_coe : ∀ u, ph u = π u := fun u => congrFun (hπ_cd.toOpenPartialHomeomorph_coe hfd (by simp)) u
  have h0_tgt : (0 : Euc 2) ∈ ph.target := by
    rw [← hπ_zero, ← hph_coe u₀]; exact ph.map_source hu₀_src
  have hsymm_cd : ContDiffAt ℝ ∞ ph.symm (0 : Euc 2) := by
    rw [← hπ_zero]; exact hπ_cd.to_localInverse hfd (by simp)
  have hπ_fd_cont : ContinuousOn (fderiv ℝ π) U_π := hπ_cd_on.continuousOn_fderiv_of_isOpen hUπ_open (by simp)
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdetπ_cont : ContinuousOn (fun u : Euc 2 => LinearMap.det (fderiv ℝ π u).toLinearMap) U_π := by
    have hEq : (fun u : Euc 2 => LinearMap.det (fderiv ℝ π u).toLinearMap) =
        fun u => Matrix.det (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ π u).toLinearMap) := by
      funext u; rw [LinearMap.det_toMatrix]
    rw [hEq]
    simp_rw [Matrix.det_apply]
    refine continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun i _ => ?_).const_smul _
    have hentry : (fun u : Euc 2 => (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ π u).toLinearMap) (σ i) i) =
        fun u => (fderiv ℝ π u (b2.toBasis i)) (σ i) := by
      funext u; rw [LinearMap.toMatrix_apply]; rfl
    rw [hentry]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Euc 2) (b2.toBasis i)).continuous)).comp_continuousOn hπ_fd_cont
  have hdetπ_u0 : LinearMap.det (fderiv ℝ π u₀).toLinearMap ≠ 0 := by
    intro h0
    let e := LinearEquiv.ofBijective (fderiv ℝ π u₀).toLinearMap hπ_bij
    have h1 : LinearMap.det (e.symm.toLinearMap.comp (fderiv ℝ π u₀).toLinearMap) = 1 := by
      rw [show e.symm.toLinearMap.comp (fderiv ℝ π u₀).toLinearMap = LinearMap.id from
        LinearMap.ext e.left_inv, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hU_nondeg : IsOpen (U_π ∩ (fun u => LinearMap.det (fderiv ℝ π u).toLinearMap) ⁻¹' {0}ᶜ) :=
    hdetπ_cont.isOpen_inter_preimage hUπ_open isOpen_ne
  obtain ⟨r_u', hru'_pos, hru'_sub⟩ := Metric.mem_nhds_iff.mp
    ((ph.open_source.inter hU_nondeg).mem_nhds ⟨hu₀_src, hu₀_U, hdetπ_u0⟩)
  let r_u : ℝ := min r_u0 (r_u' / 2)
  have hru_pos : 0 < r_u := lt_min hru0 (half_pos hru'_pos)
  have hru_le : r_u ≤ r_u0 := min_le_left _ _
  have hcl_sub_src : Metric.closedBall u₀ r_u ⊆ ph.source := fun u hu =>
    (hru'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru'_pos))))).1
  have hcl_sub_U : Metric.closedBall u₀ r_u ⊆ U_π := fun u hu =>
    (hru'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru'_pos))))).2.1
  have hcl_nondeg : ∀ u ∈ Metric.closedBall u₀ r_u, LinearMap.det (fderiv ℝ π u).toLinearMap ≠ 0 := fun u hu =>
    (hru'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru'_pos))))).2.2
  have hsymm_0 : ph.symm 0 = u₀ := by
    rw [← hπ_zero, ← hph_coe u₀]; exact ph.left_inv hu₀_src
  have hpre_u : ph.symm ⁻¹' Metric.ball u₀ r_u ∈ 𝓝 (0 : Euc 2) :=
    (hsymm_cd.continuousAt).preimage_mem_nhds (by rw [hsymm_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hru_pos))
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ph.open_target.mem_nhds h0_tgt) hpre_u)
  have hball_tgt : Metric.ball (0 : Euc 2) r_v ⊆ ph.target := fun v hv => (hrv_sub hv).1
  have hball_maps : ∀ v ∈ Metric.ball (0 : Euc 2) r_v, ph.symm v ∈ Metric.ball u₀ r_u := fun v hv => (hrv_sub hv).2
  have hright : ∀ v ∈ Metric.ball (0 : Euc 2) r_v, π (ph.symm v) = v := fun v hv => by
    rw [← hph_coe]; exact ph.right_inv (hball_tgt hv)
  have hsymm_cd_on : ContDiffOn ℝ ∞ ph.symm (Metric.ball (0 : Euc 2) r_v) := by
    intro v hv
    let u := ph.symm v
    have hu_U : u ∈ U_π := hcl_sub_U (Metric.ball_subset_closedBall (hball_maps v hv))
    have hπ_at : ContDiffAt ℝ ∞ π u := hπ_cd_on.contDiffAt (hUπ_open.mem_nhds hu_U)
    have hdet_ne_u : LinearMap.det (fderiv ℝ π u).toLinearMap ≠ 0 :=
      hcl_nondeg u (Metric.ball_subset_closedBall (hball_maps v hv))
    have hbij_u : Function.Bijective (fderiv ℝ π u) := by
      have hinj : Function.Injective (fderiv ℝ π u) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        let M := LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ π u).toLinearMap
        have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
          rw [← Matrix.det_fin_two, LinearMap.det_toMatrix]; exact hdet_ne_u
        have hmul : ∀ i : Fin 2, M i 0 * w 0 + M i 1 * w 1 = 0 := fun i => by
          have h1 : (fderiv ℝ π u w) i = (M.mulVec (b2.toBasis.repr w)) i := by
            have hL : (Matrix.toLin b2.toBasis b2.toBasis M) w = fderiv ℝ π u w := by
              dsimp only [M]; rw [Matrix.toLin_toMatrix]; rfl
            rw [← hL, Matrix.toLin_apply]
            have hsum : (∑ j : Fin 2, M.mulVec (b2.toBasis.repr w) j • b2.toBasis j) i =
                M.mulVec (b2.toBasis.repr w) i := by
              rw [Fin.sum_univ_two]; fin_cases i <;> simp [b2]
            rw [← hsum]
          rw [hw] at h1
          have h0 : M.mulVec (b2.toBasis.repr w) i = 0 := h1.symm
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b2] using h0
        have he0 := hmul 0
        have he1 := hmul 1
        have hw0 : w 0 = 0 := by
          have : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * w 0 = 0 := by
            calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * w 0
                = M 1 1 * (M 0 0 * w 0 + M 0 1 * w 1) - M 0 1 * (M 1 0 * w 0 + M 1 1 * w 1) := by ring
              _ = 0 := by rw [he0, he1]; ring
          exact (mul_eq_zero.mp this).resolve_left hdetM
        have hw1 : w 1 = 0 := by
          have : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * w 1 = 0 := by
            calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * w 1
                = M 0 0 * (M 1 0 * w 0 + M 1 1 * w 1) - M 1 0 * (M 0 0 * w 0 + M 0 1 * w 1) := by ring
              _ = 0 := by rw [he0, he1]; ring
          exact (mul_eq_zero.mp this).resolve_left hdetM
        ext i; fin_cases i; exact hw0; exact hw1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let Lu : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ π u).toLinearMap hbij_u).toContinuousLinearEquiv
    have hfdu : HasFDerivAt π (Lu : Euc 2 →L[ℝ] Euc 2) u := by
      have hLeq : (Lu : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π u := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hπ_at.differentiableAt (by simp)).hasFDerivAt
    let phu := hπ_at.toOpenPartialHomeomorph π hfdu (by simp)
    have hu_src_u : u ∈ phu.source := hπ_at.mem_toOpenPartialHomeomorph_source hfdu (by simp)
    have hphu_coe : ∀ x, phu x = π x := fun x => congrFun (hπ_at.toOpenPartialHomeomorph_coe hfdu (by simp)) x
    have hsymm_u_cd : ContDiffAt ℝ ∞ phu.symm v := by
      have hv_eq : π u = v := hright v hv
      rw [← hv_eq]; exact hπ_at.to_localInverse hfdu (by simp)
    have hev : ph.symm =ᶠ[𝓝 v] phu.symm := by
      have hcont_symm : ContinuousAt ph.symm v := ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds (hball_tgt hv))
      filter_upwards [Metric.isOpen_ball.mem_nhds hv, hcont_symm.preimage_mem_nhds (phu.open_source.mem_nhds hu_src_u)] with w hw1 hw2
      have h1 : phu (ph.symm w) = w := (hphu_coe (ph.symm w)).trans (hright w hw1)
      have h2 := congrArg phu.symm h1
      rw [phu.left_inv hw2] at h2
      exact h2
    exact (hsymm_u_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hdet_ne : ∀ v ∈ Metric.ball (0 : Euc 2) r_v, LinearMap.det (fderiv ℝ ph.symm v).toLinearMap ≠ 0 := fun v hv => by
    have hcomp_ev : (π ∘ ph.symm) =ᶠ[𝓝 v] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) hright
    have hd1 : DifferentiableAt ℝ π (ph.symm v) :=
      (hπ_cd_on.contDiffAt (hUπ_open.mem_nhds (hcl_sub_U (Metric.ball_subset_closedBall (hball_maps v hv))))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ph.symm v :=
      (hsymm_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
    have hfd_comp : (fderiv ℝ π (ph.symm v)).comp (fderiv ℝ ph.symm v) = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hd1.hasFDerivAt.comp v hd2.hasFDerivAt).congr_of_eventuallyEq hcomp_ev.symm).fderiv.symm.trans
        (hasFDerivAt_id v).fderiv
    intro h0
    have h1 : LinearMap.det ((fderiv ℝ π (ph.symm v)).toLinearMap.comp (fderiv ℝ ph.symm v).toLinearMap) = 1 := by
      rw [show (fderiv ℝ π (ph.symm v)).toLinearMap.comp (fderiv ℝ ph.symm v).toLinearMap = LinearMap.id from
        congrArg ContinuousLinearMap.toLinearMap hfd_comp, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdet_cont : ContinuousOn (fun v : Euc 2 => LinearMap.det (fderiv ℝ ph.symm v).toLinearMap) (Metric.ball (0 : Euc 2) r_v) := by
    have hfd_cont : ContinuousOn (fderiv ℝ ph.symm) (Metric.ball (0 : Euc 2) r_v) :=
      hsymm_cd_on.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hEq : (fun v : Euc 2 => LinearMap.det (fderiv ℝ ph.symm v).toLinearMap) =
        fun v => Matrix.det (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ ph.symm v).toLinearMap) := by
      funext v; rw [LinearMap.det_toMatrix]
    rw [hEq]
    simp_rw [Matrix.det_apply]
    refine continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun i _ => ?_).const_smul _
    have hentry : (fun v : Euc 2 => (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ ph.symm v).toLinearMap) (σ i) i) =
        fun v => (fderiv ℝ ph.symm v (b2.toBasis i)) (σ i) := by
      funext v; rw [LinearMap.toMatrix_apply]; rfl
    rw [hentry]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Euc 2) (b2.toBasis i)).continuous)).comp_continuousOn hfd_cont
  have hdet_const : ∀ v₁ ∈ Metric.ball (0 : Euc 2) r_v, ∀ v₂ ∈ Metric.ball (0 : Euc 2) r_v,
      (0 < LinearMap.det (fderiv ℝ ph.symm v₁).toLinearMap ↔
        0 < LinearMap.det (fderiv ℝ ph.symm v₂).toLinearMap) := by
    intro v₁ hv₁ v₂ hv₂
    let Upos : Set (Euc 2) := Metric.ball (0 : Euc 2) r_v ∩
      (fun v => LinearMap.det (fderiv ℝ ph.symm v).toLinearMap) ⁻¹' Set.Ioi 0
    let Uneg : Set (Euc 2) := Metric.ball (0 : Euc 2) r_v ∩
      (fun v => LinearMap.det (fderiv ℝ ph.symm v).toLinearMap) ⁻¹' Set.Iio 0
    have hUp : IsOpen Upos := hdet_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
    have hUn : IsOpen Uneg := hdet_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
    have hcov : Metric.ball (0 : Euc 2) r_v ⊆ Upos ∪ Uneg := fun v hv => by
      rcases lt_or_gt_of_ne (hdet_ne v hv) with hlt | hgt
      · exact Or.inr ⟨hv, hlt⟩
      · exact Or.inl ⟨hv, hgt⟩
    have hconn : IsPreconnected (Metric.ball (0 : Euc 2) r_v) := (convex_ball (0 : Euc 2) r_v).isPreconnected
    constructor <;> intro hpos
    · by_contra hnot
      have hneg : LinearMap.det (fderiv ℝ ph.symm v₂).toLinearMap < 0 :=
        lt_of_le_of_ne (not_lt.mp hnot) (hdet_ne v₂ hv₂)
      obtain ⟨v, _, hv1, hv2⟩ := hconn Upos Uneg hUp hUn hcov ⟨v₁, hv₁, hv₁, hpos⟩ ⟨v₂, hv₂, hv₂, hneg⟩
      exact lt_asymm (show 0 < LinearMap.det (fderiv ℝ ph.symm v).toLinearMap from hv1.2)
        (show LinearMap.det (fderiv ℝ ph.symm v).toLinearMap < 0 from hv2.2)
    · by_contra hnot
      have hneg : LinearMap.det (fderiv ℝ ph.symm v₁).toLinearMap < 0 :=
        lt_of_le_of_ne (not_lt.mp hnot) (hdet_ne v₁ hv₁)
      obtain ⟨v, _, hv1, hv2⟩ := hconn Upos Uneg hUp hUn hcov ⟨v₂, hv₂, hv₂, hpos⟩ ⟨v₁, hv₁, hv₁, hneg⟩
      exact lt_asymm (show 0 < LinearMap.det (fderiv ℝ ph.symm v).toLinearMap from hv1.2)
        (show LinearMap.det (fderiv ℝ ph.symm v).toLinearMap < 0 from hv2.2)
  refine ⟨r_u, r_v, ph.symm, hru_pos, hru_le, hrv_pos, hsymm_cd_on, hsymm_0, hball_maps, hright,
    fun u hu _ => by rw [← hph_coe u]; exact ph.left_inv (hcl_sub_src hu),
    fun u₁ hu₁ u₂ hu₂ hEq => by
      have := ph.injOn (hcl_sub_src hu₁) (hcl_sub_src hu₂) (by rw [hph_coe, hph_coe]; exact hEq)
      exact this,
    hdet_ne, hdet_const⟩

/-- Coordinate-`(1, 3)` bijectivity from transversality against `w ↦ (w 0, 0, w 1, 0)` in `Euc4`. -/
lemma bijective_proj13_of_transverse_02
    {S : Euc 2 → Euc4} {u₀ w₀ : Euc 2}
    (hS_diff : DifferentiableAt ℝ S u₀)
    (htr : LinearMap.range (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) w₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ S u₀).toLinearMap = ⊤) :
    Function.Bijective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 1, S u 3]) u₀) := by
  let P13 : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hP13_eq : (fun u : Euc 2 => WithLp.toLp 2 ![S u 1, S u 3]) = P13 ∘ S := by
    funext u; ext i; fin_cases i <;> simp [P13, EuclideanSpace.single]
  have hfd_P13 : fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 1, S u 3]) u₀ = P13.comp (fderiv ℝ S u₀) := by
    rw [hP13_eq]; exact (P13.hasFDerivAt.comp u₀ hS_diff.hasFDerivAt).fderiv
  let L_W : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  have hW_lin : (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) = L_W := by
    funext w; ext i; fin_cases i <;> simp [L_W, EuclideanSpace.single]
  have hP13_W : ∀ a : Euc 2, P13 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) w₀ a) = 0 := by
    intro a; rw [hW_lin, ContinuousLinearMap.fderiv]
    ext i; fin_cases i <;> simp [P13, L_W, EuclideanSpace.single]
  have hsurj : Function.Surjective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 1, S u 3]) u₀) := by
    intro v
    let y : Euc4 := WithLp.toLp 2 ![(0 : ℝ), v 0, 0, v 1]
    have hy : y ∈ (⊤ : Submodule ℝ Euc4) := trivial
    rw [← htr] at hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨a, rfl⟩, y₂, ⟨b, rfl⟩, hy_sum⟩
    refine ⟨b, ?_⟩
    rw [hfd_P13, ContinuousLinearMap.comp_apply]
    have hP_y : P13 y = v := by ext i; fin_cases i <;> simp [P13, y, EuclideanSpace.single]
    have h1 := congrArg P13 hy_sum
    rw [map_add] at h1
    change P13 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) w₀ a) + P13 (fderiv ℝ S u₀ b) = P13 y at h1
    rw [hP13_W a, zero_add, hP_y] at h1
    exact h1
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Coordinate-`(0, 3)` bijectivity from transversality against `w ↦ (0, w 0, w 1, 0)` in `Euc4`. -/
lemma bijective_proj03_of_transverse_12
    {S : Euc 2 → Euc4} {u₀ w₀ : Euc 2}
    (hS_diff : DifferentiableAt ℝ S u₀)
    (htr : LinearMap.range (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), w 0, w 1, 0]) w₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ S u₀).toLinearMap = ⊤) :
    Function.Bijective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 0, S u 3]) u₀) := by
  let P03 : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hP03_eq : (fun u : Euc 2 => WithLp.toLp 2 ![S u 0, S u 3]) = P03 ∘ S := by
    funext u; ext i; fin_cases i <;> simp [P03, EuclideanSpace.single]
  have hfd_P03 : fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 0, S u 3]) u₀ = P03.comp (fderiv ℝ S u₀) := by
    rw [hP03_eq]; exact (P03.hasFDerivAt.comp u₀ hS_diff.hasFDerivAt).fderiv
  let L_W : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  have hW_lin : (fun w : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), w 0, w 1, 0]) = L_W := by
    funext w; ext i; fin_cases i <;> simp [L_W, EuclideanSpace.single]
  have hP03_W : ∀ a : Euc 2, P03 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), w 0, w 1, 0]) w₀ a) = 0 := by
    intro a; rw [hW_lin, ContinuousLinearMap.fderiv]
    ext i; fin_cases i <;> simp [P03, L_W, EuclideanSpace.single]
  have hsurj : Function.Surjective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 0, S u 3]) u₀) := by
    intro v
    let y : Euc4 := WithLp.toLp 2 ![v 0, (0 : ℝ), 0, v 1]
    have hy : y ∈ (⊤ : Submodule ℝ Euc4) := trivial
    rw [← htr] at hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨a, rfl⟩, y₂, ⟨b, rfl⟩, hy_sum⟩
    refine ⟨b, ?_⟩
    rw [hfd_P03, ContinuousLinearMap.comp_apply]
    have hP_y : P03 y = v := by ext i; fin_cases i <;> simp [P03, y, EuclideanSpace.single]
    have h1 := congrArg P03 hy_sum
    rw [map_add] at h1
    change P03 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), w 0, w 1, 0]) w₀ a) + P03 (fderiv ℝ S u₀ b) = P03 y at h1
    rw [hP03_W a, zero_add, hP_y] at h1
    exact h1
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Transversality `IsManifoldTransverseAt 4 α β x y` transfers cleanly into ANY maximal-atlas
chart `e` containing `α x = β y` (even after precomposing `α` with a 2D local diffeo `T`!). -/
lemma transverse_in_chart_of_IsManifoldTransverseAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc 2 → M} {x y : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y)
    (hEq : α x = β y)
    (htr : IsManifoldTransverseAt 4 α β x y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : α x ∈ e.source)
    {T : Euc 2 → Euc 2} {x' : Euc 2} (hTx' : T x' = x)
    (hT_cd : ContDiffAt ℝ ∞ T x') (hT_bij : Function.Bijective (fderiv ℝ T x')) :
    LinearMap.range (fderiv ℝ (e ∘ α ∘ T) x').toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap = ⊤ := by
  let e₀ := chartAt Euc4 (α x)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (α x)
  have hsrc₀ : α x ∈ e₀.source := mem_chart_source Euc4 (α x)
  have htr₀ : LinearMap.range (fderiv ℝ (e₀ ∘ α) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₀ ∘ β) y).toLinearMap = ⊤ := by
    have h := htr hEq; change _ ⊔ _ = ⊤ at h; exact h
  let φ : Euc4 → Euc4 := e ∘ e₀.symm
  let ψ : Euc4 → Euc4 := e₀ ∘ e.symm
  have hφ_cd : ContDiffAt ℝ ∞ φ (e₀ (α x)) := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds
      (by rw [e₀.left_inv hsrc₀]; exact hsrc))).comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_target.mem_nhds (e₀.map_source hsrc₀)))
  have hψ_cd : ContDiffAt ℝ ∞ ψ (e (α x)) := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds
      (by rw [e.left_inv hsrc]; exact hsrc₀))).comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc)))
  have hφ_diff : DifferentiableAt ℝ φ (e₀ (α x)) := hφ_cd.differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ (e (α x)) := hψ_cd.differentiableAt (by simp)
  have hφψ_ev : φ ∘ ψ =ᶠ[𝓝 (e (α x))] id := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    filter_upwards [hO.mem_nhds ⟨e.map_source hsrc, by
      change e.symm (e (α x)) ∈ e₀.source; rw [e.left_inv hsrc]; exact hsrc₀⟩] with z hz
    change e (e₀.symm (e₀ (e.symm z))) = z
    rw [e₀.left_inv hz.2, e.right_inv hz.1]
  have hφ_surj : Function.Surjective (fderiv ℝ φ (e₀ (α x))) := by
    have hval : ψ (e (α x)) = e₀ (α x) := congrArg e₀ (e.left_inv hsrc)
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (e₀ (α x))) (ψ (e (α x))) := by rw [hval]; exact hφ_diff.hasFDerivAt
    have hcomp := ((hfd_φ.comp (e (α x)) hψ_diff.hasFDerivAt).congr_of_eventuallyEq hφψ_ev.symm).fderiv.symm.trans
      (hasFDerivAt_id (e (α x))).fderiv
    intro w; refine ⟨fderiv ℝ ψ (e (α x)) w, ?_⟩
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hcomp
    simpa using h1
  have he₀α_diff : DifferentiableAt ℝ (e₀ ∘ α) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hsrc₀)).comp x hα)).differentiableAt (by simp)
  have he₀β_diff : DifferentiableAt ℝ (e₀ ∘ β) y :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds (hEq ▸ hsrc₀))).comp y hβ)).differentiableAt (by simp)
  have hα_ev : (e ∘ α ∘ T) =ᶠ[𝓝 x'] φ ∘ (e₀ ∘ α) ∘ T := by
    have hcont : ContinuousAt (α ∘ T) x' := (hTx'.symm ▸ hα.continuousAt).comp hT_cd.continuousAt
    filter_upwards [hcont.preimage_mem_nhds
      (by simpa [Function.comp_def, hTx'] using e₀.open_source.mem_nhds hsrc₀)] with u hu
    exact congrArg e (e₀.left_inv hu).symm
  have hβ_ev : (e ∘ β) =ᶠ[𝓝 y] φ ∘ (e₀ ∘ β) := by
    filter_upwards [hβ.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (hEq ▸ hsrc₀))] with v hv
    change e (β v) = e (e₀.symm (e₀ (β v)))
    rw [e₀.left_inv hv]
  have hfd_α : fderiv ℝ (e ∘ α ∘ T) x' =
      (fderiv ℝ φ (e₀ (α x))).comp ((fderiv ℝ (e₀ ∘ α) x).comp (fderiv ℝ T x')) := by
    have hd1 : HasFDerivAt (e₀ ∘ α) (fderiv ℝ (e₀ ∘ α) x) (T x') := by rw [hTx']; exact he₀α_diff.hasFDerivAt
    have hd2 : HasFDerivAt ((e₀ ∘ α) ∘ T) ((fderiv ℝ (e₀ ∘ α) x).comp (fderiv ℝ T x')) x' :=
      hd1.comp x' (hT_cd.differentiableAt (by simp)).hasFDerivAt
    have hd3 : HasFDerivAt φ (fderiv ℝ φ (e₀ (α x))) (((e₀ ∘ α) ∘ T) x') := by
      simp only [Function.comp_def, hTx']; exact hφ_diff.hasFDerivAt
    exact ((hd3.comp x' hd2).congr_of_eventuallyEq hα_ev).fderiv
  have hfd_β : fderiv ℝ (e ∘ β) y = (fderiv ℝ φ (e₀ (α x))).comp (fderiv ℝ (e₀ ∘ β) y) := by
    have hd3 : HasFDerivAt φ (fderiv ℝ φ (e₀ (α x))) ((e₀ ∘ β) y) := by
      change HasFDerivAt φ (fderiv ℝ φ (e₀ (α x))) (e₀ (β y)); rw [← hEq]; exact hφ_diff.hasFDerivAt
    exact ((hd3.comp y he₀β_diff.hasFDerivAt).congr_of_eventuallyEq hβ_ev).fderiv
  rw [eq_top_iff]; intro w _
  obtain ⟨v, rfl⟩ := hφ_surj w
  have hv : v ∈ (⊤ : Submodule ℝ Euc4) := trivial
  rw [← htr₀] at hv
  rcases Submodule.mem_sup.mp hv with ⟨v₁, ⟨a, rfl⟩, v₂, ⟨b, rfl⟩, hv_sum⟩
  obtain ⟨a', rfl⟩ := hT_bij.2 a
  rw [← hv_sum, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · refine ⟨a', ?_⟩; rw [hfd_α]; rfl
  · refine ⟨b, ?_⟩; rw [hfd_β]; rfl

/-- Smooth vertical cutoff `= 0` for `t ≤ 1/2` and `= 1` for `t ≥ 3/4` (used in `fig15_9Straighten4D`). -/
def fig15_9CutZ2 (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 2)

lemma fig15_9CutZ2_contDiff : ContDiff ℝ ∞ fig15_9CutZ2 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma fig15_9CutZ2_zero {t : ℝ} (ht : t ≤ 1 / 2) : fig15_9CutZ2 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma fig15_9CutZ2_one {t : ℝ} (ht : 3 / 4 ≤ t) : fig15_9CutZ2 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma fig15_9CutZ2_deriv (t : ℝ) : deriv fig15_9CutZ2 t = 4 * deriv Real.smoothTransition (4 * t - 2) := by
  have h1 : HasDerivAt (fun τ : ℝ => 4 * τ - 2) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (2 : ℝ)
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * t - 2)) (4 * t - 2) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt fig15_9CutZ2 (deriv Real.smoothTransition (4 * t - 2) * 4) t := h2.comp t h1
  rw [hcomp.deriv]; ring

/-- Straightening diffeomorphism `H_str` in Fig. 15.9 coordinates: fixes `{z₁ = z₃ = 0}` (Whitney
disc) and `{z₂ ≤ 1/2}` (bottom sheet `F`) identically, while mapping `{z₀ = 0, z₂ = 1}` onto the
local transverse graph `(g₀(z₁, z₃), z₁, 1 + g₂(z₁, z₃), z₃)`! -/
def fig15_9Straighten4D (g₀ g₂ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0 + fig15_9CutZ2 (z 2) * g₀ (WithLp.toLp 2 ![z 1, z 3]),
    z 1, z 2 + fig15_9CutZ2 (z 2) * g₂ (WithLp.toLp 2 ![z 1, z 3]), z 3]

lemma fig15_9Straighten4D_contDiff {g₀ g₂ : Euc 2 → ℝ} (hg₀ : ContDiff ℝ ∞ g₀) (hg₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fig15_9Straighten4D g₀ g₂) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h13 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 3]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hz1
    · exact hz3
  have hcut : ContDiff ℝ ∞ (fun z : Euc4 => fig15_9CutZ2 (z 2)) := fig15_9CutZ2_contDiff.comp hz2
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz0.add (hcut.mul (hg₀.comp h13))
  · exact hz1
  · exact hz2.add (hcut.mul (hg₂.comp h13))
  · exact hz3

lemma fig15_9Straighten4D_injective_and_bijective_fderiv {g₀ g₂ : Euc 2 → ℝ}
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₂ : ContDiff ℝ ∞ g₂)
    (hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * g₂ v| ≤ 1 / 2) :
    Function.Injective (fig15_9Straighten4D g₀ g₂) ∧
    ∀ z : Euc4, Function.Bijective (fderiv ℝ (fig15_9Straighten4D g₀ g₂) z) := by
  have hstrict : ∀ v : Euc 2, StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * g₂ v) := fun v => by
    refine strictMono_of_deriv_pos fun t => ?_
    have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * g₂ v) (1 + deriv fig15_9CutZ2 t * g₂ v) t :=
      (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const (g₂ v))
    rw [hd.deriv]
    linarith only [(abs_le.mp (hderiv_small t v)).1]
  have hinj : Function.Injective (fig15_9Straighten4D g₀ g₂) := by
    intro a b hEq
    have h0 := congrArg (fun w : Euc4 => w 0) hEq
    have h1 := congrArg (fun w : Euc4 => w 1) hEq
    have h2 := congrArg (fun w : Euc4 => w 2) hEq
    have h3 := congrArg (fun w : Euc4 => w 3) hEq
    simp only [fig15_9Straighten4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    rw [← h1, ← h3] at h2 h0
    have h2' : a 2 = b 2 := (hstrict (WithLp.toLp 2 ![a 1, a 3])).injective h2
    rw [h2'] at h0
    have h0' : a 0 = b 0 := by linarith only [h0]
    ext k; fin_cases k
    · exact h0'
    · exact h1
    · exact h2'
    · exact h3
  refine ⟨hinj, fun z => ?_⟩
  have hH_cd := fig15_9Straighten4D_contDiff hg₀ hg₂
  have hH_diff : DifferentiableAt ℝ (fig15_9Straighten4D g₀ g₂) z := hH_cd.differentiable (by simp) z
  have hcol : ∀ (k : Fin 4) (v : Euc4), (fderiv ℝ (fig15_9Straighten4D g₀ g₂) z v) k =
      fderiv ℝ (fun w => fig15_9Straighten4D g₀ g₂ w k) z v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hH_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
  have hinj_fd : Function.Injective (fderiv ℝ (fig15_9Straighten4D g₀ g₂) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : v 1 = 0 := by
      have h := congrArg (fun w : Euc4 => w 1) hv
      rw [hcol 1 v] at h
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z v = 0 at h
      rw [ContinuousLinearMap.fderiv] at h; exact h
    have hv3 : v 3 = 0 := by
      have h := congrArg (fun w : Euc4 => w 3) hv
      rw [hcol 3 v] at h
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z v = 0 at h
      rw [ContinuousLinearMap.fderiv] at h; exact h
    have hv_line : ∀ (k : Fin 4), (fderiv ℝ (fig15_9Straighten4D g₀ g₂) z v) k =
        deriv (fun τ : ℝ => fig15_9Straighten4D g₀ g₂ (z + τ • v) k) 0 := fun k => by
      have hl : HasDerivAt (fun τ : ℝ => z + τ • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have h0' : z + (0 : ℝ) • v = z := by simp
      have hfd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hH_diff.hasFDerivAt
      rw [← h0'] at hfd
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hl
      rw [h0'] at hc
      change HasDerivAt (fun τ : ℝ => fig15_9Straighten4D g₀ g₂ (z + τ • v) k)
        ((fderiv ℝ (fig15_9Straighten4D g₀ g₂) z v) k) 0 at hc
      exact hc.deriv.symm
    have h13_const : ∀ τ : ℝ, WithLp.toLp 2 ![(z + τ • v) 1, (z + τ • v) 3] = WithLp.toLp 2 ![z 1, z 3] := fun τ => by
      ext i; fin_cases i <;> simp [hv1, hv3]
    have hv2 : v 2 = 0 := by
      have h := congrArg (fun w : Euc4 => w 2) hv
      rw [hv_line 2] at h
      have hEq_f : (fun τ : ℝ => fig15_9Straighten4D g₀ g₂ (z + τ • v) 2) =
          fun τ => (z 2 + τ * v 2) + fig15_9CutZ2 (z 2 + τ * v 2) * g₂ (WithLp.toLp 2 ![z 1, z 3]) := by
        funext τ; simp only [fig15_9Straighten4D, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, h13_const τ]; simp
      rw [hEq_f] at h
      have hl2 : HasDerivAt (fun τ : ℝ => z 2 + τ * v 2) (v 2) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (z 2)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 2))
      have hcut_hd : HasDerivAt (fun τ : ℝ => fig15_9CutZ2 (z 2 + τ * v 2)) (deriv fig15_9CutZ2 (z 2) * v 2) 0 := by
        have h1 : HasDerivAt fig15_9CutZ2 (deriv fig15_9CutZ2 (z 2)) (z 2 + (0 : ℝ) * v 2) := by
          simpa using (fig15_9CutZ2_contDiff.differentiable (by simp) (z 2)).hasDerivAt
        have hc := h1.comp (0 : ℝ) hl2
        exact hc
      have htot := hl2.fun_add (hcut_hd.mul_const (g₂ (WithLp.toLp 2 ![z 1, z 3])))
      rw [htot.deriv] at h
      change v 2 + deriv fig15_9CutZ2 (z 2) * v 2 * g₂ (WithLp.toLp 2 ![z 1, z 3]) = (0 : ℝ) at h
      have hfac : v 2 * (1 + deriv fig15_9CutZ2 (z 2) * g₂ (WithLp.toLp 2 ![z 1, z 3])) = 0 := by linarith
      have hpos : 0 < 1 + deriv fig15_9CutZ2 (z 2) * g₂ (WithLp.toLp 2 ![z 1, z 3]) := by
        linarith only [(abs_le.mp (hderiv_small (z 2) (WithLp.toLp 2 ![z 1, z 3]))).1]
      exact (mul_eq_zero.mp hfac).resolve_right hpos.ne'
    have hv0 : v 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hv
      rw [hv_line 0] at h
      have hEq_f : (fun τ : ℝ => fig15_9Straighten4D g₀ g₂ (z + τ • v) 0) =
          fun τ => (z 0 + τ * v 0) + fig15_9CutZ2 (z 2) * g₀ (WithLp.toLp 2 ![z 1, z 3]) := by
        funext τ; simp only [fig15_9Straighten4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, h13_const τ]
        simp [hv2]
      rw [hEq_f] at h
      have htot := ((hasDerivAt_const (0 : ℝ) (z 0)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0))).fun_add
        (hasDerivAt_const (0 : ℝ) (fig15_9CutZ2 (z 2) * g₀ (WithLp.toLp 2 ![z 1, z 3])))
      rw [htot.deriv] at h
      change (0 : ℝ) + 1 * v 0 + 0 = (0 : ℝ) at h; linarith
    ext k; fin_cases k
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  exact ⟨hinj_fd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_fd⟩

/-- 4D guiding-arc coordinate map `T_arc4 (z₀, z₁, z₂, z₃) = (z₃, p(z₀, z₂) 0, p(z₀, z₂) 1, z₁)`
where `p = parabGuidingArcDiffeo s_q y_q c`, matching `W.wCore`, `parabSheetF`, and `fig15_9_diffeo_4d`! -/
def fig15_9ArcMap4D (s_q y_q c : ℝ) (z : Euc4) : Euc4 :=
  let p := parabGuidingArcDiffeo s_q y_q c (WithLp.toLp 2 ![z 0, z 2])
  WithLp.toLp 2 ![z 3, p 0, p 1, z 1]

def fig15_9ArcMap4DInv (s_q y_q c : ℝ) (x : Euc4) : Euc4 :=
  let w := parabGuidingArcDiffeoInv s_q y_q c (WithLp.toLp 2 ![x 1, x 2])
  WithLp.toLp 2 ![w 0, x 3, w 1, x 0]

lemma fig15_9ArcMap4D_contDiff (s_q y_q c : ℝ) : ContDiff ℝ ∞ (fig15_9ArcMap4D s_q y_q c) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h02 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 0, z 2]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hz0
    · exact hz2
  have hp : ContDiff ℝ ∞ (fun z : Euc4 => parabGuidingArcDiffeo s_q y_q c (WithLp.toLp 2 ![z 0, z 2])) :=
    (parabGuidingArcDiffeo_contDiff s_q y_q c).comp h02
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz3
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp
  · exact hz1

lemma fig15_9ArcMap4DInv_contDiff (s_q y_q c : ℝ) : ContDiff ℝ ∞ (fig15_9ArcMap4DInv s_q y_q c) := by
  have hx0 : ContDiff ℝ ∞ (fun x : Euc4 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : Euc4 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hx2 : ContDiff ℝ ∞ (fun x : Euc4 => x 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hx3 : ContDiff ℝ ∞ (fun x : Euc4 => x 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h12 : ContDiff ℝ ∞ (fun x : Euc4 => WithLp.toLp 2 ![x 1, x 2]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hx1
    · exact hx2
  have hw : ContDiff ℝ ∞ (fun x : Euc4 => parabGuidingArcDiffeoInv s_q y_q c (WithLp.toLp 2 ![x 1, x 2])) :=
    (parabGuidingArcDiffeoInv_contDiff s_q y_q c).comp h12
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hw
  · exact hx3
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hw
  · exact hx0

lemma fig15_9ArcMap4D_left_inv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (z : Euc4) :
    fig15_9ArcMap4DInv s_q y_q c (fig15_9ArcMap4D s_q y_q c z) = z := by
  have hp_eq : WithLp.toLp 2 ![(fig15_9ArcMap4D s_q y_q c z) 1, (fig15_9ArcMap4D s_q y_q c z) 2] =
      parabGuidingArcDiffeo s_q y_q c (WithLp.toLp 2 ![z 0, z 2]) := by
    ext i; fin_cases i <;> simp [fig15_9ArcMap4D]
  ext k; fin_cases k
  · change (parabGuidingArcDiffeoInv s_q y_q c (WithLp.toLp 2 ![(fig15_9ArcMap4D s_q y_q c z) 1, (fig15_9ArcMap4D s_q y_q c z) 2])) 0 = z 0
    rw [hp_eq, parabGuidingArcDiffeo_left_inv hL c]; rfl
  · simp [fig15_9ArcMap4DInv, fig15_9ArcMap4D]
  · change (parabGuidingArcDiffeoInv s_q y_q c (WithLp.toLp 2 ![(fig15_9ArcMap4D s_q y_q c z) 1, (fig15_9ArcMap4D s_q y_q c z) 2])) 1 = z 2
    rw [hp_eq, parabGuidingArcDiffeo_left_inv hL c]; rfl
  · simp [fig15_9ArcMap4DInv, fig15_9ArcMap4D]

lemma fig15_9ArcMap4D_right_inv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (x : Euc4) :
    fig15_9ArcMap4D s_q y_q c (fig15_9ArcMap4DInv s_q y_q c x) = x := by
  have hw_eq : WithLp.toLp 2 ![(fig15_9ArcMap4DInv s_q y_q c x) 0, (fig15_9ArcMap4DInv s_q y_q c x) 2] =
      parabGuidingArcDiffeoInv s_q y_q c (WithLp.toLp 2 ![x 1, x 2]) := by
    ext i; fin_cases i <;> simp [fig15_9ArcMap4DInv]
  ext k; fin_cases k
  · simp [fig15_9ArcMap4D, fig15_9ArcMap4DInv]
  · change (parabGuidingArcDiffeo s_q y_q c (WithLp.toLp 2 ![(fig15_9ArcMap4DInv s_q y_q c x) 0, (fig15_9ArcMap4DInv s_q y_q c x) 2])) 0 = x 1
    rw [hw_eq, parabGuidingArcDiffeo_right_inv hL c]; rfl
  · change (parabGuidingArcDiffeo s_q y_q c (WithLp.toLp 2 ![(fig15_9ArcMap4DInv s_q y_q c x) 0, (fig15_9ArcMap4DInv s_q y_q c x) 2])) 1 = x 2
    rw [hw_eq, parabGuidingArcDiffeo_right_inv hL c]; rfl
  · simp [fig15_9ArcMap4D, fig15_9ArcMap4DInv]

lemma fig15_9ArcMap4D_bijective_fderiv {s_q y_q : ℝ} (hL : 0 < y_q - (s_q ^ 2 - 1)) (c : ℝ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (fig15_9ArcMap4D s_q y_q c) z) := by
  have hcomp : fig15_9ArcMap4DInv s_q y_q c ∘ fig15_9ArcMap4D s_q y_q c = id :=
    funext (fig15_9ArcMap4D_left_inv hL c)
  have hfd := ((fig15_9ArcMap4DInv_contDiff s_q y_q c).differentiable (by simp) _).hasFDerivAt.comp z
    ((fig15_9ArcMap4D_contDiff s_q y_q c).differentiable (by simp) z).hasFDerivAt
  have h1 := hfd.fderiv
  rw [hcomp, fderiv_id] at h1
  have hinj : Function.Injective (fderiv ℝ (fig15_9ArcMap4D s_q y_q c) z) := fun v₁ v₂ hEq => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) h1
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [ha, hb, hEq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Scaling + sigmoid stretch map `M_scale(z) = (σ z₀, σ z₁, fig15_9Stretch s_len z₂, σ z₃)`. -/
def fig15_9Scale4D (σ s_len : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![σ * z 0, σ * z 1, fig15_9Stretch s_len (z 2), σ * z 3]

lemma fig15_9Scale4D_contDiff {σ s_len : ℝ} (hs : 0 < s_len) : ContDiff ℝ ∞ (fig15_9Scale4D σ s_len) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul hz0
  · exact contDiff_const.mul hz1
  · exact (fig15_9Stretch_contDiff hs).comp hz2
  · exact contDiff_const.mul hz3

lemma fig15_9Scale4D_injective_and_bijective_fderiv {σ s_len : ℝ} (hσ : 0 < σ) (hs : 0 < s_len) :
    Function.Injective (fig15_9Scale4D σ s_len) ∧
    ∀ z : Euc4, Function.Bijective (fderiv ℝ (fig15_9Scale4D σ s_len) z) := by
  have hinj : Function.Injective (fig15_9Scale4D σ s_len) := fun a b hEq => by
    have h0 := congrArg (fun w : Euc4 => w 0) hEq
    have h1 := congrArg (fun w : Euc4 => w 1) hEq
    have h2 := congrArg (fun w : Euc4 => w 2) hEq
    have h3 := congrArg (fun w : Euc4 => w 3) hEq
    simp only [fig15_9Scale4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    ext k; fin_cases k
    · exact mul_left_cancel₀ hσ.ne' h0
    · exact mul_left_cancel₀ hσ.ne' h1
    · exact (fig15_9Stretch_strictMono hs).injective h2
    · exact mul_left_cancel₀ hσ.ne' h3
  refine ⟨hinj, fun z => ?_⟩
  have hS_diff := (fig15_9Scale4D_contDiff (σ := σ) hs).differentiable (by simp) z
  have hv_line : ∀ (k : Fin 4) (v : Euc4), (fderiv ℝ (fig15_9Scale4D σ s_len) z v) k =
      deriv (fun τ : ℝ => fig15_9Scale4D σ s_len (z + τ • v) k) 0 := fun k v => by
    have hl : HasDerivAt (fun τ : ℝ => z + τ • v) v 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have h0' : z + (0 : ℝ) • v = z := by simp
    have hfd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hS_diff.hasFDerivAt
    have hcol : (fderiv ℝ (fig15_9Scale4D σ s_len) z v) k = fderiv ℝ (fun w => fig15_9Scale4D σ s_len w k) z v :=
      (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hfd.fderiv).symm
    rw [← h0'] at hfd
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hl
    rw [h0'] at hc
    change HasDerivAt (fun τ : ℝ => fig15_9Scale4D σ s_len (z + τ • v) k)
      ((fderiv ℝ (fig15_9Scale4D σ s_len) z v) k) 0 at hc
    exact hc.deriv.symm
  have hinj_fd : Function.Injective (fderiv ℝ (fig15_9Scale4D σ s_len) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hk_lin : ∀ k : Fin 4, k ≠ 2 → v k = 0 := fun k hk => by
      have h := congrArg (fun w : Euc4 => w k) hv
      rw [hv_line k v] at h
      have hEq_f : (fun τ : ℝ => fig15_9Scale4D σ s_len (z + τ • v) k) = fun τ => σ * (z k + τ * v k) := by
        funext τ; fin_cases k <;> simp_all [fig15_9Scale4D]
      rw [hEq_f] at h
      have htot := ((hasDerivAt_const (0 : ℝ) (z k)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v k))).const_mul σ
      rw [htot.deriv] at h
      change σ * (0 + 1 * v k) = (0 : ℝ) at h
      have : σ * v k = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hσ.ne'
    have hv2 : v 2 = 0 := by
      have h := congrArg (fun w : Euc4 => w 2) hv
      rw [hv_line 2 v] at h
      have hEq_f : (fun τ : ℝ => fig15_9Scale4D σ s_len (z + τ • v) 2) =
          fun τ => fig15_9Stretch s_len (z 2 + τ * v 2) := by
        funext τ; simp [fig15_9Scale4D]
      rw [hEq_f] at h
      have hl2 : HasDerivAt (fun τ : ℝ => z 2 + τ * v 2) (v 2) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (z 2)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v 2))
      have hstr : HasDerivAt (fig15_9Stretch s_len) (deriv (fig15_9Stretch s_len) (z 2)) (z 2 + (0 : ℝ) * v 2) := by
        simpa using ((fig15_9Stretch_contDiff hs).differentiable (by simp) (z 2)).hasDerivAt
      have htot : HasDerivAt (fun τ : ℝ => fig15_9Stretch s_len (z 2 + τ * v 2))
          (deriv (fig15_9Stretch s_len) (z 2) * v 2) 0 := by
        have hc := hstr.comp (0 : ℝ) hl2
        exact hc
      rw [htot.deriv] at h
      change deriv (fig15_9Stretch s_len) (z 2) * v 2 = (0 : ℝ) at h
      exact (mul_eq_zero.mp h).resolve_left (fig15_9Stretch_deriv_pos hs (z 2)).ne'
    ext k; fin_cases k
    · exact hk_lin 0 (by decide)
    · exact hk_lin 1 (by decide)
    · exact hv2
    · exact hk_lin 3 (by decide)
  exact ⟨hinj_fd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_fd⟩

private structure Fig15_9ModelSetup
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (p_q : Euc 2) (f_S : Euc 2 → M) (u_q : Euc 2)
    (K_avoid U_nbhd : Set M) (r_u0 : ℝ) where
  c : ℝ
  hsc_lt1 : |p_q 0 + c| < 1
  r_u : ℝ
  r_v : ℝ
  r_v1 : ℝ
  ρ_inj : ℝ
  ρ_good : ℝ
  ρ_str : ℝ
  s_len : ℝ
  σ : ℝ
  r_h : ℝ
  hru_pos : 0 < r_u
  hru_le : r_u ≤ r_u0
  hrv_pos : 0 < r_v
  hrv1_pos : 0 < r_v1
  hrv1_le : r_v1 ≤ r_v
  hρinj_pos : 0 < ρ_inj
  hρgood_pos : 0 < ρ_good
  hρgood_le_inj : ρ_good ≤ ρ_inj
  hρstr_pos : 0 < ρ_str
  hρstr_le_rv1 : ρ_str ≤ r_v1 / 4
  hslen_pos : 0 < s_len
  hσ_pos : 0 < σ
  h40σ_str : 40 * σ ≤ ρ_str
  h40σ_rtop : 40 * σ < W.r_top / 16
  h40σ_s : 40 * σ < 1 - |p_q 0 + c|
  h40σ_rh : 40 * σ ≤ r_h
  e_arc : OpenPartialHomeomorph M Euc4
  hearc_symm : ∀ z ∈ Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1),
    e_arc.symm z = W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c z)
  hearc_apply : ∀ z ∈ Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1),
    e_arc (W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c z)) = z
  hρinj_inj : Set.InjOn (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c)
    (Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1))
  u_inv : Euc 2 → Euc 2
  huinv_cd : ContDiffOn ℝ ∞ u_inv (Metric.ball (0 : Euc 2) r_v)
  huinv_right : ∀ v ∈ Metric.ball (0 : Euc 2) r_v,
    WithLp.toLp 2 ![e_arc (f_S (u_inv v)) 1, e_arc (f_S (u_inv v)) 3] = v
  huinv_left : ∀ u ∈ Metric.closedBall u_q r_u,
    WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3] ∈ Metric.ball (0 : Euc 2) r_v →
    u_inv (WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3]) = u
  hrh_maps : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_h, u_inv v ∈ Metric.ball u_q (r_u / 2)
  hdet_ne : ∀ v ∈ Metric.ball (0 : Euc 2) r_v, LinearMap.det (fderiv ℝ u_inv v).toLinearMap ≠ 0
  hdet_const : ∀ v₁ ∈ Metric.ball (0 : Euc 2) r_v, ∀ v₂ ∈ Metric.ball (0 : Euc 2) r_v,
    (0 < LinearMap.det (fderiv ℝ u_inv v₁).toLinearMap ↔
      0 < LinearMap.det (fderiv ℝ u_inv v₂).toLinearMap)
  gt₀ : Euc 2 → ℝ
  gt₂ : Euc 2 → ℝ
  hgt₀_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₀ v = e_arc (f_S (u_inv v)) 0
  hgt₂_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₂ v = e_arc (f_S (u_inv v)) 2 - 1
  hgt₀_zero : gt₀ (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0
  hgt₂_zero : gt₂ (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0
  hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * gt₂ v| ≤ 1 / 2
  hEmodel_maps : ∀ z ∈ Metric.closedBall (0 : Euc4) 40,
    fig15_9Straighten4D gt₀ gt₂ (fig15_9Scale4D σ s_len z) ∈
      Metric.thickening ρ_good ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hEq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len))
    (Metric.ball (0 : Euc4) 40)
  hEq_inj : Set.InjOn
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len))
    (Metric.ball (0 : Euc4) 40)
  hEq_bij : ∀ z ∈ Metric.ball (0 : Euc4) 40,
    let E_q := (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z)
  Φ15 : Euc4 ≃ₜ Euc4
  hΦ15_supp : ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) 36 → Φ15 z = z ∧ Φ15.symm z = z
  hΦ15_sheet : ∀ x₁ x₃ : ℝ,
    Φ15 (WithLp.toLp 2 ![(0 : ℝ), x₁, 1, x₃]) =
      WithLp.toLp 2 ![(0 : ℝ), x₁, 1 - 2 * Real.smoothTransition (1 - (x₁ ^ 2 + x₃ ^ 2)), x₃]
  hΦ15_disj : Disjoint (Φ15 '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) {z : Euc4 | z 1 = 0 ∧ 0 ≤ z 2 ∧ z 3 = 0}
  hΦ15_inter : (Φ15 '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) ∩ {z : Euc4 | z 2 = 0 ∧ z 3 = 0} =
    {WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]}
  Ψ_q : M ≃ₜ M
  hΨq_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q
  hΨq_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm
  hΨq_on : ∀ z ∈ Metric.closedBall (0 : Euc4) 38,
    let E_q := (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)
    Ψ_q (E_q z) = E_q (Φ15 z)
  hΨq_out : ∀ y : M,
    y ∉ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 → Ψ_q y = y ∧ Ψ_q.symm y = y
  hKsupp_cpt : IsCompact
    (((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36)
  hKsupp_U :
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 ⊆ U_nbhd
  hKsupp_disj_avoid : Disjoint
    (((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36) K_avoid
  hKsupp_sub_W :
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D
  hKsupp_no_Wfar : ∀ y ∈ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘
      (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) '' Metric.closedBall (0 : Euc4) 36,
    ∀ p ∈ parabLens2D, W.wCore p = y →
      WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ fig15_9ArcMap4D (p_q 0) (p_q 1) c ''
        Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hKsupp_no_Ffar : ∀ y ∈ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘
      (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) '' Metric.closedBall (0 : Euc4) 36,
    ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Φ_col (parabSheetF q) = y →
      parabSheetF q ∈ fig15_9ArcMap4D (p_q 0) (p_q 1) c ''
        Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hfu_cl_src : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ e_arc.source
  hfu_hits_W_only_uq : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, f_S u = W.wCore p → u = u_q
  hF_eq_Ψ : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 → Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q)
  hF_in_thW : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
    parabSheetF q ∈ Metric.thickening W.r_W parabLens4D
  hEraw_ztop : W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0])) = W.wCore p_q

set_option maxHeartbeats 1200000 in
private theorem exists_fig15_9_model_setup
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) :
    Nonempty (Fig15_9ModelSetup W p_q f_S u_q K_avoid U_nbhd r_u0) := by
  classical
  -- Step 1: Augment `Z_W` with all self-double points of `W.wCore` and pick clean guiding slope `c`!
  let Z_dp : Set (Euc 2) := Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}
  have hZdp_fin : Z_dp.Finite := W.core_finite_dp.image Prod.fst
  let Z_all : Set (Euc 2) := Z_W ∪ Z_dp
  have hZall_fin : Z_all.Finite := hZ_fin.union hZdp_fin
  have hpq_Zall : p_q ∉ Z_all := by
    rintro (h | ⟨⟨a, b⟩, ⟨_, hb, hne, hWeq⟩, rfl⟩)
    · exact hpq_Z h
    · exact hpq_nodp b hb hne.symm hWeq.symm
  obtain ⟨c, hsc_lt1, hβ_lens, hβ_int, hβ_avoid⟩ :=
    exists_clean_guiding_slope_in_parabLens hpq hZall_fin hpq_Zall
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let U_raw : Set Euc4 := T_arc4 ⁻¹' Metric.thickening W.r_W parabLens4D
  have hUraw_open : IsOpen U_raw :=
    Metric.isOpen_thickening.preimage (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).continuous
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  have hKseg_cpt : IsCompact K_seg :=
    isCompact_Icc.image (by
      have h1 : ContDiff ℝ ∞ (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k <;> [exact contDiff_const; exact contDiff_const; exact contDiff_id; exact contDiff_const]
      exact h1.continuous)
  have hT_seg_eq : ∀ τ : ℝ, T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
      WithLp.toLp 2 ![(0 : ℝ), (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 0,
        (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 1, 0] := fun τ => by
    ext k; fin_cases k <;> simp [T_arc4, fig15_9ArcMap4D]
  have hKseg_sub : K_seg ⊆ U_raw := by
    rintro _ ⟨τ, hτ, rfl⟩
    change T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) ∈ Metric.thickening W.r_W parabLens4D
    rw [hT_seg_eq τ]
    refine Metric.self_subset_thickening W.hrW_pos parabLens4D ?_
    exact ⟨by simp, by simp, (hβ_lens τ hτ).1, (hβ_lens τ hτ).2.1, (hβ_lens τ hτ).2.2⟩
  have hEraw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw U_raw :=
    W.contMDiffOn_Ψ.comp (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).contMDiff.contMDiffOn fun _ hz => hz
  have hEraw_bij : ∀ z ∈ U_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (W.Ψ_W (T_arc4 z))) (W.Ψ_W (T_arc4 z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (W.contMDiffOn_Ψ.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ T_arc4 z := (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z =
        (fderiv ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z)).comp (fderiv ℝ T_arc4 z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact (W.bij_fderiv_Ψ (T_arc4 z) hz).comp (fig15_9ArcMap4D_bijective_fderiv hL_pos c z)
  have hEraw_inj_seg : Set.InjOn E_raw K_seg := by
    rintro _ ⟨τ₁, hτ₁, rfl⟩ _ ⟨τ₂, hτ₂, rfl⟩ hEq12
    have hW12 : W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁])) =
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂])) := by
      simpa [E_raw, FramedWhitneyDiscOnCollar4D.wCore, hT_seg_eq] using hEq12
    have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁]) =
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
      by_contra hne
      exact hβ_avoid τ₁ hτ₁ (Or.inr ⟨(_, _), ⟨hβ_lens τ₁ hτ₁, hβ_lens τ₂ hτ₂, hne, hW12⟩, rfl⟩)
    have h1 := congrArg (parabGuidingArcDiffeoInv (p_q 0) (p_q 1) c) hp_eq
    rw [parabGuidingArcDiffeo_left_inv hL_pos c, parabGuidingArcDiffeo_left_inv hL_pos c] at h1
    have hτ_eq : τ₁ = τ₂ := congrArg (fun v : Euc 2 => v 1) h1
    rw [hτ_eq]
  -- Step 2: Build maximal-atlas chart `e_arc` on `E_raw '' thickening ρ_inj K_seg`!
  obtain ⟨ρ_inj, hρinj_pos, hρinj_sub, hρinj_inj⟩ :=
    exists_thickening_injOn_of_compact_injOn_immersion hUraw_open hKseg_cpt hKseg_sub hEraw_sm hEraw_bij hEraw_inj_seg
  obtain ⟨e_arc, hearc_max, hearc_src, hearc_tgt, hearc_symm, hearc_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening
      (hEraw_sm.mono hρinj_sub) hρinj_inj (fun z hz => hEraw_bij z (hρinj_sub hz))
  -- Step 3: Pull `f_S` into `e_arc` near `u_q` and extract local `(1, 3)` graph `u_inv`!
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  have hztop_seg : z_top ∈ K_seg := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hztop_th : z_top ∈ Metric.thickening ρ_inj K_seg := Metric.self_subset_thickening hρinj_pos K_seg hztop_seg
  have hEraw_ztop : E_raw z_top = W.wCore p_q := by
    change W.Ψ_W (T_arc4 z_top) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p_q 0, p_q 1, 0])
    rw [hT_seg_eq 1]; congr 1; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
  have hfuq_src : f_S u_q ∈ e_arc.source := by
    rw [hearc_src, ← hEq, ← hEraw_ztop]; exact ⟨z_top, hztop_th, rfl⟩
  let S_loc : Euc 2 → Euc4 := e_arc ∘ f_S
  let U_S : Set (Euc 2) := f_S ⁻¹' e_arc.source
  have hUS_open : IsOpen U_S := e_arc.open_source.preimage hfS_sm.continuous
  have huq_US : u_q ∈ U_S := hfuq_src
  have hSloc_cd_on : ContDiffOn ℝ ∞ S_loc U_S := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_of_mem_maximalAtlas hearc_max).comp hfS_sm.contMDiffOn fun _ hu => hu
  have hSloc_cd : ContDiffAt ℝ ∞ S_loc u_q := hSloc_cd_on.contDiffAt (hUS_open.mem_nhds huq_US)
  have hSloc_uq : S_loc u_q = z_top := by
    change e_arc (f_S u_q) = z_top; rw [← hEq, ← hEraw_ztop]; exact hearc_apply z_top hztop_th
  let T_2d : Euc 2 → Euc 2 := parabGuidingArcDiffeo (p_q 0) (p_q 1) c
  have hT2d_01 : T_2d (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by ext k; fin_cases k <;> simp [T_2d, parabGuidingArcDiffeo]
  have hW_sm_pq : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p_q := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening W.hrW_pos parabLens4D
        ⟨by simp, by simp, hpq.1.le, hpq.2.1.le, hpq.2.2.le⟩))).comp p_q h1.contMDiffAt
  have htr_arc := transverse_in_chart_of_IsManifoldTransverseAt hW_sm_pq hfS_sm.contMDiffAt hEq htr
    hearc_max (hEq ▸ hfuq_src) hT2d_01 (parabGuidingArcDiffeo_contDiff (p_q 0) (p_q 1) c).contDiffAt
    (parabGuidingArcDiffeo_bijective_fderiv hL_pos c (WithLp.toLp 2 ![(0 : ℝ), 1]))
  have hW_arc_ev : (e_arc ∘ W.wCore ∘ T_2d) =ᶠ[𝓝 (WithLp.toLp 2 ![(0 : ℝ), 1])]
      (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
    have hcont : Continuous (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
      have hcd : ContDiff ℝ ∞ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact hcd.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by simpa [z_top] using Metric.isOpen_thickening.mem_nhds hztop_th)] with w hw
    have hEq_w : W.wCore (T_2d w) = E_raw (WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
      change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), (T_2d w) 0, (T_2d w) 1, 0]) =
        W.Ψ_W (T_arc4 (WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]))
      rfl
    change e_arc (W.wCore (T_2d w)) = WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]
    rw [hEq_w, hearc_apply _ hw]
  rw [hW_arc_ev.fderiv_eq] at htr_arc
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  have hπ₁₃_cd_on : ContDiffOn ℝ ∞ π₁₃ U_S := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k; exact h1; exact h3)
  have hπ₁₃_zero : π₁₃ u_q = 0 := by ext i; fin_cases i <;> simp [π₁₃, hSloc_uq, z_top]
  have hπ₁₃_bij : Function.Bijective (fderiv ℝ π₁₃ u_q) :=
    bijective_proj13_of_transverse_02 (hSloc_cd.differentiableAt (by simp)) htr_arc
  obtain ⟨r_u1, r_v, u_inv, hru1_pos, hru1_le, hrv_pos, huinv_cd, huinv_0, huinv_maps, huinv_right,
    huinv_left, hπ13_inj, hdet_ne, hdet_const⟩ :=
    exists_local_inverse_2d_with_const_det_sign hru0 hUS_open huq_US hπ₁₃_cd_on hπ₁₃_zero hπ₁₃_bij
  -- Shrink `r_u` so `f_S '' closedBall u_q r_u ⊆ e_arc.source` and meets `W.wCore '' parabLens2D` ONLY at `u_q`!
  let K_Wfar : Set (Euc 2) := parabLens2D ∩ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ⁻¹'
    (T_arc4 '' Metric.thickening ρ_inj K_seg)ᶜ
  have hT_th_open : IsOpen (T_arc4 '' Metric.thickening ρ_inj K_seg) := by
    have hEq_im : T_arc4 '' Metric.thickening ρ_inj K_seg = T_arc4Inv ⁻¹' Metric.thickening ρ_inj K_seg := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [T_arc4, T_arc4Inv, fig15_9ArcMap4D_left_inv hL_pos c] using hz
      · intro hx; exact ⟨T_arc4Inv x, hx, fig15_9ArcMap4D_right_inv hL_pos c x⟩
    rw [hEq_im]; exact Metric.isOpen_thickening.preimage (fig15_9ArcMap4DInv_contDiff (p_q 0) (p_q 1) c).continuous
  have hKWfar_cpt : IsCompact K_Wfar := isCompact_parabLens2D.of_isClosed_subset
    (isCompact_parabLens2D.isClosed.inter (hT_th_open.isClosed_compl.preimage (by
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact h1.continuous))) Set.inter_subset_left
  have hWcore_cont : ContinuousOn W.wCore parabLens2D :=
    W.contMDiffOn_Ψ.continuousOn.comp (by
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact h1.continuous.continuousOn) fun p hp =>
        Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩
  have hKWfar_img_cl : IsClosed (W.wCore '' K_Wfar) :=
    (hKWfar_cpt.image_of_continuousOn (hWcore_cont.mono Set.inter_subset_left)).isClosed
  have hfuq_not_far : f_S u_q ∉ W.wCore '' K_Wfar := by
    rintro ⟨p, ⟨hpL, hpFar⟩, hWeq⟩
    have hpeq : p = p_q := by
      by_contra hne; exact hpq_nodp p hpL hne (hWeq.trans hEq.symm)
    subst hpeq
    apply hpFar
    refine ⟨z_top, hztop_th, ?_⟩
    rw [hT_seg_eq 1]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
  obtain ⟨r_u2, hru2_pos, hru2_sub⟩ := Metric.mem_nhds_iff.mp
    (hfS_sm.continuous.continuousAt.preimage_mem_nhds
      ((e_arc.open_source.inter hKWfar_img_cl.isOpen_compl).mem_nhds ⟨hfuq_src, hfuq_not_far⟩))
  let r_u : ℝ := min r_u1 (r_u2 / 2)
  have hru_pos : 0 < r_u := lt_min hru1_pos (half_pos hru2_pos)
  have hru_le1 : r_u ≤ r_u1 := min_le_left _ _
  have hru_le : r_u ≤ r_u0 := hru_le1.trans hru1_le
  have hfu_cl_good : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ e_arc.source ∧ f_S u ∉ W.wCore '' K_Wfar := fun u hu =>
    hru2_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru2_pos))))
  have hfu_hits_W_only_uq : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, f_S u = W.wCore p → u = u_q := by
    intro u hu p hpL hWeq
    have hp_in : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj K_seg := by
      by_contra hnot; exact (hfu_cl_good u hu).2 ⟨p, ⟨hpL, hnot⟩, hWeq.symm⟩
    rcases hp_in with ⟨z, hz_th, hz_eq⟩
    have hz1 : z 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hz3 : z 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hS_eq : S_loc u = z := by
      change e_arc (f_S u) = z; rw [hWeq]
      have hWp : W.wCore p = E_raw z := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 z); rw [hz_eq]
      rw [hWp, hearc_apply z hz_th]
    have hπ_eq : π₁₃ u = π₁₃ u_q := by
      rw [hπ₁₃_zero]; ext i; fin_cases i <;> simp [π₁₃, hS_eq, hz1, hz3]
    exact hπ13_inj (Metric.closedBall_subset_closedBall hru_le1 hu) (Metric.mem_closedBall_self hru1_pos.le) hπ_eq
  -- Step 4: Build straightening diffeo `H_str` (`fig15_9Straighten4D gt₀ gt₂`)!
  let g₀_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 0
  let g₂_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 2 - 1
  have hSloc_cd_ball : ∃ r_v1 > 0, r_v1 ≤ r_v ∧
      ContDiffOn ℝ ∞ g₀_loc (Metric.ball (0 : Euc 2) r_v1) ∧
      ContDiffOn ℝ ∞ g₂_loc (Metric.ball (0 : Euc 2) r_v1) := by
    have huinv_cont0 : ContinuousAt u_inv 0 :=
      huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      (huinv_cont0.preimage_mem_nhds (by rw [huinv_0]; exact hUS_open.mem_nhds huq_US))
    let r_v1 : ℝ := min r_v r1
    have hrv1_pos : 0 < r_v1 := lt_min hrv_pos hr1_pos
    have hcomp_S : ContDiffOn ℝ ∞ (S_loc ∘ u_inv) (Metric.ball (0 : Euc 2) r_v1) :=
      hSloc_cd_on.comp (huinv_cd.mono (Metric.ball_subset_ball (min_le_left _ _)))
        fun v hv => hr1_sub (Metric.ball_subset_ball (min_le_right _ _) hv)
    exact ⟨r_v1, hrv1_pos, min_le_left _ _,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hcomp_S,
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hcomp_S).sub contDiffOn_const⟩
  obtain ⟨r_v1, hrv1_pos, hrv1_le, hg0_cd, hg2_cd⟩ := hSloc_cd_ball
  have hg0_zero : g₀_loc 0 = 0 := by simp [g₀_loc, huinv_0, hSloc_uq, z_top]
  have hg2_zero : g₂_loc 0 = 0 := by simp [g₂_loc, huinv_0, hSloc_uq, z_top]
  obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := exists_bound_deriv_smoothTransition
  -- Choose `ρ_good ≤ ρ_inj` so `E_raw '' thickening ρ_good K_seg` is inside `U_nbhd`, avoids `K_avoid`,
  -- avoids `W.wCore '' K_Wfar`, and avoids `(Φ_col ∘ parabSheetF) '' K_Ffar`!
  let K_Ffar : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8 ∧
    parabSheetF q ∉ T_arc4 '' Metric.thickening ρ_inj K_seg}
  have hKFfar_cpt : IsCompact K_Ffar := by
    let B_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8}
    have hBF_cpt : IsCompact B_F := (isCompact_closedBall (0 : Euc 2) (2 + W.r_top)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
      (fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : q 0 ^ 2 ≤ (1 + W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), W.hrtop_pos]) hq.1
        have h1 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq.2
        nlinarith [norm_nonneg q, W.hrtop_pos])
    refine hBF_cpt.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
          (hT_th_open.isClosed_compl.preimage parabSheetF_contDiff.continuous)))
      (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hF_in_th : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_top parabLensBdry4D := fun q hq0 hq1 => by
    let s_cl : ℝ := max (-1) (min 1 (q 0))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hscl_diff : |q 0 - s_cl| ≤ W.r_top / 8 := by
      rcases abs_le.mp hq0 with ⟨hlo, hhi⟩
      by_cases h1 : q 0 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ q 0
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith [W.hrtop_pos]
    have hbdry_mem : WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0] ∈ parabLensBdry4D :=
      ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0], hbdry_mem, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
        (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum_le : |q 0 + s_cl| ≤ 3 := by
      have : W.r_top < 1 := by linarith [W.hrtop_lt, W.hlam_lt]
      exact (abs_add_le (q 0) s_cl).trans (by linarith [hq0, hscl_abs])
    have hsq_diff : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (W.r_top / 8) := by
      rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
      exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
    have h1 : (q 0 - s_cl) ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 - s_cl), W.hrtop_pos]) hscl_diff
    have h2 : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (W.r_top / 8)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), W.hrtop_pos]) hsq_diff
    have h3 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq1
    nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), W.hrtop_pos]
  have hbdry_sub_lens : parabLensBdry4D ⊆ parabLens4D := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1,
      hx.2.2.2.elim (fun h => h.symm.le) (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]),
      hx.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]) (fun h => h.le)⟩
  have hF_in_thW : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_W parabLens4D := fun q hq0 hq1 =>
    Metric.thickening_mono W.hrtop_le _ (Metric.thickening_subset_of_subset W.r_top hbdry_sub_lens
      (hF_in_th q hq0 hq1))
  have hF_eq_Ψ : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q) := fun q hq0 hq1 => by
    rw [W.eq_topTwist_near_bdry _ (hF_in_th q hq0 hq1)]
    congr 1
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF W.m (q 0) (q 1)).symm
  have hKFfar_img_cl : IsClosed ((Φ_col ∘ parabSheetF) '' K_Ffar) := by
    have hcont : ContinuousOn (Φ_col ∘ parabSheetF) K_Ffar := by
      have hEq_on : Set.EqOn (Φ_col ∘ parabSheetF) (W.Ψ_W ∘ parabSheetF) K_Ffar := fun q hq => hF_eq_Ψ q hq.1 hq.2.1
      exact (W.contMDiffOn_Ψ.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn
        fun q hq => hF_in_thW q (by exact hq.1) (by exact hq.2.1)).congr hEq_on
    exact (hKFfar_cpt.image_of_continuousOn hcont).isClosed
  let U_goodM : Set M := U_nbhd ∩ K_avoidᶜ ∩ (W.wCore '' K_Wfar)ᶜ ∩ ((Φ_col ∘ parabSheetF) '' K_Ffar)ᶜ
  have hUgoodM_open : IsOpen U_goodM :=
    ((hU_open.inter hK_cl.isOpen_compl).inter hKWfar_img_cl.isOpen_compl).inter hKFfar_img_cl.isOpen_compl
  have hKseg_in_UgoodM : K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨hKseg_sub ⟨τ, hτ, rfl⟩, ?_⟩
    have hE_eq : E_raw (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) := by
      change W.Ψ_W (T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0])) = _
      rw [hT_seg_eq τ]; rfl
    rw [Set.mem_preimage, hE_eq]
    have hnotZ : parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ Z_W :=
      fun h => hβ_avoid τ hτ (Or.inl h)
    refine ⟨⟨⟨hU_cov_W _ (hβ_lens τ hτ) hnotZ, fun hK => hnotZ (hK_disj_W _ (hβ_lens τ hτ) hK)⟩, ?_⟩, ?_⟩
    · rintro ⟨p, ⟨hpL, hpFar⟩, hWeq⟩
      have hp_eq : p = parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) := by
        by_contra hne
        exact hβ_avoid τ hτ (Or.inr ⟨(_, p), ⟨hβ_lens τ hτ, hpL, Ne.symm hne, hWeq.symm⟩, rfl⟩)
      apply hpFar
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0], Metric.self_subset_thickening hρinj_pos K_seg ⟨τ, hτ, rfl⟩, ?_⟩
      rw [hT_seg_eq τ, ← hp_eq]
    · rintro ⟨q, ⟨hq0, hq1, hqFar⟩, hFeq⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · have hW0 : W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) =
            Φ_col (parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)])) := by
          have h0_eq : WithLp.toLp 2 ![(0 : ℝ),
              (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 0,
              (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 1, 0] =
              parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) := by
            ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
          change W.Ψ_W _ = _; rw [h0_eq]
          exact (hF_eq_Ψ (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) (by simpa using hsc_lt1.le.trans (by linarith [W.hrtop_pos]))
            (by simpa using div_nonneg W.hrtop_pos.le (by norm_num : (0 : ℝ) ≤ 8))).symm
        have hth1 : parabSheetF q ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.thickening_mono (W.hrtop_le.trans (W.hrW_lt.le.trans (by linarith))) _ (hF_in_th q hq0 hq1)
        have hth2 : parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, by simpa [parabSheetF] using hsc_lt1.le, Or.inl (by simp [parabSheetF])⟩
        have hpeq : parabSheetF q = parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) :=
          hΦ_inj hth1 hth2 (hFeq.trans hW0)
        apply hqFar
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0], Metric.self_subset_thickening hρinj_pos K_seg ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
        rw [hT_seg_eq 0, hpeq]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
      · exact hnotZ (hF_disj_W _ (hβ_int τ ⟨hτ_pos, hτ.2⟩) q hq0 hq1 hFeq.symm)
  obtain ⟨ρ_good0, hρg0_pos, hρg0_sub⟩ := hKseg_cpt.exists_thickening_subset_open
    (hEraw_sm.continuousOn.isOpen_inter_preimage hUraw_open hUgoodM_open) hKseg_in_UgoodM
  let ρ_good : ℝ := min ρ_inj ρ_good0
  have hρgood_pos : 0 < ρ_good := lt_min hρinj_pos hρg0_pos
  have hρgood_le_inj : ρ_good ≤ ρ_inj := min_le_left _ _
  have hρgood_sub_good : Metric.thickening ρ_good K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM :=
    (Metric.thickening_mono (min_le_right _ _) K_seg).trans hρg0_sub
  -- Choose `ρ_str > 0` so `g₀_loc, g₂_loc` are tiny on `closedBall 0 (2 * ρ_str)`!
  have hg02_small : ∀ᶠ v in 𝓝 (0 : Euc 2), |g₀_loc v| < ρ_good / 8 ∧ |g₂_loc v| < min (ρ_good / 8) (1 / (8 * M_tr)) := by
    have hc0 : ContinuousAt g₀_loc 0 := hg0_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    have hc2 : ContinuousAt g₂_loc 0 := hg2_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    have h1 := (Metric.tendsto_nhds.mp hc0.tendsto) (ρ_good / 8) (by positivity)
    have h2 := (Metric.tendsto_nhds.mp hc2.tendsto) (min (ρ_good / 8) (1 / (8 * M_tr))) (lt_min (by positivity) (by positivity))
    filter_upwards [h1, h2] with v hv1 hv2
    simpa [Real.dist_eq, hg0_zero, hg2_zero] using And.intro hv1 hv2
  obtain ⟨ρ_str0, hρstr0_pos, hρstr0_prop⟩ := Metric.mem_nhds_iff.mp hg02_small
  let ρ_str : ℝ := min (r_v1 / 4) (ρ_str0 / 4)
  have hρstr_pos : 0 < ρ_str := lt_min (by positivity) (by positivity)
  have hclamp_in_ball : ∀ v : Euc 2, smoothClamp2DR ρ_str v ∈ Metric.ball (0 : Euc 2) (min r_v1 ρ_str0) := fun v => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := smoothClamp2DR_norm_lt hρstr_pos v
    have h2 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
    have h3 : ρ_str ≤ ρ_str0 / 4 := min_le_right _ _
    exact lt_min (by linarith) (by linarith)
  let gt₀ : Euc 2 → ℝ := fun v => g₀_loc (smoothClamp2DR ρ_str v)
  let gt₂ : Euc 2 → ℝ := fun v => g₂_loc (smoothClamp2DR ρ_str v)
  have hgt₀_cd : ContDiff ℝ ∞ gt₀ :=
    hg0_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt₂_cd : ContDiff ℝ ∞ gt₂ :=
    hg2_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt_bd : ∀ v : Euc 2, |gt₀ v| < ρ_good / 8 ∧ |gt₂ v| < min (ρ_good / 8) (1 / (8 * M_tr)) := fun v =>
    hρstr0_prop (Metric.ball_subset_ball (min_le_right _ _) (hclamp_in_ball v))
  have hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * gt₂ v| ≤ 1 / 2 := fun t v => by
    rw [abs_mul, fig15_9CutZ2_deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |deriv Real.smoothTransition (4 * t - 2)| ≤ M_tr := hMtr_bd _
    have h2 : |gt₂ v| ≤ 1 / (8 * M_tr) := (hgt_bd v).2.le.trans (min_le_right _ _)
    calc 4 * |deriv Real.smoothTransition (4 * t - 2)| * |gt₂ v|
        ≤ 4 * M_tr * (1 / (8 * M_tr)) := by gcongr
      _ = 1 / 2 := by field_simp [hMtr_pos.ne']; ring
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D gt₀ gt₂
  obtain ⟨hHstr_inj, hHstr_bij⟩ := fig15_9Straighten4D_injective_and_bijective_fderiv hgt₀_cd hgt₂_cd hderiv_small
  -- Step 5: Pick `s_len, σ > 0` so `E_q := E_raw ∘ H_str ∘ fig15_9Scale4D σ s_len` embeds `ball 0 40` into `E_raw '' thickening ρ_good K_seg`!
  let s_len : ℝ := min (ρ_good / 8) (1 / 8)
  have hslen_pos : 0 < s_len := lt_min (by positivity) (by norm_num)
  have huinv_half : ∃ r_h > 0, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_h, u_inv v ∈ Metric.ball u_q (r_u / 2) := by
    have hc : ContinuousAt u_inv 0 := huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨rh, hrh_pos, hrh_sub⟩ := Metric.mem_nhds_iff.mp
      (hc.preimage_mem_nhds (by rw [huinv_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hru_pos))))
    exact ⟨rh / 2, half_pos hrh_pos, fun v hv => hrh_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hrh_pos)))⟩
  obtain ⟨r_h, hrh_pos, hrh_maps⟩ := huinv_half
  let σ : ℝ := min (ρ_str / 64) (min (ρ_good / 512) (min (W.r_top / 1024) (min ((1 - |p_q 0 + c|) / 128) (r_h / 64))))
  have hσ_pos : 0 < σ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith [W.hrtop_pos])
      (lt_min (by linarith [hsc_lt1]) (by positivity))))
  have h40σ_str : 40 * σ ≤ ρ_str := by have : σ ≤ ρ_str / 64 := min_le_left _ _; linarith
  have h40σ_good : 40 * σ < ρ_good / 8 := by
    have : σ ≤ ρ_good / 512 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h40σ_rtop : 40 * σ < W.r_top / 16 := by
    have : σ ≤ W.r_top / 1024 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [W.hrtop_pos]
  have h40σ_s : 40 * σ < 1 - |p_q 0 + c| := by
    have : σ ≤ (1 - |p_q 0 + c|) / 128 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [hsc_lt1]
  have h40σ_rh : 40 * σ ≤ r_h := by
    have : σ ≤ r_h / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D σ s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  obtain ⟨hMsc_inj, hMsc_bij⟩ := fig15_9Scale4D_injective_and_bijective_fderiv hσ_pos hslen_pos
  have hEmodel_cd : ContDiff ℝ ∞ E_model :=
    (fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).comp (fig15_9Scale4D_contDiff hslen_pos)
  have hEmodel_inj : Function.Injective E_model := hHstr_inj.comp hMsc_inj
  have hEmodel_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ E_model z) := fun z => by
    have hcomp := (((fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).differentiable (by simp) (M_scale z)).hasFDerivAt.comp z
      ((fig15_9Scale4D_contDiff (σ := σ) hslen_pos).differentiable (by simp) z).hasFDerivAt).fderiv
    dsimp only [E_model, H_str, M_scale]
    rw [hcomp]; exact (hHstr_bij _).comp (hMsc_bij z)
  have hEmodel_maps : ∀ z ∈ Metric.closedBall (0 : Euc4) 40, E_model z ∈ Metric.thickening ρ_good K_seg := fun z hz => by
    have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz
    have hcoord : ∀ k : Fin 4, |z k| ≤ 40 := fun k => by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z k).trans hzn
    let t_str := fig15_9Stretch s_len (z 2)
    have ht_bds := fig15_9Stretch_bounds hslen_pos (z 2)
    let τ_cl : ℝ := max 0 (min 1 t_str)
    have hτ_Icc : τ_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have ht_diff : |t_str - τ_cl| ≤ s_len / 2 := by
      by_cases h0 : t_str ≤ 0
      · have : τ_cl = 0 := by dsimp [τ_cl]; rw [min_eq_right (by linarith), max_eq_left h0]
        rw [this, sub_zero, abs_of_nonpos h0]; linarith [ht_bds.1]
      · by_cases h1 : 1 ≤ t_str
        · have : τ_cl = 1 := by dsimp [τ_cl]; rw [min_eq_left h1, max_eq_right zero_le_one]
          rw [this, abs_of_nonneg (by linarith)]; linarith [ht_bds.2]
        · push Not at h0 h1
          have : τ_cl = t_str := by dsimp [τ_cl]; rw [min_eq_right h1.le, max_eq_right h0.le]
          rw [this, sub_self, abs_zero]; linarith [hslen_pos]
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0], ⟨τ_cl, hτ_Icc, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    let v13 : Euc 2 := WithLp.toLp 2 ![σ * z 1, σ * z 3]
    have hcut_bds : |fig15_9CutZ2 t_str| ≤ 1 := by
      dsimp only [fig15_9CutZ2]
      exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (4 * t_str - 2)], Real.smoothTransition.le_one _⟩
    have hc0 : |(E_model z) 0| < ρ_good / 4 := by
      change |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13| < ρ_good / 4
      calc |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13|
          ≤ |σ * z 0| + |fig15_9CutZ2 t_str * gt₀ v13| := abs_add_le _ _
        _ = σ * |z 0| + |fig15_9CutZ2 t_str| * |gt₀ v13| := by rw [abs_mul, abs_of_pos hσ_pos, abs_mul]
        _ ≤ σ * 40 + 1 * |gt₀ v13| := by gcongr; exact hcoord 0
        _ < ρ_good / 8 + ρ_good / 8 := by linarith [(hgt_bd v13).1, h40σ_good]
        _ = ρ_good / 4 := by ring
    have hc1 : |(E_model z) 1| < ρ_good / 4 := by
      change |σ * z 1| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 1| ≤ σ * 40 := by gcongr; exact hcoord 1
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc2 : |(E_model z) 2 - τ_cl| < ρ_good / 4 := by
      change |t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl| < ρ_good / 4
      have hre : t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl = (t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13 := by ring
      rw [hre]
      calc |(t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13|
          ≤ |t_str - τ_cl| + |fig15_9CutZ2 t_str| * |gt₂ v13| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ s_len / 2 + 1 * |gt₂ v13| := by gcongr
        _ < ρ_good / 16 + ρ_good / 8 := by
            have hs1 : s_len ≤ ρ_good / 8 := min_le_left _ _
            have hg2 : |gt₂ v13| < ρ_good / 8 := lt_of_lt_of_le (hgt_bd v13).2 (min_le_left _ _)
            linarith
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc3 : |(E_model z) 3| < ρ_good / 4 := by
      change |σ * z 3| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 3| ≤ σ * 40 := by gcongr; exact hcoord 3
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hsq : ‖E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]‖ ^ 2 =
        (E_model z) 0 ^ 2 + (E_model z) 1 ^ 2 + ((E_model z) 2 - τ_cl) ^ 2 + (E_model z) 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0sq : (E_model z) 0 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 0), hc0]
    have h1sq : (E_model z) 1 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 1), hc1]
    have h2sq : ((E_model z) 2 - τ_cl) ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 2 - τ_cl), hc2]
    have h3sq : (E_model z) 3 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 3), hc3]
    nlinarith only [norm_nonneg (E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]), hρgood_pos, hsq, h0sq, h1sq, h2sq, h3sq]
  -- Step 6: Lift `fig15_9_diffeo_4d` along `E_q` on `ball 0 40` via `lift_diffeo_along_embedding_4d`!
  have hEq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_q (Metric.ball (0 : Euc4) 40) :=
    (hEraw_sm.mono hρinj_sub).comp hEmodel_cd.contMDiff.contMDiffOn fun z hz =>
      Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz))
  have hEq_inj : Set.InjOn E_q (Metric.ball (0 : Euc4) 40) := fun z₁ hz₁ z₂ hz₂ hEq12 =>
    hEmodel_inj (hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₁ (Metric.ball_subset_closedBall hz₁)))
      (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₂ (Metric.ball_subset_closedBall hz₂))) hEq12)
  have hEq_bij : ∀ z ∈ Metric.ball (0 : Euc4) 40, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z) := fun z hz => by
    have hz_raw : E_model z ∈ U_raw := hρinj_sub (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz)))
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E_raw (E_model z))) (E_raw (E_model z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hEraw_sm.contMDiffAt (hUraw_open.mem_nhds hz_raw)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ E_model z := hEmodel_cd.differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z =
        (fderiv ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z)).comp (fderiv ℝ E_model z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact (hEraw_bij (E_model z) hz_raw).comp (hEmodel_bij z)
  obtain ⟨Φ15, hΦ15_eq, hΦ15_cd, hΦ15_symm_cd, hΦ15_supp, hΦ15_sheet, hΦ15_disj, hΦ15_inter⟩ := fig15_9_diffeo_4d
  obtain ⟨Ψ_q, hΨq_sm, hΨq_symm_sm, hΨq_on, hΨq_out⟩ := lift_diffeo_along_embedding_4d
    Metric.isOpen_ball (by norm_num : (0 : ℝ) < 36) (by norm_num : (36 : ℝ) < 38)
    (Metric.closedBall_subset_ball (by norm_num)) hEq_sm hEq_inj hEq_bij Φ15 hΦ15_cd hΦ15_symm_cd
    (fun z hz => (hΦ15_supp z hz).1)
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall (0 : Euc4) 36).image_of_continuousOn
      (hEq_sm.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  have hKsupp_sub_good : K_supp ⊆ U_goodM := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).2
  have hKsupp_sub_W : K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T_arc4 (E_model z), (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).1, rfl⟩
  have hcl0 : smoothClamp2DR ρ_str 0 = 0 := smoothClamp2DR_eq_self hρstr_pos (by rw [norm_zero]; exact hρstr_pos.le)
  have h0_eq : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : Euc 2) := by ext i; fin_cases i <;> rfl
  exact ⟨{
    c := c
    hsc_lt1 := hsc_lt1
    r_u := r_u
    r_v := r_v
    r_v1 := r_v1
    ρ_inj := ρ_inj
    ρ_good := ρ_good
    ρ_str := ρ_str
    s_len := s_len
    σ := σ
    r_h := r_h
    hru_pos := hru_pos
    hru_le := hru_le
    hrv_pos := hrv_pos
    hrv1_pos := hrv1_pos
    hrv1_le := hrv1_le
    hρinj_pos := hρinj_pos
    hρgood_pos := hρgood_pos
    hρgood_le_inj := hρgood_le_inj
    hρstr_pos := hρstr_pos
    hρstr_le_rv1 := min_le_left _ _
    hslen_pos := hslen_pos
    hσ_pos := hσ_pos
    h40σ_str := h40σ_str
    h40σ_rtop := h40σ_rtop
    h40σ_s := h40σ_s
    h40σ_rh := h40σ_rh
    e_arc := e_arc
    hearc_symm := hearc_symm
    hearc_apply := hearc_apply
    hρinj_inj := hρinj_inj
    u_inv := u_inv
    huinv_cd := huinv_cd
    huinv_right := huinv_right
    huinv_left := fun u hu hv => huinv_left u (Metric.closedBall_subset_closedBall hru_le1 hu) hv
    hrh_maps := hrh_maps
    hdet_ne := hdet_ne
    hdet_const := hdet_const
    gt₀ := gt₀
    gt₂ := gt₂
    hgt₀_eq := fun v hv => by dsimp only [gt₀, g₀_loc, S_loc]; rw [smoothClamp2DR_eq_self hρstr_pos hv]; rfl
    hgt₂_eq := fun v hv => by dsimp only [gt₂, g₂_loc, S_loc]; rw [smoothClamp2DR_eq_self hρstr_pos hv]; rfl
    hgt₀_zero := by dsimp only [gt₀]; rw [h0_eq, hcl0, hg0_zero]
    hgt₂_zero := by dsimp only [gt₂]; rw [h0_eq, hcl0, hg2_zero]
    hderiv_small := hderiv_small
    hEmodel_maps := hEmodel_maps
    hEq_sm := hEq_sm
    hEq_inj := hEq_inj
    hEq_bij := hEq_bij
    Φ15 := Φ15
    hΦ15_supp := hΦ15_supp
    hΦ15_sheet := hΦ15_sheet
    hΦ15_disj := hΦ15_disj
    hΦ15_inter := hΦ15_inter
    Ψ_q := Ψ_q
    hΨq_sm := hΨq_sm
    hΨq_symm_sm := hΨq_symm_sm
    hΨq_on := hΨq_on
    hΨq_out := hΨq_out
    hKsupp_cpt := hKsupp_cpt
    hKsupp_U := fun y hy => (hKsupp_sub_good hy).1.1.1
    hKsupp_disj_avoid := Set.disjoint_left.mpr fun y hy => (hKsupp_sub_good hy).1.1.2
    hKsupp_sub_W := hKsupp_sub_W
    hKsupp_no_Wfar := fun y hy p hpL hWeq => by
      by_contra hnot; exact (hKsupp_sub_good hy).1.2 ⟨p, ⟨hpL, hnot⟩, hWeq⟩
    hKsupp_no_Ffar := fun y hy q hq0 hq1 hFeq => by
      by_contra hnot; exact (hKsupp_sub_good hy).2 ⟨q, ⟨hq0, hq1, hnot⟩, hFeq⟩
    hfu_cl_src := fun u hu => (hfu_cl_good u hu).1
    hfu_hits_W_only_uq := hfu_hits_W_only_uq
    hF_eq_Ψ := hF_eq_Ψ
    hF_in_thW := hF_in_thW
    hEraw_ztop := hEraw_ztop }⟩

set_option maxHeartbeats 1200000 in
/-- **BKKPR Fig. 15.9 Push-Off Global Diffeomorphism on a Framed Whitney Disc (`exists_fig15_9_diffeo_on_whitney_4d`)**:
Given an interior transverse intersection `W.wCore p_q = f_S u_q` (`p_q ∈ parabLensInt2D`, avoiding
`W`'s self-double points and a finite bad set `Z_W`), constructs a compactly supported global `C^∞`
diffeomorphism `Ψ_q : M ≃ₜ M` (supported inside a tiny tube `K_supp ⊆ U_nbhd ∩ W.Ψ_W '' thickening W.r_W parabLens4D`
disjoint from `K_avoid`) that pushes `f_S '' closedBall u_q r_u` **COMPLETELY OFF** `W.wCore '' parabLens2D`,
leaves `f_S` fixed on the boundary annulus `r_u / 2 ≤ ‖u - u_q‖ ≤ r_u`, and creates **EXACTLY TWO**
opposite-sign transverse intersections with the bottom sheet `Φ_col ∘ parabSheetF`! -/
theorem exists_fig15_9_diffeo_on_whitney_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) :
    ∃ (r_u : ℝ) (Ψ_q : M ≃ₜ M) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧ |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (f_S u_neg) = Φ_col (parabSheetF q_neg) ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  classical
  obtain ⟨⟨c, hsc_lt1, r_u, r_v, r_v1, ρ_inj, ρ_good, ρ_str, s_len, σ, r_h,
    hru_pos, hru_le, hrv_pos, hrv1_pos, hrv1_le, hρinj_pos, hρgood_pos, hρgood_le_inj,
    hρstr_pos, hρstr_le_rv1, hslen_pos, hσ_pos, h40σ_str, h40σ_rtop, h40σ_s, h40σ_rh,
    e_arc, hearc_symm, hearc_apply, hρinj_inj,
    u_inv, huinv_cd, huinv_right, huinv_left, hrh_maps, hdet_ne, hdet_const,
    gt₀, gt₂, hgt₀_eq, hgt₂_eq, hgt₀_zero, hgt₂_zero, hderiv_small,
    hEmodel_maps, hEq_sm, hEq_inj, hEq_bij,
    Φ15, hΦ15_supp, hΦ15_sheet, hΦ15_disj, hΦ15_inter,
    Ψ_q, hΨq_sm, hΨq_symm_sm, hΨq_on, hΨq_out,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_sub_W, hKsupp_no_Wfar, hKsupp_no_Ffar,
    hfu_cl_src, hfu_hits_W_only_uq, hF_eq_Ψ, hF_in_thW, hEraw_ztop⟩⟩ :=
    exists_fig15_9_model_setup W hρc0 hρc1 hΦ_inj hpq hpq_nodp hfS_sm hEq htr
      hZ_fin hpq_Z hK_cl hK_disj_W hF_disj_W hU_open hU_cov_W hru0
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith only [hpq.2.1]
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let S_loc : Euc 2 → Euc4 := e_arc ∘ f_S
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D gt₀ gt₂
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D σ s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  -- Step 7: Characterize `f_S u ∈ K_supp` for `u ∈ closedBall u_q r_u`!
  have hfS_on_Ksupp : ∀ u ∈ Metric.closedBall u_q r_u, ∀ z ∈ Metric.closedBall (0 : Euc4) 36,
      f_S u = E_q z → z 0 = 0 ∧ z 2 = 1 ∧ u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
    intro u hu z hz hfeq
    have hz40 : z ∈ Metric.closedBall (0 : Euc4) 40 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hEm_inj : E_model z ∈ Metric.thickening ρ_inj K_seg := Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z hz40)
    have hSloc_eq : S_loc u = E_model z := by
      change e_arc (f_S u) = E_model z; rw [hfeq]; exact hearc_apply (E_model z) hEm_inj
    have hv13_norm : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
      have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz40
      have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
        rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 :=
        calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
          _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
          _ = (40 * σ) ^ 2 := by ring
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
    have hv13_ball : WithLp.toLp 2 ![σ * z 1, σ * z 3] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv13_norm, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hπu_eq : π₁₃ u = WithLp.toLp 2 ![σ * z 1, σ * z 3] := by
      ext i; fin_cases i <;> simp [π₁₃, hSloc_eq, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
    have hu_eq : u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      have hπ_eq' : WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3] = WithLp.toLp 2 ![σ * z 1, σ * z 3] := hπu_eq
      rw [← hπ_eq']; exact (huinv_left u hu (hπ_eq' ▸ hv13_ball)).symm
    have h2_eq : 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) =
        fig15_9Stretch s_len (z 2) + fig15_9CutZ2 (fig15_9Stretch s_len (z 2)) * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      have h := congrArg (fun w : Euc4 => w 2) hSloc_eq
      have hL : S_loc u 2 = 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₂_eq _ (hv13_norm.trans h40σ_str)]; change _ = 1 + (S_loc _ 2 - 1); ring
      simpa [hL, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
    have hstr_one : fig15_9Stretch s_len (z 2) = 1 := by
      have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) := by
        refine strictMono_of_deriv_pos fun t => ?_
        have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]))
            (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) t :=
          (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
        rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * z 1, σ * z 3]))).1]
      apply hmono.injective
      dsimp only
      rw [fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]; exact h2_eq.symm
    have hz2_eq : z 2 = 1 := (fig15_9Stretch_strictMono hslen_pos).injective (hstr_one.trans (fig15_9Stretch_one hslen_pos).symm)
    have hz0_eq : z 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hSloc_eq
      have hL : S_loc u 0 = gt₀ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₀_eq _ (hv13_norm.trans h40σ_str)]; rfl
      simp only [hL, E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2_eq, fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), one_mul] at h
      have : σ * z 0 = 0 := by linarith only [h]
      exact (mul_eq_zero.mp this).resolve_left hσ_pos.ne'
    exact ⟨hz0_eq, hz2_eq, hu_eq⟩
  have hKsupp_in_half : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2) := by
    rintro u hu ⟨z, hz, hfeq⟩
    obtain ⟨_, _, rfl⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    refine hrh_maps _ (mem_closedBall_zero_iff.mpr ?_)
    have hzn : ‖z‖ ≤ 36 := mem_closedBall_zero_iff.mp hz
    have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
      rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
    have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
    have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 :=
      calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
        _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
        _ = (40 * σ) ^ 2 := by ring
    have hle40 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
    exact hle40.trans h40σ_rh
  -- Step 8: Show `Ψ_q (f_S u) ≠ W.wCore p` for all `u ∈ closedBall u_q r_u, p ∈ parabLens2D`!
  have hdisj_W : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p := by
    intro u hu p hpL hWeq
    by_cases hfuK : f_S u ∈ K_supp
    · rcases hfuK with ⟨z, hz, hfeq⟩
      obtain ⟨hz0, hz2, _⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
      have hΨ_val : Ψ_q (f_S u) = E_q (Φ15 z) := by
        rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
        by_contra hnot
        have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
      have hWp_in_K : W.wCore p ∈ K_supp := by rw [← hWeq, hΨ_val]; exact ⟨Φ15 z, hΦz_36, rfl⟩
      have hp_not_far : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj K_seg :=
        hKsupp_no_Wfar (W.wCore p) hWp_in_K p hpL rfl
      rcases hp_not_far with ⟨w, hw_th, hw_eq⟩
      have hw_Eraw : W.wCore p = E_raw w := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 w); rw [hw_eq]
      have hEm_eq_w : E_model (Φ15 z) = w :=
        hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg
          (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
          (hΨ_val.symm.trans (hWeq.trans hw_Eraw))
      have hw1 : w 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hw3 : w 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hΦ1 : (Φ15 z) 1 = 0 := by
        have h := congrArg (fun x : Euc4 => x 1) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_one, hw1] at h
        exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
      have hΦ3 : (Φ15 z) 3 = 0 := by
        have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
        exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
      have hw2_nonneg : 0 ≤ w 2 := by
        have hinv := congrArg T_arc4Inv hw_eq
        dsimp only [T_arc4Inv, T_arc4] at hinv
        rw [fig15_9ArcMap4D_left_inv hL_pos c] at hinv
        have h2 := congrArg (fun x : Euc4 => x 2) hinv
        simp only [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        rw [h2]; exact div_nonneg (by linarith only [hpL.2.1]) hL_pos.le
      have hΦ2_nonneg : 0 ≤ (Φ15 z) 2 := by
        have h2 := congrArg (fun x : Euc4 => x 2) hEm_eq_w
        have hg2_0 : gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]) = 0 := by
          rw [hΦ1, hΦ3, mul_zero]; exact hgt₂_zero
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Matrix.head_cons] at h2
        rw [hg2_0, mul_zero, add_zero] at h2
        rw [← h2] at hw2_nonneg
        exact (fig15_9Stretch_nonneg_iff hslen_pos _).mp hw2_nonneg
      exact Set.disjoint_left.mp hΦ15_disj ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hΦ1, hΦ2_nonneg, hΦ3⟩
    · rw [(hΨq_out (f_S u) hfuK).1] at hWeq
      have hu_eq : u = u_q := hfu_hits_W_only_uq u hu p hpL hWeq
      subst hu_eq
      apply hfuK
      refine ⟨z_top, by rw [mem_closedBall_zero_iff]; norm_num [z_top, EuclideanSpace.norm_eq, Fin.sum_univ_four], ?_⟩
      rw [← hEq, ← hEraw_ztop]
      change E_raw (E_model z_top) = E_raw z_top
      congr 1
      ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), z_top, hgt₀_zero, hgt₂_zero]
  -- Step 9: Exact 2 opposite-sign transverse intersections with `Φ_col ∘ parabSheetF`!
  let u_pos : Euc 2 := u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])
  let u_neg : Euc 2 := u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])
  let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, -(σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by
    have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  have hfS_u_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let z_s : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 1, 0]
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * (sgn * fingerRoot)]
      u_s ∈ Metric.ball u_q (r_u / 2) ∧
      z_s ∈ Metric.closedBall (0 : Euc4) 36 ∧
      f_S u_s = E_q z_s ∧
      Ψ_q (f_S u_s) = Φ_col (parabSheetF q_s) ∧
      Ψ_q (f_S u_s) ∈ K_supp := by
    intro sgn hsgn z_s u_s q_s
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hvs_norm : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
      have hsq : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
      have hsq2 : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]
        have hle1 : σ * fingerRoot ≤ 40 * σ := by nlinarith only [hσ_pos, hfr_lt1]
        exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) hle1
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
    have hus_ball : u_s ∈ Metric.ball u_q (r_u / 2) :=
      hrh_maps _ (mem_closedBall_zero_iff.mpr (hvs_norm.trans h40σ_rh))
    have hzs_36 : z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z_s‖ ^ 2 = 3 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg z_s, hsq]
    have hvs_rv : WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hvs_norm, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hEm_zs : E_model z_s = S_loc u_s := by
      have hgt0_s := hgt₀_eq _ (hvs_norm.trans h40σ_str)
      have hgt2_s := hgt₂_eq _ (hvs_norm.trans h40σ_str)
      have hright := huinv_right _ hvs_rv
      have h1_eq : S_loc u_s 1 = σ * (sgn * fingerRoot) := congrArg (fun w : Euc 2 => w 0) hright
      have h3_eq : S_loc u_s 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
      ext k; fin_cases k
      · change (E_model z_s) 0 = S_loc u_s 0
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt0_s]; rfl
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h1_eq]
      · change (E_model z_s) 2 = S_loc u_s 2
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt2_s]; change 1 + (S_loc u_s 2 - 1) = S_loc u_s 2; ring
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h3_eq]
    have hfS_eq : f_S u_s = E_q z_s := by
      have hus_cl : u_s ∈ Metric.closedBall u_q r_u := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos]) hus_ball)
      calc f_S u_s = e_arc.symm (S_loc u_s) := (e_arc.left_inv (hfu_cl_src u_s hus_cl)).symm
        _ = e_arc.symm (E_model z_s) := by rw [hEm_zs]
        _ = E_raw (E_model z_s) := hearc_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
            (hEmodel_maps z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)))
    have hΦzs : Φ15 z_s = WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0] := by
      rw [hΦ15_sheet (sgn * fingerRoot) 0]
      ext k; fin_cases k
      · rfl
      · rfl
      · have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have harg : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, harg,
          smoothTransition_half]; norm_num
      · rfl
    have hΦzs_36 : Φ15 z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [hΦzs, mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]), hsq]
    have hEq_Φzs : E_q (Φ15 z_s) = Φ_col (parabSheetF q_s) := by
      rw [hΦzs]
      have hT_eq : T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0])) = parabSheetF q_s := by
        ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, q_s]
      change W.Ψ_W (T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]))) = Φ_col (parabSheetF q_s)
      rw [hT_eq]
      have hqs0 : |q_s 0| ≤ 1 + W.r_top / 8 := by change |p_q 0 + c| ≤ 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| ≤ W.r_top / 8 := by
        change |σ * (sgn * fingerRoot)| ≤ W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hsgn_abs, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      exact (hF_eq_Ψ q_s hqs0 hqs1).symm
    have hΨ_eq : Ψ_q (f_S u_s) = E_q (Φ15 z_s) := by
      rw [hfS_eq]; exact hΨq_on z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)
    exact ⟨hus_ball, hzs_36, hfS_eq, hΨ_eq.trans hEq_Φzs, hΨ_eq ▸ ⟨Φ15 z_s, hΦzs_36, rfl⟩⟩
  have hpos_d := hfS_u_sgn 1 (Or.inl rfl)
  have hneg_d := hfS_u_sgn (-1) (Or.inr rfl)
  have hu_pos_eq : u_inv (WithLp.toLp 2 ![σ * (1 * fingerRoot), (0 : ℝ)]) = u_pos := by simp [u_pos]
  have hu_neg_eq : u_inv (WithLp.toLp 2 ![σ * (-1 * fingerRoot), (0 : ℝ)]) = u_neg := by simp [u_neg]
  have hq_pos_eq : WithLp.toLp 2 ![p_q 0 + c, σ * (1 * fingerRoot)] = q_pos := by simp [q_pos]
  have hq_neg_eq : WithLp.toLp 2 ![p_q 0 + c, σ * (-1 * fingerRoot)] = q_neg := by simp [q_neg]
  rw [hu_pos_eq, hq_pos_eq] at hpos_d
  rw [hu_neg_eq, hq_neg_eq] at hneg_d
  have hupos_ne : u_pos ≠ u_neg := by
    intro hEq_u
    have h1 : WithLp.toLp 2 ![e_arc (f_S u_pos) 1, e_arc (f_S u_pos) 3] =
        WithLp.toLp 2 ![e_arc (f_S u_neg) 1, e_arc (f_S u_neg) 3] := congrArg π₁₃ hEq_u
    have hv_p : WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hv_n : WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    rw [huinv_right _ hv_p, huinv_right _ hv_n] at h1
    have h0 := congrArg (fun w : Euc 2 => w 0) h1
    change σ * fingerRoot = -(σ * fingerRoot) at h0
    linarith only [h0, mul_pos hσ_pos fingerRoot_pos]
  have hqpos_ne : q_pos ≠ q_neg := fun h => by
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change σ * fingerRoot = -(σ * fingerRoot) at h1
    linarith only [h1, mul_pos hσ_pos fingerRoot_pos]
  -- Step 10: Opposite `manifoldTransverseSign4D` via chart `e_Eq` on connected `ball 0 40`!
  obtain ⟨e_Eq, heEq_max, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hEq_sm hEq_inj hEq_bij
  have hcs_eq : orient.chartSign e_Eq (Ψ_q (f_S u_pos)) = orient.chartSign e_Eq (Ψ_q (f_S u_neg)) := by
    have hS_conn : IsPreconnected (E_q '' Metric.ball (0 : Euc4) 40) :=
      (convex_ball (0 : Euc4) 40).isPreconnected.image E_q hEq_sm.continuousOn
    have hsub_src : K_supp ⊆ E_q '' Metric.ball (0 : Euc4) 40 :=
      Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
    exact orient_chartSign_const_of_isPreconnected orient heEq_max hS_conn (by rw [heEq_src])
      (hsub_src hpos_d.2.2.2.2) (hsub_src hneg_d.2.2.2.2)
  have hsign_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * (sgn * fingerRoot)]
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s =
        orient.chartSign e_Eq (Ψ_q (f_S u_s)) *
        (if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) *
        (if sgn = 1 then (1 : ℤ) else -1) := by
    intro sgn hsgn u_s q_s
    have hsd := hfS_u_sgn sgn hsgn
    have hu_in_src : Ψ_q (f_S u_s) ∈ e_Eq.source := by
      rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hsd.2.2.2.2
    have hF_sm_qs : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ parabSheetF) q_s := by
      have hqs0 : |q_s 0| < 1 + W.r_top / 8 := by change |p_q 0 + c| < 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| < W.r_top / 8 := by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        change |σ * (sgn * fingerRoot)| < W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hs1, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      have hopenF : IsOpen {q : Euc 2 | |q 0| < 1 + W.r_top / 8 ∧ |q 1| < W.r_top / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hΨF_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W.Ψ_W ∘ parabSheetF) q_s :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (hF_in_thW q_s hqs0.le hqs1.le))).comp q_s parabSheetF_contDiff.contMDiff.contMDiffAt
      exact hΨF_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hopenF.mem_nhds ⟨hqs0, hqs1⟩)
        fun q hq => hF_eq_Ψ q hq.1.le hq.2.le)
    rw [manifoldTransverseSign4D_eq_of_chart orient (hΨq_sm.comp hfS_sm).contMDiffAt hF_sm_qs hsd.2.2.2.1 heEq_max hu_in_src]
    -- Reparametrize left by `T_L p := u_inv (σ • p)` and right by `T_R q := (p_q 0 + c + σ q 0, σ q 1)`!
    let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
    let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
    let T_L : Euc 2 → Euc 2 := fun p => u_inv (σ • p)
    let T_R : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![p_q 0 + c + σ * q 0, σ * q 1]
    have hTL_pS : T_L pS = u_s := by
      dsimp only [T_L, u_s, pS]; congr 1; ext i; fin_cases i <;> simp
    have hTR_pF : T_R pF = q_s := by ext i; fin_cases i <;> simp [T_R, pF, q_s]
    have hσpS_ball : σ • pS ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
      have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      have hpS_lt : ‖pS‖ < 1 := by nlinarith only [norm_nonneg pS, hsq]
      nlinarith only [hpS_lt, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos, hσ_pos]
    have hσpS_eq : σ • pS = WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] := by
      ext i; fin_cases i <;> simp [pS]
    have hTL_diff : DifferentiableAt ℝ T_L pS :=
      ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).comp pS
        (differentiableAt_id.const_smul σ)
    have hdet_TL : LinearMap.det (fderiv ℝ T_L pS).toLinearMap =
        σ ^ 2 * LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap := by
      have hfd : fderiv ℝ T_L pS = (fderiv ℝ u_inv (σ • pS)).comp (σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have h1 := ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun p : Euc 2 => σ • p) (σ • ContinuousLinearMap.id ℝ (Euc 2)) pS :=
          (hasFDerivAt_id pS).const_smul σ
        exact (h1.comp pS h2).fderiv
      rw [hfd]
      change LinearMap.det ((fderiv ℝ u_inv (σ • pS)).toLinearMap.comp (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap) = _
      rw [LinearMap.det_comp, hσpS_eq]
      have hdet_smul : LinearMap.det (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = σ ^ 2 := by
        change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
      rw [hdet_smul, mul_comm]
    have hdet_TL_ne : LinearMap.det (fderiv ℝ T_L pS).toLinearMap ≠ 0 := by
      rw [hdet_TL]; exact mul_ne_zero (pow_ne_zero 2 hσ_pos.ne') (hdet_ne _ (hσpS_eq ▸ hσpS_ball))
    have hdet_TL_pos_iff : (0 < LinearMap.det (fderiv ℝ T_L pS).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap) := by
      rw [hdet_TL, mul_pos_iff_of_pos_left (sq_pos_of_pos hσ_pos)]
    have hTR_cd : ContDiff ℝ ∞ T_R := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hdet_TR : LinearMap.det (fderiv ℝ T_R pF).toLinearMap = σ ^ 2 := by
      have hfd : fderiv ℝ T_R pF = σ • ContinuousLinearMap.id ℝ (Euc 2) := by
        have hEq_TR : T_R = fun q => WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)] + σ • q := by
          funext q; ext k; fin_cases k <;> simp [T_R]
        rw [hEq_TR]
        have h1 : HasFDerivAt (fun q : Euc 2 => WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)] + σ • q)
            (0 + σ • ContinuousLinearMap.id ℝ (Euc 2)) pF :=
          (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) pF).fun_add ((hasFDerivAt_id (𝕜 := ℝ) pF).const_smul σ)
        rw [h1.fderiv, zero_add]
      rw [hfd]; change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
    have hdet_TR_pos : 0 < LinearMap.det (fderiv ℝ T_R pF).toLinearMap := by rw [hdet_TR]; positivity
    have hL_diff : DifferentiableAt ℝ (e_Eq ∘ (Ψ_q ∘ f_S)) (T_L pS) := by
      rw [hTL_pS]
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hu_in_src)).comp u_s (hΨq_sm.comp hfS_sm).contMDiffAt)).differentiableAt (by simp)
    have hR_diff : DifferentiableAt ℝ (e_Eq ∘ (Φ_col ∘ parabSheetF)) (T_R pF) := by
      rw [hTR_pF]
      have hqs_src : (Φ_col ∘ parabSheetF) q_s ∈ e_Eq.source := by
        change Φ_col (parabSheetF q_s) ∈ e_Eq.source
        rw [← hsd.2.2.2.1]; exact hu_in_src
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hqs_src)).comp q_s hF_sm_qs)).differentiableAt (by simp)
    -- Show `(e_Eq ∘ Ψ_q ∘ f_S) ∘ T_L =ᶠ[𝓝 pS] sheetS` and `(e_Eq ∘ Φ_col ∘ parabSheetF) ∘ T_R =ᶠ[𝓝 pF] sheetF`!
    let sheetS : Euc 2 → Euc4 := fun p =>
      WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
    let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
    have hL_ev : ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) =ᶠ[𝓝 pS] sheetS := by
      have hpS_lt2 : ‖pS‖ < 2 := by
        have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pS, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpS_lt2))] with p hp
      have hpn : ‖p‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hp
      have hσp_le : ‖σ • p‖ ≤ 40 * σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]; nlinarith only [hσ_pos, hpn]
      have hσp_rv : σ • p ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [hσp_le, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
      have hzp_38 : WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1] ∈ Metric.closedBall (0 : Euc4) 38 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]), norm_nonneg p, hpn, hsq]
      have hEm_p : E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) = S_loc (T_L p) := by
        have hgt0_p := hgt₀_eq (σ • p) (hσp_le.trans h40σ_str)
        have hgt2_p := hgt₂_eq (σ • p) (hσp_le.trans h40σ_str)
        have hright := huinv_right (σ • p) hσp_rv
        have h1_eq : S_loc (T_L p) 1 = σ * p 0 := congrArg (fun w : Euc 2 => w 0) hright
        have h3_eq : S_loc (T_L p) 3 = σ * p 1 := congrArg (fun w : Euc 2 => w 1) hright
        have hv13_eq : WithLp.toLp 2 ![σ * p 0, σ * p 1] = σ • p := by ext i; fin_cases i <;> simp
        ext k; fin_cases k
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 0 = S_loc (T_L p) 0
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt0_p]; rfl
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h1_eq]
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 2 = S_loc (T_L p) 2
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, fig15_9Stretch_one hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt2_p]; change 1 + (S_loc (T_L p) 2 - 1) = S_loc (T_L p) 2; ring
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h3_eq]
      have hTL_in_cl : T_L p ∈ Metric.closedBall u_q r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos])
          (hrh_maps (σ • p) (mem_closedBall_zero_iff.mpr (hσp_le.trans h40σ_rh))))
      have hfS_p : f_S (T_L p) = E_q (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) := by
        calc f_S (T_L p) = e_arc.symm (S_loc (T_L p)) := (e_arc.left_inv (hfu_cl_src (T_L p) hTL_in_cl)).symm
          _ = e_arc.symm (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) := by rw [hEm_p]
          _ = E_raw (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) :=
              hearc_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
                (hEmodel_maps _ (Metric.closedBall_subset_closedBall (by norm_num) hzp_38)))
      have hΦp_ball40 : sheetS p ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hst : |1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))| ≤ 1 := abs_le.mpr
          ⟨by linarith only [Real.smoothTransition.le_one (1 - (p 0 ^ 2 + p 1 ^ 2))],
           by linarith only [Real.smoothTransition.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))]⟩
        have hsq : ‖sheetS p‖ ^ 2 = ‖p‖ ^ 2 + (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetS, Real.norm_eq_abs, sq_abs]; ring
        have hst2 : (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))), hst]
        nlinarith only [norm_nonneg (sheetS p), norm_nonneg p, hpn, hsq, hst2]
      change e_Eq (Ψ_q (f_S (T_L p))) = sheetS p
      rw [hfS_p, hΨq_on _ hzp_38, hΦ15_sheet (p 0) (p 1)]
      exact heEq_apply (sheetS p) hΦp_ball40
    have hR_ev : ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) =ᶠ[𝓝 pF] sheetF := by
      have hpF_lt2 : ‖pF‖ < 2 := by
        have hsq : ‖pF‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pF, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pF, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpF_lt2))] with q hq
      have hqn : ‖q‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hq
      have hq0 : |q 0| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 0).trans_lt hqn
      have hq1 : |q 1| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 1).trans_lt hqn
      have hTR0 : |(T_R q) 0| ≤ 1 + W.r_top / 8 := by
        change |p_q 0 + c + σ * q 0| ≤ 1 + W.r_top / 8
        calc |p_q 0 + c + σ * q 0| ≤ |p_q 0 + c| + |σ * q 0| := abs_add_le _ _
          _ = |p_q 0 + c| + σ * |q 0| := by rw [abs_mul, abs_of_pos hσ_pos]
          _ ≤ |p_q 0 + c| + 2 * σ := by nlinarith only [hσ_pos, hq0]
          _ ≤ 1 + W.r_top / 8 := by linarith only [h40σ_s, hσ_pos, W.hrtop_pos]
      have hTR1 : |(T_R q) 1| ≤ W.r_top / 8 := by
        change |σ * q 1| ≤ W.r_top / 8
        rw [abs_mul, abs_of_pos hσ_pos]
        nlinarith only [h40σ_rtop, hq1, hσ_pos, W.hrtop_pos]
      have hEq_q : Φ_col (parabSheetF (T_R q)) = E_q (sheetF q) := by
        rw [hF_eq_Ψ (T_R q) hTR0 hTR1]
        change W.Ψ_W (parabSheetF (T_R q)) = W.Ψ_W (T_arc4 (E_model (sheetF q)))
        congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, T_R, sheetF]
      have hshF_40 : sheetF q ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖sheetF q‖ ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetF, Real.norm_eq_abs, sq_abs]
        nlinarith only [norm_nonneg (sheetF q), norm_nonneg q, hqn, hsq]
      change e_Eq (Φ_col (parabSheetF (T_R q))) = sheetF q
      rw [hEq_q]; exact heEq_apply (sheetF q) hshF_40
    have hts_sheet : transverseSign (show 2 + 2 = 4 by norm_num)
        ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
        if sgn = 1 then (1 : ℤ) else -1 := by
      have hcongr : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
      have hEq_ts : transverseSign (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseSign (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        unfold transverseSign; rw [hcongr]
      rw [hEq_ts]; exact transverseSign_fig15_9_sheets sgn hsgn
    have h1 := transverseSign_comp_left_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
      (f₂ := (e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) (T := T_L) (x₁ := pS) (x₂ := pF) hL_diff hTL_diff hdet_TL_ne
    have h2 := transverseSign_comp_right_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
      (f₂ := e_Eq ∘ (Φ_col ∘ parabSheetF)) (T := T_R) (x₁ := T_L pS) (x₂ := pF) hR_diff (hTR_cd.differentiable (by simp) pF) hdet_TR_pos.ne'
    rw [h1, h2, if_pos hdet_TR_pos, one_mul, hTL_pS, hTR_pF] at hts_sheet
    simp only [hdet_TL_pos_iff] at hts_sheet
    set eps : ℤ := if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then 1 else -1
    have heps_sq : eps * eps = 1 := by dsimp [eps]; split_ifs <;> norm_num
    have hts_solve : transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s =
        eps * (if sgn = 1 then (1 : ℤ) else -1) := by
      calc transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s
          = (eps * eps) * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s := by rw [heps_sq, one_mul]
        _ = eps * (eps * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s) := by ring
        _ = eps * (if sgn = 1 then (1 : ℤ) else -1) := by rw [hts_sheet]
    rw [hts_solve]; dsimp only [eps, u_s, Function.comp_apply]; ring
  have hsign_pos := hsign_sgn 1 (Or.inl rfl)
  have hsign_neg := hsign_sgn (-1) (Or.inr rfl)
  have hvp_arg : WithLp.toLp 2 ![σ * (1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hvn_arg : WithLp.toLp 2 ![σ * (-1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  dsimp only at hsign_pos hsign_neg
  rw [hu_pos_eq, hq_pos_eq, hvp_arg, if_pos rfl] at hsign_pos
  rw [hu_neg_eq, hq_neg_eq, hvn_arg] at hsign_neg
  have hdet_same : (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])).toLinearMap) := by
    refine hdet_const _ ?_ _ ?_
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ≤ 40 * σ :=
        by nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ :=
        by nlinarith only [norm_nonneg (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
  have hsign_pos_ne : manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 := by
    rw [hsign_pos]
    have hcs_ne : orient.chartSign e_Eq (Ψ_q (f_S u_pos)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one e_Eq heEq_max _
        (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hpos_d.2.2.2.2) with h | h <;> simp [h]
    have he_ne : (if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hcs_ne he_ne) one_ne_zero
  have hsign_opp : manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
      -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg := by
    rw [hsign_pos, hsign_neg, ← hcs_eq]
    simp only [← hdet_same]
    have hneg1 : ¬ ((-1 : ℝ) = 1) := by norm_num
    rw [if_neg hneg1]; ring
  -- Step 11: Uniqueness of `(u_pos, q_pos)` and `(u_neg, q_neg)` inside `K_supp`!
  have huniq_F : ∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
      (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg) := by
    intro u hu q hq0 hq1 hFeq hInK
    have hfu_in_K : f_S u ∈ K_supp := by
      by_contra hnot
      rw [(hΨq_out (f_S u) hnot).1] at hInK; exact hnot hInK
    rcases hfu_in_K with ⟨z, hz, hfeq⟩
    obtain ⟨hz0, hz2, hu_eq⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    have hΨ_val : Ψ_q (f_S u) = E_q (Φ15 z) := by
      rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
      by_contra hnot
      have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
    have hq_not_far : parabSheetF q ∈ T_arc4 '' Metric.thickening ρ_inj K_seg :=
      hKsupp_no_Ffar _ (hFeq ▸ hInK) q hq0 hq1 rfl
    rcases hq_not_far with ⟨w, hw_th, hw_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw w := by
      rw [hF_eq_Ψ q hq0 hq1]; change W.Ψ_W (parabSheetF q) = W.Ψ_W (T_arc4 w); rw [hw_eq]
    have hEm_eq_w : E_model (Φ15 z) = w :=
      hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg
        (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
        (hΨ_val.symm.trans (hFeq.trans hF_Eraw))
    have hw_inv : w = T_arc4Inv (parabSheetF q) := by
      have := congrArg T_arc4Inv hw_eq
      dsimp only [T_arc4Inv, T_arc4] at this
      rw [fig15_9ArcMap4D_left_inv hL_pos c] at this; exact this
    have hw2 : w 2 = 0 := by
      rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF]
    have hw3 : w 3 = 0 := by
      rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabSheetF]
    have hΦ3 : (Φ15 z) 3 = 0 := by
      have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
      exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
    have hΦ2 : (Φ15 z) 2 = 0 := by
      have h := congrArg (fun x : Euc4 => x 2) hEm_eq_w
      have hstr0 : fig15_9Stretch s_len ((Φ15 z) 2) = 0 := by
        have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) := by
          refine strictMono_of_deriv_pos fun t => ?_
          have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))
              (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) t :=
            (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
          rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))).1]
        apply hmono.injective
        dsimp only
        rw [fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero, ← hw2]
        simpa [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
      exact (fig15_9Stretch_strictMono hslen_pos).injective (hstr0.trans (fig15_9Stretch_zero hslen_pos).symm)
    have hΦz_mem : Φ15 z ∈ ({WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} : Set Euc4) := by
      rw [← hΦ15_inter]; exact ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, ⟨hΦ2, hΦ3⟩⟩
    have hz_coord1 : z 1 = (Φ15 z) 1 ∧ z 3 = (Φ15 z) 3 := by
      have h := hΦ15_sheet (z 1) (z 3)
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, h]; simp
    have hq_from_Φ : q = WithLp.toLp 2 ![p_q 0 + c + σ * (Φ15 z) 0, σ * (Φ15 z) 1] := by
      have h0 := congrArg (fun x : Euc4 => x 0) hEm_eq_w
      have h1 := congrArg (fun x : Euc4 => x 1) hEm_eq_w
      rw [hw_inv] at h0 h1
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        hΦ2, fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero,
        T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, sub_self, zero_div, sub_zero, mul_one] at h0 h1
      ext k; fin_cases k
      · change q 0 = p_q 0 + c + σ * (Φ15 z) 0; linarith only [h0]
      · change q 1 = σ * (Φ15 z) 1; linarith only [h1]
    rcases hΦz_mem with hpos_eq | hneg_eq
    · left
      have hz1 : z 1 = fingerRoot := by rw [hz_coord1.1, hpos_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hpos_eq]; rfl
      constructor
      · rw [hu_eq, hz1, hz3, mul_zero]
      · rw [hq_from_Φ, hpos_eq]; ext k; fin_cases k <;> simp [q_pos]
    · right
      have hz1 : z 1 = -fingerRoot := by rw [hz_coord1.1, hneg_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hneg_eq]; rfl
      constructor
      · rw [hu_eq, hz1, hz3, mul_zero, mul_neg]
      · rw [hq_from_Φ, hneg_eq]; ext k; fin_cases k <;> simp [q_neg]
  refine ⟨r_u, Ψ_q, K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hΨq_sm, hΨq_symm_sm,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_sub_W,
    hΨq_out, hKsupp_in_half, hdisj_W,
    hpos_d.1, hneg_d.1, hupos_ne,
    by change |p_q 0 + c| < 1; exact hsc_lt1, by change |p_q 0 + c| < 1; exact hsc_lt1,
    by change |σ * fingerRoot| < W.r_top / 16
       rw [abs_mul, abs_of_pos hσ_pos, abs_of_pos fingerRoot_pos]
       nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos],
    by change |-(σ * fingerRoot)| < W.r_top / 16
       rw [abs_neg, abs_mul, abs_of_pos hσ_pos, abs_of_pos fingerRoot_pos]
       nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos],
    hqpos_ne, hpos_d.2.2.2.1, hneg_d.2.2.2.1, hpos_d.2.2.2.2, hneg_d.2.2.2.2,
    hsign_pos_ne, hsign_opp, huniq_F⟩

/-- **Framed Disc Wrapper for Fig. 15.9 Push-Off (`fig15_9_push_disc_off_whitney_4d`)**:
Combines `exists_fig15_9_diffeo_on_whitney_4d` with `replaceDiscByGlobalDiffeoOnBall` to push a
single interior transverse intersection `W.wCore p_q = D.core u_q` of a `CInfFramedDisc` off `W`,
modifying `D` **ONLY** inside `ball u_q r_u` (so safe even when `D` IS the bottom sheet `F_bot`!),
preserving `D`'s exact boundary and `bijective fderiv`, creating **ZERO** intersections with `W.wCore`
inside `closedBall u_q r_u`, and adding **EXACTLY TWO** opposite-sign transverse intersections with
`Φ_col ∘ parabSheetF`! -/
theorem fig15_9_push_disc_off_whitney_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K_D} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKD_cl : IsClosed K_D)
    (hKD_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_D → p ∈ Z_W)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_Z : p_q ∉ Z_W)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {u_q : Euc 2} (huq_lt : ‖u_q‖ < 1)
    (hEq : W.wCore p_q = discCoreMap4D D u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D) p_q u_q)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) (hBall0 : Metric.closedBall u_q (2 * r_u0) ⊆ OpenD2) :
    ∃ (r_u : ℝ) (D' : CInfFramedDisc b) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u) ∧
      (∀ u : ClosedD2, D'.core u ∈ Set.range D.core ∪ K_supp) ∧
      (Set.range D'.framing ⊆ Set.range D.framing ∪ K_supp) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, discCoreMap4D D' u ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧ |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧ q_pos ≠ q_neg ∧
      discCoreMap4D D' u_pos = Φ_col (parabSheetF q_pos) ∧
      discCoreMap4D D' u_neg = Φ_col (parabSheetF q_neg) ∧
      discCoreMap4D D' u_pos ∈ K_supp ∧ discCoreMap4D D' u_neg ∈ K_supp ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        discCoreMap4D D' u = Φ_col (parabSheetF q) → discCoreMap4D D' u ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc2ProdToEuc4_contDiff_local.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨r_u, Ψ_q, K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hΨ_sm, hΨ_symm_sm,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_all, hKsupp_W, hΨ_out, hKsupp_half, hdisj_W,
    hup_in, hun_in, hup_ne, hqp0, hqn0, hqp1, hqn1, hqp_ne, hqp_eq, hqn_eq, hqp_K, hqn_K,
    hsgn_ne, hsgn_opp, huniq_F⟩ :=
    exists_fig15_9_diffeo_on_whitney_4d W hρc0 hρc1 hΦ_inj orient hpq hpq_nodp hDcore_sm hEq htr
      hZ_fin hpq_Z (hK_cl.union hKD_cl)
      (fun p hp hmem => hmem.elim (hK_disj_W p hp) (hKD_disj_W p hp))
      hF_disj_W hU_open hU_cov_W hru0
  have hKsupp_disj_K : Disjoint K_supp K_avoid :=
    Disjoint.mono_right Set.subset_union_left hKsupp_disj_all
  have hKsupp_disj_KD : Disjoint K_supp K_D :=
    Disjoint.mono_right Set.subset_union_right hKsupp_disj_all
  have hBall_sub : Metric.closedBall u_q (2 * r_u) ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hBall0
  have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - u_q‖ → ‖u - u_q‖ ≤ r_u → D.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
    intro u h1 h2 hmem
    have hlt := Metric.mem_ball.mp (hKsupp_half u (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) hmem)
    rw [dist_eq_norm] at hlt; linarith
  obtain ⟨D', hD'_core, _, hD'_rng, _, hD'_bij⟩ :=
    replaceDiscByGlobalDiffeoOnBall D hD_bij hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
      hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disj_KD hAnn_avoid
  have hcore_eq_disc : ∀ (E : CInfFramedDisc b) (x : ClosedD2), E.core x = discCoreMap4D E x.1 := fun E x => by
    change E.framing (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = E.extMap (euc2ProdToEuc4 (x.1, 0))
    exact (E.extMap_eq (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).symm
  have hD'_core_eq_in : ∀ u ∈ Metric.closedBall u_q r_u, discCoreMap4D D' u = Ψ_q (discCoreMap4D D u) := by
    intro u hu
    have hnorm : ‖u - u_q‖ ≤ r_u := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
    have hu_cl : u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hBall_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
    have h1 := hD'_core ⟨u, hu_cl⟩
    rw [hcore_eq_disc D', hcore_eq_disc D] at h1
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · simpa [hlt] using h1
    · have hu_not : discCoreMap4D D u ∉ K_supp := hAnn_avoid u (by linarith) hnorm
      have h1' : discCoreMap4D D' u = discCoreMap4D D u := by simpa [heq] using h1
      rw [h1', (hΨ_out _ hu_not).1]
  have hD'_core_ev_half : ∀ u ∈ Metric.ball u_q (r_u / 2), discCoreMap4D D' =ᶠ[𝓝 u] Ψ_q ∘ discCoreMap4D D := by
    intro u hu
    have hu_lt : u ∈ Metric.ball u_q r_u := Metric.ball_subset_ball (by linarith) hu
    filter_upwards [Metric.isOpen_ball.mem_nhds hu_lt] with w hw
    exact hD'_core_eq_in w (Metric.ball_subset_closedBall hw)
  have hsgn_eq_D' : ∀ u ∈ Metric.ball u_q (r_u / 2), ∀ q : Euc 2,
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u q =
        manifoldTransverseSign4D orient (Ψ_q ∘ discCoreMap4D D) (Φ_col ∘ parabSheetF) u q := by
    intro u hu q
    have hval : discCoreMap4D D' u = (Ψ_q ∘ discCoreMap4D D) u := hD'_core_eq_in u
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
    have hfd_eq : fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ discCoreMap4D D') u =
        fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ (Ψ_q ∘ discCoreMap4D D)) u := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hD'_core_ev_half u hu] with w hw
      exact congrArg (chartAt Euc4 (Ψ_q (discCoreMap4D D u))) hw
    unfold manifoldTransverseSign4D
    dsimp only
    rw [hval]
    congr 1
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ discCoreMap4D D')
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q =
        transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Ψ_q ∘ discCoreMap4D D))
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q := by
      ext v; simp [transverseDiffMap, hfd_eq]
    rw [htd]
  refine ⟨r_u, D', K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hKsupp_cpt, hKsupp_U,
    hKsupp_disj_K, hKsupp_W, ?_, ?_, hD'_rng, hD'_bij, ?_, hup_in, hun_in, hup_ne, hqp0, hqn0, hqp1, hqn1, hqp_ne,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))]; exact hqp_eq,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))]; exact hqn_eq,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))]; exact hqp_K,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))]; exact hqn_K,
    by rw [hsgn_eq_D' u_pos hup_in q_pos]; exact hsgn_ne,
    by rw [hsgn_eq_D' u_pos hup_in q_pos, hsgn_eq_D' u_neg hun_in q_neg]; exact hsgn_opp,
    fun u hu q hq0 hq1 hEq_q hIn_q => huniq_F u hu q hq0 hq1 (hD'_core_eq_in u hu ▸ hEq_q) (hD'_core_eq_in u hu ▸ hIn_q)⟩
  · intro u hu_out
    rw [hD'_core u]; split_ifs with hlt
    · have hge : r_u / 2 ≤ ‖u.1 - u_q‖ := by
        by_contra hnot; push Not at hnot
        exact hu_out (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [hcore_eq_disc D u]
      exact (hΨ_out _ (hAnn_avoid u.1 hge hlt.le)).1
    · rfl
  · intro u
    rw [hD'_core u]; split_ifs with hlt
    · by_cases hK : D.core u ∈ K_supp
      · right
        by_contra hnot
        have := (hΨ_out (Ψ_q (D.core u)) hnot).2; rw [Ψ_q.symm_apply_apply] at this; exact hnot (this ▸ hK)
      · left; rw [(hΨ_out _ hK).1]; exact ⟨u, rfl⟩
    · left; exact ⟨u, rfl⟩
  · intro u hu p hpL
    rw [hD'_core_eq_in u hu]
    exact hdisj_W u hu p hpL

end Fig15_9OnWhitneyDisc

end Poincare4DModern.Core
