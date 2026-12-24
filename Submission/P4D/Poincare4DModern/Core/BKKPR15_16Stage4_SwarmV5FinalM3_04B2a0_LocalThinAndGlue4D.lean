import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B1_GlobalVoronoiArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Part 04B2a0: Local Fiber Thinning, Disc Gluing & Inner-Cap Helpers (`SwarmV5FinalM3_04B2a0_LocalThinAndGlue4D`)

Small modular geometric utilities factored out of `04B2a` so every module stays `< 500` lines and
compiles in a few seconds:
- `swarmV5FinalM3_bij_fderiv_of_inv` (bijective `fderiv` of any `C^∞` map with a `C^∞` left inverse
  on a finite-dimensional real normed space)
- `swarmV5FinalM3InnerCapInv`, `_right_inv`, `_left_inv`, `_norm_lt`, `_seam_dist_lt`
- `swarmV5FinalM3_local_fiber_thin` (smooth local normal-fiber thinning inside `ball y_D r_loc`)
- `swarmV5FinalM3_glue_local_disc` (smoothly glues a modified local sub-disc `D_m_loc` agreeing with
  `D_loc ∘ (id × swarmW07SqWide)` outside `r_supp_loc` back into `D_th`)

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Any `C^∞` map with a `C^∞` left inverse on a finite-dimensional real normed space has
bijective Fréchet derivative everywhere. -/
lemma swarmV5FinalM3_bij_fderiv_of_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hli : ∀ z, g (f z) = z) (z : E) :
    Function.Bijective (fderiv ℝ f z) := by
  have hc := fderiv_comp z (hg.differentiable (by simp) (f z)) (hf.differentiable (by simp) z)
  have hcomp : g ∘ f = id := funext hli
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ f z).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : E →L[ℝ] E => L v₁) hc
    have h2 := congrArg (fun L : E →L[ℝ] E => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2]; exact congrArg (fderiv ℝ g (f z)) hv
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

section GenericInnerCapHelpers

/-- Generic inverse of `x ↦ swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x))`. -/
def swarmV5FinalM3InnerCapInv (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (y : SphereS2) : Euc 2 :=
  c⁻¹ • flipEuc2 flip_b (swarmW10StereoAt u₀ y)

lemma swarmV5FinalM3_innerCap_right_inv (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    {y : SphereS2} (hy : y ≠ u₀) :
    swarmW12SphereFlipHomeo u₀ flip_b
      (swarmW10StereoAtInv u₀ (c • swarmV5FinalM3InnerCapInv u₀ flip_b c y)) = y := by
  dsimp only [swarmV5FinalM3InnerCapInv]
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    swarmW12_sphereFlipHomeo_stereoAtInv, flipEuc2_involutive,
    swarmW10_stereoAt_right_inv u₀ hy]

lemma swarmV5FinalM3_innerCap_left_inv (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    (x : Euc 2) :
    swarmV5FinalM3InnerCapInv u₀ flip_b c
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x))) = x := by
  dsimp only [swarmV5FinalM3InnerCapInv]
  rw [swarmW12_sphereFlipHomeo_stereoAtInv, swarmW10_stereoAt_left_inv, flipEuc2_involutive,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

lemma swarmV5FinalM3_innerCapInv_norm_lt {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 2 / (c * ρ₀) < δ_pole / 2)
    {y : SphereS2} (hy : δ_pole ≤ dist y u₀) :
    ‖swarmV5FinalM3InnerCapInv u₀ flip_b c y‖ < 1 / 2 * ρ₀ := by
  dsimp only [swarmV5FinalM3InnerCapInv]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), flipEuc2_norm]
  have hst : ‖swarmW10StereoAt u₀ y‖ ≤ 2 / δ_pole :=
    swarmW12_stereoAt_norm_le_of_dist_ge hδ hy
  have h1 : 4 < c * ρ₀ * δ_pole := by
    have hmul : 2 / (c * ρ₀) * (c * ρ₀ * 2) < (δ_pole / 2) * (c * ρ₀ * 2) :=
      mul_lt_mul_of_pos_right hsmall (by positivity)
    have hl : 2 / (c * ρ₀) * (c * ρ₀ * 2) = 4 := by field_simp [hc.ne', hρ₀.ne']; ring
    have hr : δ_pole / 2 * (c * ρ₀ * 2) = c * ρ₀ * δ_pole := by ring
    linarith
  have hlt : c⁻¹ * (2 / δ_pole) < 1 / 2 * ρ₀ := by
    rw [← div_eq_inv_mul, div_div, div_lt_iff₀ (mul_pos hδ hc)]; linarith
  exact (mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hc.le)).trans_lt hlt

lemma swarmV5FinalM3_innerCap_seam_dist_lt {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 2 / (c * ρ₀) < δ_pole / 2)
    {x : Euc 2} (hx : ‖x‖ = 1 / 2 * ρ₀) :
    dist (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x))) u₀ < δ_pole := by
  by_contra hge; push Not at hge
  have hlt := swarmV5FinalM3_innerCapInv_norm_lt (flip_b := flip_b) hc hρ₀ hδ hsmall hge
  rw [swarmV5FinalM3_innerCap_left_inv u₀ flip_b hc x, hx] at hlt
  exact lt_irrefl _ hlt

end GenericInnerCapHelpers

section LocalThinAndGlue

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth local normal-fiber thinning inside `ball y_D r_loc`, equal to `id` on
`{r_loc ≤ ‖x - y_D‖}` and scaling by constant `ε_loc ∈ (0, 1]` on `{‖x - y_D‖ ≤ r_loc / 2}`. -/
lemma swarmV5FinalM3_local_fiber_thin
    {K : Set M} {b_D : FramedDiskBoundary M K}
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (y_D : Euc 2) {r_loc ε_loc : ℝ} (hr_pos : 0 < r_loc) (hε_pos : 0 < ε_loc) (hε_le : ε_loc ≤ 1)
    (hball_open : Metric.closedBall y_D r_loc ⊆ OpenD2) :
    ∃ D_th : CInfFramedDisc b_D,
      D_th.core = D.core ∧
      discCoreMap4D D_th = discCoreMap4D D ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_th.framing p = D.framing (p.1, w')) ∧
      (∀ p : StandardHandle, r_loc ≤ ‖p.1.1 - y_D‖ → D_th.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ‖p.1.1 - y_D‖ ≤ r_loc / 2 →
        D_th.framing p = D.framing (p.1, ⟨ε_loc • p.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε_pos.le]
          nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]⟩)) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_th.extMap (handleToEuc4 p)) ∘ D_th.extMap) (handleToEuc4 p))) := by
  let r_h : ℝ := r_loc / 2
  have hden_pos : 0 < r_loc ^ 2 - r_h ^ 2 := by dsimp only [r_h]; nlinarith
  let arg : Euc 2 → ℝ := fun x => (‖x - y_D‖ ^ 2 - r_h ^ 2) / (r_loc ^ 2 - r_h ^ 2)
  let μ : Euc 2 → ℝ := fun x => ε_loc + (1 - ε_loc) * Real.smoothTransition (arg x)
  have hμ_cd : ContDiff ℝ ∞ μ :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _)))
  have hμ_pos : ∀ x, 0 < μ x := fun x => by
    dsimp only [μ]; nlinarith [Real.smoothTransition.nonneg (arg x)]
  have hμ_le1 : ∀ x, μ x ≤ 1 := fun x => by
    dsimp only [μ]; nlinarith [Real.smoothTransition.le_one (arg x)]
  have hμ_out : ∀ x, r_loc ≤ ‖x - y_D‖ → μ x = 1 := fun x hx => by
    dsimp only [μ, arg]
    have h1 : 1 ≤ (‖x - y_D‖ ^ 2 - r_h ^ 2) / (r_loc ^ 2 - r_h ^ 2) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    rw [Real.smoothTransition.one_of_one_le h1]; ring
  have hμ_in : ∀ x, ‖x - y_D‖ ≤ r_h → μ x = ε_loc := fun x hx => by
    dsimp only [μ, arg]
    have h0 : (‖x - y_D‖ ^ 2 - r_h ^ 2) / (r_loc ^ 2 - r_h ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - y_D)]) hden_pos.le
    rw [Real.smoothTransition.zero_of_nonpos h0]; ring
  let hmem_w : ∀ p : StandardHandle, μ p.1.1 • p.2.1 ∈ ClosedD2 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hμ_pos p.1.1).le]
    nlinarith [hμ_le1 p.1.1, norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]
  let thH : StandardHandle → StandardHandle := fun p => (p.1, ⟨μ p.1.1 • p.2.1, hmem_w p⟩)
  have hthH_cont : Continuous thH :=
    continuous_fst.prodMk
      (((hμ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk hmem_w)
  have hthH_inj : Function.Injective thH := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
    have h2 : μ p₁.1.1 • p₁.2.1 = μ p₂.1.1 • p₂.2.1 := congrArg Subtype.val (Prod.mk.inj h).2
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hμ_pos p₂.1.1).ne' h2))
  let T4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, μ (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let T4i : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (μ (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hT4_cd : ContDiff ℝ ∞ T4 :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hμ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hT4i_cd : ContDiff ℝ ∞ T4i :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hμ_cd.inv fun x => (hμ_pos x).ne').comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hT4_li : ∀ z, T4i (T4 z) = z := fun z => by
    dsimp only [T4, T4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hμ_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let D_th : CInfFramedDisc b_D :=
    { framing := D.framing.comp ⟨thH, hthH_cont⟩
      agrees_boundary := fun q => by
        have hgt : r_loc ≤ ‖q.1.1.1 - y_D‖ := by
          by_contra hlt; push Not at hlt
          have := mem_ball_zero_iff.mp (hball_open (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)))
          linarith [mem_sphere_zero_iff_norm.mp q.2]
        change D.framing (thH q.1) = b_D.map q
        have hq : thH q.1 = q.1 := Prod.ext rfl (Subtype.ext (by
          change μ q.1.1.1 • q.1.2.1 = q.1.2.1; rw [hμ_out _ hgt, one_smul]))
        rw [hq]; exact D.agrees_boundary q
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨thH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hUi⟩ := D.locally_injective (thH p)
        exact ⟨thH ⁻¹' U, hthH_cont.continuousAt.preimage_mem_nhds hU,
          fun p₁ h1 p₂ h2 hEq => hthH_inj (hUi h1 h2 hEq)⟩
      extMap := D.extMap ∘ T4
      contMDiff_extMap := D.contMDiff_extMap.comp hT4_cd.contMDiff
      extMap_eq := fun p => by
        change D.extMap (T4 (handleToEuc4 p)) = D.framing (thH p)
        have : T4 (handleToEuc4 p) = handleToEuc4 (thH p) := by
          dsimp only [T4, thH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [this]; exact D.extMap_eq (thH p) }
  refine ⟨D_th, ?_, ?_, fun p => ⟨⟨μ p.1.1 • p.2.1, hmem_w p⟩, rfl⟩,
    fun p hp => by
      change D.framing (thH p) = D.framing p; congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change μ p.1.1 • p.2.1 = p.2.1; rw [hμ_out _ hp, one_smul],
    fun p hp => by
      change D.framing (thH p) = _; congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change μ p.1.1 • p.2.1 = ε_loc • p.2.1; rw [hμ_in _ hp],
    fun p => by
      have hTp : T4 (handleToEuc4 p) = handleToEuc4 (thH p) := by
        dsimp only [T4, thH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt (by rw [hTp]; exact hD_bij (thH p))
        (hT4_cd.differentiable (by simp) _) (swarmV5FinalM3_bij_fderiv_of_inv hT4_cd hT4i_cd hT4_li _)⟩
  · ext x; change D.framing (thH (x, ⟨0, _⟩)) = D.framing (x, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
  · funext x; change D.extMap (T4 (euc2ProdToEuc4 (x, 0))) = D.extMap (euc2ProdToEuc4 (x, 0))
    dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp

/-- Smoothly glues a modified local sub-disc `D_m_loc` (defined on `u ↦ y_D + r_h • u` and agreeing
with `D_th.extMap (y_D + r_h • u, swarmW07SqWide w)` for `r_supp_loc ≤ ‖u‖`, `r_supp_loc < 1 / 2`)
back into `D_th : CInfFramedDisc b_D`. -/
lemma swarmV5FinalM3_glue_local_disc
    {K : Set M} {b_D b_loc : FramedDiskBoundary M K}
    (D_th : CInfFramedDisc b_D)
    (hDth_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_th.extMap (handleToEuc4 p)) ∘ D_th.extMap) (handleToEuc4 p)))
    (D_m_loc : CInfFramedDisc b_loc)
    (hDml_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_m_loc.extMap (handleToEuc4 p)) ∘ D_m_loc.extMap) (handleToEuc4 p)))
    (y_D : Euc 2) {r_h r_supp_loc : ℝ} (hrh_pos : 0 < r_h) (hrs_lt : r_supp_loc < 1 / 2)
    (hball_open : Metric.closedBall y_D r_h ⊆ OpenD2)
    (hcore_eq : ∀ u : ClosedD2, D_m_loc.core u = D_th.core ⟨y_D + r_h • u.1,
      Metric.ball_subset_closedBall (hball_open (Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
        nlinarith [norm_le_one_of_closedD2 u, norm_nonneg u.1])))⟩)
    (hext_out : ∀ x w : Euc 2, r_supp_loc ≤ ‖x‖ →
      D_m_loc.extMap (euc2ProdToEuc4 (x, w)) =
        D_th.extMap (euc2ProdToEuc4 (y_D + r_h • x, swarmW07SqWide w))) :
    ∃ D_m : CInfFramedDisc b_D,
      D_m.core = D_th.core ∧
      (∀ x w : Euc 2, ‖x - y_D‖ < r_h →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D_m_loc.extMap (euc2ProdToEuc4 (r_h⁻¹ • (x - y_D), w))) ∧
      (∀ p : StandardHandle, r_h * r_supp_loc ≤ ‖p.1.1 - y_D‖ →
        D_m.framing p = D_th.framing p) ∧
      (∀ p : StandardHandle, ‖p.1.1 - y_D‖ < r_h →
        D_m.framing p ∈ Set.range D_m_loc.framing) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) := by
  classical
  let L4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (y_D + r_h • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let L4i : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (r_h⁻¹ • ((euc4ToEuc2Prod z).1 - y_D), (euc4ToEuc2Prod z).2)
  have hL4_cd : ContDiff ℝ ∞ L4 := euc4ProdCLE.symm.contDiff.comp
    ((contDiff_const.add ((contDiff_const (c := r_h)).smul (contDiff_fst.comp euc4ProdCLE.contDiff))).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hL4i_cd : ContDiff ℝ ∞ L4i := euc4ProdCLE.symm.contDiff.comp
    (((contDiff_const (c := r_h⁻¹)).smul ((contDiff_fst.comp euc4ProdCLE.contDiff).sub contDiff_const)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hL4_ri : ∀ z, L4 (L4i z) = z := fun z => by
    dsimp only [L4, L4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, mul_inv_cancel₀ hrh_pos.ne', one_smul, add_sub_cancel, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hglue : ∀ z : Euc4, r_h * r_supp_loc ≤ ‖(euc4ToEuc2Prod z).1 - y_D‖ →
      D_m_loc.extMap (L4i z) = D_th.extMap (euc2ProdToEuc4
        ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2)) := fun z hz => by
    have hge : r_supp_loc ≤ ‖r_h⁻¹ • ((euc4ToEuc2Prod z).1 - y_D)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrh_pos.le), inv_mul_eq_div, le_div_iff₀ hrh_pos]
      linarith
    change D_m_loc.extMap (euc2ProdToEuc4 (r_h⁻¹ • ((euc4ToEuc2Prod z).1 - y_D), (euc4ToEuc2Prod z).2)) = _
    rw [hext_out _ _ hge, smul_smul, mul_inv_cancel₀ hrh_pos.ne', one_smul, add_sub_cancel]
  let E_m : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - y_D‖ < r_h then D_m_loc.extMap (L4i z)
    else D_th.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2))
  have hEm_in : ∀ z, ‖(euc4ToEuc2Prod z).1 - y_D‖ < r_h → E_m z = D_m_loc.extMap (L4i z) :=
    fun z h => by simp [E_m, h]
  have hEm_out : ∀ z, r_h * r_supp_loc ≤ ‖(euc4ToEuc2Prod z).1 - y_D‖ →
      E_m z = D_th.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2)) := by
    intro z hz; dsimp only [E_m]; split_ifs; exact hglue z hz; rfl
  have hW4_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2)) :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (swarmW07SqWide_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hEm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_m := fun z => by
    by_cases h : ‖(euc4ToEuc2Prod z).1 - y_D‖ < r_h
    · have ho : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y_D‖ < r_h} :=
        isOpen_lt ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm continuous_const
      exact (D_m_loc.contMDiff_extMap.comp hL4i_cd.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds h) hEm_in)
    · push Not at h
      have ho : IsOpen {q : Euc4 | r_h * r_supp_loc < ‖(euc4ToEuc2Prod q).1 - y_D‖} :=
        isOpen_lt continuous_const ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm
      exact (D_th.contMDiff_extMap.comp hW4_cd.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds (show r_h * r_supp_loc < ‖(euc4ToEuc2Prod z).1 - y_D‖ by nlinarith))
          fun q hq => hEm_out q hq.le)
  have hsc_cl : ∀ (x : Euc 2), ‖x - y_D‖ ≤ r_h → r_h⁻¹ • (x - y_D) ∈ ClosedD2 := fun x hx =>
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrh_pos.le), inv_mul_eq_div, div_le_one hrh_pos]; exact hx)
  have hEm_hdl_out : ∀ p : StandardHandle, r_h * r_supp_loc ≤ ‖p.1.1 - y_D‖ →
      E_m (handleToEuc4 p) = D_th.framing p := fun p hp => by
    rw [hEm_out _ (by simpa [handleToEuc4] using hp)]
    have hsq : ‖p.2.1‖ ^ 2 ≤ 3 / 2 := by nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07SqWide_eq_self hsq]
    exact D_th.extMap_eq p
  have hEm_hdl_in : ∀ (p : StandardHandle) (h : ‖p.1.1 - y_D‖ < r_h),
      E_m (handleToEuc4 p) = D_m_loc.framing (⟨r_h⁻¹ • (p.1.1 - y_D), hsc_cl p.1.1 h.le⟩, p.2) := fun p hp => by
    rw [hEm_in _ (by simpa [handleToEuc4] using hp)]
    let p' : StandardHandle := (⟨r_h⁻¹ • (p.1.1 - y_D), hsc_cl p.1.1 hp.le⟩, p.2)
    have hL : L4i (handleToEuc4 p) = handleToEuc4 p' := by
      dsimp only [L4i, p', handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hL]; exact D_m_loc.extMap_eq p'
  let D_m : CInfFramedDisc b_D :=
    { framing := ⟨fun p => E_m (handleToEuc4 p), hEm_sm.continuous.comp
        (euc4ProdCLE.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))⟩
      agrees_boundary := fun q => by
        have hgt : r_h ≤ ‖q.1.1.1 - y_D‖ := by
          by_contra hlt; push Not at hlt
          have := mem_ball_zero_iff.mp (hball_open (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)))
          linarith [mem_sphere_zero_iff_norm.mp q.2]
        change E_m (handleToEuc4 q.1) = b_D.map q
        rw [hEm_hdl_out q.1 (by nlinarith), D_th.agrees_boundary q]
      disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hK => by
        subst hp; change E_m (handleToEuc4 p) ∈ K at hK
        by_cases h : ‖p.1.1 - y_D‖ < r_h
        · rw [hEm_hdl_in p h] at hK; exact Set.disjoint_left.mp D_m_loc.disjoint_K ⟨_, rfl⟩ hK
        · push Not at h; rw [hEm_hdl_out p (by nlinarith)] at hK
          exact Set.disjoint_left.mp D_th.disjoint_K ⟨p, rfl⟩ hK
      locally_injective := fun p => by
        by_cases h : ‖p.1.1 - y_D‖ < r_h
        · let p' : StandardHandle := (⟨r_h⁻¹ • (p.1.1 - y_D), hsc_cl p.1.1 h.le⟩, p.2)
          obtain ⟨U, hU, hUi⟩ := D_m_loc.locally_injective p'
          let W : Set StandardHandle := {q | ‖q.1.1 - y_D‖ < r_h}
          have hWo : IsOpen W := isOpen_lt
            ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
          let f : W → StandardHandle := fun q => (⟨r_h⁻¹ • (q.1.1.1 - y_D), hsc_cl q.1.1.1 q.2.le⟩, q.1.2)
          have hf_cont : Continuous f :=
            ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
              continuous_const).const_smul r_h⁻¹).subtype_mk _).prodMk
              (continuous_snd.comp continuous_subtype_val)
          obtain ⟨V, hVU, hVo, hpV⟩ :=
            _root_.mem_nhds_iff.mp ((hf_cont.continuousAt (x := ⟨p, h⟩)).preimage_mem_nhds hU)
          refine ⟨Subtype.val '' V, (hWo.isOpenMap_subtype_val V hVo).mem_nhds ⟨⟨p, h⟩, hpV, rfl⟩, ?_⟩
          rintro _ ⟨q₁, hq1, rfl⟩ _ ⟨q₂, hq2, rfl⟩ hEq
          change E_m (handleToEuc4 q₁.1) = E_m (handleToEuc4 q₂.1) at hEq
          rw [hEm_hdl_in q₁.1 q₁.2, hEm_hdl_in q₂.1 q₂.2] at hEq
          have hfEq := hUi (hVU hq1) (hVU hq2) hEq
          exact Prod.ext
            (Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hrh_pos.ne')
              (congrArg Subtype.val (Prod.mk.inj hfEq).1))))
            (Prod.mk.inj hfEq).2
        · push Not at h
          let W : Set StandardHandle := {q | r_h * r_supp_loc < ‖q.1.1 - y_D‖}
          have hWo : IsOpen W := isOpen_lt continuous_const
            ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
          obtain ⟨U, hU, hUi⟩ := D_th.locally_injective p
          refine ⟨W ∩ U, Filter.inter_mem (hWo.mem_nhds (show r_h * r_supp_loc < ‖p.1.1 - y_D‖ by nlinarith)) hU,
            fun q₁ h1 q₂ h2 hEq => ?_⟩
          change E_m (handleToEuc4 q₁) = E_m (handleToEuc4 q₂) at hEq
          rw [hEm_hdl_out q₁ h1.1.le, hEm_hdl_out q₂ h2.1.le] at hEq
          exact hUi h1.2 h2.2 hEq
      extMap := E_m
      contMDiff_extMap := hEm_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D_m, ?_,
    fun x w hx => by
      change E_m (euc2ProdToEuc4 (x, w)) = _
      rw [hEm_in _ (by simpa using hx)]
      dsimp only [L4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
    hEm_hdl_out,
    fun p hp => ⟨_, (hEm_hdl_in p hp).symm⟩,
    fun p => by
      by_cases h : ‖p.1.1 - y_D‖ < r_h
      · have ho : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y_D‖ < r_h} :=
          isOpen_lt ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm continuous_const
        have hev : E_m =ᶠ[𝓝 (handleToEuc4 p)] (D_m_loc.extMap ∘ L4i) :=
          Filter.eventually_of_mem (ho.mem_nhds (by simpa [handleToEuc4] using h)) hEm_in
        change Function.Bijective (fderiv ℝ (chartAt Euc4 (E_m (handleToEuc4 p)) ∘ E_m) (handleToEuc4 p))
        rw [(hev.fun_comp (chartAt Euc4 (E_m (handleToEuc4 p)))).fderiv_eq, hev.eq_of_nhds]
        let p' : StandardHandle := (⟨r_h⁻¹ • (p.1.1 - y_D), hsc_cl p.1.1 h.le⟩, p.2)
        have hp' : L4i (handleToEuc4 p) = handleToEuc4 p' := by
          dsimp only [L4i, p', handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact swarmW04D_bij_comp D_m_loc.contMDiff_extMap.contMDiffAt (by rw [hp']; exact hDml_bij p')
          (hL4i_cd.differentiable (by simp) _) (swarmV5FinalM3_bij_fderiv_of_inv hL4i_cd hL4_cd hL4_ri _)
      · push Not at h
        have hws : ‖p.2.1‖ ^ 2 < 3 / 2 := by nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]
        have ho : IsOpen ({q : Euc4 | r_h * r_supp_loc < ‖(euc4ToEuc2Prod q).1 - y_D‖} ∩
            {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ ^ 2 < 3 / 2}) :=
          (isOpen_lt continuous_const ((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm).inter
            (isOpen_lt ((continuous_snd.comp euc4ProdCLE.continuous).norm.pow 2) continuous_const)
        have hev : E_m =ᶠ[𝓝 (handleToEuc4 p)] D_th.extMap :=
          Filter.eventually_of_mem (ho.mem_nhds ⟨by simpa [handleToEuc4] using (by nlinarith : r_h * r_supp_loc < ‖p.1.1 - y_D‖),
            by simpa [handleToEuc4] using hws⟩) fun q hq => by
            rw [hEm_out q hq.1.le, swarmW07SqWide_eq_self hq.2.le, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
        change Function.Bijective (fderiv ℝ (chartAt Euc4 (E_m (handleToEuc4 p)) ∘ E_m) (handleToEuc4 p))
        rw [(hev.fun_comp (chartAt Euc4 (E_m (handleToEuc4 p)))).fderiv_eq, hev.eq_of_nhds]
        exact hDth_bij p⟩
  ext x
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  change E_m (handleToEuc4 p0) = D_th.framing p0
  by_cases h : ‖x.1 - y_D‖ < r_h
  · rw [hEm_hdl_in p0 h]
    change D_m_loc.core ⟨r_h⁻¹ • (x.1 - y_D), hsc_cl x.1 h.le⟩ = D_th.core x
    rw [hcore_eq]; congr 1; apply Subtype.ext
    change y_D + r_h • (r_h⁻¹ • (x.1 - y_D)) = x.1
    rw [smul_smul, mul_inv_cancel₀ hrh_pos.ne', one_smul, add_sub_cancel]
  · push Not at h; exact hEm_hdl_out p0 (by nlinarith)

end LocalThinAndGlue

end Poincare4DModern.Core
