import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorMaster4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_PushDownCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4c): Base-Tubing Preparation Helpers
(`OAI_SwarmP1BDirect_Step1_BaseTubePrep4D`)

Provides the exact geometric building blocks shared by both Lemma 17.4 (cap-to-cap base tubing)
and Lemma 17.5 (embedded-cap-to-grope base tubing):
1. `step1_discAuto_tgReflX`: wraps the 2D coordinate reflection `tgReflX2D b` as a `DiscAuto2D`.
2. `step1_cap_scaleNormal`: smooth boundary-fixing normal fiber rescaling `(u, v) ↦ (u, s u • v)`
   for any smooth `s : Euc2 → (0, 1]` equal to `1` near `∂D²`, specializing immediately to both
   interior thinning (`step1_cap_thinInterior`) and multi-puncture local normal scaling
   (`step1_cap_multiLocalNormalScale`).
3. `step1_meridAnnulus_glue_cap` & `step1_meridAnnulus_glue_grope`: radially inverts and untwists
   the punctured embedded meridian annulus `D_merid \ B(0, r)` to match `exists_matched_tubeNeck4D_disj`
   (for arbitrary `(b_q, sgnV1, r, ρ)`) at the inner tube seam `‖w‖ = 1/2` and glue smoothly to
   `Δ` (via `glueCapsIntoPuncturedBase4D`) or `T` (via `attachHeightAGropesToBase`) at `‖u‖ = 1`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — `DiscAuto2D` Wrapper for `tgReflX2D` -/

section DiscAutoRefl

/-- `tgReflX2D b` wrapped as a `DiscAuto2D` so `SmoothCap4D.reparamDiscAuto` and
`SmoothModelGrope4D.reparamDiscAuto` apply directly. -/
def step1_discAuto_tgReflX (b : Bool) : DiscAuto2D where
  toFun := tgReflX2D b
  invFun := tgReflX2D b
  contDiffOn_toFun := (tgReflX2D b).contDiff.contDiffOn
  contDiffOn_invFun := (tgReflX2D b).contDiff.contDiffOn
  left_inv := fun u _ => tgReflX2D_invol b u
  right_inv := fun z _ => tgReflX2D_invol b z
  norm_le_one_iff := fun u _ => by rw [tgReflX2D_norm]
  norm_lt_one_iff := fun u _ => by rw [tgReflX2D_norm]
  inv_norm_le_one := fun z hz => by rw [tgReflX2D_norm]; exact hz
  preimage_ball := fun {c r} hr hcr => by
    refine ⟨tgReflX2D b c, r, hr, by rw [tgReflX2D_norm]; linarith, fun u _ => ?_⟩
    have hnorm : ‖tgReflX2D b u - c‖ = ‖u - tgReflX2D b c‖ := by
      calc ‖tgReflX2D b u - c‖ = ‖tgReflX2D b (u - tgReflX2D b c)‖ := by
              rw [map_sub, tgReflX2D_invol]
        _ = ‖u - tgReflX2D b c‖ := tgReflX2D_norm b _
    rw [hnorm]; exact ⟨Iff.rfl, Iff.rfl⟩

end DiscAutoRefl

/-! ## Section 2 — Boundary-Fixing Smooth Normal-Fiber Rescaling on `SmoothCap4D` -/

section CapScaleNormal

/-- Smooth boundary-fixing normal rescaling `(u, v) ↦ (u, s u • v)` of a `SmoothCap4D b`,
preserving `b`, `core`, `range ⊆`, `open ⊆`, and `InjOn` (if embedded). -/
def step1_cap_scaleNormal
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1) :
    SmoothCap4D b := by
  let σ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let σinv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (s (euc4ToEuc2Prod w).1)⁻¹ • (euc4ToEuc2Prod w).2)
  have hσ_cd : ContDiff ℝ ∞ σ :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((hs_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hσinv_cd : ContDiff ℝ ∞ σinv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hs_cd.comp euc4FstCLM.contDiff).inv fun z => (hs_pos _).ne').smul euc4SndCLM.contDiff))
  have hσ_left : ∀ z : Euc4, σinv (σ z) = z := fun z => by
    unfold σinv σ
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ (hs_pos _).ne', one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hσ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ σ z) := fun z => by
    have hcomp : σinv ∘ σ = id := funext hσ_left
    have hfd : (fderiv ℝ σinv (σ z)).comp (fderiv ℝ σ z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hσinv_cd.differentiable (by simp) _) (hσ_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ σ z) := fun x y h => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
      nlinarith only [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hmapH_eq : ∀ p : StandardHandle, σ (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    simp [σ, handleToEuc4, mapH]
  have hmapH_cont : Continuous mapH :=
    continuous_fst.prodMk (((hs_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [mapH] using congrArg Prod.fst h
    have h2 : s p₁.1.1 • p₁.2.1 = s p₂.1.1 • p₂.2.1 := by simpa [mapH] using congrArg (fun q : StandardHandle => (q.2 : Euc2)) h
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hs_pos p₂.1.1).ne' h2))
  exact
    { disc :=
        { framing := C.disc.framing.comp ⟨mapH, hmapH_cont⟩
          agrees_boundary := fun p => by
            have h1 : mapH p.1 = p.1 := by
              refine Prod.ext rfl (Subtype.ext ?_)
              dsimp only [mapH]; rw [hs_bdy p.1.1.1 (mem_sphere_zero_iff_norm.mp p.2), one_smul]
            change C.disc.framing (mapH p.1) = b.map p
            rw [h1]; exact C.disc.agrees_boundary p
          disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
            exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hmapH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ σ
          contMDiff_extMap := C.disc.contMDiff_extMap.comp hσ_cd.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (σ (handleToEuc4 p)) = C.disc.framing (mapH p)
            rw [hmapH_eq p, C.disc.extMap_eq] }
      bij_fderiv := fun p => by
        let e := chartAt Euc4 (C.disc.extMap (σ (handleToEuc4 p)))
        have h1 : DifferentiableAt ℝ (e ∘ C.disc.extMap) (σ (handleToEuc4 p)) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.disc.extMap (σ (handleToEuc4 p))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))
          exact ((hch.comp _ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ σ (handleToEuc4 p) := (hσ_cd.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ σ) (handleToEuc4 p))
        rw [fderiv_comp (handleToEuc4 p) h1 h2]
        have hb := C.bij_fderiv (mapH p)
        rw [← hmapH_eq p] at hb
        exact hb.comp (hσ_bij (handleToEuc4 p))
      open_disj_bdy := C.open_disj_bdy.mono_left (by rintro _ ⟨p, hp, rfl⟩; exact ⟨mapH p, hp, rfl⟩) }

lemma step1_cap_scaleNormal_extMap
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1) (z : Euc4) :
    (step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy).disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)) := rfl

lemma step1_cap_scaleNormal_core
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1) (x : ClosedD2) :
    (step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy).disc.core x = C.disc.core x := by
  change C.disc.framing (x, ⟨s x.1 • (0 : Euc2), _⟩) = C.disc.framing (x, ⟨0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))

lemma step1_cap_scaleNormal_range_sub
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1) :
    Set.range (step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy).disc.framing ⊆
      Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma step1_cap_scaleNormal_open_sub
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1) :
    (step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy).disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
    nlinarith only [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩), hp, rfl⟩

lemma step1_cap_scaleNormal_injOn
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (s : Euc2 → ℝ) (hs_cd : ContDiff ℝ ∞ s)
    (hs_pos : ∀ u, 0 < s u) (hs_le1 : ∀ u, s u ≤ 1)
    (hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1)
    (hC_inj : Set.InjOn C.disc.framing Set.univ) :
    Set.InjOn (step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy).disc.framing Set.univ := by
  intro p₁ _ p₂ _ hEq
  have h1 := hC_inj (mem_univ _) (mem_univ _) hEq
  have hu : p₁.1 = p₂.1 := by simpa using congrArg Prod.fst h1
  have hv : s p₁.1.1 • p₁.2.1 = s p₂.1.1 • p₂.2.1 := by
    simpa using congrArg (fun q : StandardHandle => (q.2 : Euc2)) h1
  rw [hu] at hv
  exact Prod.ext hu (Subtype.ext (smul_right_injective Euc2 (hs_pos p₂.1.1).ne' hv))

/-- **Multi-Puncture Local Normal Scaling (`step1_cap_multiLocalNormalScale`)**:
Rescales `C` in the normal fiber so that near each of `m` pairwise-disjoint interior punctures
`(c k, r k)` (with `‖u - c k‖ ≤ (4 / 3) * r k`), `C_sc.disc.extMap (u, v) = C.disc.extMap (u, ρ k • v)`,
while fixing `∂D²` identically and preserving `core`, `range ⊆`, `open ⊆`, and embeddedness! -/
theorem step1_cap_multiLocalNormalScale
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r ρ : Fin m → ℝ)
    (hr0 : ∀ k, 0 < r k) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k ≤ 1)
    (hc_in : ∀ k, ‖c k‖ + 6 * r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => 6 * r k₁ + 6 * r k₂ < ‖c k₁ - c k₂‖) :
    ∃ C_sc : SmoothCap4D b,
      (∀ x : ClosedD2, C_sc.disc.core x = C.disc.core x) ∧
      Set.range C_sc.disc.framing ⊆ Set.range C.disc.framing ∧
      C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (Set.InjOn C.disc.framing Set.univ → Set.InjOn C_sc.disc.framing Set.univ) ∧
      (∀ (k : Fin m) (u v : Euc2), ‖u - c k‖ ≤ (4 / 3 : ℝ) * r k →
        C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ k • v))) ∧
      (∀ (u v : Euc2), (∀ k : Fin m, 6 * r k ≤ ‖u - c k‖) →
        C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v))) := by
  let s : Euc2 → ℝ := fun u => 1 - ∑ k : Fin m, (1 - ρ k) * boxBump2D (c k) (8 * r k) u
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.sub (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_boxBump2D (c k) (8 * r k)))
  have hball_disj : ∀ {k₁ k₂ : Fin m}, k₁ ≠ k₂ → ∀ u : Euc2,
      u ∈ Metric.ball (c k₁) (6 * r k₁) → u ∉ Metric.ball (c k₂) (6 * r k₂) := fun {k₁ k₂} hne u h1 h2 => by
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have htri := norm_add_le (c k₁ - u) (u - c k₂)
    rw [show c k₁ - u + (u - c k₂) = c k₁ - c k₂ by abel, norm_sub_rev (c k₁) u] at htri
    linarith [hc_disj hne]
  have hs_at : ∀ u : Euc2, (∀ k, 6 * r k ≤ ‖u - c k‖ → boxBump2D (c k) (8 * r k) u = 0) := fun u k hu =>
    boxBump2D_eq_zero_outside (by linarith [hr0 k]) (by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [hr0 k])
  have hs_pos : ∀ u : Euc2, 0 < s u := fun u => by
    by_cases hEx : ∃ k : Fin m, u ∈ Metric.ball (c k) (6 * r k)
    · obtain ⟨k, hk⟩ := hEx
      have hsum : ∑ j : Fin m, (1 - ρ j) * boxBump2D (c j) (8 * r j) u =
          (1 - ρ k) * boxBump2D (c k) (8 * r k) u :=
        Finset.sum_eq_single k (fun j _ hjk => by
          have hnot : u ∉ Metric.ball (c j) (6 * r j) := hball_disj hjk.symm u hk
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
          rw [hs_at u j hnot, mul_zero]) (fun h => absurd (Finset.mem_univ k) h)
      dsimp only [s]; rw [hsum]
      have hb := boxBump2D_bounds (c k) (8 * r k) u
      nlinarith only [hρ0 k, hρ1 k, hb.1, hb.2]
    · push Not at hEx
      have hsum : ∑ j : Fin m, (1 - ρ j) * boxBump2D (c j) (8 * r j) u = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnot := hEx j; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
          rw [hs_at u j hnot, mul_zero]
      dsimp only [s]; rw [hsum, sub_zero]; exact zero_lt_one
  have hs_le1 : ∀ u : Euc2, s u ≤ 1 := fun u => by
    have hnn : 0 ≤ ∑ j : Fin m, (1 - ρ j) * boxBump2D (c j) (8 * r j) u :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hρ1 j]) (boxBump2D_bounds _ _ _).1
    dsimp only [s]; linarith
  have hs_out : ∀ u : Euc2, (∀ k : Fin m, 6 * r k ≤ ‖u - c k‖) → s u = 1 := fun u hu => by
    have hsum : ∑ j : Fin m, (1 - ρ j) * boxBump2D (c j) (8 * r j) u = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hs_at u j (hu j), mul_zero]
    dsimp only [s]; rw [hsum, sub_zero]
  have hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1 := fun u hu =>
    hs_out u fun k => by
      have h := norm_sub_norm_le u (c k); rw [hu] at h; linarith [hc_in k]
  let C_sc := step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy
  refine ⟨C_sc,
    step1_cap_scaleNormal_core C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_range_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_open_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn C s hs_cd hs_pos hs_le1 hs_bdy, ?_, ?_⟩
  · intro k u v hu
    have hk_ball : u ∈ Metric.ball (c k) (6 * r k) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [hr0 k]
    have hsum : ∑ j : Fin m, (1 - ρ j) * boxBump2D (c j) (8 * r j) u =
        (1 - ρ k) * boxBump2D (c k) (8 * r k) u :=
      Finset.sum_eq_single k (fun j _ hjk => by
        have hnot := hball_disj hjk.symm u hk_ball
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        rw [hs_at u j hnot, mul_zero]) (fun h => absurd (Finset.mem_univ k) h)
    have h1 : boxBump2D (c k) (8 * r k) u = 1 :=
      boxBump2D_eq_one_on_core (by linarith [hr0 k]) (by linarith)
    have hsk : s u = ρ k := by dsimp only [s]; rw [hsum, h1, mul_one]; ring
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsk]
  · intro u v hu
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hs_out u hu, one_smul]

/-- **Interior Normal Thinning (`step1_cap_thinInterior`)**:
Thins `C`'s normal fiber to width `ρ ∈ (0, 1]` on `{‖u‖ ≤ 1 - δ}` while fixing `∂D²` identically! -/
theorem step1_cap_thinInterior
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ C_th : SmoothCap4D b,
      (∀ x : ClosedD2, C_th.disc.core x = C.disc.core x) ∧
      Set.range C_th.disc.framing ⊆ Set.range C.disc.framing ∧
      C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (Set.InjOn C.disc.framing Set.univ → Set.InjOn C_th.disc.framing Set.univ) ∧
      (∀ (u v : Euc2), ‖u‖ ≤ 1 - δ →
        C_th.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ • v))) := by
  let a : ℝ := (1 - δ) ^ 2
  let d : ℝ := (1 - δ / 2) ^ 2 - (1 - δ) ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith
  let s : Euc2 → ℝ := fun u => ρ + (1 - ρ) * Real.smoothTransition ((‖u‖ ^ 2 - a) / d)
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hsq_cd.sub contDiff_const).div_const d)))
  have hs_pos : ∀ u, 0 < s u := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - a) / d)
    dsimp only [s]; nlinarith
  have hs_le1 : ∀ u, s u ≤ 1 := fun u => by
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - a) / d)
    dsimp only [s]; nlinarith
  have hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s u = 1 := fun u hu => by
    have hge1 : 1 ≤ (‖u‖ ^ 2 - a) / d := by
      rw [le_div_iff₀ hd_pos, one_mul, hu]; dsimp only [a, d]; nlinarith
    dsimp only [s]; rw [Real.smoothTransition.one_of_one_le hge1]; ring
  let C_th := step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy
  refine ⟨C_th,
    step1_cap_scaleNormal_core C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_range_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_open_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn C s hs_cd hs_pos hs_le1 hs_bdy, fun u v hu => ?_⟩
  have hle0 : (‖u‖ ^ 2 - a) / d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by dsimp only [a]; nlinarith [norm_nonneg u]) hd_pos.le
  have hsu : s u = ρ := by dsimp only [s]; rw [Real.smoothTransition.zero_of_nonpos hle0, mul_zero, add_zero]
  rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsu]

end CapScaleNormal

/-! ## Section 3 — Radially Inverted & Untwisted Punctured Meridian Annulus Gluing -/

section MeridAnnulusGlue

private lemma step1_contDiff_rotAngle_pair :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) := by
  have hEq : (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) = fun p =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
          Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1] := by
    funext p; ext i; fin_cases i <;> rfl
  rw [hEq]
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hv0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p.2 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hcos.mul hv0).sub (hsin.mul hv1)
  · exact (hsin.mul hv0).add (hcos.mul hv1)

private def step1_invAnn2D (r : ℝ) (u : Euc2) : Euc2 :=
  ((1 + r - ‖u‖) * ‖u‖⁻¹) • u

private lemma step1_invAnn2D_norm {r : ℝ} {u : Euc2} (hu0 : 0 < ‖u‖) (hu1 : ‖u‖ < 1 + r) :
    ‖step1_invAnn2D r u‖ = 1 + r - ‖u‖ := by
  unfold step1_invAnn2D
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith), abs_of_pos hu0,
    mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]

private lemma step1_invAnn2D_invol {r : ℝ} {u : Euc2} (hu0 : 0 < ‖u‖) (hu1 : ‖u‖ < 1 + r) :
    step1_invAnn2D r (step1_invAnn2D r u) = u := by
  have hn := step1_invAnn2D_norm hu0 hu1
  have h1m : 0 < 1 + r - ‖u‖ := by linarith
  change ((1 + r - ‖step1_invAnn2D r u‖) * ‖step1_invAnn2D r u‖⁻¹) • step1_invAnn2D r u = u
  rw [hn]
  unfold step1_invAnn2D
  rw [smul_smul]
  have hc : (1 + r - (1 + r - ‖u‖)) * (1 + r - ‖u‖)⁻¹ * ((1 + r - ‖u‖) * ‖u‖⁻¹) = 1 := by
    field_simp [hu0.ne', h1m.ne']; ring
  rw [hc, one_smul]

private lemma step1_contDiffOn_invAnn2D (r : ℝ) :
    ContDiffOn ℝ ∞ (step1_invAnn2D r) {u : Euc2 | 0 < ‖u‖} := by
  have hnorm : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) {u : Euc2 | 0 < ‖u‖} :=
    fun u hu => (contDiffAt_norm ℝ (norm_pos_iff.mp hu)).contDiffWithinAt
  have hinv : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖⁻¹) {u : Euc2 | 0 < ‖u‖} :=
    hnorm.inv fun u hu => ne_of_gt hu
  exact ((contDiffOn_const.sub hnorm).mul hinv).smul contDiffOn_id

private def step1_meridRamp (r r_mid : ℝ) (u : Euc2) : ℝ :=
  Real.smoothTransition ((‖step1_invAnn2D r u‖ - r_mid) / ((1 - r_mid) / 2))

private def step1_meridScale (r r_mid ρ : ℝ) (u : Euc2) : ℝ :=
  ρ + (1 - ρ) * step1_meridRamp r r_mid u

private def step1_meridAngle (r r_mid : ℝ) (u : Euc2) : ℝ :=
  (1 - step1_meridRamp r r_mid u) * Real.pi

private def step1_meridOptFlip (sgnV1 : Bool) (v : Euc2) : Euc2 :=
  if sgnV1 then v else flipV2 v

private def step1_meridMap4D (b_q sgnV1 : Bool) (r r_mid ρ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4 (tgReflX2D b_q (step1_invAnn2D r u),
    step1_meridScale r r_mid ρ u • rotAngle2D (step1_meridAngle r r_mid u) (step1_meridOptFlip sgnV1 v))

private def step1_meridInv4D (b_q sgnV1 : Bool) (r r_mid ρ : ℝ) (w : Euc4) : Euc4 :=
  let u := step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)
  let v := step1_meridOptFlip sgnV1
    ((step1_meridScale r r_mid ρ u)⁻¹ • rotAngle2D (-(step1_meridAngle r r_mid u)) (euc4ToEuc2Prod w).2)
  euc2ProdToEuc4 (u, v)

private lemma step1_meridOptFlip_invol (sgnV1 : Bool) (v : Euc2) :
    step1_meridOptFlip sgnV1 (step1_meridOptFlip sgnV1 v) = v := by
  cases sgnV1 <;> simp [step1_meridOptFlip, flipV2_invol]

private lemma step1_meridOptFlip_norm (sgnV1 : Bool) (v : Euc2) :
    ‖step1_meridOptFlip sgnV1 v‖ = ‖v‖ := by
  cases sgnV1 <;> simp [step1_meridOptFlip, norm_flipV2]

private lemma step1_meridOptFlip_smul (sgnV1 : Bool) (c : ℝ) (v : Euc2) :
    step1_meridOptFlip sgnV1 (c • v) = c • step1_meridOptFlip sgnV1 v := by
  cases sgnV1
  · simp only [step1_meridOptFlip, Bool.false_eq_true, ↓reduceIte]; exact flipV2CLM.map_smul c v
  · rfl

private lemma step1_rotAngle2D_pi_optFlip (sgnV1 : Bool) (v : Euc2) :
    rotAngle2D Real.pi (step1_meridOptFlip sgnV1 (flipV2 v)) = tgReflY2D sgnV1 (tgReflX2D false v) := by
  ext i; fin_cases i <;> cases sgnV1 <;>
    simp [rotAngle2D, step1_meridOptFlip, flipV2, tgReflY2D, tgReflX2D, Real.cos_pi, Real.sin_pi]

private lemma step1_meridScale_bounds (r r_mid : ℝ) {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (u : Euc2) :
    ρ ≤ step1_meridScale r r_mid ρ u ∧ step1_meridScale r r_mid ρ u ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((‖step1_invAnn2D r u‖ - r_mid) / ((1 - r_mid) / 2))
  have h1 := Real.smoothTransition.le_one ((‖step1_invAnn2D r u‖ - r_mid) / ((1 - r_mid) / 2))
  unfold step1_meridScale step1_meridRamp; constructor <;> nlinarith

private lemma step1_meridRamp_eq_zero {r r_mid : ℝ} (hrm1 : r_mid < 1) {u : Euc2}
    (hinv : ‖step1_invAnn2D r u‖ ≤ r_mid) :
    step1_meridRamp r r_mid u = 0 := by
  unfold step1_meridRamp
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma step1_meridRamp_eq_one {r r_mid : ℝ} (hrm1 : r_mid < 1) {u : Euc2}
    (hinv : 1 - (1 - r_mid) / 2 ≤ ‖step1_invAnn2D r u‖) :
    step1_meridRamp r r_mid u = 1 := by
  unfold step1_meridRamp
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

private lemma step1_contDiffOn_rotAngle2D {f : Euc4 → ℝ} {g : Euc4 → Euc2} {U : Set Euc4}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => rotAngle2D (f z) (g z)) U := by
  have hEq : (fun z => rotAngle2D (f z) (g z)) = fun z =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (f z) * g z 0 - Real.sin (f z) * g z 1,
          Real.sin (f z) * g z 0 + Real.cos (f z) * g z 1] := by
    funext z; ext i; fin_cases i <;> rfl
  rw [hEq]
  have hcos : ContDiffOn ℝ ∞ (fun z => Real.cos (f z)) U := Real.contDiff_cos.comp_contDiffOn hf
  have hsin : ContDiffOn ℝ ∞ (fun z => Real.sin (f z)) U := Real.contDiff_sin.comp_contDiffOn hf
  have hv0 : ContDiffOn ℝ ∞ (fun z => g z 0) U := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hg
  have hv1 : ContDiffOn ℝ ∞ (fun z => g z 1) U := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hg
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hcos.mul hv0).sub (hsin.mul hv1)
  · exact (hsin.mul hv0).add (hcos.mul hv1)

private lemma step1_contDiffOn_meridRamp {r r_mid : ℝ} (hr0 : 0 < r) :
    ContDiffOn ℝ ∞ (fun z : Euc4 => step1_meridRamp r r_mid (euc4ToEuc2Prod z).1)
      {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2} := by
  let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by change 0 < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]))).comp z
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).contDiffWithinAt
  have hcd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      Real.smoothTransition (((1 + r - ‖(euc4ToEuc2Prod z).1‖) - r_mid) / ((1 - r_mid) / 2))) U :=
    Real.smoothTransition.contDiff.comp_contDiffOn (((contDiffOn_const.sub hnorm).sub contDiffOn_const).div_const _)
  refine hcd.congr fun z hz => ?_
  unfold step1_meridRamp
  rw [step1_invAnn2D_norm (by linarith [hz.1]) (by linarith [hz.2])]

private lemma step1_contDiffOn_meridMap4D (b_q sgnV1 : Bool) {r r_mid ρ : ℝ} (hr0 : 0 < r) :
    ContDiffOn ℝ ∞ (step1_meridMap4D b_q sgnV1 r r_mid ρ)
      {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2} := by
  let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
  have hinv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => step1_invAnn2D r (euc4ToEuc2Prod z).1) U :=
    (step1_contDiffOn_invAnn2D r).comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn fun z hz => by
      change 0 < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]
  have hramp_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => step1_meridRamp r r_mid (euc4ToEuc2Prod z).1) U :=
    step1_contDiffOn_meridRamp hr0
  have hsc_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => step1_meridScale r r_mid ρ (euc4ToEuc2Prod z).1) U := by
    change ContDiffOn ℝ ∞ (fun z : Euc4 => ρ + (1 - ρ) * step1_meridRamp r r_mid (euc4ToEuc2Prod z).1) U
    exact contDiffOn_const.add (contDiffOn_const.mul hramp_cd)
  have hang_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => step1_meridAngle r r_mid (euc4ToEuc2Prod z).1) U := by
    change ContDiffOn ℝ ∞ (fun z : Euc4 => (1 - step1_meridRamp r r_mid (euc4ToEuc2Prod z).1) * Real.pi) U
    exact (contDiffOn_const.sub hramp_cd).mul contDiffOn_const
  have hflip_cd : ContDiff ℝ ∞ (step1_meridOptFlip sgnV1) := by
    cases sgnV1
    · exact contDiff_flipV2
    · exact contDiff_id
  have hsnd_cd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      step1_meridScale r r_mid ρ (euc4ToEuc2Prod z).1 •
        rotAngle2D (step1_meridAngle r r_mid (euc4ToEuc2Prod z).1)
          (step1_meridOptFlip sgnV1 (euc4ToEuc2Prod z).2)) U :=
    hsc_cd.smul (step1_contDiffOn_rotAngle2D hang_cd (hflip_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).contDiffOn)
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (((tgReflX2D b_q).contDiff.comp_contDiffOn hinv_cd).prodMk hsnd_cd)

private lemma step1_contDiffOn_meridInv4D (b_q sgnV1 : Bool) {r r_mid ρ : ℝ}
    (hr0 : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ContDiffOn ℝ ∞ (step1_meridInv4D b_q sgnV1 r r_mid ρ)
      {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2} := by
  let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
  have hU_w : ∀ w ∈ U, 0 < ‖tgReflX2D b_q (euc4ToEuc2Prod w).1‖ ∧ ‖tgReflX2D b_q (euc4ToEuc2Prod w).1‖ < 1 + r := fun w hw => by
    rw [tgReflX2D_norm]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hu_cd : ContDiffOn ℝ ∞ (fun w : Euc4 => step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)) U :=
    (step1_contDiffOn_invAnn2D r).comp ((tgReflX2D b_q).contDiff.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).contDiffOn
      fun w hw => (hU_w w hw).1
  have hnorm_w : ContDiffOn ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) U := fun w hw =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by change 0 < ‖(euc4ToEuc2Prod w).1‖; linarith [hw.1]))).comp w
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).contDiffWithinAt
  have hramp_w : ContDiffOn ℝ ∞ (fun w : Euc4 =>
      step1_meridRamp r r_mid (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1))) U := by
    have hcd : ContDiffOn ℝ ∞ (fun w : Euc4 =>
        Real.smoothTransition ((‖(euc4ToEuc2Prod w).1‖ - r_mid) / ((1 - r_mid) / 2))) U :=
      Real.smoothTransition.contDiff.comp_contDiffOn ((hnorm_w.sub contDiffOn_const).div_const _)
    refine hcd.congr fun w hw => ?_
    unfold step1_meridRamp
    rw [step1_invAnn2D_invol (hU_w w hw).1 (hU_w w hw).2, tgReflX2D_norm]
  have hsc_inv : ContDiffOn ℝ ∞ (fun w : Euc4 =>
      (step1_meridScale r r_mid ρ (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)))⁻¹) U := by
    change ContDiffOn ℝ ∞ (fun w : Euc4 =>
      (ρ + (1 - ρ) * step1_meridRamp r r_mid (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)))⁻¹) U
    exact (contDiffOn_const.add (contDiffOn_const.mul hramp_w)).inv fun w _ => by
      have hge := (step1_meridScale_bounds r r_mid hρ0 hρ1 (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1))).1
      unfold step1_meridScale at hge; linarith
  have hang_neg : ContDiffOn ℝ ∞ (fun w : Euc4 =>
      -(step1_meridAngle r r_mid (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)))) U := by
    change ContDiffOn ℝ ∞ (fun w : Euc4 =>
      -((1 - step1_meridRamp r r_mid (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1))) * Real.pi)) U
    exact ((contDiffOn_const.sub hramp_w).mul contDiffOn_const).neg
  have hflip_cd : ContDiff ℝ ∞ (step1_meridOptFlip sgnV1) := by
    cases sgnV1
    · exact contDiff_flipV2
    · exact contDiff_id
  have hsnd_cd : ContDiffOn ℝ ∞ (fun w : Euc4 =>
      step1_meridOptFlip sgnV1 ((step1_meridScale r r_mid ρ (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1)))⁻¹ •
        rotAngle2D (-(step1_meridAngle r r_mid (step1_invAnn2D r (tgReflX2D b_q (euc4ToEuc2Prod w).1))))
          (euc4ToEuc2Prod w).2)) U :=
    hflip_cd.comp_contDiffOn (hsc_inv.smul (step1_contDiffOn_rotAngle2D hang_neg (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hu_cd.prodMk hsnd_cd)

private lemma step1_meridMap4D_props (b_q sgnV1 : Bool) {r r_mid ρ : ℝ}
    (hr0 : 0 < r) (_hrm : r < r_mid) (_hrm1 : r_mid < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
    IsOpen U ∧
    ContDiffOn ℝ ∞ (step1_meridMap4D b_q sgnV1 r r_mid ρ) U ∧
    (∀ z ∈ U, step1_meridInv4D b_q sgnV1 r r_mid ρ (step1_meridMap4D b_q sgnV1 r r_mid ρ z) = z) ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z)) := by
  intro U
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous)
  have hM_cd : ContDiffOn ℝ ∞ (step1_meridMap4D b_q sgnV1 r r_mid ρ) U :=
    step1_contDiffOn_meridMap4D b_q sgnV1 hr0
  have hMinv_cd : ContDiffOn ℝ ∞ (step1_meridInv4D b_q sgnV1 r r_mid ρ) U :=
    step1_contDiffOn_meridInv4D b_q sgnV1 hr0 hρ0 hρ1
  have hrot_smul (t c : ℝ) (v : Euc2) : rotAngle2D t (c • v) = c • rotAngle2D t v := by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  have hleft : ∀ z ∈ U, step1_meridInv4D b_q sgnV1 r r_mid ρ (step1_meridMap4D b_q sgnV1 r r_mid ρ z) = z := fun z hz => by
    unfold step1_meridInv4D step1_meridMap4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_invol]
    have hu_eq : step1_invAnn2D r (step1_invAnn2D r (euc4ToEuc2Prod z).1) = (euc4ToEuc2Prod z).1 :=
      step1_invAnn2D_invol (by linarith [hz.1]) (by linarith [hz.2])
    rw [hu_eq, hrot_smul, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero, smul_smul,
      inv_mul_cancel₀ (by linarith [(step1_meridScale_bounds r r_mid hρ0 hρ1 (euc4ToEuc2Prod z).1).1]),
      one_smul, step1_meridOptFlip_invol, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hM_maps : ∀ z ∈ U, step1_meridMap4D b_q sgnV1 r r_mid ρ z ∈ U := fun z hz => by
    have hn : ‖(euc4ToEuc2Prod (step1_meridMap4D b_q sgnV1 r r_mid ρ z)).1‖ = 1 + r - ‖(euc4ToEuc2Prod z).1‖ := by
      simp only [step1_meridMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
      exact step1_invAnn2D_norm (by linarith [hz.1]) (by linarith [hz.2])
    exact ⟨by rw [hn]; linarith [hz.2], by rw [hn]; linarith [hz.1]⟩
  refine ⟨hU_open, hM_cd, hleft, fun z hz => ?_⟩
  have h1 : DifferentiableAt ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z :=
    (hM_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (step1_meridInv4D b_q sgnV1 r r_mid ρ) (step1_meridMap4D b_q sgnV1 r r_mid ρ z) :=
    (hMinv_cd.contDiffAt (hU_open.mem_nhds (hM_maps z hz))).differentiableAt (by simp)
  have hev : (step1_meridInv4D b_q sgnV1 r r_mid ρ ∘ step1_meridMap4D b_q sgnV1 r r_mid ρ) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz) hleft
  have hfd : (fderiv ℝ (step1_meridInv4D b_q sgnV1 r r_mid ρ) (step1_meridMap4D b_q sgnV1 r r_mid ρ z)).comp
      (fderiv ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, h, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Punctured Meridian + Cap Gluing (`step1_meridAnnulus_glue_cap`)**:
Given an embedded meridian disc `D_merid : SmoothCap4D b_link` and a cap `Δ : SmoothCap4D b_link`
whose open interior is disjoint from `Set.range D_merid.disc.framing`, glues `Δ` onto the outer
circle of `D_merid \ B(0, r)` with exact `(b_q, sgnV1, r, ρ)` untwisting, yielding a target cap
`D_tgt : SmoothCap4D b_inner` ready for `smooth_cap_tube_into_cap`! -/
theorem step1_meridAnnulus_glue_cap
    {K : Set M} {b_link : FramedDiskBoundary M K}
    (D_merid : SmoothCap4D b_link) (hD_inj : Set.InjOn D_merid.disc.framing Set.univ)
    (Δ : SmoothCap4D b_link)
    (hΔ_open_disj : Disjoint (Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range D_merid.disc.framing))
    (b_q sgnV1 : Bool) {r r_mid ρ : ℝ}
    (hr0 : 0 < r) (hrm : r < r_mid) (hrm1 : r_mid < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_seam : Set.range b_link.map ⊆ V_amb) (hVamb_K : Disjoint V_amb K)
    (hVamb_disj_r : Disjoint V_amb (D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r})) :
    ∃ (b_inner : FramedDiskBoundary M K) (D_tgt : SmoothCap4D b_inner),
      (∀ p : attachingRegion,
        b_inner.flipV.map p =
          D_merid.disc.extMap (euc2ProdToEuc4 (r • tgReflX2D b_q p.1.1.1,
            ρ • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1)))) ∧
      Set.range D_tgt.disc.framing ⊆
        (D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
          r_mid ≤ ‖(p.1 : Euc2)‖}) ∪
        Set.range Δ.disc.framing ∪ V_amb ∧
      D_tgt.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D_merid.disc.framing '' {p : StandardHandle | (r < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
          r_mid ≤ ‖(p.1 : Euc2)‖}) ∪
        Set.range Δ.disc.framing ∪ V_amb := by
  let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
  have ⟨hU_open, hM_cd, hM_left, hM_bij⟩ := step1_meridMap4D_props b_q sgnV1 hr0 hrm hrm1 hρ0 hρ1
  let F_base : Euc4 → M := D_merid.disc.extMap ∘ step1_meridMap4D b_q sgnV1 r r_mid ρ
  let P_ann : Set StandardHandle := {p : StandardHandle | r ≤ ‖(p.1 : Euc2)‖}
  have hP_to_H : ∀ p ∈ P_ann, ∃ q : StandardHandle,
      step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p) = handleToEuc4 q ∧
      ‖(q.1 : Euc2)‖ = 1 + r - ‖(p.1 : Euc2)‖ ∧
      ‖(q.2 : Euc2)‖ = step1_meridScale r r_mid ρ p.1.1 * ‖(p.2 : Euc2)‖ := fun p hp => by
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hq1_norm : ‖tgReflX2D b_q (step1_invAnn2D r p.1.1)‖ = 1 + r - ‖(p.1 : Euc2)‖ := by
      rw [tgReflX2D_norm, step1_invAnn2D_norm (by linarith) (by linarith)]
    have hsc := step1_meridScale_bounds r r_mid hρ0 hρ1 p.1.1
    have hq2_norm : ‖step1_meridScale r r_mid ρ p.1.1 •
        rotAngle2D (step1_meridAngle r r_mid p.1.1) (step1_meridOptFlip sgnV1 p.2.1)‖ =
        step1_meridScale r r_mid ρ p.1.1 * ‖(p.2 : Euc2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hsc.1]), norm_rotAngle2D, step1_meridOptFlip_norm]
    let q : StandardHandle :=
      (⟨tgReflX2D b_q (step1_invAnn2D r p.1.1), mem_closedBall_zero_iff.mpr (by rw [hq1_norm]; linarith)⟩,
       ⟨step1_meridScale r r_mid ρ p.1.1 • rotAngle2D (step1_meridAngle r r_mid p.1.1) (step1_meridOptFlip sgnV1 p.2.1),
        mem_closedBall_zero_iff.mpr (by rw [hq2_norm]; nlinarith [hsc.1, hsc.2, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q, by simp [step1_meridMap4D, handleToEuc4, q], hq1_norm, hq2_norm⟩
  have hP_sub_U : handleToEuc4 '' P_ann ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    change r / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1 + r / 2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by linarith, by linarith [mem_closedBall_zero_iff.mp p.1.2]⟩
  have hF_inj : Set.InjOn F_base (handleToEuc4 '' P_ann) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨q₁, hq₁, -, -⟩ := hP_to_H p₁ hp₁
    obtain ⟨q₂, hq₂, -, -⟩ := hP_to_H p₂ hp₂
    change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p₁)) =
      D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p₂)) at hEq
    rw [hq₁, hq₂, D_merid.disc.extMap_eq, D_merid.disc.extMap_eq] at hEq
    have hqEq := hD_inj (mem_univ _) (mem_univ _) hEq
    have hM := hq₁.trans ((congrArg handleToEuc4 hqEq).trans hq₂.symm)
    have hL := congrArg (step1_meridInv4D b_q sgnV1 r r_mid ρ) hM
    rw [hM_left _ (hP_sub_U ⟨p₁, hp₁, rfl⟩), hM_left _ (hP_sub_U ⟨p₂, hp₂, rfl⟩)] at hL
    exact hL
  have hF_img_sub : F_base '' (handleToEuc4 '' P_ann) ⊆
      D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
        r_mid ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    obtain ⟨q, hq, hq1, hq2⟩ := hP_to_H p hp
    refine ⟨q, ?_, by change D_merid.disc.framing q = D_merid.disc.extMap (step1_meridMap4D _ _ _ _ _ _); rw [hq, D_merid.disc.extMap_eq]⟩
    by_cases hle : ‖(q.1 : Euc2)‖ ≤ r_mid
    · left
      have hr0' : step1_meridRamp r r_mid p.1.1 = 0 :=
        step1_meridRamp_eq_zero hrm1
          (by rw [step1_invAnn2D_norm (by linarith) (by linarith [mem_closedBall_zero_iff.mp p.1.2])]; linarith)
      have hsc : step1_meridScale r r_mid ρ p.1.1 = ρ := by unfold step1_meridScale; rw [hr0', mul_zero, add_zero]
      exact ⟨by linarith [mem_closedBall_zero_iff.mp p.1.2], hle,
        by rw [hq2, hsc]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    · right; linarith
  -- Build `b_inner : FramedDiskBoundary M K` from `F_base` on `attachingRegion`:
  let b_inner : FramedDiskBoundary M K :=
    { map := fun p => F_base (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => F_base (handleToEuc4 p.1)) :=
          (D_merid.disc.contMDiff_extMap.continuous.comp_continuousOn hM_cd.continuousOn).comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p =>
              hP_sub_U ⟨p.1, by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, rfl⟩
        have hinj : Function.Injective (fun p : attachingRegion => F_base (handleToEuc4 p.1)) := fun p₁ p₂ hEq => by
          have hp₁ : p₁.1 ∈ P_ann := by change r ≤ ‖(p₁.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p₁.2]; linarith
          have hp₂ : p₂.1 ∈ P_ann := by change r ≤ ‖(p₂.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p₂.2]; linarith
          exact Subtype.ext (isEmbedding_handleToEuc4.injective (hF_inj ⟨p₁.1, hp₁, rfl⟩ ⟨p₂.1, hp₂, rfl⟩ hEq))
        have : CompactSpace attachingRegion := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          exact isCompact_iff_compactSpace.mp
            ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := D_merid.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        obtain ⟨q, hq, -, -⟩ := hP_to_H p.1 (by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
        exact ⟨q, by change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]⟩) }
  have hb_inner_flipV : ∀ p : attachingRegion,
      b_inner.flipV.map p =
        D_merid.disc.extMap (euc2ProdToEuc4 (r • tgReflX2D b_q p.1.1.1,
          ρ • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1))) := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hinv : step1_invAnn2D r p.1.1.1 = r • p.1.1.1 := by
      unfold step1_invAnn2D; rw [hp1]; simp
    have hramp0 : step1_meridRamp r r_mid p.1.1.1 = 0 :=
      step1_meridRamp_eq_zero hrm1 (by rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hp1, mul_one]; exact hrm.le)
    have hsc : step1_meridScale r r_mid ρ p.1.1.1 = ρ := by unfold step1_meridScale; rw [hramp0, mul_zero, add_zero]
    have hang : step1_meridAngle r r_mid p.1.1.1 = Real.pi := by unfold step1_meridAngle; rw [hramp0, sub_zero, one_mul]
    change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 (flipVAttachingCoord p).1)) = _
    unfold step1_meridMap4D
    simp only [flipVAttachingCoord, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hinv, map_smul, hsc, hang,
      step1_rotAngle2D_pi_optFlip]
  -- Reparametrize `Δ` to match `F_base (affDisc4D 0 r (handleToEuc4 p.1))`!
  let ψ := step1_discAuto_tgReflX b_q
  let Δ₁ : SmoothCap4D ((if sgnV1 then b_link else b_link.flipV).reparamDiscAuto ψ) :=
    match sgnV1 with
    | true => Δ.reparamDiscAuto ψ
    | false => Δ.flipV.reparamDiscAuto ψ
  let b_k0 : FramedDiskBoundary M K := (if sgnV1 then b_link else b_link.flipV).reparamDiscAuto ψ
  have hb_k0_eq : ∀ p : attachingRegion, b_k0.map p = F_base (affDisc4D 0 r (handleToEuc4 p.1)) := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hru : ‖r • p.1.1.1‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hp1, mul_one]
    have hinv : step1_invAnn2D r (r • p.1.1.1) = p.1.1.1 := by
      unfold step1_invAnn2D; rw [hru, smul_smul]; field_simp [hr0.ne']; simp
    have hramp1 : step1_meridRamp r r_mid (r • p.1.1.1) = 1 :=
      step1_meridRamp_eq_one hrm1 (by rw [hinv, hp1]; linarith)
    have hsc : step1_meridScale r r_mid ρ (r • p.1.1.1) = 1 := by unfold step1_meridScale; rw [hramp1]; ring
    have hang : step1_meridAngle r r_mid (r • p.1.1.1) = 0 := by unfold step1_meridAngle; rw [hramp1]; ring
    have hF_eval : F_base (affDisc4D 0 r (handleToEuc4 p.1)) =
        D_merid.disc.extMap (euc2ProdToEuc4 (tgReflX2D b_q p.1.1.1, step1_meridOptFlip sgnV1 p.1.2.1)) := by
      change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (euc2ProdToEuc4 (0 + r • p.1.1.1, p.1.2.1))) = _
      unfold step1_meridMap4D
      simp only [zero_add, euc4ToEuc2Prod_euc2ProdToEuc4, hinv, hsc, hang, rotAngle2D_zero, one_smul]
    rw [hF_eval]
    cases sgnV1
    · change b_link.map (flipVAttachingCoord (ψ.attachingCoord p)) = _
      rw [← D_merid.disc.agrees_boundary, ← D_merid.disc.extMap_eq]
      rfl
    · change b_link.map (ψ.attachingCoord p) = _
      rw [← D_merid.disc.agrees_boundary, ← D_merid.disc.extMap_eq]
      rfl
  have hΔ₁_rng : Set.range Δ₁.disc.framing = Set.range Δ.disc.framing := by
    cases sgnV1
    · exact (SmoothCap4D.reparamDiscAuto_range_eq _ _).trans (SmoothCap4D.flipV_range_eq Δ)
    · exact SmoothCap4D.reparamDiscAuto_range_eq _ _
  have hΔ₁_open : Δ₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    cases sgnV1
    · exact (SmoothCap4D.reparamDiscAuto_open_eq _ _).trans (SmoothCap4D.flipV_open_eq Δ)
    · exact SmoothCap4D.reparamDiscAuto_open_eq _ _
  have hbk0_rng : Set.range b_k0.map = Set.range b_link.map := by
    cases sgnV1
    · exact (FramedDiskBoundary.range_reparamDiscAuto _ _).trans (FramedDiskBoundary.range_flipV b_link)
    · exact FramedDiskBoundary.range_reparamDiscAuto _ _
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := D_merid.exists_open_bij_nhds
  let U_base : Set Euc4 := U ∩ step1_meridMap4D b_q sgnV1 r r_mid ρ ⁻¹' U_bij
  have hUbase_open : IsOpen U_base := hM_cd.continuousOn.isOpen_inter_preimage hU_open hUbij_open
  have hP_sub_Ubase : handleToEuc4 '' P_ann ⊆ U_base := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, -, -⟩ := hP_to_H p hp
    exact ⟨hP_sub_U ⟨p, hp, rfl⟩, by change step1_meridMap4D _ _ _ _ _ _ ∈ U_bij; rw [hq]; exact hUbij_sub ⟨q, trivial, rfl⟩⟩
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base :=
    D_merid.disc.contMDiff_extMap.comp_contMDiffOn (hM_cd.mono inter_subset_left).contMDiffOn
  have hF_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    let w := step1_meridMap4D b_q sgnV1 r r_mid ρ z
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (D_merid.disc.extMap w) ∘ D_merid.disc.extMap) w := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (D_merid.disc.extMap w)) (D_merid.disc.extMap w) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (D_merid.disc.extMap w)).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp w D_merid.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z :=
      ((hM_cd.contDiffAt (hU_open.mem_nhds hz.1)).differentiableAt (by simp))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D_merid.disc.extMap w) ∘ D_merid.disc.extMap) ∘
      step1_meridMap4D b_q sgnV1 r r_mid ρ) z)
    rw [fderiv_comp z h1 h2]
    exact (hUbij w hz.2).comp (hM_bij z hz.1)
  have hF_K : Disjoint (F_base '' (handleToEuc4 '' P_ann)) K :=
    D_merid.disc.disjoint_K.mono_left (hF_img_sub.trans (image_subset_range _ _))
  have hb_inner_sub_r : Set.range b_inner.map ⊆ D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r} := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hq1, -⟩ := hP_to_H p.1 (by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    refine ⟨q, ?_, by change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]⟩
    change ‖(q.1 : Euc2)‖ ≤ r; rw [hq1, mem_sphere_zero_iff_norm.mp p.2]; linarith
  have hP_eq : {p : StandardHandle | ∀ _ : Fin 1, r ≤ ‖(p.1 : Euc2) - 0‖} = P_ann := by
    ext p; simp [P_ann]
  obtain ⟨D_tgt, -, -, -, -, hDtgt_rng⟩ := glueCapsIntoPuncturedBase4D
    (b := b_inner) (m := 1) (fun _ => (0 : Euc2)) (fun _ => r)
    (fun _ => hr0) (fun _ => by simp; linarith) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    F_base U_base hUbase_open hF_cd hF_bij
    (by rwa [hP_eq]) (by rwa [hP_eq]) (by rwa [hP_eq]) (fun _ => rfl)
    (fun _ => b_k0) (fun _ p => hb_k0_eq p) (fun _ => Δ₁)
    (fun _ => by rw [hΔ₁_open, hP_eq]; exact hΔ_open_disj.mono_right (hF_img_sub.trans (image_subset_range _ _)))
    V_amb hVamb_open (fun _ => hbk0_rng.symm ▸ hVamb_seam) hVamb_K
    (hVamb_disj_r.mono_right hb_inner_sub_r)
  have hDtgt_rng' : Set.range D_tgt.disc.framing ⊆
      (D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
        r_mid ≤ ‖(p.1 : Euc2)‖}) ∪
      Set.range Δ.disc.framing ∪ V_amb := by
    refine hDtgt_rng.trans (union_subset (union_subset ?_ ?_) subset_union_right)
    · rw [hP_eq]; exact hF_img_sub.trans (subset_union_left.trans subset_union_left)
    · exact iUnion_subset fun _ => hΔ₁_rng.le.trans (subset_union_right.trans subset_union_left)
  refine ⟨b_inner, D_tgt, hb_inner_flipV, hDtgt_rng', ?_⟩
  rintro y ⟨p, hp, rfl⟩
  have hnot_b : D_tgt.disc.framing p ∉ Set.range b_inner.map :=
    Set.disjoint_left.mp D_tgt.open_disj_bdy ⟨p, hp, rfl⟩
  rcases hDtgt_rng ⟨p, rfl⟩ with (hyF | hyΔ) | hyV
  · rw [hP_eq] at hyF
    rcases hyF with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    have hs_lt : ‖(s.1 : Euc2)‖ < 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp s.1.2) with hlt | heq
      · exact hlt
      · exact absurd ⟨⟨s, mem_sphere_zero_iff_norm.mpr heq⟩, hEq⟩ hnot_b
    obtain ⟨q, hq, hq1, hq2⟩ := hP_to_H s hs
    have hyq : D_merid.disc.framing q = D_tgt.disc.framing p := by
      rw [← hEq]; change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]
    left; left; refine ⟨q, ?_, hyq⟩
    by_cases hle : ‖(q.1 : Euc2)‖ ≤ r_mid
    · left
      have hr0' : step1_meridRamp r r_mid s.1.1 = 0 :=
        step1_meridRamp_eq_zero hrm1
          (by rw [step1_invAnn2D_norm (by linarith [show r ≤ ‖(s.1 : Euc2)‖ from hs]) (by linarith)]; linarith)
      have hsc : step1_meridScale r r_mid ρ s.1.1 = ρ := by unfold step1_meridScale; rw [hr0', mul_zero, add_zero]
      exact ⟨by linarith, hle, by rw [hq2, hsc]; nlinarith [mem_closedBall_zero_iff.mp s.2.2]⟩
    · right; linarith
  · rcases mem_iUnion.mp hyΔ with ⟨_, h⟩; rw [hΔ₁_rng] at h; exact Or.inl (Or.inr h)
  · exact Or.inr hyV

/-- **Punctured Meridian + Height-`(a+1)` Grope Gluing (`step1_meridAnnulus_glue_grope`)**:
Exact grope counterpart of `step1_meridAnnulus_glue_cap`: glues `T : SmoothModelGrope4D b_link (a + 1)`
onto the outer circle of `D_merid \ B(0, r)` with exact `(b_q, sgnV1, r, ρ)` untwisting via
`attachHeightAGropesToBase`, yielding `G_merid : SmoothModelGrope4D b_inner (a + 1)` ready for
`smooth_cap_tube_into_gropes`! -/
theorem step1_meridAnnulus_glue_grope
    {K : Set M} {b_link : FramedDiskBoundary M K} {a : ℕ}
    (D_merid : SmoothCap4D b_link) (hD_inj : Set.InjOn D_merid.disc.framing Set.univ)
    (T : SmoothModelGrope4D b_link (a + 1))
    (hT_inter_D : SmoothModelGrope4D.bodyCarrier T ∩ Set.range D_merid.disc.framing = Set.range b_link.map)
    (hT_open_disj_D : Disjoint (SmoothModelGrope4D.openCapsCarrier T) (Set.range D_merid.disc.framing))
    (b_q sgnV1 : Bool) {r r_mid ρ : ℝ}
    (hr0 : 0 < r) (hrm : r < r_mid) (hrm1 : r_mid < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_seam : Set.range b_link.map ⊆ V_amb) (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier T))
    (hVamb_disj_r : Disjoint V_amb (D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r})) :
    ∃ (b_inner : FramedDiskBoundary M K) (G_merid : SmoothModelGrope4D b_inner (a + 1)),
      (∀ p : attachingRegion,
        b_inner.flipV.map p =
          D_merid.disc.extMap (euc2ProdToEuc4 (r • tgReflX2D b_q p.1.1.1,
            ρ • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1)))) ∧
      SmoothModelGrope4D.bodyCarrier G_merid ⊆
        (D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
          r_mid ≤ ‖(p.1 : Euc2)‖}) ∪
        SmoothModelGrope4D.bodyCarrier T ∪ V_amb ∧
      SmoothModelGrope4D.bodyCarrier G_merid ∩
        (D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r}) = Set.range b_inner.map ∧
      SmoothModelGrope4D.capsCarrier G_merid = SmoothModelGrope4D.capsCarrier T ∧
      SmoothModelGrope4D.openCapsCarrier G_merid = SmoothModelGrope4D.openCapsCarrier T := by
  let U : Set Euc4 := {z : Euc4 | r / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + r / 2}
  have ⟨hU_open, hM_cd, hM_left, hM_bij⟩ := step1_meridMap4D_props b_q sgnV1 hr0 hrm hrm1 hρ0 hρ1
  let F_base : Euc4 → M := D_merid.disc.extMap ∘ step1_meridMap4D b_q sgnV1 r r_mid ρ
  let P_ann : Set StandardHandle := {p : StandardHandle | r ≤ ‖(p.1 : Euc2)‖}
  have hP_to_H : ∀ p ∈ P_ann, ∃ q : StandardHandle,
      step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p) = handleToEuc4 q ∧
      ‖(q.1 : Euc2)‖ = 1 + r - ‖(p.1 : Euc2)‖ ∧
      ‖(q.2 : Euc2)‖ = step1_meridScale r r_mid ρ p.1.1 * ‖(p.2 : Euc2)‖ := fun p hp => by
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hq1_norm : ‖tgReflX2D b_q (step1_invAnn2D r p.1.1)‖ = 1 + r - ‖(p.1 : Euc2)‖ := by
      rw [tgReflX2D_norm, step1_invAnn2D_norm (by linarith) (by linarith)]
    have hsc := step1_meridScale_bounds r r_mid hρ0 hρ1 p.1.1
    have hq2_norm : ‖step1_meridScale r r_mid ρ p.1.1 •
        rotAngle2D (step1_meridAngle r r_mid p.1.1) (step1_meridOptFlip sgnV1 p.2.1)‖ =
        step1_meridScale r r_mid ρ p.1.1 * ‖(p.2 : Euc2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hsc.1]), norm_rotAngle2D, step1_meridOptFlip_norm]
    let q : StandardHandle :=
      (⟨tgReflX2D b_q (step1_invAnn2D r p.1.1), mem_closedBall_zero_iff.mpr (by rw [hq1_norm]; linarith)⟩,
       ⟨step1_meridScale r r_mid ρ p.1.1 • rotAngle2D (step1_meridAngle r r_mid p.1.1) (step1_meridOptFlip sgnV1 p.2.1),
        mem_closedBall_zero_iff.mpr (by rw [hq2_norm]; nlinarith [hsc.1, hsc.2, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q, by simp [step1_meridMap4D, handleToEuc4, q], hq1_norm, hq2_norm⟩
  have hP_sub_U : handleToEuc4 '' P_ann ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    change r / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1 + r / 2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by linarith, by linarith [mem_closedBall_zero_iff.mp p.1.2]⟩
  have hF_inj : Set.InjOn F_base (handleToEuc4 '' P_ann) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨q₁, hq₁, -, -⟩ := hP_to_H p₁ hp₁
    obtain ⟨q₂, hq₂, -, -⟩ := hP_to_H p₂ hp₂
    change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p₁)) =
      D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 p₂)) at hEq
    rw [hq₁, hq₂, D_merid.disc.extMap_eq, D_merid.disc.extMap_eq] at hEq
    have hqEq := hD_inj (mem_univ _) (mem_univ _) hEq
    have hM := hq₁.trans ((congrArg handleToEuc4 hqEq).trans hq₂.symm)
    have hL := congrArg (step1_meridInv4D b_q sgnV1 r r_mid ρ) hM
    rw [hM_left _ (hP_sub_U ⟨p₁, hp₁, rfl⟩), hM_left _ (hP_sub_U ⟨p₂, hp₂, rfl⟩)] at hL
    exact hL
  have hF_img_sub : F_base '' (handleToEuc4 '' P_ann) ⊆
      D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
        r_mid ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp_ge : r ≤ ‖(p.1 : Euc2)‖ := hp
    obtain ⟨q, hq, hq1, hq2⟩ := hP_to_H p hp
    refine ⟨q, ?_, by change D_merid.disc.framing q = D_merid.disc.extMap (step1_meridMap4D _ _ _ _ _ _); rw [hq, D_merid.disc.extMap_eq]⟩
    by_cases hle : ‖(q.1 : Euc2)‖ ≤ r_mid
    · left
      have hr0' : step1_meridRamp r r_mid p.1.1 = 0 :=
        step1_meridRamp_eq_zero hrm1
          (by rw [step1_invAnn2D_norm (by linarith) (by linarith [mem_closedBall_zero_iff.mp p.1.2])]; linarith)
      have hsc : step1_meridScale r r_mid ρ p.1.1 = ρ := by unfold step1_meridScale; rw [hr0', mul_zero, add_zero]
      exact ⟨by linarith [mem_closedBall_zero_iff.mp p.1.2], hle,
        by rw [hq2, hsc]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    · right; linarith
  let b_inner : FramedDiskBoundary M K :=
    { map := fun p => F_base (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => F_base (handleToEuc4 p.1)) :=
          (D_merid.disc.contMDiff_extMap.continuous.comp_continuousOn hM_cd.continuousOn).comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p =>
              hP_sub_U ⟨p.1, by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, rfl⟩
        have hinj : Function.Injective (fun p : attachingRegion => F_base (handleToEuc4 p.1)) := fun p₁ p₂ hEq => by
          have hp₁ : p₁.1 ∈ P_ann := by change r ≤ ‖(p₁.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p₁.2]; linarith
          have hp₂ : p₂.1 ∈ P_ann := by change r ≤ ‖(p₂.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p₂.2]; linarith
          exact Subtype.ext (isEmbedding_handleToEuc4.injective (hF_inj ⟨p₁.1, hp₁, rfl⟩ ⟨p₂.1, hp₂, rfl⟩ hEq))
        have : CompactSpace attachingRegion := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          exact isCompact_iff_compactSpace.mp
            ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := D_merid.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        obtain ⟨q, hq, -, -⟩ := hP_to_H p.1 (by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
        exact ⟨q, by change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]⟩) }
  have hb_inner_flipV : ∀ p : attachingRegion,
      b_inner.flipV.map p =
        D_merid.disc.extMap (euc2ProdToEuc4 (r • tgReflX2D b_q p.1.1.1,
          ρ • tgReflY2D sgnV1 (tgReflX2D false p.1.2.1))) := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hinv : step1_invAnn2D r p.1.1.1 = r • p.1.1.1 := by unfold step1_invAnn2D; rw [hp1]; simp
    have hramp0 : step1_meridRamp r r_mid p.1.1.1 = 0 :=
      step1_meridRamp_eq_zero hrm1
        (by rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hp1, mul_one]; exact hrm.le)
    have hsc : step1_meridScale r r_mid ρ p.1.1.1 = ρ := by unfold step1_meridScale; rw [hramp0, mul_zero, add_zero]
    have hang : step1_meridAngle r r_mid p.1.1.1 = Real.pi := by unfold step1_meridAngle; rw [hramp0, sub_zero, one_mul]
    change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (handleToEuc4 (flipVAttachingCoord p).1)) = _
    unfold step1_meridMap4D
    simp only [flipVAttachingCoord, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hinv, map_smul, hsc, hang,
      step1_rotAngle2D_pi_optFlip]
  let ψ := step1_discAuto_tgReflX b_q
  let b_k0 : FramedDiskBoundary M K := (if sgnV1 then b_link else b_link.flipV).reparamDiscAuto ψ
  have hb_k0_eq : ∀ p : attachingRegion, b_k0.map p = F_base (affDisc4D 0 r (handleToEuc4 p.1)) := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hru : ‖r • p.1.1.1‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hp1, mul_one]
    have hinv : step1_invAnn2D r (r • p.1.1.1) = p.1.1.1 := by
      unfold step1_invAnn2D; rw [hru, smul_smul]; field_simp [hr0.ne']; simp
    have hramp1 : step1_meridRamp r r_mid (r • p.1.1.1) = 1 :=
      step1_meridRamp_eq_one hrm1 (by rw [hinv, hp1]; linarith)
    have hsc : step1_meridScale r r_mid ρ (r • p.1.1.1) = 1 := by unfold step1_meridScale; rw [hramp1]; ring
    have hang : step1_meridAngle r r_mid (r • p.1.1.1) = 0 := by unfold step1_meridAngle; rw [hramp1]; ring
    have hF_eval : F_base (affDisc4D 0 r (handleToEuc4 p.1)) =
        D_merid.disc.extMap (euc2ProdToEuc4 (tgReflX2D b_q p.1.1.1, step1_meridOptFlip sgnV1 p.1.2.1)) := by
      change D_merid.disc.extMap (step1_meridMap4D b_q sgnV1 r r_mid ρ (euc2ProdToEuc4 (0 + r • p.1.1.1, p.1.2.1))) = _
      unfold step1_meridMap4D
      simp only [zero_add, euc4ToEuc2Prod_euc2ProdToEuc4, hinv, hsc, hang, rotAngle2D_zero, one_smul]
    rw [hF_eval]
    cases sgnV1
    · change b_link.map (flipVAttachingCoord (ψ.attachingCoord p)) = _
      rw [← D_merid.disc.agrees_boundary, ← D_merid.disc.extMap_eq]; rfl
    · change b_link.map (ψ.attachingCoord p) = _
      rw [← D_merid.disc.agrees_boundary, ← D_merid.disc.extMap_eq]; rfl
  have hbk0_rng : Set.range b_k0.map = Set.range b_link.map := by
    cases sgnV1
    · exact (FramedDiskBoundary.range_reparamDiscAuto _ _).trans (FramedDiskBoundary.range_flipV b_link)
    · exact FramedDiskBoundary.range_reparamDiscAuto _ _
  have hT_reparam : ∃ T₁ : SmoothModelGrope4D b_k0 (a + 1),
      SmoothModelGrope4D.bodyCarrier T₁ = SmoothModelGrope4D.bodyCarrier T ∧
      SmoothModelGrope4D.capsCarrier T₁ = SmoothModelGrope4D.capsCarrier T ∧
      SmoothModelGrope4D.openCapsCarrier T₁ = SmoothModelGrope4D.openCapsCarrier T := by
    cases sgnV1
    · obtain ⟨Tf, hf1, hf2, hf3⟩ := SmoothModelGrope4D.flipV T
      obtain ⟨Tr, hr1, hr2, hr3⟩ := SmoothModelGrope4D.reparamDiscAuto Tf ψ
      exact ⟨Tr, hr1.trans hf1, hr2.trans hf2, hr3.trans hf3⟩
    · obtain ⟨Tr, hr1, hr2, hr3⟩ := SmoothModelGrope4D.reparamDiscAuto T ψ
      exact ⟨Tr, hr1, hr2, hr3⟩
  obtain ⟨T₁, hT₁_body, hT₁_caps, hT₁_open⟩ := hT_reparam
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := D_merid.exists_open_bij_nhds
  let U_base : Set Euc4 := U ∩ step1_meridMap4D b_q sgnV1 r r_mid ρ ⁻¹' U_bij
  have hUbase_open : IsOpen U_base := hM_cd.continuousOn.isOpen_inter_preimage hU_open hUbij_open
  have hP_sub_Ubase : handleToEuc4 '' P_ann ⊆ U_base := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, -, -⟩ := hP_to_H p hp
    exact ⟨hP_sub_U ⟨p, hp, rfl⟩, by change step1_meridMap4D _ _ _ _ _ _ ∈ U_bij; rw [hq]; exact hUbij_sub ⟨q, trivial, rfl⟩⟩
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base :=
    D_merid.disc.contMDiff_extMap.comp_contMDiffOn (hM_cd.mono inter_subset_left).contMDiffOn
  have hF_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := fun z hz => by
    let w := step1_meridMap4D b_q sgnV1 r r_mid ρ z
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (D_merid.disc.extMap w) ∘ D_merid.disc.extMap) w := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (D_merid.disc.extMap w)) (D_merid.disc.extMap w) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (D_merid.disc.extMap w)).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp w D_merid.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (step1_meridMap4D b_q sgnV1 r r_mid ρ) z :=
      (hM_cd.contDiffAt (hU_open.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D_merid.disc.extMap w) ∘ D_merid.disc.extMap) ∘
      step1_meridMap4D b_q sgnV1 r r_mid ρ) z)
    rw [fderiv_comp z h1 h2]
    exact (hUbij w hz.2).comp (hM_bij z hz.1)
  have hP_eq : {p : StandardHandle | ∀ _ : Fin 1, r ≤ ‖(p.1 : Euc2) - 0‖} = P_ann := by
    ext p; simp [P_ann]
  have hT₁_inter_F : SmoothModelGrope4D.bodyCarrier T₁ ∩ (F_base '' (handleToEuc4 '' P_ann)) = Set.range b_k0.map := by
    apply Subset.antisymm
    · rintro y ⟨hyT, hyF⟩
      rw [hT₁_body] at hyT
      have hyD : y ∈ Set.range D_merid.disc.framing := (hF_img_sub.trans (image_subset_range _ _)) hyF
      rw [hbk0_rng]; exact hT_inter_D ▸ ⟨hyT, hyD⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨?_, ⟨affDisc4D 0 r (handleToEuc4 p.1), ?_, (hb_k0_eq p).symm⟩⟩
      · exact Or.inl (Or.inl (by
          rw [T₁.stage.thickening_eq]
          exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun l => by
            by_contra hlt; push Not at hlt
            have := punctureBall_norm_lt_quarter T₁.stage.genus_pos l hlt.le
            rw [mem_sphere_zero_iff_norm.mp p.2] at this; linarith, rfl⟩, T₁.stage.agrees_b p⟩))
      · have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hru : ‖r • p.1.1.1‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hp1, mul_one]
        refine ⟨(⟨r • p.1.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.1.2), ?_, ?_⟩
        · change r ≤ ‖r • p.1.1.1‖; linarith
        · simp [affDisc4D, handleToEuc4]
  obtain ⟨G_merid, hGm_body, hGm_caps, hGm_open⟩ := attachHeightAGropesToBase
    (b := b_inner) (a := a) (m := 1) le_rfl (fun _ => (0 : Euc2)) (fun _ => r)
    (fun _ => hr0) (fun _ => by simp; linarith) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    F_base U_base hUbase_open hF_cd hF_bij
    (by rwa [hP_eq]) (by rwa [hP_eq])
    (by rw [hP_eq]; exact D_merid.disc.disjoint_K.mono_left (hF_img_sub.trans (image_subset_range _ _)))
    (fun _ => rfl) (fun _ => b_k0) (fun _ p => hb_k0_eq p) (fun _ => T₁)
    (fun _ => by rw [hP_eq]; exact hT₁_inter_F)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => by rw [hT₁_open, hP_eq]; exact hT_open_disj_D.mono_right (hF_img_sub.trans (image_subset_range _ _)))
    (fun _ _ => by rw [hT₁_open, hT₁_body]; exact step1_grope_openCaps_disj_body T)
    V_amb hVamb_open (fun _ => hbk0_rng.symm ▸ hVamb_seam) hVamb_K
    (fun _ => hT₁_open.symm ▸ hVamb_openCaps)
  have hGm_body' : SmoothModelGrope4D.bodyCarrier G_merid ⊆
      (D_merid.disc.framing '' {p : StandardHandle | (r ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid ∧ ‖(p.2 : Euc2)‖ ≤ ρ) ∨
        r_mid ≤ ‖(p.1 : Euc2)‖}) ∪
      SmoothModelGrope4D.bodyCarrier T ∪ V_amb := by
    refine hGm_body.trans (union_subset (union_subset ?_ ?_) subset_union_right)
    · rw [hP_eq]; exact hF_img_sub.trans (subset_union_left.trans subset_union_left)
    · exact iUnion_subset fun _ => hT₁_body.le.trans (subset_union_right.trans subset_union_left)
  have hGm_inter_r : SmoothModelGrope4D.bodyCarrier G_merid ∩
      (D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r}) = Set.range b_inner.map := by
    apply Subset.antisymm
    · rintro y ⟨hyG, ⟨q₀, hq₀_le, rfl⟩⟩
      rcases hGm_body hyG with (hyF | hyT) | hyV
      · rw [hP_eq] at hyF
        rcases hyF with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
        obtain ⟨q, hq, hq1, -⟩ := hP_to_H s hs
        have hEqD : D_merid.disc.framing q = D_merid.disc.framing q₀ := by
          rw [← hEq]; change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]
        have hqq := hD_inj (mem_univ _) (mem_univ _) hEqD
        have hs1 : ‖(s.1 : Euc2)‖ = 1 := by
          have : ‖(q.1 : Euc2)‖ ≤ r := hqq ▸ hq₀_le
          linarith [mem_closedBall_zero_iff.mp s.1.2]
        exact ⟨⟨s, mem_sphere_zero_iff_norm.mpr hs1⟩, hEq⟩
      · rcases mem_iUnion.mp hyT with ⟨_, hyT1⟩; rw [hT₁_body] at hyT1
        have hyb : D_merid.disc.framing q₀ ∈ Set.range b_link.map := hT_inter_D ▸ ⟨hyT1, ⟨q₀, rfl⟩⟩
        rcases hyb with ⟨r_att, hr⟩
        rw [← D_merid.disc.agrees_boundary r_att] at hr
        have hEq := hD_inj (mem_univ _) (mem_univ _) hr
        have h1 : ‖(r_att.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp r_att.2
        rw [show (r_att.1.1 : Euc2) = q₀.1.1 from congrArg (fun x : StandardHandle => (x.1 : Euc2)) hEq] at h1
        have hle : ‖(q₀.1 : Euc2)‖ ≤ r := hq₀_le
        linarith
      · exact absurd ⟨q₀, hq₀_le, rfl⟩ (Set.disjoint_left.mp hVamb_disj_r hyV)
    · rintro _ ⟨p, rfl⟩
      refine ⟨Or.inl (Or.inl ?_), ?_⟩
      · rw [G_merid.stage.thickening_eq]
        exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter G_merid.stage.genus_pos l hlt.le
          rw [mem_sphere_zero_iff_norm.mp p.2] at this; linarith, rfl⟩, G_merid.stage.agrees_b p⟩
      · obtain ⟨q, hq, hq1, -⟩ := hP_to_H p.1 (by change r ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
        refine ⟨q, ?_, by change D_merid.disc.framing q = D_merid.disc.extMap _; rw [hq, D_merid.disc.extMap_eq]⟩
        change ‖(q.1 : Euc2)‖ ≤ r; rw [hq1, mem_sphere_zero_iff_norm.mp p.2]; linarith
  refine ⟨b_inner, G_merid, hb_inner_flipV, hGm_body', hGm_inter_r, ?_, ?_⟩
  · rw [hGm_caps]; ext y; simp [hT₁_caps]
  · rw [hGm_open]; ext y; simp [hT₁_open]

end MeridAnnulusGlue

end Poincare4DModern.Core
