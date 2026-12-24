import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPosElim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-2a: Global Smooth Covers (`OAI_SwarmP1BDirect_Step2_GenPosCover4D`)

Provides the finite global smooth surface/curve covers for embedded OAI `FramedSurface`s and `Tower`s
needed to invoke `exists_rel_generic_immersion_2_4`:
1. `p1bStep2_euc2BallDiffeo` & `p1bStep2_euc2_ball_cover_smooth`: global `C^∞` diffeomorphisms
   `Euc2 → ball c r` covering any compact `K ⊆ U` (`U` open in `Euc2`) by `φ_j '' ClosedD2`.
2. `p1bStep2_framedSurface_cover_smooth`: covers an embedded `FramedSurface` `S` by finitely many
   global `C^∞` 2D maps `surf : Fin B → Euc2 → M` and compact 1D smooth curves `curve` covering
   `S.attachingBoundary.support ∪ S.parametrization '' S.sites.axisCircles`, translating
   transversality + curve-avoidance directly into `x ∈ S.sites.regularInterior` and
   `p1bStep2_surfaceOrientedSign4D ≠ 0`.
3. `p1bStep2_tower_cover_smooth`: recursively concatenates smooth covers across an entire `Tower`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section GenPosCover

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ### 1. Global smooth diffeomorphism `Euc2 ≃ ball c r` and compact covers -/

/-- Global `C^∞` diffeomorphism `Euc2 → Metric.ball c r` (`r > 0`) mapping `0 ↦ c` and `OpenD2 ⊇ ball c (r / 2)`. -/
def p1bStep2_euc2BallDiffeo (c : Euc2) (r : ℝ) (v : Euc2) : Euc2 :=
  c + (r / Real.sqrt (1 + ‖v‖ ^ 2)) • v

/-- Smooth inverse `Metric.ball c r → Euc2` of `p1bStep2_euc2BallDiffeo c r`. -/
def p1bStep2_euc2BallDiffeoInv (c : Euc2) (r : ℝ) (w : Euc2) : Euc2 :=
  (1 / Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) • (w - c)

lemma p1bStep2_euc2BallDiffeo_contDiff (c : Euc2) (r : ℝ) :
    ContDiff ℝ ∞ (p1bStep2_euc2BallDiffeo c r) := by
  have hden_pos : ∀ v : Euc2, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hden_cd : ContDiff ℝ ∞ (fun v : Euc2 => Real.sqrt (1 + ‖v‖ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun v =>
      (Real.contDiffAt_sqrt (hden_pos v).ne').comp v (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hcoeff : ContDiff ℝ ∞ (fun v : Euc2 => r / Real.sqrt (1 + ‖v‖ ^ 2)) :=
    contDiff_const.div hden_cd fun v => (Real.sqrt_pos.mpr (hden_pos v)).ne'
  exact contDiff_const.add (hcoeff.smul contDiff_id)

lemma p1bStep2_euc2BallDiffeo_zero (c : Euc2) (r : ℝ) :
    p1bStep2_euc2BallDiffeo c r 0 = c := by
  simp [p1bStep2_euc2BallDiffeo]

lemma p1bStep2_euc2BallDiffeo_mem_ball (c : Euc2) {r : ℝ} (hr : 0 < r) (v : Euc2) :
    p1bStep2_euc2BallDiffeo c r v ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  unfold p1bStep2_euc2BallDiffeo
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (Real.sqrt_nonneg _)),
    div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hlt : ‖v‖ < Real.sqrt (1 + ‖v‖ ^ 2) :=
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  exact mul_lt_mul_of_pos_left hlt hr

lemma p1bStep2_euc2BallDiffeo_left_inv (c : Euc2) {r : ℝ} (hr : 0 < r) (v : Euc2) :
    p1bStep2_euc2BallDiffeoInv c r (p1bStep2_euc2BallDiffeo c r v) = v := by
  unfold p1bStep2_euc2BallDiffeoInv p1bStep2_euc2BallDiffeo
  rw [add_sub_cancel_left]
  have hd_pos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr hd_pos
  have hnorm : ‖(r / Real.sqrt (1 + ‖v‖ ^ 2)) • v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hs_pos.le), mul_pow, div_pow,
      Real.sq_sqrt hd_pos.le, div_mul_eq_mul_div]
  have hsub : r ^ 2 - ‖(r / Real.sqrt (1 + ‖v‖ ^ 2)) • v‖ ^ 2 = r ^ 2 / (1 + ‖v‖ ^ 2) := by
    rw [hnorm]; field_simp [hd_pos.ne']; ring
  rw [hsub, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, smul_smul]
  have h1 : 1 / (r / Real.sqrt (1 + ‖v‖ ^ 2)) * (r / Real.sqrt (1 + ‖v‖ ^ 2)) = 1 := by
    field_simp [hr.ne', hs_pos.ne']
  rw [h1, one_smul]

lemma p1bStep2_euc2BallDiffeo_right_inv (c : Euc2) {r : ℝ} (hr : 0 < r)
    {w : Euc2} (hw : w ∈ Metric.ball c r) :
    p1bStep2_euc2BallDiffeo c r (p1bStep2_euc2BallDiffeoInv c r w) = w := by
  unfold p1bStep2_euc2BallDiffeo p1bStep2_euc2BallDiffeoInv
  have hlt : ‖w - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hdiff : 0 < r ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
  have hs_pos : 0 < Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hnorm : ‖(1 / Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) • (w - c)‖ ^ 2 =
      ‖w - c‖ ^ 2 / (r ^ 2 - ‖w - c‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hs_pos.le), mul_pow, div_pow,
      one_pow, Real.sq_sqrt hdiff.le, one_div, inv_mul_eq_div]
  have hadd : 1 + ‖(1 / Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) • (w - c)‖ ^ 2 =
      r ^ 2 / (r ^ 2 - ‖w - c‖ ^ 2) := by
    rw [hnorm]; field_simp [hdiff.ne']; ring
  rw [hadd, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, smul_smul]
  have h1 : r / (r / Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) * (1 / Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) = 1 := by
    field_simp [hr.ne', hs_pos.ne']
  rw [h1, one_smul, add_sub_cancel]

lemma p1bStep2_euc2BallDiffeo_injective (c : Euc2) {r : ℝ} (hr : 0 < r) :
    Injective (p1bStep2_euc2BallDiffeo c r) :=
  LeftInverse.injective (p1bStep2_euc2BallDiffeo_left_inv c hr)

lemma p1bStep2_euc2BallDiffeo_bijective_fderiv (c : Euc2) {r : ℝ} (hr : 0 < r) (v : Euc2) :
    Function.Bijective (fderiv ℝ (p1bStep2_euc2BallDiffeo c r) v) := by
  let f := p1bStep2_euc2BallDiffeo c r
  let g := p1bStep2_euc2BallDiffeoInv c r
  have hfv : f v ∈ Metric.ball c r := p1bStep2_euc2BallDiffeo_mem_ball c hr v
  have hsub_pos : 0 < r ^ 2 - ‖f v - c‖ ^ 2 := by
    have hlt : ‖f v - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hfv
    nlinarith [norm_nonneg (f v - c)]
  have hg_cd : ContDiffAt ℝ ∞ g (f v) := by
    have h1 : ContDiffAt ℝ ∞ (fun w : Euc2 => r ^ 2 - ‖w - c‖ ^ 2) (f v) :=
      contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc2 => Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2)) (f v) :=
      (Real.contDiffAt_sqrt hsub_pos.ne').comp (f v) h1
    exact (contDiffAt_const.div h2 (Real.sqrt_pos.mpr hsub_pos).ne').smul (contDiffAt_id.sub contDiffAt_const)
  have hcomp : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f v)).comp (fderiv ℝ f v)) v :=
    (hg_cd.differentiableAt (by simp)).hasFDerivAt.comp v
      ((p1bStep2_euc2BallDiffeo_contDiff c r).differentiable (by simp) v).hasFDerivAt
  have hid : g ∘ f = id := funext (p1bStep2_euc2BallDiffeo_left_inv c hr)
  rw [hid] at hcomp
  have hclm : (fderiv ℝ g (f v)).comp (fderiv ℝ f v) = ContinuousLinearMap.id ℝ Euc2 :=
    hcomp.unique (hasFDerivAt_id v)
  have hinj : Injective (fderiv ℝ f v).toLinearMap := fun x y hxy => by
    have h1 : fderiv ℝ g (f v) (fderiv ℝ f v x) = x := congrArg (fun L => L x) hclm
    have h2 : fderiv ℝ g (f v) (fderiv ℝ f v y) = y := congrArg (fun L => L y) hclm
    rw [← h1, ← h2]; exact congrArg (fderiv ℝ g (f v)) hxy
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma p1bStep2_euc2BallDiffeo_halfBall_sub_openD2 (c : Euc2) {r : ℝ} (hr : 0 < r) :
    Metric.ball c (r / 2) ⊆ p1bStep2_euc2BallDiffeo c r '' OpenD2 := by
  intro w hw
  have hlt : ‖w - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hball : w ∈ Metric.ball c r := Metric.ball_subset_ball (by linarith) hw
  refine ⟨p1bStep2_euc2BallDiffeoInv c r w, ?_, p1bStep2_euc2BallDiffeo_right_inv c hr hball⟩
  rw [OpenD2, mem_ball_zero_iff]
  unfold p1bStep2_euc2BallDiffeoInv
  have hdiff : 0 < r ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
  have hs_pos : 0 < Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2) := Real.sqrt_pos.mpr hdiff
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hs_pos.le), one_div, inv_mul_eq_div,
    div_lt_one hs_pos]
  calc ‖w - c‖ = Real.sqrt (‖w - c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (w - c))).symm
    _ < Real.sqrt (r ^ 2 - ‖w - c‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg (w - c)])

/-- Covers any compact `K ⊆ U` (`U` open in `Euc2`) by finitely many global `C^∞` diffeomorphisms
`φ j : Euc2 → U` such that `K ⊆ ⋃ j, φ j '' ClosedD2`. -/
theorem p1bStep2_euc2_ball_cover_smooth
    {U K : Set Euc2} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → Euc2 → Euc2),
      (∀ j, ContDiff ℝ ∞ (φ j)) ∧
      (∀ j y, φ j y ∈ U) ∧
      (∀ j y, Function.Bijective (fderiv ℝ (φ j) y)) ∧
      K ⊆ ⋃ j, φ j '' ClosedD2 := by
  classical
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U :=
    fun x hx => Metric.isOpen_iff.mp hU x (hKU hx)
  choose rx hrx_pos hrx_sub using hball
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (rx x.1 x.2 / 2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos x hx))⟩)
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun j => p1bStep2_euc2BallDiffeo (e j).1.1 (rx (e j).1.1 (e j).1.2),
    fun j => p1bStep2_euc2BallDiffeo_contDiff _ _,
    fun j y => hrx_sub _ _ (p1bStep2_euc2BallDiffeo_mem_ball _ (hrx_pos _ _) y),
    fun j y => p1bStep2_euc2BallDiffeo_bijective_fderiv _ (hrx_pos _ _) y, fun x hx => ?_⟩
  obtain ⟨a, haF, hxa⟩ := mem_iUnion₂.mp (hF_cov hx)
  obtain ⟨v, hv_open, hveq⟩ := p1bStep2_euc2BallDiffeo_halfBall_sub_openD2 a.1 (hrx_pos a.1 a.2) hxa
  refine mem_iUnion.mpr ⟨e.symm ⟨a, haF⟩, v, Metric.ball_subset_closedBall hv_open, ?_⟩
  simpa [e] using hveq

/-! ### 2. Open-diffeomorphism regularity & transversality under right diffeomorphism -/

lemma p1bStep2_bijective_fderiv_of_open_diffeo
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW : IsOpen W) (hFW : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z) {q : Euc4} (hq : q ∈ W) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) := by
  let ch := chartAt Euc4 (F q)
  have hFq_src : F q ∈ ch.source := mem_chart_source Euc4 (F q)
  have hFq_tgt : ch (F q) ∈ ch.target := ch.map_source hFq_src
  have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F q := hF_cd.contMDiffAt (hW.mem_nhds hq)
  have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (F q) :=
    contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hFq_src)
  have hchsym_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.symm (ch (F q)) :=
    contMDiffOn_chart_symm.contMDiffAt (ch.open_target.mem_nhds hFq_tgt)
  have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (ch.symm (ch (F q))) := by
    rw [ch.left_inv hFq_src]; exact hinv_cd.contMDiffAt (hFW.mem_nhds (mem_image_of_mem F hq))
  have hf1 : DifferentiableAt ℝ (ch ∘ F) q :=
    (contMDiffAt_iff_contDiffAt.mp (hch_at.comp q hF_at)).differentiableAt (by simp)
  have hf2 : DifferentiableAt ℝ (inv ∘ ch.symm) (ch (F q)) :=
    (contMDiffAt_iff_contDiffAt.mp (hinv_at.comp (ch (F q)) hchsym_at)).differentiableAt (by simp)
  have hev : (inv ∘ ch.symm) ∘ (ch ∘ F) =ᶠ[𝓝 q] id := by
    filter_upwards [hW.mem_nhds hq, hF_at.continuousAt.eventually (ch.open_source.mem_nhds hFq_src)] with z hzW hzSrc
    change inv (ch.symm (ch (F z))) = z
    rw [ch.left_inv hzSrc, hleft z hzW]
  have hcomp : HasFDerivAt ((inv ∘ ch.symm) ∘ (ch ∘ F))
      ((fderiv ℝ (inv ∘ ch.symm) (ch (F q))).comp (fderiv ℝ (ch ∘ F) q)) q :=
    hf2.hasFDerivAt.comp q hf1.hasFDerivAt
  have hclm : (fderiv ℝ (inv ∘ ch.symm) (ch (F q))).comp (fderiv ℝ (ch ∘ F) q) = ContinuousLinearMap.id ℝ Euc4 :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id q)
  have hinj : Injective (fderiv ℝ (ch ∘ F) q).toLinearMap := fun x y hxy => by
    have h1 : fderiv ℝ (inv ∘ ch.symm) (ch (F q)) (fderiv ℝ (ch ∘ F) q x) = x := congrArg (fun L => L x) hclm
    have h2 : fderiv ℝ (inv ∘ ch.symm) (ch (F q)) (fderiv ℝ (ch ∘ F) q y) = y := congrArg (fun L => L y) hclm
    rw [← h1, ← h2]; exact congrArg (fderiv ℝ (inv ∘ ch.symm) (ch (F q))) hxy
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma p1bStep2_cover_det_ne_zero_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] E} (hbij : Function.Bijective L) :
    LinearMap.det L ≠ 0 := by
  let e := LinearEquiv.ofBijective L hbij
  have h1 : LinearMap.det e.symm.toLinearMap * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, show e.symm.toLinearMap.comp L = LinearMap.id from e.symm_comp, LinearMap.det_id]
  exact fun h0 => by simp [h0] at h1

lemma p1bStep2_manifoldTransverseSign4D_of_comp_diffeo_right
    (orient : SmoothOrientation4D M) {g F : Euc2 → M} {φ : Euc2 → Euc2}
    {u₀ y : Euc2}
    (hF_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F (φ y))
    (hφ_diff : DifferentiableAt ℝ φ y)
    (hφ_bij : Function.Bijective (fderiv ℝ φ y))
    (hEq : g u₀ = F (φ y))
    (htr : IsManifoldTransverseAt 4 g (F ∘ φ) u₀ y) :
    manifoldTransverseSign4D orient g F u₀ (φ y) ≠ 0 := by
  have hEqc : g u₀ = (F ∘ φ) y := hEq
  have h1 : manifoldTransverseSign4D orient g (F ∘ φ) u₀ y ≠ 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEqc).mpr htr
  rw [← manifoldTransverseSign4D_swap orient hEqc] at h1
  have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (F (φ y)) ∘ F) (φ y) := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F (φ y))) (F (φ y)) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (φ y) hF_cd)).differentiableAt (by simp)
  have hdet_ne : LinearMap.det (fderiv ℝ φ y).toLinearMap ≠ 0 :=
    p1bStep2_cover_det_ne_zero_of_bijective hφ_bij
  rw [manifoldTransverseSign4D_comp_diffeo_left orient hF_diff hφ_diff hdet_ne] at h1
  have h2 : manifoldTransverseSign4D orient F g (φ y) u₀ ≠ 0 := fun h0 => by simp [h0] at h1
  rwa [manifoldTransverseSign4D_swap orient hEq] at h2

/-! ### 3. Global smooth covers of `FramedSurface` and `Tower` -/

/-- Canonical compact angle interval `[0, 1] ⊆ Euc 1` parametrizing `unitCircle` via `circleParam (t 0)`. -/
def p1bStep2_unitIntervalEuc1 : Set (Euc 1) :=
  {t : Euc 1 | t 0 ∈ Icc (0 : ℝ) 1}

lemma p1bStep2_unitIntervalEuc1_compact : IsCompact p1bStep2_unitIntervalEuc1 := by
  let e : Euc 1 ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hEq : p1bStep2_unitIntervalEuc1 = e ⁻¹' Icc (0 : ℝ) 1 := by
    ext t; rfl
  rw [hEq]
  exact e.isClosedEmbedding.isCompact_preimage isCompact_Icc

lemma p1bStep2_circleParam_surj_Icc (z : unitCircle) :
    ∃ t ∈ p1bStep2_unitIntervalEuc1, circleParam (t 0) = z := by
  obtain ⟨s, hs⟩ := circleParam_surj z
  let a : ℝ := Int.fract s
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  let t : Euc 1 := WithLp.toLp 2 ![a]
  refine ⟨t, by simpa [p1bStep2_unitIntervalEuc1, t] using ha_mem, ?_⟩
  have h0 : t 0 = a := rfl
  rw [h0, ← hs]
  exact (circleParam_eq (x := a) (y := s)).mpr ⟨-⌊s⌋, by dsimp [a]; rw [Int.fract]; push_cast; ring⟩

lemma p1bStep2_torusParam_openUnitSquare_of_not_axes {t : twoTorus} (h : t ∉ axes) :
    ∃ w ∈ openUnitSquare, torusParam w = t := by
  have h1 : t.1 ≠ 1 := fun h1 => h (Or.inl h1)
  have h2 : t.2 ≠ 1 := fun h2 => h (Or.inr h2)
  obtain ⟨s₁, hs₁⟩ := circleParam_surj t.1
  obtain ⟨s₂, hs₂⟩ := circleParam_surj t.2
  let a := Int.fract s₁
  let b := Int.fract s₂
  have ha_eq : circleParam a = t.1 := by
    rw [← hs₁]; exact (circleParam_eq (x := a) (y := s₁)).mpr ⟨-⌊s₁⌋, by dsimp [a]; rw [Int.fract]; push_cast; ring⟩
  have hb_eq : circleParam b = t.2 := by
    rw [← hs₂]; exact (circleParam_eq (x := b) (y := s₂)).mpr ⟨-⌊s₂⌋, by dsimp [b]; rw [Int.fract]; push_cast; ring⟩
  have ha_pos : 0 < a := lt_of_le_of_ne (Int.fract_nonneg s₁) (fun h0 => h1 (by rw [← ha_eq, ← h0, circleParam_zero]))
  have hb_pos : 0 < b := lt_of_le_of_ne (Int.fract_nonneg s₂) (fun h0 => h2 (by rw [← hb_eq, ← h0, circleParam_zero]))
  refine ⟨⟨a, b⟩, ⟨⟨ha_pos, Int.fract_lt_one s₁⟩, ⟨hb_pos, Int.fract_lt_one s₂⟩⟩, Prod.ext ha_eq hb_eq⟩

private lemma p1bStep2_isCompact_square : IsCompact square := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hEq : square = e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by ext z; rfl
  rw [hEq]
  exact e.isClosedEmbedding.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p1bStep2_contMDiff_euc1_of_smoothCurve
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    {γ : ℝ → complexTwoSpace} (hγ_sm : ∀ s : ℝ, SmoothAt γ s) (hγ_W : ∀ s : ℝ, γ s ∈ W_amb) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun t : Euc 1 => Φ_emb (γ (t 0))) := by
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.mpr fun s => (hγ_sm s).contDiffAt
  have hproj : ContDiff ℝ ∞ (fun t : Euc 1 => t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hcomp : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, complexTwoSpace)) ∞ (fun t : Euc 1 => γ (t 0)) :=
    (hγ_cd.comp hproj).contMDiff
  intro t
  exact (hΦ_cd.contMDiffAt (hW_open.mem_nhds (hγ_W (t 0)))).comp t (hcomp t)

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p1bStep2_framedCircle_curve_smooth
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (g : FramedCircle) (hg_W : g.support ⊆ W_amb) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun t : Euc 1 => Φ_emb (g.circle (circleParam (t 0)))) :=
  p1bStep2_contMDiff_euc1_of_smoothCurve hW_open hΦ_cd
    (fun s => (smoothAt_circleParam s).thenComp (g.smoothAt (circleParam s)))
    (fun _ => hg_W (g.image_eq_range_circle ▸ mem_range_self _))

/-- **Global Smooth Cover of an Embedded OAI `FramedSurface` (`p1bStep2_framedSurface_cover_smooth`)**:
Covers `Φ_emb '' S.image` by finitely many global `C^∞` 2D maps `surf` and finitely many compact
1D smooth curves `curve` covering `Φ_emb '' (S.attachingBoundary.support ∪ S.parametrization '' S.sites.axisCircles)`.
At any point `u₀` where `g u₀ ∈ Φ_emb '' S.image`, curve-avoidance forces `g u₀ = Φ_emb (S.parametrization x)`
with `x ∈ S.sites.regularInterior`, and transversality to all `surf j` forces
`p1bStep2_surfaceOrientedSign4D orient S Φ_emb g u₀ x ≠ 0`! -/
theorem p1bStep2_framedSurface_cover_smooth
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb) :
    ∃ (B : ℕ) (surf : Fin B → Euc2 → M)
      (C_c : ℕ) (K_c : Fin C_c → Set (Euc 1)) (curve : Fin C_c → Euc 1 → M),
      (∀ j, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (surf j)) ∧
      (∀ c, IsCompact (K_c c)) ∧
      (∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) ∧
      (∀ (orient : SmoothOrientation4D M) (g : Euc2 → M) (u₀ : Euc2),
        (∀ c, ∀ t ∈ K_c c, g u₀ ≠ curve c t) →
        (∀ j, ∀ y ∈ ClosedD2, IsManifoldTransverseAt 4 g (surf j) u₀ y) →
        g u₀ ∈ Φ_emb '' S.image →
        ∃ x ∈ S.sites.regularInterior,
          Φ_emb (S.parametrization x) = g u₀ ∧
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb g u₀ x ≠ 0) := by
  classical
  obtain ⟨O, hO_open, hZ_O, hO_diffeo, hO_W⟩ := p1bStep2_framedSurface_openTubular S hW_open hImg_sub
  -- 1. Planar smooth cover:
  let F_pl : Euc2 → M := fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))
  let U_pl : Set Euc2 :=
    {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource ∧
      (S.sites.planeInclusion (complexToEuc2CLE_A8.symm u), (0 : ℂ)) ∈ O}
  have hUpl_open : IsOpen U_pl := by
    have h1 : IsOpen {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource} :=
      S.sites.open_planeChartSource.preimage complexToEuc2CLE_A8.symm.continuous
    have hcont : ContinuousOn (fun u : Euc2 => (S.sites.planeInclusion (complexToEuc2CLE_A8.symm u), (0 : ℂ)))
        {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource} :=
      (S.sites.diffeoOn_planeInclusion.cont.comp complexToEuc2CLE_A8.symm.continuous.continuousOn
        (fun _ hu => hu)).prodMk continuousOn_const
    exact hcont.isOpen_inter_preimage h1 hO_open
  let K_pl : Set Euc2 := complexToEuc2CLE_A8 '' S.sites.puncturedDisk
  have hKpl_cpt : IsCompact K_pl := S.sites.isCompact_puncturedDisk.image complexToEuc2CLE_A8.continuous
  have hKpl_sub : K_pl ⊆ U_pl := by
    rintro _ ⟨z, hz, rfl⟩
    have hsym : complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 z) = z := complexToEuc2CLE_A8.symm_apply_apply z
    refine ⟨hsym.symm ▸ S.sites.puncturedDisk_subset_chart hz, ?_⟩
    rw [hsym]; exact hZ_O ⟨S.sites.plane_mem_surface hz, rfl⟩
  have hFpl_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_pl U_pl := by
    intro u hu
    have h1 : SmoothAt (fun z : ℂ => S.chart (S.sites.planeInclusion z, (0 : ℂ))) (complexToEuc2CLE_A8.symm u) :=
      ((S.sites.diffeoOn_planeInclusion.smoothAt _ hu.1).mk (SmoothAt.const ..)).thenComp
        (hO_diffeo.smoothAt _ hu.2)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, complexTwoSpace)) ∞
        (fun v : Euc2 => S.chart (S.sites.planeInclusion (complexToEuc2CLE_A8.symm v), (0 : ℂ))) u :=
      (h1.contDiffAt.comp u complexToEuc2CLE_A8.symm.contDiff.contDiffAt).contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun v : Euc2 => Φ_emb (S.chart (S.sites.planeInclusion (complexToEuc2CLE_A8.symm v), (0 : ℂ)))) u :=
      (hΦ_cd.contMDiffAt (hW_open.mem_nhds (hO_W (mem_image_of_mem S.chart hu.2)))).comp u h2
    have hEq : F_pl = fun v : Euc2 => Φ_emb (S.chart (S.sites.planeInclusion (complexToEuc2CLE_A8.symm v), (0 : ℂ))) := by
      funext v; simp [F_pl, p1bStep2_planeChartMap, HandleSites.thickenedBase]
    exact (hEq.symm ▸ h3).contMDiffWithinAt
  obtain ⟨n_pl, φ_pl, hφpl_cd, hφpl_U, hφpl_bij, hφpl_cov⟩ :=
    p1bStep2_euc2_ball_cover_smooth hUpl_open hKpl_cpt hKpl_sub
  -- 2. Torus handle smooth covers (for each `p ∈ S.sites.sites`):
  let F_tor (p : ScaledDisk) : Euc2 → M := fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0))
  have hTor_cover : ∀ p : S.sites.sites, ∃ (n_p : ℕ) (φ_p : Fin n_p → Euc2 → Euc2),
      (∀ j, ContDiff ℝ ∞ (φ_p j)) ∧
      (∀ j y, ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (F_tor p.1) (φ_p j y)) ∧
      (∀ j y, Function.Bijective (fderiv ℝ (φ_p j) y)) ∧
      complexToEuc2CLE_A8 '' (square \ punctureDisk.parametrize '' Metric.ball (0 : ℂ) 1) ⊆
        ⋃ j, φ_p j '' ClosedD2 := by
    intro p
    let U_t : Set Euc2 :=
      {u : Euc2 | torusParam (complexToEuc2CLE_A8.symm u) ∈ torusChartSource ∧
        (S.sites.torusInclusion p.1 (torusParam (complexToEuc2CLE_A8.symm u)), (0 : ℂ)) ∈ O}
    have hUt_open : IsOpen U_t := by
      have h1 : IsOpen {u : Euc2 | torusParam (complexToEuc2CLE_A8.symm u) ∈ torusChartSource} :=
        open_torusChartSource.preimage (continuous_torusParam.comp complexToEuc2CLE_A8.symm.continuous)
      have hcont : ContinuousOn (fun u : Euc2 => (S.sites.torusInclusion p.1 (torusParam (complexToEuc2CLE_A8.symm u)), (0 : ℂ)))
          {u : Euc2 | torusParam (complexToEuc2CLE_A8.symm u) ∈ torusChartSource} :=
        ((S.sites.diffeoOn_torusInclusion p.2).cont.comp
          (continuous_torusParam.comp complexToEuc2CLE_A8.symm.continuous).continuousOn
          (fun _ hu => hu)).prodMk continuousOn_const
      exact hcont.isOpen_inter_preimage h1 hO_open
    let K_t : Set Euc2 := complexToEuc2CLE_A8 '' (square \ punctureDisk.parametrize '' Metric.ball (0 : ℂ) 1)
    have hKt_cpt : IsCompact K_t := by
      have hopen : IsOpen (punctureDisk.parametrize '' Metric.ball (0 : ℂ) 1) :=
        (punctureDisk.diffeo.diffeoOn _).image isOpen_ball
      exact (p1bStep2_isCompact_square.diff hopen).image complexToEuc2CLE_A8.continuous
    have hKt_sub : K_t ⊆ U_t := by
      rintro _ ⟨w, hw, rfl⟩
      have hsym : complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 w) = w := complexToEuc2CLE_A8.symm_apply_apply w
      have hts : torusParam w ∈ puncturedTorus := by
        rintro ⟨y, hy, hEq⟩
        have hye := torusParam_eq_of_interior hw.1
          (punctureDisk_mem_openUnitSquare ((mem_ball_zero_iff.mp hy).le.trans one_le_two)) hEq.symm
        exact hw.2 ⟨y, hy, hye.symm⟩
      refine ⟨hsym.symm ▸ puncturedTorus_subset_chart hts, ?_⟩
      rw [hsym]; exact hZ_O ⟨S.sites.torus_mem_surface p.2 _ hts, rfl⟩
    obtain ⟨n_p, φ_p, hφp_cd, hφp_U, hφp_bij, hφp_cov⟩ :=
      p1bStep2_euc2_ball_cover_smooth hUt_open hKt_cpt hKt_sub
    refine ⟨n_p, φ_p, hφp_cd, fun j y => ?_, hφp_bij, hφp_cov⟩
    have hu := hφp_U j y
    have h1 : SmoothAt (fun w : ℂ => S.chart (S.sites.torusInclusion p.1 (torusParam w), (0 : ℂ)))
        (complexToEuc2CLE_A8.symm (φ_p j y)) :=
      (((smoothAt_torusParam _).thenComp ((S.sites.diffeoOn_torusInclusion p.2).smoothAt _ hu.1)).mk
        (SmoothAt.const ..)).thenComp (hO_diffeo.smoothAt _ hu.2)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, complexTwoSpace)) ∞
        (fun v : Euc2 => S.chart (S.sites.torusInclusion p.1 (torusParam (complexToEuc2CLE_A8.symm v)), (0 : ℂ))) (φ_p j y) :=
      (h1.contDiffAt.comp (φ_p j y) complexToEuc2CLE_A8.symm.contDiff.contDiffAt).contMDiffAt
    have h3 := (hΦ_cd.contMDiffAt (hW_open.mem_nhds (hO_W (mem_image_of_mem S.chart hu.2)))).comp (φ_p j y) h2
    have hEq : F_tor p.1 = fun v : Euc2 =>
        Φ_emb (S.chart (S.sites.torusInclusion p.1 (torusParam (complexToEuc2CLE_A8.symm v)), (0 : ℂ))) := by
      funext v; simp [F_tor, p1bStep2_torusChartMap]
    exact hEq.symm ▸ h3
  choose n_t φ_t hφt_cd hFt_cd hφt_bij hφt_cov using hTor_cover
  have : Fintype S.sites.sites := S.sites.finite.fintype
  let SurfIdx := Fin n_pl ⊕ (Σ p : S.sites.sites, Fin (n_t p))
  let eSurf : Fin (Fintype.card SurfIdx) ≃ SurfIdx := (Fintype.equivFin SurfIdx).symm
  let surfRaw : SurfIdx → Euc2 → M := fun
    | Sum.inl j => F_pl ∘ φ_pl j
    | Sum.inr ⟨p, j⟩ => F_tor p.1 ∘ φ_t p j
  let surf : Fin (Fintype.card SurfIdx) → Euc2 → M := fun j => surfRaw (eSurf j)
  let CurveIdx := Unit ⊕ (S.sites.sites × TorusFactor)
  let eCurve : Fin (Fintype.card CurveIdx) ≃ CurveIdx := (Fintype.equivFin CurveIdx).symm
  let curveRaw : CurveIdx → Euc 1 → M := fun
    | Sum.inl () => fun t => Φ_emb (S.attachingBoundary.circle (circleParam (t 0)))
    | Sum.inr (p, r) => fun t => Φ_emb (S.parametrization (S.sites.generatingCircle p.1 r (circleParam (t 0))))
  let curve : Fin (Fintype.card CurveIdx) → Euc 1 → M := fun c => curveRaw (eCurve c)
  refine ⟨Fintype.card SurfIdx, surf, Fintype.card CurveIdx, fun _ => p1bStep2_unitIntervalEuc1, curve,
    fun j => ?_, fun _ => p1bStep2_unitIntervalEuc1_compact, fun c => ?_, fun orient g u₀ hAvoid hTr hHit => ?_⟩
  · dsimp only [surf]
    cases h : eSurf j with
    | inl i =>
      dsimp only [surfRaw]; intro y
      exact (hFpl_cd.contMDiffAt (hUpl_open.mem_nhds (hφpl_U i y))).comp y (hφpl_cd i).contDiffAt.contMDiffAt
    | inr pi =>
      rcases pi with ⟨p, i⟩; dsimp only [surfRaw]; intro y
      exact (hFt_cd p i y).comp y (hφt_cd p i).contDiffAt.contMDiffAt
  · dsimp only [curve]
    cases h : eCurve c with
    | inl u =>
      dsimp only [curveRaw]
      exact p1bStep2_framedCircle_curve_smooth hW_open hΦ_cd S.attachingBoundary
        (S.attachingBoundary_subset_image.trans hImg_sub)
    | inr pr =>
      rcases pr with ⟨p, r⟩; dsimp only [curveRaw]
      refine p1bStep2_contMDiff_euc1_of_smoothCurve hW_open hΦ_cd
        (γ := fun s => S.parametrization (S.sites.generatingCircle p.1 r (circleParam s))) (fun s => ?_) (fun _ => ?_)
      · exact ((smoothAt_circleParam s).thenComp
          ((S.sites.generatingCircle_embeddingOn p.2 r).smoothAt (circleParam s) (mem_univ _))).thenComp
          (S.embeddingOn_parametrization.smoothAt _
            (S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles p.2 r _)).1)
      · exact hImg_sub (mem_image_of_mem _
          (S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles p.2 r _)).1)
  · obtain ⟨y_amb, hy_img, hy_eq⟩ := hHit
    obtain ⟨x, hx_surf, rfl⟩ := hy_img
    have hx_nbdy : x ∉ S.sites.boundary := fun hxb => by
      have hmem : S.parametrization x ∈ S.attachingBoundary.support :=
        S.image_boundary_eq_support ▸ mem_image_of_mem _ hxb
      rw [S.attachingBoundary.image_eq_range_circle] at hmem
      obtain ⟨z, hz⟩ := hmem
      obtain ⟨t, ht, htz⟩ := p1bStep2_circleParam_surj_Icc z
      have hne := hAvoid (eCurve.symm (Sum.inl ())) t ht
      have hce : curve (eCurve.symm (Sum.inl ())) t = g u₀ := by
        dsimp [curve]; rw [eCurve.apply_symm_apply]; dsimp [curveRaw]; rw [htz, hz, hy_eq]
      exact hne hce.symm
    have hx_nax : x ∉ S.sites.axisCircles := fun hxax => by
      obtain ⟨p, hp, r, z, rfl⟩ := S.sites.axisCircles_iff.mp hxax
      obtain ⟨t, ht, htz⟩ := p1bStep2_circleParam_surj_Icc z
      have hne := hAvoid (eCurve.symm (Sum.inr (⟨p, hp⟩, r))) t ht
      have hce : curve (eCurve.symm (Sum.inr (⟨p, hp⟩, r))) t = g u₀ := by
        dsimp [curve]; rw [eCurve.apply_symm_apply]; dsimp [curveRaw]; rw [htz, hy_eq]
      exact hne hce.symm
    have hx_reg : x ∈ S.sites.regularInterior := ⟨⟨hx_surf, hx_nbdy⟩, hx_nax⟩
    refine ⟨x, hx_reg, hy_eq, ?_⟩
    rcases S.sites.mem_surface_iff.mp hx_surf with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht_pt, rfl⟩
    · have hz_src : z ∈ S.sites.planeChartSource := S.sites.puncturedDisk_subset_chart hz_pd
      rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb g u₀ hz_src]
      have hu_mem : complexToEuc2CLE_A8 z ∈ ⋃ j, φ_pl j '' ClosedD2 := hφpl_cov (mem_image_of_mem _ hz_pd)
      obtain ⟨i, y, hyD2, hy_eq'⟩ := mem_iUnion.mp hu_mem
      have hTr_i : IsManifoldTransverseAt 4 g (F_pl ∘ φ_pl i) u₀ y := by
        have := hTr (eSurf.symm (Sum.inl i)) y hyD2
        dsimp [surf] at this; rwa [eSurf.apply_symm_apply] at this
      have hEq_F : g u₀ = F_pl (φ_pl i y) := by
        rw [hy_eq', ← hy_eq]
        simp [F_pl, p1bStep2_planeChartMap, HandleSites.thickenedBase, FramedSurface.parametrization]
      have hne := p1bStep2_manifoldTransverseSign4D_of_comp_diffeo_right orient
        (hFpl_cd.contMDiffAt (hUpl_open.mem_nhds (hφpl_U i y)))
        ((hφpl_cd i).differentiable (by simp) y) (hφpl_bij i y) hEq_F hTr_i
      rwa [hy_eq'] at hne
    · have ht_nax : t ∉ axes := fun hax => hx_nax (mem_iUnion₂.mpr ⟨p, hp, t, hax, rfl⟩)
      obtain ⟨w, hw_sq, rfl⟩ := p1bStep2_torusParam_openUnitSquare_of_not_axes ht_nax
      have hw_nb : w ∉ punctureDisk.parametrize '' Metric.ball (0 : ℂ) 1 := by
        rintro ⟨q, hq, rfl⟩; exact ht_pt ⟨q, hq, rfl⟩
      have hw_dom : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
        ⟨hw_sq, fun ⟨q, hq, hqEq⟩ => hw_nb ⟨q, closedBall_subset_ball (by norm_num) hq, hqEq⟩⟩
      have hEq_F : g u₀ = F_tor p (complexToEuc2CLE_A8 w) := by
        rw [← hy_eq]; simp [F_tor, p1bStep2_torusChartMap, FramedSurface.parametrization]
      rw [p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub g u₀ hp hw_dom hEq_F]
      have hu_mem : complexToEuc2CLE_A8 w ∈ ⋃ j, φ_t ⟨p, hp⟩ j '' ClosedD2 :=
        hφt_cov ⟨p, hp⟩ (mem_image_of_mem _ ⟨openUnitSquare_subset hw_sq, hw_nb⟩)
      obtain ⟨i, y, hyD2, hy_eq'⟩ := mem_iUnion.mp hu_mem
      have hTr_i : IsManifoldTransverseAt 4 g (F_tor p ∘ φ_t ⟨p, hp⟩ i) u₀ y := by
        have := hTr (eSurf.symm (Sum.inr ⟨⟨p, hp⟩, i⟩)) y hyD2
        dsimp [surf] at this; rwa [eSurf.apply_symm_apply] at this
      have hne := p1bStep2_manifoldTransverseSign4D_of_comp_diffeo_right orient
        (hFt_cd ⟨p, hp⟩ i y) ((hφt_cd ⟨p, hp⟩ i).differentiable (by simp) y)
        (hφt_bij ⟨p, hp⟩ i y) (hy_eq' ▸ hEq_F) hTr_i
      rw [hy_eq'] at hne
      exact neg_ne_zero.mpr hne

/-- Pointwise regular-interior transverse hit predicate at a single parameter `u₀ : Euc2` across a `Tower`. -/
def P1BStep2TowerTransvAt (orient : SmoothOrientation4D M) (g : Euc2 → M) (u₀ : Euc2) :
    Tower → (complexTwoSpace → M) → Prop
  | .terminal c, Φ_emb => g u₀ ∉ Φ_emb '' c.support
  | .attach (m := m) r h, Φ_emb =>
      (g u₀ ∈ Φ_emb '' r.surface.image →
        ∃ x ∈ r.surface.sites.regularInterior,
          Φ_emb (r.surface.parametrization x) = g u₀ ∧
          p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb g u₀ x ≠ 0) ∧
      (m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites,
        g u₀ ∈ Φ_emb '' (r.cap p).image →
          ∃ x ∈ (r.cap p).sites.regularInterior,
            Φ_emb ((r.cap p).parametrization x) = g u₀ ∧
            p1bStep2_surfaceOrientedSign4D orient (r.cap p) Φ_emb g u₀ x ≠ 0) ∧
      (∀ i : r.Outlet, P1BStep2TowerTransvAt orient g u₀ (h i) Φ_emb)

/-- **Recursive Global Smooth Cover of an Embedded OAI `Tower` (`p1bStep2_tower_cover_smooth`)**:
Produces finitely many global `C^∞` 2D maps `surf` and compact 1D smooth curves `curve` for `T`
so that curve-avoidance + transversality at `u₀` implies `P1BStep2TowerTransvAt orient g u₀ T Φ_emb`! -/
theorem p1bStep2_tower_cover_smooth
    (T : Tower) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hT_sub : T.support ⊆ W_amb) :
    ∃ (B : ℕ) (surf : Fin B → Euc2 → M)
      (C_c : ℕ) (K_c : Fin C_c → Set (Euc 1)) (curve : Fin C_c → Euc 1 → M),
      (∀ j, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (surf j)) ∧
      (∀ c, IsCompact (K_c c)) ∧
      (∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) ∧
      (∀ (orient : SmoothOrientation4D M) (g : Euc2 → M) (u₀ : Euc2),
        (∀ c, ∀ t ∈ K_c c, g u₀ ≠ curve c t) →
        (∀ j, ∀ y ∈ ClosedD2, IsManifoldTransverseAt 4 g (surf j) u₀ y) →
        P1BStep2TowerTransvAt orient g u₀ T Φ_emb) := by
  classical
  induction T with
  | terminal c =>
    refine ⟨0, Fin.elim0, 1, fun _ => p1bStep2_unitIntervalEuc1,
      fun _ t => Φ_emb (c.circle (circleParam (t 0))),
      fun j => j.elim0, fun _ => p1bStep2_unitIntervalEuc1_compact,
      fun _ => p1bStep2_framedCircle_curve_smooth hW_open hΦ_cd c hT_sub,
      fun orient g u₀ hAvoid _ hHit => ?_⟩
    obtain ⟨y, hy, hyEq⟩ := hHit
    rw [c.image_eq_range_circle] at hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨t, ht, htz⟩ := p1bStep2_circleParam_surj_Icc z
    have hce : Φ_emb (c.circle (circleParam (t 0))) = g u₀ := by rw [htz, hyEq]
    exact hAvoid 0 t ht hce.symm
  | @attach m r h ih =>
    have hSurf_W : r.surface.image ⊆ W_amb := (r.body.trans (Tower.stage h)).trans hT_sub
    obtain ⟨Bs, surf_s, Cs, K_s, curve_s, hss, hKs, hcs, hSpec_s⟩ :=
      p1bStep2_framedSurface_cover_smooth r.surface hW_open hΦ_cd hΦ_inj hΦ_reg hSurf_W
    have hChild_W (i : r.Outlet) : (h i).support ⊆ W_amb := (Tower.child_subset h i).trans hT_sub
    choose Bi surf_i Ci K_i curve_i hsi hKi hci hSpec_i using fun i : r.Outlet => ih i (hChild_W i)
    let CapSite := {p : r.surface.sites.sites // m = .partiallyCapped}
    have hCap_W (q : CapSite) : (r.cap q.1.1).image ⊆ W_amb :=
      ((r.caps q.2 q.1.2).trans r.nostrict |>.trans (Tower.stage h)).trans hT_sub
    choose Bp surf_p Cp K_p curve_p hsp hKp hcp hSpec_p using fun q : CapSite =>
      p1bStep2_framedSurface_cover_smooth (r.cap q.1.1) hW_open hΦ_cd hΦ_inj hΦ_reg (hCap_W q)
    have : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
    have : Fintype CapSite := Fintype.ofFinite CapSite
    have : Fintype r.Outlet := Fintype.ofFinite r.Outlet
    let SIdx := Fin Bs ⊕ (Σ q : CapSite, Fin (Bp q)) ⊕ (Σ i : r.Outlet, Fin (Bi i))
    let CIdx := Fin Cs ⊕ (Σ q : CapSite, Fin (Cp q)) ⊕ (Σ i : r.Outlet, Fin (Ci i))
    let eS : Fin (Fintype.card SIdx) ≃ SIdx := (Fintype.equivFin SIdx).symm
    let eC : Fin (Fintype.card CIdx) ≃ CIdx := (Fintype.equivFin CIdx).symm
    let surfRaw : SIdx → Euc2 → M := fun
      | Sum.inl j => surf_s j
      | Sum.inr (Sum.inl ⟨q, j⟩) => surf_p q j
      | Sum.inr (Sum.inr ⟨i, j⟩) => surf_i i j
    let KRaw : CIdx → Set (Euc 1) := fun
      | Sum.inl c => K_s c
      | Sum.inr (Sum.inl ⟨q, c⟩) => K_p q c
      | Sum.inr (Sum.inr ⟨i, c⟩) => K_i i c
    let curveRaw : CIdx → Euc 1 → M := fun
      | Sum.inl c => curve_s c
      | Sum.inr (Sum.inl ⟨q, c⟩) => curve_p q c
      | Sum.inr (Sum.inr ⟨i, c⟩) => curve_i i c
    refine ⟨Fintype.card SIdx, fun j => surfRaw (eS j), Fintype.card CIdx,
      fun c => KRaw (eC c), fun c => curveRaw (eC c),
      fun j => ?_, fun c => ?_, fun c => ?_,
      fun orient g u₀ hAvoid hTr => ⟨?_, ?_, ?_⟩⟩
    · dsimp only; rcases h : eS j with j' | ⟨q, j'⟩ | ⟨i, j'⟩ <;> dsimp only [surfRaw]
      · exact hss j'
      · exact hsp q j'
      · exact hsi i j'
    · dsimp only; rcases h : eC c with c' | ⟨q, c'⟩ | ⟨i, c'⟩ <;> dsimp only [KRaw]
      · exact hKs c'
      · exact hKp q c'
      · exact hKi i c'
    · dsimp only; rcases h : eC c with c' | ⟨q, c'⟩ | ⟨i, c'⟩ <;> dsimp only [curveRaw]
      · exact hcs c'
      · exact hcp q c'
      · exact hci i c'
    · refine hSpec_s orient g u₀ (fun c t ht => ?_) (fun j y hy => ?_)
      · simpa [eC, KRaw, curveRaw] using hAvoid (eC.symm (Sum.inl c)) t (by simpa [eC, KRaw] using ht)
      · simpa [eS, surfRaw] using hTr (eS.symm (Sum.inl j)) y hy
    · intro hm p hp
      let q : CapSite := ⟨⟨p, hp⟩, hm⟩
      refine hSpec_p q orient g u₀ (fun c t ht => ?_) (fun j y hy => ?_)
      · simpa [eC, KRaw, curveRaw] using
          hAvoid (eC.symm (Sum.inr (Sum.inl ⟨q, c⟩))) t (by simpa [eC, KRaw] using ht)
      · simpa [eS, surfRaw] using hTr (eS.symm (Sum.inr (Sum.inl ⟨q, j⟩))) y hy
    · intro i
      refine hSpec_i i orient g u₀ (fun c t ht => ?_) (fun j y hy => ?_)
      · simpa [eC, KRaw, curveRaw] using
          hAvoid (eC.symm (Sum.inr (Sum.inr ⟨i, c⟩))) t (by simpa [eC, KRaw] using ht)
      · simpa [eS, surfRaw] using hTr (eS.symm (Sum.inr (Sum.inr ⟨i, j⟩))) y hy

end GenPosCover

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_euc2_ball_cover_smooth
#print axioms Poincare4DModern.Core.p1bStep2_framedSurface_cover_smooth
#print axioms Poincare4DModern.Core.p1bStep2_tower_cover_smooth
