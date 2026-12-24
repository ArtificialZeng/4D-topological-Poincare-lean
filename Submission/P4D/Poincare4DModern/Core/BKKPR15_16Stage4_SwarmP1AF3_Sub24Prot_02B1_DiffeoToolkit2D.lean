import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protected Narrow-Shell Track — Module 02B1: 2D Smooth Diffeomorphism Toolkit
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02B1_DiffeoToolkit2D`)

Self-contained 2D smooth diffeomorphism primitives supporting `Sub24Prot_02B2_TwoShellGuideStrips4D`:

1. `sub24Prot_diffeo_of_bijective`: upgrades any global `C^∞` bijection `Euc 2 → Euc 2` with
   bijective `fderiv` everywhere to a smooth `Euc 2 ≃ₜ Euc 2` (`ContDiff ℝ ∞` both ways).
2. `sub24Prot_embeddedDisc_rescale` & `sub24Prot_embeddedDisc_shrink_exact`: rescales an
   `EmbeddedDisc2D` by `r ∈ (0, 1]` and produces a compactly-supported global `C^∞` diffeo
   performing the exact linear scaling `D.φ u ↦ D.φ (ε • u)` on `‖u‖ ≤ 1`.
3. `sub24Prot_embeddedDisc_extend_global`: extends any `EmbeddedDisc2D` from `closedBall 0 1`
   to a global `C^∞` diffeo `E : Euc 2 ≃ₜ Euc 2` via Banach contraction + radial shrink.
4. `sub24Prot_exists_reparam_two_pts`: explicit 1D `C^∞` strictly increasing diffeo `σ : ℝ ≃ₜ ℝ`
   mapping `0 ↦ 0, a₁ ↦ τ₁, a₂ ↦ τ₂, 1 ↦ 1` (`0 < a₁ < a₂ < 1`, `0 < τ₁ < τ₂ < 1`).
5. `sub24Prot_exists_box_slide_diffeo`: compactly-supported global `C^∞` diffeo supported in
   `(-1/4 - δ, 1/4 + δ) × (y_arc - δ, y_arc + δ)` translating `(-1/4, y_arc) ↦ (1/4, y_arc)`.
6. `sub24Prot_exists_diffeo_move_points_avoid_disc`: global `C^∞` diffeo of `Euc 2` fixing
   `D_avoid.disc ∪ Z_out ∪ (Metric.ball 0 R)ᶜ` and sending `n` distinct points `c r ↦ a r`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Classical

/-! ## Section 1: Global Diffeomorphism Upgrades & Exact Embedded-Disc Rescale/Shrink -/

section DiffeoBasics

/-- Upgrade a global `C^∞` bijection `f : Euc 2 → Euc 2` with bijective `fderiv` everywhere
to a global `C^∞` homeomorphism `Φ : Euc 2 ≃ₜ Euc 2` with `ContDiff ℝ ∞ Φ.symm`. -/
lemma sub24Prot_diffeo_of_bijective {f : Euc 2 → Euc 2}
    (hf_cd : ContDiff ℝ ∞ f) (hf_bij : Function.Bijective f)
    (hf_df : ∀ u : Euc 2, Function.Bijective (fderiv ℝ f u)) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      (∀ u, Φ u = f u) ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      ∀ u, Function.Bijective (fderiv ℝ Φ u) := by
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective f hf_bij
  have hinv_at : ∀ w : Euc 2, ContDiffAt ℝ ∞ e.symm w := fun w => by
    let u := e.symm w
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ f u).toLinearMap (hf_df u)).toContinuousLinearEquiv
    have hfd : HasFDerivAt f (L : Euc 2 →L[ℝ] Euc 2) u := by
      have hL : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ f u := ContinuousLinearMap.ext fun _ => rfl
      rw [hL]; exact (hf_cd.differentiable (by simp) u).hasFDerivAt
    let ph := (hf_cd.contDiffAt (x := u)).toOpenPartialHomeomorph f hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (f u) :=
      (hf_cd.contDiffAt (x := u)).to_localInverse hfd (by simp)
    have huw : f u = w := e.apply_symm_apply w
    have hsrc : w ∈ ph.target :=
      huw ▸ (hf_cd.contDiffAt (x := u)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev : e.symm =ᶠ[𝓝 w] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with y hy
      have h1 : f (ph.symm y) = y := ph.right_inv hy
      exact e.injective ((e.apply_symm_apply y).trans h1.symm)
    exact (huw ▸ hph_cd).congr_of_eventuallyEq hev
  have hinv_cd : ContDiff ℝ ∞ e.symm := contDiff_iff_contDiffAt.mpr hinv_at
  refine ⟨⟨e, hf_cd.continuous, hinv_cd.continuous⟩, fun _ => rfl, hf_cd, hinv_cd, hf_df⟩

/-- Every global `C^∞` diffeomorphism `Φ : Euc 2 ≃ₜ Euc 2` (`ContDiff ℝ ∞ Φ` and `ContDiff ℝ ∞ Φ.symm`)
automatically has bijective `fderiv` everywhere. -/
lemma sub24Prot_diffeo_bijective_fderiv {Φ : Euc 2 ≃ₜ Euc 2}
    (hcd : ContDiff ℝ ∞ Φ) (hinv : ContDiff ℝ ∞ Φ.symm) (u : Euc 2) :
    Function.Bijective (fderiv ℝ Φ u) := by
  have hcomp : (fderiv ℝ Φ.symm (Φ u)).comp (fderiv ℝ Φ u) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp u (hinv.differentiable (by simp) (Φ u)) (hcd.differentiable (by simp) u)]
    have hEq : (Φ.symm ∘ Φ : Euc 2 → Euc 2) = id := funext fun x => Φ.symm_apply_apply x
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ Φ u) := fun a b hab => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Rescale an `EmbeddedDisc2D` radially by `r ∈ (0, 1]`, producing an `EmbeddedDisc2D` with
`φ u = D.φ (r • u)` and `disc = D.φ '' closedBall 0 r`. -/
def sub24Prot_embeddedDisc_rescale (D : EmbeddedDisc2D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    EmbeddedDisc2D where
  φ := fun u => D.φ (r • u)
  φ_inv := fun y => r⁻¹ • D.φ_inv y
  openImg := D.φ '' Metric.ball (0 : Euc 2) (2 * r)
  isOpen_img := by
    have hsub : D.φ '' Metric.ball (0 : Euc 2) (2 * r) =
        D.openImg ∩ D.φ_inv ⁻¹' Metric.ball (0 : Euc 2) (2 * r) := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩
        have hv2 : v ∈ Metric.ball (0 : Euc 2) 2 :=
          Metric.ball_subset_ball (by linarith only [hr1]) hv
        exact ⟨D.maps_to ▸ ⟨v, hv2, rfl⟩, by rw [mem_preimage, D.left_inv v hv2]; exact hv⟩
      · rintro ⟨hy, hinv⟩
        exact ⟨D.φ_inv y, hinv, D.right_inv y hy⟩
    rw [hsub]
    exact D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_ball
  cd_φ := D.cd_φ.comp (contDiff_id.const_smul r).contDiffOn fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith only [hu, hr0, hr1]
  cd_inv := (contDiff_id.const_smul r⁻¹).comp_contDiffOn
    (D.cd_inv.mono fun y hy => by
      rcases hy with ⟨v, hv, rfl⟩
      rw [← D.maps_to]
      exact ⟨v, Metric.ball_subset_ball (by linarith only [hr1]) hv, rfl⟩)
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨r • u, ?_, rfl⟩
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hu, hr0]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨r⁻¹ • v, ?_, ?_⟩
      · rw [mem_ball_zero_iff] at hv ⊢
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
        have hmul : r⁻¹ * (2 * r) = 2 := by field_simp [hr0.ne']
        nlinarith only [hv, inv_pos.mpr hr0, hmul]
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  left_inv := fun u hu => by
    have hru : r • u ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hu, hr0, hr1]
    rw [D.left_inv _ hru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  right_inv := fun y hy => by
    rcases hy with ⟨v, hv, rfl⟩
    have hv2 : v ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball (by linarith only [hr1]) hv
    rw [D.left_inv v hv2, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

lemma sub24Prot_embeddedDisc_rescale_disc (D : EmbeddedDisc2D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (sub24Prot_embeddedDisc_rescale D hr0 hr1).disc = D.φ '' Metric.closedBall (0 : Euc 2) r := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r • u, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hu, hr0]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨r⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
      have hmul : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
      nlinarith only [hv, inv_pos.mpr hr0, hmul]
    · change D.φ (r • (r⁻¹ • v)) = D.φ v
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

lemma sub24Prot_embeddedDisc_rescale_bufferR (D : EmbeddedDisc2D) {r R_buf : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hR0 : 0 < R_buf) :
    (sub24Prot_embeddedDisc_rescale D hr0 hr1).bufferR R_buf =
      D.φ '' Metric.closedBall (0 : Euc 2) (R_buf * r) := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r • u, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hu, hr0]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨r⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
      have hmul : r⁻¹ * (R_buf * r) = R_buf := by field_simp [hr0.ne']
      nlinarith only [hv, inv_pos.mpr hr0, hmul, hR0]
    · change D.φ (r • (r⁻¹ • v)) = D.φ v
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

/-- Exact linear shrink of `D : EmbeddedDisc2D` supported inside `D.bufferR R_buf` (`1 < R_buf < 2`):
sends `D.φ u ↦ D.φ (ε • u)` on `‖u‖ ≤ 1` and fixes everything outside `D.bufferR R_buf`. -/
theorem sub24Prot_embeddedDisc_shrink_exact (D : EmbeddedDisc2D) {R_buf ε : ℝ}
    (hR1 : 1 < R_buf) (hR2 : R_buf < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ y, y ∉ D.bufferR R_buf → Ψ y = y ∧ Ψ.symm y = y) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → Ψ (D.φ u) = D.φ (ε • u)) := by
  classical
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd, hΦ_out, _⟩ := exists_radialShrink2DR_diffeo hR1 hε0 hε1
  have hΦ_ball2 : ∀ u ∈ Metric.ball (0 : Euc 2) 2, Φ u ∈ Metric.ball (0 : Euc 2) 2 := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    by_cases h : R_buf ≤ ‖u‖
    · rw [(hΦ_out u h).1]; exact hu
    · push Not at h
      rw [hΦ_eq]; dsimp only [radialShrink2DR]
      rw [norm_smul, Real.norm_eq_abs]
      have hsc_le : radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) ≤ 1 := by
        unfold radialShrink2DScaleR
        nlinarith only [hε1, Real.smoothTransition.le_one ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      have hsc_pos : 0 < radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) := by
        unfold radialShrink2DScaleR
        nlinarith only [hε0, hε1, Real.smoothTransition.nonneg ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      rw [abs_of_pos hsc_pos]; nlinarith only [h, hR2, hsc_le, norm_nonneg u]
  have hΦinv_ball2 : ∀ w ∈ Metric.ball (0 : Euc 2) 2, Φ.symm w ∈ Metric.ball (0 : Euc 2) 2 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    by_cases h : R_buf ≤ ‖w‖
    · rw [(hΦ_out w h).2]; exact hw
    · push Not at h
      by_contra hge; push Not at hge
      have h1 := (hΦ_out (Φ.symm w) (by linarith only [hge, hR2])).1
      rw [Φ.apply_symm_apply] at h1
      rw [← h1] at hge; linarith only [hge, hw]
  let f : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ (D.φ_inv y)) else y
  let g : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ.symm (D.φ_inv y)) else y
  have hbuf_cpt : IsCompact (D.bufferR R_buf) :=
    (isCompact_closedBall (0 : Euc 2) R_buf).image_of_continuousOn
      (D.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball hR2))
  have hbuf_sub : D.bufferR R_buf ⊆ D.openImg := by
    rw [← D.maps_to]; exact Set.image_mono (Metric.closedBall_subset_ball hR2)
  have hf_out : ∀ y, y ∉ D.bufferR R_buf → f y = y := fun y hy => by
    dsimp only [f]; split_ifs with h
    · have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).1, D.right_inv y h]
    · rfl
  have hg_out : ∀ y, y ∉ D.bufferR R_buf → g y = y := fun y hy => by
    dsimp only [g]; split_ifs with h
    · have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).2, D.right_inv y h]
    · rfl
  have hgf : ∀ y, g (f y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hfy_in : f y ∈ D.openImg := by
        dsimp only [f]; rw [ite_eq_left h, ← D.maps_to]; exact ⟨Φ (D.φ_inv y), hΦ_ball2 _ hu, rfl⟩
      have hfy : f y = D.φ (Φ (D.φ_inv y)) := by dsimp only [f]; rw [ite_eq_left h]
      change (if f y ∈ D.openImg then D.φ (Φ.symm (D.φ_inv (f y))) else f y) = y
      rw [ite_eq_left hfy_in, hfy, D.left_inv _ (hΦ_ball2 _ hu), Φ.symm_apply_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hf_out y hnot, hg_out y hnot]
  have hfg : ∀ y, f (g y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hgy_in : g y ∈ D.openImg := by
        dsimp only [g]; rw [ite_eq_left h, ← D.maps_to]; exact ⟨Φ.symm (D.φ_inv y), hΦinv_ball2 _ hu, rfl⟩
      have hgy : g y = D.φ (Φ.symm (D.φ_inv y)) := by dsimp only [g]; rw [ite_eq_left h]
      change (if g y ∈ D.openImg then D.φ (Φ (D.φ_inv (g y))) else g y) = y
      rw [ite_eq_left hgy_in, hgy, D.left_inv _ (hΦinv_ball2 _ hu), Φ.apply_symm_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hg_out y hnot, hf_out y hnot]
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦ_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦ_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [f]; exact ite_eq_left hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hf_out z hz)
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ.symm (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦinv_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦinv_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [g]; exact ite_eq_left hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hg_out z hz)
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf_cd.continuous, hg_cd.continuous⟩, hf_cd, hg_cd,
    fun y hy => ⟨hf_out y hy, hg_out y hy⟩, ?_⟩
  intro u hu
  have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) (mem_closedBall_zero_iff.mpr hu)
  have hmem : D.φ u ∈ D.openImg := by rw [← D.maps_to]; exact ⟨u, hu2, rfl⟩
  change f (D.φ u) = D.φ (ε • u)
  dsimp only [f]; rw [ite_eq_left hmem, D.left_inv u hu2, hΦ_eq, radialShrink2DR_on_unit hR1 hu]

end DiffeoBasics

/-! ## Section 2: Global `C^∞` Extension of `EmbeddedDisc2D` -/

section GlobalDiscExtension

/-- Smooth radial cutoff equal to `1` on `‖v‖ ≤ 1` and `0` on `‖v‖^2 ≥ 3`. -/
private def sub24ProtRadCutoff (v : Euc 2) : ℝ :=
  Real.smoothTransition ((3 - ‖v‖ ^ 2) / 2)

private lemma sub24ProtRadCutoff_contDiff : ContDiff ℝ ∞ sub24ProtRadCutoff := by
  unfold sub24ProtRadCutoff
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
    have : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ _ _ v v :=
      funext fun v => (real_inner_self_eq_norm_sq v).symm
    rw [this]; exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const 2)

private lemma sub24ProtRadCutoff_eq_one {v : Euc 2} (hv : ‖v‖ ≤ 1) : sub24ProtRadCutoff v = 1 := by
  unfold sub24ProtRadCutoff
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [hv, norm_nonneg v]

private lemma sub24ProtRadCutoff_eq_zero {v : Euc 2} (hv : (3 : ℝ) ≤ ‖v‖ ^ 2) :
    sub24ProtRadCutoff v = 0 := by
  unfold sub24ProtRadCutoff
  apply Real.smoothTransition.zero_of_nonpos
  linarith only [hv]

set_option maxHeartbeats 800000 in
/-- **2D Smooth Disc Extension Theorem (`sub24Prot_embeddedDisc_extend_global`)**:
Every `D : EmbeddedDisc2D` extends from `closedBall (0 : Euc 2) 1` to a global `C^∞`
diffeomorphism `E : Euc 2 ≃ₜ Euc 2`. -/
theorem sub24Prot_embeddedDisc_extend_global (D : EmbeddedDisc2D) :
    ∃ E : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ E ∧
      ContDiff ℝ ∞ E.symm ∧
      (∀ u : Euc 2, Function.Bijective (fderiv ℝ E u)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → E u = D.φ u) := by
  classical
  -- Step 1: Invertible linearization `L₀ = fderiv D.φ 0`.
  have h02 : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_self (by norm_num)
  have hD0_in : D.φ 0 ∈ D.openImg := D.maps_to ▸ ⟨0, h02, rfl⟩
  have hφ_cd0 : ContDiffAt ℝ ∞ D.φ 0 := D.cd_φ.contDiffAt (Metric.isOpen_ball.mem_nhds h02)
  have hinv_cd0 : ContDiffAt ℝ ∞ D.φ_inv (D.φ 0) := D.cd_inv.contDiffAt (D.isOpen_img.mem_nhds hD0_in)
  have hcomp0 : (fderiv ℝ D.φ_inv (D.φ 0)).comp (fderiv ℝ D.φ 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp 0 (hinv_cd0.differentiableAt (by simp)) (hφ_cd0.differentiableAt (by simp))]
    have hev : (D.φ_inv ∘ D.φ) =ᶠ[𝓝 (0 : Euc 2)] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h02) fun u hu => D.left_inv u hu
    rw [hev.fderiv_eq, fderiv_id]
  have hL0_inj : Function.Injective (fderiv ℝ D.φ 0) := fun a b hab => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp0
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  have hL0_bij : Function.Bijective (fderiv ℝ D.φ 0) :=
    ⟨hL0_inj, LinearMap.injective_iff_surjective.mp hL0_inj⟩
  let L0 : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ D.φ 0).toLinearMap hL0_bij).toContinuousLinearEquiv
  -- Step 2: Normalized remainder `g u = L0.symm (D.φ u - D.φ 0) - u` with `g 0 = 0`, `fderiv g 0 = 0`.
  let g : Euc 2 → Euc 2 := fun u => L0.symm (D.φ u - D.φ 0) - u
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) 2) :=
    (L0.symm.contDiff.comp_contDiffOn (D.cd_φ.sub contDiffOn_const)).sub contDiffOn_id
  have hg0 : g 0 = 0 := by simp [g]
  have hg_fd0 : fderiv ℝ g 0 = 0 := by
    have h1 : HasFDerivAt (fun u => D.φ u - D.φ 0) (L0 : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hEq : (L0 : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ D.φ 0 := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]
      exact (hφ_cd0.differentiableAt (by simp)).hasFDerivAt.sub_const (D.φ 0)
    have h2 : HasFDerivAt g ((L0.symm.toContinuousLinearMap.comp L0.toContinuousLinearMap) -
        ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (L0.symm.hasFDerivAt.comp 0 h1).sub (hasFDerivAt_id 0)
    rw [h2.fderiv]
    ext v; simp
  -- Step 3: Global derivative bound `M` for `sub24ProtRadCutoff`.
  have hχ_fd_cont : Continuous (fderiv ℝ sub24ProtRadCutoff) :=
    sub24ProtRadCutoff_contDiff.continuous_fderiv (by simp)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc 2) 2).exists_bound_of_continuousOn hχ_fd_cont.continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hχ_bound : ∀ v : Euc 2, ‖fderiv ℝ sub24ProtRadCutoff v‖ ≤ M := fun v => by
    by_cases hv : ‖v‖ ≤ 2
    · exact (hM0 v (mem_closedBall_zero_iff.mpr hv)).trans (le_max_left _ _)
    · push Not at hv
      have hopen : IsOpen {w : Euc 2 | (3 : ℝ) < ‖w‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      have hv3 : (3 : ℝ) < ‖v‖ ^ 2 := by nlinarith only [hv]
      have hev : sub24ProtRadCutoff =ᶠ[𝓝 v] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hv3) fun w hw => sub24ProtRadCutoff_eq_zero hw.le
      rw [hev.fderiv_eq, fderiv_const_apply]; simp [hM_pos.le]
  -- Step 4: Choose `r ∈ (0, 1/2)` with `‖fderiv g u‖ ≤ ε := 1 / (4 * M + 4)` on `ball 0 (2 * r)`.
  let ε : ℝ := 1 / (4 * M + 4)
  have hε_pos : 0 < ε := by positivity
  have hg_fd_cont : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h02)).continuousAt_fderiv (by simp)
  obtain ⟨r0, hr0_pos, hr0_bd⟩ := Metric.continuousAt_iff.mp hg_fd_cont ε hε_pos
  let r : ℝ := min (r0 / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith only [hr0_pos]) (by norm_num)
  have hr_lt1 : 2 * r < 1 := by linarith only [min_le_right (r0 / 4) (1 / 4 : ℝ)]
  have h2r_lt2 : 2 * r < 2 := by linarith only [hr_lt1]
  have hgf_le : ∀ u ∈ Metric.ball (0 : Euc 2) (2 * r), ‖fderiv ℝ g u‖ ≤ ε := fun u hu => by
    have hu0 : dist u 0 < r0 := by
      rw [dist_zero_right]
      linarith only [mem_ball_zero_iff.mp hu, min_le_left (r0 / 4) (1 / 4 : ℝ), hr0_pos]
    have h := hr0_bd hu0
    rw [hg_fd0, dist_zero_right] at h
    exact h.le
  have hg_norm_le : ∀ u ∈ Metric.ball (0 : Euc 2) (2 * r), ‖g u‖ ≤ 2 * ε * r := fun u hu => by
    have hdiff : ∀ x ∈ Metric.ball (0 : Euc 2) (2 * r), DifferentiableAt ℝ g x := fun x hx =>
      (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball h2r_lt2.le hx))).differentiableAt (by simp)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hgf_le (convex_ball (0 : Euc 2) (2 * r))
      (mem_ball_self (by linarith only [hr_pos])) hu
    rw [hg0, sub_zero, sub_zero] at hmv
    have hu_lt : ‖u‖ < 2 * r := mem_ball_zero_iff.mp hu
    nlinarith only [hmv, hu_lt, hε_pos]
  -- Step 5: Globally defined `h(u) = χ₀(r⁻¹ • u) • g(u)` on `ball 0 (2*r)` and `0` outside.
  let h : Euc 2 → Euc 2 := fun u =>
    if u ∈ Metric.ball (0 : Euc 2) (2 * r) then sub24ProtRadCutoff (r⁻¹ • u) • g u else 0
  have hh_zero_far : ∀ u : Euc 2, (9 / 5 : ℝ) * r < ‖u‖ → h u = 0 := fun u hu => by
    dsimp only [h]; split_ifs with hmem
    · have hsq : (3 : ℝ) ≤ ‖r⁻¹ • u‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]
        have hr_inv : r⁻¹ * ((9 / 5 : ℝ) * r) = 9 / 5 := by field_simp [hr_pos.ne']
        have hgt : (9 / 5 : ℝ) < r⁻¹ * ‖u‖ := by nlinarith only [hu, inv_pos.mpr hr_pos, hr_inv]
        nlinarith only [hgt]
      rw [sub24ProtRadCutoff_eq_zero hsq, zero_smul]
    · rfl
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : u ∈ Metric.ball (0 : Euc 2) (2 * r)
    · have hcd_loc : ContDiffOn ℝ ∞ (fun x => sub24ProtRadCutoff (r⁻¹ • x) • g x)
          (Metric.ball (0 : Euc 2) (2 * r)) :=
        (sub24ProtRadCutoff_contDiff.comp (contDiff_id.const_smul r⁻¹)).contDiffOn.smul
          (hg_cd.mono (Metric.ball_subset_ball h2r_lt2.le))
      exact (hcd_loc.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun x hx => by dsimp only [h]; exact ite_eq_left hx)
    · have hgt : (9 / 5 : ℝ) * r < ‖u‖ := by
        have hge : 2 * r ≤ ‖u‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hu)
        linarith only [hge, hr_pos]
      have hopen : IsOpen {x : Euc 2 | (9 / 5 : ℝ) * r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx => hh_zero_far x hx)
  have hh_fd_le : ∀ u : Euc 2, ‖fderiv ℝ h u‖ ≤ 1 / 2 := fun u => by
    by_cases hu : u ∈ Metric.ball (0 : Euc 2) (2 * r)
    · have hev : h =ᶠ[𝓝 u] fun x => sub24ProtRadCutoff (r⁻¹ • x) • g x :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun x hx => by dsimp only [h]; exact ite_eq_left hx
      rw [hev.fderiv_eq]
      let sc : Euc 2 →L[ℝ] Euc 2 := r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
      have hχd : HasFDerivAt (fun x => sub24ProtRadCutoff (r⁻¹ • x))
          ((fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)).comp sc) u :=
        (sub24ProtRadCutoff_contDiff.differentiable (by simp) _).hasFDerivAt.comp u sc.hasFDerivAt
      have hgd : HasFDerivAt g (fderiv ℝ g u) u :=
        ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball h2r_lt2.le hu))).differentiableAt (by simp)).hasFDerivAt
      have hsm := hχd.smul hgd
      have hfd_sm : fderiv ℝ (fun x => sub24ProtRadCutoff (r⁻¹ • x) • g x) u =
          sub24ProtRadCutoff (r⁻¹ • u) • fderiv ℝ g u +
            ((fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)).comp sc).smulRight (g u) := hsm.fderiv
      rw [hfd_sm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      change ‖sub24ProtRadCutoff (r⁻¹ • u) • (fderiv ℝ g u) v +
        ((fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)) (r⁻¹ • v)) • g u‖ ≤ 1 / 2 * ‖v‖
      have h1 : ‖((fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)) (r⁻¹ • v)) • g u‖ ≤
          (M * r⁻¹ * ‖v‖) * (2 * ε * r) := by
        rw [norm_smul, Real.norm_eq_abs]
        have ha : |(fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)) (r⁻¹ • v)| ≤ M * r⁻¹ * ‖v‖ := by
          have hb := (fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)).le_opNorm (r⁻¹ • v)
          rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le] at hb
          have hcm := hχ_bound (r⁻¹ • u)
          exact hb.trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hcm (mul_nonneg (inv_pos.mpr hr_pos).le (norm_nonneg v)))
        exact mul_le_mul ha (hg_norm_le u hu) (norm_nonneg _) (by positivity)
      have h2 : ‖sub24ProtRadCutoff (r⁻¹ • u) • (fderiv ℝ g u) v‖ ≤ ε * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hχ1 : |sub24ProtRadCutoff (r⁻¹ • u)| ≤ 1 := by
          unfold sub24ProtRadCutoff
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have hgb : ‖(fderiv ℝ g u) v‖ ≤ ε * ‖v‖ :=
          ((fderiv ℝ g u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hgf_le u hu) (norm_nonneg v))
        nlinarith only [hχ1, hgb, norm_nonneg ((fderiv ℝ g u) v)]
      have htri := norm_add_le
        (sub24ProtRadCutoff (r⁻¹ • u) • (fderiv ℝ g u) v)
        (((fderiv ℝ sub24ProtRadCutoff (r⁻¹ • u)) (r⁻¹ • v)) • g u)
      have hr_cancel : M * r⁻¹ * ‖v‖ * (2 * ε * r) = 2 * M * ε * ‖v‖ := by
        field_simp [hr_pos.ne']
      have hsum : (2 * M + 1) * ε ≤ 1 / 2 := by
        dsimp only [ε]; rw [mul_one_div, div_le_div_iff₀ (by linarith only [hM_pos]) (by norm_num)]
        linarith only [hM_pos]
      nlinarith only [htri, h1, h2, hr_cancel, hsum, norm_nonneg v]
    · have hgt : (9 / 5 : ℝ) * r < ‖u‖ := by
        have hge : 2 * r ≤ ‖u‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hu)
        linarith only [hge, hr_pos]
      have hopen : IsOpen {x : Euc 2 | (9 / 5 : ℝ) * r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hev : h =ᶠ[𝓝 u] fun _ => (0 : Euc 2) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx => hh_zero_far x hx
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hh_lip : LipschitzWith (1 / 2 : NNReal) h :=
    LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
      rw [dist_eq_norm, dist_eq_norm]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hh_cd.differentiable (by simp) x) (fun x _ => hh_fd_le x)
        convex_univ (Set.mem_univ u₂) (Set.mem_univ u₁)
      simpa using hmv
  -- Step 6: `φ_ext u = u + h u` is a global `C^∞` diffeomorphism by Banach fixed point!
  let φ_ext : Euc 2 → Euc 2 := fun u => u + h u
  have hφext_cd : ContDiff ℝ ∞ φ_ext := contDiff_id.add hh_cd
  have hφext_bij : Function.Bijective φ_ext := by
    constructor
    · intro u₁ u₂ hEq
      have hdist : dist (h u₁) (h u₂) ≤ (1 / 2 : ℝ) * dist u₁ u₂ := by
        simpa using hh_lip.dist_le_mul u₁ u₂
      have hsub : u₁ - u₂ = -(h u₁ - h u₂) := by
        rw [← sub_eq_zero]
        calc (u₁ - u₂) - -(h u₁ - h u₂) = (u₁ + h u₁) - (u₂ + h u₂) := by abel
          _ = 0 := sub_eq_zero.mpr hEq
      have hn : ‖u₁ - u₂‖ = ‖h u₁ - h u₂‖ := by rw [hsub, norm_neg]
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have h0 : ‖u₁ - u₂‖ = 0 := by nlinarith only [hdist, hn, norm_nonneg (u₁ - u₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · intro y
      let T : Euc 2 → Euc 2 := fun u => y - h u
      have hT : ContractingWith (1 / 2 : NNReal) T := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
        change dist (y - h u₁) (y - h u₂) ≤ _
        rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
        simpa using hh_lip.dist_le_mul u₁ u₂
      obtain ⟨u, hu, _, _⟩ := hT.exists_fixedPoint 0 (by simp)
      refine ⟨u, ?_⟩
      change u + h u = y
      calc u + h u = (y - h u) + h u := congrArg (· + h u) hu.symm
        _ = y := sub_add_cancel y (h u)
  have hφext_df : ∀ u : Euc 2, Function.Bijective (fderiv ℝ φ_ext u) := fun u => by
    have hfd : fderiv ℝ φ_ext u = ContinuousLinearMap.id ℝ (Euc 2) + fderiv ℝ h u :=
      ((hasFDerivAt_id u).add (hh_cd.differentiable (by simp) u).hasFDerivAt).fderiv
    have hinj : Function.Injective (fderiv ℝ φ_ext u) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hfd] at hv
      have hv_add : v + (fderiv ℝ h u) v = 0 := hv
      have hv_eq : v = -(fderiv ℝ h u v) := eq_neg_of_add_eq_zero_left hv_add
      have hn : ‖v‖ = ‖fderiv ℝ h u v‖ := (congrArg norm hv_eq).trans (norm_neg _)
      have hle : ‖fderiv ℝ h u v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
        ((fderiv ℝ h u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hh_fd_le u) (norm_nonneg v))
      exact norm_eq_zero.mp (by nlinarith only [hn, hle, norm_nonneg v])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨Φ_ext, hΦext_eq, hΦext_cd, hΦext_inv_cd, _⟩ :=
    sub24Prot_diffeo_of_bijective hφext_cd hφext_bij hφext_df
  -- Step 7: Affine lift `E_tiny` agrees with `D.φ` on `closedBall 0 r`, then expand via `H_sh.symm`!
  let E_aff : Euc 2 ≃ₜ Euc 2 :=
    (L0.toHomeomorph).trans (Homeomorph.addLeft (D.φ 0))
  have hEaff_cd : ContDiff ℝ ∞ E_aff := contDiff_const.add L0.contDiff
  have hEaff_inv_cd : ContDiff ℝ ∞ E_aff.symm :=
    L0.symm.contDiff.comp (contDiff_const.add contDiff_id)
  let E_tiny : Euc 2 ≃ₜ Euc 2 := Φ_ext.trans E_aff
  have hEtiny_eq : ∀ u : Euc 2, ‖u‖ ≤ r → E_tiny u = D.φ u := fun u hu => by
    have hu2r : u ∈ Metric.ball (0 : Euc 2) (2 * r) := by
      rw [mem_ball_zero_iff]; linarith only [hu, hr_pos]
    have hru1 : ‖r⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]
      have hmul : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_pos.ne'
      nlinarith only [hu, inv_pos.mpr hr_pos, hmul]
    have hhu : h u = g u := by
      dsimp only [h]; rw [ite_eq_left hu2r, sub24ProtRadCutoff_eq_one hru1, one_smul]
    change D.φ 0 + L0 (Φ_ext u) = D.φ u
    rw [hΦext_eq, show φ_ext u = u + g u from by dsimp only [φ_ext]; rw [hhu]]
    have : u + g u = L0.symm (D.φ u - D.φ 0) := by dsimp only [g]; abel
    rw [this, L0.apply_symm_apply]; abel
  let r_half : ℝ := r / 2
  have hrh_pos : 0 < r_half := half_pos hr_pos
  have hrh_lt1 : r_half < 1 := by dsimp only [r_half]; linarith only [hr_lt1]
  obtain ⟨H_sh, hHsh_cd, hHsh_inv_cd, _, hHsh_lin⟩ :=
    sub24Prot_embeddedDisc_shrink_exact D (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
      hrh_pos hrh_lt1
  let Sc2 : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun u => r_half • u
      invFun := fun u => r_half⁻¹ • u
      left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hrh_pos.ne', one_smul]
      right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrh_pos.ne', one_smul]
      continuous_toFun := continuous_id.const_smul r_half
      continuous_invFun := continuous_id.const_smul r_half⁻¹ }
  have hSc2_cd : ContDiff ℝ ∞ Sc2 := contDiff_id.const_smul r_half
  have hSc2_inv_cd : ContDiff ℝ ∞ Sc2.symm := contDiff_id.const_smul r_half⁻¹
  let E : Euc 2 ≃ₜ Euc 2 := Sc2.trans (E_tiny.trans H_sh.symm)
  have hE_cd : ContDiff ℝ ∞ E := hHsh_inv_cd.comp ((hEaff_cd.comp hΦext_cd).comp hSc2_cd)
  have hE_inv_cd : ContDiff ℝ ∞ E.symm := hSc2_inv_cd.comp ((hΦext_inv_cd.comp hEaff_inv_cd).comp hHsh_cd)
  refine ⟨E, hE_cd, hE_inv_cd, sub24Prot_diffeo_bijective_fderiv hE_cd hE_inv_cd, fun u hu => ?_⟩
  change H_sh.symm (E_tiny (r_half • u)) = D.φ u
  have hru : ‖r_half • u‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hrh_pos.le]
    dsimp only [r_half]; nlinarith only [hu, hr_pos]
  rw [hEtiny_eq _ hru, ← hHsh_lin u hu, H_sh.symm_apply_apply]

end GlobalDiscExtension

/-! ## Section 3: 1D Two-Point Smooth Reparametrization -/

section Reparam1D

/-- Explicit 1D `C^∞` strictly increasing diffeomorphism `σ : ℝ ≃ₜ ℝ` mapping
`0 ↦ 0, a₁ ↦ τ₁, a₂ ↦ τ₂, 1 ↦ 1` (`0 < a₁ < a₂ < 1`, `0 < τ₁ < τ₂ < 1`). -/
theorem sub24Prot_exists_reparam_two_pts {a₁ a₂ τ₁ τ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < 1)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < 1) :
    ∃ σ : ℝ ≃ₜ ℝ,
      ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧ StrictMono σ ∧
      σ 0 = 0 ∧ σ a₁ = τ₁ ∧ σ a₂ = τ₂ ∧ σ 1 = 1 := by
  let δ : ℝ := (1 / 2 : ℝ) * min (τ₁ / a₁) (min ((τ₂ - τ₁) / (a₂ - a₁)) ((1 - τ₂) / (1 - a₂)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < τ₁ / a₁ := div_pos hτ₁ ha₁
    have h2 : 0 < (τ₂ - τ₁) / (a₂ - a₁) := div_pos (sub_pos.mpr hτ₁₂) (sub_pos.mpr ha₁₂)
    have h3 : 0 < (1 - τ₂) / (1 - a₂) := div_pos (sub_pos.mpr hτ₂) (sub_pos.mpr ha₂)
    have hm : 0 < min (τ₁ / a₁) (min ((τ₂ - τ₁) / (a₂ - a₁)) ((1 - τ₂) / (1 - a₂))) :=
      lt_min h1 (lt_min h2 h3)
    linarith only [hm]
  have hc₁_pos : 0 < τ₁ - δ * a₁ := by
    have hle : δ ≤ (1 / 2 : ℝ) * (τ₁ / a₁) := by
      dsimp only [δ]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hmul : δ * a₁ ≤ (1 / 2 : ℝ) * τ₁ := by
      have h1 : δ * a₁ ≤ ((1 / 2 : ℝ) * (τ₁ / a₁)) * a₁ := mul_le_mul_of_nonneg_right hle ha₁.le
      have h2 : ((1 / 2 : ℝ) * (τ₁ / a₁)) * a₁ = (1 / 2 : ℝ) * τ₁ := by field_simp [ha₁.ne']
      linarith only [h1, h2]
    linarith only [hmul, hτ₁]
  have hc₂_pos : 0 < (τ₂ - τ₁) - δ * (a₂ - a₁) := by
    have hle : δ ≤ (1 / 2 : ℝ) * ((τ₂ - τ₁) / (a₂ - a₁)) := by
      dsimp only [δ]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hmul : δ * (a₂ - a₁) ≤ (1 / 2 : ℝ) * (τ₂ - τ₁) := by
      have h1 : δ * (a₂ - a₁) ≤ ((1 / 2 : ℝ) * ((τ₂ - τ₁) / (a₂ - a₁))) * (a₂ - a₁) :=
        mul_le_mul_of_nonneg_right hle (sub_pos.mpr ha₁₂).le
      have h2 : ((1 / 2 : ℝ) * ((τ₂ - τ₁) / (a₂ - a₁))) * (a₂ - a₁) = (1 / 2 : ℝ) * (τ₂ - τ₁) := by
        field_simp [(sub_pos.mpr ha₁₂).ne']
      linarith only [h1, h2]
    linarith only [hmul, hτ₁₂]
  have hc₃_pos : 0 < (1 - τ₂) - δ * (1 - a₂) := by
    have hle : δ ≤ (1 / 2 : ℝ) * ((1 - τ₂) / (1 - a₂)) := by
      dsimp only [δ]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hmul : δ * (1 - a₂) ≤ (1 / 2 : ℝ) * (1 - τ₂) := by
      have h1 : δ * (1 - a₂) ≤ ((1 / 2 : ℝ) * ((1 - τ₂) / (1 - a₂))) * (1 - a₂) :=
        mul_le_mul_of_nonneg_right hle (sub_pos.mpr ha₂).le
      have h2 : ((1 / 2 : ℝ) * ((1 - τ₂) / (1 - a₂))) * (1 - a₂) = (1 / 2 : ℝ) * (1 - τ₂) := by
        field_simp [(sub_pos.mpr ha₂).ne']
      linarith only [h1, h2]
    linarith only [hmul, hτ₂]
  let c₁ : ℝ := τ₁ - δ * a₁
  let c₂ : ℝ := (τ₂ - τ₁) - δ * (a₂ - a₁)
  let c₃ : ℝ := (1 - τ₂) - δ * (1 - a₂)
  let f : ℝ → ℝ := fun t =>
    δ * t + c₁ * Real.smoothTransition (t / a₁) +
      c₂ * Real.smoothTransition ((t - a₁) / (a₂ - a₁)) +
      c₃ * Real.smoothTransition ((t - a₂) / (1 - a₂))
  have hf_cd : ContDiff ℝ ∞ f :=
    (((contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const a₁)))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (a₂ - a₁))))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (1 - a₂))))
  have hstep_le : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → δ * (t₂ - t₁) ≤ f t₂ - f t₁ := fun t₁ t₂ hle => by
    have hm1 := monotone_smoothTransition (div_le_div_of_nonneg_right hle ha₁.le)
    have hm2 := monotone_smoothTransition (div_le_div_of_nonneg_right (sub_le_sub_right hle a₁) (sub_pos.mpr ha₁₂).le)
    have hm3 := monotone_smoothTransition (div_le_div_of_nonneg_right (sub_le_sub_right hle a₂) (sub_pos.mpr ha₂).le)
    dsimp only [f]
    nlinarith only [hc₁_pos, hc₂_pos, hc₃_pos, hm1, hm2, hm3]
  have hf_strict : StrictMono f := fun t₁ t₂ hlt => by
    have := hstep_le t₁ t₂ hlt.le
    nlinarith only [this, hδ_pos, hlt]
  have hf_deriv_pos : ∀ t : ℝ, δ ≤ deriv f t := fun t => by
    have hd0 : HasDerivAt (fun x => δ * x) δ t := by simpa using (hasDerivAt_id t).const_mul δ
    have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hd1 : HasDerivAt (fun x => c₁ * Real.smoothTransition (x / a₁))
        (c₁ * (deriv Real.smoothTransition (t / a₁) * a₁⁻¹)) t := by
      have hlin : HasDerivAt (fun x => x / a₁) a₁⁻¹ t := by simpa using (hasDerivAt_id t).div_const a₁
      exact ((hst_cd.differentiable (by simp) _).hasDerivAt.comp t hlin).const_mul c₁
    have hd2 : HasDerivAt (fun x => c₂ * Real.smoothTransition ((x - a₁) / (a₂ - a₁)))
        (c₂ * (deriv Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * (a₂ - a₁)⁻¹)) t := by
      have hlin : HasDerivAt (fun x => (x - a₁) / (a₂ - a₁)) (a₂ - a₁)⁻¹ t := by
        simpa using ((hasDerivAt_id t).sub_const a₁).div_const (a₂ - a₁)
      exact ((hst_cd.differentiable (by simp) _).hasDerivAt.comp t hlin).const_mul c₂
    have hd3 : HasDerivAt (fun x => c₃ * Real.smoothTransition ((x - a₂) / (1 - a₂)))
        (c₃ * (deriv Real.smoothTransition ((t - a₂) / (1 - a₂)) * (1 - a₂)⁻¹)) t := by
      have hlin : HasDerivAt (fun x => (x - a₂) / (1 - a₂)) (1 - a₂)⁻¹ t := by
        simpa using ((hasDerivAt_id t).sub_const a₂).div_const (1 - a₂)
      exact ((hst_cd.differentiable (by simp) _).hasDerivAt.comp t hlin).const_mul c₃
    have hd_all : HasDerivAt f
        (δ + c₁ * (deriv Real.smoothTransition (t / a₁) * a₁⁻¹) +
          c₂ * (deriv Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * (a₂ - a₁)⁻¹) +
          c₃ * (deriv Real.smoothTransition ((t - a₂) / (1 - a₂)) * (1 - a₂)⁻¹)) t :=
      ((hd0.add hd1).add hd2).add hd3
    rw [hd_all.deriv]
    have h1 : 0 ≤ c₁ * (deriv Real.smoothTransition (t / a₁) * a₁⁻¹) :=
      mul_nonneg hc₁_pos.le (mul_nonneg (deriv_smoothTransition_nonneg _) (inv_pos.mpr ha₁).le)
    have h2 : 0 ≤ c₂ * (deriv Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * (a₂ - a₁)⁻¹) :=
      mul_nonneg hc₂_pos.le (mul_nonneg (deriv_smoothTransition_nonneg _) (inv_pos.mpr (sub_pos.mpr ha₁₂)).le)
    have h3 : 0 ≤ c₃ * (deriv Real.smoothTransition ((t - a₂) / (1 - a₂)) * (1 - a₂)⁻¹) :=
      mul_nonneg hc₃_pos.le (mul_nonneg (deriv_smoothTransition_nonneg _) (inv_pos.mpr (sub_pos.mpr ha₂)).le)
    linarith only [h1, h2, h3]
  have hf_surj : Function.Surjective f := fun y => by
    let R : ℝ := |y - f 0| / δ + 1
    have hR_pos : 0 < R := by positivity
    have hlo : f (-R) ≤ y := by
      have h := hstep_le (-R) 0 (by linarith only [hR_pos])
      have hmul : δ * (|y - f 0| / δ) = |y - f 0| := mul_div_cancel₀ _ hδ_pos.ne'
      have hge : |y - f 0| ≤ δ * R := by dsimp only [R]; nlinarith only [hmul, hδ_pos]
      linarith only [h, hge, neg_abs_le (y - f 0)]
    have hhi : y ≤ f R := by
      have h := hstep_le 0 R hR_pos.le
      have hmul : δ * (|y - f 0| / δ) = |y - f 0| := mul_div_cancel₀ _ hδ_pos.ne'
      have hge : |y - f 0| ≤ δ * R := by dsimp only [R]; nlinarith only [hmul, hδ_pos]
      linarith only [h, hge, le_abs_self (y - f 0)]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith only [hR_pos] : -R ≤ R)
      hf_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩
  have hinv_at : ∀ y : ℝ, ContDiffAt ℝ ∞ e.symm y := fun y => by
    let t := e.symm y
    have hd_pos : 0 < deriv f t := lt_of_lt_of_le hδ_pos (hf_deriv_pos t)
    have hfd_has : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t)) t :=
      (hf_cd.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    have hfd_bij : Function.Bijective (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t)) :=
      ⟨fun a b hab => by simpa [hd_pos.ne'] using hab,
        fun b => ⟨b * (deriv f t)⁻¹, by simp [mul_assoc, inv_mul_cancel₀ hd_pos.ne']⟩⟩
    let L' : ℝ ≃L[ℝ] ℝ :=
      (LinearEquiv.ofBijective (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f t)).toLinearMap
        hfd_bij).toContinuousLinearEquiv
    have hfd : HasFDerivAt f (L' : ℝ →L[ℝ] ℝ) t := hfd_has
    let ph := (hf_cd.contDiffAt (x := t)).toOpenPartialHomeomorph f hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (f t) :=
      (hf_cd.contDiffAt (x := t)).to_localInverse hfd (by simp)
    have hty : f t = y := e.apply_symm_apply y
    have hsrc : y ∈ ph.target :=
      hty ▸ (hf_cd.contDiffAt (x := t)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with z hz
      exact e.injective ((e.apply_symm_apply z).trans (ph.right_inv hz).symm)
    exact (hty ▸ hph_cd).congr_of_eventuallyEq hev
  have hinv_cd : ContDiff ℝ ∞ e.symm := contDiff_iff_contDiffAt.mpr hinv_at
  refine ⟨⟨e, hf_cd.continuous, hinv_cd.continuous⟩, hf_cd, hinv_cd, hf_strict, ?_, ?_, ?_, ?_⟩
  · change f 0 = 0
    dsimp only [f]
    rw [zero_div, Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ha₁]) (sub_pos.mpr ha₁₂).le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ha₁, ha₁₂]) (sub_pos.mpr ha₂).le)]
    ring
  · change f a₁ = τ₁
    dsimp only [f, c₁]
    rw [div_self ha₁.ne', Real.smoothTransition.one_of_one_le le_rfl,
      sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ha₁₂]) (sub_pos.mpr ha₂).le)]
    ring
  · change f a₂ = τ₂
    dsimp only [f, c₁, c₂]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha₁).mpr ha₁₂.le),
      div_self (sub_pos.mpr ha₁₂).ne', Real.smoothTransition.one_of_one_le le_rfl,
      sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl]
    ring
  · change f 1 = 1
    dsimp only [f, c₁, c₂, c₃]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha₁).mpr (by linarith only [ha₁₂, ha₂])),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr ha₁₂)).mpr (by linarith only [ha₂])),
      div_self (sub_pos.mpr ha₂).ne', Real.smoothTransition.one_of_one_le le_rfl]
    ring

end Reparam1D

/-! ## Section 4: Box Slide & Transitivity Diffeomorphism Avoiding an Embedded Disc -/

section BoxSlideAndTransitivity

/-- Smooth 1D bump equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)` (`a ≤ b`, `0 < δ`). -/
private def sub24ProtBump1D (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ)) / δ) * Real.smoothTransition (((b + δ) - t) / δ)

private lemma sub24ProtBump1D_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (sub24ProtBump1D a b δ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))

private lemma sub24ProtBump1D_nonneg (a b δ t : ℝ) : 0 ≤ sub24ProtBump1D a b δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma sub24ProtBump1D_le_one (a b δ t : ℝ) : sub24ProtBump1D a b δ t ≤ 1 := by
  unfold sub24ProtBump1D
  have h1 := Real.smoothTransition.le_one ((t - (a - δ)) / δ)
  have h2 := Real.smoothTransition.le_one (((b + δ) - t) / δ)
  nlinarith only [h1, h2, Real.smoothTransition.nonneg ((t - (a - δ)) / δ),
    Real.smoothTransition.nonneg (((b + δ) - t) / δ)]

private lemma sub24ProtBump1D_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht1 : a ≤ t) (ht2 : t ≤ b) :
    sub24ProtBump1D a b δ t = 1 := by
  unfold sub24ProtBump1D
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith only [ht1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith only [ht2])), mul_one]

private lemma sub24ProtBump1D_eq_zero {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ ∨ b + δ ≤ t) :
    sub24ProtBump1D a b δ t = 0 := by
  unfold sub24ProtBump1D
  rcases ht with h1 | h2
  · have hz : Real.smoothTransition ((t - (a - δ)) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hδ.le)
    rw [hz, zero_mul]
  · have hz : Real.smoothTransition (((b + δ) - t) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hδ.le)
    rw [hz, mul_zero]

/-- **Compactly-Supported Box Slide Diffeomorphism (`sub24Prot_exists_box_slide_diffeo`)**:
Builds a global `C^∞` diffeo `S : Euc 2 ≃ₜ Euc 2` supported inside
`(-1/4 - δ, 1/4 + δ) × (y_arc - δ, y_arc + δ)` that translates `(-1/4, y_arc) ↦ (1/4, y_arc)`. -/
theorem sub24Prot_exists_box_slide_diffeo (y_arc : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ S ∧
      ContDiff ℝ ∞ S.symm ∧
      (∀ u : Euc 2, ¬ (|u 0| < 1 / 4 + δ ∧ |u 1 - y_arc| < δ) → S u = u ∧ S.symm u = u) ∧
      S (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
  let bx : ℝ → ℝ := sub24ProtBump1D (-(1 / 4 : ℝ)) (1 / 4 : ℝ) (δ / 2)
  let by_ : ℝ → ℝ := sub24ProtBump1D y_arc y_arc (δ / 2)
  have hbx_cd : ContDiff ℝ ∞ bx := sub24ProtBump1D_contDiff _ _ _
  have hby_cd : ContDiff ℝ ∞ by_ := sub24ProtBump1D_contDiff _ _ _
  have hδ2 : 0 < δ / 2 := half_pos hδ
  -- Bound `|deriv bx x|` globally on `ℝ`.
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -(1 / 4 : ℝ) - δ) (b := (1 / 4 : ℝ) + δ)).exists_bound_of_continuousOn
    (hbx_cd.continuous_deriv (by simp)).continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbx_deriv_le : ∀ x : ℝ, |deriv bx x| ≤ M := fun x => by
    by_cases hx : x ∈ Set.Icc (-(1 / 4 : ℝ) - δ) ((1 / 4 : ℝ) + δ)
    · rw [← Real.norm_eq_abs]; exact (hM0 x hx).trans (le_max_left _ _)
    · have hfar : x < -(1 / 4 : ℝ) - δ / 2 ∨ (1 / 4 : ℝ) + δ / 2 < x := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with h1 | h2
        · left; linarith only [h1, hδ]
        · right; linarith only [h2, hδ]
      have hev : bx =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        rcases hfar with h1 | h2
        · exact Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht =>
            sub24ProtBump1D_eq_zero hδ2 (Or.inl ht.le)
        · exact Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht =>
            sub24ProtBump1D_eq_zero hδ2 (Or.inr ht.le)
      rw [hev.deriv_eq, deriv_const]; simp [hM_pos.le]
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * M)
  let N : ℕ := K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let η : ℝ := (1 / 2 : ℝ) / N
  have hη_pos : 0 < η := div_pos (by norm_num) hN_pos
  have hηM : η * M ≤ 1 / 4 := by
    dsimp only [η, N]
    rw [div_mul_eq_mul_div, Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    have : 2 * M < (K : ℝ) + 1 := by linarith only [hK_gt]
    nlinarith only [this, hM_pos]
  -- Single-step global diffeomorphism `step (x, y) = (x + η * bx x * by_ y, y)`.
  let stepFun : Euc 2 → Euc 2 := fun u =>
    WithLp.toLp 2 ![u 0 + η * bx (u 0) * by_ (u 1), u 1]
  have hstep_cd : ContDiff ℝ ∞ stepFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
          ((contDiff_const.mul (hbx_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
            (hby_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have h1d_mono : ∀ y x₁ x₂ : ℝ, x₁ ≤ x₂ →
      (1 / 2 : ℝ) * (x₂ - x₁) ≤ (x₂ + η * bx x₂ * by_ y) - (x₁ + η * bx x₁ * by_ y) := fun y x₁ x₂ hle => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := bx)
      (fun t _ => hbx_cd.differentiable (by simp) t) (fun t _ => by simpa [Real.norm_eq_abs] using hbx_deriv_le t)
      (convex_Icc x₁ x₂) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hmv
    have hby0 : 0 ≤ by_ y := sub24ProtBump1D_nonneg y_arc y_arc (δ / 2) y
    have hby1 : by_ y ≤ 1 := sub24ProtBump1D_le_one y_arc y_arc (δ / 2) y
    have habs : |η * bx x₂ * by_ y - η * bx x₁ * by_ y| ≤ (1 / 4 : ℝ) * (x₂ - x₁) := by
      have hfac : η * bx x₂ * by_ y - η * bx x₁ * by_ y = (η * by_ y) * (bx x₂ - bx x₁) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg hη_pos.le hby0)]
      have h1 : (η * by_ y) * |bx x₂ - bx x₁| ≤ (η * by_ y) * (M * (x₂ - x₁)) :=
        mul_le_mul_of_nonneg_left hmv (mul_nonneg hη_pos.le hby0)
      have h2 : η * by_ y ≤ η := by nlinarith only [hη_pos, hby1]
      have h3 : (η * by_ y) * (M * (x₂ - x₁)) ≤ η * (M * (x₂ - x₁)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hM_pos.le (sub_nonneg.mpr hle))
      have h4 : η * (M * (x₂ - x₁)) = (η * M) * (x₂ - x₁) := by ring
      have h5 : (η * M) * (x₂ - x₁) ≤ (1 / 4 : ℝ) * (x₂ - x₁) :=
        mul_le_mul_of_nonneg_right hηM (sub_nonneg.mpr hle)
      linarith only [h1, h3, h4, h5]
    linarith only [(abs_le.mp habs).1, hle]
  have hstep_bij : Function.Bijective stepFun := by
    constructor
    · intro u₁ u₂ hEq
      have h0 := congrArg (fun w : Euc 2 => w 0) hEq
      have h1 := congrArg (fun w : Euc 2 => w 1) hEq
      simp only [stepFun, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hx_eq : u₁ 0 = u₂ 0 := by
        rw [h1] at h0
        rcases le_total (u₁ 0) (u₂ 0) with hle | hle
        · have hm := h1d_mono (u₂ 1) (u₁ 0) (u₂ 0) hle
          linarith only [hm, h0, hle]
        · have hm := h1d_mono (u₂ 1) (u₂ 0) (u₁ 0) hle
          linarith only [hm, h0, hle]
      ext i; fin_cases i
      · exact hx_eq
      · exact h1
    · intro w
      let g1 : ℝ → ℝ := fun x => x + η * bx x * by_ (w 1)
      have hg1_cont : Continuous g1 :=
        continuous_id.add ((continuous_const.mul hbx_cd.continuous).mul continuous_const)
      let R : ℝ := 2 * |w 0 - g1 0| + 1
      have hR_pos : 0 < R := by positivity
      have hlo : g1 (-R) ≤ w 0 := by
        have h := h1d_mono (w 1) (-R) 0 (by linarith only [hR_pos])
        linarith only [h, neg_abs_le (w 0 - g1 0)]
      have hhi : w 0 ≤ g1 R := by
        have h := h1d_mono (w 1) 0 R hR_pos.le
        linarith only [h, le_abs_self (w 0 - g1 0)]
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith only [hR_pos] : -R ≤ R)
        hg1_cont.continuousOn ⟨hlo, hhi⟩
      refine ⟨WithLp.toLp 2 ![x, w 1], ?_⟩
      ext i; fin_cases i
      · exact hx
      · rfl
  have hstep_df : ∀ u : Euc 2, Function.Bijective (fderiv ℝ stepFun u) := fun u => by
    have hinj : Function.Injective (fderiv ℝ stepFun u) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1d : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h0d : HasFDerivAt (fun x : Euc 2 => x 0 + η * bx (x 0) * by_ (x 1))
          ((1 + η * deriv bx (u 0) * by_ (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (η * bx (u 0) * deriv by_ (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        have ha : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        have hb : HasFDerivAt (bx ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
            ((deriv bx (u 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
          (hbx_cd.differentiable (by simp) (u 0)).hasDerivAt.comp_hasFDerivAt u ha
        have hc : HasFDerivAt (by_ ∘ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
            ((deriv by_ (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
          (hby_cd.differentiable (by simp) (u 1)).hasDerivAt.comp_hasFDerivAt u h1d
        have hmul := (hb.const_mul η).mul hc
        have hsum : HasFDerivAt (fun x : Euc 2 => x 0 + η * bx (x 0) * by_ (x 1))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              ((η * bx (u 0)) • (deriv by_ (u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
                by_ (u 1) • (η • (deriv bx (u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))))) u :=
          ha.add hmul
        have hLeq : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              ((η * bx (u 0)) • (deriv by_ (u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
                by_ (u 1) • (η • (deriv bx (u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) =
            (1 + η * deriv bx (u 0) * by_ (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              (η * bx (u 0) * deriv by_ (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
          ext w; simp; ring
        rwa [hLeq] at hsum
      have hcomp_v1 : ((fderiv ℝ stepFun u) v) 1 = v 1 := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp u
          (hstep_cd.differentiable (by simp) u).hasFDerivAt
        have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ stepFun) = fun x : Euc 2 => x 1 := rfl
        rw [hfun] at hproj
        have hEq := hproj.unique h1d
        exact congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) hEq
      have hv1 : v 1 = 0 := by rw [← hcomp_v1, hv]; rfl
      have hcomp_v0 : ((fderiv ℝ stepFun u) v) 0 =
          (1 + η * deriv bx (u 0) * by_ (u 1)) * v 0 + (η * bx (u 0) * deriv by_ (u 1)) * v 1 := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp u
          (hstep_cd.differentiable (by simp) u).hasFDerivAt
        have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ stepFun) =
            fun x : Euc 2 => x 0 + η * bx (x 0) * by_ (x 1) := rfl
        rw [hfun] at hproj
        have hEq := hproj.unique h0d
        simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) hEq
      have hv0_eq : (1 + η * deriv bx (u 0) * by_ (u 1)) * v 0 = 0 := by
        have h0 := congrArg (fun w : Euc 2 => w 0) hv
        rw [hcomp_v0, hv1, mul_zero, add_zero] at h0; exact h0
      have hcoef_pos : 0 < 1 + η * deriv bx (u 0) * by_ (u 1) := by
        have hbd : |η * deriv bx (u 0) * by_ (u 1)| ≤ 1 / 4 := by
          have h0 : 0 ≤ by_ (u 1) := sub24ProtBump1D_nonneg y_arc y_arc (δ / 2) (u 1)
          have h2 : by_ (u 1) ≤ 1 := sub24ProtBump1D_le_one y_arc y_arc (δ / 2) (u 1)
          have h1 : |deriv bx (u 0)| ≤ M := hbx_deriv_le (u 0)
          rw [abs_mul, abs_mul, abs_of_pos hη_pos, abs_of_nonneg h0]
          have hs1 : η * |deriv bx (u 0)| ≤ η * M := mul_le_mul_of_nonneg_left h1 hη_pos.le
          have hs2 : (η * |deriv bx (u 0)|) * by_ (u 1) ≤ (η * M) * 1 :=
            mul_le_mul hs1 h2 h0 (mul_nonneg hη_pos.le hM_pos.le)
          linarith only [hs2, hηM]
        linarith only [(abs_le.mp hbd).1]
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_eq).resolve_left hcoef_pos.ne'
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd, _⟩ := sub24Prot_diffeo_of_bijective hstep_cd hstep_bij hstep_df
  have hΦ_out : ∀ u : Euc 2, ¬ (|u 0| < 1 / 4 + δ ∧ |u 1 - y_arc| < δ) →
      Φ u = u ∧ Φ.symm u = u := fun u hu => by
    have h1 : Φ u = u := by
      rw [hΦ_eq]; dsimp only [stepFun]
      have hzero : bx (u 0) * by_ (u 1) = 0 := by
        rw [not_and_or] at hu
        rcases hu with hx | hy
        · rw [not_lt, le_abs] at hx
          have hbx0 : bx (u 0) = 0 := sub24ProtBump1D_eq_zero hδ2
            (hx.elim (fun h => Or.inr (by linarith only [h, hδ])) (fun h => Or.inl (by linarith only [h, hδ])))
          rw [hbx0, zero_mul]
        · rw [not_lt, le_abs] at hy
          have hby0 : by_ (u 1) = 0 := sub24ProtBump1D_eq_zero hδ2
            (hy.elim (fun h => Or.inr (by linarith only [h, hδ])) (fun h => Or.inl (by linarith only [h, hδ])))
          rw [hby0, mul_zero]
      ext i; fin_cases i
      · change u 0 + η * bx (u 0) * by_ (u 1) = u 0
        rw [mul_assoc, hzero, mul_zero, add_zero]
      · rfl
    exact ⟨h1, (congrArg Φ.symm h1.symm).trans (Φ.symm_apply_apply u)⟩
  have hΦ_line : ∀ x : ℝ, -(1 / 4 : ℝ) ≤ x → x ≤ 1 / 4 →
      Φ (WithLp.toLp 2 ![x, y_arc]) = WithLp.toLp 2 ![x + η, y_arc] := fun x hx1 hx2 => by
    rw [hΦ_eq]; dsimp only [stepFun]
    ext i; fin_cases i
    · change x + η * bx x * by_ y_arc = x + η
      dsimp only [bx, by_]
      rw [sub24ProtBump1D_eq_one hδ2 hx1 hx2, sub24ProtBump1D_eq_one hδ2 le_rfl le_rfl]
      ring
    · rfl
  -- Iterate `Φ` `N` times!
  have hiter : ∀ k : ℕ, k ≤ N →
      ∃ S : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ S.symm ∧
        (∀ u : Euc 2, ¬ (|u 0| < 1 / 4 + δ ∧ |u 1 - y_arc| < δ) → S u = u ∧ S.symm u = u) ∧
        S (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = WithLp.toLp 2 ![-(1 / 4 : ℝ) + (k : ℝ) * η, y_arc] := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp
    | succ k ih =>
        intro hk
        obtain ⟨S', hS'_cd, hS'_inv, hS'_out, hS'_pt⟩ := ih (Nat.le_of_succ_le hk)
        refine ⟨S'.trans Φ, hΦ_cd.comp hS'_cd, hS'_inv.comp hΦinv_cd, fun u hu => ?_, ?_⟩
        · exact ⟨by change Φ (S' u) = u; rw [(hS'_out u hu).1, (hΦ_out u hu).1],
            by change S'.symm (Φ.symm u) = u; rw [(hΦ_out u hu).2, (hS'_out u hu).2]⟩
        · change Φ (S' (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc])) = _
          rw [hS'_pt]
          have hxk1 : -(1 / 4 : ℝ) ≤ -(1 / 4 : ℝ) + (k : ℝ) * η := by nlinarith only [hη_pos, Nat.cast_nonneg (α := ℝ) k]
          have hxk2 : -(1 / 4 : ℝ) + (k : ℝ) * η ≤ 1 / 4 := by
            have hkn : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le hk)
            have hmul : (N : ℝ) * η = 1 / 2 := by dsimp only [η]; field_simp [hN_pos.ne']
            nlinarith only [hkn, hη_pos, hmul]
          rw [hΦ_line _ hxk1 hxk2]
          ext i; fin_cases i
          · change -(1 / 4 : ℝ) + (k : ℝ) * η + η = -(1 / 4 : ℝ) + ((k + 1 : ℕ) : ℝ) * η
            push_cast; ring
          · rfl
  obtain ⟨S, hS_cd, hS_inv, hS_out, hS_pt⟩ := hiter N le_rfl
  refine ⟨S, hS_cd, hS_inv, hS_out, ?_⟩
  rw [hS_pt]
  have hmul : (N : ℝ) * η = 1 / 2 := by dsimp only [η]; field_simp [hN_pos.ne']
  ext i; fin_cases i
  · change -(1 / 4 : ℝ) + (N : ℝ) * η = 1 / 4; linarith only [hmul]
  · rfl

/-- **Annular Point-Transport Diffeomorphism (`sub24Prot_exists_diffeo_move_points_avoid_disc`)**:
Given `R > 0`, `D_avoid : EmbeddedDisc2D` inside `ball 0 R`, finite `Z_out` disjoint from
`D_avoid.disc`, and `n` distinct sources `c r` and `n` distinct targets `a r` in
`ball 0 R \ (D_avoid.disc ∪ Z_out)`, constructs a global `C^∞` diffeo `G : Euc 2 ≃ₜ Euc 2`
equal to `id` on `D_avoid.disc ∪ Z_out ∪ (ball 0 R)ᶜ` and sending `G (c r) = a r` for all `r`. -/
theorem sub24Prot_exists_diffeo_move_points_avoid_disc {R : ℝ} (hR : 0 < R)
    (D_avoid : EmbeddedDisc2D) (hD_sub : D_avoid.disc ⊆ Metric.ball (0 : Euc 2) R)
    {Z_out : Set (Euc 2)} (hZ_fin : Z_out.Finite) (hD_Z : Disjoint D_avoid.disc Z_out)
    (n : ℕ) (c a : Fin n → Euc 2)
    (hc_in : ∀ r, c r ∈ Metric.ball (0 : Euc 2) R ∧ c r ∉ D_avoid.disc ∧ c r ∉ Z_out)
    (ha_in : ∀ r, a r ∈ Metric.ball (0 : Euc 2) R ∧ a r ∉ D_avoid.disc ∧ a r ∉ Z_out)
    (hc_inj : Function.Injective c) (ha_inj : Function.Injective a) :
    ∃ G : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ G.symm ∧
      (∀ y, y ∈ D_avoid.disc ∪ Z_out ∪ (Metric.ball (0 : Euc 2) R)ᶜ → G y = y ∧ G.symm y = y) ∧
      (∀ r : Fin n, G (c r) = a r) := by
  classical
  -- Rescale everything by `R⁻¹` into `OpenD2`.
  let sc : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun u => R⁻¹ • u
      invFun := fun u => R • u
      left_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      right_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      continuous_toFun := continuous_id.const_smul R⁻¹
      continuous_invFun := continuous_id.const_smul R }
  have hsc_cd : ContDiff ℝ ∞ sc := contDiff_id.const_smul R⁻¹
  have hsc_inv_cd : ContDiff ℝ ∞ sc.symm := contDiff_id.const_smul R
  have hsc_ball : ∀ u, sc u ∈ OpenD2 ↔ u ∈ Metric.ball (0 : Euc 2) R := fun u => by
    rw [OpenD2, mem_ball_zero_iff, mem_ball_zero_iff]
    change ‖R⁻¹ • u‖ < 1 ↔ ‖u‖ < R
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_left h hR
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_one] at this
    · have := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
      rwa [inv_mul_cancel₀ hR.ne'] at this
  let D' : EmbeddedDisc2D :=
    { φ := fun u => sc (D_avoid.φ u)
      φ_inv := fun y => D_avoid.φ_inv (sc.symm y)
      openImg := sc '' D_avoid.openImg
      isOpen_img := sc.isOpenMap _ D_avoid.isOpen_img
      cd_φ := hsc_cd.comp_contDiffOn D_avoid.cd_φ
      cd_inv := D_avoid.cd_inv.comp hsc_inv_cd.contDiffOn fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩; rw [sc.symm_apply_apply]; exact hx
      maps_to := by rw [← D_avoid.maps_to]; ext y; simp [Set.mem_image]
      left_inv := fun u hu => by rw [sc.symm_apply_apply, D_avoid.left_inv u hu]
      right_inv := fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩; rw [sc.symm_apply_apply, D_avoid.right_inv x hx] }
  have hD'_disc : D'.disc = sc '' D_avoid.disc := by ext y; simp [D', EmbeddedDisc2D.disc]
  have hD'_sub : D'.disc ⊆ OpenD2 := by
    rw [hD'_disc]; rintro _ ⟨x, hx, rfl⟩; exact (hsc_ball x).mpr (hD_sub hx)
  let Z' : Set (Euc 2) := sc '' Z_out
  have hZ'_fin : Z'.Finite := hZ_fin.image sc
  have hD'_Z' : Disjoint D'.disc Z' := by
    rw [hD'_disc, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact Set.disjoint_left.mp hD_Z hx (sc.injective hEq.symm ▸ hy)
  -- Induction on `k ≤ n` inside `OpenD2`.
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ G' : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ G' ∧ ContDiff ℝ ∞ G'.symm ∧
        (∀ y, y ∈ D'.disc ∪ Z' ∪ OpenD2ᶜ → G' y = y ∧ G'.symm y = y) ∧
        (∀ r : Fin n, (r : ℕ) < k → G' (sc (c r)) = sc (a r)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩,
          fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        obtain ⟨G₀, hG₀_cd, hG₀_inv, hG₀_fix, hG₀_prev⟩ := ih (Nat.le_of_succ_le hk)
        let r₀ : Fin n := ⟨k, hk⟩
        let src : Euc 2 := G₀ (sc (c r₀))
        let tgt : Euc 2 := sc (a r₀)
        let Z_step : Set (Euc 2) := Z' ∪ (fun r : {r : Fin n // (r : ℕ) < k} => sc (a r.1)) '' Set.univ
        have hZstep_fin : Z_step.Finite := hZ'_fin.union (Set.toFinite _)
        have hG₀_fix_open : ∀ y, y ∈ OpenD2 ↔ G₀ y ∈ OpenD2 := fun y => by
          constructor
          · intro hy; by_contra hnot
            have h1 := (hG₀_fix (G₀ y) (Or.inr hnot)).2
            rw [G₀.symm_apply_apply] at h1; exact hnot (h1 ▸ hy)
          · intro hy; by_contra hnot
            rw [(hG₀_fix y (Or.inr hnot)).1] at hy; exact hnot hy
        have hsrc_in : src ∈ OpenD2 := (hG₀_fix_open _).mp ((hsc_ball _).mpr (hc_in r₀).1)
        have htgt_in : tgt ∈ OpenD2 := (hsc_ball _).mpr (ha_in r₀).1
        have hsrc_notD : src ∉ D'.disc := fun hmem => by
          have h1 := (hG₀_fix src (Or.inl (Or.inl hmem))).2
          rw [show G₀.symm src = sc (c r₀) from G₀.symm_apply_apply _] at h1
          rw [← h1, hD'_disc] at hmem
          rcases hmem with ⟨x, hx, hEq⟩
          exact (hc_in r₀).2.1 (sc.injective hEq ▸ hx)
        have htgt_notD : tgt ∉ D'.disc := fun hmem => by
          rw [hD'_disc] at hmem; rcases hmem with ⟨x, hx, hEq⟩
          exact (ha_in r₀).2.1 (sc.injective hEq ▸ hx)
        have hsrc_notZ : src ∉ Z_step := by
          rintro (hz | ⟨⟨r, hr⟩, _, hEq⟩)
          · have h1 := (hG₀_fix src (Or.inl (Or.inr hz))).2
            rw [show G₀.symm src = sc (c r₀) from G₀.symm_apply_apply _] at h1
            rw [← h1] at hz; rcases hz with ⟨x, hx, hxEq⟩
            exact (hc_in r₀).2.2 (sc.injective hxEq ▸ hx)
          · dsimp only at hEq
            rw [← hG₀_prev r hr] at hEq
            have hrr₀ : r = r₀ := hc_inj (sc.injective (G₀.injective hEq))
            have hval : (r : ℕ) = k := congrArg Fin.val hrr₀
            omega
        have htgt_notZ : tgt ∉ Z_step := by
          rintro (hz | ⟨⟨r, hr⟩, _, hEq⟩)
          · rcases hz with ⟨x, hx, hxEq⟩
            exact (ha_in r₀).2.2 (sc.injective hxEq ▸ hx)
          · dsimp only at hEq
            have hrr₀ : r = r₀ := ha_inj (sc.injective hEq)
            have hval : (r : ℕ) = k := congrArg Fin.val hrr₀
            omega
        have hD'_Zstep : Disjoint D'.disc Z_step := by
          rw [Set.disjoint_left]; rintro y hy (hz | ⟨⟨r, _⟩, _, rfl⟩)
          · exact Set.disjoint_left.mp hD'_Z' hy hz
          · rw [hD'_disc] at hy; rcases hy with ⟨x, hx, hEq⟩
            exact (ha_in r).2.1 (sc.injective hEq ▸ hx)
        by_cases hEq_st : src = tgt
        · refine ⟨G₀, hG₀_cd, hG₀_inv, hG₀_fix, fun r hr => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact hG₀_prev r hlt
          · have hrr₀ : r = r₀ := Fin.ext heq
            exact hrr₀ ▸ hEq_st
        · obtain ⟨Ψ, y_arc, δ, hδ, hΨ_cd, hΨ_inv, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
            exists_arc_avoiding_disjoint_closedDiscs_openD2 src tgt hEq_st hsrc_in htgt_in
              hZstep_fin hsrc_notZ htgt_notZ (fun _ : Fin 1 => D')
              (fun _ => hD'_sub) (fun i j hij => absurd (Subsingleton.elim i j) hij)
              (fun _ => ⟨hsrc_notD, htgt_notD⟩) (fun _ => hD'_Zstep)
          obtain ⟨S, hS_cd, hS_inv, hS_out, hS_pt⟩ := sub24Prot_exists_box_slide_diffeo y_arc hδ
          let g_step : Euc 2 ≃ₜ Euc 2 := Ψ.symm.trans (S.trans Ψ)
          have hg_cd : ContDiff ℝ ∞ g_step := hΨ_cd.comp (hS_cd.comp hΨ_inv)
          have hg_inv : ContDiff ℝ ∞ g_step.symm := hΨ_cd.comp (hS_inv.comp hΨ_inv)
          have hg_fix : ∀ y, y ∈ D'.disc ∪ Z_step ∪ OpenD2ᶜ → g_step y = y ∧ g_step.symm y = y := fun y hy => by
            have hnot_box : ¬ (|(Ψ.symm y) 0| < 1 / 4 + δ ∧ |(Ψ.symm y) 1 - y_arc| < δ) := by
              rintro ⟨h0, h1⟩
              obtain ⟨ho, hz, hd⟩ := hΨ_strip (Ψ.symm y) h0.le h1.le
              rw [Ψ.apply_symm_apply] at ho hz hd
              rcases hy with (hD | hZ) | hOut
              · exact hd 0 hD
              · exact hz hZ
              · exact hOut ho
            exact ⟨by change Ψ (S (Ψ.symm y)) = y; rw [(hS_out _ hnot_box).1, Ψ.apply_symm_apply],
              by change Ψ (S.symm (Ψ.symm y)) = y; rw [(hS_out _ hnot_box).2, Ψ.apply_symm_apply]⟩
          refine ⟨G₀.trans g_step, hg_cd.comp hG₀_cd, hG₀_inv.comp hg_inv, fun y hy => ?_, fun r hr => ?_⟩
          · have hy' : y ∈ D'.disc ∪ Z_step ∪ OpenD2ᶜ := by
              rcases hy with (hD | hZ) | hO
              · exact Or.inl (Or.inl hD)
              · exact Or.inl (Or.inr (Or.inl hZ))
              · exact Or.inr hO
            exact ⟨by change g_step (G₀ y) = y; rw [(hG₀_fix y hy).1, (hg_fix y hy').1],
              by change G₀.symm (g_step.symm y) = y; rw [(hg_fix y hy').2, (hG₀_fix y hy).2]⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
            · change g_step (G₀ (sc (c r))) = sc (a r)
              rw [hG₀_prev r hlt]
              exact (hg_fix (sc (a r)) (Or.inl (Or.inr (Or.inr ⟨⟨r, hlt⟩, trivial, rfl⟩)))).1
            · have hrr₀ : r = r₀ := Fin.ext heq
              subst hrr₀
              change Ψ (S (Ψ.symm src)) = tgt
              rw [← hΨ_a, Ψ.symm_apply_apply, hS_pt, hΨ_b]
  obtain ⟨G', hG'_cd, hG'_inv, hG'_fix, hG'_mv⟩ := hind n le_rfl
  let G : Euc 2 ≃ₜ Euc 2 := sc.trans (G'.trans sc.symm)
  refine ⟨G, hsc_inv_cd.comp (hG'_cd.comp hsc_cd), hsc_inv_cd.comp (hG'_inv.comp hsc_cd), ?_, ?_⟩
  · intro y hy
    have hscy : sc y ∈ D'.disc ∪ Z' ∪ OpenD2ᶜ := by
      rcases hy with (hD | hZ) | hOut
      · exact Or.inl (Or.inl (hD'_disc ▸ ⟨y, hD, rfl⟩))
      · exact Or.inl (Or.inr ⟨y, hZ, rfl⟩)
      · exact Or.inr (fun ho => hOut ((hsc_ball y).mp ho))
    exact ⟨by change sc.symm (G' (sc y)) = y; rw [(hG'_fix _ hscy).1, sc.symm_apply_apply],
      by change sc.symm (G'.symm (sc y)) = y; rw [(hG'_fix _ hscy).2, sc.symm_apply_apply]⟩
  · intro r
    change sc.symm (G' (sc (c r))) = a r
    rw [hG'_mv r r.isLt, sc.symm_apply_apply]

end BoxSlideAndTransitivity

#print axioms sub24Prot_diffeo_of_bijective
#print axioms sub24Prot_embeddedDisc_shrink_exact
#print axioms sub24Prot_embeddedDisc_extend_global
#print axioms sub24Prot_exists_reparam_two_pts
#print axioms sub24Prot_exists_box_slide_diffeo
#print axioms sub24Prot_exists_diffeo_move_points_avoid_disc

end Poincare4DModern.Core
