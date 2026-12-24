import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FramedWhitneyCarriers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reflect and rebase a framed Whitney lens. This gives the actual
second-side chart of the very same immersed Whitney disc, allowing
the verified Fig. 15.9 push-off construction to be used toward either
boundary sheet. Rebase on the Whitney framing itself (locally embedded
near the boundary), so the new twist integer is zero. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The Whitney-lens reflection exchanges the lower and upper sheets. -/
def stage3WhitneyReflect4 : Euc4 →L[ℝ] Euc4 :=
  ({ toFun := fun x => WithLp.toLp 2 ![x 3,x 1,-x 2,x 0]
     map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] } :
    Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap

/-- The induced reflection of the two-dimensional model Whitney disc. -/
def stage3WhitneyReflect2 : Euc 2 →L[ℝ] Euc 2 :=
  ({ toFun := fun x => WithLp.toLp 2 ![x 0,-x 1]
     map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] } :
    Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap

lemma stage3WhitneyReflect4_apply (x : Euc4) :
    stage3WhitneyReflect4 x = WithLp.toLp 2 ![x 3,x 1,-x 2,x 0] := rfl

lemma stage3WhitneyReflect2_apply (x : Euc 2) :
    stage3WhitneyReflect2 x = WithLp.toLp 2 ![x 0,-x 1] := rfl

lemma stage3WhitneyReflect4_involutive : Function.Involutive stage3WhitneyReflect4 := by
  intro x; rw [stage3WhitneyReflect4_apply,stage3WhitneyReflect4_apply]
  ext i; fin_cases i <;> simp

lemma stage3WhitneyReflect2_involutive : Function.Involutive stage3WhitneyReflect2 := by
  intro x; rw [stage3WhitneyReflect2_apply,stage3WhitneyReflect2_apply]
  ext i; fin_cases i <;> simp

lemma stage3WhitneyReflect4_dist (x y : Euc4) :
    dist (stage3WhitneyReflect4 x) (stage3WhitneyReflect4 y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  have hs : ‖stage3WhitneyReflect4 (x-y)‖ ^ 2 = ‖x-y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_four,
      stage3WhitneyReflect4_apply]
    simp [Real.norm_eq_abs,sq_abs] <;> ring
  nlinarith [norm_nonneg (stage3WhitneyReflect4 (x-y)),norm_nonneg (x-y)]

lemma stage3WhitneyReflect4_lens {x : Euc4} (hx : x ∈ parabLens4D) :
    stage3WhitneyReflect4 x ∈ parabLens4D := by
  rcases hx with ⟨hx0,hx3,hx1,hx2l,hx2r⟩
  rw [stage3WhitneyReflect4_apply]
  refine ⟨hx3,hx0,hx1,?_,?_⟩
  · change x 1^2 - 1 ≤ -x 2
    linarith
  · change -x 2 ≤ 1 - x 1^2
    linarith

lemma stage3WhitneyReflect4_bdry {x : Euc4} (hx : x ∈ parabLensBdry4D) :
    stage3WhitneyReflect4 x ∈ parabLensBdry4D := by
  rcases hx with ⟨hx0,hx3,hx1,hx2|hx2⟩
  · refine ⟨hx3,hx0,hx1,Or.inr ?_⟩
    change -x 2 = 1 - x 1^2
    linarith
  · refine ⟨hx3,hx0,hx1,Or.inl ?_⟩
    change -x 2 = x 1^2 - 1
    linarith

lemma stage3WhitneyReflect4_thickening {a : ℝ} {x : Euc4}
    (hx : x ∈ Metric.thickening a parabLens4D) :
    stage3WhitneyReflect4 x ∈ Metric.thickening a parabLens4D := by
  obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
  exact Metric.mem_thickening_iff.mpr ⟨stage3WhitneyReflect4 y,stage3WhitneyReflect4_lens hy,
    by rw [stage3WhitneyReflect4_dist]; exact hxy⟩

lemma stage3WhitneyReflect2_lens {x : Euc 2} (hx : x ∈ parabLens2D) :
    stage3WhitneyReflect2 x ∈ parabLens2D := by
  rcases hx with ⟨h0,h1,h2⟩
  refine ⟨h0,?_,?_⟩
  · change x 0^2-1 ≤ -x 1; linarith
  · change -x 1 ≤ 1-x 0^2; linarith

lemma stage3WhitneyReflect2_int {x : Euc 2} (hx : x ∈ parabLensInt2D) :
    stage3WhitneyReflect2 x ∈ parabLensInt2D := by
  rcases hx with ⟨h0,h1,h2⟩
  refine ⟨h0,?_,?_⟩
  · change x 0^2-1 < -x 1; linarith
  · change -x 1 < 1-x 0^2; linarith

lemma stage3WhitneyReflect_F (s t : ℝ) :
    stage3WhitneyReflect4 (parabSheetF (WithLp.toLp 2 ![s,t])) =
      parabSheetG (WithLp.toLp 2 ![t,s]) := by
  ext i; fin_cases i <;> simp [stage3WhitneyReflect4_apply,parabSheetF,parabSheetG] <;> ring

lemma stage3WhitneyReflect_G (t s : ℝ) :
    stage3WhitneyReflect4 (parabSheetG (WithLp.toLp 2 ![t,s])) =
      parabSheetF (WithLp.toLp 2 ![s,t]) := by
  ext i; fin_cases i <;> simp [stage3WhitneyReflect4_apply,parabSheetF,parabSheetG] <;> ring

private lemma topTwistDiffeo_zero_id (x : Euc4) : topTwistDiffeo 0 x = x := by
  unfold topTwistDiffeo
  split_ifs
  · have h : rot23By (multiBdyTwistAngle 0) (parabToTopBox x) = parabToTopBox x := by
      ext i; fin_cases i <;> simp [rot23By,multiBdyTwistAngle]
    rw [h,topBoxToParab_parabToTopBox]
  · rfl

private lemma collarTwistMap_zero_id (lamB : ℝ) (x : Euc4) : collarTwistMap 0 lamB x = x := by
  unfold collarTwistMap
  split_ifs
  · rw [show multiBdyTwist4D 0 lamB (WithLp.toLp 2 ![x 1,1-x 1^2-x 2,x 0,x 3]) =
      parabToTopBox x by simp [multiBdyTwist4D,parabToTopBox],topBoxToParab_parabToTopBox]
  · rfl

section Reverse

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M} {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)

private lemma stage3_lens_bdry_sub : parabLensBdry4D ⊆ parabLens4D := by
  rintro x ⟨h0,h3,hs,h2|h2⟩
  · refine ⟨h0,h3,hs,h2.ge,?_⟩
    rw [h2]; have hsq : x 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    linarith
  · refine ⟨h0,h3,hs,?_,h2.le⟩
    rw [h2]; have hsq : x 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    linarith

private lemma stage3_core_embed_cd :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4)) := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun k : Fin 4 =>
      (![(0:ℝ),p 0,p 1,0] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma stage3_reflected_core_eq :
    (fun p : Euc 2 => W.Ψ_W (stage3WhitneyReflect4 (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]))) =
      W.wCore ∘ stage3WhitneyReflect2 := by
  funext p
  rfl

private lemma stage3_orig_core_smooth {p : Euc 2} (hp : p ∈ parabLens2D) :
    ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ W.wCore p := by
  let z : Euc4 := WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
  have hz : z ∈ parabLens4D := ⟨rfl,rfl,hp⟩
  exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening W.hrW_pos _ hz))).comp p stage3_core_embed_cd.contMDiff.contMDiffAt

private lemma stage3_orig_core_chart_diff {p : Euc 2} (hp : p ∈ parabLens2D) :
    DifferentiableAt ℝ (chartAt Euc4 (W.wCore p) ∘ W.wCore) p := by
  have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (W.wCore p)) (W.wCore p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _)
      (mem_chart_source _ _)
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp p (stage3_orig_core_smooth W hp))).differentiableAt (by simp)

private lemma stage3_reflected_core_fd {p : Euc 2} (hp : p ∈ parabLens2D) :
    fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘ (W.wCore ∘ stage3WhitneyReflect2)) p =
      (fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘ W.wCore)
        (stage3WhitneyReflect2 p)).comp stage3WhitneyReflect2 :=
  ((stage3_orig_core_chart_diff W (stage3WhitneyReflect2_lens hp)).hasFDerivAt.comp p
    stage3WhitneyReflect2.hasFDerivAt).fderiv

/-- A second-side Whitney parametrization: the ambient carrier is the
same original framed immersed lens, restricted to a smaller normal
width; the old upper sheet is now the lower (push-off target) sheet
of the concrete new collar chart. -/
theorem FramedWhitneyDiscOnCollar4D.exists_rebased_upper_as_lower
    (hρ : 0 < ρ) (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D)) :
    ∃ (ρ' : ℝ) (W' : FramedWhitneyDiscOnCollar4D r δW K_fill ρ'
      (W.Ψ_W ∘ stage3WhitneyReflect4)),
      0 < ρ' ∧ ρ' < 1/4 ∧
      Set.InjOn (W.Ψ_W ∘ stage3WhitneyReflect4) (Metric.thickening ρ' parabLensBdry4D) ∧
      W'.Ψ_W = W.Ψ_W ∘ stage3WhitneyReflect4 ∧
      W'.wCore = W.wCore ∘ stage3WhitneyReflect2 ∧
      W'.r_top < W.r_top ∧
      W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ s t : ℝ, |s| ≤ 1+W'.r_top/8 → |t| ≤ W'.r_top/8 →
        (W.Ψ_W ∘ stage3WhitneyReflect4) (parabSheetF (WithLp.toLp 2 ![s,t])) =
          Φ (parabSheetG (WithLp.toLp 2 ![t,s]))) ∧
      (∀ t s : ℝ, |s| ≤ 1+W'.r_top/8 → |t| ≤ W'.r_top/8 →
        (W.Ψ_W ∘ stage3WhitneyReflect4) (parabSheetG (WithLp.toLp 2 ![t,s])) =
          Φ (parabSheetF (WithLp.toLp 2 ![s,t]))) := by
  classical
  let Ψ : Euc4 → M := W.Ψ_W ∘ stage3WhitneyReflect4
  have hΨsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ (Metric.thickening W.r_W parabLens4D) :=
    W.contMDiffOn_Ψ.comp stage3WhitneyReflect4.contDiff.contMDiff.contMDiffOn
      (fun _ hz => stage3WhitneyReflect4_thickening hz)
  have hΨbij : ∀ z ∈ Metric.thickening W.r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := by
    intro z hz
    have hz' := stage3WhitneyReflect4_thickening hz
    let w := stage3WhitneyReflect4 z
    have hcd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (W.Ψ_W w)) (W.Ψ_W w) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _)
        (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (chartAt Euc4 (W.Ψ_W w) ∘ W.Ψ_W) w :=
      (contMDiffAt_iff_contDiffAt.mp (hcd.comp w (W.contMDiffOn_Ψ.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz')))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.Ψ_W w) ∘ W.Ψ_W) ∘ stage3WhitneyReflect4) z)
    rw [(hd.hasFDerivAt.comp z stage3WhitneyReflect4.hasFDerivAt).fderiv]
    exact (W.bij_fderiv_Ψ w hz').comp stage3WhitneyReflect4_involutive.bijective
  have hBdry_sub : parabLensBdry4D ⊆ Metric.thickening W.r_W parabLens4D :=
    stage3_lens_bdry_sub.trans (Metric.self_subset_thickening W.hrW_pos _)
  have hΨ_bdry_inj : Set.InjOn Ψ parabLensBdry4D := by
    intro x hx y hy he
    have hx' := stage3WhitneyReflect4_bdry hx
    have hy' := stage3WhitneyReflect4_bdry hy
    have hfix (z) (hz : z ∈ parabLensBdry4D) : W.Ψ_W z = Φ z := by
      rw [W.eq_topTwist_near_bdry z (Metric.self_subset_thickening W.hrtop_pos _ hz),
        topTwistDiffeo_fixes_parabLensBdry4D W.m hz]
    change W.Ψ_W (stage3WhitneyReflect4 x) = W.Ψ_W (stage3WhitneyReflect4 y) at he
    rw [hfix _ hx',hfix _ hy'] at he
    exact stage3WhitneyReflect4_involutive.injective (hΦinj
      (Metric.self_subset_thickening hρ _ hx') (Metric.self_subset_thickening hρ _ hy') he)
  obtain ⟨a,ha,_,hInj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    Metric.isOpen_thickening isCompact_parabLensBdry4D hBdry_sub hΨsm hΨbij hΨ_bdry_inj
  let ρ' : ℝ := min a (min W.r_W W.r_top) / 2
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity [W.hrW_pos,W.hrtop_pos]
  have hρ'a : ρ' ≤ a := by
    dsimp [ρ']; linarith [min_le_left a (min W.r_W W.r_top)]
  have hρ'W : ρ' < W.r_W := by
    dsimp [ρ']; linarith [(min_le_right a (min W.r_W W.r_top)).trans (min_le_left W.r_W W.r_top),W.hrW_pos]
  have hρ'top : ρ' < W.r_top := by
    dsimp [ρ']; linarith [(min_le_right a (min W.r_W W.r_top)).trans (min_le_right W.r_W W.r_top),W.hrtop_pos]
  have hρ'lt : ρ' < 1/4 := by linarith [W.hrtop_lt,W.hlam_lt]
  let w' : ℝ := ρ' / 16
  let v' : ℝ := min (ρ' / 32) (W.lam_box / 32)
  have hw' : 0 < w' := by dsimp [w']; positivity
  have hw'lt : w' < ρ'/8 := by dsimp [w']; linarith
  have hv' : 0 < v' := by dsimp [v']; positivity [W.hlam_pos]
  have hv'le : v' ≤ w' := by dsimp [v',w']; linarith [min_le_left (ρ'/32) (W.lam_box/32)]
  have hv'lt : v' < W.lam_box/16 := by
    dsimp [v']; linarith [min_le_right (ρ'/32) (W.lam_box/32),W.hlam_pos]
  have hv'old : v' < W.r_top := by dsimp [v']; linarith [min_le_left (ρ'/32) (W.lam_box/32)]
  have hdom : Metric.thickening w' parabLens4D ⊆ Metric.thickening W.r_W parabLens4D :=
    Metric.thickening_mono (by dsimp [w']; linarith) _
  have himage : Ψ '' Metric.thickening w' parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨stage3WhitneyReflect4 z,stage3WhitneyReflect4_thickening (hdom hz),rfl⟩
  let W' : FramedWhitneyDiscOnCollar4D r δW K_fill ρ' Ψ :=
    { m := 0
      ε := min (ρ'/64) (1/32)
      lam_box := W.lam_box
      r_W := w'
      r_top := v'
      hε_pos := by positivity
      hε_le := le_rfl
      hlam_pos := W.hlam_pos
      hlam_lt := W.hlam_lt
      hrW_pos := hw'
      hrW_lt := hw'lt
      hrtop_pos := hv'
      hrtop_le := hv'le
      hrtop_lt := hv'lt
      Ψ_W := Ψ
      contMDiffOn_Ψ := hΨsm.mono hdom
      bij_fderiv_Ψ := fun z hz => hΨbij z (hdom hz)
      eq_topTwist_near_bdry := fun z _ => by rw [topTwistDiffeo_zero_id]
      eq_parabSheetF := fun _ _ _ _ => rfl
      eq_parabSheetG := fun _ _ _ _ => rfl
      disj_K := W.disj_K.mono_left himage
      small := W.small.mono himage
      core_imm := by
        intro p hp
        change IsManifoldImmersionAt 2 4 (fun q => W.Ψ_W (stage3WhitneyReflect4
          (WithLp.toLp 2 ![(0:ℝ),q 0,q 1,0]))) p
        rw [stage3_reflected_core_eq]
        change Function.Injective (fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘
          (W.wCore ∘ stage3WhitneyReflect2)) p)
        rw [stage3_reflected_core_fd W hp]
        exact (W.core_imm (stage3WhitneyReflect2 p) (stage3WhitneyReflect2_lens hp)).comp
          stage3WhitneyReflect2_involutive.injective
      core_self_transv := by
        intro p hp q hq hpq
        change IsManifoldTransverseAt 4 (fun t => W.Ψ_W (stage3WhitneyReflect4
          (WithLp.toLp 2 ![(0:ℝ),t 0,t 1,0])))
          (fun t => W.Ψ_W (stage3WhitneyReflect4 (WithLp.toLp 2 ![(0:ℝ),t 0,t 1,0]))) p q
        rw [stage3_reflected_core_eq]
        intro heq
        have h := W.core_self_transv (stage3WhitneyReflect2 p) (stage3WhitneyReflect2_lens hp)
          (stage3WhitneyReflect2 q) (stage3WhitneyReflect2_lens hq)
          (fun he => hpq (stage3WhitneyReflect2_involutive.injective he)) heq
        change W.wCore (stage3WhitneyReflect2 p) = W.wCore (stage3WhitneyReflect2 q) at heq
        change LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘
          (W.wCore ∘ stage3WhitneyReflect2)) p).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘
          (W.wCore ∘ stage3WhitneyReflect2)) q).toLinearMap = ⊤
        have hrange : LinearMap.range stage3WhitneyReflect2.toLinearMap = ⊤ :=
          LinearMap.range_eq_top.mpr stage3WhitneyReflect2_involutive.surjective
        have hfdq : fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘
            (W.wCore ∘ stage3WhitneyReflect2)) q =
            (fderiv ℝ (chartAt Euc4 (W.wCore (stage3WhitneyReflect2 p)) ∘ W.wCore)
              (stage3WhitneyReflect2 q)).comp stage3WhitneyReflect2 := by
          rw [heq]; exact stage3_reflected_core_fd W hq
        rw [stage3_reflected_core_fd W hp,hfdq,ContinuousLinearMap.toLinearMap_comp,
          ContinuousLinearMap.toLinearMap_comp,LinearMap.range_comp_of_range_eq_top _ hrange,
          LinearMap.range_comp_of_range_eq_top _ hrange]
        exact h
      core_finite_dp := by
        refine (W.core_finite_dp.image (Prod.map stage3WhitneyReflect2 stage3WhitneyReflect2)).subset ?_
        rintro ⟨p,q⟩ ⟨hp,hq,hne,he⟩
        refine ⟨(stage3WhitneyReflect2 p,stage3WhitneyReflect2 q),
          ⟨stage3WhitneyReflect2_lens hp,stage3WhitneyReflect2_lens hq,
            fun eq => hne (stage3WhitneyReflect2_involutive.injective eq),he⟩,?_⟩
        exact Prod.ext (stage3WhitneyReflect2_involutive p) (stage3WhitneyReflect2_involutive q)
      core_dp_int := by
        intro p hp q hq hne he
        obtain ⟨hp',hq'⟩ := W.core_dp_int (stage3WhitneyReflect2 p) (stage3WhitneyReflect2_lens hp)
          (stage3WhitneyReflect2 q) (stage3WhitneyReflect2_lens hq)
          (fun eq => hne (stage3WhitneyReflect2_involutive.injective eq)) he
        exact ⟨stage3WhitneyReflect2_involutive p ▸ stage3WhitneyReflect2_int hp',
          stage3WhitneyReflect2_involutive q ▸ stage3WhitneyReflect2_int hq'⟩
      core_outer_eq_collarTwist := fun _ _ _ => by rw [collarTwistMap_zero_id] }
  refine ⟨ρ',W',hρ',hρ'lt,hInj.mono (Metric.thickening_mono hρ'a _),rfl,
    stage3_reflected_core_eq W,hv'old,himage,?_,?_⟩
  · intro s t hs ht
    change W.Ψ_W (stage3WhitneyReflect4 (parabSheetF (WithLp.toLp 2 ![s,t]))) = _
    rw [stage3WhitneyReflect_F,W.eq_parabSheetG t s (by change |s| ≤ 1+v'/8 at hs; linarith)
      (by change |t| ≤ v'/8 at ht; linarith)]
  · intro t s hs ht
    change W.Ψ_W (stage3WhitneyReflect4 (parabSheetG (WithLp.toLp 2 ![t,s]))) = _
    rw [stage3WhitneyReflect_G,W.eq_parabSheetF s t (by change |s| ≤ 1+v'/8 at hs; linarith)
      (by change |t| ≤ v'/8 at ht; linarith)]

end Reverse

#print axioms FramedWhitneyDiscOnCollar4D.exists_rebased_upper_as_lower

end Poincare4DModern.Core
