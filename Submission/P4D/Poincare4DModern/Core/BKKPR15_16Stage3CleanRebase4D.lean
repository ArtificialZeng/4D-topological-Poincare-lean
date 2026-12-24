import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ReversedWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Rebase a regular framed Whitney map after the verified local
triple-point eliminations. The new collar is the map itself on a
small embedded neighborhood of the exact old boundary. This keeps
the newly cleaned core unchanged and the two actual boundary-sheet
maps unchanged on smaller strips. A zero twist integer accounts for
the change of collar (it does not undo the original boundary twist).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The stationary lower strip lies in the model boundary thickening
at its stated width. This also permits exact agreement on closed
strip bounds, rather than just open bounds. -/
theorem stage3_parabSheetF_mem_bdryThickening
    {a : ℝ} (ha : 0 < a) (halt : a < 1)
    (s t : ℝ) (hs : |s| ≤ 1+a/8) (ht : |t| ≤ a/8) :
    parabSheetF (WithLp.toLp 2 ![s,t]) ∈ Metric.thickening a parabLensBdry4D := by
  let s_cl : ℝ := max (-1) (min 1 s)
  have hscl_abs : |s_cl| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hscl_diff : |s-s_cl| ≤ a/8 := by
    rcases abs_le.mp hs with ⟨hlo,hhi⟩
    by_cases h1 : s ≤ -1
    · have he : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith),max_eq_left h1]
      rw [he,abs_of_nonpos (by linarith)]; linarith
    · by_cases h2 : 1 ≤ s
      · have he : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2,max_eq_right (by norm_num)]
        rw [he,abs_of_nonneg (by linarith)]; linarith
      · push Not at h1 h2
        have he : s_cl = s := by dsimp [s_cl]; rw [min_eq_right h2.le,max_eq_right h1.le]
        rw [he,sub_self,abs_zero]; positivity
  have hbdry : WithLp.toLp 2 ![(0:ℝ),s_cl,s_cl^2-1,0] ∈ parabLensBdry4D :=
    ⟨rfl,rfl,hscl_abs,Or.inl rfl⟩
  refine Metric.mem_thickening_iff.mpr ⟨_,hbdry,?_⟩
  rw [dist_eq_norm]
  have hsq : ‖parabSheetF (WithLp.toLp 2 ![s,t]) - WithLp.toLp 2 ![(0:ℝ),s_cl,s_cl^2-1,0]‖ ^ 2 =
      (s-s_cl)^2 + (s^2-s_cl^2)^2 + t^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
    simp [parabSheetF,Real.norm_eq_abs,sq_abs]
  have hsum : |s+s_cl| ≤ 3 := (abs_add_le s s_cl).trans (by linarith)
  have hsqdiff : |s^2-s_cl^2| ≤ 3*(a/8) := by
    rw [show s^2-s_cl^2 = (s+s_cl)*(s-s_cl) by ring,abs_mul]
    exact mul_le_mul hsum hscl_diff (abs_nonneg _) (by norm_num)
  have h1 : (s-s_cl)^2 ≤ (a/8)^2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (s-s_cl)]) hscl_diff
  have h2 : (s^2-s_cl^2)^2 ≤ (3*(a/8))^2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (s^2-s_cl^2)]) hsqdiff
  have h3 : t^2 ≤ (a/8)^2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  nlinarith [norm_nonneg (parabSheetF (WithLp.toLp 2 ![s,t]) - WithLp.toLp 2 ![(0:ℝ),s_cl,s_cl^2-1,0])]

theorem stage3_parabSheetG_mem_bdryThickening
    {a : ℝ} (ha : 0 < a) (halt : a < 1)
    (t s : ℝ) (hs : |s| ≤ 1+a/8) (ht : |t| ≤ a/8) :
    parabSheetG (WithLp.toLp 2 ![t,s]) ∈ Metric.thickening a parabLensBdry4D := by
  obtain ⟨q,hq,hd⟩ := Metric.mem_thickening_iff.mp (stage3_parabSheetF_mem_bdryThickening ha halt s t hs ht)
  refine Metric.mem_thickening_iff.mpr ⟨stage3WhitneyReflect4 q,
    stage3WhitneyReflect4_bdry hq,?_⟩
  rw [← stage3WhitneyReflect_F,stage3WhitneyReflect4_dist]
  exact hd

private lemma stage3_cleanTopTwist_zero (x : Euc4) : topTwistDiffeo 0 x = x := by
  unfold topTwistDiffeo
  split_ifs
  · have h : rot23By (multiBdyTwistAngle 0) (parabToTopBox x) = parabToTopBox x := by
      ext i; fin_cases i <;> simp [rot23By,multiBdyTwistAngle]
    rw [h,topBoxToParab_parabToTopBox]
  · rfl

private lemma stage3_cleanCollarTwist_zero (lamB : ℝ) (x : Euc4) : collarTwistMap 0 lamB x = x := by
  unfold collarTwistMap
  split_ifs
  · rw [show multiBdyTwist4D 0 lamB (WithLp.toLp 2 ![x 1,1-x 1^2-x 2,x 0,x 3]) =
      parabToTopBox x by simp [multiBdyTwist4D,parabToTopBox],topBoxToParab_parabToTopBox]
  · rfl

private def stage3LensEmbed : Euc 2 →L[ℝ] Euc4 :=
  ({ toFun := fun p => WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
     map_add' := fun x y => by ext i; fin_cases i <;> simp
     map_smul' := fun c p => by ext i; fin_cases i <;> simp } :
    Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap

private lemma stage3LensEmbed_apply (p : Euc 2) :
    stage3LensEmbed p = WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] := rfl

private lemma stage3LensEmbed_inj : Function.Injective stage3LensEmbed := by
  intro p q he
  ext i
  fin_cases i
  · exact congrArg (fun z : Euc4 => z 1) he
  · exact congrArg (fun z : Euc4 => z 2) he

private lemma stage3_boundary_sub_lens : parabLensBdry4D ⊆ parabLens4D := by
  rintro x ⟨h0,h3,hs,h2|h2⟩
  · refine ⟨h0,h3,hs,h2.ge,?_⟩
    rw [h2]; have hsq : x 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    linarith
  · refine ⟨h0,h3,hs,?_,h2.le⟩
    rw [h2]; have hsq : x 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    linarith

section Rebase
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {m : ℤ} {r_W r_top ρ₀ : ℝ} {Φ : Euc4 → M} {K : Set M}
  {B : ℕ} {extSurf : Fin B → Euc 2 → M} {extDom : Fin B → Set (Euc 2)}
  (C : CleanWhitneyState m r_W r_top Φ K extSurf extDom)
  {r : M → HalfLine} {δ : ControlRadius}

/-- Reconstitute an actual framed Whitney disc from the cleaned normal
map, with its very same core and ambient map. Its whole support remains
inside the certified original compact control carrier, and both new
boundary strips agree exactly with the old actual sheets. -/
theorem CleanWhitneyState.exists_rebased_framed_whitney
    (hK : IsClosed K) (hsmall : HasControlDiameter r δ C.img_sub)
    (hρ₀ : 0 < ρ₀) (hΦinj : Set.InjOn Φ (Metric.thickening ρ₀ parabLensBdry4D)) :
    ∃ (ρ' : ℝ) (W : FramedWhitneyDiscOnCollar4D r δ K ρ' C.Ψ_W),
      0 < ρ' ∧ ρ' < 1/4 ∧
      Set.InjOn C.Ψ_W (Metric.thickening ρ' parabLensBdry4D) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ C.Ψ_W
        (Metric.thickening ρ' parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.Ψ_W z) ∘ C.Ψ_W) z)) ∧
      W.Ψ_W = C.Ψ_W ∧
      W.wCore = (fun p : Euc 2 => C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])) ∧
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ C.img_sub ∧
      (∀ s t : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        C.Ψ_W (parabSheetF (WithLp.toLp 2 ![s,t])) = Φ (parabSheetF (WithLp.toLp 2 ![s,t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1+W.r_top/8 → |t| ≤ W.r_top/8 →
        C.Ψ_W (parabSheetG (WithLp.toLp 2 ![t,s])) = Φ (parabSheetG (WithLp.toLp 2 ![t,s]))) := by
  have hBdry : parabLensBdry4D ⊆ Metric.thickening r_W parabLens4D :=
    stage3_boundary_sub_lens.trans (Metric.self_subset_thickening C.rW_pos _)
  have hBdryInj : Set.InjOn C.Ψ_W parabLensBdry4D := by
    intro x hx y hy he
    have hfix (z) (hz : z ∈ parabLensBdry4D) : C.Ψ_W z = Φ z := by
      rw [C.eq_top z (Metric.self_subset_thickening C.rtop_pos _ hz),
        topTwistDiffeo_fixes_parabLensBdry4D m hz]
    rw [hfix x hx,hfix y hy] at he
    exact hΦinj (Metric.self_subset_thickening hρ₀ _ hx) (Metric.self_subset_thickening hρ₀ _ hy) he
  obtain ⟨a,ha,hA_sub,hA_inj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    Metric.isOpen_thickening isCompact_parabLensBdry4D hBdry C.sm C.bij hBdryInj
  let ρ' := min a (min r_W r_top) / 2
  have hρ' : 0 < ρ' := half_pos (lt_min ha (lt_min C.rW_pos C.rtop_pos))
  have hρ'a : ρ' ≤ a := by dsimp [ρ']; linarith [min_le_left a (min r_W r_top)]
  have hρ'W : ρ' < r_W := by
    dsimp [ρ']; linarith [(min_le_right a (min r_W r_top)).trans (min_le_left r_W r_top),C.rW_pos]
  have hρ'top : ρ' < r_top := by
    dsimp [ρ']; linarith [(min_le_right a (min r_W r_top)).trans (min_le_right r_W r_top),C.rtop_pos]
  have hρ'lt : ρ' < 1/4 := hρ'top.trans C.rtop_lt
  have hρ'sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.thickening r_W parabLens4D :=
    (Metric.thickening_mono hρ'a _).trans hA_sub
  let U := Metric.thickening r_W parabLens4D ∩ C.Ψ_W ⁻¹' Kᶜ
  have hU : IsOpen U := C.sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hK.isOpen_compl
  have hLU : parabLens4D ⊆ U := by
    intro z hz
    refine ⟨Metric.self_subset_thickening C.rW_pos _ hz,?_⟩
    let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
    have he : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) = z := by
      ext j; fin_cases j <;> simp [p,hz.1,hz.2.1]
    have hNot := C.disj_K p (show p ∈ parabLens2D from hz.2.2)
    rwa [he] at hNot
  obtain ⟨b,hb,hBsub⟩ := isCompact_parabLens4D.exists_thickening_subset_open hU hLU
  let w' := min (ρ'/16) (b/2)
  have hw' : 0 < w' := lt_min (by positivity) (half_pos hb)
  have hw'lt : w' < ρ'/8 := by dsimp [w']; linarith [min_le_left (ρ'/16) (b/2)]
  have hw'b : w' ≤ b := by dsimp [w']; linarith [min_le_right (ρ'/16) (b/2)]
  have hWsub : Metric.thickening w' parabLens4D ⊆ U :=
    (Metric.thickening_mono hw'b _).trans hBsub
  let v' := min w' (min (r_top/2) (1/64000:ℝ))
  have hv' : 0 < v' := lt_min hw' (lt_min (half_pos C.rtop_pos) (by norm_num))
  have hv'le : v' ≤ w' := min_le_left _ _
  have hv'lt : v' < (1/2000:ℝ)/16 := by
    have h : v' ≤ 1/64000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hv'old : v' ≤ r_top := by
    have h : v' ≤ r_top/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [C.rtop_pos]
  have hDom : Metric.thickening w' parabLens4D ⊆ Metric.thickening r_W parabLens4D :=
    hWsub.trans Set.inter_subset_left
  have hImg : C.Ψ_W '' Metric.thickening w' parabLens4D ⊆ C.img_sub :=
    (Set.image_mono hDom).trans C.img_in
  have hReg (p : Euc 2) (hp : p ∈ parabLens2D) :
      IsManifoldImmersionAt 2 4 (fun p : Euc 2 => C.Ψ_W
        (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])) p := by
    let z := stage3LensEmbed p
    have hz : z ∈ Metric.thickening r_W parabLens4D :=
      Metric.self_subset_thickening C.rW_pos _ ⟨rfl,rfl,hp⟩
    have hΨ : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ C.Ψ_W z :=
      C.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz)
    have he : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
        (chartAt Euc4 (C.Ψ_W z)) (C.Ψ_W z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
        (I := 𝓘(ℝ,Euc4)) (n := ∞) _) (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (chartAt Euc4 (C.Ψ_W z) ∘ C.Ψ_W) z :=
      (contMDiffAt_iff_contDiffAt.mp (he.comp _ hΨ)).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ ((chartAt Euc4 (C.Ψ_W z) ∘ C.Ψ_W) ∘ stage3LensEmbed) p)
    rw [(hd.hasFDerivAt.comp p stage3LensEmbed.hasFDerivAt).fderiv]
    exact (C.bij z hz).injective.comp stage3LensEmbed_inj
  let W : FramedWhitneyDiscOnCollar4D r δ K ρ' C.Ψ_W :=
    { m := 0
      ε := min (ρ'/64) (1/32)
      lam_box := 1/2000
      r_W := w'
      r_top := v'
      hε_pos := by positivity
      hε_le := le_rfl
      hlam_pos := by norm_num
      hlam_lt := by norm_num
      hrW_pos := hw'
      hrW_lt := hw'lt
      hrtop_pos := hv'
      hrtop_le := hv'le
      hrtop_lt := hv'lt
      Ψ_W := C.Ψ_W
      contMDiffOn_Ψ := C.sm.mono hDom
      bij_fderiv_Ψ := fun z hz => C.bij z (hDom hz)
      eq_topTwist_near_bdry := fun z _ => by rw [stage3_cleanTopTwist_zero]
      eq_parabSheetF := fun _ _ _ _ => rfl
      eq_parabSheetG := fun _ _ _ _ => rfl
      disj_K := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨z,hz,rfl⟩
        exact (hWsub hz).2
      small := hsmall.mono hImg
      core_imm := hReg
      core_self_transv := C.self_tr
      core_finite_dp := C.dp_fin
      core_dp_int := C.dp_int
      core_outer_eq_collarTwist := fun _ _ _ => by rw [stage3_cleanCollarTwist_zero] }
  refine ⟨ρ',W,hρ',hρ'lt,hA_inj.mono (Metric.thickening_mono hρ'a _),
    C.sm.mono hρ'sub,fun z hz => C.bij z (hρ'sub hz),rfl,rfl,hImg,?_,?_⟩
  · intro s t hs ht
    have hs' : |s| ≤ 1+r_top/8 := by change |s| ≤ 1+v'/8 at hs; linarith
    have ht' : |t| ≤ r_top/8 := by change |t| ≤ v'/8 at ht; linarith
    rw [C.eq_top _ (stage3_parabSheetF_mem_bdryThickening C.rtop_pos (by linarith [C.rtop_lt]) s t hs' ht'),
      topTwistDiffeo_fixes_parabSheetF]
  · intro t s hs ht
    have hs' : |s| ≤ 1+r_top/8 := by change |s| ≤ 1+v'/8 at hs; linarith
    have ht' : |t| ≤ r_top/8 := by change |t| ≤ v'/8 at ht; linarith
    rw [C.eq_top _ (stage3_parabSheetG_mem_bdryThickening C.rtop_pos (by linarith [C.rtop_lt]) t s hs' ht'),
      topTwistDiffeo_fixes_parabSheetG]

/-- A triple-free CleanWhitneyState has no coincidence between a
Whitney self-double-point and any selected external source patch.
This is exactly the unbranched point hypothesis of Fig.15.9. -/
theorem CleanWhitneyState.external_hit_unique_whitney_branch
    (hClean : C.tripleSet = ∅) (p : Euc 2) (hp : p ∈ parabLens2D)
    (j : Fin B) (y : Euc 2) (hy : y ∈ extDom j)
    (he : C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) = extSurf j y) :
    ∀ q ∈ parabLens2D, q ≠ p →
      C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),q 0,q 1,0]) ≠ C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) := by
  intro q hq hne hEq
  have h : p ∈ C.tripleSet :=
    ⟨hp,Or.inr ⟨q,hq,hne.symm,hEq.symm,j,y,hy,he⟩⟩
  rw [hClean] at h
  exact h

end Rebase

#print axioms CleanWhitneyState.exists_rebased_framed_whitney
#print axioms CleanWhitneyState.external_hit_unique_whitney_branch

end Poincare4DModern.Core
