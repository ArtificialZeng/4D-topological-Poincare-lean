import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_02A2_DualSphereNormalPair4D
import Poincare4DModern.Core.OAI_A8_KinkyLayerChart4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

/-!
# CLI_P1B_3A Unified Driver — Step 2A3a: Dual-Sphere Tubing Helpers

Purely `SmoothCap4D`-based helper lemmas feeding `OAI_SwarmP1BDirect_Step3_UniDrv_02A3b_DualSpherePairTube4D`:
1. **`p1bStep3_uniDrv_transverseSign_congr_nhds`**: local germ congruence of `manifoldTransverseSign4D`.
2. **`p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp`**: tangent-plane obstruction proving that
   if `range A.disc.core = range B.disc.core` and `A` has a 4D-transverse self-DP off `range b_B.map`,
   then `B` cannot have a unique preimage of that double point.
3. **`p1bStep3_uniDrv_Dcz_hits_in_inner`**: connectedness lemma proving that whenever `Δ_a` has at least
   one 4D-transverse self-DP inside `K_inner := Δ_a.disc.core '' closedBall 0 r_col` and `V_s0` avoids
   `K_inner`, every `D_cz`-preimage of `K_inner` lies strictly inside `{‖w‖ < 1 - δ_s}`.
4. **`p1bStep3_uniDrv_ensure_nonempty_selfDP`**: if `Δ_a` is embedded (zero self-DPs), inserts a local
   balanced 2-kink (`σ = ![true, false]`, zero boundary twist!) inside a tiny ball avoiding `Z_avoid`,
   scaling `(b_a, M_a)` via `shiftNormal 0 c` so `(M_a', Δ_a')` share boundary `b_a'` and `Δ_a'` has
   nonempty balanced self-DP set while keeping all `Z_avoid`-hits and `M_a'` core untouched.
5. **`p1bStep3_uniDrv_stage2Dual_baseOut_isCompact`**: compactness of
   `T6.baseCarrier \ (S.F_patch.core '' {u | u.1 ∈ OpenD2})`.
6. **`p1bStep3_uniDrv_psiMerid_sign`** & **`p1bStep3_uniDrv_psiCz_sign`**: exact orientation sign
   factors (`-(if flip_b then -1 else 1)` and `+1`) for the meridian inversion and contraction-cap
   coordinate maps of `disc_tube_along_guiding_arc_into_cap_4d`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section TubingHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma uniDrv02A3a_norm_euc4Fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, euc4FstCLM, euc4ToEuc2Prod, mkEuc2,
      Real.norm_eq_abs, sq_abs, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]

private lemma uniDrv02A3a_norm_euc4Snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4SndCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, euc4SndCLM, euc4ToEuc2Prod, mkEuc2,
      Real.norm_eq_abs, sq_abs, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (euc4SndCLM z), norm_nonneg z]

/-- Local germ congruence for `manifoldTransverseSign4D`. -/
lemma p1bStep3_uniDrv_transverseSign_congr_nhds
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd1, hfd2]
  rfl

/-- Helper: local open partial homeomorphism with `ContDiffOn` inverse for a 4D immersion. -/
private lemma uniDrv02A3a_local_immersion_chart {E : Euc4 → M}
    (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {z₀ : Euc4} (hbij : Bijective (fderiv ℝ (chartAt Euc4 (E z₀) ∘ E) z₀)) :
    let e := chartAt Euc4 (E z₀)
    ∃ (B : Set Euc4) (ph : OpenPartialHomeomorph Euc4 Euc4),
      IsOpen B ∧ z₀ ∈ B ∧ B ⊆ ph.source ∧
      (∀ z ∈ B, E z ∈ e.source ∧ ph z = e (E z)) ∧
      ContDiffOn ℝ ∞ ph.symm (ph '' B) ∧
      IsOpen (ph '' B) := by
  intro e
  let F : Euc4 → Euc4 := e ∘ E
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_sm.contMDiffAt
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hF_hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_eq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_cd.toOpenPartialHomeomorph F hF_hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hfd (by simp)
  have hF_ev : ∀ᶠ z in 𝓝 z₀, E z ∈ e.source ∧ Bijective (fderiv ℝ F z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, E z ∈ e.source :=
      (e.open_source.preimage hE_sm.continuous).mem_nhds (mem_chart_source Euc4 _)
    have hcont_fd : ContinuousAt (fderiv ℝ F) z₀ := hF_cd.continuousAt_fderiv (by simp)
    let cInv : ℝ := 1 / (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1)
    have hcInv_pos : 0 < cInv := by positivity
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < cInv := by
      filter_upwards [hcont_fd.preimage_mem_nhds (Metric.ball_mem_nhds _ hcInv_pos)] with z hz
      rw [hL_eq]; exact dist_eq_norm (fderiv ℝ F z) (fderiv ℝ F z₀) ▸ Metric.mem_ball.mp hz
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have hinj : Injective (fderiv ℝ F z).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hv0
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_eq : v = L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v) := by
        have hfz : fderiv ℝ F z v = 0 := hv
        rw [hfz, sub_zero]; exact (L.symm_apply_apply v).symm
      have hbd1 : ‖v‖ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ := by
        calc ‖v‖ = ‖L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v)‖ := congrArg norm hv_eq
          _ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v‖ :=
            (L.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
          _ = _ := rfl
      have hbd2 : ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ ≤
          ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ * ‖v‖ := by
        rw [norm_sub_rev]; exact ((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z).le_opNorm v
      have hprod : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < 1 := by
        have hm := mul_le_mul_of_nonneg_left hz2.le (norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4))
        have hlt : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * cInv < 1 := by
          dsimp only [cInv]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
      nlinarith [norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4), hbd1, hbd2]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ev⟩ := Metric.eventually_nhds_iff.mp hF_ev
  let B : Set Euc4 := ph.source ∩ Metric.ball z₀ r₀
  have hB_open : IsOpen B := ph.open_source.inter isOpen_ball
  have hz₀_B : z₀ ∈ B := ⟨hz₀_src, Metric.mem_ball_self hr₀_pos⟩
  have hB_src : B ⊆ ph.source := inter_subset_left
  have hph_open : IsOpen (ph '' B) := ph.isOpen_image_of_subset_source hB_open hB_src
  have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm (ph '' B) := by
    intro y hy
    obtain ⟨z, hzB, rfl⟩ := hy
    have hz_ev := hr₀_ev (Metric.mem_ball.mp hzB.2)
    have hz_cd : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hz_ev.1)).comp z hE_sm.contMDiffAt
    let Lz : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hz_ev.2).toContinuousLinearEquiv
    have hLz_eq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
    have hz_hfd : HasFDerivAt ph (Lz : Euc4 →L[ℝ] Euc4) z := by
      rw [hLz_eq]; exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
    have hmem_tgt : ph z ∈ ph.target := ph.map_source hzB.1
    have hinv_eq : ph.symm (ph z) = z := ph.left_inv hzB.1
    have hcd_at : ContDiffAt ℝ ∞ ph.symm (ph z) :=
      ph.contDiffAt_symm hmem_tgt (f₀' := Lz) (hinv_eq.symm ▸ hz_hfd) (hinv_eq.symm ▸ hz_cd)
    exact hcd_at.contDiffWithinAt
  exact ⟨B, ph, hB_open, hz₀_B, hB_src, fun z hz => ⟨(hr₀_ev (Metric.mem_ball.mp hz.2)).1, rfl⟩,
    hph_symm_cd, hph_open⟩

/-- **Tangent-Space Obstruction (`p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp`)**:
If `A : SmoothCap4D b_A` and `B : SmoothCap4D b_B` have `range A.disc.core = range B.disc.core`,
and `(v₁, v₂)` is a 4D-transverse self-double point of `A` whose image avoids `range b_B.map`,
then `B.disc.core` has AT LEAST TWO distinct preimages of `A.disc.core v₁`! -/
theorem p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp
    (orient : SmoothOrientation4D M) {K_A K_B : Set M}
    {b_A : FramedDiskBoundary M K_A} {b_B : FramedDiskBoundary M K_B}
    (A : SmoothCap4D b_A) (B : SmoothCap4D b_B)
    (hRange_eq : range A.disc.core = range B.disc.core)
    {v₁ v₂ : ClosedD2} (hv_ne : v₁ ≠ v₂)
    (hv₁_open : v₁.1 ∈ OpenD2) (hv₂_open : v₂.1 ∈ OpenD2)
    (hv_eq : A.disc.core v₁ = A.disc.core v₂)
    (hv_tr : manifoldTransverseSign4D orient (discCoreMap4D A.disc) (discCoreMap4D A.disc) v₁.1 v₂.1 ≠ 0)
    (hv_not_bdyB : A.disc.core v₁ ∉ range b_B.map) :
    ∃ w₁ w₂ : ClosedD2, w₁ ≠ w₂ ∧ B.disc.core w₁ = A.disc.core v₁ ∧ B.disc.core w₂ = A.disc.core v₁ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hmem : A.disc.core v₁ ∈ range B.disc.core := hRange_eq ▸ mem_range_self v₁
  obtain ⟨w₀, hw₀⟩ := hmem
  by_contra hno
  have huniq : ∀ w : ClosedD2, B.disc.core w = A.disc.core v₁ → w = w₀ := fun w hw => by
    by_contra hne; exact hno ⟨w, w₀, hne, hw, hw₀⟩
  let z₀ : Euc4 := euc2ProdToEuc4 (w₀.1, 0)
  let e := chartAt Euc4 (B.disc.extMap z₀)
  obtain ⟨B_e, ph, hBe_open, hz₀_Be, hBe_src, hBe_eq, hph_symm_cd, hph_open⟩ :=
    uniDrv02A3a_local_immersion_chart B.disc.contMDiff_extMap
      (B.bij_fderiv (w₀, ⟨0, mem_closedBall_self zero_le_one⟩))
  have hEm_cont : Continuous (fun w : ClosedD2 => euc2ProdToEuc4 (w.1, (0 : Euc2))) :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := Metric.isOpen_iff.mp (hBe_open.preimage hEm_cont) w₀ hz₀_Be
  let K_out : Set ClosedD2 := {w : ClosedD2 | r_w ≤ dist w w₀}
  have hKout_closed : IsClosed (B.disc.core '' K_out) :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
      B.disc.core.continuous).isClosed
  have hm_not_Kout : A.disc.core v₁ ∉ B.disc.core '' K_out := by
    rintro ⟨w, hwK, hwEq⟩
    have hw_eq : w = w₀ := huniq w hwEq
    rw [hw_eq] at hwK; simp [K_out] at hwK; linarith
  have hz₀_eq : B.disc.extMap z₀ = A.disc.core v₁ :=
    (B.disc.extMap_eq (w₀, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hw₀
  let O_m : Set M := (B.disc.core '' K_out)ᶜ ∩ (e.source ∩ e ⁻¹' (ph '' B_e))
  have hOm_open : IsOpen O_m :=
    hKout_closed.isOpen_compl.inter (e.continuousOn.isOpen_inter_preimage e.open_source hph_open)
  have hm_Om : A.disc.core v₁ ∈ O_m :=
    ⟨hm_not_Kout, hz₀_eq ▸ mem_chart_source Euc4 _, hz₀_eq ▸ ⟨z₀, hz₀_Be, (hBe_eq z₀ hz₀_Be).2⟩⟩
  -- For all `u` near `v₁` (or `v₂`), `euc4SndCLM (ph.symm (e (discCoreMap4D A.disc u))) = 0`!
  have hA_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A.disc) :=
    A.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hZero_near : ∀ v : ClosedD2, v.1 ∈ OpenD2 → A.disc.core v = A.disc.core v₁ →
      (fun u : Euc2 => euc4SndCLM (ph.symm (e (discCoreMap4D A.disc u)))) =ᶠ[𝓝 v.1] 0 := by
    intro v hv_open hv_m
    have hmem_v : discCoreMap4D A.disc v.1 ∈ O_m := by
      rw [discCoreMap4D_eq_core A.disc v, hv_m]; exact hm_Om
    filter_upwards [isOpen_ball.mem_nhds hv_open,
      (hOm_open.preimage hA_sm.continuous).mem_nhds hmem_v] with u hu_open hu_Om
    let uD : ClosedD2 := ⟨u, ball_subset_closedBall hu_open⟩
    have hu_in_B : A.disc.core uD ∈ range B.disc.core := hRange_eq ▸ mem_range_self uD
    obtain ⟨w, hwEq⟩ := hu_in_B
    have hw_ball : dist w w₀ < r_w := by
      by_contra hge
      exact hu_Om.1 ⟨w, not_lt.mp hge, hwEq.trans (discCoreMap4D_eq_core A.disc uD).symm⟩
    have hw_Be : euc2ProdToEuc4 (w.1, 0) ∈ B_e := hr_w_sub (Metric.mem_ball.mpr hw_ball)
    have hEq_e : e (discCoreMap4D A.disc u) = ph (euc2ProdToEuc4 (w.1, 0)) := by
      rw [discCoreMap4D_eq_core A.disc uD, ← hwEq]
      change e (B.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)) = ph (euc2ProdToEuc4 (w.1, 0))
      rw [← B.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact (hBe_eq _ hw_Be).2.symm
    change euc4SndCLM (ph.symm (e (discCoreMap4D A.disc u))) = 0
    rw [hEq_e, ph.left_inv (hBe_src hw_Be)]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w.1, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfd_zero : ∀ v : ClosedD2, v.1 ∈ OpenD2 → A.disc.core v = A.disc.core v₁ →
      (euc4SndCLM.comp (fderiv ℝ ph.symm (e (A.disc.core v₁)))).comp
        (fderiv ℝ (e ∘ discCoreMap4D A.disc) v.1) = 0 := by
    intro v hv_open hv_m
    have hev := hZero_near v hv_open hv_m
    have h0 : fderiv ℝ (fun u : Euc2 => euc4SndCLM (ph.symm (e (discCoreMap4D A.disc u)))) v.1 = 0 := by
      rw [hev.fderiv_eq]; change fderiv ℝ (fun _ : Euc2 => (0 : Euc2)) v.1 = 0; simp
    have hph_diff : DifferentiableAt ℝ ph.symm (e (discCoreMap4D A.disc v.1)) := by
      rw [discCoreMap4D_eq_core A.disc v, hv_m]
      exact (hph_symm_cd.contDiffAt (hph_open.mem_nhds hm_Om.2.2)).differentiableAt (by simp)
    have heA_diff : DifferentiableAt ℝ (e ∘ discCoreMap4D A.disc) v.1 := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D A.disc v.1) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (by rw [discCoreMap4D_eq_core A.disc v, hv_m]; exact hm_Om.2.1))
      exact (contMDiffAt_iff_contDiffAt.mp (h1.comp v.1 hA_sm.contMDiffAt)).differentiableAt (by simp)
    have hcomp := (euc4SndCLM.hasFDerivAt.comp (e (discCoreMap4D A.disc v.1)) hph_diff.hasFDerivAt).comp
      v.1 heA_diff.hasFDerivAt
    have hfd_eq := hcomp.fderiv
    rw [discCoreMap4D_eq_core A.disc v, hv_m] at hfd_eq
    exact hfd_eq.symm.trans h0
  have h1 := hfd_zero v₁ hv₁_open rfl
  have h2 := hfd_zero v₂ hv₂_open hv_eq.symm
  -- Meanwhile `hv_tr` forces `transverseDiffMap (e ∘ discCoreMap4D A.disc) ... v₁ v₂` to be surjective!
  have hA_eq_cm : discCoreMap4D A.disc v₁.1 = discCoreMap4D A.disc v₂.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hv_eq
  have hchart_eq := manifoldTransverseSign4D_eq_of_chart orient hA_sm.contMDiffAt hA_sm.contMDiffAt
    hA_eq_cm (IsManifold.chart_mem_maximalAtlas _) (by rw [discCoreMap4D_eq_core]; exact hm_Om.2.1)
  have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num)
      (e ∘ discCoreMap4D A.disc) (e ∘ discCoreMap4D A.disc) v₁.1 v₂.1 ≠ 0 := by
    intro h0; apply hv_tr; rw [hchart_eq, h0, mul_zero]
  have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ discCoreMap4D A.disc) (e ∘ discCoreMap4D A.disc) v₁.1 v₂.1).toLinearMap ≠ 0 := by
    intro h0; apply hts_ne; unfold transverseSign; simp [h0]
  have hsurj_td : Surjective (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ discCoreMap4D A.disc) (e ∘ discCoreMap4D A.disc) v₁.1 v₂.1) :=
    ((bijective_iff_det_ne_zero_A8 _).mpr hdet_ne).2
  -- Also `fderiv ℝ ph.symm (e (A.disc.core v₁))` is bijective (inverse of `fderiv ℝ ph z₀`)!
  have hph_bij : Bijective (fderiv ℝ ph.symm (e (A.disc.core v₁))) := by
    have he_val : e (A.disc.core v₁) = ph z₀ := by rw [← hz₀_eq]; exact (hBe_eq z₀ hz₀_Be).2.symm
    have hph_diff_s : DifferentiableAt ℝ ph.symm (ph z₀) :=
      (hph_symm_cd.contDiffAt (hph_open.mem_nhds ⟨z₀, hz₀_Be, rfl⟩)).differentiableAt (by simp)
    have hph_diff_p : DifferentiableAt ℝ ph z₀ := by
      have hF_cd : ContDiffAt ℝ ∞ (e ∘ B.disc.extMap) z₀ := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ B.disc.contMDiff_extMap.contMDiffAt
      exact (hF_cd.differentiableAt (by simp)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hBe_open.mem_nhds hz₀_Be) fun z hz => (hBe_eq z hz).2)
    have hsurj : Surjective (fderiv ℝ ph.symm (e (A.disc.core v₁))).toLinearMap := by
      rw [he_val]
      intro v
      refine ⟨fderiv ℝ ph z₀ v, ?_⟩
      have hph_ev2 : (ph.symm ∘ ph) =ᶠ[𝓝 z₀] id := by
        filter_upwards [ph.open_source.mem_nhds (hBe_src hz₀_Be)] with z hz; exact ph.left_inv hz
      have hchain2 : (fderiv ℝ ph.symm (ph z₀)).comp (fderiv ℝ ph z₀) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z₀ hph_diff_s hph_diff_p, hph_ev2.fderiv_eq, fderiv_id]
      exact congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hchain2
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- Contradiction: `euc4SndCLM ∘ fderiv ph.symm` is surjective onto `Euc2` yet vanishes on `range transverseDiffMap`!
  let v_nz : Euc2 := WithLp.toLp 2 ![1, 0]
  have hv_nz : v_nz ≠ 0 := fun h => by
    have := congrArg (fun w : Euc2 => w 0) h; simp [v_nz] at this
  obtain ⟨y4, hy4⟩ := hph_bij.2 (euc2ProdToEuc4 (0, v_nz))
  obtain ⟨z4, hz4⟩ := hsurj_td y4
  have hvan : euc4SndCLM (fderiv ℝ ph.symm (e (A.disc.core v₁))
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e ∘ discCoreMap4D A.disc) (e ∘ discCoreMap4D A.disc) v₁.1 v₂.1 z4)) = 0 := by
    change euc4SndCLM (fderiv ℝ ph.symm (e (A.disc.core v₁))
      (fderiv ℝ (e ∘ discCoreMap4D A.disc) v₁.1 (projLeft _ z4) +
       fderiv ℝ (e ∘ discCoreMap4D A.disc) v₂.1 (projRight _ z4))) = 0
    rw [map_add, map_add]
    have ha := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L (projLeft (show 2 + 2 = 4 by norm_num) z4)) h1
    have hb := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L (projRight (show 2 + 2 = 4 by norm_num) z4)) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at ha hb
    rw [ha, hb, add_zero]
  rw [hz4, hy4] at hvan
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v_nz))).2 = 0 at hvan
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hvan
  exact hv_nz hvan

/-- **Connectedness Localization of `D_cz` Preimages (`p1bStep3_uniDrv_Dcz_hits_in_inner`)**:
Suppose `Δ_a : SmoothCap4D b_a` has AT LEAST ONE 4D-transverse self-DP `(v₁, v₂)` inside
`K_inner := Δ_a.disc.core '' {v : ClosedD2 | ‖v.1‖ ≤ r_col}` (`0 < r_col < 1`),
`D_cz : SmoothCap4D (b_a.flipU flip_b)` satisfies the `disc_tube_along_guiding_arc_into_cap_4d`
conclusions (`range D_cz.disc.core = range Δ_a.disc.core`, all self-DPs of `D_cz` have `‖w‖ < 1/2`,
`0 < δ_s ≤ 1/8`, `D_cz.disc.core '' {‖w‖ = 1 - δ_s} ⊆ V_s0`), and `Disjoint V_s0 K_inner`.
Then EVERY `w : ClosedD2` with `D_cz.disc.core w ∈ K_inner` satisfies `‖w.1‖ < 1 - δ_s`! -/
theorem p1bStep3_uniDrv_Dcz_hits_in_inner
    (orient : SmoothOrientation4D M) {K : Set M} {b_a : FramedDiskBoundary M K} {flip_b : Bool}
    (Δ_a : SmoothCap4D b_a) (D_cz : SmoothCap4D (b_a.flipU flip_b))
    (hRange_eq : range D_cz.disc.core = range Δ_a.disc.core)
    {r_col δ_s : ℝ} (hr_pos : 0 < r_col) (hr_lt1 : r_col < 1)
    (hδ_pos : 0 < δ_s) (hδ_le : δ_s ≤ 1 / 8)
    {V_s0 : Set M} (hVs0_bdy : range b_a.map ⊆ V_s0)
    (hVs0_disj : Disjoint V_s0 (Δ_a.disc.core '' {v : ClosedD2 | ‖v.1‖ ≤ r_col}))
    (hCz_circle : ∀ w : ClosedD2, ‖w.1‖ = 1 - δ_s → D_cz.disc.core w ∈ V_s0)
    (hCz_dp_half : ∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
      ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    {v₁ v₂ : ClosedD2} (hv_ne : v₁ ≠ v₂) (hv₁_le : ‖v₁.1‖ ≤ r_col) (hv₂_le : ‖v₂.1‖ ≤ r_col)
    (hv_eq : Δ_a.disc.core v₁ = Δ_a.disc.core v₂)
    (hv_tr : manifoldTransverseSign4D orient (discCoreMap4D Δ_a.disc) (discCoreMap4D Δ_a.disc) v₁.1 v₂.1 ≠ 0) :
    ∀ w : ClosedD2, D_cz.disc.core w ∈ Δ_a.disc.core '' {v : ClosedD2 | ‖v.1‖ ≤ r_col} →
      ‖w.1‖ < 1 - δ_s := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let K_in : Set M := Δ_a.disc.core '' {v : ClosedD2 | ‖v.1‖ ≤ r_col}
  let X : Set ClosedD2 := D_cz.disc.core ⁻¹' K_in
  have hX_closed : IsClosed X := by
    have hKin_cpt : IsCompact K_in :=
      (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
        Δ_a.disc.core.continuous
    exact hKin_cpt.isClosed.preimage D_cz.disc.core.continuous
  have hX_no_circ : ∀ w ∈ X, ‖w.1‖ ≠ 1 - δ_s := fun w hw hEq =>
    disjoint_left.mp hVs0_disj (hCz_circle w hEq) hw
  let X_in : Set ClosedD2 := X ∩ {w : ClosedD2 | ‖w.1‖ ≤ 1 - δ_s}
  let X_out : Set ClosedD2 := X ∩ {w : ClosedD2 | 1 - δ_s ≤ ‖w.1‖}
  have hXin_cpt : IsCompact X_in :=
    (hX_closed.inter (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)).isCompact
  have hXout_cpt : IsCompact X_out :=
    (hX_closed.inter (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))).isCompact
  have hFin_cl : IsClosed (D_cz.disc.core '' X_in) := (hXin_cpt.image D_cz.disc.core.continuous).isClosed
  have hFout_cl : IsClosed (D_cz.disc.core '' X_out) := (hXout_cpt.image D_cz.disc.core.continuous).isClosed
  have hCov : K_in ⊆ D_cz.disc.core '' X_in ∪ D_cz.disc.core '' X_out := by
    intro m hm
    have hm_rng : m ∈ range D_cz.disc.core := hRange_eq.symm ▸ (by rcases hm with ⟨v, _, rfl⟩; exact mem_range_self v)
    obtain ⟨w, rfl⟩ := hm_rng
    rcases le_total ‖w.1‖ (1 - δ_s) with hle | hge
    · exact Or.inl ⟨w, ⟨hm, hle⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨hm, hge⟩, rfl⟩
  have hDisj : Disjoint (D_cz.disc.core '' X_in) (D_cz.disc.core '' X_out) := by
    rw [disjoint_left]
    rintro _ ⟨w₁, ⟨hw₁X, hw₁_le⟩, rfl⟩ ⟨w₂, ⟨hw₂X, hw₂_ge⟩, hEq⟩
    have hw₁_lt : ‖w₁.1‖ < 1 - δ_s := lt_of_le_of_ne hw₁_le (hX_no_circ w₁ hw₁X)
    have hw₂_gt : 1 - δ_s < ‖w₂.1‖ := lt_of_le_of_ne hw₂_ge (hX_no_circ w₂ hw₂X).symm
    have hne : w₁ ≠ w₂ := fun h => by subst h; linarith
    have hhalf := (hCz_dp_half w₁ w₂ hne hEq.symm).2
    linarith
  -- `K_in` is preconnected (continuous image of convex `closedBall 0 r_col`)!
  have hKin_conn : IsPreconnected K_in := by
    have hball_eq : {v : ClosedD2 | ‖v.1‖ ≤ r_col} =
        Subtype.val ⁻¹' Metric.closedBall (0 : Euc2) r_col := by
      ext v; simp [mem_closedBall_zero_iff]
    have hImg : K_in = (discCoreMap4D Δ_a.disc) '' Metric.closedBall (0 : Euc2) r_col := by
      ext m; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.1, mem_closedBall_zero_iff.mpr hv, discCoreMap4D_eq_core Δ_a.disc v⟩
      · rintro ⟨x, hx, rfl⟩
        have hx1 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans hr_lt1.le)
        exact ⟨⟨x, hx1⟩, mem_closedBall_zero_iff.mp hx, (discCoreMap4D_eq_core Δ_a.disc ⟨x, hx1⟩).symm⟩
    rw [hImg]
    exact (convex_closedBall (0 : Euc2) r_col).isPreconnected.image _
      (Δ_a.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
  -- `Δ_a.disc.core v₁` lies in `D_cz.disc.core '' X_in` via `p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp`!
  have hv₁_not_bdy : Δ_a.disc.core v₁ ∉ range (b_a.flipU flip_b).map := by
    rw [FramedDiskBoundary.range_flipU]
    intro hmem
    exact disjoint_left.mp hVs0_disj (hVs0_bdy hmem) ⟨v₁, hv₁_le, rfl⟩
  obtain ⟨w₁, w₂, hw_ne, hw₁_eq, hw₂_eq⟩ :=
    p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp orient Δ_a D_cz hRange_eq.symm
      hv_ne (mem_ball_zero_iff.mpr (lt_of_le_of_lt hv₁_le hr_lt1))
      (mem_ball_zero_iff.mpr (lt_of_le_of_lt hv₂_le hr_lt1)) hv_eq hv_tr hv₁_not_bdy
  have hw₁_half : ‖w₁.1‖ < 1 / 2 := (hCz_dp_half w₁ w₂ hw_ne (hw₁_eq.trans hw₂_eq.symm)).1
  have hmem_in : Δ_a.disc.core v₁ ∈ D_cz.disc.core '' X_in := by
    refine ⟨w₁, ⟨?_, by linarith⟩, hw₁_eq⟩
    show D_cz.disc.core w₁ ∈ K_in
    rw [hw₁_eq]; exact ⟨v₁, hv₁_le, rfl⟩
  -- By preconnectedness of `K_in`, `K_in ⊆ D_cz.disc.core '' X_in`!
  have hKin_sub : K_in ⊆ D_cz.disc.core '' X_in := by
    intro m hm
    by_contra hm_nin
    have hcov' : K_in ⊆ (D_cz.disc.core '' X_out)ᶜ ∪ (D_cz.disc.core '' X_in)ᶜ := fun y _ => by
      by_cases hy : y ∈ D_cz.disc.core '' X_out
      · exact Or.inr fun h' => disjoint_left.mp hDisj h' hy
      · exact Or.inl hy
    have hne1 : (K_in ∩ (D_cz.disc.core '' X_out)ᶜ).Nonempty :=
      ⟨Δ_a.disc.core v₁, ⟨v₁, hv₁_le, rfl⟩, fun h => disjoint_left.mp hDisj hmem_in h⟩
    have hne2 : (K_in ∩ (D_cz.disc.core '' X_in)ᶜ).Nonempty := ⟨m, hm, hm_nin⟩
    obtain ⟨y, hyK, hy_nout, hy_nin⟩ := hKin_conn _ _ hFout_cl.isOpen_compl hFin_cl.isOpen_compl hcov' hne1 hne2
    rcases hCov hyK with h1 | h2
    · exact hy_nin h1
    · exact hy_nout h2
  intro w hw
  by_contra hge
  push Not at hge
  exact disjoint_left.mp hDisj (hKin_sub hw) ⟨w, ⟨hw, hge⟩, rfl⟩

/-! ### Balanced 2-Kink Insertion on Embedded `Δ_a` (`p1bStep3_uniDrv_ensure_nonempty_selfDP`) -/

private def uniDrv2KinkSign : Fin 2 → Bool := ![true, false]

private lemma uniDrv2KinkSign_sum : OAIBridge.boolSignSum uniDrv2KinkSign = 0 := by
  simp [OAIBridge.boolSignSum, uniDrv2KinkSign, Fin.sum_univ_two]

private def uniDrv2KinkBase : Euc4 → Euc4 := fun x =>
  complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkFramed uniDrv2KinkSign (complexTwoToEuc4CLE_A8.symm x))

private lemma contDiff_uniDrv2KinkBase : ContDiff ℝ ∞ uniDrv2KinkBase :=
  complexTwoToEuc4CLE_A8.contDiff.comp
    ((OAIBridge.contDiff_multiKinkFramed uniDrv2KinkSign).comp complexTwoToEuc4CLE_A8.symm.contDiff)

private lemma exists_uniDrv2Kink_tube_radius :
    ∃ ε_nv : ℝ, 0 < ε_nv ∧ ε_nv ≤ 1 ∧
      ∀ u ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) ε_nv,
        Bijective (fderiv ℝ uniDrv2KinkBase (euc2ProdToEuc4 (u, w))) := by
  have hF₀_bij0 : ∀ u ∈ ClosedD2, Bijective (fderiv ℝ uniDrv2KinkBase (euc2ProdToEuc4 (u, 0))) := fun u _ => by
    have hcomp := complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (((OAIBridge.contDiff_multiKinkFramed uniDrv2KinkSign).differentiable (by simp) _).hasFDerivAt.comp
        (euc2ProdToEuc4 (u, 0)) complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    change Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ OAIBridge.multiKinkFramed uniDrv2KinkSign ∘
      ⇑complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    rw [hcomp.fderiv, complexTwoToEuc4CLE_A8_symm_prod, map_zero]
    exact complexTwoToEuc4CLE_A8.bijective.comp
      ((OAIBridge.multiKinkFramed_fderiv_bijective uniDrv2KinkSign _).comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hdet_cont : Continuous (fun x : Euc4 => LinearMap.det (fderiv ℝ uniDrv2KinkBase x).toLinearMap) :=
    continuous_det_euc4_clm_A8.comp (contDiff_uniDrv2KinkBase.continuous_fderiv (by simp))
  let U_nz : Set Euc4 := {x : Euc4 | LinearMap.det (fderiv ℝ uniDrv2KinkBase x).toLinearMap ≠ 0}
  have hU_open : IsOpen U_nz := isOpen_ne.preimage hdet_cont
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hK0_comp : IsCompact K0 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hK0_sub : K0 ⊆ U_nz := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    exact (bijective_iff_det_ne_zero_A8 _).mp (hF₀_bij0 u hu)
  obtain ⟨ρ, hρ, hthick⟩ := hK0_comp.exists_thickening_subset_open hU_open hK0_sub
  refine ⟨min (ρ / 2) 1, lt_min (half_pos hρ) zero_lt_one, min_le_right _ _, fun u hu w hw => ?_⟩
  apply (bijective_iff_det_ne_zero_A8 _).mpr
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((0 : Euc2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
  have hnw : ‖euc2ProdToEuc4 ((0 : Euc2), w)‖ = ‖w‖ := by
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc2), w)), norm_nonneg w]
  rw [hnw]
  have h1 : ‖w‖ ≤ ρ / 2 := (mem_closedBall_zero_iff.mp hw).trans (min_le_left _ _)
  linarith

set_option maxHeartbeats 2400000 in
/-- **Ensure Nonempty Balanced Self-DP Set on `Δ_a` (`p1bStep3_uniDrv_ensure_nonempty_selfDP`)**:
Given `(M_a, Δ_a : SmoothCap4D b_a)` with `Δ_a` balanced/transverse/finite/triple-free and a closed
obstacle `Z_avoid` avoiding `Δ_a.disc.core u₀` at some interior point `u₀ ∈ OpenD2`, produces
`(b_a', M_a', Δ_a')` such that:
- `Δ_a'` has AT LEAST ONE 4D-transverse self-DP, while STILL being balanced (`= 0`), transverse,
  finite, triple-free, with `range Δ_a'.disc.framing ⊆ range Δ_a.disc.framing` and `openInt` subset,
- `M_a'` has the EXACT same `core` and `discCoreMap4D` as `M_a`, `Injective M_a'.disc.framing`,
  `range M_a'.disc.framing ⊆ range M_a.disc.framing`, and collar subset,
- On every point hitting `Z_avoid` (either in `Δ_a` or in `Δ_a'`), `Δ_a'` agrees with `Δ_a`
  pointwise and in local germ (`discCoreMap4D Δ_a' =ᶠ[𝓝 u] discCoreMap4D Δ_a`)! -/
theorem p1bStep3_uniDrv_ensure_nonempty_selfDP
    (orient : SmoothOrientation4D M) {K : Set M} {b_a : FramedDiskBoundary M K}
    (M_a Δ_a : SmoothCap4D b_a) (hMa_inj : Injective M_a.disc.framing)
    (hΔ_open_disj_M : Disjoint
      (Δ_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (M_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hΔ_tr : ∀ u v : ClosedD2, u ≠ v → Δ_a.disc.core u = Δ_a.disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D Δ_a.disc) (discCoreMap4D Δ_a.disc) u.1 v.1 ≠ 0)
    (hΔ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a.disc.core p.1 = Δ_a.disc.core p.2}.Finite)
    (hΔ_nt : ∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
      Δ_a.disc.core u = Δ_a.disc.core v → Δ_a.disc.core u ≠ Δ_a.disc.core w)
    (hΔ_bal : discSelfInterSignSum orient Δ_a.disc = 0)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    {u₀ : ClosedD2} (hu₀_open : u₀.1 ∈ OpenD2) (hu₀_nZ : Δ_a.disc.core u₀ ∉ Z_avoid) :
    ∃ (b_a' : FramedDiskBoundary M K) (M_a' Δ_a' : SmoothCap4D b_a'),
      range b_a'.map ⊆ range b_a.map ∧
      range M_a'.disc.framing ⊆ range M_a.disc.framing ∧
      M_a'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        M_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      M_a'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        M_a.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ∧
      Injective M_a'.disc.framing ∧
      (∀ u : ClosedD2, M_a'.disc.core u = M_a.disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D M_a'.disc u = discCoreMap4D M_a.disc u) ∧
      range Δ_a'.disc.framing ⊆ range Δ_a.disc.framing ∧
      Disjoint (Δ_a'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (M_a'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ u v : ClosedD2, u ≠ v → Δ_a'.disc.core u = Δ_a'.disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D Δ_a'.disc) (discCoreMap4D Δ_a'.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a'.disc.core p.1 = Δ_a'.disc.core p.2}.Finite ∧
      (∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
        Δ_a'.disc.core u = Δ_a'.disc.core v → Δ_a'.disc.core u ≠ Δ_a'.disc.core w) ∧
      discSelfInterSignSum orient Δ_a'.disc = 0 ∧
      (∃ v₁ v₂ : ClosedD2, v₁ ≠ v₂ ∧ Δ_a'.disc.core v₁ = Δ_a'.disc.core v₂) ∧
      (∀ u : ClosedD2, Δ_a.disc.core u ∈ Z_avoid ∨ Δ_a'.disc.core u ∈ Z_avoid →
        Δ_a'.disc.core u = Δ_a.disc.core u ∧ discCoreMap4D Δ_a'.disc =ᶠ[𝓝 u.1] discCoreMap4D Δ_a.disc) := by
  classical
  -- Fast path: if `Δ_a` already has at least one self-DP, return `(b_a, M_a, Δ_a)` unchanged!
  by_cases hne : ∃ v₁ v₂ : ClosedD2, v₁ ≠ v₂ ∧ Δ_a.disc.core v₁ = Δ_a.disc.core v₂
  · exact ⟨b_a, M_a, Δ_a, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, hMa_inj,
      fun _ => rfl, fun _ => rfl, Subset.rfl, hΔ_open_disj_M,
      hΔ_tr, hΔ_fin, hΔ_nt, hΔ_bal, hne, fun _ _ => ⟨rfl, EventuallyEq.rfl⟩⟩
  -- Otherwise `Δ_a.disc.core` is INJECTIVE on `ClosedD2`: insert a local balanced 2-kink around `u₀`!
  have hΔ_inj : Injective Δ_a.disc.core := fun x y hxy => by
    by_contra h; exact hne ⟨x, y, h, hxy⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  obtain ⟨ε_nv, hεnv_pos, hεnv_le1, h2k_bij⟩ := exists_uniDrv2Kink_tube_radius
  let z₀ : ℂ := complexToEuc2CLE_A8.symm u₀.1
  have hz₀_norm : ‖z₀‖ = ‖u₀.1‖ := complexToEuc2CLE_A8_symm_norm u₀.1
  have hu₀_lt1 : ‖u₀.1‖ < 1 := mem_ball_zero_iff.mp hu₀_open
  -- Local injectivity + constant chart sign of `Δ_a.disc.extMap` around `(u₀, 0)`:
  let p₀ : M := Δ_a.disc.extMap (euc2ProdToEuc4 (u₀.1, 0))
  let e₀ := chartAt Euc4 p₀
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hbij₀ := Δ_a.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨r_inj, hr_inj_pos, hΔ_inj_ball⟩ :=
    locally_injective_of_bijective_fderiv_4D Δ_a.disc.contMDiff_extMap.contMDiffAt hbij₀
  -- Constant chart sign & constant sign of `det(D(e₀ ∘ Δ_a.extMap))` on `ball (u₀, 0) r_or`:
  have heΔ_cd : ContDiffAt ℝ ∞ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
        (e₀.open_source.mem_nhds (mem_chart_source Euc4 p₀))).comp _ Δ_a.disc.contMDiff_extMap.contMDiffAt)
  have hdet_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) z).toLinearMap)
      (euc2ProdToEuc4 (u₀.1, 0)) :=
    continuous_det_euc4_clm_A8.continuousAt.comp (heΔ_cd.continuousAt_fderiv (by simp))
  have hdet0_ne : LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap ≠ 0 :=
    (bijective_iff_det_ne_zero_A8 _).mp hbij₀
  have hsign_ev : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (u₀.1, 0)),
      Δ_a.disc.extMap z ∈ e₀.source ∧
      orient.chartSign e₀ (Δ_a.disc.extMap z) = orient.chartSign e₀ p₀ ∧
      LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) z).toLinearMap ≠ 0 ∧
      (0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) z).toLinearMap ↔
       0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap) := by
    have h1 := Δ_a.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (e₀.open_source.mem_nhds (mem_chart_source Euc4 p₀))
        (orient.chartSign_locallyConstant e₀ he₀ p₀ (mem_chart_source Euc4 p₀)))
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · filter_upwards [h1, hdet_cont.eventually (Iio_mem_nhds hneg)] with z hz1 hz2
      exact ⟨hz1.1, hz1.2, hz2.ne, ⟨fun h => (lt_asymm h hz2).elim, fun h => (lt_asymm h hneg).elim⟩⟩
    · filter_upwards [h1, hdet_cont.eventually (Ioi_mem_nhds hpos)] with z hz1 hz2
      exact ⟨hz1.1, hz1.2, hz2.ne', ⟨fun _ => hpos, fun _ => hz2⟩⟩
  obtain ⟨r_or, hr_or_pos, hr_or_ball⟩ := Metric.eventually_nhds_iff.mp hsign_ev
  -- Bound norm of `uniDrv2KinkBase` on compact `ClosedD2 × closedBall 0 ε_nv`:
  let K_dom : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ closedBall (0 : Euc2) ε_nv)
  have hKdom_cpt : IsCompact K_dom :=
    ((isCompact_closedBall (0 : Euc2) 1).prod (isCompact_closedBall (0 : Euc2) ε_nv)).image continuous_euc2ProdToEuc4
  obtain ⟨C_k, hCk_bound⟩ := (hKdom_cpt.image (continuous_norm.comp contDiff_uniDrv2KinkBase.continuous)).isBounded.subset_closedBall (0 : ℝ)
  let M_k : ℝ := max 1 (|C_k| + 1)
  have hMk_ge1 : 1 ≤ M_k := le_max_left _ _
  have hMk_pos : 0 < M_k := lt_of_lt_of_le zero_lt_one hMk_ge1
  have h2k_norm_le : ∀ u ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) ε_nv,
      ‖uniDrv2KinkBase (euc2ProdToEuc4 (u, w))‖ ≤ M_k := fun u hu w hw => by
    have hmem := hCk_bound ⟨_, ⟨(u, w), ⟨hu, hw⟩, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans ((le_abs_self C_k).trans (by dsimp only [M_k]; linarith [le_max_right (1 : ℝ) (|C_k| + 1)]))
  -- Avoid `Z_avoid` and `Δ_a.core '' {r_sep ≤ ‖u - u₀‖}` near `(u₀, 0)`!
  let r_sep : ℝ := min (r_inj / 4) (min (r_or / 4) ((1 - ‖u₀.1‖) / 2))
  have hrsep_pos : 0 < r_sep := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  let C_out : Set ClosedD2 := {u : ClosedD2 | r_sep ≤ ‖u.1 - u₀.1‖}
  have hKout_cl : IsClosed (Δ_a.disc.core '' C_out) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      Δ_a.disc.core.continuous).isClosed
  have hu₀_nKout : Δ_a.disc.core u₀ ∉ Δ_a.disc.core '' C_out := by
    rintro ⟨u, hu, huEq⟩
    have h := hΔ_inj huEq; subst h; simp [C_out] at hu; linarith
  have hOgood_open : IsOpen ((Z_avoid ∪ Δ_a.disc.core '' C_out)ᶜ) := (hZ_closed.union hKout_cl).isOpen_compl
  have hu₀_Ogood : Δ_a.disc.extMap (euc2ProdToEuc4 (u₀.1, 0)) ∈ (Z_avoid ∪ Δ_a.disc.core '' C_out)ᶜ := by
    change Δ_a.disc.extMap (handleToEuc4 (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ _
    rw [Δ_a.disc.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)]
    rintro (hZ | hK)
    · exact hu₀_nZ hZ
    · exact hu₀_nKout hK
  obtain ⟨r_good, hr_good_pos, hr_good_sub⟩ :=
    Metric.isOpen_iff.mp (hOgood_open.preimage Δ_a.disc.contMDiff_extMap.continuous)
      (euc2ProdToEuc4 (u₀.1, 0)) hu₀_Ogood
  let ρ_k : ℝ := min (min (r_sep / (2 * M_k)) (r_good / (2 * M_k))) (1 / (2 * M_k))
  have hρk_pos : 0 < ρ_k := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hρk_M_sep : ρ_k * M_k ≤ r_sep / 2 := by
    have h1 : ρ_k ≤ r_sep / (2 * M_k) := (min_le_left _ _).trans (min_le_left _ _)
    calc ρ_k * M_k ≤ (r_sep / (2 * M_k)) * M_k := mul_le_mul_of_nonneg_right h1 hMk_pos.le
      _ = r_sep / 2 := by field_simp [hMk_pos.ne']
  have hρk_M_good : ρ_k * M_k ≤ r_good / 2 := by
    have h1 : ρ_k ≤ r_good / (2 * M_k) := (min_le_left _ _).trans (min_le_right _ _)
    calc ρ_k * M_k ≤ (r_good / (2 * M_k)) * M_k := mul_le_mul_of_nonneg_right h1 hMk_pos.le
      _ = r_good / 2 := by field_simp [hMk_pos.ne']
  have hρk_M_half : ρ_k * M_k ≤ 1 / 2 := by
    have h1 : ρ_k ≤ 1 / (2 * M_k) := min_le_right _ _
    calc ρ_k * M_k ≤ (1 / (2 * M_k)) * M_k := mul_le_mul_of_nonneg_right h1 hMk_pos.le
      _ = 1 / 2 := by field_simp [hMk_pos.ne']
  have hρk_le_rsep : ρ_k ≤ r_sep / 2 := by nlinarith
  have hρk_u₀_lt1 : ‖u₀.1‖ + ρ_k * M_k < 1 := by
    have h1 : r_sep ≤ (1 - ‖u₀.1‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let c_sc : ℝ := ρ_k * ε_nv
  have hc_pos : 0 < c_sc := by positivity
  have hc_le1 : ‖(0 : Euc2)‖ + c_sc ≤ 1 := by
    rw [norm_zero, zero_add]; dsimp only [c_sc]; nlinarith
  -- Define `b_a'`, `M_a'`, and the local 2-kink coordinate map `K_mod : Euc4 → Euc4`!
  let b_a' : FramedDiskBoundary M K := b_a.shiftNormal 0 c_sc hc_pos hc_le1
  let M_a' : SmoothCap4D b_a' := M_a.shiftNormal 0 c_sc hc_pos hc_le1
  let K_mod : Euc4 → Euc4 := fun x =>
    let p := euc4ToEuc2Prod x
    if ‖p.1 - u₀.1‖ < ρ_k then
      euc2ProdToEuc4 (u₀.1, 0) + ρ_k • uniDrv2KinkBase (euc2ProdToEuc4 (ρ_k⁻¹ • (p.1 - u₀.1), ε_nv • p.2))
    else
      euc2ProdToEuc4 (p.1, c_sc • p.2)
  have hKmod_outer : ∀ x : Euc4, (7 / 8 : ℝ) * ρ_k ≤ ‖(euc4ToEuc2Prod x).1 - u₀.1‖ →
      K_mod x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, c_sc • (euc4ToEuc2Prod x).2) := fun x hx => by
    dsimp only [K_mod]
    split_ifs with hlt
    · have h78 : (7 / 8 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (ρ_k⁻¹ • ((euc4ToEuc2Prod x).1 - u₀.1))‖ := by
        rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
          ← div_eq_inv_mul, le_div_iff₀ hρk_pos]; exact hx
      dsimp only [uniDrv2KinkBase]
      rw [complexTwoToEuc4CLE_A8_symm_prod, OAIBridge.multiKinkFramed_outer uniDrv2KinkSign h78,
        uniDrv2KinkSign_sum, mul_zero, rotateNormal_circlePow_zero, complexTwoToEuc4CLE_A8_apply,
        complexToEuc2CLE_A8.apply_symm_apply, complexToEuc2CLE_A8.apply_symm_apply]
      apply PiLp.ext; intro j; fin_cases j <;>
        simp [euc2ProdToEuc4, mkEuc4, c_sc, mul_assoc, mul_inv_cancel_left₀ hρk_pos.ne'] <;> ring
    · rfl
  have hKmod_cd : ContDiff ℝ ∞ K_mod := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hlt : ‖(euc4ToEuc2Prod x).1 - u₀.1‖ < ρ_k
    · have hO : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).1 - u₀.1‖ < ρ_k} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      have hev : K_mod =ᶠ[𝓝 x] fun y =>
          euc2ProdToEuc4 (u₀.1, 0) + ρ_k • uniDrv2KinkBase
            (euc2ProdToEuc4 (ρ_k⁻¹ • ((euc4ToEuc2Prod y).1 - u₀.1), ε_nv • (euc4ToEuc2Prod y).2)) :=
        Filter.eventually_of_mem (hO.mem_nhds hlt) fun y hy => by dsimp only [K_mod]; rw [ite_eq_left hy]
      have hcd : ContDiff ℝ ∞ (fun y : Euc4 =>
          euc2ProdToEuc4 (u₀.1, 0) + ρ_k • uniDrv2KinkBase
            (euc2ProdToEuc4 (ρ_k⁻¹ • ((euc4ToEuc2Prod y).1 - u₀.1), ε_nv • (euc4ToEuc2Prod y).2))) :=
        contDiff_const.add ((contDiff_const (c := ρ_k)).smul (contDiff_uniDrv2KinkBase.comp
          (euc2ProdToEuc4CLM.contDiff.comp
            (((contDiff_const (c := ρ_k⁻¹)).smul (euc4FstCLM.contDiff.sub contDiff_const)).prodMk
              ((contDiff_const (c := ε_nv)).smul euc4SndCLM.contDiff)))))
      exact hcd.contDiffAt.congr_of_eventuallyEq hev
    · have hO : IsOpen {y : Euc4 | (7 / 8 : ℝ) * ρ_k < ‖(euc4ToEuc2Prod y).1 - u₀.1‖} :=
        isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hgt : (7 / 8 : ℝ) * ρ_k < ‖(euc4ToEuc2Prod x).1 - u₀.1‖ := by linarith [not_lt.mp hlt]
      have hev : K_mod =ᶠ[𝓝 x] fun y => euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, c_sc • (euc4ToEuc2Prod y).2) :=
        Filter.eventually_of_mem (hO.mem_nhds hgt) fun y hy => hKmod_outer y hy.le
      have hcd : ContDiff ℝ ∞ (fun y : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, c_sc • (euc4ToEuc2Prod y).2)) :=
        euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((contDiff_const (c := c_sc)).smul euc4SndCLM.contDiff))
      exact hcd.contDiffAt.congr_of_eventuallyEq hev
  -- Range & inner-ball bounds of `K_mod` on `StandardHandle`:
  have hKmod_inner_dist : ∀ p : StandardHandle, ‖p.1.1 - u₀.1‖ < ρ_k →
      dist (K_mod (handleToEuc4 p)) (euc2ProdToEuc4 (u₀.1, 0)) ≤ ρ_k * M_k := fun p hp => by
    have hEq : K_mod (handleToEuc4 p) =
        euc2ProdToEuc4 (u₀.1, 0) + ρ_k • uniDrv2KinkBase (euc2ProdToEuc4 (ρ_k⁻¹ • (p.1.1 - u₀.1), ε_nv • p.2.1)) := by
      simp [K_mod, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp]
    rw [hEq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρk_pos.le]
    have hu' : ρ_k⁻¹ • (p.1.1 - u₀.1) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
        ← div_eq_inv_mul, div_le_one hρk_pos]; exact hp.le
    have hw' : ε_nv • p.2.1 ∈ closedBall (0 : Euc2) ε_nv := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεnv_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    exact mul_le_mul_of_nonneg_left (h2k_norm_le _ hu' _ hw') hρk_pos.le
  have hKmod_handle : ∀ p : StandardHandle,
      ∃ q : StandardHandle, K_mod (handleToEuc4 p) = handleToEuc4 q ∧ ((p.1 : Euc2) ∈ OpenD2 → (q.1 : Euc2) ∈ OpenD2) := fun p => by
    by_cases hp : ‖p.1.1 - u₀.1‖ < ρ_k
    · have hd := hKmod_inner_dist p hp
      let a := (euc4ToEuc2Prod (K_mod (handleToEuc4 p))).1
      let b := (euc4ToEuc2Prod (K_mod (handleToEuc4 p))).2
      have ha_sub : ‖a - u₀.1‖ ≤ ρ_k * M_k := by
        calc ‖a - u₀.1‖ = ‖euc4FstCLM (K_mod (handleToEuc4 p) - euc2ProdToEuc4 (u₀.1, 0))‖ := by
              rw [map_sub]; congr 1
              change a - u₀.1 = a - (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀.1, 0))).1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          _ ≤ ‖K_mod (handleToEuc4 p) - euc2ProdToEuc4 (u₀.1, 0)‖ := uniDrv02A3a_norm_euc4Fst_le _
          _ = dist (K_mod (handleToEuc4 p)) (euc2ProdToEuc4 (u₀.1, 0)) := (dist_eq_norm _ _).symm
          _ ≤ ρ_k * M_k := hd
      have hb_le : ‖b‖ ≤ ρ_k * M_k := by
        calc ‖b‖ = ‖euc4SndCLM (K_mod (handleToEuc4 p) - euc2ProdToEuc4 (u₀.1, 0))‖ := by
              rw [map_sub]; congr 1
              change b = b - (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀.1, 0))).2
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_zero]
          _ ≤ ‖K_mod (handleToEuc4 p) - euc2ProdToEuc4 (u₀.1, 0)‖ := uniDrv02A3a_norm_euc4Snd_le _
          _ = dist (K_mod (handleToEuc4 p)) (euc2ProdToEuc4 (u₀.1, 0)) := (dist_eq_norm _ _).symm
          _ ≤ ρ_k * M_k := hd
      have ha_lt1 : ‖a‖ < 1 := by
        have htri : ‖a‖ ≤ ‖a - u₀.1‖ + ‖u₀.1‖ := by simpa [sub_add_cancel] using norm_add_le (a - u₀.1) u₀.1
        linarith
      refine ⟨(⟨a, mem_closedBall_zero_iff.mpr ha_lt1.le⟩, ⟨b, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_,
        fun _ => mem_ball_zero_iff.mpr ha_lt1⟩
      exact (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    · have hEq : K_mod (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, c_sc • p.2.1) := by
        simp [K_mod, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp]
      have hw : c_sc • p.2.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have : c_sc ≤ 1 := by simpa using hc_le1
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact ⟨(p.1, ⟨c_sc • p.2.1, hw⟩), hEq, fun h => h⟩
  have hKmod_bij : ∀ p : StandardHandle, Bijective (fderiv ℝ K_mod (handleToEuc4 p)) := fun p => by
    by_cases hp : ‖p.1.1 - u₀.1‖ < ρ_k
    · have hO : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).1 - u₀.1‖ < ρ_k} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      let L_in : Euc4 ≃L[ℝ] Euc4 :=
        euc4ProdCLE.trans (((LinearEquiv.smulOfNeZero ℝ Euc2 ρ_k⁻¹ (inv_ne_zero hρk_pos.ne')).toContinuousLinearEquiv.prodCongr
          (LinearEquiv.smulOfNeZero ℝ Euc2 ε_nv hεnv_pos.ne').toContinuousLinearEquiv).trans euc4ProdCLE.symm)
      let L_out : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.smulOfNeZero ℝ Euc4 ρ_k hρk_pos.ne').toContinuousLinearEquiv
      let T_in : Euc4 → Euc4 := fun y => L_in (y - euc2ProdToEuc4 (u₀.1, 0))
      have hev : K_mod =ᶠ[𝓝 (handleToEuc4 p)] fun y => euc2ProdToEuc4 (u₀.1, 0) + L_out (uniDrv2KinkBase (T_in y)) :=
        Filter.eventually_of_mem (hO.mem_nhds (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)) fun y hy => by
          dsimp only [K_mod]; rw [ite_eq_left hy]; congr 1
          change ρ_k • uniDrv2KinkBase _ = ρ_k • uniDrv2KinkBase (T_in y); congr 2
          dsimp only [T_in, L_in]; apply PiLp.ext; intro j; fin_cases j <;>
            simp [euc4ProdCLE, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2]
      rw [hev.fderiv_eq]
      have hTin_hfd : HasFDerivAt T_in (L_in : Euc4 →L[ℝ] Euc4) (handleToEuc4 p) := by
        have hsub : HasFDerivAt (fun y : Euc4 => y - euc2ProdToEuc4 (u₀.1, 0)) (ContinuousLinearMap.id ℝ Euc4) (handleToEuc4 p) :=
          (hasFDerivAt_id _).sub_const _
        simpa [ContinuousLinearMap.comp_id] using L_in.hasFDerivAt.comp (handleToEuc4 p) hsub
      have hcomp := (hasFDerivAt_const (euc2ProdToEuc4 (u₀.1, 0)) (handleToEuc4 p)).add
        ((L_out.hasFDerivAt.comp _ ((contDiff_uniDrv2KinkBase.differentiable (by simp) _).hasFDerivAt)).comp
          (handleToEuc4 p) hTin_hfd)
      have hfd := hcomp.fderiv
      simp only [zero_add] at hfd
      have hTin_eq : T_in (handleToEuc4 p) = euc2ProdToEuc4 (ρ_k⁻¹ • (p.1.1 - u₀.1), ε_nv • p.2.1) := by
        dsimp only [T_in, L_in, handleToEuc4]; apply PiLp.ext; intro j; fin_cases j <;>
          simp [euc4ProdCLE, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2]
      have hu' : ρ_k⁻¹ • (p.1.1 - u₀.1) ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
          ← div_eq_inv_mul, div_le_one hρk_pos]; exact hp.le
      have hw' : ε_nv • p.2.1 ∈ closedBall (0 : Euc2) ε_nv := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεnv_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      have hfd_eq : fderiv ℝ (fun y => euc2ProdToEuc4 (u₀.1, 0) + L_out (uniDrv2KinkBase (T_in y))) (handleToEuc4 p) =
          ((L_out : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ uniDrv2KinkBase (T_in (handleToEuc4 p)))).comp (L_in : Euc4 →L[ℝ] Euc4) := hfd
      rw [hfd_eq, hTin_eq]
      exact (L_out.bijective.comp (h2k_bij _ hu' _ hw')).comp L_in.bijective
    · have hO : IsOpen {y : Euc4 | (7 / 8 : ℝ) * ρ_k < ‖(euc4ToEuc2Prod y).1 - u₀.1‖} :=
        isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      let L_sc : Euc4 ≃L[ℝ] Euc4 :=
        euc4ProdCLE.trans (((ContinuousLinearEquiv.refl ℝ Euc2).prodCongr
          (LinearEquiv.smulOfNeZero ℝ Euc2 c_sc hc_pos.ne').toContinuousLinearEquiv).trans euc4ProdCLE.symm)
      have hgt : (7 / 8 : ℝ) * ρ_k < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀.1‖ := by
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [not_lt.mp hp]
      have hev : K_mod =ᶠ[𝓝 (handleToEuc4 p)] (L_sc : Euc4 → Euc4) :=
        Filter.eventually_of_mem (hO.mem_nhds hgt) fun y hy => hKmod_outer y hy.le
      rw [hev.fderiv_eq, L_sc.hasFDerivAt.fderiv]
      exact L_sc.bijective
  -- Build `Δ_a' : SmoothCap4D b_a'` with `extMap := Δ_a.disc.extMap ∘ K_mod`!
  let ext' : Euc4 → M := Δ_a.disc.extMap ∘ K_mod
  have hext'_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext' := Δ_a.disc.contMDiff_extMap.comp hKmod_cd.contMDiff
  have hext'_bij : ∀ p : StandardHandle,
      Bijective (fderiv ℝ (chartAt Euc4 (ext' (handleToEuc4 p)) ∘ ext') (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hqEq, _⟩ := hKmod_handle p
    let c := chartAt Euc4 (ext' (handleToEuc4 p))
    have hc_diff : DifferentiableAt ℝ (c ∘ Δ_a.disc.extMap) (K_mod (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 (ext' (handleToEuc4 p))))).comp
          (K_mod (handleToEuc4 p)) Δ_a.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp := hc_diff.hasFDerivAt.comp (handleToEuc4 p) (hKmod_cd.differentiable (by simp) _).hasFDerivAt
    change Bijective (fderiv ℝ ((c ∘ Δ_a.disc.extMap) ∘ K_mod) (handleToEuc4 p))
    rw [hcomp.fderiv]
    have hΔq : Bijective (fderiv ℝ (c ∘ Δ_a.disc.extMap) (K_mod (handleToEuc4 p))) := by
      have hc_eq : c = chartAt Euc4 (Δ_a.disc.extMap (handleToEuc4 q)) := by
        dsimp only [c, ext', Function.comp_apply]; rw [hqEq]
      rw [hc_eq, hqEq]; exact Δ_a.bij_fderiv q
    exact hΔq.comp (hKmod_bij p)
  let Δ_a'_disc : CInfFramedDisc b_a' :=
    { framing := ⟨fun p => ext' (handleToEuc4 p), hext'_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        have hge : ρ_k ≤ ‖p.1.1.1 - u₀.1‖ := by
          have h1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have htri : ‖p.1.1.1‖ - ‖u₀.1‖ ≤ ‖p.1.1.1 - u₀.1‖ := norm_sub_norm_le _ _
          have hr1 : r_sep ≤ (1 - ‖u₀.1‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        change Δ_a.disc.extMap (K_mod (handleToEuc4 p.1)) = b_a'.map p
        rw [hKmod_outer _ (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        let q : attachingRegion := ⟨shiftNormalHandle 0 c_sc hc_pos hc_le1 p.1, p.2⟩
        have hEq_q : euc2ProdToEuc4 (p.1.1.1, c_sc • p.1.2.1) = handleToEuc4 q.1 := by
          simp [q, shiftNormalHandle, handleToEuc4]
        rw [hEq_q, Δ_a.disc.extMap_eq q.1, Δ_a.disc.agrees_boundary q]; rfl
      disjoint_K := by
        refine Δ_a.disc.disjoint_K.mono_left ?_
        rintro _ ⟨p, rfl⟩; obtain ⟨q, hqEq, _⟩ := hKmod_handle p
        exact ⟨q, (Δ_a.disc.extMap_eq q).symm.trans (congrArg Δ_a.disc.extMap hqEq.symm)⟩
      locally_injective := fun p => by
        obtain ⟨r, hr, hinj⟩ := locally_injective_of_bijective_fderiv_4D hext'_sm.contMDiffAt (hext'_bij p)
        refine ⟨(fun q : StandardHandle => handleToEuc4 q) ⁻¹' Metric.ball (handleToEuc4 p) r,
          (isOpen_ball.preimage isEmbedding_handleToEuc4.continuous).mem_nhds (Metric.mem_ball_self hr), ?_⟩
        intro q₁ hq₁ q₂ hq₂ hEq
        exact isEmbedding_handleToEuc4.injective (hinj hq₁ hq₂ hEq)
      extMap := ext'
      contMDiff_extMap := hext'_sm
      extMap_eq := fun _ => rfl }
  have hΔ'_rng_sub : range Δ_a'_disc.framing ⊆ range Δ_a.disc.framing := by
    rintro _ ⟨p, rfl⟩; obtain ⟨q, hqEq, _⟩ := hKmod_handle p
    exact ⟨q, (Δ_a.disc.extMap_eq q).symm.trans (congrArg Δ_a.disc.extMap hqEq.symm)⟩
  have hΔ'_open_sub : Δ_a'_disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      Δ_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨q, hqEq, hqo⟩ := hKmod_handle p
    exact ⟨q, hqo hp, (Δ_a.disc.extMap_eq q).symm.trans (congrArg Δ_a.disc.extMap hqEq.symm)⟩
  have hba'_sub : range b_a'.map ⊆ range b_a.map := by
    rintro _ ⟨p, rfl⟩; exact mem_range_self _
  let Δ_a' : SmoothCap4D b_a' := ⟨Δ_a'_disc, hext'_bij, Δ_a.open_disj_bdy.mono hΔ'_open_sub hba'_sub⟩
  -- Core properties of `Δ_a'`!
  have hΔ'_out_core : ∀ u : ClosedD2, ρ_k ≤ ‖u.1 - u₀.1‖ → Δ_a'.disc.core u = Δ_a.disc.core u := fun u hu => by
    change Δ_a.disc.extMap (K_mod (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = Δ_a.disc.core u
    rw [hKmod_outer _ (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith),
      handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact Δ_a.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hΔ'_out_ev : ∀ u : Euc2, (7 / 8 : ℝ) * ρ_k < ‖u - u₀.1‖ →
      discCoreMap4D Δ_a'.disc =ᶠ[𝓝 u] discCoreMap4D Δ_a.disc := fun u hu => by
    have hO : IsOpen {v : Euc2 | (7 / 8 : ℝ) * ρ_k < ‖v - u₀.1‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [hO.mem_nhds hu] with v hv
    change Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 (v, 0))) = Δ_a.disc.extMap (euc2ProdToEuc4 (v, 0))
    rw [hKmod_outer _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv.le),
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hΔ'_in_Ogood : ∀ u : ClosedD2, ‖u.1 - u₀.1‖ < ρ_k →
      Δ_a'.disc.core u ∉ Z_avoid ∧ Δ_a'.disc.core u ∉ Δ_a.disc.core '' C_out := fun u hu => by
    have hd := hKmod_inner_dist (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
    have hmem := hr_good_sub (Metric.mem_ball.mpr (lt_of_le_of_lt hd (by linarith)))
    exact ⟨fun h => hmem (Or.inl h), fun h => hmem (Or.inr h)⟩
  -- Exact self-DP classification of `Δ_a'`: ONLY the 2 kinks `(a_k i, b_k i)` (`i : Fin 2`) inside `ball u₀ ((1/2) * ρ_k)`!
  let c_euc : Euc2 → Euc4 := fun v =>
    complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore uniDrv2KinkSign (complexToEuc2CLE_A8.symm v))
  have hceuc_cd : ContDiff ℝ ∞ c_euc :=
    complexTwoToEuc4CLE_A8.contDiff.comp ((OAIBridge.contDiff_multiKinkCore uniDrv2KinkSign).comp complexToEuc2CLE_A8.symm.contDiff)
  have hKmod_core_in : ∀ v : Euc2, ‖v - u₀.1‖ < ρ_k →
      K_mod (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (u₀.1, 0) + ρ_k • c_euc (ρ_k⁻¹ • (v - u₀.1)) := fun v hv => by
    dsimp only [K_mod]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left hv, smul_zero]
    congr 2; dsimp only [uniDrv2KinkBase, c_euc]
    rw [complexTwoToEuc4CLE_A8_symm_prod, map_zero, OAIBridge.multiKinkFramed_zero]
  have hKmod_core_ball_inj : ∀ u : ClosedD2, ‖u.1 - u₀.1‖ < r_sep →
      K_mod (euc2ProdToEuc4 (u.1, 0)) ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) r_inj := fun u hu => by
    by_cases hlt : ‖u.1 - u₀.1‖ < ρ_k
    · have hd := hKmod_inner_dist (u, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
      have h1 : r_sep ≤ r_inj / 4 := min_le_left _ _
      exact Metric.mem_ball.mpr (by
        change dist (K_mod (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) (euc2ProdToEuc4 (u₀.1, 0)) < r_inj
        linarith)
    · rw [hKmod_outer _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [not_lt.mp hlt]),
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u.1, (0 : Euc2)) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (u.1 - u₀.1, 0) := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))‖ ^ 2 = ‖u.1 - u₀.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
      have hn : ‖euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))‖ = ‖u.1 - u₀.1‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))), norm_nonneg (u.1 - u₀.1)]
      have h1 : r_sep ≤ r_inj / 4 := min_le_left _ _
      rw [hn]; linarith
  let a_k : Fin 2 → ClosedD2 := fun i =>
    ⟨u₀.1 + ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true), by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true)‖ < 1 / 2 := by
        rw [complexToEuc2CLE_A8_norm]
        exact mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
      have htri := norm_add_le u₀.1 (ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true))
      rw [norm_smul, Real.norm_of_nonneg hρk_pos.le] at htri
      nlinarith⟩
  let b_k : Fin 2 → ClosedD2 := fun i =>
    ⟨u₀.1 + ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false), by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false)‖ < 1 / 2 := by
        rw [complexToEuc2CLE_A8_norm]
        exact mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
      have htri := norm_add_le u₀.1 (ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false))
      rw [norm_smul, Real.norm_of_nonneg hρk_pos.le] at htri
      nlinarith⟩
  have hak_half : ∀ i : Fin 2, ‖(a_k i).1 - u₀.1‖ < (1 / 2 : ℝ) * ρ_k := fun i => by
    change ‖u₀.1 + ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true) - u₀.1‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρk_pos.le, complexToEuc2CLE_A8_norm]
    have h1 := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
    nlinarith
  have hbk_half : ∀ i : Fin 2, ‖(b_k i).1 - u₀.1‖ < (1 / 2 : ℝ) * ρ_k := fun i => by
    change ‖u₀.1 + ρ_k • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false) - u₀.1‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρk_pos.le, complexToEuc2CLE_A8_norm]
    have h1 := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
    nlinarith
  have hdp_iff : ∀ u v : ClosedD2, u ≠ v →
      (Δ_a'.disc.core u = Δ_a'.disc.core v ↔
        ∃ i : Fin 2, (u = a_k i ∧ v = b_k i) ∨ (u = b_k i ∧ v = a_k i)) := by
    intro u v huv
    constructor
    · intro hEq
      have hu_lt : ‖u.1 - u₀.1‖ < r_sep := by
        by_contra hge; push Not at hge
        have hu_out : Δ_a'.disc.core u = Δ_a.disc.core u := hΔ'_out_core u (by linarith)
        by_cases hv : ‖v.1 - u₀.1‖ < ρ_k
        · exact (hΔ'_in_Ogood v hv).2 ⟨u, hge, hu_out.symm.trans hEq⟩
        · exact huv (hΔ_inj (hu_out.symm.trans (hEq.trans (hΔ'_out_core v (not_lt.mp hv)))))
      have hv_lt : ‖v.1 - u₀.1‖ < r_sep := by
        by_contra hge; push Not at hge
        have hv_out : Δ_a'.disc.core v = Δ_a.disc.core v := hΔ'_out_core v (by linarith)
        by_cases hu : ‖u.1 - u₀.1‖ < ρ_k
        · exact (hΔ'_in_Ogood u hu).2 ⟨v, hge, hv_out.symm.trans hEq.symm⟩
        · exact huv (hΔ_inj ((hΔ'_out_core u (not_lt.mp hu)).symm.trans (hEq.trans hv_out)))
      have hK_eq : K_mod (euc2ProdToEuc4 (u.1, 0)) = K_mod (euc2ProdToEuc4 (v.1, 0)) :=
        hΔ_inj_ball (hKmod_core_ball_inj u hu_lt) (hKmod_core_ball_inj v hv_lt) hEq
      -- Both `u` and `v` MUST satisfy `‖· - u₀‖ < ρ_k` (outside, `K_mod (x, 0) = (x, 0)` and inside `c_euc` equals plane on `≥ 1/2`!)
      have hK_plane : ∀ x : ClosedD2, (1 / 2 : ℝ) * ρ_k ≤ ‖x.1 - u₀.1‖ →
          K_mod (euc2ProdToEuc4 (x.1, 0)) = euc2ProdToEuc4 (x.1, 0) := fun x hx => by
        by_cases hlt : ‖x.1 - u₀.1‖ < ρ_k
        · rw [hKmod_core_in x.1 hlt]; dsimp only [c_euc]
          have hhalf : (1 / 2 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (x.1 - u₀.1))‖ := by
            rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
              ← div_eq_inv_mul, le_div_iff₀ hρk_pos]; exact hx
          rw [OAIBridge.multiKinkCore_eq_plane_of_half uniDrv2KinkSign hhalf, complexTwoToEuc4CLE_A8_apply,
            complexToEuc2CLE_A8.apply_symm_apply, map_zero]
          apply PiLp.ext; intro j; fin_cases j <;>
            simp [euc2ProdToEuc4, mkEuc4, mul_inv_cancel_left₀ hρk_pos.ne']
        · rw [hKmod_outer _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [not_lt.mp hlt]),
            euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
      have hu_in : ‖u.1 - u₀.1‖ < ρ_k := by
        by_contra hge
        have hu_pl := hK_plane u (by linarith [not_lt.mp hge])
        by_cases hv_in : ‖v.1 - u₀.1‖ < (1 / 2 : ℝ) * ρ_k
        · -- `v` is in `< 1/2 * ρ_k`, wait: `K_mod v` has first coord inside `B(u₀, ρ_k)`? No, check `multiKinkCore` directly!
          have hv_in2 : ‖v.1 - u₀.1‖ < ρ_k := by linarith
          rw [hu_pl, hKmod_core_in v.1 hv_in2] at hK_eq
          have hce : c_euc (ρ_k⁻¹ • (v.1 - u₀.1)) = euc2ProdToEuc4 (ρ_k⁻¹ • (u.1 - u₀.1), 0) := by
            apply smul_right_injective Euc4 hρk_pos.ne'
            calc ρ_k • c_euc (ρ_k⁻¹ • (v.1 - u₀.1))
                = euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (u₀.1, 0) := eq_sub_of_add_eq' hK_eq.symm
              _ = ρ_k • euc2ProdToEuc4 (ρ_k⁻¹ • (u.1 - u₀.1), 0) := by
                    apply PiLp.ext; intro j; fin_cases j <;>
                      simp [euc2ProdToEuc4, mkEuc4, mul_inv_cancel_left₀ hρk_pos.ne']
          have h12 : (1 / 2 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1))‖ := by
            rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
              ← div_eq_inv_mul, le_div_iff₀ hρk_pos]; linarith [not_lt.mp hge]
          have hmc_eq : OAIBridge.multiKinkCore uniDrv2KinkSign (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1))) =
              OAIBridge.multiKinkCore uniDrv2KinkSign (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1))) := by
            rw [OAIBridge.multiKinkCore_eq_plane_of_half uniDrv2KinkSign h12]
            apply complexTwoToEuc4CLE_A8.injective
            change c_euc (ρ_k⁻¹ • (v.1 - u₀.1)) =
              complexTwoToEuc4CLE_A8 (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1)), 0)
            rw [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero]
            exact hce
          have hne_c : complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1)) ≠
              complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1)) := fun h =>
            huv (Subtype.ext (sub_left_inj.mp (smul_right_injective Euc2 (inv_ne_zero hρk_pos.ne')
              (complexToEuc2CLE_A8.symm.injective h))).symm)
          rcases (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign hne_c).mp hmc_eq with ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · have hb := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
              (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
            rw [← h2] at hb; linarith
          · have ha := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
              (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
            rw [← h2] at ha; linarith
        · have hv_pl := hK_plane v (not_lt.mp hv_in)
          rw [hu_pl, hv_pl] at hK_eq
          have h1 := congrArg (fun x => (euc4ToEuc2Prod x).1) hK_eq
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
          exact huv (Subtype.ext h1)
      have hv_in : ‖v.1 - u₀.1‖ < ρ_k := by
        by_contra hge
        have hv_pl := hK_plane v (by linarith [not_lt.mp hge])
        rw [hKmod_core_in u.1 hu_in, hv_pl] at hK_eq
        have hce : c_euc (ρ_k⁻¹ • (u.1 - u₀.1)) = euc2ProdToEuc4 (ρ_k⁻¹ • (v.1 - u₀.1), 0) := by
          apply smul_right_injective Euc4 hρk_pos.ne'
          calc ρ_k • c_euc (ρ_k⁻¹ • (u.1 - u₀.1))
              = euc2ProdToEuc4 (v.1, 0) - euc2ProdToEuc4 (u₀.1, 0) := eq_sub_of_add_eq' hK_eq
            _ = ρ_k • euc2ProdToEuc4 (ρ_k⁻¹ • (v.1 - u₀.1), 0) := by
                  apply PiLp.ext; intro j; fin_cases j <;>
                    simp [euc2ProdToEuc4, mkEuc4, mul_inv_cancel_left₀ hρk_pos.ne']
        have h12 : (1 / 2 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1))‖ := by
          rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρk_pos.le),
            ← div_eq_inv_mul, le_div_iff₀ hρk_pos]; linarith [not_lt.mp hge]
        have hmc_eq : OAIBridge.multiKinkCore uniDrv2KinkSign (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1))) =
            OAIBridge.multiKinkCore uniDrv2KinkSign (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1))) := by
          rw [OAIBridge.multiKinkCore_eq_plane_of_half uniDrv2KinkSign h12]
          apply complexTwoToEuc4CLE_A8.injective
          change c_euc (ρ_k⁻¹ • (u.1 - u₀.1)) =
            complexTwoToEuc4CLE_A8 (complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1)), 0)
          rw [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero]
          exact hce
        have hne_c : complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1)) ≠
            complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1)) := fun h =>
          huv (Subtype.ext (sub_left_inj.mp (smul_right_injective Euc2 (inv_ne_zero hρk_pos.ne')
            (complexToEuc2CLE_A8.symm.injective h))))
        rcases (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign hne_c).mp hmc_eq with ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · have hb := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
            (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
          rw [← h2] at hb; linarith
        · have ha := mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
            (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
          rw [← h2] at ha; linarith
      rw [hKmod_core_in u.1 hu_in, hKmod_core_in v.1 hv_in] at hK_eq
      have hce_eq : c_euc (ρ_k⁻¹ • (u.1 - u₀.1)) = c_euc (ρ_k⁻¹ • (v.1 - u₀.1)) :=
        smul_right_injective Euc4 hρk_pos.ne' (add_left_cancel hK_eq)
      have hne_c : complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (u.1 - u₀.1)) ≠
          complexToEuc2CLE_A8.symm (ρ_k⁻¹ • (v.1 - u₀.1)) := fun h =>
        huv (Subtype.ext (sub_left_inj.mp (smul_right_injective Euc2 (inv_ne_zero hρk_pos.ne')
          (complexToEuc2CLE_A8.symm.injective h))))
      rcases (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign hne_c).mp (complexTwoToEuc4CLE_A8.injective hce_eq) with
          ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨i, Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
        · have h1' := congrArg (fun z => u₀.1 + ρ_k • complexToEuc2CLE_A8 z) h1
          rw [complexToEuc2CLE_A8.apply_symm_apply, smul_inv_smul₀ hρk_pos.ne', add_sub_cancel] at h1'; exact h1'
        · have h2' := congrArg (fun z => u₀.1 + ρ_k • complexToEuc2CLE_A8 z) h2
          rw [complexToEuc2CLE_A8.apply_symm_apply, smul_inv_smul₀ hρk_pos.ne', add_sub_cancel] at h2'; exact h2'
      · refine ⟨i, Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
        · have h1' := congrArg (fun z => u₀.1 + ρ_k • complexToEuc2CLE_A8 z) h1
          rw [complexToEuc2CLE_A8.apply_symm_apply, smul_inv_smul₀ hρk_pos.ne', add_sub_cancel] at h1'; exact h1'
        · have h2' := congrArg (fun z => u₀.1 + ρ_k • complexToEuc2CLE_A8 z) h2
          rw [complexToEuc2CLE_A8.apply_symm_apply, smul_inv_smul₀ hρk_pos.ne', add_sub_cancel] at h2'; exact h2'
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · change Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 ((a_k i).1, 0))) =
            Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 ((b_k i).1, 0)))
        rw [hKmod_core_in _ (by linarith [hak_half i]), hKmod_core_in _ (by linarith [hbk_half i])]
        congr 3; dsimp only [c_euc]; congr 1
        simp only [a_k, b_k, add_sub_cancel_left, inv_smul_smul₀ hρk_pos.ne', complexToEuc2CLE_A8.symm_apply_apply]
        exact (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign (OAIBridge.multiKinkDP_ne i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · change Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 ((b_k i).1, 0))) =
            Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 ((a_k i).1, 0)))
        rw [hKmod_core_in _ (by linarith [hbk_half i]), hKmod_core_in _ (by linarith [hak_half i])]
        congr 3; dsimp only [c_euc]; congr 1
        simp only [a_k, b_k, add_sub_cancel_left, inv_smul_smul₀ hρk_pos.ne', complexToEuc2CLE_A8.symm_apply_apply]
        exact (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign (OAIBridge.multiKinkDP_ne i).symm).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  have hak_inj : Injective a_k := fun i j hij => by
    by_contra hne
    have hEq : OAIBridge.multiKinkDP 2 i true = OAIBridge.multiKinkDP 2 j true :=
      complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρk_pos.ne' (add_left_cancel (congrArg Subtype.val hij)))
    exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
      (hEq ▸ ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j true))
  have hbk_inj : Injective b_k := fun i j hij => by
    by_contra hne
    have hEq : OAIBridge.multiKinkDP 2 i false = OAIBridge.multiKinkDP 2 j false :=
      complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρk_pos.ne' (add_left_cancel (congrArg Subtype.val hij)))
    exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false))
      (hEq ▸ ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j false))
  have hab_ne : ∀ i j : Fin 2, a_k i ≠ b_k j := fun i j hij => by
    have hEq : OAIBridge.multiKinkDP 2 i true = OAIBridge.multiKinkDP 2 j false :=
      complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρk_pos.ne' (add_left_cancel (congrArg Subtype.val hij)))
    by_cases h : i = j
    · subst h; exact OAIBridge.multiKinkDP_ne i hEq
    · exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single h)
        (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
        (hEq ▸ ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j false))
  -- Exact sign of each kink `(a_k i, b_k i)`: `s₀ * (if uniDrv2KinkSign i then 1 else -1)`!
  let s₀ : ℤ := orient.chartSign e₀ p₀ *
    (if 0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap then 1 else -1)
  have hs₀_pm : s₀ = 1 ∨ s₀ = -1 := by
    rcases orient.chartSign_eq_pm_one e₀ he₀ p₀ (mem_chart_source Euc4 p₀) with h1 | h1 <;>
      dsimp only [s₀] <;> rw [h1] <;> split_ifs <;> simp
  have hSign_kink : ∀ i : Fin 2,
      manifoldTransverseSign4D orient (discCoreMap4D Δ_a'.disc) (discCoreMap4D Δ_a'.disc) (a_k i).1 (b_k i).1 =
        s₀ * (if uniDrv2KinkSign i then (1 : ℤ) else -1) := fun i => by
    let p_a := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true)
    let p_b := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false)
    let q_dp : Euc4 := euc2ProdToEuc4 (u₀.1, 0) + ρ_k • c_euc p_a
    have hq_in_or : q_dp ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) r_or := by
      have h1 : r_sep ≤ r_or / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hd := hKmod_inner_dist (a_k i, ⟨0, mem_closedBall_self zero_le_one⟩) (by linarith [hak_half i])
      have hqEq : K_mod (handleToEuc4 (a_k i, ⟨0, mem_closedBall_self zero_le_one⟩)) = q_dp := by
        change K_mod (euc2ProdToEuc4 ((a_k i).1, 0)) = q_dp
        rw [hKmod_core_in _ (by linarith [hak_half i])]
        simp [q_dp, a_k, p_a, inv_smul_smul₀ hρk_pos.ne']
      rw [← hqEq]; exact Metric.mem_ball.mpr (by linarith)
    have hor_q := hr_or_ball (Metric.mem_ball.mp hq_in_or)
    have hcm_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D Δ_a'.disc) :=
      hext'_sm.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hab_eq : discCoreMap4D Δ_a'.disc (a_k i).1 = discCoreMap4D Δ_a'.disc (b_k i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
      exact (hdp_iff (a_k i) (b_k i) (hab_ne i i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have ha_val : discCoreMap4D Δ_a'.disc (a_k i).1 = Δ_a.disc.extMap q_dp := by
      change Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 ((a_k i).1, 0))) = _
      rw [hKmod_core_in _ (by linarith [hak_half i])]
      simp [q_dp, a_k, p_a, inv_smul_smul₀ hρk_pos.ne']
    rw [manifoldTransverseSign4D_eq_of_chart orient hcm_sm.contMDiffAt hcm_sm.contMDiffAt hab_eq he₀ (ha_val ▸ hor_q.1),
      ha_val]
    let ψ_loc : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (u₀.1, 0) + ρ_k • c_euc (ρ_k⁻¹ • (x - u₀.1))
    have hev_loc : ∀ x : Euc2, ‖x - u₀.1‖ < ρ_k → discCoreMap4D Δ_a'.disc =ᶠ[𝓝 x] (Δ_a.disc.extMap ∘ ψ_loc) := fun x hx =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))) fun y hy => by
        change Δ_a.disc.extMap (K_mod (euc2ProdToEuc4 (y, 0))) = Δ_a.disc.extMap (ψ_loc y)
        rw [hKmod_core_in y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
    have hψ_fd : ∀ x : Euc2, fderiv ℝ ψ_loc x = fderiv ℝ c_euc (ρ_k⁻¹ • (x - u₀.1)) := fun x => by
      have h1 : HasFDerivAt (fun y : Euc2 => ρ_k⁻¹ • (y - u₀.1)) (ρ_k⁻¹ • ContinuousLinearMap.id ℝ Euc2) x :=
        ((hasFDerivAt_id x).sub_const u₀.1).const_smul ρ_k⁻¹
      have h2 := ((hceuc_cd.differentiable (by simp) _).hasFDerivAt.comp x h1).const_smul ρ_k
      have h3 := (hasFDerivAt_const (euc2ProdToEuc4 (u₀.1, 0)) x).add h2
      change fderiv ℝ ((fun _ => euc2ProdToEuc4 (u₀.1, 0)) + ρ_k • c_euc ∘ fun y => ρ_k⁻¹ • (y - u₀.1)) x = _
      rw [h3.fderiv]; apply ContinuousLinearMap.ext; intro w
      simp [smul_smul, mul_inv_cancel₀ hρk_pos.ne']
    have he₀Δ_cd : ContDiffAt ℝ ∞ (e₀ ∘ Δ_a.disc.extMap) q_dp :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt (e₀.open_source.mem_nhds hor_q.1)).comp _
          Δ_a.disc.contMDiff_extMap.contMDiffAt)
    have hψ_a : ψ_loc (a_k i).1 = q_dp := by simp [ψ_loc, a_k, q_dp, p_a, inv_smul_smul₀ hρk_pos.ne']
    have hψ_b : ψ_loc (b_k i).1 = q_dp := by
      have hdp_eq : OAIBridge.multiKinkCore uniDrv2KinkSign (OAIBridge.multiKinkDP 2 i false) =
          OAIBridge.multiKinkCore uniDrv2KinkSign (OAIBridge.multiKinkDP 2 i true) :=
        (OAIBridge.multiKinkCore_eq_iff uniDrv2KinkSign (OAIBridge.multiKinkDP_ne i).symm).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      simp only [ψ_loc, b_k, add_sub_cancel_left, inv_smul_smul₀ hρk_pos.ne', q_dp, c_euc, p_a,
        complexToEuc2CLE_A8.symm_apply_apply, hdp_eq]
    have hψ_diff : ∀ x : Euc2, DifferentiableAt ℝ ψ_loc x := fun x =>
      (contDiff_const.add ((contDiff_const (c := ρ_k)).smul
        (hceuc_cd.comp ((contDiff_const (c := ρ_k⁻¹)).smul (contDiff_id.sub contDiff_const))))).differentiable (by simp) x
    have hfd_a : fderiv ℝ (e₀ ∘ discCoreMap4D Δ_a'.disc) (a_k i).1 =
        (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp).comp (fderiv ℝ c_euc p_a) := by
      rw [((hev_loc (a_k i).1 (by linarith [hak_half i])).fun_comp e₀).fderiv_eq]
      have hcomp := (hψ_a.symm ▸ he₀Δ_cd.differentiableAt (by simp)).hasFDerivAt.comp (a_k i).1 (hψ_diff _).hasFDerivAt
      change fderiv ℝ ((e₀ ∘ Δ_a.disc.extMap) ∘ ψ_loc) (a_k i).1 = _
      rw [hcomp.fderiv, hψ_a, hψ_fd]; simp [a_k, p_a, inv_smul_smul₀ hρk_pos.ne']
    have hfd_b : fderiv ℝ (e₀ ∘ discCoreMap4D Δ_a'.disc) (b_k i).1 =
        (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp).comp (fderiv ℝ c_euc p_b) := by
      rw [((hev_loc (b_k i).1 (by linarith [hbk_half i])).fun_comp e₀).fderiv_eq]
      have hcomp := (hψ_b.symm ▸ he₀Δ_cd.differentiableAt (by simp)).hasFDerivAt.comp (b_k i).1 (hψ_diff _).hasFDerivAt
      change fderiv ℝ ((e₀ ∘ Δ_a.disc.extMap) ∘ ψ_loc) (b_k i).1 = _
      rw [hcomp.fderiv, hψ_b, hψ_fd]; simp [b_k, p_b, inv_smul_smul₀ hρk_pos.ne']
    have hT_fac : (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e₀ ∘ discCoreMap4D Δ_a'.disc) (e₀ ∘ discCoreMap4D Δ_a'.disc) (a_k i).1 (b_k i).1).toLinearMap =
        (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp).toLinearMap.comp
          (transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc p_a p_b).toLinearMap := by
      apply LinearMap.ext; intro z
      change fderiv ℝ (e₀ ∘ discCoreMap4D Δ_a'.disc) (a_k i).1 (projLeft _ z) +
          fderiv ℝ (e₀ ∘ discCoreMap4D Δ_a'.disc) (b_k i).1 (projRight _ z) =
        fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp
          (fderiv ℝ c_euc p_a (projLeft _ z) + fderiv ℝ c_euc p_b (projRight _ z))
      rw [hfd_a, hfd_b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
    have hdet_tot : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e₀ ∘ discCoreMap4D Δ_a'.disc) (e₀ ∘ discCoreMap4D Δ_a'.disc) (a_k i).1 (b_k i).1).toLinearMap =
        LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp).toLinearMap * (if uniDrv2KinkSign i then (1 : ℝ) else -1) := by
      rw [hT_fac, LinearMap.det_comp, det_transverseDiffMap_multiKinkCore_euc uniDrv2KinkSign i]
    unfold transverseSign
    rw [hdet_tot, hor_q.2.1]
    set dq := LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) q_dp).toLinearMap
    have hdq_ne : dq ≠ 0 := hor_q.2.2.1
    have hdq_iff := hor_q.2.2.2
    dsimp only [s₀]
    rw [mul_assoc]; congr 1
    rcases lt_or_gt_of_ne hdq_ne with hneg | hpos <;> cases hσ : uniDrv2KinkSign i
    · have h0 : ¬ 0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap :=
        fun h => lt_asymm hneg (hdq_iff.mpr h)
      simp [h0, show (0 : ℝ) < dq * (-1) by linarith]
    · have h0 : ¬ 0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap :=
        fun h => lt_asymm hneg (hdq_iff.mpr h)
      simp [h0, not_lt.mpr (show dq * 1 ≤ 0 by linarith), show dq * 1 < 0 by linarith]
    · have h0 : 0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap :=
        hdq_iff.mp hpos
      simp [h0, not_lt.mpr (show dq * (-1) ≤ 0 by linarith), show dq * (-1) < 0 by linarith]
    · have h0 : 0 < LinearMap.det (fderiv ℝ (e₀ ∘ Δ_a.disc.extMap) (euc2ProdToEuc4 (u₀.1, 0))).toLinearMap :=
        hdq_iff.mp hpos
      simp [h0, show (0 : ℝ) < dq * 1 by linarith]
  have hΔ'_tr : ∀ u v : ClosedD2, u ≠ v → Δ_a'.disc.core u = Δ_a'.disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D Δ_a'.disc) (discCoreMap4D Δ_a'.disc) u.1 v.1 ≠ 0 := fun u v huv hEq => by
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff u v huv).mp hEq
    · rw [hSign_kink i]; rcases hs₀_pm with hs | hs <;> cases uniDrv2KinkSign i <;> simp [hs]
    · rw [← manifoldTransverseSign4D_swap orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm),
        hSign_kink i]
      rcases hs₀_pm with hs | hs <;> cases uniDrv2KinkSign i <;> simp [hs]
  have hΔ'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a'.disc.core p.1 = Δ_a'.disc.core p.2}.Finite := by
    let S_dp : Set (ClosedD2 × ClosedD2) :=
      (⋃ i : Fin 2, {(a_k i, b_k i), (b_k i, a_k i)})
    refine (Set.finite_iUnion fun _ => (Set.finite_singleton _).union (Set.finite_singleton _)).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hEq⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff u v huv).mp hEq
    · exact mem_iUnion.mpr ⟨i, Or.inl rfl⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr rfl⟩
  have hΔ'_nt : ∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
      Δ_a'.disc.core u = Δ_a'.disc.core v → Δ_a'.disc.core u ≠ Δ_a'.disc.core w := by
    intro u v w huv huw hvw h12 h13
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff u v huv).mp h12 <;>
      obtain ⟨j, ⟨huj, hwj⟩ | ⟨huj, hwj⟩⟩ := (hdp_iff _ w huw).mp h13
    · exact hvw (by rw [hak_inj huj, hwj])
    · exact hab_ne i j huj
    · exact hab_ne j i huj.symm
    · exact hvw (by rw [hbk_inj huj, hwj])
  have hΔ'_bal : discSelfInterSignSum orient Δ_a'.disc = 0 := by
    dsimp only [discSelfInterSignSum]
    have hdp_euc : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        (discCoreMap4D Δ_a'.disc u = discCoreMap4D Δ_a'.disc v ↔
          ∃ i : Fin 2, (u = (a_k i).1 ∧ v = (b_k i).1) ∨ (u = (b_k i).1 ∧ v = (a_k i).1)) := fun u hu v hv huv => by
      have h := hdp_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at h
      exact h.trans ⟨by rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩; exact ⟨i, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩; exact ⟨i, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩,
        by rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩; exact ⟨i, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩; exact ⟨i, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩⟩
    rw [selfInterSignSum4D_eq_sum orient (fun i => (a_k i).2) (fun i => (b_k i).2)
      (fun i j h => hak_inj (Subtype.ext h)) (fun i j h => hbk_inj (Subtype.ext h))
      (fun i j h => hab_ne i j (Subtype.ext h))
      (fun i => (hdp_euc _ (a_k i).2 _ (b_k i).2 (fun h => hab_ne i i (Subtype.ext h))).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
      hdp_euc]
    change ∑ i : Fin 2, manifoldTransverseSign4D orient (discCoreMap4D Δ_a'.disc) (discCoreMap4D Δ_a'.disc) (a_k i).1 (b_k i).1 = 0
    simp [Fin.sum_univ_two, hSign_kink, uniDrv2KinkSign]
  have hMa'_inj : Injective M_a'.disc.framing := fun p q hEq => by
    rw [M_a.shiftNormal_framing, M_a.shiftNormal_framing] at hEq
    exact shiftNormalHandle_inj 0 c_sc hc_pos hc_le1 (hMa_inj hEq)
  have hMa'_col_sub : M_a'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
      M_a.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨shiftNormalHandle 0 c_sc hc_pos hc_le1 p, hp, (M_a.shiftNormal_framing 0 c_sc hc_pos hc_le1 p).symm⟩
  exact ⟨b_a', M_a', Δ_a', hba'_sub, M_a.shiftNormal_range_sub 0 c_sc hc_pos hc_le1,
    M_a.shiftNormal_open_sub 0 c_sc hc_pos hc_le1, hMa'_col_sub, hMa'_inj,
    fun u => by rw [M_a.shiftNormal_core]; exact M_a.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
    fun u => by rw [M_a.shiftNormal_discCoreMap4D]; rfl,
    hΔ'_rng_sub, hΔ_open_disj_M.mono hΔ'_open_sub (M_a.shiftNormal_open_sub 0 c_sc hc_pos hc_le1),
    hΔ'_tr, hΔ'_fin, hΔ'_nt, hΔ'_bal,
    ⟨a_k 0, b_k 0, hab_ne 0 0, (hdp_iff (a_k 0) (b_k 0) (hab_ne 0 0)).mpr ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩,
    fun u huZ => by
      have hge : ρ_k ≤ ‖u.1 - u₀.1‖ := by
        by_contra hlt
        push Not at hlt
        rcases huZ with h1 | h2
        · have hd : dist (euc2ProdToEuc4 (u.1, 0)) (euc2ProdToEuc4 (u₀.1, 0)) < r_good := by
            rw [dist_eq_norm]
            have hsub : euc2ProdToEuc4 (u.1, (0 : Euc2)) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (u.1 - u₀.1, 0) := by
              apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
            rw [hsub]
            have hsq : ‖euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))‖ ^ 2 = ‖u.1 - u₀.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
            have hn : ‖euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))‖ = ‖u.1 - u₀.1‖ := by
              nlinarith [norm_nonneg (euc2ProdToEuc4 (u.1 - u₀.1, (0 : Euc2))), norm_nonneg (u.1 - u₀.1)]
            rw [hn]; nlinarith [hρk_M_good, hMk_ge1]
          have hmem := hr_good_sub (Metric.mem_ball.mpr hd)
          change Δ_a.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ _ at hmem
          rw [Δ_a.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)] at hmem
          exact hmem (Or.inl h1)
        · exact (hΔ'_in_Ogood u hlt).1 h2
      exact ⟨hΔ'_out_core u hge, hΔ'_out_ev u.1 (by linarith)⟩⟩

/-! ### Exact Orientation Sign Lemmas for `ψ_M` and `ψ_cz` -/

/-- Exact orientation sign factor **`-(if flip_b then -1 else 1)`** for the punctured-meridian
coordinate map `ψ_M q := flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))`! -/
lemma p1bStep3_uniDrv_psiMerid_sign
    (orient : SmoothOrientation4D M) (flip_b : Bool) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (y_D : Euc2)
    {α β : Euc2 → M} (hβ_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β)
    {u x : Euc2} (hx_ne : x ≠ y_D)
    (hEq : α u = β (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))))) :
    manifoldTransverseSign4D orient α
      (fun q => β (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))))) u x =
      (-(if flip_b then (-1 : ℤ) else 1)) *
        manifoldTransverseSign4D orient α β u (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D)))) := by
  let ψ : Euc2 → Euc2 := fun q => flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))
  have hsub_ne : x - y_D ≠ 0 := sub_ne_zero.mpr hx_ne
  have hsc_ne : (ρ₀ / 2)⁻¹ • (x - y_D) ≠ 0 := smul_ne_zero (inv_ne_zero (half_pos hρ₀).ne') hsub_ne
  let L1 : Euc2 →L[ℝ] Euc2 := (ρ₀ / 2)⁻¹ • ContinuousLinearMap.id ℝ Euc2
  let L2 : Euc2 →L[ℝ] Euc2 := ρ₀ • ContinuousLinearMap.id ℝ Euc2
  have h1 : HasFDerivAt (fun q : Euc2 => (ρ₀ / 2)⁻¹ • (q - y_D)) L1 x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y_D).const_smul (ρ₀ / 2)⁻¹
  have hci : DifferentiableAt ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D)) :=
    (contDiffOn_circleInv2D.contDiffAt (isOpen_ne.mem_nhds hsc_ne)).differentiableAt (by simp)
  have hψ_hfd : HasFDerivAt ψ ((flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).comp
      (L2.comp ((fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).comp L1))) x := by
    have h2 : HasFDerivAt (fun v : Euc2 => ρ₀ • v) L2 (circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))) :=
      (hasFDerivAt_id (𝕜 := ℝ) _).const_smul ρ₀
    exact (flipEuc2CLE flip_b).hasFDerivAt.comp _ (h2.comp _ (hci.hasFDerivAt.comp x h1))
  have hdet_L1 : LinearMap.det L1.toLinearMap = ((ρ₀ / 2)⁻¹) ^ 2 := by
    have : L1.toLinearMap = (ρ₀ / 2)⁻¹ • LinearMap.id := rfl
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_L2 : LinearMap.det L2.toLinearMap = ρ₀ ^ 2 := by
    have : L2.toLinearMap = ρ₀ • LinearMap.id := rfl
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hdet_ψ : LinearMap.det (fderiv ℝ ψ x).toLinearMap =
      (if flip_b then (-1 : ℝ) else 1) * (ρ₀ ^ 2 *
        (LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2)) := by
    rw [hψ_hfd.fderiv]
    change LinearMap.det ((flipEuc2CLE flip_b).toLinearMap.comp
      (L2.toLinearMap.comp ((fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap.comp L1.toLinearMap))) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, det_flipEuc2CLE, hdet_L2, hdet_L1]
  have hdet_ci_neg : LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap < 0 :=
    det_fderiv_circleInv2D_neg hsc_ne
  have hpos_fac : 0 < ρ₀ ^ 2 * ((ρ₀ / 2)⁻¹) ^ 2 := by positivity
  have hdet_ne : LinearMap.det (fderiv ℝ ψ x).toLinearMap ≠ 0 := by
    rw [hdet_ψ]; cases flip_b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
  have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (β (ψ x)) ∘ β) (ψ x) := by
    let c := chartAt Euc4 (β (ψ x))
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (ψ x) hβ_sm.contMDiffAt)).differentiableAt (by simp)
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := β) (β := α) (h := ψ) (x := x) (y := u)
    hβ_diff hψ_hfd.differentiableAt hdet_ne
  have hswap1 : manifoldTransverseSign4D orient α (β ∘ ψ) u x = manifoldTransverseSign4D orient (β ∘ ψ) α x u :=
    (manifoldTransverseSign4D_swap orient (α := β ∘ ψ) (β := α) hEq.symm).symm
  change manifoldTransverseSign4D orient α (β ∘ ψ) u x = _
  rw [hswap1, hcomp, manifoldTransverseSign4D_swap orient hEq.symm]
  congr 1
  rw [hdet_ψ]
  cases flip_b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hneg : LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hdet_ci_neg (by positivity)
    have hneg2 : ρ₀ ^ 2 * (LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    simp [not_lt.mpr hneg2.le]
  · simp only [↓reduceIte, neg_mul, one_mul, neg_neg]
    have hneg : LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hdet_ci_neg (by positivity)
    have hneg2 : ρ₀ ^ 2 * (LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    simp [show 0 < -(ρ₀ ^ 2 * (LinearMap.det (fderiv ℝ circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D))).toLinearMap * ((ρ₀ / 2)⁻¹) ^ 2)) by linarith]

/-- Exact orientation sign factor **`+1`** for the contraction-cap affine rescaling
`ψ_cz q := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))`! -/
lemma p1bStep3_uniDrv_psiCz_sign_right
    (orient : SmoothOrientation4D M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (y_D : Euc2)
    {α β : Euc2 → M} (hβ_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β)
    {u x : Euc2}
    (hEq : α u = β (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D)))) :
    manifoldTransverseSign4D orient α
      (fun q => β (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)))) u x =
      manifoldTransverseSign4D orient α β u (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D))) := by
  let ψ : Euc2 → Euc2 := fun q => ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))
  let L : Euc2 →L[ℝ] Euc2 := (ρ₀⁻¹ * (ρ₀ / 2)⁻¹) • ContinuousLinearMap.id ℝ Euc2
  have hψ_hfd : HasFDerivAt ψ L x := by
    have h1 := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y_D).const_smul (ρ₀ / 2)⁻¹).const_smul ρ₀⁻¹
    simpa [L, smul_smul] using h1
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ ψ x).toLinearMap := by
    rw [hψ_hfd.fderiv]
    have : L.toLinearMap = (ρ₀⁻¹ * (ρ₀ / 2)⁻¹) • LinearMap.id := rfl
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    positivity
  have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (β (ψ x)) ∘ β) (ψ x) := by
    let c := chartAt Euc4 (β (ψ x))
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (ψ x) hβ_sm.contMDiffAt)).differentiableAt (by simp)
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := β) (β := α) (h := ψ) (x := x) (y := u)
    hβ_diff hψ_hfd.differentiableAt hdet_pos.ne'
  have hswap1 : manifoldTransverseSign4D orient α (β ∘ ψ) u x = manifoldTransverseSign4D orient (β ∘ ψ) α x u :=
    (manifoldTransverseSign4D_swap orient (α := β ∘ ψ) (β := α) hEq.symm).symm
  change manifoldTransverseSign4D orient α (β ∘ ψ) u x = _
  rw [hswap1, hcomp, ite_eq_left hdet_pos, one_mul, manifoldTransverseSign4D_swap orient hEq.symm]

end TubingHelpers

section Stage2BaseOutCompact

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Compactness of `T6.baseCarrier \ (S.F_patch.core '' OpenD2)`** for any
`S : P1BStep3Stage2DualSphere T6 dec i₁`. Including this set inside `C_avoid` guarantees that
`U_tube` produced by `disc_tube_along_guiding_arc_into_cap_4d` is 100% disjoint from `T6.baseCarrier`! -/
theorem p1bStep3_uniDrv_stage2Dual_baseOut_isCompact
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    IsCompact (T6.baseCarrier \ (S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})) := by
  let surf := (dec.r₂ i₁).surface
  let U_z : Set ℂ := S.z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hUz_sub_chart : U_z ⊆ surf.sites.planeChartSource := by
    rintro _ ⟨u, _, rfl⟩
    have hz := (S.z_props u).1.2
    rw [HandleSites.planeChartSource, surf.sites.remainingPlane_iff]
    intro p hp hmem
    exact surf.sites.remainingPlane_iff.mp hz p hp
      (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hPl_open : IsOpen (surf.sites.planeInclusion '' U_z) :=
    (surf.sites.diffeoOn_planeInclusion.mono hUz_sub_chart).image S.z_open_img
  have hSurf_sub_T : surf.image ⊆ T6.tower.support :=
    ((dec.r₂ i₁).body.trans (dec.eq₂ i₁ ▸ Tower.stage _)).trans (dec.eq₁ ▸ Tower.child_subset _ i₁)
  have hSurf_sub_W : surf.image ⊆ T6.W :=
    hSurf_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hSurfOut_cpt : IsCompact (T6.Φ '' (surf.parametrization '' (surf.sites.surface \ (surf.sites.planeInclusion '' U_z)))) := by
    have h1 : IsCompact (surf.parametrization '' (surf.sites.surface \ (surf.sites.planeInclusion '' U_z))) :=
      (surf.sites.isCompact_surface.diff hPl_open).image_of_continuousOn
        (surf.continuousOn_parametrization.mono sdiff_subset)
    have h1_sub_W : surf.parametrization '' (surf.sites.surface \ (surf.sites.planeInclusion '' U_z)) ⊆ T6.W :=
      (image_mono sdiff_subset).trans hSurf_sub_W
    exact h1.image_of_continuousOn (T6.smooth.continuousOn.mono h1_sub_W)
  have hInt_open : IsOpen (S.F_patch.framing '' handleInterior) :=
    framing_open_on_interior_of_bijective_fderiv S.F_patch S.F_bij handleInterior Subset.rfl
      ((isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)))
  have hEq_set : T6.baseCarrier \ (S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) =
      (T6.baseCarrier \ (S.F_patch.framing '' handleInterior)) ∪
        T6.Φ '' (surf.parametrization '' (surf.sites.surface \ (surf.sites.planeInclusion '' U_z))) := by
    ext y; constructor
    · rintro ⟨hy_base, hy_not_F⟩
      by_cases hy_int : y ∈ S.F_patch.framing '' handleInterior
      · right
        have hy_S : y ∈ T6.Φ '' surf.image := by
          by_contra hnot
          exact disjoint_left.mp S.F_disj_other_base (image_subset_range _ _ hy_int) ⟨hy_base, hnot⟩
        rcases hy_S with ⟨w, ⟨q, hq_s, rfl⟩, rfl⟩
        refine ⟨surf.parametrization q, ⟨q, ⟨hq_s, ?_⟩, rfl⟩, rfl⟩
        rintro ⟨z, ⟨u, hu_open, rfl⟩, hq_eq⟩
        exact hy_not_F ⟨u, hu_open, (S.z_props u).2.trans (by rw [hq_eq])⟩
      · exact Or.inl ⟨hy_base, hy_int⟩
    · rintro (⟨hy_base, hy_nint⟩ | ⟨_, ⟨q, ⟨hq_s, hq_npl⟩, rfl⟩, rfl⟩)
      · refine ⟨hy_base, ?_⟩
        rintro ⟨u, hu_open, rfl⟩
        exact hy_nint ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu_open, mem_ball_self zero_lt_one⟩, rfl⟩
      · refine ⟨Or.inl ⟨surf.parametrization q, Or.inl (hSurf_sub_T ⟨q, hq_s, rfl⟩), rfl⟩, ?_⟩
        rintro ⟨u, hu_open, huEq⟩
        rw [(S.z_props u).2] at huEq
        have hu_surf : surf.sites.planeInclusion (S.z_patch u) ∈ surf.sites.surface :=
          (surf.sites.planeInclusion_mem_surface_iff (hUz_sub_chart ⟨u, hu_open, rfl⟩)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props u).1.1).le)
        have h1 := T6.injective (hSurf_sub_W ⟨_, hu_surf, rfl⟩) (hSurf_sub_W ⟨q, hq_s, rfl⟩) huEq
        have h2 := surf.embeddingOn_parametrization.injOn hu_surf hq_s h1
        exact hq_npl ⟨S.z_patch u, ⟨u, hu_open, rfl⟩, h2⟩
  rw [hEq_set]
  exact (T6.isCompact_baseCarrier.diff hInt_open).union hSurfOut_cpt

end Stage2BaseOutCompact

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_sameRange_not_simple_of_transverse_dp
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_Dcz_hits_in_inner
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_ensure_nonempty_selfDP
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_psiMerid_sign
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_psiCz_sign_right
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_stage2Dual_baseOut_isCompact
