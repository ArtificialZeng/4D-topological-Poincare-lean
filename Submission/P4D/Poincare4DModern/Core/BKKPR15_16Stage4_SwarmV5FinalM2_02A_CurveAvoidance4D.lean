import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_01_AdapterAudit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 02A: Fixed-Compact 1D Smooth-Curve Avoidance

Exports `swarmV5FinalM2_disc_avoid_finite_curves_fixCompact`: performs ONE `C¹`-small
`collarShearDisc` perturbation making any regular framed disc `D : CInfFramedDisc b` disjoint
from finitely many compact smooth 1D curves `γ i '' [0, 1]` via
`SardTransversality.volume_image_eq_zero_of_lt` (`1 < 2` in local normal-fiber coordinates),
freezing an open neighborhood `V_fix ⊇ K_fix` and `{R ≤ ‖p.1‖}` verbatim while preserving
`ClosedAvoid` and `self_central`. Used in Stage 2 to discharge `SwarmV5FinalM2.W'_avoid_U_segs`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CurveAvoidance

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local normal-fiber inverse image of finitely many smooth 1D curves `γ i : ℝ → M` under a
regular framed disc `D` near `(u₀, 0)` gives a Lebesgue-null set of bad constant normal shifts
in `Euc 2` (`1 < 2`). -/
private lemma m2Step0_local_curve_bad_shifts_null
    {K' : Set M} {b : FramedDiskBoundary M K'} (D : CInfFramedDisc b)
    {u₀ : Euc 2}
    (hbij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (u₀, 0))) ∘ D.extMap)
        (euc2ProdToEuc4 (u₀, 0))))
    {mC : ℕ} (γ : Fin mC → ℝ → M)
    (hγ_sm : ∀ i : Fin mC, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i)) :
    ∃ (δ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧
      ∃ B : Set (Euc 2), volume B = 0 ∧
        ∀ (u c : Euc 2), dist u u₀ < δ → ‖c‖ < ρ →
          (∃ (i : Fin mC) (t : ℝ), D.extMap (euc2ProdToEuc4 (u, c)) = γ i t) → c ∈ B := by
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let e := chartAt Euc4 (D.extMap z₀)
  let F : Euc4 → Euc4 := e ∘ D.extMap
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ D.contMDiff_extMap.contMDiffAt
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hF_hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_eq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_cd.toOpenPartialHomeomorph F hF_hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hfd (by simp)
  have hF_ev : ∀ᶠ z in 𝓝 z₀, D.extMap z ∈ e.source ∧ Function.Bijective (fderiv ℝ F z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, D.extMap z ∈ e.source :=
      (e.open_source.preimage D.contMDiff_extMap.continuous).mem_nhds (mem_chart_source Euc4 _)
    have hcont_fd : ContinuousAt (fderiv ℝ F) z₀ := hF_cd.continuousAt_fderiv (by simp)
    let cInv : ℝ := 1 / (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1)
    have hcInv_pos : 0 < cInv := by positivity
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < cInv := by
      have hball : Metric.ball (fderiv ℝ F z₀) cInv ∈ 𝓝 (fderiv ℝ F z₀) := Metric.ball_mem_nhds _ hcInv_pos
      filter_upwards [hcont_fd.preimage_mem_nhds hball] with z hz
      rw [hL_eq]; exact dist_eq_norm (fderiv ℝ F z) (fderiv ℝ F z₀) ▸ Metric.mem_ball.mp hz
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have hinj : Function.Injective (fderiv ℝ F z).toLinearMap := by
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
  have hopen_src : IsOpen (ph.source ∩ Metric.ball z₀ r₀) := ph.open_source.inter Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_src z₀ ⟨hz₀_src, Metric.mem_ball_self hr₀_pos⟩
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hpair_mem : ∀ u c : Euc 2, dist u u₀ < δ → ‖c‖ < δ →
      euc2ProdToEuc4 (u, c) ∈ ph.source ∩ Metric.ball z₀ r₀ := fun u c hu hc => by
    apply hr_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : euc2ProdToEuc4 (u, c) - z₀ = euc2ProdToEuc4 (u - u₀, c) := by
      ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4]
    rw [hdiff]
    have hnsq : ‖euc2ProdToEuc4 (u - u₀, c)‖ ^ 2 = ‖u - u₀‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    have hu' : ‖u - u₀‖ < r / 2 := by simpa [δ, dist_eq_norm] using hu
    have hc' : ‖c‖ < r / 2 := by simpa [δ] using hc
    have hsq : ‖euc2ProdToEuc4 (u - u₀, c)‖ ^ 2 < r ^ 2 := by
      rw [hnsq]; nlinarith [norm_nonneg (u - u₀), norm_nonneg c]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u₀, c)), hr_pos]
  let S : Fin mC → Set (Euc 1) := fun i =>
    {s : Euc 1 | γ i (s 0) ∈ e.source ∧ e (γ i (s 0)) ∈ ph.target ∧
      ph.symm (e (γ i (s 0))) ∈ Metric.ball z₀ r₀}
  let g : Fin mC → Euc 1 → Euc 2 := fun i s => euc4SndCLM (ph.symm (e (γ i (s 0))))
  have hnull_i : ∀ i : Fin mC, volume (g i '' S i) = 0 := fun i => by
    refine volume_image_eq_zero_of_lt (m := 1) (n := 2) (by decide) fun s hs => ?_
    have hproj : DifferentiableAt ℝ (fun x : Euc 1 => x 0) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
    have heγ_cd : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (e ∘ γ i) (s 0) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hs.1)).comp (s 0) (hγ_sm i).contMDiffAt
    have heγ_diff : DifferentiableAt ℝ (e ∘ γ i) (s 0) :=
      (contMDiffAt_iff_contDiffAt.mp heγ_cd).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ ph.symm (e (γ i (s 0))) := by
      let z := ph.symm (e (γ i (s 0)))
      have hz_ev := hr₀_ev (Metric.mem_ball.mp hs.2.2)
      have hz_cd : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hz_ev.1)).comp z D.contMDiff_extMap.contMDiffAt
      let Lz : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hz_ev.2).toContinuousLinearEquiv
      have hLz_eq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
      have hz_hfd : HasFDerivAt ph (Lz : Euc4 →L[ℝ] Euc4) z := by
        rw [hLz_eq]; exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
      have hz_cd_ph : ContDiffAt ℝ ∞ (ph : Euc4 → Euc4) z := hz_cd
      exact (ph.contDiffAt_symm hs.2.1 (f₀' := Lz) hz_hfd hz_cd_ph).differentiableAt (by simp)
    have hcomp1 : DifferentiableAt ℝ ((e ∘ γ i) ∘ fun x : Euc 1 => x 0) s := heγ_diff.comp s hproj
    have hcomp2 : DifferentiableAt ℝ (euc4SndCLM ∘ ph.symm) ((e ∘ γ i) (s 0)) :=
      euc4SndCLM.differentiableAt.comp ((e ∘ γ i) (s 0)) hinv_diff
    exact (hcomp2.comp s hcomp1).differentiableWithinAt
  refine ⟨δ, δ, hδ_pos, hδ_pos, ⋃ i : Fin mC, g i '' S i, measure_iUnion_null hnull_i, ?_⟩
  rintro u c hu hc ⟨i, t, hEq⟩
  have hmem := hpair_mem u c hu hc
  have hγ_e : γ i t ∈ e.source := hEq ▸ (hr₀_ev (Metric.mem_ball.mp hmem.2)).1
  have hFeq : e (γ i t) = ph (euc2ProdToEuc4 (u, c)) := by rw [← hEq]; rfl
  have hγ_t : e (γ i t) ∈ ph.target := hFeq ▸ ph.map_source hmem.1
  refine Set.mem_iUnion.mpr ⟨i, WithLp.toLp 2 ![t],
    ⟨by simpa using hγ_e, by simpa using hγ_t, by simpa [hFeq, ph.left_inv hmem.1] using hmem.2⟩, ?_⟩
  change euc4SndCLM (ph.symm (e (γ i t))) = c
  rw [hFeq, ph.left_inv hmem.1]
  ext j; fin_cases j <;> rfl

set_option maxHeartbeats 1600000 in
/-- **Fixed-Compact 1D Smooth-Curve Avoidance Engine**:
Makes any regular framed disc `D : CInfFramedDisc b` disjoint from finitely many compact smooth
1D curves `γ i '' [0, 1]` via ONE `C¹`-small `collarShearDisc` perturbation freezing an open
neighborhood `V_fix ⊇ K_fix` and `{R ≤ ‖p.1‖}` verbatim, preserving `ClosedAvoid` on
`{‖x.1‖ < R ∧ x.1 ∉ K_fix}` and `self_central`. -/
theorem swarmV5FinalM2_disc_avoid_finite_curves_fixCompact
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {mC : ℕ} (γ : Fin mC → ℝ → M)
    (hγ_sm : ∀ i : Fin mC, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i))
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hK_fix_cl : IsClosed K_fix)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    (hγ_central : ∀ (i : Fin mC) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ x : ClosedD2,
      D.core x = γ i t → ‖x.1‖ < R ∧ x.1 ∉ K_fix)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    {ε_bound : ℝ} (hε_bound : 0 < ε_bound) :
    ∃ (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
      (V_fix : Set (Euc 2)) (_hV_open : IsOpen V_fix) (_hK_sub_V : K_fix ⊆ V_fix)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      (∀ u ∈ V_fix, φ u = 0) ∧
      (∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound) ∧
      let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) (⋃ i : Fin mC, γ i '' Set.Icc (0 : ℝ) 1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Γ : Set M := ⋃ i : Fin mC, γ i '' Set.Icc (0 : ℝ) 1
  have hΓ_cl : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hγ_sm i).continuous).isClosed
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  let S_self : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2}
  have hS_self_cl : IsClosed S_self :=
    (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      (isClosed_eq (D.core.continuous.comp continuous_fst) (D.core.continuous.comp continuous_snd))
  let B_col : Set ClosedD2 := (D.core ⁻¹' Γ) ∪ (Prod.fst '' S_self)
  have hB_cpt : IsCompact B_col :=
    ((hΓ_cl.preimage D.core.continuous).union (hS_self_cl.isCompact.image continuous_fst).isClosed).isCompact
  let K_move : Set (Euc 2) := Subtype.val '' B_col
  have hKm_cpt : IsCompact K_move := hB_cpt.image continuous_subtype_val
  have hKm_sub : ∀ u ∈ K_move, ‖u‖ < R ∧ u ∉ K_fix := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxΓ | ⟨p, ⟨hsep, hEq⟩, rfl⟩
    · obtain ⟨i, t, ht, htEq⟩ := Set.mem_iUnion.mp hxΓ
      exact hγ_central i t ht x htEq.symm
    · have hne : p.1 ≠ p.2 := fun h => by rw [h, sub_self, norm_zero] at hsep; linarith
      have h := hD_self_central p.1 p.2 hne hEq; exact ⟨h.1, h.2.2.1⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt, V_fix, V_move, hVf_open, hKf_sub_Vf, hVm_open, hKm_sub_Vm,
      hVm_sub_r₀, hVm_disj_Vf, χ, B_χ, hχ_cd, hB_pos, hχ_Icc, hχ_one_Vm, hχ_zero_Vf,
      hχ_zero_out, hB_le⟩ :=
    swarmV5M2_smoothCutoff_avoid_compact hR_pos hK_fix_cl hKm_cpt hKm_sub
  let OutVm : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ V_move}
  let _ : CompactSpace OutVm := isCompact_iff_compactSpace.mp
    (hVm_open.isClosed_compl.preimage continuous_subtype_val).isCompact
  obtain ⟨ε_out, hε_out_pos, hε_out_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
    (F := fun zv : OutVm × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hΓ_cl (fun x hx => by
      rw [swarmV5M2_disc_extMap_core_eq] at hx
      exact x.2 (hKm_sub_Vm ⟨x.1, Or.inl hx, rfl⟩))
  let K_pair : Set (ClosedD2 × ClosedD2) :=
    {z | δ_inj ≤ ‖z.1.1 - z.2.1‖ ∧ (z.1.1 ∉ V_move ∨ z.2.1 ∉ V_move)}
  have hKp_cl : IsClosed K_pair :=
    (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hVm_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)).union
       (hVm_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨ε_self, hε_self_pos, hε_self_spec⟩ := swarmV5M2_compact_compl_disjoint_of_c0_small
    (F₁ := fun xv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (xv.1.1, xv.2)))
    (F₂ := fun xv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (xv.1.1, xv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKp_cl.isCompact (fun z hz hEq => by
      rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq] at hEq
      rcases hz.2 with h1 | h2
      · exact h1 (hKm_sub_Vm ⟨z.1, Or.inr ⟨z, ⟨hz.1, hEq⟩, rfl⟩, rfl⟩)
      · exact h2 (hKm_sub_Vm ⟨z.2, Or.inr ⟨(z.2, z.1), ⟨by simpa [norm_sub_rev] using hz.1, hEq.symm⟩, rfl⟩, rfl⟩))
  let CB_out : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix}
  let _ : CompactSpace CB_out := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_subtype_val.norm continuous_const).inter
      (hVf_open.isClosed_compl.preimage continuous_subtype_val)).isCompact
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
    (F := fun zv : CB_out × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed (fun x => by
      rw [swarmV5M2_disc_extMap_core_eq]
      exact hCl_avoid x.1 (lt_of_le_of_lt x.2.1 hr₀_lt) fun hk => x.2.2 (hKf_sub_Vf hk))
  let K_sard : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r₀ \ V_fix
  have hKsard_cpt : IsCompact K_sard := (isCompact_closedBall (0 : Euc 2) r₀).diff hVf_open
  have hKsard_D2 : ∀ u ∈ K_sard, u ∈ ClosedD2 := fun u hu =>
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu.1).trans (hr₀_lt.le.trans hR_le))
  have hloc : ∀ u : K_sard, ∃ (δ ρ : ℝ) (B : Set (Euc 2)), 0 < δ ∧ 0 < ρ ∧ volume B = 0 ∧
      ∀ (v c : Euc 2), dist v u.1 < δ → ‖c‖ < ρ →
        (∃ (i : Fin mC) (t : ℝ), D.extMap (euc2ProdToEuc4 (v, c)) = γ i t) → c ∈ B := fun u => by
    obtain ⟨δ, ρ, hδ, hρ, B, hB0, hBspec⟩ := m2Step0_local_curve_bad_shifts_null D
      (hD_bij (⟨u.1, hKsard_D2 u.1 u.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) γ hγ_sm
    exact ⟨δ, ρ, B, hδ, hρ, hB0, hBspec⟩
  choose δL ρL BL hδL hρL hBL0 hBLspec using hloc
  obtain ⟨tCov, htCov⟩ := hKsard_cpt.elim_finite_subcover
    (fun u : K_sard => Metric.ball u.1 (δL u)) (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδL ⟨u, hu⟩)⟩)
  let ρ_cov : ℝ := if hne : tCov.Nonempty then tCov.inf' hne ρL else 1
  have hρ_cov_pos : 0 < ρ_cov := by
    dsimp only [ρ_cov]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun u _ => hρL u
    · exact zero_lt_one
  let B_all : Set (Euc 2) := ⋃ u ∈ tCov, BL u
  have hBall_zero : volume B_all = 0 := by
    rw [show B_all = ⋃ u : {u // u ∈ tCov}, BL u.1 by ext; simp [B_all]]
    exact measure_iUnion_null fun u => hBL0 u.1
  let ε_all : ℝ := min (min (min ε_bound (1 / 4)) (min ε_out ε_self)) (min (min ε_inj ε_cl) ρ_cov)
  have hε_all_pos : 0 < ε_all :=
    lt_min (lt_min (lt_min hε_bound (by norm_num)) (lt_min hε_out_pos hε_self_pos))
      (lt_min (lt_min hε_inj_pos hε_cl_pos) hρ_cov_pos)
  let η : ℝ := min ε_all (ε_all / (B_χ + 1))
  have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
  have hne_good : (Metric.ball (0 : Euc 2) η \ B_all).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    have hpos : 0 < volume (Metric.ball (0 : Euc 2) η) := Metric.measure_ball_pos volume 0 hη_pos
    exact not_lt.mpr ((measure_mono hem).trans hBall_zero.le) hpos
  obtain ⟨c, hc_ball, hc_notB⟩ := hne_good
  have hc_lt : ‖c‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball
  let φ : Euc 2 → Euc 2 := fun u => χ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_Vf : ∀ u ∈ V_fix, φ u = 0 := fun u hu => by simp [φ, hχ_zero_Vf u hu]
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by simp [φ, hχ_zero_out u hu]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
    have hIcc := hχ_Icc u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    have hc1 : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
    nlinarith [hIcc.1, hIcc.2, norm_nonneg c]
  have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
    have h1 := swarmV5M2_fderiv_smul_const_norm_le hχ_cd c u
    have hc2 : ‖c‖ < ε_all / (B_χ + 1) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hB1 : 0 < B_χ + 1 := by linarith
    calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ χ u‖ * ‖c‖ := h1
      _ ≤ B_χ * ‖c‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg c)
      _ ≤ (B_χ + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      _ < (B_χ + 1) * (ε_all / (B_χ + 1)) := mul_lt_mul_of_pos_left hc2 hB1
      _ = ε_all := mul_div_cancel₀ _ hB1.ne'
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_norm u).le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨r₀, hr₀_pos, hr₀_lt, V_fix, hVf_open, hKf_sub_Vf, φ, hφ_cd, hφ_supp, hφ_bd,
    hφ_Vf, fun u => ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩,
    ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hcore := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
    rw [hcore x, hcore y] at hEq
    have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
      by_contra hlt; push Not at hlt
      exact hinj φ hφ_cd
        (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        x y hlt hne hEq
    have hxy_vm : x.1 ∈ V_move ∧ y.1 ∈ V_move := by
      by_contra hnot; rw [not_and_or] at hnot
      exact hε_self_spec (x, y) ⟨hsep, hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hEq
    exact ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hVm_sub_r₀ hxy_vm.1)) hr₀_lt,
      lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hVm_sub_r₀ hxy_vm.2)) hr₀_lt,
      fun hk => Set.disjoint_left.mp hVm_disj_Vf hxy_vm.1 (hKf_sub_Vf hk),
      fun hk => Set.disjoint_left.mp hVm_disj_Vf hxy_vm.2 (hKf_sub_Vf hk)⟩
  · intro x hx1 hx2
    have hcore := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
    by_cases hcb : ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix
    · rw [hcore x]
      exact hε_cl_spec ⟨x, hcb⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    · have hφ0 : φ x.1 = 0 := by
        by_cases hle : ‖x.1‖ ≤ r₀
        · exact hφ_Vf x.1 (by by_contra hn; exact hcb ⟨hle, hn⟩)
        · exact hφ_supp x.1 (not_le.mp hle)
      rw [hcore x, hφ0, swarmV5M2_disc_extMap_core_eq]; exact hCl_avoid x hx1 hx2
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxΓ
    have hcore := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
    rw [hcore x] at hxΓ
    have hx_vm : x.1 ∈ V_move := by
      by_contra hnot
      exact hε_out_spec ⟨x, hnot⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hxΓ
    have hx_sard : x.1 ∈ K_sard := ⟨hVm_sub_r₀ hx_vm, Set.disjoint_left.mp hVm_disj_Vf hx_vm⟩
    obtain ⟨u, hut, hxu⟩ := Set.mem_iUnion₂.mp (htCov hx_sard)
    have hφc : φ x.1 = c := by simp [φ, hχ_one_Vm x.1 hx_vm]
    rw [hφc] at hxΓ
    obtain ⟨i, t, _, htEq⟩ := Set.mem_iUnion.mp hxΓ
    have hc_ρ : ‖c‖ < ρL u := by
      have h1 : ‖c‖ < ρ_cov := lt_of_lt_of_le (lt_of_lt_of_le hc_lt (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : ρ_cov ≤ ρL u := by
        have hne : tCov.Nonempty := ⟨u, hut⟩
        simp only [ρ_cov, hne, ↓reduceDIte]; exact Finset.inf'_le ρL hut
      linarith
    exact hc_notB (Set.mem_biUnion hut (hBLspec u x.1 c (Metric.mem_ball.mp hxu) hc_ρ ⟨i, t, htEq.symm⟩))

end CurveAvoidance

#print axioms swarmV5FinalM2_disc_avoid_finite_curves_fixCompact

end Poincare4DModern.Core
