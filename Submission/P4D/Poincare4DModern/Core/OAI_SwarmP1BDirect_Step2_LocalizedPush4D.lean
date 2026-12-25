import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-1a: Localized Radial Collar Push (`OAI_SwarmP1BDirect_Step2_LocalizedPush4D`)

Localized-support upgrade `p1bStep2_localized_radialCollarPush` of `l4Seam_radialCollarPushDiffeo`:
whenever `Ω_push : Set M` is open and contains the half-open Stage-1 outer annulus
`(G_W l).stage1.baseMap '' {1/2 - 2*δ ≤ ‖(Q.diskReparam l).symm u‖ < 1, ‖v‖ ≤ 1}`, constructs
`Φ : SmoothDiffeo4D M` equal to `id` outside `Ω_push` that pushes compact `K_cap` (disjoint from
`range (OG.b_W l).map`) completely off `{1/2 - δ ≤ ‖(Q.diskReparam l).symm u‖ ≤ 1, ‖v‖ ≤ 1}`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators

open private l4Seam_euc2ProdToEuc4_norm_sq l4Seam_exists_radialPush1D from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D

section LocalizedRadialPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}

set_option maxHeartbeats 4000000 in
/-- **Localized Re-Rooted Collar Push Diffeomorphism (`p1bStep2_localized_radialCollarPush`)**:
Constructs `Φ : SmoothDiffeo4D M` equal to `id` outside `Ω_push` pushing compact `K_cap` (disjoint
from `range (OG.b_W l).map`) completely off `{1/2 - δ ≤ ‖(Q.diskReparam l).symm u‖ ≤ 1, ‖v‖ ≤ 1}`. -/
theorem p1bStep2_localized_radialCollarPush
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (l : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (hnew : ∀ (j : Fin (G_W l).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam l u - punctureCenter (G_W l).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W l).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ)
    {K_cap Ω_push : Set M} (hK_cpt : IsCompact K_cap)
    (hK_disj_bdy : Disjoint K_cap (range (OG.b_W l).map))
    (hΩ_open : IsOpen Ω_push)
    (hBox_sub_Ω : (G_W l).stage1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - 2 * δ ≤ ‖(Q.diskReparam l).symm p.1‖ ∧
          ‖(Q.diskReparam l).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 1}) ⊆ Ω_push) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x, x ∉ Ω_push → Φ x = x) ∧
      Disjoint (Φ '' K_cap)
        ((G_W l).stage1.baseMap '' (euc2ProdToEuc4 ''
          {p : Euc2 × Euc2 | 1 / 2 - δ ≤ ‖(Q.diskReparam l).symm p.1‖ ∧
            ‖(Q.diskReparam l).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1})) := by
  classical
  let S := (G_W l).stage1
  let e : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (Q.diskReparam l (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let e_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((Q.diskReparam l).symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have he_cd : ContDiff ℝ ∞ e :=
    euc2ProdToEuc4CLM.contDiff.comp (((Q.diskReparam_cd l).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have heinv_cd : ContDiff ℝ ∞ e_inv :=
    euc2ProdToEuc4CLM.contDiff.comp (((Q.diskReparam_inv_cd l).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have he_left : ∀ z, e_inv (e z) = z := fun z => by simp [e, e_inv, Homeomorph.symm_apply_apply]
  have he_bij : ∀ z, Function.Bijective (fderiv ℝ e z) := fun z => by
    have hfd : (fderiv ℝ e_inv (e z)).comp (fderiv ℝ e z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (heinv_cd.differentiable (by simp) _) (he_cd.differentiable (by simp) _),
        show e_inv ∘ e = id from funext he_left, fderiv_id]
    have hinj : Injective (fderiv ℝ e z) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Ψ : Euc4 → M := S.baseMap ∘ e
  let K_ann : Set Euc4 :=
    {z : Euc4 | 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann := by
    have hEq : K_ann = euc2ProdToEuc4 ''
        ((Metric.closedBall (0 : Euc2) 1 \ Metric.ball (0 : Euc2) (1 / 2 - 2 * δ)) ×ˢ
          Metric.closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨euc4ToEuc2Prod z, ⟨⟨mem_closedBall_zero_iff.mpr h2,
          fun h => not_lt_of_ge h1 (mem_ball_zero_iff.mp h)⟩,
          mem_closedBall_zero_iff.mpr h3⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv⟩, rfl⟩
        change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨not_lt.mp fun h => hu2 (mem_ball_zero_iff.mpr h),
          mem_closedBall_zero_iff.mp hu1, mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]
    exact (((isCompact_closedBall (0 : Euc2) 1).diff Metric.isOpen_ball).prod
      (isCompact_closedBall (0 : Euc2) 1)).image continuous_euc2ProdToEuc4
  have hKann_src : ∀ z ∈ K_ann, e z ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    rintro z ⟨h1, h2, h3⟩
    have hu : Q.diskReparam l (euc4ToEuc2Prod z).1 ∈ ClosedD2 :=
      (Q.diskReparam_closed l).le (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h2))
    let q : StandardHandle := (⟨Q.diskReparam l (euc4ToEuc2Prod z).1, hu⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3⟩)
    refine ⟨q, fun j => ?_, rfl⟩
    by_contra! hlt; exact not_lt_of_ge h1 (hnew j _ hlt.le)
  have hΨ_inj_K : InjOn Ψ K_ann := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := S.injOn_base (hKann_src z₁ hz₁) (hKann_src z₂ hz₂) hEq
    have := congrArg e_inv h1; rwa [he_left, he_left] at this
  have hUdom_open : IsOpen (e ⁻¹' S.baseOpenDom) := S.isOpen_baseOpenDom.preimage he_cd.continuous
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (e ⁻¹' S.baseOpenDom) :=
    S.contMDiffOn_baseMap.comp he_cd.contMDiff.contMDiffOn (fun _ h => h)
  have hΨ_bij : ∀ z ∈ e ⁻¹' S.baseOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := by
    intro z hz
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (e z)) ∘ S.baseMap) (e z) := by
      have hcd := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz)
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        ((contMDiffAt_iff.mp hcd).2.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (e z)) ∘ S.baseMap) ∘ e) z)
    rw [fderiv_comp z h1 (he_cd.differentiable (by simp) z)]
    exact (S.bij_fderiv_baseMap (e z) hz).comp (he_bij z)
  obtain ⟨W_open, Ψ_inv, hWo, hKW, hWsub, _, hVo, hΨinv_cd, hΨ_left, hΨ_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUdom_open hKann_cpt
      (fun z hz => S.base_subset_dom (hKann_src z hz)) hΨ_cd hΨ_bij hΨ_inj_K
  let V_open : Set M := Ψ '' W_open
  have hΨ_maps : MapsTo Ψ W_open V_open := fun _ hz => mem_image_of_mem Ψ hz
  have hΨinv_maps : MapsTo Ψ_inv V_open W_open := by rintro _ ⟨z, hz, rfl⟩; rwa [hΨ_left z hz]
  let K_bdy : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKbdy_cpt : IsCompact K_bdy :=
    IsCompact.of_isClosed_subset hKann_cpt
      ((isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      (fun z hz => ⟨by linarith [hz.1], hz.1.le, hz.2⟩)
  have hKbdy_disj : ∀ z ∈ K_bdy, Ψ z ∉ K_cap := fun z hz hmem => by
    let p : attachingRegion :=
      ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hEq : Ψ z = (OG.b_W l).map p := by
      change S.baseMap (euc2ProdToEuc4 (Q.diskReparam l (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      rw [Q.diskReparam_boundary l _ p.2]; exact S.agrees_b p
    exact disjoint_left.mp hK_disj_bdy hmem ⟨p, hEq.symm⟩
  let O_miss : Set Euc4 := W_open ∩ Ψ ⁻¹' K_capᶜ
  have hOmiss_open : IsOpen O_miss :=
    (hΨ_cd.mono hWsub).continuousOn.isOpen_inter_preimage hWo hK_cpt.isClosed.isOpen_compl
  obtain ⟨η, hη_pos, hη_sub⟩ := hKbdy_cpt.exists_thickening_subset_open hOmiss_open
    (fun z hz => ⟨hKW ⟨by linarith [hz.1], hz.1.le, hz.2⟩, hKbdy_disj z hz⟩)
  let r_max : ℝ := max (1 - η / 2) (1 / 2)
  have hrmax_lt1 : r_max < 1 := max_lt (by linarith) (by norm_num)
  have hrmax_gt : 1 / 2 - δ < r_max := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let r_top : ℝ := (r_max + 1) / 2
  have hrtop_gt : r_max < r_top := by dsimp [r_top]; linarith
  have hrtop_lt1 : r_top < 1 := by dsimp [r_top]; linarith
  have hK_miss_top : ∀ z : Euc4, r_max ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z ∉ K_cap := fun z h1 h2 h3 => by
    have hw_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    let w' : Euc2 := (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1
    have hw'_norm : ‖w'‖ = 1 := by
      dsimp [w']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    let z' : Euc4 := euc2ProdToEuc4 (w', (euc4ToEuc2Prod z).2)
    have hz'_K : z' ∈ K_bdy := by
      change ‖(euc4ToEuc2Prod z').1‖ = 1 ∧ ‖(euc4ToEuc2Prod z').2‖ ≤ 1
      dsimp [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hw'_norm, h3⟩
    have hdist : dist z z' < η := by
      rw [dist_eq_norm]
      have hsub : z - z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (w', (euc4ToEuc2Prod z).2) =
          euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1 - w', 0)
        rw [← map_sub]; congr 1; exact Prod.ext rfl (sub_self _)
      rw [hsub]
      have hdiff : (euc4ToEuc2Prod z).1 - w' = (1 - ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
        dsimp [w']; rw [sub_smul, one_smul]
      have hnd : ‖(euc4ToEuc2Prod z).1 - w'‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hw_pos).mpr h2)),
          neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
      have hsq := l4Seam_euc2ProdToEuc4_norm_sq ((euc4ToEuc2Prod z).1 - w') (0 : Euc2)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
      have hle_n : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - w'‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0)),
          norm_nonneg ((euc4ToEuc2Prod z).1 - w')]
      linarith [le_max_left (1 - η / 2) (1 / 2 : ℝ)]
    exact (hη_sub (mem_thickening_iff.mpr ⟨z', hz'_K, hdist⟩)).2
  let K_ann_in : Set Euc4 :=
    {z : Euc4 | 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ r_top ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKannIn_cpt : IsCompact K_ann_in :=
    IsCompact.of_isClosed_subset hKann_cpt
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      (fun z hz => ⟨hz.1, hz.2.1.trans hrtop_lt1.le, hz.2.2⟩)
  let W_loc : Set Euc4 := W_open ∩ Ψ ⁻¹' Ω_push
  have hWloc_o : IsOpen W_loc := (hΨ_cd.mono hWsub).continuousOn.isOpen_inter_preimage hWo hΩ_open
  have hKannIn_sub : K_ann_in ⊆ W_loc := fun z hz => by
    refine ⟨hKW ⟨hz.1, hz.2.1.trans hrtop_lt1.le, hz.2.2⟩, hBox_sub_Ω ?_⟩
    refine ⟨e z, ⟨(Q.diskReparam l (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2), ?_, rfl⟩, rfl⟩
    change 1 / 2 - 2 * δ ≤ ‖(Q.diskReparam l).symm (Q.diskReparam l (euc4ToEuc2Prod z).1)‖ ∧
      ‖(Q.diskReparam l).symm (Q.diskReparam l (euc4ToEuc2Prod z).1)‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1
    rw [(Q.diskReparam l).symm_apply_apply]
    exact ⟨hz.1, hz.2.1.trans_lt hrtop_lt1, hz.2.2⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hKannIn_cpt.exists_thickening_subset_open hWloc_o hKannIn_sub
  let ε_v : ℝ := min (ε₀ / 4) (1 / 2)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by norm_num)
  have hBox_sub_Wloc : ∀ z : Euc4, 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ r_top → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + ε_v → z ∈ W_loc := fun z h1 h2 h3 => by
    by_cases hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1
    · exact hKannIn_sub ⟨h1, h2, hv⟩
    · have hv_pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
      let v' : Euc2 := (‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2
      have hv'_norm : ‖v'‖ = 1 := by
        dsimp [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      let z' : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v')
      have hz'_K : z' ∈ K_ann_in := by
        change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z').1‖ ∧ ‖(euc4ToEuc2Prod z').1‖ ≤ r_top ∧ ‖(euc4ToEuc2Prod z').2‖ ≤ 1
        dsimp [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv'_norm]; exact ⟨h1, h2, le_rfl⟩
      have hdist : dist z z' < ε₀ := by
        rw [dist_eq_norm]
        have hsub : z - z' = euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v') := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
          change euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, v') =
            euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod z).2 - v')
          rw [← map_sub]; congr 1; exact Prod.ext (sub_self _) rfl
        rw [hsub]
        have hdiff : (euc4ToEuc2Prod z).2 - v' = (1 - ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 := by
          dsimp [v']; rw [sub_smul, one_smul]
        have hnd : ‖(euc4ToEuc2Prod z).2 - v'‖ = ‖(euc4ToEuc2Prod z).2‖ - 1 := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ hv_pos).mpr (le_of_not_ge hv))),
            sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
        have hsq := l4Seam_euc2ProdToEuc4_norm_sq (0 : Euc2) ((euc4ToEuc2Prod z).2 - v')
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
        have : ‖euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v')‖ ≤ ‖(euc4ToEuc2Prod z).2 - v'‖ := by
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v')),
            norm_nonneg ((euc4ToEuc2Prod z).2 - v')]
        linarith [min_le_left (ε₀ / 4) (1 / 2 : ℝ)]
      exact hε₀_sub (mem_thickening_iff.mpr ⟨z', hz'_K, hdist⟩)
  let r_lo : ℝ := 1 / 2 - (3 / 2 : ℝ) * δ
  have hrlo_pos : 0 < r_lo := by dsimp [r_lo]; linarith
  have hrlo_lt : r_lo < 1 / 2 - δ := by dsimp [r_lo]; linarith
  obtain ⟨f1, f1_inv, hf1_cd, hf1inv_cd, hf1_left, _, hf1_fix, hf1_push, _⟩ :=
    l4Seam_exists_radialPush1D hrlo_pos hrlo_lt hrmax_gt hrtop_gt
  let χ : Euc2 → ℝ := fun v => Real.smoothTransition ((1 + ε_v - ‖v‖ ^ 2) / (ε_v / 2))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)
  have hχ_one (v : Euc2) (hv : ‖v‖ ≤ 1) : χ v = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (by positivity : 0 < ε_v / 2)]; nlinarith [norm_nonneg v])
  have hχ_zero (v : Euc2) (hv : 1 + ε_v ≤ ‖v‖ ^ 2) : χ v = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hχ_mem (v : Euc2) : 0 ≤ χ v ∧ χ v ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf1_deriv_ne : ∀ t, deriv f1 t ≠ 0 := fun t h0 => by
    have h1 := ((hf1inv_cd.differentiable (by simp) (f1 t)).hasDerivAt.comp t
      (hf1_cd.differentiable (by simp) t).hasDerivAt).unique
      (show HasDerivAt (f1_inv ∘ f1) 1 t by rw [show f1_inv ∘ f1 = id from funext hf1_left]; exact hasDerivAt_id t)
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hf1_deriv_pos : ∀ t, 0 < deriv f1 t := fun t => by
    have hd_cont : Continuous (deriv f1) := hf1_cd.continuous_deriv (by simp)
    have hd0 : deriv f1 (r_lo / 2) = 1 := by
      have hev : f1 =ᶠ[𝓝 (r_lo / 2)] id := by
        filter_upwards [isOpen_Iio.mem_nhds (show r_lo / 2 < r_lo by linarith)] with s hs
        exact hf1_fix s (Or.inl hs.le)
      rw [hev.deriv_eq, deriv_id]
    by_contra hle; push Not at hle
    have hneg : deriv f1 t < 0 := lt_of_le_of_ne hle (hf1_deriv_ne t)
    rcases le_total (r_lo / 2) t with hlt | hlt
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hlt hd_cont.continuousOn ⟨hneg.le, by rw [hd0]; norm_num⟩
      exact hf1_deriv_ne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlt hd_cont.continuousOn ⟨hneg.le, by rw [hd0]; norm_num⟩
      exact hf1_deriv_ne s hs
  let F : ℝ → Euc2 → ℝ := fun t v => (1 - χ v) * t + χ v * f1 t
  have hF_fix (t : ℝ) (v : Euc2) (h : t ≤ r_lo ∨ r_top ≤ t ∨ 1 + ε_v ≤ ‖v‖ ^ 2) : F t v = t := by
    dsimp [F]; rcases h with h1 | h2 | h3
    · rw [hf1_fix t (Or.inl h1)]; ring
    · rw [hf1_fix t (Or.inr h2)]; ring
    · rw [hχ_zero v h3]; ring
  have hF_deriv_pos (t : ℝ) (v : Euc2) : 0 < deriv (fun s => F s v) t := by
    have hd : HasDerivAt (fun s => F s v) ((1 - χ v) * 1 + χ v * deriv f1 t) t :=
      ((hasDerivAt_id t).const_mul (1 - χ v)).add (((hf1_cd.differentiable (by simp) t).hasDerivAt).const_mul (χ v))
    rw [hd.deriv]
    rcases (hχ_mem v).1.eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · have h1 := (hχ_mem v).2; nlinarith [hf1_deriv_pos t]
  have hF_strictMono (v : Euc2) : StrictMono (fun s => F s v) := strictMono_of_deriv_pos fun t => hF_deriv_pos t v
  have hF_surj (v : Euc2) : Surjective (fun s => F s v) := fun y => by
    have hcont : Continuous (fun s => F s v) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul hf1_cd.continuous)
    have hlo : F (min r_lo y) v ≤ y := by rw [hF_fix _ _ (Or.inl (min_le_left _ _))]; exact min_le_right _ _
    have hhi : y ≤ F (max r_top y) v := by rw [hF_fix _ _ (Or.inr (Or.inl (le_max_left _ _)))]; exact le_max_right _ _
    have hle : min r_lo y ≤ max r_top y :=
      (min_le_left _ _).trans ((hrlo_lt.trans (hrmax_gt.trans hrtop_gt)).le.trans (le_max_left _ _))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let H : Euc4 → Euc4 := fun z =>
    let w := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    if ‖w‖ ≤ r_lo / 2 then z else euc2ProdToEuc4 ((F ‖w‖ v / ‖w‖) • w, v)
  have hH_eq_id_out (z : Euc4)
      (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ r_lo ∨ r_top ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 + ε_v ≤ ‖(euc4ToEuc2Prod z).2‖ ^ 2) :
      H z = z := by
    dsimp [H]; split_ifs with hle
    · rfl
    · have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      rw [hF_fix _ _ hz, div_self hpos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_norm (z : Euc4) : ‖(euc4ToEuc2Prod (H z)).1‖ = F ‖(euc4ToEuc2Prod z).1‖ (euc4ToEuc2Prod z).2 ∧
      (euc4ToEuc2Prod (H z)).2 = (euc4ToEuc2Prod z).2 := by
    dsimp [H]; split_ifs with hle
    · rw [hF_fix _ _ (Or.inl (by linarith))]; exact ⟨rfl, rfl⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; refine ⟨?_, rfl⟩
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hFpos : 0 < F ‖(euc4ToEuc2Prod z).1‖ (euc4ToEuc2Prod z).2 := by
        rw [← hF_fix 0 (euc4ToEuc2Prod z).2 (Or.inl hrlo_pos.le)]; exact hF_strictMono _ hpos
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hFpos.le hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hH_cd : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_lo
    · exact contDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt) fun q hq => hH_eq_id_out q (Or.inl hq.le))
    · have hpos : r_lo / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hev : H =ᶠ[𝓝 z] fun q =>
          euc2ProdToEuc4 ((F ‖(euc4ToEuc2Prod q).1‖ (euc4ToEuc2Prod q).2 / ‖(euc4ToEuc2Prod q).1‖) •
            (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2) := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hpos] with q hq
        have hq' : r_lo / 2 < ‖(euc4ToEuc2Prod q).1‖ := hq
        change (if ‖(euc4ToEuc2Prod q).1‖ ≤ r_lo / 2 then q else _) = _
        rw [ite_eq_right (not_le_of_gt hq')]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith))).comp z euc4FstCLM.contDiff.contDiffAt
      have hχq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => χ (euc4ToEuc2Prod q).2) z :=
        hχ_cd.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
      have hFq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => F ‖(euc4ToEuc2Prod q).1‖ (euc4ToEuc2Prod q).2) z :=
        ((contDiffAt_const.sub hχq_cd).mul hnorm_cd).add (hχq_cd.mul (hf1_cd.contDiffAt.comp z hnorm_cd))
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        (((hFq_cd.div hnorm_cd (by linarith)).smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
  have hH_inj : Injective H := fun z₁ z₂ hEq => by
    have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by rw [← (hH_norm z₁).2, ← (hH_norm z₂).2, hEq]
    have hnormEq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      have hn : F ‖(euc4ToEuc2Prod z₁).1‖ (euc4ToEuc2Prod z₁).2 = F ‖(euc4ToEuc2Prod z₂).1‖ (euc4ToEuc2Prod z₂).2 := by
        rw [← (hH_norm z₁).1, ← (hH_norm z₂).1, hEq]
      rw [h2] at hn; exact (hF_strictMono _).injective hn
    by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ r_lo / 2
    · simpa [H, hle, hnormEq ▸ hle] using hEq
    · have hpos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith
      have hFpos : 0 < F ‖(euc4ToEuc2Prod z₁).1‖ (euc4ToEuc2Prod z₁).2 := by
        rw [← hF_fix 0 (euc4ToEuc2Prod z₁).2 (Or.inl hrlo_pos.le)]; exact hF_strictMono _ hpos
      have h1 := congrArg (fun q => (euc4ToEuc2Prod q).1) hEq
      simp only [H, ite_eq_right hle, ite_eq_right (hnormEq ▸ hle), euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      rw [← hnormEq, ← h2] at h1
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext (smul_right_injective Euc2 (div_pos hFpos hpos).ne' h1) h2)
  have hH_surj : Surjective H := fun y => by
    let w := (euc4ToEuc2Prod y).1; let v := (euc4ToEuc2Prod y).2
    obtain ⟨t, ht⟩ := hF_surj v ‖w‖; dsimp only at ht
    have ht_nonneg : 0 ≤ t := by
      have h0 : F 0 v = 0 := hF_fix 0 v (Or.inl hrlo_pos.le)
      by_contra hneg; push Not at hneg
      have hlt := hF_strictMono v hneg; dsimp only at hlt; rw [h0] at hlt; linarith [norm_nonneg w]
    by_cases hw0 : ‖w‖ = 0
    · exact ⟨y, hH_eq_id_out y (Or.inl (by rw [show (euc4ToEuc2Prod y).1 = w from rfl, hw0]; exact hrlo_pos.le))⟩
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have ht_pos : 0 < t := by
        by_contra h0; have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht_nonneg
        rw [ht0, hF_fix 0 v (Or.inl hrlo_pos.le)] at ht; linarith
      let z : Euc4 := euc2ProdToEuc4 ((t / ‖w‖) • w, v)
      have hz_norm : ‖(euc4ToEuc2Prod z).1‖ = t := by
        simp only [z, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (div_nonneg ht_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
      refine ⟨z, ?_⟩
      by_cases hle : t ≤ r_lo / 2
      · have htw : t = ‖w‖ := (hF_fix t v (Or.inl (by linarith))) ▸ ht
        have hzy : z = y := by dsimp [z]; rw [htw, div_self hw_pos.ne', one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod y
        rw [hzy]; exact hH_eq_id_out y (Or.inl (by rw [← htw]; linarith))
      · change (if ‖(euc4ToEuc2Prod z).1‖ ≤ r_lo / 2 then z else _) = y
        rw [ite_eq_right (by rwa [hz_norm])]
        have hEq_z1 : (euc4ToEuc2Prod z).1 = (t / ‖w‖) • w := by dsimp [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hEq_z2 : (euc4ToEuc2Prod z).2 = v := by dsimp [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hz_norm, hEq_z2, ht, hEq_z1, smul_smul,
          show ‖w‖ / t * (t / ‖w‖) = 1 by field_simp [ht_pos.ne', hw_pos.ne'], one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hH_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ H z) := fun z => by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_lo
    · have hev : H =ᶠ[𝓝 z] id := Filter.eventually_of_mem
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt) fun q hq => hH_eq_id_out q (Or.inl hq.le)
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
    · have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hinj : Injective (fderiv ℝ H z) := fun d₁ d₂ hEq => by
        suffices h0 : ∀ d : Euc4, fderiv ℝ H z d = 0 → d = 0 from
          sub_eq_zero.mp (h0 (d₁ - d₂) (by rw [map_sub, hEq, sub_self]))
        intro d hd
        let w := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
        let dw := (euc4ToEuc2Prod d).1; let dv := (euc4ToEuc2Prod d).2
        have hdv : dv = 0 := by
          have h1 : fderiv ℝ (euc4SndCLM ∘ H) z d = 0 := by
            rw [fderiv_comp z euc4SndCLM.differentiableAt (hH_cd.differentiable (by simp) z)]; simp [hd]
          rw [show euc4SndCLM ∘ H = euc4SndCLM from funext fun q => (hH_norm q).2, euc4SndCLM.fderiv] at h1
          exact h1
        let γ : ℝ → Euc4 := fun t => z + t • d
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_snd (t : ℝ) : (euc4ToEuc2Prod (γ t)).2 = v := by
          change euc4SndCLM (z + t • d) = v; rw [map_add, map_smul]; change v + t • dv = v; rw [hdv, smul_zero, add_zero]
        have hγ_hd : HasDerivAt γ d 0 := by
          convert (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const d) using 1
          · funext t; rfl
          · simp
        have hHγ_hd : HasDerivAt (H ∘ γ) 0 0 := by
          have h1 := (hγ0.symm ▸ (hH_cd.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
          rwa [hγ0, hd] at h1
        have hFpos : 0 < F ‖w‖ v := by rw [← hF_fix 0 v (Or.inl hrlo_pos.le)]; exact hF_strictMono v hpos
        have hfstH_hd : HasDerivAt (fun t => (euc4ToEuc2Prod (H (γ t))).1) 0 0 := by
          convert euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hHγ_hd using 1
          · funext t; rfl
          · exact (map_zero euc4FstCLM).symm
        have hnormH_hd : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖) 0 0 := by
          have hsq : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2) 0 0 := by
            convert hfstH_hd.norm_sq using 1; simp
          have hposH : 0 < ‖(euc4ToEuc2Prod (H (γ 0))).1‖ ^ 2 := by rw [hγ0, (hH_norm z).1]; exact sq_pos_of_pos hFpos
          have hsqrt : HasDerivAt (fun t => Real.sqrt (‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2))
              ((1 / (2 * Real.sqrt (‖(euc4ToEuc2Prod (H (γ 0))).1‖ ^ 2))) * 0) 0 :=
            (Real.hasDerivAt_sqrt hposH.ne').comp 0 hsq
          have hEq : (fun t => Real.sqrt (‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2)) =
              fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖ := funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hEq, mul_zero] at hsqrt; exact hsqrt
        have hlin : HasDerivAt (fun t => (euc4ToEuc2Prod (γ t)).1) dw 0 :=
          euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_hd
        have hnormW_hd : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖) (inner ℝ w dw / ‖w‖) 0 := by
          have hsq : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2) (2 * inner ℝ w dw) 0 := by
            convert hlin.norm_sq using 1; rw [hγ0]
          have hsqrt : HasDerivAt (fun t => Real.sqrt (‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2))
              ((1 / (2 * Real.sqrt (‖(euc4ToEuc2Prod (γ 0)).1‖ ^ 2))) * (2 * inner ℝ w dw)) 0 :=
            (Real.hasDerivAt_sqrt (by rw [hγ0]; exact (sq_pos_of_pos hpos).ne')).comp 0 hsq
          have hEq : (fun t => Real.sqrt (‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2)) =
              fun t => ‖(euc4ToEuc2Prod (γ t)).1‖ := funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hEq, hγ0, Real.sqrt_sq hpos.le] at hsqrt
          convert hsqrt using 1
          change inner ℝ w dw / ‖w‖ = 1 / (2 * ‖w‖) * (2 * inner ℝ w dw)
          field_simp [hpos.ne']
        have hFcomp_hd : HasDerivAt (fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v)
            (deriv (fun s => F s v) ‖w‖ * (inner ℝ w dw / ‖w‖)) 0 := by
          have hFd : HasDerivAt (fun s => F s v) (deriv (fun s => F s v) ‖w‖) ‖(euc4ToEuc2Prod (γ 0)).1‖ := by
            rw [hγ0]
            exact (((contDiff_const.mul contDiff_id).add (contDiff_const.mul hf1_cd)).differentiable
              (by simp) ‖w‖).hasDerivAt
          exact hFd.comp 0 hnormW_hd
        rw [show (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖) = fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v from
          funext fun t => by rw [(hH_norm (γ t)).1, hγ_snd t]] at hnormH_hd
        have hinner0 : inner ℝ w dw = 0 :=
          (div_eq_zero_iff.mp ((mul_eq_zero.mp (hFcomp_hd.unique hnormH_hd)).resolve_left
            (hF_deriv_pos ‖w‖ v).ne')).resolve_right hpos.ne'
        have hscale_hd : HasDerivAt (fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) 0 0 := by
          convert hFcomp_hd.div hnormW_hd (by rw [hγ0]; exact hpos.ne') using 1; rw [hinner0]; ring
        have hprod_hd : HasDerivAt (fun t =>
            (F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) • (euc4ToEuc2Prod (γ t)).1)
            ((F ‖w‖ v / ‖w‖) • dw) 0 := by
          convert hscale_hd.smul hlin using 1; simp [hγ0, w]
        have hev_fst : (fun t => (F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) • (euc4ToEuc2Prod (γ t)).1) =ᶠ[𝓝 (0 : ℝ)]
            fun t => (euc4ToEuc2Prod (H (γ t))).1 := by
          have hcγ : Continuous (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖) :=
            euc4FstCLM.continuous.norm.comp (continuous_const.add (continuous_id.smul continuous_const))
          filter_upwards [(isOpen_lt continuous_const hcγ).mem_nhds (show r_lo / 2 < ‖(euc4ToEuc2Prod (γ 0)).1‖ by
            rw [hγ0]; linarith)] with t ht
          symm; change (euc4ToEuc2Prod (if ‖(euc4ToEuc2Prod (γ t)).1‖ ≤ r_lo / 2 then γ t else _)).1 = _
          rw [ite_eq_right (not_le_of_gt ht), euc4ToEuc2Prod_euc2ProdToEuc4, hγ_snd t]
        have hdw0 : dw = 0 := smul_right_injective Euc2 (div_pos hFpos hpos).ne'
          (by simpa using ((hfstH_hd.congr_of_eventuallyEq hev_fst).unique hprod_hd).symm)
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]; change euc2ProdToEuc4 (dw, dv) = 0
        rw [hdw0, hdv]; exact map_zero euc2ProdToEuc4CLM
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let H_equiv : Euc4 ≃ Euc4 := Equiv.ofBijective H ⟨hH_inj, hH_surj⟩
  let H_inv : Euc4 → Euc4 := H_equiv.symm
  have hHinv_left : ∀ z, H_inv (H z) = z := H_equiv.symm_apply_apply
  have hHinv_right : ∀ z, H (H_inv z) = z := H_equiv.apply_symm_apply
  have hHinv_cd : ContDiff ℝ ∞ H_inv := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := H_inv y; have hHx : H x = y := hHinv_right y
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H x)
      (LinearMap.ker_eq_bot.mpr (hH_bij_fd x).1) (LinearMap.range_eq_top.mpr (hH_bij_fd x).2)
    have hsf : HasStrictFDerivAt H (L : Euc4 →L[ℝ] Euc4) x := hH_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph H
    have hloc : H_inv =ᶠ[𝓝 y] loc.symm := Filter.eventually_of_mem
      (loc.open_target.mem_nhds (hHx ▸ loc.mapsTo hsf.mem_toOpenPartialHomeomorph_source))
      fun z hz => hH_inj ((hHinv_right z).trans (loc.right_inv hz).symm)
    exact (hHx ▸ hH_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)).congr_of_eventuallyEq hloc
  let K_supp : Set Euc4 :=
    {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_top ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 + ε_v}
  have hKsupp_cpt : IsCompact K_supp := by
    have hsub : K_supp ⊆ Metric.closedBall (0 : Euc4) 4 := by
      rintro z ⟨_, h2, h3⟩; rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        have := l4Seam_euc2ProdToEuc4_norm_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
      have : ε_v ≤ 1 / 2 := min_le_right _ _
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 4) ?_ hsub
    have hKeq : K_supp = {z : Euc4 | r_lo ≤ ‖euc4FstCLM z‖} ∩ {z : Euc4 | ‖euc4FstCLM z‖ ≤ r_top} ∩
        {z : Euc4 | ‖euc4SndCLM z‖ ^ 2 ≤ 1 + ε_v} := by
      ext z; simp only [K_supp, mem_inter_iff, mem_ofPred_eq]; exact and_assoc.symm
    rw [hKeq]
    exact ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      (isClosed_le euc4FstCLM.continuous.norm continuous_const)).inter
      (isClosed_le (euc4SndCLM.continuous.norm.pow 2) continuous_const)
  have hKsupp_sub_Wloc : K_supp ⊆ W_loc := fun z ⟨h1, h2, h3⟩ =>
    hBox_sub_Wloc z (by dsimp [r_lo] at h1; linarith) h2 (by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2])
  have hKsupp_sub_W : K_supp ⊆ W_open := fun z hz => (hKsupp_sub_Wloc hz).1
  have hH_maps_Ksupp : MapsTo H K_supp K_supp := fun z ⟨h1, h2, h3⟩ =>
    ⟨by rw [(hH_norm z).1]; have := (hF_strictMono (euc4ToEuc2Prod z).2).monotone h1
        rwa [hF_fix r_lo _ (Or.inl le_rfl)] at this,
     by rw [(hH_norm z).1]; have := (hF_strictMono (euc4ToEuc2Prod z).2).monotone h2
        rwa [hF_fix r_top _ (Or.inr (Or.inl le_rfl))] at this,
     by rw [(hH_norm z).2]; exact h3⟩
  have hHinv_eq_id_out (z : Euc4) (hz : z ∉ K_supp) : H_inv z = z := by
    have hHz : H z = z := hH_eq_id_out z (by by_contra hn; push Not at hn; exact hz ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩)
    exact (congrArg H_inv hHz).symm.trans (hHinv_left z)
  have hHinv_maps_Ksupp : MapsTo H_inv K_supp K_supp := fun z hz => by
    by_contra hnot
    have := hH_eq_id_out (H_inv z) (by by_contra hn; push Not at hn; exact hnot ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩)
    rw [hHinv_right z] at this; exact hnot (this ▸ hz)
  let Φ_fun : M → M := fun x => if x ∈ V_open then Ψ (H (Ψ_inv x)) else x
  let Φ_inv : M → M := fun x => if x ∈ V_open then Ψ (H_inv (Ψ_inv x)) else x
  have hΨ_maps_K : MapsTo Ψ K_supp V_open := fun z hz => hΨ_maps (hKsupp_sub_W hz)
  have hV_cl : IsClosed (Ψ '' K_supp) :=
    (hKsupp_cpt.image_of_continuousOn ((hΨ_cd.mono hWsub).continuousOn.mono hKsupp_sub_W)).isClosed
  have hΦ_out (x : M) (hx : x ∉ Ψ '' K_supp) : Φ_fun x = x := by
    dsimp [Φ_fun]; split_ifs with hV
    · have hnot : Ψ_inv x ∉ K_supp := fun hm => hx ⟨Ψ_inv x, hm, hΨ_right x hV⟩
      rw [hH_eq_id_out _ (by by_contra hn; push Not at hn; exact hnot ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩), hΨ_right x hV]
    · rfl
  have hΦinv_out (x : M) (hx : x ∉ Ψ '' K_supp) : Φ_inv x = x := by
    dsimp [Φ_inv]; split_ifs with hV
    · rw [hHinv_eq_id_out _ (fun hm => hx ⟨Ψ_inv x, hm, hΨ_right x hV⟩), hΨ_right x hV]
    · rfl
  have hH_maps_W : MapsTo H W_open W_open := fun z hz => by
    by_cases hK : z ∈ K_supp
    · exact hKsupp_sub_W (hH_maps_Ksupp hK)
    · rw [hH_eq_id_out z (by by_contra hn; push Not at hn; exact hK ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩)]; exact hz
  have hHinv_maps_W : MapsTo H_inv W_open W_open := fun z hz => by
    by_cases hK : z ∈ K_supp
    · exact hKsupp_sub_W (hHinv_maps_Ksupp hK)
    · rw [hHinv_eq_id_out z hK]; exact hz
  have hΦ_left (x : M) : Φ_inv (Φ_fun x) = x := by
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have h1 : Φ_fun (Ψ z) = Ψ (H z) := by
        dsimp [Φ_fun]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [h1]; dsimp [Φ_inv]
      rw [ite_eq_left (hΨ_maps_K (hH_maps_Ksupp hz)), hΨ_left _ (hKsupp_sub_W (hH_maps_Ksupp hz)), hHinv_left z]
    · rw [hΦ_out x hK, hΦinv_out x hK]
  have hΦ_right (x : M) : Φ_fun (Φ_inv x) = x := by
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have h1 : Φ_inv (Ψ z) = Ψ (H_inv z) := by
        dsimp [Φ_inv]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [h1]; dsimp [Φ_fun]
      rw [ite_eq_left (hΨ_maps_K (hHinv_maps_Ksupp hz)), hΨ_left _ (hKsupp_sub_W (hHinv_maps_Ksupp hz)), hHinv_right z]
    · rw [hΦinv_out x hK, hΦ_out x hK]
  have hΦ_smooth : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_fun := fun x => by
    by_cases hV : x ∈ V_open
    · exact (((hΨ_cd.mono hWsub).contMDiffAt (hWo.mem_nhds (hH_maps_W (hΨinv_maps hV)))).comp x
        (hH_cd.contMDiff.contMDiffAt.comp x (hΨinv_cd.contMDiffAt (hVo.mem_nhds hV)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds hV) fun y hy => by dsimp [Φ_fun]; rw [ite_eq_left hy])
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hV_cl.isOpen_compl.mem_nhds fun hm => hV (image_mono hKsupp_sub_W hm)) fun y hy => hΦ_out y hy)
  have hΦinv_smooth : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv := fun x => by
    by_cases hV : x ∈ V_open
    · exact (((hΨ_cd.mono hWsub).contMDiffAt (hWo.mem_nhds (hHinv_maps_W (hΨinv_maps hV)))).comp x
        (hHinv_cd.contMDiff.contMDiffAt.comp x (hΨinv_cd.contMDiffAt (hVo.mem_nhds hV)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds hV) fun y hy => by dsimp [Φ_inv]; rw [ite_eq_left hy])
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hV_cl.isOpen_compl.mem_nhds fun hm => hV (image_mono hKsupp_sub_W hm)) fun y hy => hΦinv_out y hy)
  let Φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := Φ_fun, invFun := Φ_inv, left_inv := hΦ_left, right_inv := hΦ_right,
          continuous_toFun := hΦ_smooth.continuous, continuous_invFun := hΦinv_smooth.continuous }
      contMDiff_fwd := hΦ_smooth, contMDiff_bwd := hΦinv_smooth }
  refine ⟨Φ, fun x hx => hΦ_out x (fun ⟨z, hz, hzx⟩ => hx (hzx ▸ (hKsupp_sub_Wloc hz).2)), ?_⟩
  rw [disjoint_left]
  rintro y ⟨x, hxK, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hlo, hhi, hv1⟩, rfl⟩, hyEq⟩
  let w : Euc2 := (Q.diskReparam l).symm u
  let z_tgt : Euc4 := euc2ProdToEuc4 (w, v)
  have hz_tgt_eq : Ψ z_tgt = S.baseMap (euc2ProdToEuc4 (u, v)) := by
    dsimp [Ψ, e, z_tgt]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, (Q.diskReparam l).apply_symm_apply]
  have hz_tgt_W : z_tgt ∈ W_open := hKW (by
    change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z_tgt).1‖ ∧ ‖(euc4ToEuc2Prod z_tgt).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z_tgt).2‖ ≤ 1
    dsimp [z_tgt]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith, hhi, hv1⟩)
  have hx_eq : x = Ψ (H_inv z_tgt) := by
    rw [← hΦ_left x, show Φ_fun x = Ψ z_tgt from hyEq.symm.trans hz_tgt_eq.symm]
    dsimp [Φ_inv]; rw [ite_eq_left (hΨ_maps hz_tgt_W), hΨ_left z_tgt hz_tgt_W]
  let z_src : Euc4 := H_inv z_tgt
  have hHz : H z_src = z_tgt := hHinv_right z_tgt
  have hv_src : (euc4ToEuc2Prod z_src).2 = v := by
    have := (hH_norm z_src).2; rw [hHz] at this; simpa [z_tgt] using this.symm
  have hw_src_eq : f1 ‖(euc4ToEuc2Prod z_src).1‖ = ‖w‖ := by
    have := (hH_norm z_src).1; rw [hHz, hv_src] at this; dsimp [F] at this
    rw [hχ_one v hv1] at this; simpa [z_tgt] using this.symm
  have hw_src_gt : r_max < ‖(euc4ToEuc2Prod z_src).1‖ := by
    by_contra hle; push Not at hle
    by_cases h1 : 1 / 2 - δ ≤ ‖(euc4ToEuc2Prod z_src).1‖
    · have := hf1_push _ h1 hle; rw [hw_src_eq] at this; linarith
    · push Not at h1
      have hmon := (strictMono_of_deriv_pos hf1_deriv_pos) h1
      have h2 := hf1_push (1 / 2 - δ) le_rfl hrmax_gt.le
      rw [hw_src_eq] at hmon; linarith
  have hw_src_le1 : ‖(euc4ToEuc2Prod z_src).1‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hfix := hf1_fix _ (Or.inr (hrtop_lt1.le.trans hgt.le))
    rw [hw_src_eq] at hfix; linarith
  exact hK_miss_top z_src hw_src_gt.le hw_src_le1 (hv_src.symm ▸ hv1) (hx_eq ▸ hxK)

end LocalizedRadialPush

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_localized_radialCollarPush
