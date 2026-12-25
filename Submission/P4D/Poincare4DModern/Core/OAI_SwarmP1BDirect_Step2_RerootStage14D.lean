import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_HeightDBody4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PunctureShrink4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FullGuardCollar4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 2A-0: Direct Torus-Preserving Stage-1 Re-Rooting (`OAI_SwarmP1BDirect_Step2_RerootStage14D`)

Constructs `p1bStep2_exists_rerooted_stage1_with_torus`: a re-rooted Stage-1 `SmoothModelSurfaceStage4D b`
with literal `baseMap := S.baseMap ∘ (H_c × id)`, literal `torusMap := S.torusMap`, literal
`basisA/basisB`, and puncture-collar compression keeping every `(15 / 8) * r_g` puncture collar
strictly disjoint from the dual patch `closedBall (Q.hitBase k) (Q.patchRadius k)`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private isCompact_modelPuncturedTorus4D from Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

section RerootStage1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Torus-preserving upgrade of `swarm_exists_rerooted_surface_stage` with direct `baseMap`
factorization `S'.baseMap (u, v) = (G_W k).stage1.baseMap (H_c u, v)` and puncture-collar
compression away from `Q.hitBase k + Q.patchRadius k • ClosedD2`. -/
theorem p1bStep2_exists_rerooted_stage1_with_torus
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ)
    (b : FramedDiskBoundary M OG.obstacleW)
    (hb : ∀ p : attachingRegion, b.map p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((1 / 2 - δ : ℝ) • p.1.1.1), p.1.2.1))) :
    ∃ (S' : SmoothModelSurfaceStage4D b)
      (hG : S'.toThickened.genus = (G_W k).stage1.toThickened.genus)
      (H_c : Euc2 ≃ₜ Euc2),
      S'.toThickened.thickening = swarmRerootedRootCarrier Q k (1 / 2 - δ) ∧
      (∀ u v : Euc2, S'.baseMap (euc2ProdToEuc4 (u, v)) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (H_c u, v))) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 →
        (∀ j : Fin (G_W k).stage1.toThickened.genus,
          punctureRadius (G_W k).stage1.toThickened.genus ≤ ‖u - punctureCenter (G_W k).stage1.toThickened.genus j‖) →
        ‖H_c u‖ ≤ 1 ∧ ∀ j : Fin (G_W k).stage1.toThickened.genus,
          punctureRadius (G_W k).stage1.toThickened.genus ≤ ‖H_c u - punctureCenter (G_W k).stage1.toThickened.genus j‖) ∧
      (∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
          (15 / 8 : ℝ) * punctureRadius (G_W k).stage1.toThickened.genus →
        ‖H_c u - punctureCenter (G_W k).stage1.toThickened.genus j‖ <
          ‖Q.hitBase k - punctureCenter (G_W k).stage1.toThickened.genus j‖ - Q.patchRadius k) ∧
      (∀ w : Euc2, ‖w - Q.hitBase k‖ ≤ Q.patchRadius k →
        ‖(Q.diskReparam k).symm w‖ < 1 / 2 - 2 * δ →
        ‖H_c.symm w‖ < 1 ∧
        ∀ j : Fin (G_W k).stage1.toThickened.genus,
          (15 / 8 : ℝ) * punctureRadius (G_W k).stage1.toThickened.genus <
            ‖H_c.symm w - punctureCenter (G_W k).stage1.toThickened.genus j‖) ∧
      (∀ j : Fin S'.toThickened.genus,
        S'.torusMap j '' modelPuncturedTorus4D =
          (G_W k).stage1.torusMap (j.cast hG) '' modelPuncturedTorus4D) ∧
      (∀ j p, (S'.toThickened.basisA (j.cast hG.symm)).map p = ((G_W k).stage1.toThickened.basisA j).map p) ∧
      (∀ j p, (S'.toThickened.basisB (j.cast hG.symm)).map p = ((G_W k).stage1.toThickened.basisB j).map p) := by
  classical
  let S := (G_W k).stage1
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let a := 1 / 2 - 2 * δ
  let s := 1 / 2 - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a, s]; linarith
  have hs : s < 1 := by dsimp [s]; linarith
  let d := Q.diskReparam k
  let c : Fin g → Euc2 := punctureCenter g
  let rad : ℝ := punctureRadius g
  have hr : 0 < rad := punctureRadius_pos hg
  obtain ⟨H_raw, hHr_cd, hHri_cd, hHr_fix, hHr_p, hHr_b, hHr_C, hHr_O⟩ :=
    swarm_exists_root_cut_reparam Q k hδ hδq hnew
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let gap_p : ℝ := Finset.univ.inf' hFin_ne fun j => ‖Q.hitBase k - c j‖ - rad - Q.patchRadius k
  have hgap_pos : 0 < gap_p := (Finset.lt_inf'_iff hFin_ne).mpr fun j _ => by
    linarith [Q.hit_avoids_punctures k j]
  let K_punc : Set Euc2 := ⋃ j : Fin g, closedBall (c j) rad
  have hKpunc_cpt : IsCompact K_punc := isCompact_iUnion fun j => isCompact_closedBall _ _
  let O_cut : Set Euc2 := {u : Euc2 | ‖d.symm u‖ < a}
  have hOcut_open : IsOpen O_cut := isOpen_lt d.symm.continuous.norm continuous_const
  have hKpunc_sub : K_punc ⊆ O_cut := by
    rintro u hu; obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact hnew j (d.symm u) (by simpa [d, dist_eq_norm] using mem_closedBall.mp hj)
  obtain ⟨η_p, hηp_pos, hηp_sub⟩ := hKpunc_cpt.exists_thickening_subset_open hOcut_open hKpunc_sub
  let ε_buf : ℝ := min (min ((1 / 32 : ℝ) * rad) (gap_p / 2)) (η_p / 2)
  have hεb_pos : 0 < ε_buf := lt_min (lt_min (by positivity) (half_pos hgap_pos)) (half_pos hηp_pos)
  have hεb_lt16 : ε_buf < (1 / 16 : ℝ) * rad :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hεb_gap (j : Fin g) : rad + ε_buf + Q.patchRadius k < ‖Q.hitBase k - c j‖ := by
    have h1 : ε_buf ≤ gap_p / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : gap_p ≤ ‖Q.hitBase k - c j‖ - rad - Q.patchRadius k := Finset.inf'_le _ (Finset.mem_univ j)
    linarith
  have hεb_cut (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ ≤ rad + ε_buf) : ‖d.symm u‖ < a := by
    by_cases hle : ‖u - c j‖ ≤ rad
    · exact hKpunc_sub (mem_iUnion.mpr ⟨j, mem_closedBall.mpr (by rwa [dist_eq_norm])⟩)
    · push Not at hle
      have hpos : 0 < ‖u - c j‖ := hr.trans hle
      let u₀ : Euc2 := c j + (rad / ‖u - c j‖) • (u - c j)
      have hu₀_mem : u₀ ∈ K_punc := mem_iUnion.mpr ⟨j, mem_closedBall.mpr (by
        rw [dist_eq_norm]; dsimp [u₀]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le),
          div_mul_cancel₀ _ hpos.ne'])⟩
      have hdist : dist u u₀ < η_p := by
        rw [dist_eq_norm]
        have hsub : u - u₀ = (1 - rad / ‖u - c j‖) • (u - c j) := by
          dsimp [u₀]; rw [sub_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hle.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        have : ε_buf ≤ η_p / 2 := min_le_right _ _
        linarith
      exact hηp_sub (mem_thickening_iff.mpr ⟨u₀, hu₀_mem, hdist⟩)
  obtain ⟨H_s, hHs_cd, hHsi_cd, _, hHs_half, hHs_p, hHs_shrink, hHs_C, hHs_O⟩ :=
    p1bStep2_punctureShrink_reparam hg hεb_pos hεb_lt16
  let H : Euc2 ≃ₜ Euc2 := H_s.trans H_raw
  have hHcd : ContDiff ℝ ∞ (H : Euc2 → Euc2) := hHr_cd.comp hHs_cd
  have hHicd : ContDiff ℝ ∞ (H.symm : Euc2 → Euc2) := hHsi_cd.comp hHri_cd
  have hHp (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ ≤ rad) : H u = u ∧ H.symm u = u := by
    refine ⟨?_, ?_⟩
    · change H_raw (H_s u) = u; rw [(hHs_p j u hu).1, (hHr_p j u hu).1]
    · change H_s.symm (H_raw.symm u) = u; rw [(hHr_p j u hu).2, (hHs_p j u hu).2]
  have hHb (u : Euc2) (hu : u ∈ BoundaryS1) : H u = d (s • u) := by
    change H_raw (H_s u) = d (s • u)
    rw [(hHs_half u (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)).1]; exact hHr_b u hu
  have hHC : H '' ClosedD2 = d '' closedBall 0 s := by
    change (H_raw ∘ H_s) '' ClosedD2 = _; rw [image_comp, hHs_C, hHr_C]
  have hHO : H '' OpenD2 = d '' ball 0 s := by
    change (H_raw ∘ H_s) '' OpenD2 = _; rw [image_comp, hHs_O, hHr_O]
  have hH_shrink (j : Fin g) (u : Euc2) (hu : ‖u - c j‖ ≤ (15 / 8 : ℝ) * rad) :
      ‖H u - c j‖ ≤ rad + ε_buf := by
    have h1 := hHs_shrink j u hu
    change ‖H_raw (H_s u) - c j‖ ≤ rad + ε_buf
    rwa [(hHr_fix (H_s u) (hεb_cut j (H_s u) h1).le).1]
  have hH_patch_far (w : Euc2) (hw : ‖w - Q.hitBase k‖ ≤ Q.patchRadius k) (hdw : ‖d.symm w‖ < a) :
      ‖H.symm w‖ < 1 ∧ ∀ j : Fin g, (15 / 8 : ℝ) * rad < ‖H.symm w - c j‖ := by
    have hmemO : w ∈ H '' OpenD2 := by
      rw [hHO]; exact ⟨d.symm w, mem_ball_zero_iff.mpr (by linarith), d.apply_symm_apply w⟩
    obtain ⟨v, hvO, hvEq⟩ := hmemO
    have hsym_eq : H.symm w = v := H.injective ((H.apply_symm_apply w).trans hvEq.symm)
    refine ⟨hsym_eq ▸ mem_ball_zero_iff.mp hvO, fun j => ?_⟩
    by_contra! hle
    have h1 := hH_shrink j (H.symm w) hle
    rw [H.apply_symm_apply] at h1
    have htri : ‖Q.hitBase k - c j‖ ≤ ‖w - c j‖ + ‖w - Q.hitBase k‖ := by
      have he : Q.hitBase k - c j = (w - c j) - (w - Q.hitBase k) := by abel
      calc ‖Q.hitBase k - c j‖ = ‖(w - c j) - (w - Q.hitBase k)‖ := congrArg norm he
        _ ≤ ‖w - c j‖ + ‖w - Q.hitBase k‖ := norm_sub_le _ _
    linarith [hεb_gap j]
  have hdO : d '' OpenD2 = OpenD2 := by
    have hi := d.image_interior ClosedD2
    rw [Q.diskReparam_closed k, interior_closedBall _ (by norm_num)] at hi
    simpa [interior_closedBall] using hi
  have hHCsub : H '' ClosedD2 ⊆ ClosedD2 := by
    rw [hHC, ← Q.diskReparam_closed k]; exact image_mono (closedBall_subset_closedBall hs.le)
  have hHOsub : H '' OpenD2 ⊆ OpenD2 := by
    rw [hHO, ← hdO]; exact image_mono (ball_subset_ball hs.le)
  have hCut (u : Euc2) : u ∈ H '' ClosedD2 ↔ ‖d.symm u‖ ≤ s := by
    rw [hHC]; constructor
    · rintro ⟨v, hv, rfl⟩; rw [d.symm_apply_apply]; exact mem_closedBall_zero_iff.mp hv
    · intro hu; exact ⟨d.symm u, mem_closedBall_zero_iff.mpr hu, d.apply_symm_apply u⟩
  have hCutO (u : Euc2) : u ∈ H '' OpenD2 ↔ ‖d.symm u‖ < s := by
    rw [hHO]; constructor
    · rintro ⟨v, hv, rfl⟩; rw [d.symm_apply_apply]; exact mem_ball_zero_iff.mp hv
    · intro hu; exact ⟨d.symm u, mem_ball_zero_iff.mpr hu, d.apply_symm_apply u⟩
  have hHpunc (j : Fin g) (u : Euc2) : rad ≤ ‖H u - c j‖ ↔ rad ≤ ‖u - c j‖ := by
    constructor
    · intro h; by_contra! hlt; rw [(hHp j u hlt.le).1] at h; linarith
    · intro h; by_contra! hlt
      have hh := (hHp j (H u) hlt.le).2; rw [H.symm_apply_apply] at hh; rw [← hh] at hlt; linarith
  have hHpunc_lt (j : Fin g) (u : Euc2) : rad < ‖H u - c j‖ ↔ rad < ‖u - c j‖ := by
    constructor
    · intro h; by_contra! hle; rw [(hHp j u hle).1] at h; linarith
    · intro h; by_contra! hle
      have hh := (hHp j (H u) hle).2; rw [H.symm_apply_apply] at hh; rw [← hh] at hle; linarith
  let L : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let I : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (H.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hIL : LeftInverse I L := fun z => by
    simp only [I, L, euc4ToEuc2Prod_euc2ProdToEuc4, H.symm_apply_apply]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hLcd : ContDiff ℝ ∞ L := euc2ProdToEuc4CLM.contDiff.comp
    ((hHcd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hIcd : ContDiff ℝ ∞ I := euc2ProdToEuc4CLM.contDiff.comp
    ((hHicd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hLbij (x : Euc4) : Function.Bijective (fderiv ℝ L x) := by
    have hder : fderiv ℝ I (L x) ∘L fderiv ℝ L x = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp x (hIcd.differentiable (by simp) _) (hLcd.differentiable (by simp) _)]
      rw [show I ∘ L = id from funext hIL, fderiv_id]
    have hi : Function.Injective (fderiv ℝ L x) := fun u v he => by
      have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f u) hder
      have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v) hder
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, he, h2]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let F := S.baseMap ∘ L
  let UF := L ⁻¹' S.baseOpenDom
  have hUF : IsOpen UF := S.isOpen_baseOpenDom.preimage hLcd.continuous
  have hFcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF :=
    S.contMDiffOn_baseMap.comp hLcd.contMDiff.contMDiffOn (fun _ hx => hx)
  have hFbij (x : Euc4) (hx : x ∈ UF) : Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x) := by
    have hdiff : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (L x)) ∘ S.baseMap) (L x) := by
      have h1 := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.baseMap (L x))) (S.baseMap (L x)) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (L x)) ∘ S.baseMap) ∘ L) x)
    rw [fderiv_comp x hdiff (hLcd.differentiable (by simp) _)]
    exact (S.bij_fderiv_baseMap _ hx).comp (hLbij x)
  let PD := puncturedDiscBase g hg
  let Cut : Set StandardHandle := PD ∩ {p : StandardHandle | ‖d.symm p.1.1‖ ≤ s}
  have hLimage : L '' (handleToEuc4 '' PD) = handleToEuc4 '' Cut := by
    ext x; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hHmem : H p.1.1 ∈ H '' ClosedD2 := mem_image_of_mem _ p.1.2
      exact ⟨(⟨H p.1.1, hHCsub hHmem⟩, p.2), ⟨fun j => (hHpunc j _).mpr (hp j), (hCut _).mp hHmem⟩, by simp [L, handleToEuc4]⟩
    · rintro ⟨q, ⟨hq, hqcut⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := (hCut _).mpr hqcut
      exact ⟨_, ⟨(⟨u, hu⟩, q.2), fun j => (hHpunc j u).mp (he.symm ▸ hq j), rfl⟩, by simp [L, handleToEuc4, he]⟩
  have hFimage : F '' (handleToEuc4 '' PD) = S.baseMap '' (handleToEuc4 '' Cut) := by
    rw [show F = S.baseMap ∘ L from rfl, image_comp, hLimage]
  have hLsub : MapsTo L (handleToEuc4 '' PD) (handleToEuc4 '' PD) := fun _ hx =>
    image_mono inter_subset_left (hLimage ▸ mem_image_of_mem _ hx)
  have hFdom : handleToEuc4 '' PD ⊆ UF := fun _ hx => S.base_subset_dom (hLsub hx)
  have hFinj : InjOn F (handleToEuc4 '' PD) := fun _ hx _ hy he => hIL.injective (S.injOn_base (hLsub hx) (hLsub hy) he)
  have hSeamFix (j : Fin g) (p : StandardHandle) (hp : p ∈ punctureSeam g j) :
      F (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := by
    simp only [F, Function.comp_apply, L, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, (hHp j _ hp.le).1]
  have hSeamCut (j : Fin g) : punctureSeam g j ⊆ Cut := fun p hp =>
    ⟨punctureSeam_subset_puncturedDiscBase hg j hp, (hnew j (d.symm p.1.1) (by simpa [d] using hp.le)).le.trans has.le⟩
  have hInter (j : Fin g) :
      (F '' (handleToEuc4 '' PD)) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        F '' (handleToEuc4 '' punctureSeam g j) := by
    have hSeamEq : F '' (handleToEuc4 '' punctureSeam g j) = S.baseMap '' (handleToEuc4 '' punctureSeam g j) :=
      image_congr (by rintro _ ⟨p, hp, rfl⟩; exact hSeamFix j p hp)
    rw [hSeamEq, hFimage]
    refine Subset.antisymm (by rw [← S.base_inter_torus j]; exact inter_subset_inter_left _ (image_mono (image_mono inter_subset_left)))
      (fun x hx => ⟨image_mono (image_mono (hSeamCut j)) hx, ((S.base_inter_torus j).symm ▸ hx).2⟩)
  let OuterCut : Set M := S.baseMap '' (handleToEuc4 '' (PD ∩ {p : StandardHandle | s ≤ ‖d.symm p.1.1‖}))
  have hOuterClosed : IsClosed OuterCut := by
    have hcl : IsClosed {p : StandardHandle | s ≤ ‖d.symm p.1.1‖} :=
      isClosed_le continuous_const (d.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm
    exact (((isCompact_puncturedDiscBase g hg).inter_right hcl).image
      (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S.base_subset_dom)) |>.isClosed
  let thickSet : Set M := F '' (handleToEuc4 '' PD) ∪ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D
  have hthick_sub : thickSet ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact union_subset_union (hFimage ▸ image_mono (image_mono inter_subset_left)) Subset.rfl
  have hthick_cpt : IsCompact thickSet :=
    (((isCompact_puncturedDiscBase g hg).image (continuous_euc2ProdToEuc4.comp
      (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
      (hFcd.continuousOn.mono hFdom)).union
    (isCompact_iUnion fun j => isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j)))
  let intSet' : Set M := S.toThickened.intSet \ OuterCut
  have hint_eq : intSet' =
      F '' (handleToEuc4 '' (handleInterior ∩ {p : StandardHandle | ∀ j : Fin g, rad < ‖p.1.1 - c j‖})) ∪
      (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt) ∪
      (⋃ j : Fin g, F '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2}))) := by
    ext y; constructor
    · rintro ⟨hy, hnot⟩
      rw [S.intSet_eq] at hy
      rcases hy with (⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩, rfl⟩ | ht) | hs_mem
      · have hlt : ‖d.symm q.1.1‖ < s := by
          by_contra! hge; exact hnot ⟨_, ⟨q, ⟨fun l => (hq3 l).le, hge⟩, rfl⟩, rfl⟩
        obtain ⟨u, huO, huEq⟩ := (hCutO q.1.1).mpr hlt
        let p : StandardHandle := (⟨u, Metric.ball_subset_closedBall huO⟩, q.2)
        refine Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨huO, hq2⟩, fun l => (hHpunc_lt l u).mp (huEq.symm ▸ hq3 l)⟩, rfl⟩, ?_⟩)
        simp [F, L, handleToEuc4, p, huEq]
      · exact Or.inl (Or.inr ht)
      · obtain ⟨j, _, ⟨q, ⟨hq, hv⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hs_mem
        exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 q, ⟨q, ⟨hq, hv⟩, rfl⟩, hSeamFix j q hq⟩)
    · rintro ((⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩, rfl⟩ | ht) | hs_mem)
      · have hHO_p : H p.1.1 ∈ H '' OpenD2 := mem_image_of_mem _ hp1
        let q : StandardHandle := (⟨H p.1.1, Metric.ball_subset_closedBall (hHOsub hHO_p)⟩, p.2)
        refine ⟨S.intSet_eq ▸ Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨⟨hHOsub hHO_p, hp2⟩,
          fun l => (hHpunc_lt l _).mpr (hp3 l)⟩, rfl⟩, by simp [F, L, handleToEuc4, q]⟩), ?_⟩
        rintro ⟨_, ⟨z, ⟨hz, hzs⟩, rfl⟩, hEq⟩
        have hEq4 := S.injOn_base ⟨z, hz, rfl⟩ ⟨q, fun l => ((hHpunc_lt l _).mpr (hp3 l)).le, rfl⟩
          (hEq.trans (by simp [F, L, handleToEuc4, q]))
        have hz1 : z.1.1 = H p.1.1 := by simpa [handleToEuc4, q] using congrArg (fun x => (euc4ToEuc2Prod x).1) hEq4
        have hlt : ‖d.symm (H p.1.1)‖ < s := (hCutO _).mp hHO_p
        have hzs' : s ≤ ‖d.symm z.1.1‖ := hzs
        rw [hz1] at hzs'; linarith
      · refine ⟨S.intSet_eq ▸ Or.inl (Or.inr ht), ?_⟩
        rintro ⟨_, ⟨z, ⟨hz, hzs⟩, rfl⟩, hEq⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        have htor : S.baseMap (handleToEuc4 z) ∈ S.torusMap j '' modelPuncturedTorus4D := by
          rcases hj with ⟨_, ⟨⟨θφ, v⟩, ⟨h1, _⟩, rfl⟩, hE⟩
          exact ⟨_, ⟨(θφ, v), ⟨torusPuncturedInt2D_subset h1, trivial⟩, rfl⟩, hE.trans hEq.symm⟩
        have hinter : S.baseMap (handleToEuc4 z) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) := by
          rw [← S.base_inter_torus j]; exact ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, htor⟩
        obtain ⟨_, ⟨q, hq, rfl⟩, hEq2⟩ := hinter
        have hz1 : q.1.1 = z.1.1 := by
          have := S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hg j hq, rfl⟩ ⟨z, hz, rfl⟩ hEq2
          simpa [handleToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) this
        have hlt := hnew j (d.symm z.1.1) (by simpa [d, ← hz1] using hq.le)
        have hzs' : s ≤ ‖d.symm z.1.1‖ := hzs
        dsimp only [s] at hzs'; linarith
      · obtain ⟨j, _, ⟨q, ⟨hq, hv⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hs_mem
        rw [hSeamFix j q hq]
        refine ⟨S.intSet_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 q, ⟨q, ⟨hq, hv⟩, rfl⟩, rfl⟩), ?_⟩
        rintro ⟨_, ⟨z, ⟨hz, hzs⟩, rfl⟩, hEq⟩
        have hz1 : z.1.1 = q.1.1 := by
          have := S.injOn_base ⟨z, hz, rfl⟩ ⟨q, punctureSeam_subset_puncturedDiscBase hg j hq, rfl⟩ hEq
          simpa [handleToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) this
        have hlt := hnew j (d.symm q.1.1) (by simpa [d] using hq.le)
        have hzs' : s ≤ ‖d.symm z.1.1‖ := hzs
        rw [hz1] at hzs'; dsimp only [s] at hzs'; linarith
  let coreSet' : Set M :=
    F '' (handleToEuc4 '' (PD ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
      ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore
  have hcore_sub_S : coreSet' ⊆ S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]
    refine union_subset_union ?_ Subset.rfl
    rintro _ ⟨_, ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩
    let q : StandardHandle := (⟨H p.1.1, hHCsub (mem_image_of_mem _ p.1.2)⟩, p.2)
    exact ⟨handleToEuc4 q, ⟨q, ⟨fun j => (hHpunc j _).mpr (hp j), hv⟩, rfl⟩, by simp [F, L, handleToEuc4, q]⟩
  have hcore_cpt : IsCompact coreSet' := by
    have hc1 : IsCompact (F '' (handleToEuc4 '' (PD ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))) :=
      (((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
        (hFcd.continuousOn.mono ((image_mono inter_subset_left).trans hFdom))
    have hCoreT_eq : (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore) =
        S.toThickened.coreSurface ∩ (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D) := by
      ext y; constructor
      · intro hy; obtain ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion.mp hy
        exact ⟨S.coreSurface_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩),
          mem_iUnion.mpr ⟨j, _, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩⟩
      · rintro ⟨hc, ht⟩
        rw [S.coreSurface_eq] at hc
        rcases hc with hb | htc
        · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
          obtain ⟨_, ⟨p, hp, rfl⟩, hEq⟩ := hb
          have hmem : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) := by
            rw [← S.base_inter_torus j]; exact ⟨⟨_, ⟨p, hp.1, rfl⟩, rfl⟩, hEq ▸ hj⟩
          obtain ⟨_, ⟨z, hz, rfl⟩, hEq2⟩ := hmem
          have hzp := S.injOn_base ⟨z, punctureSeam_subset_puncturedDiscBase hg j hz, rfl⟩ ⟨p, hp.1, rfl⟩ hEq2
          have hz2 : (z.2 : Euc2) = 0 := by
            have h := congrArg (fun x => (euc4ToEuc2Prod x).2) hzp
            have hp2 : (p.2 : Euc2) = 0 := hp.2
            simpa [handleToEuc4, hp2] using h
          let u_z : Euc2 := rad⁻¹ • (z.1.1 - c j)
          have huz_n : ‖u_z‖ = 1 := by
            dsimp [u_z]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
              show ‖z.1.1 - c j‖ = rad from hz, inv_mul_cancel₀ hr.ne']
          let p_att : attachingRegion := ⟨(⟨u_z, mem_closedBall_zero_iff.mpr huz_n.le⟩, z.2), mem_sphere_zero_iff_norm.mpr huz_n⟩
          have hz_eq : punctureSeamMap g hg j p_att = z := by
            apply Prod.ext <;> apply Subtype.ext
            · change c j + rad • u_z = z.1.1; dsimp [u_z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
            · rfl
          refine mem_iUnion.mpr ⟨j, torusThickMap (S.seamParam j ⟨u_z, mem_sphere_zero_iff_norm.mpr huz_n⟩).1.1.1
            (S.seamParam j ⟨u_z, mem_sphere_zero_iff_norm.mpr huz_n⟩).1.2.1 0,
            ⟨(S.seamParam j ⟨u_z, mem_sphere_zero_iff_norm.mpr huz_n⟩).1,
              le_of_eq (S.seamParam j ⟨u_z, mem_sphere_zero_iff_norm.mpr huz_n⟩).2.symm, rfl⟩, ?_⟩
          have hgl := S.seam_glue j p_att
          rw [hz_eq, hEq2, hEq] at hgl
          simpa [p_att, hz2] using hgl.symm
        · exact htc
    have hc2 : IsCompact (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore) := by
      rw [hCoreT_eq]
      exact S.toThickened.isCompact_coreSurface.inter_right (isCompact_iUnion fun j =>
        isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))).isClosed
    exact hc1.union hc2
  have hagrees_b (p : attachingRegion) : F (handleToEuc4 p.1) = b.map p := by
    rw [hb]; simp only [F, Function.comp_apply, L, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hHb _ p.2]; rfl
  have hPD_bdy (p : attachingRegion) : p.1 ∈ PD := fun j => by
    have h1 := norm_sub_norm_le p.1.1.1 (c j)
    have h2 := punctureCenter_norm_add_radius_lt_quarter hg j
    rw [mem_sphere_zero_iff_norm.mp p.2] at h1; change rad ≤ ‖p.1.1.1 - c j‖; linarith
  let T' : ThickenedSurface4D b :=
    { genus := g, thickening := thickSet, isCompact_thickening := hthick_cpt,
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick_sub,
      bdry_subset := by rintro _ ⟨p, rfl⟩; exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, hPD_bdy p, rfl⟩, hagrees_b p⟩,
      intSet := intSet', isOpen_intSet := S.toThickened.isOpen_intSet.sdiff hOuterClosed,
      intSet_subset := by
        rw [hint_eq]
        refine union_subset (union_subset ?_ ?_) ?_
        · exact (image_mono (image_mono (show handleInterior ∩
            {p : StandardHandle | ∀ j : Fin g, rad < ‖p.1.1 - c j‖} ⊆ PD from
              fun p hp j => (hp.2 j).le))).trans subset_union_left
        · exact (iUnion_mono fun j => image_mono (show modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D from by
            rintro _ ⟨q, ⟨h1, _⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset h1, trivial⟩, rfl⟩)).trans subset_union_right
        · exact (iUnion_subset fun j => image_mono (image_mono (by
          exact fun p hp =>
            punctureSeam_subset_puncturedDiscBase hg j hp.1))).trans subset_union_left,
      coreSurface := coreSet', isCompact_coreSurface := hcore_cpt,
      coreSurface_subset := union_subset_union (image_mono (image_mono inter_subset_left))
        (iUnion_mono fun j => image_mono (show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)),
      isSmooth2DTrace_core := isSmooth2DTrace_mono hcore_sub_S S.toThickened.isSmooth2DTrace_core,
      core_bdry_subset := by
        rintro _ ⟨z, _, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, ⟨hPD_bdy p, rfl⟩, rfl⟩, hagrees_b p⟩,
      basisA := S.toThickened.basisA, basisB := S.toThickened.basisB,
      basisA_subset := fun j => ((S.basisA_subset_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right),
      basisB_subset := fun j => ((S.basisB_subset_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right),
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S' : SmoothModelSurfaceStage4D b :=
    { toThickened := T', genus_pos := hg, baseMap := F, baseOpenDom := UF, isOpen_baseOpenDom := hUF,
      contMDiffOn_baseMap := hFcd, bij_fderiv_baseMap := hFbij, base_subset_dom := hFdom,
      injOn_base := hFinj, agrees_b := hagrees_b,
      torusMap := S.torusMap, torusOpenDom := S.torusOpenDom, isOpen_torusOpenDom := S.isOpen_torusOpenDom,
      contMDiffOn_torusMap := S.contMDiffOn_torusMap, bij_fderiv_torusMap := S.bij_fderiv_torusMap,
      torus_subset_dom := S.torus_subset_dom, injOn_torus := S.injOn_torus,
      torus_pw_disjoint := S.torus_pw_disjoint, seamParam := S.seamParam,
      seam_glue := fun j p => by
        rw [hSeamFix j _ (by
          change ‖c j + rad • p.1.1.1 - c j‖ = rad
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp p.2, mul_one])]
        exact S.seam_glue j p,
      base_inter_torus := hInter, thickening_eq := rfl, intSet_eq := hint_eq, coreSurface_eq := rfl,
      basisA_subset_bdry := fun j x hx => ⟨(S.basisA_subset_bdry j hx).1, fun hi => (S.basisA_subset_bdry j hx).2 hi.1⟩,
      basisB_subset_bdry := fun j x hx => ⟨(S.basisB_subset_bdry j hx).1, fun hi => (S.basisB_subset_bdry j hx).2 hi.1⟩,
      basisA_eq := S.basisA_eq, basisB_eq := S.basisB_eq }
  refine ⟨S', rfl, H, ?_, fun u v => by simp [S', F, L, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl,
    fun u hu1 hup => ⟨mem_closedBall_zero_iff.mp (hHCsub (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hu1))),
      fun j => (hHpunc j u).mpr (hup j)⟩,
    fun j u hu => by linarith [hH_shrink j u hu, hεb_gap j], hH_patch_far,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  change F '' (handleToEuc4 '' PD) ∪ _ = _
  rw [hFimage]; rfl

end RerootStage1

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_exists_rerooted_stage1_with_torus
