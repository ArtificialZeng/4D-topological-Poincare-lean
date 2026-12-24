import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_StageTubeHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4B2b: OAI `FramedSurface` → `SmoothModelSurfaceStage4D` Bridge

Constructs the genuine geometric bridge `p1bStep3_oaiStage_to_smoothModelSurface` from any
positive-genus OAI `FramedSurface` embedded via a smooth injective regular map
`Φ : W ⊆ complexTwoSpace → M` into a literal `SmoothModelSurfaceStage4D b` (with exact
`basisA`/`basisB` matching `C.outletChart p_j (.first/.second) 1 ∘ p1bStep3_polarCollarMap`,
full carrier control inside `Φ '' (r.chart '' (C.surface ×ˢ closedBall 0 (2 * ρ_base)))`,
and exact torus normal-radius bound `≤ ρ_base / 8`!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

set_option maxHeartbeats 1600000 in
/-- **Universal OAI `FramedSurface` → `SmoothModelSurfaceStage4D` Bridge**:
Converts ANY positive-genus OAI `FramedSurface` `r` embedded in `M` via a smooth injective regular
map `Φ : W ⊆ complexTwoSpace → M` (`r.image ⊆ W`, `Disjoint (Φ '' W) K`) into a literal
`SmoothModelSurfaceStage4D b` (for ANY `b : FramedDiskBoundary M K` agreeing with the outer collar
formula on `attachingRegion`), preserving all `g` handles with exact `basisA`/`basisB` matching
`C.outletChart p_j (.first/.second) 1 ∘ p1bStep3_polarCollarMap`, keeping the entire thickening
inside `Φ '' (r.chart '' (r.sites.surface ×ˢ closedBall 0 (2 * ρ_base)))`, and enforcing normal
radius `≤ ρ_base / 8` on every handle torus! -/
theorem p1bStep3_oaiStage_to_smoothModelSurface
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r : FramedSurface) (hne : r.sites.sites.Nonempty)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr_W : r.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η) :
    ∃ (ρ_max ρ_tube : ℝ), 0 < ρ_max ∧ 0 < ρ_tube ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          letI : Fintype r.sites.sites := r.sites.finite.fintype
          ∃ (e : Fin (Fintype.card r.sites.sites) ≃ r.sites.sites)
            (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = Fintype.card r.sites.sites),
            let ρ_tor := ρ_base / 8
            let lam_tor := 2 * Real.pi * ρ_tor
            S.toThickened.thickening ⊆ Φ '' W ∧
            S.toThickened.thickening ⊆ Φ '' (r.chart '' (r.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∧
            (∀ y ∈ S.toThickened.thickening,
              y ∈ Φ '' (r.chart '' ((r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
                ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ j : Fin S.toThickened.genus,
              S.torusMap j '' modelPuncturedTorus4D ⊆
                Φ '' (r.chart '' ((⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ
                  closedBall (0 : ℂ) (2 * ρ_base)))) ∧
            (∀ (j : Fin (Fintype.card r.sites.sites)) (t : twoTorus) (w : ℂ),
              t ∈ puncturedTorus →
              Φ (r.chart (r.sites.torusInclusion (e j).1 t, w)) ∈ S.toThickened.thickening →
              ‖w‖ < ρ_tube → ‖w‖ ≤ ρ_tor) ∧
            (∀ (j : Fin (Fintype.card r.sites.sites)) (η_next : ℝ), 0 < η_next →
              ∀ p : attachingRegion,
                let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam_tor
                  (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
                (S.toThickened.basisA (j.cast hG.symm)).map p =
                  Φ (r.chart (r.sites.outletChart (e j).1 .first 1
                    (p1bStep3_polarCollarMap η_next ρ_tor sgn (euc2ProdToEuc4 (u', p.1.2.1))))) ∧
                (S.toThickened.basisB (j.cast hG.symm)).map p =
                  Φ (r.chart (r.sites.outletChart (e j).1 .second 1
                    (p1bStep3_polarCollarMap η_next ρ_tor (-sgn) (euc2ProdToEuc4 (u', p.1.2.1)))))) ∧
            (∀ (j : Fin (Fintype.card r.sites.sites)) (z : Euc4),
              S.torusMap (j.cast hG.symm) z =
                Φ (r.chart (Prod.map (r.sites.torusInclusion (e j).1) id
                  (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z)))) ∧
            (∃ η_col : ℝ, 0 < η_col ∧ η_col ≤ η / 2 ∧
              ∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
                S.baseMap (handleToEuc4 p) =
                  Φ (r.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
              ∃ u' : ClosedD2,
                (∀ j : Fin (Fintype.card r.sites.sites), (e j).1.radius ≤ ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖) ∧
                S.baseMap (handleToEuc4 p) =
                  Φ (r.chart (r.sites.thickenedBase (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', p.2))))))) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let C := r.sites
  let _instF : Fintype C.sites := C.finite.fintype
  let g := Fintype.card C.sites
  have hg : 1 ≤ g := by
    have : Nonempty C.sites := hne.to_subtype
    exact Fintype.card_pos
  let e : Fin g ≃ C.sites := (Fintype.equivFin C.sites).symm
  obtain ⟨e_r, U_surf, O_base, O_tor, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_tube_pos, htube_sub,
    hOb_open, hOb_pd, hOb_chart, hOb_surf,
    hOt_open, hOt_pt, hOt_chart, hOt_surf⟩ := p1bStep3_oai_stage_openTube r hWo hr_W
  let ρ_max : ℝ := min (η / 4) (min (1 / (4 * C_η)) (min ((1 - η / 2) / 2) (min (ρ_tube / 4) (1 / (2 * Real.pi)))))
  have hρ_max_pos : 0 < ρ_max := by
    dsimp only [ρ_max]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) (by positivity))))
  refine ⟨ρ_max, ρ_tube, hρ_max_pos, hρ_tube_pos, fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρ_η : ρ_base < η / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_tube4 : ρ_base < ρ_tube / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let ρ_tor : ℝ := ρ_base / 8
  have hρ_tor_eq : ρ_tor = ρ_base / 8 := rfl
  have hρ_tor_pos : 0 < ρ_tor := by dsimp [ρ_tor]; positivity
  have hρ_tor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    rw [hρ_tor_eq]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam_tor := by dsimp [lam_tor]; positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_tor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Site centers & radii in `Euc2`:
  let u_s : Fin g → Euc2 := fun j => euc2ToComplex_A9.symm (e j).1.center
  let δ_s : Fin g → ℝ := fun j => (e j).1.radius
  have hδ0 : ∀ j, 0 < δ_s j := fun j => (e j).1.radius_pos
  have hu_in : ∀ j, ‖u_s j‖ + δ_s j < 1 := fun j => by
    have h1 := hη_sites (e j).1 (e j).2
    have h2 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
    linarith [hδ0 j]
  have hu_disj : Pairwise fun j₁ j₂ : Fin g => δ_s j₁ + δ_s j₂ < ‖u_s j₁ - u_s j₂‖ := by
    intro j₁ j₂ hne_j
    have hne_p : (e j₁).1 ≠ (e j₂).1 := fun h => hne_j (e.injective (Subtype.ext h))
    have hdisj := C.disjoint (e j₁).2 (e j₂).2 hne_p
    by_contra hle; push Not at hle
    have hdist : ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₁ + δ_s j₂ := by
      have : ‖u_s j₁ - u_s j₂‖ = ‖(e j₁).1.center - (e j₂).1.center‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      linarith
    have hδ1 := hδ0 j₁; have hδ2 := hδ0 j₂
    let t : ℝ := δ_s j₁ / (δ_s j₁ + δ_s j₂)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    let z_mid : ℂ := ((1 - t : ℝ) : ℂ) * (e j₁).1.center + (t : ℂ) * (e j₂).1.center
    have hinv_norm : ∀ (q : ScaledDisk) (z : ℂ), ‖q.inverse.parametrize z‖ = ‖z - q.center‖ / q.radius := fun q z => by
      have h1 : q.inverse.parametrize z = (q.radius⁻¹ : ℝ) • (z - q.center) := by
        change (-q.radius⁻¹) • q.center + q.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr q.radius_pos.le), div_eq_inv_mul]
    have hz1 : z_mid ∈ (e j₁).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_norm, div_le_iff₀ hδ1]
      have hdiff : z_mid - (e j₁).1.center = (t : ℂ) * ((e j₂).1.center - (e j₁).1.center) := by
        dsimp only [z_mid]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_sub_rev]
      have h1 : t * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₁ := by
        calc t * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ t * (δ_s j₁ + δ_s j₂) := mul_le_mul_of_nonneg_left hdist ht0
          _ = δ_s j₁ := by dsimp [t]; field_simp [(by linarith : δ_s j₁ + δ_s j₂ ≠ 0)]
      linarith
    have hz2 : z_mid ∈ (e j₂).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_norm, div_le_iff₀ hδ2]
      have hdiff : z_mid - (e j₂).1.center = ((1 - t : ℝ) : ℂ) * ((e j₁).1.center - (e j₂).1.center) := by
        dsimp only [z_mid]; push_cast; ring
      have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1]
      have h1 : (1 - t) * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₂ := by
        calc (1 - t) * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ (1 - t) * (δ_s j₁ + δ_s j₂) :=
              mul_le_mul_of_nonneg_left hdist ht1
          _ = δ_s j₂ := by dsimp [t]; field_simp [(by linarith : δ_s j₁ + δ_s j₂ ≠ 0)]; ring
      linarith
    exact Set.disjoint_left.mp hdisj hz1 hz2
  -- Define Base Map `F` and Torus Maps `torusMap`:
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let F : Euc4 → M := fun z => Φ (r.chart (C.thickenedBase (baseCoord z)))
  let torusMap : Fin g → Euc4 → M := fun j z =>
    Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z)))
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let U_pol : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hbc_cd : ContDiffOn ℝ ∞ baseCoord U_pol :=
    hpol_cd.comp hTW_cd.contDiffOn fun z hz => by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
  have hbc_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ baseCoord z) := fun z hz => by
    have hTW_in : TW z ∈ U_pol := by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
    have h1 := (hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_in)).differentiableAt (by simp)
    have h2 := hTW_cd.differentiable (by simp) z
    change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
    rw [fderiv_comp z h1 h2]
    exact (hpol_bij (TW z) hTW_in).comp (hTW_bij z)
  let UF : Set Euc4 := U_pol ∩ baseCoord ⁻¹' (O_base ×ˢ ball (0 : ℂ) ρ_tube)
  have hUF_open : IsOpen UF :=
    hbc_cd.continuousOn.isOpen_inter_preimage hU_pol_open (hOb_open.prod isOpen_ball)
  -- Helper: outer region `1 - η / 2 < ‖u‖` maps to `1 - η < ‖(baseCoord z).1‖`:
  have hbc_outer_norm : ∀ p : StandardHandle, 1 - η / 2 < ‖(p.1 : Euc2)‖ →
      1 - η < ‖(baseCoord (handleToEuc4 p)).1‖ := by
    intro p hgt0
    have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
      rw [hTW_norm]; simpa [handleToEuc4] using hgt0
    dsimp only [baseCoord]; rw [p1bStep3_polarCollarMap_eq_outer hgt]
    have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖
    have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8)
    have h1 : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
        Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
    have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ -
        ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ *
          Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 / 8) := by nlinarith
    dsimp only [p1bStep3_radNorm2D]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  -- Helper: `baseDomSet` maps into `C.puncturedDisk × closedBall 0 (2 * ρ_base)`:
  let baseDomSet : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δ_s j ≤ ‖(p.1 : Euc2) - u_s j‖}
  have hbase_to_pd : ∀ p ∈ baseDomSet, (baseCoord (handleToEuc4 p)).1 ∈ C.puncturedDisk ∧
      ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
    intro p hp
    have hu_le : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have htw_u : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ = ‖(p.1 : Euc2)‖ := by
      rw [hTW_norm]; simp [handleToEuc4]
    have htw_v : (euc4ToEuc2Prod (TW (handleToEuc4 p))).2 = (p.2 : Euc2) := by
      rw [hTW_snd]; simp [handleToEuc4]
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by linarith) (by rw [htw_v]; exact hv_le)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    refine ⟨⟨mem_closedUnitDisk_iff.mpr (by linarith [hbd.1]), ?_⟩, hbd.2.1⟩
    intro hmem_u
    rcases mem_iUnion₂.mp hmem_u with ⟨q, hq, hmem_open⟩
    let j := e.symm ⟨q, hq⟩
    have hqj : (e j).1 = q := by simp [j]
    have hdist_lt : ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ < δ_s j := by
      rw [← hqj] at hmem_open
      rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hmem_open
      have hinv : (e j).1.inverse.parametrize (baseCoord (handleToEuc4 p)).1 =
          ((e j).1.radius⁻¹ : ℝ) • ((baseCoord (handleToEuc4 p)).1 - (e j).1.center) := by
        change (-(e j).1.radius⁻¹) • (e j).1.center + (e j).1.radius⁻¹ • (baseCoord (handleToEuc4 p)).1 = _
        rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0 j).le)] at hmem_open
      have := mul_lt_mul_of_pos_left hmem_open (hδ0 j)
      rwa [← mul_assoc, mul_inv_cancel₀ (hδ0 j).ne', one_mul, mul_one] at this
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2
    · have hTWp : TW (handleToEuc4 p) = handleToEuc4 p := hTW_id _ (by simp [handleToEuc4, hle])
      have hbc : (baseCoord (handleToEuc4 p)).1 = euc2ToComplex_A9 (p.1 : Euc2) := by
        dsimp only [baseCoord]; rw [hTWp, p1bStep3_polarCollarMap_eq_inner (by simp [handleToEuc4, hle])]
        simp [handleToEuc4]
      rw [hbc] at hdist_lt
      have h2 : ‖euc2ToComplex_A9 (p.1 : Euc2) - (e j).1.center‖ = ‖(p.1 : Euc2) - u_s j‖ := by
        rw [← LinearIsometryEquiv.norm_map euc2ToComplex_A9, map_sub]
        dsimp only [u_s]; rw [LinearIsometryEquiv.apply_symm_apply]
      linarith [hp j]
    · have hgt := hbc_outer_norm p (lt_of_not_ge hle)
      have htri : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(e j).1.center‖ + ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ := by
        calc ‖(baseCoord (handleToEuc4 p)).1‖ = ‖(e j).1.center + ((baseCoord (handleToEuc4 p)).1 - (e j).1.center)‖ := by ring_nf
          _ ≤ ‖(e j).1.center‖ + ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ := norm_add_le _ _
      linarith [hη_sites (e j).1 (e j).2, hδ0 j]
  -- Helper: `C.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source ∩ r.chart ⁻¹' W`:
  have hbase_src : ∀ p ∈ baseDomSet, C.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source ∩ r.chart ⁻¹' W := by
    intro p hp
    have hpd := hbase_to_pd p hp
    exact htube_sub ⟨hOb_surf (mem_image_of_mem C.planeInclusion (hOb_pd hpd.1)),
      mem_ball_zero_iff.mpr (by change ‖(baseCoord (handleToEuc4 p)).2‖ < ρ_tube; linarith [hpd.2, hρ_tube4])⟩
  -- Regularity of `F` on `UF`:
  have hF_reg : ∀ z ∈ UF, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z ⟨hz_pol, hz_ob, hz_ball⟩
    have htb_mem : C.thickenedBase (baseCoord z) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hOb_surf (mem_image_of_mem C.planeInclusion hz_ob), hz_ball⟩
    have hld_tb : LocalDiffeoAt (r.chart ∘ C.thickenedBase) (baseCoord z) := by
      have h1 : LocalDiffeoAt C.thickenedBase (baseCoord z) :=
        (C.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_chart hz_ob)).prodMap (LocalDiffeoAt.id _)
      have h2 : LocalDiffeoAt r.chart (C.thickenedBase (baseCoord z)) := by
        rw [← he_eq]; exact he_dif.localDiffeoAt _ htb_mem.1
      exact h1.join h2
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_tb
    have hcomp_cd : ContDiffAt ℝ ∞ ((r.chart ∘ C.thickenedBase) ∘ baseCoord) z :=
      hmid_cd.comp z (hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol))
    have hcomp_bij : Function.Bijective (fderiv ℝ ((r.chart ∘ C.thickenedBase) ∘ baseCoord) z) := by
      rw [fderiv_comp z (hmid_cd.differentiableAt (by simp))
        ((hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol)).differentiableAt (by simp))]
      exact hmid_bij.comp (hbc_bij z hz_pol)
    exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij htb_mem.2
  have hF_dom : handleToEuc4 '' baseDomSet ⊆ UF := by
    rintro _ ⟨p, hp, rfl⟩
    have hv1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hpd := hbase_to_pd p hp
    refine ⟨by change |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2; simp [handleToEuc4]; linarith,
      hOb_pd hpd.1, mem_ball_zero_iff.mpr (by linarith [hpd.2, hρ_tube4])⟩
  have hF_inj : Set.InjOn F (handleToEuc4 '' baseDomSet) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hm1 := hbase_src p₁ hp₁; have hm2 := hbase_src p₂ hp₂
    have h1 := hΦ_inj hm1.2 hm2.2 hEq
    have h2 : C.thickenedBase (baseCoord (handleToEuc4 p₁)) = C.thickenedBase (baseCoord (handleToEuc4 p₂)) :=
      e_r.injOn hm1.1 hm2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h2_snd := congrArg Prod.snd h2
    have h3 : baseCoord (handleToEuc4 p₁) = baseCoord (handleToEuc4 p₂) :=
      Prod.ext (C.diffeoOn_planeInclusion.injOn (C.puncturedDisk_subset_chart (hbase_to_pd p₁ hp₁).1)
        (C.puncturedDisk_subset_chart (hbase_to_pd p₂ hp₂).1) (congrArg Prod.fst h2)) h2_snd
    have hv_le : ∀ p : StandardHandle, |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := fun p => by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
      linarith
    exact hTW_inj (hpol_inj (hv_le p₁) (hv_le p₂) h3)
  have hF_K : Disjoint (F '' (handleToEuc4 '' baseDomSet)) K :=
    hW_K.mono_left (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact mem_image_of_mem Φ (hbase_src p hp).2)
  have hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hb_eq p, r.attachingBoundary_eq]; rfl
  -- Torus open domains and regularity:
  let pinched := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn
  have hpinched_cont : ContinuousOn pinched torusThickOpenDom := by
    intro z₀ hz₀
    obtain ⟨L, hL_cd, _, hL_eq⟩ := p1bStep3_oaiTorusPinchedMapSigned_localLift hlam0 hlam1 hρ_tor_pos hsgn hz₀
    have hc : ContinuousAt (Prod.map torusParam id ∘ L) z₀ :=
      (continuous_torusParam.prodMap continuous_id).continuousAt.comp hL_cd.continuousAt
    exact (hc.congr (hL_eq.mono fun z hz => hz)).continuousWithinAt
  let torusOpenDom : Fin g → Set Euc4 := fun _ => torusThickOpenDom ∩ pinched ⁻¹' (O_tor ×ˢ ball (0 : ℂ) ρ_tube)
  have htor_open : ∀ j, IsOpen (torusOpenDom j) := fun _ =>
    hpinched_cont.isOpen_inter_preimage isOpen_torusThickOpenDom (hOt_open.prod isOpen_ball)
  have htor_reg : ∀ j, ∀ z ∈ torusOpenDom j,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z) := by
    intro j z₀ ⟨hz_dom, hz_ot, hz_ball⟩
    obtain ⟨L, hL_cd, hL_bij, hL_eq⟩ := p1bStep3_oaiTorusPinchedMapSigned_localLift hlam0 hlam1 hρ_tor_pos hsgn hz_dom
    have hL0 : Prod.map torusParam id (L z₀) = pinched z₀ := hL_eq.self_of_nhds
    have hmem_src : Prod.map (C.torusInclusion (e j).1) id (pinched z₀) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hOt_surf (e j).1 (e j).2 (mem_image_of_mem _ hz_ot), hz_ball⟩
    let Tmid : complexTwoSpace → complexTwoSpace := r.chart ∘ Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id
    have hTmid_ld : LocalDiffeoAt Tmid (L z₀) := by
      have h1 : LocalDiffeoAt (C.torusInclusion (e j).1 ∘ torusParam) (L z₀).1 :=
        (localDiffeoAt_torusParam (L z₀).1).join
          ((C.diffeoOn_torusInclusion (e j).2).localDiffeoAt _ (by
            have : torusParam (L z₀).1 = (pinched z₀).1 := congrArg Prod.fst hL0
            rw [this]; exact hOt_chart hz_ot))
      have h2 : LocalDiffeoAt (Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id) (L z₀) :=
        h1.prodMap (LocalDiffeoAt.id _)
      have h3 : LocalDiffeoAt r.chart (Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z₀)) := by
        have hEq_pt : Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z₀) =
            Prod.map (C.torusInclusion (e j).1) id (pinched z₀) := by rw [← hL0]; rfl
        rw [← he_eq, hEq_pt]; exact he_dif.localDiffeoAt _ hmem_src.1
      exact h2.join h3
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hTmid_ld
    have hcomp_cd : ContDiffAt ℝ ∞ (Tmid ∘ L) z₀ := hmid_cd.comp z₀ hL_cd
    have hcomp_bij : Function.Bijective (fderiv ℝ (Tmid ∘ L) z₀) := by
      rw [fderiv_comp z₀ (hmid_cd.differentiableAt (by simp)) (hL_cd.differentiableAt (by simp))]
      exact hmid_bij.comp hL_bij
    have hTmid_W : Tmid (L z₀) ∈ W := by
      have : Tmid (L z₀) = r.chart (Prod.map (C.torusInclusion (e j).1) id (pinched z₀)) := by
        dsimp only [Tmid]; rw [← hL0]; rfl
      rw [this]; exact hmem_src.2
    have hres := p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hTmid_W
    have hev : torusMap j =ᶠ[𝓝 z₀] Φ ∘ (Tmid ∘ L) := hL_eq.mono fun z hz => by
      change Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z))) =
        Φ (r.chart (Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z)))
      rw [← hz]; rfl
    refine ⟨hres.1.congr_of_eventuallyEq hev, ?_⟩
    have hev_c : (chartAt Euc4 (torusMap j z₀) ∘ torusMap j) =ᶠ[𝓝 z₀]
        (chartAt Euc4 ((Φ ∘ (Tmid ∘ L)) z₀) ∘ (Φ ∘ (Tmid ∘ L))) := by
      rw [hev.self_of_nhds]; exact hev.mono fun z hz => congrArg _ hz
    rw [hev_c.fderiv_eq]; exact hres.2
  have htor_norm_le : ∀ z ∈ modelPuncturedTorus4D, ‖(pinched z).2‖ ≤ ρ_tor := by
    rintro _ ⟨⟨q, v⟩, ⟨_, -⟩, rfl⟩
    dsimp only [pinched, p1bStep3_oaiTorusPinchedMapSigned]
    rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp q.1.2)
      (mem_sphere_zero_iff_norm.mp q.2.2) (mem_closedBall_zero_iff.mp v.2),
      p1bStep3_normalSign_norm hsgn, norm_smul, Real.norm_of_nonneg hρ_tor_pos.le,
      LinearIsometryEquiv.norm_map]
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    nlinarith [hρ_tor_pos]
  have htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j := by
    rintro j z hz
    have hz_pt : (pinched z).1 ∈ puncturedTorus := by
      rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
      exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    refine ⟨modelPuncturedTorus4D_subset_openDom hz, hOt_pt hz_pt, mem_ball_zero_iff.mpr ?_⟩
    linarith [htor_norm_le z hz, hρ_tor_eq, hρ_tube4]
  have htor_src : ∀ j, ∀ z ∈ modelPuncturedTorus4D,
      Prod.map (C.torusInclusion (e j).1) id (pinched z) ∈ e_r.source ∩ r.chart ⁻¹' W := fun j z hz =>
    htube_sub ⟨hOt_surf (e j).1 (e j).2 (mem_image_of_mem _ (htor_dom j hz).2.1), (htor_dom j hz).2.2⟩
  have htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D := by
    intro j z₁ hz₁ z₂ hz₂ hEq
    have h1 := hΦ_inj (htor_src j z₁ hz₁).2 (htor_src j z₂ hz₂).2 hEq
    have h2 : Prod.map (C.torusInclusion (e j).1) id (pinched z₁) =
        Prod.map (C.torusInclusion (e j).1) id (pinched z₂) :=
      e_r.injOn (htor_src j z₁ hz₁).1 (htor_src j z₂ hz₂).1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h2_snd := congrArg Prod.snd h2
    have h3 : pinched z₁ = pinched z₂ := Prod.ext
      ((C.torusInclusion_eq (e j).2 (e j).2 (hOt_chart (htor_dom j hz₁).2.1)
        (hOt_chart (htor_dom j hz₂).2.1) (congrArg Prod.fst h2)).2) h2_snd
    exact p1bStep3_oaiTorusPinchedMapSigned_injOn hlam0 hlam1 hρ_tor_pos hsgn hz₁ hz₂ h3
  have htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D) := by
    intro j₁ j₂ hne_j
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := hΦ_inj (htor_src j₂ z₂ hz₂).2 (htor_src j₁ z₁ hz₁).2 hEq
    have h2 : Prod.map (C.torusInclusion (e j₂).1) id (pinched z₂) =
        Prod.map (C.torusInclusion (e j₁).1) id (pinched z₁) :=
      e_r.injOn (htor_src j₂ z₂ hz₂).1 (htor_src j₁ z₁ hz₁).1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hp := (C.torusInclusion_eq (e j₂).2 (e j₁).2 (hOt_chart (htor_dom j₂ hz₂).2.1)
      (hOt_chart (htor_dom j₁ hz₁).2.1) (congrArg Prod.fst h2)).1
    exact hne_j (e.injective (Subtype.ext hp.symm))
  have htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K := fun j =>
    hW_K.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem Φ (htor_src j z hz).2)
  -- Seam gluing, intersection & open seam neighborhoods:
  let seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry) := fun _ => modelPuncturedTorusSeamHomeo
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u_s j + δ_s j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u_s j + δ_s j • (p.1.1 : Euc2)‖ ≤ ‖u_s j‖ + ‖δ_s j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    let u_pt : Euc 2 := u_s j + δ_s j • (p.1.1 : Euc2)
    have hu_lt : ‖u_pt‖ ≤ 1 - η / 2 := by
      have h1 : ‖u_pt‖ ≤ ‖u_s j‖ + δ_s j := by
        calc ‖u_pt‖ ≤ ‖u_s j‖ + ‖δ_s j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have h2 := hη_sites (e j).1 (e j).2
      have h3 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
      linarith [hδ0 j]
    have hTW_pt : TW (euc2ProdToEuc4 (u_pt, p.1.2.1)) = euc2ProdToEuc4 (u_pt, p.1.2.1) :=
      hTW_id _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_lt)
    have hbc_pt : baseCoord (euc2ProdToEuc4 (u_pt, p.1.2.1)) =
        (euc2ToComplex_A9 u_pt, ⟨ρ_tor * p.1.2.1 0, sgn * (ρ_tor * p.1.2.1 1)⟩) := by
      dsimp only [baseCoord]
      rw [hTW_pt, p1bStep3_polarCollarMap_eq_inner (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_lt)]
      simp [ρ_tor]
    have heuc_par : euc2ToComplex_A9 u_pt = (e j).1.parametrize (euc2ToComplex_A9 p.1.1.1) := by
      dsimp only [u_pt, u_s, δ_s, ScaledDisk.parametrize]
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, map_smul]
    have hunit : euc2ToComplex_A9 p.1.1.1 ∈ unitCircleSet :=
      mem_unitCircleSet.mpr (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp p.2)
    have hseam_eq := p1bStep3_oaiTorusPinchedMapSigned_seam lam_tor ρ_tor sgn
      (mem_sphere_zero_iff_norm.mp p.2) (mem_closedBall_zero_iff.mp p.1.2.2)
    have hsp_eq : (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 = chordS1 ((1 / 4 : ℝ) * p.1.1.1 0) ∧
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 = chordS1 ((1 / 4 : ℝ) * p.1.1.1 1) :=
      Prod.mk.inj (modelPuncturedTorusSeamHomeo_apply ⟨p.1.1.1, p.2⟩)
    dsimp only [F, torusMap, handleToEuc4]
    rw [hbc_pt, hsp_eq.1, hsp_eq.2]
    change Φ (r.chart (C.planeInclusion (euc2ToComplex_A9 u_pt), _)) =
      Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id
        (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn (torusThickMap _ _ p.1.2.1))))
    have hq_norm : ‖(1 / 4 : ℝ) • p.1.1.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hsp_match : torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1 =
        torusThickMap (chordPairA3 ((1 / 4 : ℝ) • p.1.1.1) hq_norm).1.1
          (chordPairA3 ((1 / 4 : ℝ) • p.1.1.1) hq_norm).2.1 p.1.2.1 := rfl
    rw [hsp_match, hseam_eq, heuc_par, C.circle_identification (e j).2 hunit]; rfl
  have hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' baseDomSet)) ∩ (torusMap j '' modelPuncturedTorus4D) =
        F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u_s j‖ = δ_s j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨z, hz, hEq⟩⟩
      have hm1 := hbase_src p hp; have hm2 := htor_src j z hz
      have h1 := hΦ_inj hm2.2 hm1.2 hEq
      have h2 : Prod.map (C.torusInclusion (e j).1) id (pinched z) = C.thickenedBase (baseCoord (handleToEuc4 p)) :=
        e_r.injOn hm2.1 hm1.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      obtain ⟨x, hx_u, hx_base, _⟩ := C.exists_circle_coordinates (e j).2
        (hbase_to_pd p hp).1.2 hz_pt (congrArg Prod.fst h2).symm
      have hnorm_lt : ‖(baseCoord (handleToEuc4 p)).1‖ < 1 - η := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖(e j).1.center + (e j).1.radius • x‖
            ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
          _ = ‖(e j).1.center‖ + (e j).1.radius := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites (e j).1 (e j).2, hδ0 j]
      have hp_le : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
        by_contra hgt; push Not at hgt; linarith [hbc_outer_norm p hgt]
      have hTWp : TW (handleToEuc4 p) = handleToEuc4 p := hTW_id _ (by simp [handleToEuc4, hp_le])
      have hbc1 : (baseCoord (handleToEuc4 p)).1 = euc2ToComplex_A9 (p.1 : Euc2) := by
        dsimp only [baseCoord]; rw [hTWp, p1bStep3_polarCollarMap_eq_inner (by simp [handleToEuc4, hp_le])]
        simp [handleToEuc4]
      refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩
      show ‖(p.1 : Euc2) - u_s j‖ = δ_s j
      rw [← LinearIsometryEquiv.norm_map euc2ToComplex_A9, map_sub, ← hbc1, hx_base]
      dsimp only [u_s, ScaledDisk.parametrize]
      rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0 j).le, mem_unitCircleSet.mp hx_u, mul_one]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp_dom : p ∈ baseDomSet := fun l => by
        by_cases hlj : l = j
        · subst hlj; exact le_of_eq hp.symm
        · have hsep := hu_disj hlj
          have htri : ‖u_s l - u_s j‖ ≤ ‖(p.1 : Euc2) - u_s l‖ + ‖(p.1 : Euc2) - u_s j‖ := by
            calc ‖u_s l - u_s j‖ = ‖(u_s l - (p.1 : Euc2)) + ((p.1 : Euc2) - u_s j)‖ := by abel_nf
              _ ≤ ‖u_s l - (p.1 : Euc2)‖ + ‖(p.1 : Euc2) - u_s j‖ := norm_add_le _ _
              _ = ‖(p.1 : Euc2) - u_s l‖ + ‖(p.1 : Euc2) - u_s j‖ := by rw [norm_sub_rev]
          have hp_eq : ‖(p.1 : Euc2) - u_s j‖ = δ_s j := hp
          linarith
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_dom, rfl⟩, rfl⟩, ?_⟩
      let w_u : Euc 2 := (δ_s j)⁻¹ • ((p.1 : Euc2) - u_s j)
      have hw_norm : ‖w_u‖ = 1 := by
        dsimp only [w_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0 j).le), hp,
          inv_mul_cancel₀ (hδ0 j).ne']
      let p_att : attachingRegion := ⟨(⟨w_u, mem_closedBall_zero_iff.mpr hw_norm.le⟩, p.2),
        mem_sphere_zero_iff_norm.mpr hw_norm⟩
      have hp_eq : (⟨u_s j + δ_s j • (p_att.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u_s j + δ_s j • (p_att.1.1 : Euc2)‖ ≤ ‖u_s j‖ + ‖δ_s j • (p_att.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
                mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p_att.1.2) = p := by
        apply Prod.ext
        · apply Subtype.ext; change u_s j + δ_s j • ((δ_s j)⁻¹ • ((p.1 : Euc2) - u_s j)) = p.1
          rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue j p_att]
      exact ⟨_, ⟨((seamParam j ⟨p_att.1.1.1, p_att.2⟩).1, p_att.1.2),
        ⟨(seamParam j ⟨p_att.1.1.1, p_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u_s j‖ = δ_s j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W_m : Set M, IsOpen W_m ∧ F (handleToEuc4 p) ∈ W_m ∧
        W_m ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ_s l < ‖(q.1 : Euc2) - u_s l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u_s j‖ = δ_s j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hp_seam hp_v
    have hp_lt : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
      have h1 : ‖(p.1 : Euc2)‖ ≤ ‖u_s j‖ + δ_s j := by
        calc ‖(p.1 : Euc2)‖ = ‖u_s j + ((p.1 : Euc2) - u_s j)‖ := by abel_nf
          _ ≤ ‖u_s j‖ + ‖(p.1 : Euc2) - u_s j‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [hp_seam]
      have h2 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
      linarith [hη_sites (e j).1 (e j).2, hδ0 j]
    let x₀ : ℂ := (e j).1.inverse.parametrize (euc2ToComplex_A9 p.1.1)
    have hx₀_norm : ‖x₀‖ = 1 := by
      dsimp only [x₀]
      have h1 : (e j).1.inverse.parametrize (euc2ToComplex_A9 p.1.1) =
          ((e j).1.radius⁻¹ : ℝ) • (euc2ToComplex_A9 p.1.1 - (e j).1.center) := by
        change (-(e j).1.radius⁻¹) • (e j).1.center + (e j).1.radius⁻¹ • euc2ToComplex_A9 p.1.1 = _
        rw [neg_smul, smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0 j).le)]
      have h2 : ‖euc2ToComplex_A9 p.1.1 - (e j).1.center‖ = δ_s j := by
        dsimp only [u_s] at hp_seam
        rw [← euc2ToComplex_A9.apply_symm_apply (e j).1.center, ← map_sub, LinearIsometryEquiv.norm_map]; exact hp_seam
      rw [h2, inv_mul_cancel₀ (hδ0 j).ne']
    have hx₀_par : (e j).1.parametrize x₀ = euc2ToComplex_A9 p.1.1 := ScaledDisk.parametrize_op _ _
    have hx₀_mem_Ob : (e j).1.parametrize x₀ ∈ O_base := by
      rw [hx₀_par]; exact hOb_pd (by
        have hmem_c : euc2ToComplex_A9 p.1.1 ∈ (e j).1.parametrize '' unitCircleSet :=
          ⟨x₀, mem_unitCircleSet.mpr hx₀_norm, hx₀_par⟩
        rcases hmem_c with ⟨x', hx', hEq'⟩
        rw [← hEq']; exact C.circle_mem_puncturedDisk (e j).2 hx')
    have hpar_cont : Continuous (e j).1.parametrize :=
      continuous_const.add (continuous_id.const_smul (e j).1.radius)
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp (hOb_open.preimage hpar_cont) x₀ hx₀_mem_Ob
    let ε_s : ℝ := min (1 / 4) ε₁
    have hε_pos : 0 < ε_s := lt_min (by norm_num) hε₁_pos
    let V_x : Set ℂ := ball x₀ ε_s
    let V_pl : Set ℂ := (e j).1.parametrize '' V_x
    have hVpl_open : IsOpen V_pl := by
      have heq : V_pl = (e j).1.inverse.parametrize ⁻¹' V_x := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩; rw [mem_preimage, ScaledDisk.op_parametrize]; exact hx
        · intro hz; exact ⟨(e j).1.inverse.parametrize z, hz, ScaledDisk.parametrize_op _ _⟩
      have hinv_cont : Continuous (e j).1.inverse.parametrize :=
        continuous_const.add (continuous_id.const_smul (e j).1.inverse.radius)
      rw [heq]; exact isOpen_ball.preimage hinv_cont
    have hVpl_Ob : V_pl ⊆ O_base := by
      rintro _ ⟨x, hx, rfl⟩; exact hε₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx)
    let V_s : Set C.ambientSurface := C.planeInclusion '' V_pl
    have hVs_open : IsOpen V_s := (C.diffeoOn_planeInclusion.mono (hVpl_Ob.trans hOb_chart)).image hVpl_open
    let B_v : Set ℂ := p1bStep3_normalSignCLE hsgn '' ball (0 : ℂ) ρ_tor
    have hBv_open : IsOpen B_v := (p1bStep3_normalSignCLE hsgn).toHomeomorph.isOpenMap _ isOpen_ball
    have hVB_sub : V_s ×ˢ B_v ⊆ e_r.source ∩ r.chart ⁻¹' W := by
      rintro ⟨a, w⟩ ⟨ha, hw⟩
      refine htube_sub ⟨hOb_surf (by rcases ha with ⟨z, hz, rfl⟩; exact mem_image_of_mem C.planeInclusion (hVpl_Ob hz)), ?_⟩
      rcases hw with ⟨w₀, hw₀, rfl⟩
      rw [mem_ball_zero_iff] at hw₀ ⊢
      change ‖p1bStep3_normalSign sgn w₀‖ < ρ_tube
      rw [p1bStep3_normalSign_norm hsgn]; linarith [hρ_tor_eq, hρ_tube4]
    have hImg_open : IsOpen (e_r '' (V_s ×ˢ B_v)) :=
      (he_dif.mono (hVB_sub.trans inter_subset_left)).image (hVs_open.prod hBv_open)
    have hImg_W : e_r '' (V_s ×ˢ B_v) ⊆ W := by
      rintro _ ⟨q, hq, rfl⟩; rw [congrFun he_eq q]; exact (hVB_sub hq).2
    let W_m : Set M := Φ '' (e_r '' (V_s ×ˢ B_v))
    refine ⟨W_m, p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hImg_open hImg_W, ?_, ?_⟩
    · have hTWp : TW (handleToEuc4 p) = handleToEuc4 p := hTW_id _ (by simp [handleToEuc4, hp_lt])
      have hbc : baseCoord (handleToEuc4 p) =
          (euc2ToComplex_A9 p.1.1, p1bStep3_normalSignCLE hsgn (ρ_tor • euc2ToComplex_A9 p.2.1)) := by
        dsimp only [baseCoord]; rw [hTWp, p1bStep3_polarCollarMap_eq_inner (by simp [handleToEuc4, hp_lt])]
        refine Prod.ext rfl (Complex.ext ?_ ?_)
        · simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor, handleToEuc4]
        · simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor, handleToEuc4]
      refine ⟨r.chart (C.thickenedBase (baseCoord (handleToEuc4 p))), ?_, rfl⟩
      rw [← congrFun he_eq]
      refine ⟨C.thickenedBase (baseCoord (handleToEuc4 p)), ⟨?_, ?_⟩, rfl⟩
      · rw [hbc]; exact ⟨euc2ToComplex_A9 p.1.1, ⟨x₀, Metric.mem_ball_self hε_pos, hx₀_par⟩, rfl⟩
      · rw [hbc]; refine ⟨ρ_tor • euc2ToComplex_A9 p.2.1, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ_tor_pos.le, LinearIsometryEquiv.norm_map]
        have hv_lt : ‖(p.2 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_v
        nlinarith [hρ_tor_pos]
    · rintro _ ⟨_, ⟨⟨a, w⟩, ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨w₀, hw₀, rfl⟩⟩, rfl⟩, rfl⟩
      rw [congrFun he_eq]
      have hx_dist : ‖x - x₀‖ < 1 / 4 := (mem_ball_iff_norm.mp hx).trans_le (min_le_left _ _)
      have hx_lo : 3 / 4 < ‖x‖ := by
        have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at this; linarith [hx₀_norm]
      have hx_hi : ‖x‖ < 5 / 4 := by
        have := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at this; linarith [hx₀_norm]
      let v' : Euc 2 := ρ_tor⁻¹ • euc2ToComplex_A9.symm w₀
      have hv'_lt : ‖v'‖ < 1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_tor_pos.le),
          LinearIsometryEquiv.norm_map]
        have hw0_lt : ‖w₀‖ < ρ_tor := mem_ball_zero_iff.mp hw₀
        have := mul_lt_mul_of_pos_left hw0_lt (inv_pos.mpr hρ_tor_pos)
        rwa [inv_mul_cancel₀ hρ_tor_pos.ne'] at this
      have hw_eq : (p1bStep3_normalSignCLE hsgn) w₀ = ⟨ρ_tor * v' 0, sgn * (ρ_tor * v' 1)⟩ := by
        have hw0_eq : w₀ = ρ_tor • euc2ToComplex_A9 v' := by
          dsimp only [v']; rw [map_smul, smul_smul, mul_inv_cancel₀ hρ_tor_pos.ne', one_smul,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hw0_eq]; apply Complex.ext <;> simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9]
      let u' : Euc 2 := euc2ToComplex_A9.symm ((e j).1.parametrize x)
      have hu'_lt : ‖u'‖ < 1 - η / 2 := by
        dsimp only [u']; rw [LinearIsometryEquiv.norm_map, ScaledDisk.parametrize]
        have h1 : ‖(e j).1.center + (e j).1.radius • x‖ ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le] at h1
        have h2 := hη_sites (e j).1 (e j).2
        nlinarith [hδ0 j]
      have hu'_dist_j : ‖u' - u_s j‖ = δ_s j * ‖x‖ := by
        dsimp only [u', u_s, δ_s]; rw [← map_sub, LinearIsometryEquiv.norm_map, ScaledDisk.parametrize,
          add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le]
      let q_h : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨v', mem_closedBall_zero_iff.mpr hv'_lt.le⟩)
      have hF_u'v' : F (handleToEuc4 q_h) =
          Φ (r.chart (C.planeInclusion ((e j).1.parametrize x), (p1bStep3_normalSignCLE hsgn) w₀)) := by
        dsimp only [F, baseCoord, handleToEuc4, q_h]
        rw [hTW_id _ (by simp [hu'_lt.le]), p1bStep3_polarCollarMap_eq_inner (by simp [hu'_lt.le])]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, u', LinearIsometryEquiv.apply_symm_apply]
        rw [hw_eq]; rfl
      rcases lt_trichotomy ‖x‖ 1 with hx_lt1 | hx_eq1 | hx_gt1
      · have hx_ann : x ∈ openSeamAnnulus := ⟨by linarith, by linarith⟩
        rw [C.seam_identification (e j).2 hx_ann, hw_eq]
        have hinv_gt1 : 1 < ‖sphereInversion x‖ := by
          rw [norm_inversion, one_lt_inv₀ (by linarith)]; exact hx_lt1
        have hinv_lt2 : ‖sphereInversion x‖ < 2 := by
          rw [norm_inversion, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        obtain ⟨z_t, hz_int, hz_eq⟩ := p1bStep3_pinched_hits_seamInt (lam := lam_tor) (ρ := ρ_tor) (sgn := sgn)
          hinv_gt1 hinv_lt2 hv'_lt
        exact Or.inl (Or.inr ⟨z_t, hz_int, by dsimp only [torusMap]; rw [hz_eq]; rfl⟩)
      · refine Or.inr ⟨handleToEuc4 q_h, ⟨q_h, ⟨?_, mem_ball_zero_iff.mpr hv'_lt⟩, rfl⟩, hF_u'v'⟩
        change ‖u' - u_s j‖ = δ_s j; rw [hu'_dist_j, hx_eq1, mul_one]
      · refine Or.inl (Or.inl ⟨handleToEuc4 q_h, ⟨q_h, ⟨⟨mem_ball_zero_iff.mpr (by linarith),
            mem_ball_zero_iff.mpr hv'_lt⟩, fun l => ?_⟩, rfl⟩, hF_u'v'⟩)
        by_cases hlj : l = j
        · rw [hlj]; change δ_s j < ‖u' - u_s j‖; rw [hu'_dist_j]; nlinarith [hδ0 j]
        · have hx_in_dd : (e j).1.parametrize x ∈ (e j).1.doubleDisk :=
            (e j).1.parametrize_mem_doubleDisk (by linarith)
          have hne_p : (e j).1 ≠ (e l).1 := fun h => hlj (e.injective (Subtype.ext h)).symm
          have hnot_dd : (e j).1.parametrize x ∉ (e l).1.doubleDisk :=
            Set.disjoint_left.mp (C.disjoint (e j).2 (e l).2 hne_p) hx_in_dd
          by_contra hle; push Not at hle
          apply hnot_dd
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
          have h1 : (e l).1.inverse.parametrize ((e j).1.parametrize x) =
              ((e l).1.radius⁻¹ : ℝ) • ((e j).1.parametrize x - (e l).1.center) := by
            change (-(e l).1.radius⁻¹) • (e l).1.center + (e l).1.radius⁻¹ • (e j).1.parametrize x = _
            rw [neg_smul, smul_sub]; abel
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0 l).le)]
          have h2 : ‖(e j).1.parametrize x - (e l).1.center‖ = ‖u' - u_s l‖ := by
            dsimp only [u', u_s]; rw [← map_sub, LinearIsometryEquiv.norm_map]
          rw [h2]
          have h3 : (δ_s l)⁻¹ * ‖u' - u_s l‖ ≤ 1 := by
            calc (δ_s l)⁻¹ * ‖u' - u_s l‖ ≤ (δ_s l)⁻¹ * δ_s l := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hδ0 l).le)
              _ = 1 := inv_mul_cancel₀ (hδ0 l).ne'
          linarith
  -- Assemble `SmoothModelSurfaceStage4D b` via `ofMultiPuncturedBase`!
  let res := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u_s δ_s hδ0 hu_in hu_disj
    F UF hUF_open (fun z hz => (hF_reg z hz).1.contMDiffWithinAt) (fun z hz => (hF_reg z hz).2)
    hF_dom hF_inj hF_K hF_b torusMap torusOpenDom htor_open
    (fun j z hz => (htor_reg j z hz).1.contMDiffWithinAt) (fun j z hz => (htor_reg j z hz).2)
    htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter_torus hseam_open
  obtain ⟨hG, hthick_eq, hbasisA_eq, hbasisB_eq⟩ := res.property
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u_s j‖ + δ_s j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η_g : ℝ := (gaps.min' hgne) / 2
  have hηg_pos : 0 < η_g := by
    dsimp only [η_g]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hηg_le_quarter : η_g ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η_g]; linarith
  have hu_in_ηg : ∀ j, ‖u_s j‖ + δ_s j < 1 - η_g := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u_s j‖ + δ_s j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    dsimp only [η_g] at hηg_pos ⊢; linarith
  have hv_in_ηg : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η_g := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hηg_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hηg_pos (by linarith)
    u_s (punctureCenter g) δ_s (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    hu_in_ηg hv_in_ηg hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  have hbaseM_eq : ∀ z : Euc4, res.val.baseMap z =
      F (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := fun _ => rfl
  refine ⟨e, res.val, hG, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · rw [hthick_eq]; refine union_subset ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact mem_image_of_mem Φ (hbase_src p hp).2
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem Φ (htor_src j z hz).2
  · rw [hthick_eq]; refine union_subset ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact mem_image_of_mem Φ (mem_image_of_mem r.chart ⟨C.plane_mem_surface (hbase_to_pd p hp).1,
        mem_closedBall_zero_iff.mpr (hbase_to_pd p hp).2⟩)
    · rintro _ ⟨z, hz, rfl⟩
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      exact mem_image_of_mem Φ (mem_image_of_mem r.chart ⟨C.torus_mem_surface (e j).2 _ hz_pt,
        mem_closedBall_zero_iff.mpr (by
          change ‖(pinched z).2‖ ≤ 2 * ρ_base
          linarith [htor_norm_le z hz, hρ_tor_eq, hρ0])⟩)
  · intro y hy
    rw [hthick_eq] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor_mem
    · by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · refine Or.inr ⟨p, hge, ?_⟩
        dsimp only [F]; rw [r.attachingBoundary_eq]; rfl
      · push Not at hge
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        have hw1_le : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 - η / 8 := by
          have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := by
            simpa [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod] using hbd.1
          rw [hTW_norm] at h1
          exact h1.trans (by simpa [handleToEuc4] using hge.le)
        exact Or.inl (mem_image_of_mem Φ (mem_image_of_mem r.chart
          ⟨Or.inl (mem_image_of_mem C.planeInclusion ⟨(hbase_to_pd p hp).1, mem_closedBall_zero_iff.mpr hw1_le⟩),
            mem_closedBall_zero_iff.mpr (hbase_to_pd p hp).2⟩))
    · rcases mem_iUnion.mp htor_mem with ⟨j, z, hz, rfl⟩
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      exact Or.inl (mem_image_of_mem Φ (mem_image_of_mem r.chart
        ⟨Or.inr (mem_biUnion (e j).2 (mem_image_of_mem _ hz_pt)),
          mem_closedBall_zero_iff.mpr (by
            change ‖(pinched z).2‖ ≤ 2 * ρ_base
            linarith [htor_norm_le z hz, hρ_tor_eq, hρ0])⟩))
  · intro j
    rintro _ ⟨z, hz, rfl⟩
    change torusMap j z ∈ _
    have hz_pt : (pinched z).1 ∈ puncturedTorus := by
      rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
      exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    exact mem_image_of_mem Φ (mem_image_of_mem r.chart
      ⟨mem_biUnion (e j).2 (mem_image_of_mem _ hz_pt),
        mem_closedBall_zero_iff.mpr (by
          change ‖(pinched z).2‖ ≤ 2 * ρ_base
          linarith [htor_norm_le z hz, hρ_tor_eq, hρ0])⟩)
  · intro j t w ht hmem hw_lt
    have hm0 : (C.torusInclusion (e j).1 t, w) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hU_sub (C.torus_mem_surface (e j).2 t ht), mem_ball_zero_iff.mpr hw_lt⟩
    rw [hthick_eq] at hmem
    rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | htor_mem
    · have h1 := hΦ_inj (hbase_src p hp).2 hm0.2 hEq
      have h2 : C.thickenedBase (baseCoord (handleToEuc4 p)) = (C.torusInclusion (e j).1 t, w) :=
        e_r.injOn (hbase_src p hp).1 hm0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      obtain ⟨x, hx_u, hx_base, _⟩ := C.exists_circle_coordinates (e j).2
        (hbase_to_pd p hp).1.2 ht (congrArg Prod.fst h2)
      have hnorm_lt : ‖(baseCoord (handleToEuc4 p)).1‖ < 1 - η := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖(e j).1.center + (e j).1.radius • x‖ ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
          _ = ‖(e j).1.center‖ + (e j).1.radius := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites (e j).1 (e j).2, hδ0 j]
      have hp_le : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
        by_contra hgt; push Not at hgt; linarith [hbc_outer_norm p hgt]
      have hw_eq : w = (baseCoord (handleToEuc4 p)).2 := (congrArg Prod.snd h2).symm
      rw [hw_eq]; dsimp only [baseCoord]
      rw [hTW_id _ (by simp [handleToEuc4, hp_le]), p1bStep3_polarCollarMap_eq_inner (by simp [handleToEuc4, hp_le])]
      have hsq : ‖(⟨(ρ_base / 8) * (p.2 : Euc2) 0, sgn * ((ρ_base / 8) * (p.2 : Euc2) 1)⟩ : ℂ)‖ ^ 2 ≤ ρ_tor ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have hv_sq : ((p.2 : Euc2) 0) ^ 2 + ((p.2 : Euc2) 1) ^ 2 ≤ 1 := by
          rw [← euc2_norm_sq_expand]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
        calc (ρ_base / 8 * p.2.1 0) * (ρ_base / 8 * p.2.1 0) +
              (sgn * (ρ_base / 8 * p.2.1 1)) * (sgn * (ρ_base / 8 * p.2.1 1))
            = ρ_tor ^ 2 * ((p.2.1 0) ^ 2 + sgn ^ 2 * (p.2.1 1) ^ 2) := by dsimp [ρ_tor]; ring
          _ = ρ_tor ^ 2 * ((p.2.1 0) ^ 2 + (p.2.1 1) ^ 2) := by rw [hsq_sgn, one_mul]
          _ ≤ ρ_tor ^ 2 * 1 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
          _ = ρ_tor ^ 2 := mul_one _
      simpa [handleToEuc4] using le_of_sq_le_sq hsq hρ_tor_pos.le
    · rcases mem_iUnion.mp htor_mem with ⟨l, z, hz, hEq⟩
      have h1 := hΦ_inj (htor_src l z hz).2 hm0.2 hEq
      have h2 : Prod.map (C.torusInclusion (e l).1) id (pinched z) = (C.torusInclusion (e j).1 t, w) :=
        e_r.injOn (htor_src l z hz).1 hm0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have hw_eq : (pinched z).2 = w := congrArg Prod.snd h2
      rw [← hw_eq]; exact htor_norm_le z hz
  · intro j η_next hη_next p
    constructor
    · rw [hbasisA_eq j p]
      dsimp only [torusMap]
      rw [p1bStep3_oaiTorusPinchedMapSigned_basisA hη_next hρ_tor_pos hρ_tor_le p]
      simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
      rfl
    · rw [hbasisB_eq j p]
      dsimp only [torusMap]
      rw [p1bStep3_oaiTorusPinchedMapSigned_basisB hη_next hρ_tor_pos hρ_tor_le p]
      simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
      rfl
  · refine ⟨min (η_g / 4) (η / 2), lt_min (by positivity) (half_pos hη0), min_le_right _ _, fun p hp => ?_⟩
    rw [hbaseM_eq (handleToEuc4 p)]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hψ_fix p.1.1 (by linarith [min_le_left (η_g / 4) (η / 2)])]
    dsimp only [F, baseCoord]; rw [r.attachingBoundary_eq]; rfl
  · intro p hp
    have hnorm_le : ‖ψ.toEquiv p.1.1‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hfix := hψ_fix (ψ.toEquiv p.1.1) (by linarith)
      have hzEq : ψ.toEquiv p.1.1 = p.1.1 := ψ.toEquiv.injective hfix
      rw [hzEq] at hgt; linarith [mem_closedBall_zero_iff.mp p.1.2]
    let u' : ClosedD2 := ⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr hnorm_le⟩
    refine ⟨u', fun j => ?_, ?_⟩
    · have hdist : δ_s j ≤ ‖ψ.toEquiv p.1.1 - u_s j‖ := by
        by_contra hlt; push Not at hlt
        let w : Euc2 := (δ_s j)⁻¹ • (ψ.toEquiv p.1.1 - u_s j)
        have hw1 : ‖w‖ < 1 := by
          dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j),
            inv_mul_eq_div, div_lt_one (hδ0 j)]; exact hlt
        have hmap := hψ_map j w hw1.le
        have hEq : u_s j + δ_s j • w = ψ.toEquiv p.1.1 := by
          dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
        rw [hEq] at hmap
        have hzEq : punctureCenter g j + punctureRadius g • w = p.1.1 := ψ.toEquiv.injective hmap
        have hlt2 : ‖p.1.1 - punctureCenter g j‖ < punctureRadius g := by
          rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
          nlinarith [punctureRadius_pos hg]
        exact not_le_of_gt hlt2 (hp j)
      have hnormEq : ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖ = ‖ψ.toEquiv p.1.1 - u_s j‖ := by
        dsimp only [u', u_s]
        have h1 : (e j).1.center = euc2ToComplex_A9 (euc2ToComplex_A9.symm (e j).1.center) :=
          (LinearIsometryEquiv.apply_symm_apply _ _).symm
        conv_lhs => rw [h1]
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      rw [hnormEq]; exact hdist
    · rw [hbaseM_eq (handleToEuc4 p)]
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rfl

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_oaiStage_to_smoothModelSurface
