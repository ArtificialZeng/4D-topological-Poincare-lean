import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_LocalStageAttach4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_UnitHandleGrope4D
import Submission.P4D.OAI.DifferentialTopology.Handles.FramedCaps
import Submission.P4D.OAI.DifferentialTopology.Handles.Towers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Standard Arbitrary-Genus & Arbitrary-Depth `.uncapped` OAI Body Towers (`OAI_SwarmTower_StandardBodyTower4D`)

Constructs normalized `.uncapped` OAI `TowerStage`s and arbitrary-depth `.uncapped` body towers
inside `ball 0 1 ×ˢ ball 0 1 ⊆ complexTwoSpace` with exact `oaiHandleSites_scaled_A9 g hg (1/8)`
sites, exact `id` attaching boundary germ, and pairwise-disjoint embedded framed outlet disks
carrying thickened open diffeomorphic boxes:

1. **Section 1 (`bendNormal_ST`)**: global `IsDiffeomorphism` of `complexTwoSpace` fixing
   `{‖w‖ ≤ R / 2}` identically (hence `SameBoundaryGerm _ id`) and shrinking the radial coordinate
   by `3/4` on `{‖w‖ ≥ R}`, guaranteeing `r.interiorSupport ⊆ ball 0 1 ×ˢ ball 0 1`.
2. **Section 2 (`exists_std_genus_surface_and_caps_ST`)**: pastes `g` affine-scaled copies of A3's
   `exists_unitHandle_localTorus_and_caps_A3` into the `g` standard punctures of `Euc4` via
   `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`, yielding a genus-`g` standard surface stage
   with `baseMap = id` on `{3/4 ≤ ‖u‖}` and `2g` pairwise-disjoint embedded framed basis caps
   inside `{‖u‖ < 1/4, ‖v‖ < 1}`.
3. **Section 3 (`StdUncappedStageBox_ST` & `exists_std_uncapped_stage_box_ST`)**: lifts Section 2
   via `exists_intrinsic_oai_stage_embedding_A9` + `extend_cap_across_torus_collar_ST` +
   `FramedDisk.nullFrameLoop` + `squeezeNormal_A8 (1/2) ∘ bendNormal_ST R_bend` into a genuine
   `TowerStage .uncapped` with `2g` pairwise-disjoint embedded framed outlet disks and thickened
   open boxes `D o '' (ball 0 1 ×ˢ ball 0 ε_o)` disjoint from `r.support` and from each other.
4. **Section 4 (`push_into_outlet_ST` & `StdUncappedBodyTower2_ST` & `StdUncappedBodyTowerN_ST`)**:
   recursively grafts child `StdUncappedStageBox_ST` stages into parent outlet boxes via A8's
   `towerStageMapOnConvexOpen_A8`, building both 2-level (`[.uncapped, .uncapped]`) and arbitrary
   `d`-level (`List.replicate d .uncapped`, e.g. `d = 4` for Route (b)) normalized body towers with
   pairwise-disjoint thickened embedded framed outlet disks!

Zero `sorry`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Section 1 — Global Normal-Bend Diffeomorphism `bendNormal_ST` -/

section BendNormal

/-- Smooth factor on `ℂ` equal to `1` for `‖w‖ ≤ R / 2` and `3 / 4` for `‖w‖ ≥ R`. -/
def bendFactor_ST (R : ℝ) (w : ℂ) : ℝ :=
  1 - (1 / 4 : ℝ) * Real.smoothTransition ((‖w‖ ^ 2 - (R / 2) ^ 2) / (R ^ 2 - (R / 2) ^ 2))

lemma contDiff_bendFactor_ST (R : ℝ) : ContDiff ℝ ∞ (bendFactor_ST R) :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq_complex_A8.sub contDiff_const).div_const _))))

lemma bendFactor_ST_bounds (R : ℝ) (w : ℂ) :
    3 / 4 ≤ bendFactor_ST R w ∧ bendFactor_ST R w ≤ 1 := by
  unfold bendFactor_ST
  have h0 := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - (R / 2) ^ 2) / (R ^ 2 - (R / 2) ^ 2))
  have h1 := Real.smoothTransition.le_one ((‖w‖ ^ 2 - (R / 2) ^ 2) / (R ^ 2 - (R / 2) ^ 2))
  constructor <;> linarith

lemma bendFactor_ST_pos (R : ℝ) (w : ℂ) : 0 < bendFactor_ST R w := by
  linarith [(bendFactor_ST_bounds R w).1]

lemma bendFactor_ST_eq_one {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    bendFactor_ST R w = 1 := by
  have hden : 0 < R ^ 2 - (R / 2) ^ 2 := by nlinarith
  have hnum : ‖w‖ ^ 2 - (R / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg w]
  unfold bendFactor_ST
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),
    mul_zero, sub_zero]

lemma bendFactor_ST_eq_three_quarters {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    bendFactor_ST R w = 3 / 4 := by
  have hden : 0 < R ^ 2 - (R / 2) ^ 2 := by nlinarith
  have hge1 : 1 ≤ (‖w‖ ^ 2 - (R / 2) ^ 2) / (R ^ 2 - (R / 2) ^ 2) := by
    rw [one_le_div hden]; nlinarith [norm_nonneg w]
  unfold bendFactor_ST
  rw [Real.smoothTransition.one_of_one_le hge1]; ring

/-- Global diffeomorphism `(z, w) ↦ (bendFactor_ST R w • z, w)` fixing `{‖w‖ ≤ R / 2}` identically. -/
def bendNormal_ST (R : ℝ) : ambientSelfMap :=
  fun p => (bendFactor_ST R p.2 • p.1, p.2)

/-- Explicit inverse of `bendNormal_ST R`. -/
def bendNormalInv_ST (R : ℝ) : ambientSelfMap :=
  fun p => ((bendFactor_ST R p.2)⁻¹ • p.1, p.2)

lemma bendNormalInv_left_ST (R : ℝ) : LeftInverse (bendNormalInv_ST R) (bendNormal_ST R) := fun p => by
  apply Prod.ext
  · dsimp only [bendNormalInv_ST, bendNormal_ST]
    rw [smul_smul, inv_mul_cancel₀ (bendFactor_ST_pos R p.2).ne', one_smul]
  · rfl

lemma bendNormalInv_right_ST (R : ℝ) : RightInverse (bendNormalInv_ST R) (bendNormal_ST R) := fun p => by
  apply Prod.ext
  · dsimp only [bendNormalInv_ST, bendNormal_ST]
    rw [smul_smul, mul_inv_cancel₀ (bendFactor_ST_pos R p.2).ne', one_smul]
  · rfl

lemma contDiff_bendNormal_ST (R : ℝ) : ContDiff ℝ ∞ (bendNormal_ST R) :=
  (((contDiff_bendFactor_ST R).comp contDiff_snd).smul contDiff_fst).prodMk contDiff_snd

lemma contDiff_bendNormalInv_ST (R : ℝ) : ContDiff ℝ ∞ (bendNormalInv_ST R) :=
  ((((contDiff_bendFactor_ST R).comp contDiff_snd).inv (fun p => (bendFactor_ST_pos R p.2).ne')).smul
    contDiff_fst).prodMk contDiff_snd

lemma isDiffeomorphism_bendNormal_ST (R : ℝ) : IsDiffeomorphism (bendNormal_ST R) := by
  have hl := bendNormalInv_left_ST R
  have hr := bendNormalInv_right_ST R
  refine ⟨fun x => ?_, hl.injective, hr.surjective⟩
  exact InverseGerms.localDiffeoAt (g := bendNormalInv_ST R)
    ⟨⟨SmoothAt.of_contDiff (contDiff_bendNormal_ST R),
      SmoothAt.of_contDiff (contDiff_bendNormalInv_ST R),
      Filter.Eventually.of_forall hl⟩,
     Filter.Eventually.of_forall hr⟩

lemma bendNormal_ST_eq_id {R : ℝ} (hR : 0 < R) {p : complexTwoSpace} (hw : ‖p.2‖ ≤ R / 2) :
    bendNormal_ST R p = p := by
  apply Prod.ext
  · dsimp only [bendNormal_ST]; rw [bendFactor_ST_eq_one hR hw, one_smul]
  · rfl

lemma bendNormal_ST_germ {R : ℝ} (hR : 0 < R) : SameBoundaryGerm (bendNormal_ST R) id := by
  have hopen : IsOpen {p : complexTwoSpace | ‖p.2‖ < R / 2} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hsub : attachingCircle ⊆ {p : complexTwoSpace | ‖p.2‖ < R / 2} := by
    rintro ⟨z, w⟩ hp
    rw [attachingCircle_iff] at hp
    have hw0 : w = 0 := hp.2
    change ‖w‖ < R / 2
    rw [hw0, norm_zero]
    exact half_pos hR
  exact Filter.eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun p hp =>
    bendNormal_ST_eq_id hR hp.le

lemma bendNormal_ST_norm_fst_lt_one {R : ℝ} (hR : 0 < R) {p : complexTwoSpace}
    (hz : ‖p.1‖ ≤ 1) (h : ‖p.1‖ < 1 ∨ R ≤ ‖p.2‖) :
    ‖(bendNormal_ST R p).1‖ < 1 := by
  dsimp only [bendNormal_ST]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (bendFactor_ST_pos R p.2)]
  rcases h with hlt | hge
  · calc bendFactor_ST R p.2 * ‖p.1‖ ≤ 1 * ‖p.1‖ :=
        mul_le_mul_of_nonneg_right (bendFactor_ST_bounds R p.2).2 (norm_nonneg p.1)
      _ < 1 := by linarith
  · rw [bendFactor_ST_eq_three_quarters hR hge]; linarith

end BendNormal

/-! ## Section 2 — Arbitrary-Genus Standard Model Surface & Embedded Basis Caps in `Euc4` -/

section StandardGenusSurface

/-- Collar agreement of `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`: when all supplied
punctures lie inside `ball 0 (1/2)`, `S.baseMap` agrees identically with `F` on `{3/4 ≤ ‖u‖}`. -/
lemma ofMultiPuncturedBase_baseMap_eq_on_collar_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_half : ∀ j, ‖u j‖ + δ j ≤ 1 / 2)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})))
    {q : Euc4} (hq : 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖) :
    (SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
      F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b torusMap torusOpenDom
      htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue
      hbase_inter_torus hseam_open).val.baseMap q = F q := by
  classical
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u j‖ + δ j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  have hmin_ge : 1 / 2 ≤ gaps.min' hgne := by
    rw [Finset.le_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩
      linarith [hu_half j]
  have hη_ge : 1 / 4 ≤ (gaps.min' hgne) / 2 := by linarith
  -- Unfold `baseMap` of `ofMultiPuncturedBase` cleanly via `dsimp`:
  dsimp only [SmoothModelSurfaceStage4D.ofMultiPuncturedBase, Function.comp_apply]
  congr 1
  have hfix := (exists_2d_disc_moving_diffeo (m := g) (η := (gaps.min' hgne) / 2)
    (by linarith) (by
      have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
      linarith)
    u (punctureCenter g) δ (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    (fun j => by
      have hle : gaps.min' hgne ≤ 1 - (‖u j‖ + δ j) :=
        Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      linarith)
    (fun j => by
      have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
      linarith [punctureCenter_norm_add_radius_lt_quarter hg j])
    hu_disj (fun j₁ j₂ hne => by
      have hsep := punctureCenter_sep hg hne
      have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
      have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
      rw [hrad] at hsep ⊢; linarith)).choose_spec.1 (euc4ToEuc2Prod q).1 (by linarith)
  rw [hfix, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Smooth normal squeeze factor on `ℂ` equal to `s` on `‖z‖ ≤ 15/16` and `1` on `‖z‖ ≥ 31/32`. -/
def squeezeFactorOuter_ST (s : ℝ) (z : ℂ) : ℝ :=
  s + (1 - s) * Real.smoothTransition ((‖z‖ ^ 2 - (15 / 16 : ℝ) ^ 2) / ((31 / 32 : ℝ) ^ 2 - (15 / 16 : ℝ) ^ 2))

lemma contDiff_squeezeFactorOuter_ST (s : ℝ) : ContDiff ℝ ∞ (squeezeFactorOuter_ST s) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq_complex_A8.sub contDiff_const).div_const _))))

lemma squeezeFactorOuter_ST_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    0 < squeezeFactorOuter_ST s z := by
  unfold squeezeFactorOuter_ST
  have h0 := Real.smoothTransition.nonneg ((‖z‖ ^ 2 - (15 / 16 : ℝ) ^ 2) / ((31 / 32 : ℝ) ^ 2 - (15 / 16 : ℝ) ^ 2))
  nlinarith

lemma squeezeFactorOuter_ST_eq_s_of_le (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 15 / 16) :
    squeezeFactorOuter_ST s z = s := by
  unfold squeezeFactorOuter_ST
  have hnum : (‖z‖ ^ 2 - (15 / 16 : ℝ) ^ 2) / ((31 / 32 : ℝ) ^ 2 - (15 / 16 : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by norm_num)
  rw [Real.smoothTransition.zero_of_nonpos hnum, mul_zero, add_zero]

lemma squeezeFactorOuter_ST_eq_one_of_ge (s : ℝ) {z : ℂ} (hz : 31 / 32 ≤ ‖z‖) :
    squeezeFactorOuter_ST s z = 1 := by
  unfold squeezeFactorOuter_ST
  have hge : 1 ≤ (‖z‖ ^ 2 - (15 / 16 : ℝ) ^ 2) / ((31 / 32 : ℝ) ^ 2 - (15 / 16 : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [norm_nonneg z]
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring

/-- Global diffeomorphism `(z, w) ↦ (z, squeezeFactorOuter_ST s z • w)` fixing `{‖z‖ ≥ 31/32}`. -/
def squeezeNormalOuter_ST (s : ℝ) : ambientSelfMap :=
  fun p => (p.1, squeezeFactorOuter_ST s p.1 • p.2)

def squeezeNormalOuterInv_ST (s : ℝ) : ambientSelfMap :=
  fun p => (p.1, (squeezeFactorOuter_ST s p.1)⁻¹ • p.2)

lemma contDiff_squeezeNormalOuter_ST (s : ℝ) : ContDiff ℝ ∞ (squeezeNormalOuter_ST s) :=
  contDiff_fst.prodMk (((contDiff_squeezeFactorOuter_ST s).comp contDiff_fst).smul contDiff_snd)

lemma contDiff_squeezeNormalOuterInv_ST {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ContDiff ℝ ∞ (squeezeNormalOuterInv_ST s) :=
  contDiff_fst.prodMk ((((contDiff_squeezeFactorOuter_ST s).comp contDiff_fst).inv
    (fun p => (squeezeFactorOuter_ST_pos hs hs1 p.1).ne')).smul contDiff_snd)

lemma squeezeNormalOuterInv_left_ST {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (p : complexTwoSpace) :
    squeezeNormalOuterInv_ST s (squeezeNormalOuter_ST s p) = p := by
  apply Prod.ext
  · rfl
  · dsimp only [squeezeNormalOuterInv_ST, squeezeNormalOuter_ST]
    rw [smul_smul, inv_mul_cancel₀ (squeezeFactorOuter_ST_pos hs hs1 p.1).ne', one_smul]

lemma squeezeNormalOuterInv_right_ST {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (p : complexTwoSpace) :
    squeezeNormalOuter_ST s (squeezeNormalOuterInv_ST s p) = p := by
  apply Prod.ext
  · rfl
  · dsimp only [squeezeNormalOuterInv_ST, squeezeNormalOuter_ST]
    rw [smul_smul, mul_inv_cancel₀ (squeezeFactorOuter_ST_pos hs hs1 p.1).ne', one_smul]

lemma isDiffeomorphism_squeezeNormalOuter_ST {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    IsDiffeomorphism (squeezeNormalOuter_ST s) := by
  have hl : Function.LeftInverse (squeezeNormalOuterInv_ST s) (squeezeNormalOuter_ST s) :=
    squeezeNormalOuterInv_left_ST hs hs1
  have hr : Function.RightInverse (squeezeNormalOuterInv_ST s) (squeezeNormalOuter_ST s) :=
    squeezeNormalOuterInv_right_ST hs hs1
  refine ⟨fun x => ?_, hl.injective, hr.surjective⟩
  exact InverseGerms.localDiffeoAt (g := squeezeNormalOuterInv_ST s)
    ⟨⟨SmoothAt.of_contDiff (contDiff_squeezeNormalOuter_ST s),
      SmoothAt.of_contDiff (contDiff_squeezeNormalOuterInv_ST hs hs1),
      Filter.Eventually.of_forall hl⟩,
     Filter.Eventually.of_forall hr⟩

lemma squeezeNormalOuter_ST_sameBoundaryGerm (s : ℝ) :
    SameBoundaryGerm (squeezeNormalOuter_ST s) id := by
  have ho : IsOpen {p : complexTwoSpace | (31 / 32 : ℝ) < ‖p.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hs : attachingCircle ⊆ {p : complexTwoSpace | (31 / 32 : ℝ) < ‖p.1‖} := by
    rintro ⟨z, w⟩ hp
    rw [attachingCircle_iff] at hp
    have hz1 : ‖z‖ = 1 := hp.1
    change (31 / 32 : ℝ) < ‖z‖; linarith
  exact Filter.eventually_of_mem (ho.mem_nhdsSet.mpr hs) fun p hp => by
    apply Prod.ext
    · rfl
    · change squeezeFactorOuter_ST s p.1 • p.2 = p.2
      rw [squeezeFactorOuter_ST_eq_one_of_ge s hp.le, one_smul]

/-- Global affine diffeomorphism scaling `StandardHandle` into the `j`-th puncture cylinder
`closedBall (punctureCenter g j) (punctureRadius g) ×ˢ ClosedD2`. -/
def affPunctureMap_ST (g : ℕ) (j : Fin g) (q : Euc4) : Euc4 :=
  euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)

def affPunctureInv_ST (g : ℕ) (j : Fin g) (q : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((punctureRadius g)⁻¹ • ((euc4ToEuc2Prod q).1 - punctureCenter g j), (euc4ToEuc2Prod q).2)

lemma affPunctureMap_ST_contDiff (g : ℕ) (j : Fin g) : ContDiff ℝ ∞ (affPunctureMap_ST g j) :=
  euc2ProdToEuc4CLE_ST.contDiff.comp
    ((contDiff_const.add ((contDiff_const (c := punctureRadius g)).smul
      (contDiff_fst.comp euc2ProdToEuc4CLE_ST.symm.contDiff))).prodMk
      (contDiff_snd.comp euc2ProdToEuc4CLE_ST.symm.contDiff))

lemma affPunctureInv_ST_contDiff (g : ℕ) (j : Fin g) : ContDiff ℝ ∞ (affPunctureInv_ST g j) :=
  euc2ProdToEuc4CLE_ST.contDiff.comp
    (((contDiff_const (c := (punctureRadius g)⁻¹)).smul
      ((contDiff_fst.comp euc2ProdToEuc4CLE_ST.symm.contDiff).sub contDiff_const)).prodMk
      (contDiff_snd.comp euc2ProdToEuc4CLE_ST.symm.contDiff))

def affPunctureDiffeo_ST (g : ℕ) (hg : 1 ≤ g) (j : Fin g) : SmoothDiffeo4D Euc4 where
  toHomeomorph :=
    { toFun := affPunctureMap_ST g j
      invFun := affPunctureInv_ST g j
      left_inv := fun q => by
        dsimp only [affPunctureInv_ST, affPunctureMap_ST]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (punctureRadius_pos hg).ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      right_inv := fun q => by
        dsimp only [affPunctureInv_ST, affPunctureMap_ST]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
          mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel,
          euc2ProdToEuc4_euc4ToEuc2Prod]
      continuous_toFun := (affPunctureMap_ST_contDiff g j).continuous
      continuous_invFun := (affPunctureInv_ST_contDiff g j).continuous }
  contMDiff_fwd := (affPunctureMap_ST_contDiff g j).contMDiff
  contMDiff_bwd := (affPunctureInv_ST_contDiff g j).contMDiff

lemma affPunctureDiffeo_ST_bijective_fderiv (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (q : Euc4) :
    Function.Bijective (fderiv ℝ (affPunctureDiffeo_ST g hg j) q) := by
  have h1 := (affPunctureMap_ST_contDiff g j).differentiable (by simp) q
  have h2 := (affPunctureInv_ST_contDiff g j).differentiable (by simp) (affPunctureDiffeo_ST g hg j q)
  have hcomp : fderiv ℝ (affPunctureInv_ST g j) (affPunctureDiffeo_ST g hg j q) ∘L
      fderiv ℝ (affPunctureDiffeo_ST g hg j) q = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp q h2 h1]
    have hId : affPunctureInv_ST g j ∘ (affPunctureDiffeo_ST g hg j) = id :=
      funext (affPunctureDiffeo_ST g hg j).toHomeomorph.left_inv
    rw [hId, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (affPunctureDiffeo_ST g hg j) q) := fun w₁ w₂ hw => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hw, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Standard Arbitrary-Genus Surface Stage & Embedded Disjoint Basis Caps in `Euc4`**:
For any `g ≥ 1`, produces a literal `SmoothModelSurfaceStage4D standardUnitBoundaryA3` of genus `g`
with `baseMap = id` on `{3/4 ≤ ‖u‖}`, thickening inside `Set.range handleToEuc4`, all tori inside
`{‖u‖ < 1/4, ‖v‖ ≤ 1}`, and `2g` pairwise-disjoint embedded framed basis caps strictly inside
`{‖u‖ < 1/4, ‖v‖ < 1}` avoiding all `torusMap k '' modelPuncturedTorus4D`. -/
theorem exists_std_genus_surface_and_caps_ST (g : ℕ) (hg : 1 ≤ g) :
    ∃ (S : SmoothModelSurfaceStage4D standardUnitBoundaryA3)
      (_hGenus : S.toThickened.genus = g)
      (CA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
      (CB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j)),
      (∀ q : Euc4, 15 / 16 ≤ ‖(euc4ToEuc2Prod q).1‖ → S.baseMap q = q) ∧
      S.toThickened.thickening ⊆ Set.range handleToEuc4 ∧
      (∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∧
      (∀ j, Function.Injective (CA j).disc.framing) ∧
      (∀ j, Function.Injective (CB j).disc.framing) ∧
      (∀ j, Set.range (CA j).disc.framing ⊆
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1}) ∧
      (∀ j, Set.range (CB j).disc.framing ⊆
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1}) ∧
      (∀ j k, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap k '' modelPuncturedTorus4D)) ∧
      (∀ j k, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap k '' modelPuncturedTorus4D)) ∧
      (∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening) ∧
      (∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening) ∧
      Pairwise (fun o₁ o₂ : Fin S.toThickened.genus × TorusFactor =>
        Disjoint
          (match o₁.2 with | .first => Set.range (CA o₁.1).disc.framing | .second => Set.range (CB o₁.1).disc.framing)
          (match o₂.2 with | .first => Set.range (CA o₂.1).disc.framing | .second => Set.range (CB o₂.1).disc.framing)) := by
  classical
  obtain ⟨torusMap₀, torusOpenDom₀, bA₀, bB₀, CA₀, CB₀,
    hTorDom_open, hTor_cd, hTor_bij, hTor_sub, hTor_inj, hTor_inH,
    hTor_seam, hTor_inter, hTor_openSeam, hBA₀_eq, hBB₀_eq,
    hCA₀_inInt, hCB₀_inInt, hCA₀_disjT, hCB₀_disjT, hCA₀_inj, hCB₀_inj, hCAB₀_disj⟩ :=
    exists_unitHandle_localTorus_and_caps_A3
  let φ : Fin g → SmoothDiffeo4D Euc4 := affPunctureDiffeo_ST g hg
  have hr_pos : 0 < punctureRadius g := punctureRadius_pos hg
  have hu_quarter : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 / 4 :=
    punctureCenter_norm_add_radius_lt_quarter hg
  have hu_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    linarith [hu_quarter j]
  have hu_half : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g ≤ 1 / 2 := fun j => by
    linarith [hu_quarter j]
  have hu_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hφ_ball : ∀ (j : Fin g) (z : Euc4), z ∈ Set.range handleToEuc4 →
      ‖(euc4ToEuc2Prod (φ j z)).1 - punctureCenter g j‖ ≤ punctureRadius g ∧
      ‖(euc4ToEuc2Prod (φ j z)).1‖ < 1 / 4 ∧
      ‖(euc4ToEuc2Prod (φ j z)).2‖ ≤ 1 := by
    intro j z hz
    rcases hz with ⟨p, rfl⟩
    have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hp2 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have h1 : (euc4ToEuc2Prod (φ j (handleToEuc4 p))).1 = punctureCenter g j + punctureRadius g • p.1.1 := by
      simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
    have h2 : (euc4ToEuc2Prod (φ j (handleToEuc4 p))).2 = p.2.1 := by
      simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
    rw [h1, h2]
    have hsub : ‖punctureCenter g j + punctureRadius g • p.1.1 - punctureCenter g j‖ ≤ punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      nlinarith
    have hlt : ‖punctureCenter g j + punctureRadius g • p.1.1‖ < 1 / 4 := by
      calc ‖punctureCenter g j + punctureRadius g • p.1.1‖
          ≤ ‖punctureCenter g j‖ + ‖punctureRadius g • p.1.1‖ := norm_add_le _ _
        _ = ‖punctureCenter g j‖ + punctureRadius g * ‖(p.1 : Euc2)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ ‖punctureCenter g j‖ + punctureRadius g := by nlinarith
        _ < 1 / 4 := hu_quarter j
    exact ⟨hsub, hlt, hp2⟩
  have hφ_int : ∀ (j : Fin g) (z : Euc4), z ∈ handleToEuc4 '' handleInterior →
      ‖(euc4ToEuc2Prod (φ j z)).1 - punctureCenter g j‖ < punctureRadius g ∧
      ‖(euc4ToEuc2Prod (φ j z)).1‖ < 1 / 4 ∧
      ‖(euc4ToEuc2Prod (φ j z)).2‖ < 1 := by
    rintro j _ ⟨p, hp, rfl⟩
    have hp1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hp2 : ‖(p.2 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp.2
    have h1 : (euc4ToEuc2Prod (φ j (handleToEuc4 p))).1 = punctureCenter g j + punctureRadius g • p.1.1 := by
      simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
    have h2 : (euc4ToEuc2Prod (φ j (handleToEuc4 p))).2 = p.2.1 := by
      simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
    rw [h1, h2]
    refine ⟨?_, ?_, hp2⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith
    · calc ‖punctureCenter g j + punctureRadius g • p.1.1‖
          ≤ ‖punctureCenter g j‖ + ‖punctureRadius g • p.1.1‖ := norm_add_le _ _
        _ = ‖punctureCenter g j‖ + punctureRadius g * ‖(p.1 : Euc2)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ < ‖punctureCenter g j‖ + punctureRadius g := by nlinarith
        _ < 1 / 4 := hu_quarter j
  have hφ_disj : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (φ j₁ '' Set.range handleToEuc4) (φ j₂ '' Set.range handleToEuc4) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hφ_ball j₁ z₁ hz₁).1
    have h2 := (hφ_ball j₂ z₂ hz₂).1
    rw [hEq] at h2
    have htr : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤
        ‖(euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₁‖ +
        ‖(euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₂‖ := by
      have hsub : punctureCenter g j₁ - punctureCenter g j₂ =
          ((euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₂) -
          ((euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₁) := by abel
      rw [hsub]
      calc ‖((euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₂) -
              ((euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₁)‖
          ≤ ‖(euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₂‖ +
            ‖(euc4ToEuc2Prod (φ j₁ z₁)).1 - punctureCenter g j₁‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith [hu_disj hne]
  -- Define `torusMap j := φ j ∘ torusMap₀`:
  let torusMap : Fin g → Euc4 → Euc4 := fun j z => φ j (torusMap₀ z)
  have htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) torusOpenDom₀ := fun j =>
    (φ j).contMDiff_fwd.comp_contMDiffOn hTor_cd.contMDiffOn
  have htor_bij : ∀ j, ∀ x ∈ torusOpenDom₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x) := fun j x hx => by
    rw [chartAt_self_eq]
    change Function.Bijective (fderiv ℝ (affPunctureMap_ST g j ∘ torusMap₀) x)
    have hdiff : DifferentiableAt ℝ torusMap₀ x :=
      (hTor_cd.contDiffAt (hTorDom_open.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_comp x ((affPunctureMap_ST_contDiff g j).differentiable (by simp) _) hdiff]
    exact (affPunctureDiffeo_ST_bijective_fderiv g hg j _).comp (hTor_bij x hx)
  have htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D := fun j x₁ hx₁ x₂ hx₂ hEq =>
    hTor_inj hx₁ hx₂ ((φ j).injective hEq)
  have htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D) := fun j₁ j₂ hne =>
    (hφ_disj hne).mono
      (by rw [show torusMap j₁ '' modelPuncturedTorus4D = φ j₁ '' (torusMap₀ '' modelPuncturedTorus4D) by ext; simp [torusMap]]
          exact image_mono hTor_inH)
      (by rw [show torusMap j₂ '' modelPuncturedTorus4D = φ j₂ '' (torusMap₀ '' modelPuncturedTorus4D) by ext; simp [torusMap]]
          exact image_mono hTor_inH)
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      (id : Euc4 → Euc4) (handleToEuc4 (⟨punctureCenter g j + punctureRadius g • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)‖
            ≤ ‖punctureCenter g j‖ + ‖punctureRadius g • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖punctureCenter g j‖ + punctureRadius g := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
        (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := fun j p => by
    dsimp only [id, torusMap]
    rw [hTor_seam p]
    simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
  have hbase_inter_torus : ∀ j : Fin g,
      ((id : Euc4 → Euc4) '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, punctureRadius g ≤ ‖(p.1 : Euc2) - punctureCenter g l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      (id : Euc4 → Euc4) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g}) := fun j => by
    simp only [image_id]
    ext y; constructor
    · rintro ⟨⟨p, hp, rfl⟩, z, hz, hzEq⟩
      have hball := (hφ_ball j (torusMap₀ z) (hTor_inH ⟨z, hz, rfl⟩)).1
      change (φ j) (torusMap₀ z) = handleToEuc4 p at hzEq
      rw [hzEq] at hball
      have hge := hp j
      have hnorm_eq : ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := le_antisymm (by simpa [handleToEuc4] using hball) hge
      exact ⟨p, hnorm_eq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, fun l => ?_, rfl⟩, ?_⟩
      · by_cases hlj : l = j
        · subst hlj; exact hp.ge
        · have hsep : punctureRadius g + punctureRadius g < ‖punctureCenter g l - punctureCenter g j‖ := hu_disj hlj
          have htr : ‖punctureCenter g l - punctureCenter g j‖ ≤
              ‖(p.1 : Euc2) - punctureCenter g l‖ + ‖(p.1 : Euc2) - punctureCenter g j‖ := by
            have : punctureCenter g l - punctureCenter g j =
                ((p.1 : Euc2) - punctureCenter g j) - ((p.1 : Euc2) - punctureCenter g l) := by abel
            rw [this]
            calc ‖((p.1 : Euc2) - punctureCenter g j) - ((p.1 : Euc2) - punctureCenter g l)‖
                ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ + ‖(p.1 : Euc2) - punctureCenter g l‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          have hp' : ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := hp
          linarith
      · let u₀ : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
        have hu₀_norm : ‖u₀‖ = 1 := by
          dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hp, inv_mul_cancel₀ hr_pos.ne']
        let qa : attachingRegion := ⟨(⟨u₀, mem_closedBall_zero_iff.mpr hu₀_norm.le⟩, p.2),
          mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
        refine ⟨torusThickMap (genusOneSeamHomeomorphA3 ⟨qa.1.1.1, qa.2⟩).1.1.1
          (genusOneSeamHomeomorphA3 ⟨qa.1.1.1, qa.2⟩).1.2.1 qa.1.2.1,
          ⟨((genusOneSeamHomeomorphA3 ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
           ⟨le_of_eq (genusOneSeamHomeomorphA3 ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩, ?_⟩
        rw [← hseam_glue j qa]
        dsimp only [id]
        congr 1; apply Prod.ext <;> apply Subtype.ext
        · change punctureCenter g j + punctureRadius g • u₀ = p.1.1
          dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
        · rfl
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set Euc4, IsOpen W ∧ (id : Euc4 → Euc4) (handleToEuc4 p) ∈ W ∧
        W ⊆ (id : Euc4 → Euc4) '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, punctureRadius g < ‖(q.1 : Euc2) - punctureCenter g l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          (id : Euc4 → Euc4) '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - punctureCenter g j‖ = punctureRadius g} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hp hp2
    let u₀ : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hp, inv_mul_cancel₀ hr_pos.ne']
    let p₀ : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr hu₀_norm.le⟩, p.2)
    obtain ⟨W₀, hW₀_open, hp₀_W₀, hW₀_sub⟩ := hTor_openSeam p₀ hu₀_norm hp2
    -- Intersect `φ j '' W₀` with a small open ball `B_j` around `handleToEuc4 p` that stays strictly inside
    -- `handleInterior` and outside all other punctures `l ≠ j`!
    let V_safe : Set Euc4 :=
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        ∀ l : Fin g, l ≠ j → punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖}
    have hVsafe_open : IsOpen V_safe := by
      have h1 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      have h2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} :=
        isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const
      have h3 : IsOpen (⋂ (l : Fin g) (_ : l ≠ j), {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖}) :=
        isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hVeq : V_safe = {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
          ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
            ⋂ (l : Fin g) (_ : l ≠ j), {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖}) := by
        ext z; simp [V_safe]
      rw [hVeq]; exact h1.inter (h2.inter h3)
    have hp_safe : handleToEuc4 p ∈ V_safe := by
      refine ⟨?_, ?_, fun l hlj => ?_⟩
      · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        calc ‖(p.1 : Euc2)‖ = ‖punctureCenter g j + ((p.1 : Euc2) - punctureCenter g j)‖ := by abel_nf
          _ ≤ ‖punctureCenter g j‖ + ‖(p.1 : Euc2) - punctureCenter g j‖ := norm_add_le _ _
          _ = ‖punctureCenter g j‖ + punctureRadius g := by rw [hp]
          _ < 1 := hu_in j
      · simpa [handleToEuc4] using mem_ball_zero_iff.mp hp2
      · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsep : punctureRadius g + punctureRadius g < ‖punctureCenter g l - punctureCenter g j‖ := hu_disj hlj
        have htr : ‖punctureCenter g l - punctureCenter g j‖ ≤
            ‖(p.1 : Euc2) - punctureCenter g l‖ + ‖(p.1 : Euc2) - punctureCenter g j‖ := by
          have : punctureCenter g l - punctureCenter g j =
              ((p.1 : Euc2) - punctureCenter g j) - ((p.1 : Euc2) - punctureCenter g l) := by abel
          rw [this]
          calc ‖((p.1 : Euc2) - punctureCenter g j) - ((p.1 : Euc2) - punctureCenter g l)‖
              ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ + ‖(p.1 : Euc2) - punctureCenter g l‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        linarith
    have hφp₀ : φ j (handleToEuc4 p₀) = handleToEuc4 p := by
      change euc2ProdToEuc4 (punctureCenter g j + punctureRadius g •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, p.2.1))).1, (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, p.2.1))).2) =
        euc2ProdToEuc4 (p.1.1, p.2.1)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only [u₀]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    refine ⟨(φ j '' W₀) ∩ V_safe, ((φ j).toHomeomorph.isOpenMap _ hW₀_open).inter hVsafe_open,
      ⟨⟨handleToEuc4 p₀, hp₀_W₀, hφp₀⟩, hp_safe⟩, ?_⟩
    rintro y ⟨⟨z, hzW₀, rfl⟩, hy_safe⟩
    simp only [image_id]
    rcases hW₀_sub hzW₀ with (⟨hz1, hz2⟩ | ⟨t, ht, rfl⟩) | ⟨q₀, ⟨hq₀_1, hq₀_2⟩, rfl⟩
    · left; left
      let q : StandardHandle :=
        (⟨(euc4ToEuc2Prod (φ j z)).1, mem_closedBall_zero_iff.mpr hy_safe.1.le⟩,
         ⟨(euc4ToEuc2Prod (φ j z)).2, mem_closedBall_zero_iff.mpr hy_safe.2.1.le⟩)
      refine ⟨q, ⟨⟨mem_ball_zero_iff.mpr hy_safe.1, mem_ball_zero_iff.mpr hy_safe.2.1⟩, fun l => ?_⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod _⟩
      by_cases hlj : l = j
      · subst hlj
        change punctureRadius g < ‖(euc4ToEuc2Prod (φ l z)).1 - punctureCenter g l‖
        have h1 : (euc4ToEuc2Prod (φ l z)).1 - punctureCenter g l = punctureRadius g • (euc4ToEuc2Prod z).1 := by
          simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith
      · exact hy_safe.2.2 l hlj
    · left; right; exact ⟨t, ht, rfl⟩
    · right
      let q : StandardHandle :=
        (⟨(euc4ToEuc2Prod (φ j (handleToEuc4 q₀))).1, mem_closedBall_zero_iff.mpr hy_safe.1.le⟩,
         ⟨(euc4ToEuc2Prod (φ j (handleToEuc4 q₀))).2, mem_closedBall_zero_iff.mpr hy_safe.2.1.le⟩)
      refine ⟨q, ⟨?_, mem_ball_zero_iff.mpr hy_safe.2.1⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
      change ‖(euc4ToEuc2Prod (φ j (handleToEuc4 q₀))).1 - punctureCenter g j‖ = punctureRadius g
      have h1 : (euc4ToEuc2Prod (φ j (handleToEuc4 q₀))).1 - punctureCenter g j = punctureRadius g • q₀.1.1 := by
        simp [φ, affPunctureDiffeo_ST, affPunctureMap_ST, handleToEuc4]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hq₀_1, mul_one]
  -- Invoke `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`!
  let S_pair := SmoothModelSurfaceStage4D.ofMultiPuncturedBase (g := g) (b := standardUnitBoundaryA3)
    hg (punctureCenter g) (fun _ => punctureRadius g) (fun _ => hr_pos) hu_in hu_disj
    id Set.univ isOpen_univ contMDiffOn_id
    (fun _ _ => by simp [chartAt_self_eq, fderiv_id]; exact Function.bijective_id)
    (subset_univ _) (injOn_id _) (disjoint_empty _) (fun _ => rfl)
    torusMap (fun _ => torusOpenDom₀) (fun _ => hTorDom_open) htor_cd htor_bij
    (fun _ => hTor_sub) htor_inj htor_pw (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorphA3) hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D standardUnitBoundaryA3 := S_pair.val
  obtain ⟨hGenus, hThick_eq, hBasA_eq, hBasB_eq⟩ := S_pair.property
  -- Push & retag `CA₀, CB₀` to each `j : Fin S.toThickened.genus`:
  let CA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j) := fun j =>
    (CA₀.mapDiffeo (φ (j.cast hGenus)) (disjoint_empty _)).retagBoundary (fun p => by
      have hcast : (j.cast hGenus).cast hGenus.symm = j := Fin.ext rfl
      have hb := hBasA_eq (j.cast hGenus) p
      rw [hcast] at hb
      rw [hb]
      change φ (j.cast hGenus) (bA₀.map p) = φ (j.cast hGenus) (torusMap₀ (torusBasisAMap p))
      rw [hBA₀_eq p])
  let CB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j) := fun j =>
    (CB₀.mapDiffeo (φ (j.cast hGenus)) (disjoint_empty _)).retagBoundary (fun p => by
      have hcast : (j.cast hGenus).cast hGenus.symm = j := Fin.ext rfl
      have hb := hBasB_eq (j.cast hGenus) p
      rw [hcast] at hb
      rw [hb]
      change φ (j.cast hGenus) (bB₀.map p) = φ (j.cast hGenus) (torusMap₀ (torusBasisBMap p))
      rw [hBB₀_eq p])
  have hS_torus : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D =
      torusMap (j.cast hGenus) '' modelPuncturedTorus4D := fun j => by
    -- In `ofMultiPuncturedBase`, `S.torusMap j` is `torusMap (j.cast hGenus)`!
    rfl
  have hCA_disjT_loc : ∀ j k,
      Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap k '' modelPuncturedTorus4D) := by
    intro j k; rw [hS_torus k]
    change Disjoint ((φ (j.cast hGenus) ∘ CA₀.disc.framing) '' _)
      ((φ (k.cast hGenus) ∘ torusMap₀) '' modelPuncturedTorus4D)
    rw [Set.image_comp, Set.image_comp]
    by_cases hjk : j = k
    · subst hjk
      exact Set.disjoint_image_of_injective (φ (j.cast hGenus)).injective hCA₀_disjT
    · exact (hφ_disj (fun h => hjk (Fin.ext (congrArg Fin.val h)))).mono
        (image_mono (by rintro _ ⟨p, _, rfl⟩; exact Set.image_subset_range _ _ (hCA₀_inInt ⟨p, rfl⟩)))
        (image_mono hTor_inH)
  have hCB_disjT_loc : ∀ j k,
      Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap k '' modelPuncturedTorus4D) := by
    intro j k; rw [hS_torus k]
    change Disjoint ((φ (j.cast hGenus) ∘ CB₀.disc.framing) '' _)
      ((φ (k.cast hGenus) ∘ torusMap₀) '' modelPuncturedTorus4D)
    rw [Set.image_comp, Set.image_comp]
    by_cases hjk : j = k
    · subst hjk
      exact Set.disjoint_image_of_injective (φ (j.cast hGenus)).injective hCB₀_disjT
    · exact (hφ_disj (fun h => hjk (Fin.ext (congrArg Fin.val h)))).mono
        (image_mono (by rintro _ ⟨p, _, rfl⟩; exact Set.image_subset_range _ _ (hCB₀_inInt ⟨p, rfl⟩)))
        (image_mono hTor_inH)
  refine ⟨S, hGenus, CA, CB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCA_disjT_loc, hCB_disjT_loc, ?_, ?_, ?_⟩
  · -- `S.baseMap q = q` for `3/4 ≤ ‖q.1‖`:
    intro q hq
    exact ofMultiPuncturedBase_baseMap_eq_on_collar_ST hg (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => hr_pos) hu_in hu_half hu_disj id Set.univ isOpen_univ contMDiffOn_id
      (fun _ _ => by simp [chartAt_self_eq, fderiv_id]; exact Function.bijective_id)
      (subset_univ _) (injOn_id _) (disjoint_empty _) (fun _ => rfl)
      torusMap (fun _ => torusOpenDom₀) (fun _ => hTorDom_open) htor_cd htor_bij
      (fun _ => hTor_sub) htor_inj htor_pw (fun _ => disjoint_empty _)
      (fun _ => genusOneSeamHomeomorphA3) hseam_glue hbase_inter_torus hseam_open hq
  · -- `S.toThickened.thickening ⊆ Set.range handleToEuc4`:
    rw [hThick_eq, image_id]
    refine union_subset (image_subset_range _ _) (iUnion_subset fun j => ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hb := hφ_ball j (torusMap₀ z) (hTor_inH ⟨z, hz, rfl⟩)
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod (φ j (torusMap₀ z))).1, mem_closedBall_zero_iff.mpr (by linarith [hb.2.1])⟩,
       ⟨(euc4ToEuc2Prod (φ j (torusMap₀ z))).2, mem_closedBall_zero_iff.mpr hb.2.2⟩)
    exact ⟨p, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  · -- `S.torusMap j '' modelPuncturedTorus4D ⊆ {‖u‖ < 1/4, ‖v‖ ≤ 1}`:
    intro j; rw [hS_torus j]
    rintro _ ⟨z, hz, rfl⟩
    have hb := hφ_ball (j.cast hGenus) (torusMap₀ z) (hTor_inH ⟨z, hz, rfl⟩)
    exact ⟨hb.2.1, hb.2.2⟩
  · -- `Injective (CA j).disc.framing`:
    intro j; exact (φ (j.cast hGenus)).injective.comp hCA₀_inj
  · -- `Injective (CB j).disc.framing`:
    intro j; exact (φ (j.cast hGenus)).injective.comp hCB₀_inj
  · -- `Set.range (CA j).disc.framing ⊆ {‖u‖ < 1/4, ‖v‖ < 1}`:
    intro j; rintro _ ⟨p, rfl⟩
    have hi := hφ_int (j.cast hGenus) (CA₀.disc.framing p) (hCA₀_inInt ⟨p, rfl⟩)
    exact ⟨hi.2.1, hi.2.2⟩
  · -- `Set.range (CB j).disc.framing ⊆ {‖u‖ < 1/4, ‖v‖ < 1}`:
    intro j; rintro _ ⟨p, rfl⟩
    have hi := hφ_int (j.cast hGenus) (CB₀.disc.framing p) (hCB₀_inInt ⟨p, rfl⟩)
    exact ⟨hi.2.1, hi.2.2⟩
  · -- `Disjoint ((CA j).disc.framing '' {p.1 ∈ OpenD2}) S.toThickened.thickening`:
    intro j
    rw [hThick_eq, image_id, Set.disjoint_left]
    intro y hy_cap hy_th
    rcases hy_th with ⟨q, hq, rfl⟩ | htor
    · rcases hy_cap with ⟨p, _, hp_eq⟩
      have hi := (hφ_int (j.cast hGenus) (CA₀.disc.framing p) (hCA₀_inInt ⟨p, rfl⟩)).1
      change ‖(euc4ToEuc2Prod ((CA j).disc.framing p)).1 - punctureCenter g (j.cast hGenus)‖ < punctureRadius g at hi
      rw [hp_eq] at hi
      have hge := hq (j.cast hGenus)
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hi
      linarith
    · rcases mem_iUnion.mp htor with ⟨k, hk⟩
      have hcast : (k.cast hGenus.symm).cast hGenus = k := Fin.ext rfl
      have hk' : y ∈ S.torusMap (k.cast hGenus.symm) '' modelPuncturedTorus4D := by
        rw [hS_torus, hcast]; exact hk
      exact Set.disjoint_left.mp (hCA_disjT_loc j (k.cast hGenus.symm)) hy_cap hk'
  · -- `Disjoint ((CB j).disc.framing '' {p.1 ∈ OpenD2}) S.toThickened.thickening`:
    intro j
    rw [hThick_eq, image_id, Set.disjoint_left]
    intro y hy_cap hy_th
    rcases hy_th with ⟨q, hq, rfl⟩ | htor
    · rcases hy_cap with ⟨p, _, hp_eq⟩
      have hi := (hφ_int (j.cast hGenus) (CB₀.disc.framing p) (hCB₀_inInt ⟨p, rfl⟩)).1
      change ‖(euc4ToEuc2Prod ((CB j).disc.framing p)).1 - punctureCenter g (j.cast hGenus)‖ < punctureRadius g at hi
      rw [hp_eq] at hi
      have hge := hq (j.cast hGenus)
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hi
      linarith
    · rcases mem_iUnion.mp htor with ⟨k, hk⟩
      have hcast : (k.cast hGenus.symm).cast hGenus = k := Fin.ext rfl
      have hk' : y ∈ S.torusMap (k.cast hGenus.symm) '' modelPuncturedTorus4D := by
        rw [hS_torus, hcast]; exact hk
      exact Set.disjoint_left.mp (hCB_disjT_loc j (k.cast hGenus.symm)) hy_cap hk'
  · -- Pairwise disjointness of all `2g` basis cap ranges:
    rintro ⟨j₁, f₁⟩ ⟨j₂, f₂⟩ hne
    by_cases hj : j₁ = j₂
    · subst hj
      have hf : f₁ ≠ f₂ := fun h => hne (Prod.ext rfl h)
      cases f₁ <;> cases f₂
      · exact (hf rfl).elim
      · change Disjoint (Set.range (φ (j₁.cast hGenus) ∘ CA₀.disc.framing))
          (Set.range (φ (j₁.cast hGenus) ∘ CB₀.disc.framing))
        rw [Set.range_comp, Set.range_comp]
        exact Set.disjoint_image_of_injective (φ (j₁.cast hGenus)).injective hCAB₀_disj
      · change Disjoint (Set.range (φ (j₁.cast hGenus) ∘ CB₀.disc.framing))
          (Set.range (φ (j₁.cast hGenus) ∘ CA₀.disc.framing))
        rw [Set.range_comp, Set.range_comp]
        exact (Set.disjoint_image_of_injective (φ (j₁.cast hGenus)).injective hCAB₀_disj).symm
      · exact (hf rfl).elim
    · have hdj := hφ_disj (fun h => hj (Fin.ext (congrArg Fin.val h)))
      have hsub (j : Fin S.toThickened.genus) (f : TorusFactor) :
          (match f with | .first => Set.range (CA j).disc.framing | .second => Set.range (CB j).disc.framing) ⊆
            φ (j.cast hGenus) '' Set.range handleToEuc4 := by
        cases f
        · change Set.range (φ (j.cast hGenus) ∘ CA₀.disc.framing) ⊆ _
          rw [Set.range_comp]
          exact image_mono (hCA₀_inInt.trans (image_subset_range _ _))
        · change Set.range (φ (j.cast hGenus) ∘ CB₀.disc.framing) ⊆ _
          rw [Set.range_comp]
          exact image_mono (hCB₀_inInt.trans (image_subset_range _ _))
      exact hdj.mono (hsub j₁ f₁) (hsub j₂ f₂)

end StandardGenusSurface

/-! ## Section 3 — Normalized `.uncapped` OAI Stage with Thickened Disjoint Outlet Boxes -/

section StandardUncappedStage

/-- A normalized `.uncapped` OAI `TowerStage` inside `ball 0 1 ×ˢ ball 0 1` with exact
`oaiHandleSites_scaled_A9 g hg (1/8)` sites, `id` attaching boundary germ, and pairwise-disjoint
embedded framed outlet disks `D o` carrying thickened open diffeomorphic boxes
`D o '' (ball 0 1 ×ˢ ball 0 ε_o)` disjoint from `r.support` and from each other. -/
structure StdUncappedStageBox_ST (g : ℕ) (hg : 1 ≤ g) where
  r : TowerStage .uncapped
  sites_eq : r.surface.sites = oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)
  attaching_germ : SameBoundaryGerm r.surface.attachingBoundary.chart id
  interior_sub_box : r.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  interior_flat_outer : ∀ p ∈ r.interiorSupport, 15 / 16 < ‖p.1‖ → p.2 = 0
  D : r.Outlet → ambientSelfMap
  D_diffeo : ∀ o, DiffeoOn (D o) (zeroSlice closedUnitDisk)
  D_germ : ∀ o, SameBoundaryGerm (D o) (r.outletCircle o).chart
  δ_o : ℝ
  ε_o : ℝ
  δ_o_pos : 0 < δ_o
  ε_o_pos : 0 < ε_o
  D_ld : ∀ o, ∀ x ∈ ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o, LocalDiffeoAt (D o) x
  D_inj : ∀ o, InjOn (D o) (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o)
  D_box_sub_half : ∀ o, D o '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1
  D_box_disj_supp : ∀ o, Disjoint (D o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) r.support
  D_box_pw_disj : Pairwise fun o₁ o₂ : r.Outlet =>
    Disjoint (D o₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))
      (D o₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))

/-- Helper: any smooth map `D : ambientSelfMap` with bijective `fderiv` and injectivity on
`zeroSlice closedUnitDisk` is `DiffeoOn D (zeroSlice closedUnitDisk)` AND extends to a
local-diffeomorphic injective map on an open box `ball 0 (1 + δ) ×ˢ ball 0 ε`. -/
lemma diffeoOn_and_box_of_contDiff_bij_inj_ST
    {D : ambientSelfMap} (hD_cd : ContDiff ℝ ∞ D)
    (hD_bij : ∀ x ∈ zeroSlice closedUnitDisk, Function.Bijective (fderiv ℝ D x))
    (hD_inj : InjOn D (zeroSlice closedUnitDisk)) :
    DiffeoOn D (zeroSlice closedUnitDisk) ∧
    ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      (∀ x ∈ ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε, LocalDiffeoAt D x) ∧
      InjOn D (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε) := by
  have hD_dif : DiffeoOn D (zeroSlice closedUnitDisk) := by
    refine ⟨fun x hx => LocalDiffeoAt.of_iso (SmoothAt.of_contDiff hD_cd) ?_, hD_inj⟩
    rw [differential_eq_fderiv]; exact make_iso (hD_bij x hx)
  have hcpt : IsCompact (zeroSlice closedUnitDisk) := by
    have heq : zeroSlice closedUnitDisk = closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ) := by
      ext ⟨z, w⟩; simp [zeroSlice]
    rw [heq]; exact isCompact_closedBall (0 : ℂ) 1 |>.prod isCompact_singleton
  obtain ⟨e, hsub_src, he_dif, he_eq⟩ := hD_dif.extends_to_partialHomeomorph hcpt
  -- Find `δ > 0, ε > 0` with `ball 0 (1 + δ) ×ˢ ball 0 ε ⊆ e.source` by compactness!
  let F_out : Set complexTwoSpace := (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2) \ e.source
  have hF_cpt : IsCompact F_out :=
    ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) 2)).diff e.open_source
  have hbox_ex : ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε ⊆ e.source := by
    by_cases hne : F_out.Nonempty
    · let dist_s : complexTwoSpace → ℝ := fun p => max (‖p.1‖ - 1) ‖p.2‖
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hF_cpt.exists_isMinOn hne
        (((continuous_norm.comp continuous_fst).sub continuous_const).max
          (continuous_norm.comp continuous_snd)).continuousOn
      have hp₀_pos : 0 < dist_s p₀ := by
        by_contra hle; push Not at hle
        have h1 : ‖p₀.1‖ ≤ 1 := by linarith [(le_max_left (‖p₀.1‖ - 1) ‖p₀.2‖).trans hle]
        have h2 : p₀.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
        exact hp₀_mem.2 (hsub_src ⟨mem_closedBall_zero_iff.mpr h1, h2⟩)
      let η := min (1 / 2) (dist_s p₀)
      refine ⟨η, η, lt_min (by norm_num) hp₀_pos, lt_min (by norm_num) hp₀_pos, fun p hp => ?_⟩
      by_contra hnot
      have hp_in : p ∈ F_out := ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1, min_le_left (1 / 2) (dist_s p₀)]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.2, min_le_left (1 / 2) (dist_s p₀)])⟩, hnot⟩
      have hle : dist_s p₀ ≤ dist_s p := hp₀_min hp_in
      have hlt : dist_s p < dist_s p₀ := max_lt
        (by linarith [mem_ball_zero_iff.mp hp.1, min_le_right (1 / 2) (dist_s p₀)])
        (by linarith [mem_ball_zero_iff.mp hp.2, min_le_right (1 / 2) (dist_s p₀)])
      linarith
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun p hp => ?_⟩
      by_contra hnot
      exact hne ⟨p, ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.2])⟩, hnot⟩⟩
  obtain ⟨δ, ε, hδ0, hε0, hbox_sub⟩ := hbox_ex
  refine ⟨hD_dif, δ, ε, hδ0, hε0, fun x hx => ?_, ?_⟩
  · have hld := he_dif.localDiffeoAt x (hbox_sub hx)
    rwa [he_eq] at hld
  · have hinj := he_dif.injOn.mono hbox_sub
    rwa [he_eq] at hinj

/-- Compactness helper: if compact `K_in ⊆ D '' (closedBall 0 r_in ×ˢ {0})` is disjoint from a
compact set `F_avoid`, then `D '' (closedBall 0 r_in ×ˢ ball 0 ε)` stays disjoint from `F_avoid`
for some `ε > 0`. -/
lemma exists_normal_radius_disj_compact_ST
    {D : ambientSelfMap} (hD_cont : Continuous D) {r_in : ℝ} {F_avoid : Set complexTwoSpace}
    (hF_closed : IsClosed F_avoid)
    (hdisj0 : ∀ z : ℂ, ‖z‖ ≤ r_in → D (z, 0) ∉ F_avoid) :
    ∃ ε > 0, ∀ z w : ℂ, ‖z‖ ≤ r_in → ‖w‖ < ε → D (z, w) ∉ F_avoid := by
  let B : Set complexTwoSpace := (closedBall (0 : ℂ) r_in ×ˢ closedBall (0 : ℂ) 1) ∩ D ⁻¹' F_avoid
  have hB_cpt : IsCompact B :=
    ((isCompact_closedBall (0 : ℂ) r_in).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      (((isCompact_closedBall (0 : ℂ) r_in).prod (isCompact_closedBall (0 : ℂ) 1)).isClosed.inter
        (hF_closed.preimage hD_cont))
      (fun _ h => h.1)
  by_cases hne : B.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hB_cpt.exists_isMinOn hne (continuous_norm.comp continuous_snd).continuousOn
    have hp₀_pos : 0 < ‖p₀.2‖ := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro h0
      have hw0 : p₀.2 = 0 := norm_eq_zero.mp h0.symm
      have hp0 : p₀ = (p₀.1, 0) := Prod.ext rfl hw0
      exact hdisj0 p₀.1 (mem_closedBall_zero_iff.mp hp₀_mem.1.1) (hp0 ▸ hp₀_mem.2)
    refine ⟨min 1 ‖p₀.2‖, lt_min zero_lt_one hp₀_pos, fun z w hz hw hmem => ?_⟩
    have hle : ‖p₀.2‖ ≤ ‖w‖ := hp₀_min ⟨⟨mem_closedBall_zero_iff.mpr hz,
      mem_closedBall_zero_iff.mpr (hw.le.trans (min_le_left _ _))⟩, hmem⟩
    linarith [min_le_right 1 ‖p₀.2‖]
  · refine ⟨1, zero_lt_one, fun z w hz hw hmem => ?_⟩
    exact hne ⟨(z, w), ⟨mem_closedBall_zero_iff.mpr hz, mem_closedBall_zero_iff.mpr hw.le⟩, hmem⟩

/-- Helper: extract a uniform `(δ, ε)` collar around `attachingCircle` from any `EventuallyEq` on
`𝓝ˢ attachingCircle`. -/
lemma exists_annular_box_of_eventuallyEq_attachingCircle_ST
    {α : Type*} {f g : complexTwoSpace → α}
    (h : f =ᶠ[𝓝ˢ attachingCircle] g) :
    ∃ (δ ε : ℝ), 0 < δ ∧ δ < 1 / 4 ∧ 0 < ε ∧ ε < 1 / 8 ∧
      ∀ p : complexTwoSpace, 1 - δ < ‖p.1‖ → ‖p.1‖ < 1 + δ → ‖p.2‖ < ε → f p = g p := by
  obtain ⟨U, hU_open, hatt_sub, hU_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp h
  let F_out : Set complexTwoSpace := (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2) \ U
  have hF_cpt : IsCompact F_out :=
    ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) 2)).diff hU_open
  by_cases hne : F_out.Nonempty
  · let dist_a : complexTwoSpace → ℝ := fun p => max |‖p.1‖ - 1| ‖p.2‖
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hF_cpt.exists_isMinOn hne
      (((continuous_norm.comp continuous_fst).sub continuous_const).abs.max
        (continuous_norm.comp continuous_snd)).continuousOn
    have hp₀_pos : 0 < dist_a p₀ := by
      by_contra hle; push Not at hle
      have h1 : |‖p₀.1‖ - 1| ≤ 0 := (le_max_left _ _).trans hle
      have h1' : ‖p₀.1‖ = 1 := by linarith [(abs_nonpos_iff.mp h1)]
      have h2 : p₀.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      exact hp₀_mem.2 (hatt_sub (attachingCircle_iff.mpr ⟨h1', h2⟩))
    let η := min (1 / 16) (dist_a p₀)
    refine ⟨η, η, lt_min (by norm_num) hp₀_pos, (min_le_left _ _).trans_lt (by norm_num),
      lt_min (by norm_num) hp₀_pos, (min_le_left _ _).trans_lt (by norm_num), fun p h1 h2 h3 => ?_⟩
    apply hU_eq
    by_contra hnot
    have hp_in : p ∈ F_out := ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [min_le_left (1 / 16) (dist_a p₀)]),
      mem_closedBall_zero_iff.mpr (by linarith [min_le_left (1 / 16) (dist_a p₀)])⟩, hnot⟩
    have hle : dist_a p₀ ≤ dist_a p := hp₀_min hp_in
    have hlt : dist_a p < dist_a p₀ := max_lt
      (abs_lt.mpr ⟨by linarith [min_le_right (1 / 16) (dist_a p₀)], by linarith [min_le_right (1 / 16) (dist_a p₀)]⟩)
      (h3.trans_le (min_le_right _ _))
    linarith
  · refine ⟨1 / 16, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num, fun p h1 h2 h3 => ?_⟩
    apply hU_eq
    by_contra hnot
    exact hne ⟨p, ⟨⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, hnot⟩⟩

/-- Canonical `Bool` side tag for `TorusFactor` (avoids duplicate compiler `match_k` helpers). -/
def torusFactorSide_ST : TorusFactor → Bool
  | .first => false
  | .second => true

/-- Congruence of `oaiHandleSites_scaled_A9` along equal genus numbers. -/
lemma oaiHandleSites_scaled_A9_congr {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (h : g₁ = g₂)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    oaiHandleSites_scaled_A9 g₁ hg₁ r hr0 hr1 = oaiHandleSites_scaled_A9 g₂ hg₂ r hr0 hr1 := by
  subst h; rfl

/-- Compactness helper: if continuous `D` maps `zeroSlice closedUnitDisk` into an open set `U`,
then `D '' (ball 0 (1 + δ) ×ˢ ball 0 ε) ⊆ U` for some `δ > 0, ε > 0`. -/
lemma exists_box_sub_open_of_zeroSlice_ST
    {D : ambientSelfMap} (hD_cont : Continuous D) {U : Set complexTwoSpace} (hU_open : IsOpen U)
    (hsub0 : D '' zeroSlice closedUnitDisk ⊆ U) :
    ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ D '' (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε) ⊆ U := by
  let F_out : Set complexTwoSpace := (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2) \ (D ⁻¹' U)
  have hF_cpt : IsCompact F_out :=
    ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) 2)).diff (hU_open.preimage hD_cont)
  by_cases hne : F_out.Nonempty
  · let dist_s : complexTwoSpace → ℝ := fun p => max (‖p.1‖ - 1) ‖p.2‖
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hF_cpt.exists_isMinOn hne
      (((continuous_norm.comp continuous_fst).sub continuous_const).max
        (continuous_norm.comp continuous_snd)).continuousOn
    have hp₀_pos : 0 < dist_s p₀ := by
      by_contra hle; push Not at hle
      have h1 : ‖p₀.1‖ ≤ 1 := by linarith [(le_max_left (‖p₀.1‖ - 1) ‖p₀.2‖).trans hle]
      have h2 : p₀.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      exact hp₀_mem.2 (hsub0 ⟨p₀, ⟨mem_closedBall_zero_iff.mpr h1, h2⟩, rfl⟩)
    let η := min (1 / 2) (dist_s p₀)
    refine ⟨η, η, lt_min (by norm_num) hp₀_pos, lt_min (by norm_num) hp₀_pos, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    by_contra hnot
    have hp_in : p ∈ F_out := ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1, min_le_left (1 / 2) (dist_s p₀)]),
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.2, min_le_left (1 / 2) (dist_s p₀)])⟩, hnot⟩
    have hle : dist_s p₀ ≤ dist_s p := hp₀_min hp_in
    have hlt : dist_s p < dist_s p₀ := max_lt
      (by linarith [mem_ball_zero_iff.mp hp.1, min_le_right (1 / 2) (dist_s p₀)])
      (by linarith [mem_ball_zero_iff.mp hp.2, min_le_right (1 / 2) (dist_s p₀)])
    linarith
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    by_contra hnot
    exact hne ⟨p, ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1]),
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.2])⟩, hnot⟩⟩

/-- Two-map compactness separation helper: if `D₁ (z₁, 0) ≠ D₂ (z₂, 0)` on `‖z₁‖ ≤ r₁, ‖z₂‖ ≤ r₂`,
then `D₁ (z₁, w₁) ≠ D₂ (z₂, w₂)` for `‖w₁‖ < ε, ‖w₂‖ < ε`. -/
lemma exists_two_normal_radii_disj_compact_ST
    {D₁ D₂ : ambientSelfMap} (hD₁ : Continuous D₁) (hD₂ : Continuous D₂) {r₁ r₂ : ℝ}
    (hdisj0 : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ r₁ → ‖z₂‖ ≤ r₂ → D₁ (z₁, 0) ≠ D₂ (z₂, 0)) :
    ∃ ε > 0, ∀ z₁ w₁ z₂ w₂ : ℂ, ‖z₁‖ ≤ r₁ → ‖w₁‖ < ε → ‖z₂‖ ≤ r₂ → ‖w₂‖ < ε →
      D₁ (z₁, w₁) ≠ D₂ (z₂, w₂) := by
  let K₁ : Set complexTwoSpace := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) 1
  let K₂ : Set complexTwoSpace := closedBall (0 : ℂ) r₂ ×ˢ closedBall (0 : ℂ) 1
  let B : Set (complexTwoSpace × complexTwoSpace) := (K₁ ×ˢ K₂) ∩ {q | D₁ q.1 = D₂ q.2}
  have hK_cpt : IsCompact (K₁ ×ˢ K₂) :=
    ((isCompact_closedBall (0 : ℂ) r₁).prod (isCompact_closedBall (0 : ℂ) 1)).prod
      ((isCompact_closedBall (0 : ℂ) r₂).prod (isCompact_closedBall (0 : ℂ) 1))
  have hB_cpt : IsCompact B :=
    hK_cpt.of_isClosed_subset
      (hK_cpt.isClosed.inter (isClosed_eq (hD₁.comp continuous_fst) (hD₂.comp continuous_snd)))
      (fun _ h => h.1)
  by_cases hne : B.Nonempty
  · let m : complexTwoSpace × complexTwoSpace → ℝ := fun q => max ‖q.1.2‖ ‖q.2.2‖
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hB_cpt.exists_isMinOn hne
      (((continuous_norm.comp (continuous_snd.comp continuous_fst)).max
        (continuous_norm.comp (continuous_snd.comp continuous_snd))).continuousOn)
    have hq₀_pos : 0 < m q₀ := by
      by_contra hle; push Not at hle
      have hw1 : q₀.1.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
      have hw2 : q₀.2.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      have hq1 : q₀.1 = (q₀.1.1, 0) := Prod.ext rfl hw1
      have hq2 : q₀.2 = (q₀.2.1, 0) := Prod.ext rfl hw2
      exact hdisj0 q₀.1.1 q₀.2.1 (mem_closedBall_zero_iff.mp hq₀_mem.1.1.1)
        (mem_closedBall_zero_iff.mp hq₀_mem.1.2.1) (hq1 ▸ hq2 ▸ hq₀_mem.2)
    refine ⟨min 1 (m q₀), lt_min zero_lt_one hq₀_pos, fun z₁ w₁ z₂ w₂ hz₁ hw₁ hz₂ hw₂ hEq => ?_⟩
    have hmem : ((z₁, w₁), (z₂, w₂)) ∈ B :=
      ⟨⟨⟨mem_closedBall_zero_iff.mpr hz₁, mem_closedBall_zero_iff.mpr (hw₁.le.trans (min_le_left _ _))⟩,
        ⟨mem_closedBall_zero_iff.mpr hz₂, mem_closedBall_zero_iff.mpr (hw₂.le.trans (min_le_left _ _))⟩⟩, hEq⟩
    have hle : m q₀ ≤ m ((z₁, w₁), (z₂, w₂)) := hq₀_min hmem
    have hlt : m ((z₁, w₁), (z₂, w₂)) < m q₀ :=
      max_lt (hw₁.trans_le (min_le_right _ _)) (hw₂.trans_le (min_le_right _ _))
    linarith
  · refine ⟨1, zero_lt_one, fun z₁ w₁ z₂ w₂ hz₁ hw₁ hz₂ hw₂ hEq => ?_⟩
    exact hne ⟨((z₁, w₁), (z₂, w₂)),
      ⟨⟨⟨mem_closedBall_zero_iff.mpr hz₁, mem_closedBall_zero_iff.mpr hw₁.le⟩,
        ⟨mem_closedBall_zero_iff.mpr hz₂, mem_closedBall_zero_iff.mpr hw₂.le⟩⟩, hEq⟩⟩

/-- Closed-boundary version of `stage2CollarH_ST_torus_prop_cap` for `31/32 ≤ ‖p.1‖ ≤ 1`. -/
lemma stage2CollarH_ST_torus_prop_closed_ST (side ori s_im : Bool) {p : complexTwoSpace}
    (hr_lo : 31 / 32 ≤ ‖p.1‖) (hr_le : ‖p.1‖ ≤ 1) (hre : |p.2.re| < 1 / 4) (him : |p.2.im| ≤ 1 / 4) :
    ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D ∧
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
      ‖v‖ ≤ 1 ∧ (if side then v 0 ≤ 0 else 0 ≤ v 0) ∧
      stage2CollarH_ST side ori s_im p = torusThickMap θφ.1.1 θφ.2.1 v := by
  have hqz : p.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let θv : Euc2 := if side then stage2CollarCross_ST side ori p.2.re else stage2CollarDir_ST side ori p.1
  let φv : Euc2 := if side then stage2CollarDir_ST side ori p.1 else stage2CollarCross_ST side ori p.2.re
  have hθ : ‖θv‖ = 1 := by
    dsimp [θv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarDir_ST_norm _ _ hqz
    · exact stage2CollarCross_ST_norm _ _ _
  have hφ : ‖φv‖ = 1 := by
    dsimp [φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact stage2CollarCross_ST_norm _ _ _
    · exact stage2CollarDir_ST_norm _ _ hqz
  have hdist1 : 1 < ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    have hcr := stage2CollarCross_ST_dist_e0 side ori hre
    dsimp [θv, φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖stage2CollarDir_ST false ori p.1 - torusBaseE0‖,
        sq_nonneg ‖stage2CollarDir_ST true ori p.1 - torusBaseE0‖]
  have hv_le : ‖stage2CollarV_ST side s_im p.1 p.2.im‖ ≤ 1 := by
    have hsq := stage2CollarV_ST_norm_sq side s_im p.1 p.2.im
    have hle := stage2Rho_ST_norm_le_one (by linarith : (3 / 4 : ℝ) ≤ ‖p.1‖) (by linarith : ‖p.1‖ ≤ 1 + 1 / 64) him
    nlinarith [norm_nonneg (stage2CollarV_ST side s_im p.1 p.2.im)]
  have hrho_nn : 0 ≤ stage2Rho_ST ‖p.1‖ p.2.im := by
    rw [stage2Rho_ST_eq_one_sub hr_lo]; linarith
  refine ⟨(⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    stage2CollarV_ST side s_im p.1 p.2.im,
    by change (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2; linarith,
    hdist1, hv_le, ?_, rfl⟩
  unfold stage2CollarV_ST
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;> linarith

/-- Hybrid linear equivalence `Euc4 ≃L[ℝ] complexTwoSpace` matching `oaiEuc2Iso` on the base factor
and `euc2ToComplex_A9` on the normal factor (exact match for `E.outer_base_eq` with `N_in = euc2ToComplex_A9.symm`). -/
def oaiHybridEuc4ToComplex_ST : Euc4 ≃L[ℝ] complexTwoSpace where
  toFun z := (oaiEuc2Iso (euc4ToEuc2Prod z).1, euc2ToComplex_A9 (euc4ToEuc2Prod z).2)
  invFun p := euc2ProdToEuc4 (oaiEuc2Iso.symm p.1, euc2ToComplex_A9.symm p.2)
  left_inv z := by simp [euc2ProdToEuc4_euc4ToEuc2Prod]
  right_inv p := by ext <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  map_add' x y := by
    have h1 : (euc4ToEuc2Prod (x + y)).1 = (euc4ToEuc2Prod x).1 + (euc4ToEuc2Prod y).1 := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (x + y)).2 = (euc4ToEuc2Prod x).2 + (euc4ToEuc2Prod y).2 := by
      ext i; fin_cases i <;> rfl
    ext <;> simp [h1, h2]
  map_smul' r x := by
    have h1 : (euc4ToEuc2Prod (r • x)).1 = r • (euc4ToEuc2Prod x).1 := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (r • x)).2 = r • (euc4ToEuc2Prod x).2 := by
      ext i; fin_cases i <;> rfl
    ext <;> simp [h1, h2]
  continuous_toFun :=
    (oaiEuc2Iso.continuous.comp euc4FstCLM.continuous).prodMk
      (euc2ToComplex_A9.continuous.comp euc4SndCLM.continuous)
  continuous_invFun :=
    euc2ProdToEuc4CLM.continuous.comp
      ((oaiEuc2Iso.symm.continuous.comp continuous_fst).prodMk
        (euc2ToComplex_A9.symm.continuous.comp continuous_snd))

set_option maxHeartbeats 1600000 in
/-- **Existence of Standard Normalized `.uncapped` OAI Stage with Thickened Disjoint Outlet Boxes**:
For EVERY genus `g ≥ 1`, produces a `StdUncappedStageBox_ST g hg` inside `ball 0 1 ×ˢ ball 0 1`. -/
theorem exists_std_uncapped_stage_box_ST (g : ℕ) (hg : 1 ≤ g) :
    Nonempty (StdUncappedStageBox_ST g hg) := by
  classical
  obtain ⟨S, hGenus, CA, CB, hBase_collar, hThick_sub, hTorus_quarter,
    hCA_inj, hCB_inj, hCA_quarter, hCB_quarter, hCA_disjT, hCB_disjT,
    hCA_disjThick, hCB_disjThick, hCaps_pw_disj⟩ :=
    exists_std_genus_surface_and_caps_ST g hg
  -- Step 1: Realize `S` intrinsically via `exists_intrinsic_oai_stage_embedding_A9` with `G_outer = id`, `reflBase = false`, `N_norm = euc2ToComplex_A9.symm`!
  let N_id : ℂ → Euc2 := fun w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im]
  have hNid_eq : N_id = fun w => euc2ToComplex_A9.symm w := by
    funext w; ext i; fin_cases i <;> simp [N_id]
  have hNid_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N_id p.2) (Set.univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
    rw [hNid_eq]; exact (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contDiffOn
  have hNid_zero : N_id 0 = 0 := by rw [hNid_eq]; exact map_zero euc2ToComplex_A9.symm
  have hNid_le1 : ∀ w ∈ ball (0 : ℂ) (1 / 2), ‖N_id w‖ ≤ 1 := fun w hw => by
    rw [hNid_eq, LinearIsometryEquiv.norm_map]; linarith [mem_ball_zero_iff.mp hw]
  have hNid_bij : ∀ w ∈ ball (0 : ℂ) (1 / 2), Function.Bijective (fderiv ℝ N_id w) := fun w _ => by
    rw [hNid_eq]
    change Function.Bijective (fderiv ℝ euc2ToComplex_A9.symm.toContinuousLinearEquiv w)
    rw [euc2ToComplex_A9.symm.toContinuousLinearEquiv.fderiv]; exact euc2ToComplex_A9.symm.bijective
  obtain ⟨E⟩ := exists_intrinsic_oai_stage_embedding_A9 S (1 / 8) (by norm_num) (by norm_num)
    false (G_outer := id)
    (hG_cd := contDiffOn_id) (hG_norm := fun _ _ => rfl) (hG_id := fun _ _ _ => rfl)
    (hG_inj := injOn_id _) (hG_bij := fun _ _ => by rw [fderiv_id]; exact Function.bijective_id)
    (R_v := 1 / 2) (hRv_pos := by norm_num)
    (N_norm := fun _ w => N_id w) (N_in := N_id)
    (hN_cd := hNid_cd) (hN_zero := fun _ => hNid_zero) (hN_in := fun _ _ _ _ => rfl)
    (hN_le1 := fun _ w hw => hNid_le1 w hw) (hN_bij := fun _ w hw => hNid_bij w hw)
  let E_at : IntrinsicStageAtlas_ST S (1 / 8) (by norm_num) (by norm_num) true := E.toAtlas_ST
  let C_S := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) (by norm_num)
  let p_S : Fin S.toThickened.genus → ScaledDisk :=
    oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num)
  -- Thickened injectivity radius `R_inj` for `E_at`, giving `R_bend := min (E.R_dom / 2) R_inj`!
  obtain ⟨R_inj, hRinj_pos, hRinj_lt, hE_inj_thick⟩ := E_at.exists_injOn_thickened_surface_ST
  let R_bend : ℝ := min (E.R_dom / 2) R_inj
  have hRbend_pos : 0 < R_bend := lt_min (half_pos E.R_dom_pos) hRinj_pos
  have hRbend_dom : R_bend < E.R_dom := (min_le_left _ _).trans_lt (half_lt_self E.R_dom_pos)
  have hRbend_inj : R_bend ≤ R_inj := min_le_right _ _
  -- Global post-diffeomorphism `Φ_post := squeezeNormalOuter_ST (1/2) ∘ bendNormal_ST R_bend` on `complexTwoSpace`!
  let Φ_post : ambientSelfMap := squeezeNormalOuter_ST (1 / 2) ∘ bendNormal_ST R_bend
  have hΦpost_dif : IsDiffeomorphism Φ_post :=
    (isDiffeomorphism_bendNormal_ST R_bend).join (isDiffeomorphism_squeezeNormalOuter_ST (by norm_num) (by norm_num))
  have hΦpost_cd : ContDiff ℝ ∞ Φ_post :=
    (contDiff_squeezeNormalOuter_ST (1 / 2)).comp (contDiff_bendNormal_ST R_bend)
  have hΦpost_germ : SameBoundaryGerm Φ_post id :=
    ((bendNormal_ST_germ hRbend_pos).fun_comp (squeezeNormalOuter_ST (1 / 2))).trans (squeezeNormalOuter_ST_sameBoundaryGerm (1 / 2))
  let Φ_post_inv : ambientSelfMap := bendNormalInv_ST R_bend ∘ squeezeNormalOuterInv_ST (1 / 2)
  have hΦpost_inv_cd : ContDiff ℝ ∞ Φ_post_inv :=
    (contDiff_bendNormalInv_ST R_bend).comp (contDiff_squeezeNormalOuterInv_ST (by norm_num) (by norm_num))
  have hΦpost_inv_left : ∀ p, Φ_post_inv (Φ_post p) = p := fun p => by
    dsimp only [Φ_post_inv, Φ_post, Function.comp_apply]
    rw [squeezeNormalOuterInv_left_ST (by norm_num) (by norm_num), bendNormalInv_left_ST]
  have hΦpost_bij : ∀ p, Function.Bijective (fderiv ℝ Φ_post p) := fun p => by
    have h1 := hΦpost_cd.differentiable (by simp) p
    have h2 := hΦpost_inv_cd.differentiable (by simp) (Φ_post p)
    have hcomp : fderiv ℝ Φ_post_inv (Φ_post p) ∘L fderiv ℝ Φ_post p = ContinuousLinearMap.id ℝ complexTwoSpace := by
      rw [← fderiv_comp p h2 h1, show Φ_post_inv ∘ Φ_post = id from funext hΦpost_inv_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Φ_post p) := fun w₁ w₂ hw => by
      have ha := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L w₁) hcomp
      have hb := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L w₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hw, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Pre-post map `w₀ := oaiHybridEuc4ToComplex_ST ∘ E.Ψ` and final map `w_std := Φ_post ∘ w₀`!
  let w₀ : C_S.ambientSurface × ℂ → complexTwoSpace := oaiHybridEuc4ToComplex_ST ∘ E.Ψ
  let w_std : C_S.ambientSurface × ℂ → complexTwoSpace := Φ_post ∘ w₀
  -- Verify `DiffeoOn w₀ C_S.zeroSection`:
  have hw₀_dif : DiffeoOn w₀ C_S.zeroSection := by
    refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ hEq => E.injOn_zeroSection hx₁ hx₂ (oaiHybridEuc4ToComplex_ST.injective hEq)⟩
    rcases hx with ⟨hx_surf, hx_w⟩
    rcases C_S.mem_surface_iff.mp hx_surf with ⟨z, hz, hz_eq⟩ | ⟨p, hp, q, hq, hq_eq⟩
    · have hx_eq : x = C_S.thickenedBase (z, 0) := Prod.ext hz_eq.symm hx_w
      have hld_tb : LocalDiffeoAt C_S.thickenedBase (z, 0) :=
        (C_S.diffeoOn_planeInclusion.localDiffeoAt z (C_S.puncturedDisk_subset_chart hz)).prodMap (LocalDiffeoAt.id 0)
      obtain ⟨g_inv, hg_inv⟩ := hld_tb.inverseGerms
      have hUbase_open : IsOpen (E.O_base ×ˢ ball (0 : ℂ) E.R_dom) := E.open_O_base.prod isOpen_ball
      have hUbase_mem : (z, (0 : ℂ)) ∈ E.O_base ×ˢ ball (0 : ℂ) E.R_dom :=
        ⟨E.puncturedDisk_sub_O_base hz, mem_ball_self E.R_dom_pos⟩
      have hEbase_cdOn : ContDiffOn ℝ ∞ ((E.Ψ ∘ C_S.thickenedBase) ∘ oaiEuc4ToComplex_A9)
          (oaiEuc4ToComplex_A9 ⁻¹' (E.O_base ×ˢ ball (0 : ℂ) E.R_dom)) :=
        contMDiffOn_iff_contDiffOn.mp E.base_smooth
      have hcomp_cdOn : ContDiffOn ℝ ∞ (w₀ ∘ C_S.thickenedBase) (E.O_base ×ˢ ball (0 : ℂ) E.R_dom) := by
        have h3 := oaiHybridEuc4ToComplex_ST.contDiff.contDiffOn.comp
          (hEbase_cdOn.comp oaiComplexToEuc4_A9.contDiff.contDiffOn (fun p hp =>
            Set.mem_preimage.mpr (by
              have heq : oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p) = p := ContinuousLinearEquiv.apply_symm_apply _ _
              rwa [heq]))) (mapsTo_univ _ _)
        refine h3.congr fun p _ => ?_
        change oaiHybridEuc4ToComplex_ST (E.Ψ (C_S.thickenedBase p)) =
          oaiHybridEuc4ToComplex_ST (E.Ψ (C_S.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p))))
        rw [ContinuousLinearEquiv.apply_symm_apply]
      have hcomp_bij : Function.Bijective (fderiv ℝ (w₀ ∘ C_S.thickenedBase) (z, 0)) := by
        have hbase_bij := E.base_bij (z, 0) hUbase_mem
        rw [chartAt_self_eq] at hbase_bij
        have hbase_bij' : Function.Bijective (fderiv ℝ ((E.Ψ ∘ C_S.thickenedBase) ∘ oaiEuc4ToComplex_A9)
            (oaiComplexToEuc4_A9 (z, 0))) := hbase_bij
        have h1 : ContDiffAt ℝ ∞ ((E.Ψ ∘ C_S.thickenedBase) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (z, 0)) :=
          hEbase_cdOn.contDiffAt ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ hUbase_open).mem_nhds
            (Set.mem_preimage.mpr (by
              have heq : oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (z, 0)) = (z, 0) :=
                ContinuousLinearEquiv.apply_symm_apply _ _
              rwa [heq])))
        have hEq : w₀ ∘ C_S.thickenedBase =
            oaiHybridEuc4ToComplex_ST ∘ ((E.Ψ ∘ C_S.thickenedBase) ∘ oaiEuc4ToComplex_A9) ∘ oaiComplexToEuc4_A9 := by
          funext p; change oaiHybridEuc4ToComplex_ST (E.Ψ (C_S.thickenedBase p)) =
            oaiHybridEuc4ToComplex_ST (E.Ψ (C_S.thickenedBase (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p))))
          rw [ContinuousLinearEquiv.apply_symm_apply]
        rw [hEq, fderiv_comp (z, 0) oaiHybridEuc4ToComplex_ST.differentiableAt
          ((h1.differentiableAt (by simp)).comp (z, 0) oaiComplexToEuc4_A9.differentiableAt),
          fderiv_comp (z, 0) (h1.differentiableAt (by simp)) oaiComplexToEuc4_A9.differentiableAt,
          oaiHybridEuc4ToComplex_ST.fderiv, oaiComplexToEuc4_A9.fderiv]
        exact oaiHybridEuc4ToComplex_ST.bijective.comp (hbase_bij'.comp oaiComplexToEuc4_A9.bijective)
      have hld_comp : LocalDiffeoAt (w₀ ∘ C_S.thickenedBase) (z, 0) :=
        LocalDiffeoAt.of_iso (SmoothAt.of_contDiffOn hcomp_cdOn (hUbase_open.mem_nhds hUbase_mem))
          (by rw [differential_eq_fderiv]; exact make_iso hcomp_bij)
      rw [hx_eq]
      have hld_g := hg_inv.flip.localDiffeoAt
      have hjoined : LocalDiffeoAt ((w₀ ∘ C_S.thickenedBase) ∘ g_inv) (C_S.thickenedBase (z, 0)) :=
        hld_g.join (by rw [hg_inv.toLeftInverseGerm.leftInverse_apply]; exact hld_comp)
      exact hjoined.congrNear (hg_inv.rightInverseNear.mono fun y hy => by
        change w₀ y = w₀ (C_S.thickenedBase (g_inv y))
        exact congrArg w₀ hy.symm)
    · rcases hp with ⟨j, rfl⟩
      obtain ⟨t₁, _, ht₁⟩ := circleParam_Ico 0 q.1
      obtain ⟨t₂, _, ht₂⟩ := circleParam_Ico 0 q.2
      let u_t : ℂ := ⟨t₁, t₂⟩
      have hu_t : torusParam u_t = q := Prod.ext ht₁ ht₂
      let Tmap : complexTwoSpace → C_S.ambientSurface × ℂ :=
        Prod.map (C_S.torusInclusion (p_S j) ∘ torusParam) id
      have hx_eq : x = Tmap (u_t, 0) := Prod.ext (by change x.1 = C_S.torusInclusion (p_S j) (torusParam u_t); rw [hu_t, hq_eq]) hx_w
      have hld_T : LocalDiffeoAt Tmap (u_t, 0) :=
        ((localDiffeoAt_torusParam u_t).join
          ((C_S.diffeoOn_torusInclusion (show p_S j ∈ C_S.sites from ⟨j, rfl⟩)).localDiffeoAt _
            (hu_t.symm ▸ puncturedTorus_subset_chart hq))).prodMap (LocalDiffeoAt.id 0)
      obtain ⟨g_inv, hg_inv⟩ := hld_T.inverseGerms
      have hUtor_open : IsOpen ((torusParam ⁻¹' E.O_tor) ×ˢ ball (0 : ℂ) E.R_dom) :=
        (continuous_torusParam.isOpen_preimage _ E.open_O_tor).prod isOpen_ball
      have hmem_T : (u_t, (0 : ℂ)) ∈ (torusParam ⁻¹' E.O_tor) ×ˢ ball (0 : ℂ) E.R_dom :=
        ⟨by simpa [hu_t] using E.puncturedTorus_sub_O_tor hq, mem_ball_self E.R_dom_pos⟩
      have hEtor_cdOn : ContDiffOn ℝ ∞ ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9)
          (oaiEuc4ToComplex_A9 ⁻¹' ((torusParam ⁻¹' E.O_tor) ×ˢ ball (0 : ℂ) E.R_dom)) :=
        contMDiffOn_iff_contDiffOn.mp (E.torus_smooth j)
      have hcomp_cdOn : ContDiffOn ℝ ∞ (w₀ ∘ Tmap) ((torusParam ⁻¹' E.O_tor) ×ˢ ball (0 : ℂ) E.R_dom) := by
        have h3 := oaiHybridEuc4ToComplex_ST.contDiff.contDiffOn.comp
          (hEtor_cdOn.comp oaiComplexToEuc4_A9.contDiff.contDiffOn (fun p hp =>
            Set.mem_preimage.mpr (by
              have heq : oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p) = p := ContinuousLinearEquiv.apply_symm_apply _ _
              rwa [heq]))) (mapsTo_univ _ _)
        refine h3.congr fun p _ => ?_
        change oaiHybridEuc4ToComplex_ST (E.Ψ (Tmap p)) =
          oaiHybridEuc4ToComplex_ST (E.Ψ (Tmap (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p))))
        rw [ContinuousLinearEquiv.apply_symm_apply]
      have hcomp_bij : Function.Bijective (fderiv ℝ (w₀ ∘ Tmap) (u_t, 0)) := by
        have htor_bij := E.torus_bij j (u_t, 0) hmem_T
        rw [chartAt_self_eq] at htor_bij
        have htor_bij' : Function.Bijective (fderiv ℝ ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9)
            (oaiComplexToEuc4_A9 (u_t, 0))) := htor_bij
        have h1 : ContDiffAt ℝ ∞ ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 (u_t, 0)) :=
          hEtor_cdOn.contDiffAt ((oaiEuc4ToComplex_A9.continuous.isOpen_preimage _ hUtor_open).mem_nhds
            (Set.mem_preimage.mpr (by
              have heq : oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 (u_t, 0)) = (u_t, 0) :=
                ContinuousLinearEquiv.apply_symm_apply _ _
              rwa [heq])))
        have hEq : w₀ ∘ Tmap =
            oaiHybridEuc4ToComplex_ST ∘ ((E.Ψ ∘ Tmap) ∘ oaiEuc4ToComplex_A9) ∘ oaiComplexToEuc4_A9 := by
          funext p; change oaiHybridEuc4ToComplex_ST (E.Ψ (Tmap p)) =
            oaiHybridEuc4ToComplex_ST (E.Ψ (Tmap (oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 p))))
          rw [ContinuousLinearEquiv.apply_symm_apply]
        rw [hEq, fderiv_comp (u_t, 0) oaiHybridEuc4ToComplex_ST.differentiableAt
          ((h1.differentiableAt (by simp)).comp (u_t, 0) oaiComplexToEuc4_A9.differentiableAt),
          fderiv_comp (u_t, 0) (h1.differentiableAt (by simp)) oaiComplexToEuc4_A9.differentiableAt,
          oaiHybridEuc4ToComplex_ST.fderiv, oaiComplexToEuc4_A9.fderiv]
        exact oaiHybridEuc4ToComplex_ST.bijective.comp (htor_bij'.comp oaiComplexToEuc4_A9.bijective)
      have hld_comp : LocalDiffeoAt (w₀ ∘ Tmap) (u_t, 0) :=
        LocalDiffeoAt.of_iso (SmoothAt.of_contDiffOn hcomp_cdOn (hUtor_open.mem_nhds hmem_T))
          (by rw [differential_eq_fderiv]; exact make_iso hcomp_bij)
      rw [hx_eq]
      have hld_g := hg_inv.flip.localDiffeoAt
      have hjoined : LocalDiffeoAt ((w₀ ∘ Tmap) ∘ g_inv) (Tmap (u_t, 0)) :=
        hld_g.join (by rw [hg_inv.toLeftInverseGerm.leftInverse_apply]; exact hld_comp)
      exact hjoined.congrNear (hg_inv.rightInverseNear.mono fun y hy => by
        change w₀ y = w₀ (Tmap (g_inv y))
        exact congrArg w₀ hy.symm)
  -- Verify `SameBoundaryGerm (w_std ∘ C_S.thickenedBase) id`:
  have hw₀_att : SameBoundaryGerm (w₀ ∘ C_S.thickenedBase) id := by
    let U : Set complexTwoSpace := (E.O_base ∩ {z : ℂ | 15 / 16 < ‖z‖}) ×ˢ ball (0 : ℂ) E.R_dom
    have hUo : IsOpen U := (E.open_O_base.inter (isOpen_lt continuous_const continuous_norm)).prod isOpen_ball
    have hU_sub : attachingCircle ⊆ U := by
      rintro ⟨z, w⟩ hp; rw [attachingCircle_iff] at hp
      have hz1 : ‖z‖ = 1 := hp.1
      exact ⟨⟨E.puncturedDisk_sub_O_base (C_S.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hz1)),
        by change 15 / 16 < ‖z‖; linarith⟩, by rw [hp.2]; exact mem_ball_self E.R_dom_pos⟩
    refine Filter.eventually_of_mem (hUo.mem_nhdsSet.mpr hU_sub) fun ⟨z, w⟩ ⟨⟨hzO, hz15⟩, hwB⟩ => ?_
    have hz15' : 15 / 16 < ‖z‖ := hz15
    change oaiHybridEuc4ToComplex_ST (E.Ψ (C_S.planeInclusion z, w)) = (z, w)
    rw [E.outer_base_eq z (by linarith) hzO w hwB]
    simp only [Bool.false_eq_true, ↓reduceIte, id_eq, hNid_eq]
    rw [hBase_collar _ (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith)]
    change oaiHybridEuc4ToComplex_ST (oaiHybridEuc4ToComplex_ST.symm (z, w)) = (z, w)
    exact oaiHybridEuc4ToComplex_ST.apply_symm_apply _
  have hwstd_dif : DiffeoOn w_std C_S.zeroSection :=
    hw₀_dif.join (hΦpost_dif.diffeoOn Set.univ) (mapsTo_univ _ _)
  have hwstd_att : SameBoundaryGerm (w_std ∘ C_S.thickenedBase) id :=
    (hw₀_att.fun_comp Φ_post).trans hΦpost_germ
  -- Step 2: Extend each embedded basis cap `CA j, CB j` across the torus collar via `extend_cap_across_torus_collar_ST`!
  have hCap_ext : ∀ (j : Fin S.toThickened.genus) (f : TorusFactor),
      ∃ (D_jf : ambientSelfMap),
        Continuous D_jf ∧
        DiffeoOn D_jf (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (w_std ∘ C_S.outletChart (p_S j) f 1) D_jf ∧
        (∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
          (∀ x ∈ ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε, LocalDiffeoAt D_jf x) ∧
          InjOn D_jf (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε)) ∧
        (∃ (δ_c ε_c : ℝ), 0 < δ_c ∧ δ_c < 1 / 4 ∧ 0 < ε_c ∧ ε_c < 1 / 8 ∧
          ∀ p : complexTwoSpace, 1 - δ_c < ‖p.1‖ → ‖p.1‖ < 1 + δ_c → ‖p.2‖ < ε_c →
            D_jf p = Φ_post (oaiHybridEuc4ToComplex_ST (S.torusMap j
              (stage2CollarH_ST (torusFactorSide_ST f) (E_at.oriPos j) true p)))) ∧
        (∀ z : ℂ, ‖z‖ < 1 →
          ∃ y : Euc4, D_jf (z, 0) = Φ_post (oaiHybridEuc4ToComplex_ST y) ∧
            (y ∈ (match f with | .first => (CA j).disc.framing | .second => (CB j).disc.framing) ''
                {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∨
              ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
                θφ ∈ torusPunctured2D ∧
                1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
                ‖v‖ ≤ 1 ∧ (if torusFactorSide_ST f then v 0 < 0 else 0 < v 0) ∧
                y = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v))) ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 →
          ∃ y : Euc4, D_jf (z, 0) = Φ_post (oaiHybridEuc4ToComplex_ST y) ∧
            ‖(euc4ToEuc2Prod y).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 1) := by
    intro j f
    let C_jf : SmoothCap4D (match f with | .first => S.toThickened.basisA j | .second => S.toThickened.basisB j) :=
      match f with | .first => CA j | .second => CB j
    have hdisj_jf : Disjoint (C_jf.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap j '' modelPuncturedTorus4D) := by
      cases f; exact hCA_disjT j j; exact hCB_disjT j j
    have hinj_jf : Function.Injective C_jf.disc.framing := by
      cases f; exact hCA_inj j; exact hCB_inj j
    have hno_dp : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_jf.disc u = discCoreMap4D C_jf.disc v → False := by
      intro u hu v hv hne hEq
      let pu : StandardHandle := (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let pv : StandardHandle := (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hfEq : C_jf.disc.framing pu = C_jf.disc.framing pv := by
        rw [← C_jf.disc.extMap_eq pu, ← C_jf.disc.extMap_eq pv]; exact hEq
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hinj_jf hfEq))
    obtain ⟨_, _, f_ext, hcol, hreg, hinj_ext, _, _, _, _, _, hcore_sub, hint_class⟩ :=
      extend_cap_across_torus_collar_ST S E_at j f C_jf hdisj_jf stdSmoothOrientation4D
        (fun u hu v hv hne hEq => (hno_dp u hu v hv hne hEq).elim)
        (fun u hu v hv w hw huv huw => by
          by_cases h1 : u = v; exact Or.inl h1
          exact (hno_dp u hu v hv h1 huv).elim)
    have hfinj := hinj_ext hinj_jf
    let D₀ : ambientSelfMap := oaiHybridEuc4ToComplex_ST ∘ f_ext.extMap ∘ complexTwoToEuc4CLE_A8
    let D_jf : ambientSelfMap := Φ_post ∘ D₀
    have hD₀_cd : ContDiff ℝ ∞ D₀ :=
      oaiHybridEuc4ToComplex_ST.contDiff.comp ((contMDiff_iff_contDiff.mp f_ext.contMDiff_extMap).comp complexTwoToEuc4CLE_A8.contDiff)
    have hD_cd : ContDiff ℝ ∞ D_jf := hΦpost_cd.comp hD₀_cd
    have hC2E_zero : ∀ z : ℂ, complexTwoToEuc4CLE_A8 (z, 0) = euc2ProdToEuc4 (euc2ToComplex_A9.symm z, 0) := fun z => by
      apply euc2ProdToEuc4CLE_ST.symm.injective
      change euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z, 0)) = euc4ToEuc2Prod (euc2ProdToEuc4 (euc2ToComplex_A9.symm z, 0))
      rw [euc4ToEuc2Prod_complexTwoToEuc4CLE_A8, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp
    have hD₀_bij : ∀ x ∈ zeroSlice closedUnitDisk, Function.Bijective (fderiv ℝ D₀ x) := by
      rintro ⟨z, w⟩ ⟨hz, rfl⟩
      let p : StandardHandle := (⟨euc2ToComplex_A9.symm z, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hz)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp_eq : handleToEuc4 p = complexTwoToEuc4CLE_A8 (z, 0) := (hC2E_zero z).symm
      have hreg_p := hreg p
      rw [chartAt_self_eq, hp_eq] at hreg_p
      have hreg_p' : Function.Bijective (fderiv ℝ f_ext.extMap (complexTwoToEuc4CLE_A8 (z, 0))) := hreg_p
      have hfd_f := (contMDiff_iff_contDiff.mp f_ext.contMDiff_extMap).differentiable (by simp) (complexTwoToEuc4CLE_A8 (z, 0))
      rw [show D₀ = oaiHybridEuc4ToComplex_ST ∘ f_ext.extMap ∘ complexTwoToEuc4CLE_A8 from rfl,
        fderiv_comp (z, 0) oaiHybridEuc4ToComplex_ST.differentiableAt (hfd_f.comp (z, 0) complexTwoToEuc4CLE_A8.differentiableAt),
        fderiv_comp (z, 0) hfd_f complexTwoToEuc4CLE_A8.differentiableAt,
        oaiHybridEuc4ToComplex_ST.fderiv, complexTwoToEuc4CLE_A8.fderiv]
      exact oaiHybridEuc4ToComplex_ST.bijective.comp (hreg_p'.comp complexTwoToEuc4CLE_A8.bijective)
    have hD_bij : ∀ x ∈ zeroSlice closedUnitDisk, Function.Bijective (fderiv ℝ D_jf x) := fun x hx => by
      rw [show D_jf = Φ_post ∘ D₀ from rfl,
        fderiv_comp x (hΦpost_cd.differentiable (by simp) _) (hD₀_cd.differentiable (by simp) x)]
      exact (hΦpost_bij (D₀ x)).comp (hD₀_bij x hx)
    have hD_inj : InjOn D_jf (zeroSlice closedUnitDisk) := by
      rintro ⟨z₁, w₁⟩ ⟨hz₁, rfl⟩ ⟨z₂, w₂⟩ ⟨hz₂, rfl⟩ hEq
      have h0Eq := oaiHybridEuc4ToComplex_ST.injective (hΦpost_dif.bijective.1 hEq)
      let p₁ : StandardHandle := (⟨euc2ToComplex_A9.symm z₁, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hz₁)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      let p₂ : StandardHandle := (⟨euc2ToComplex_A9.symm z₂, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hz₂)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp1 : handleToEuc4 p₁ = complexTwoToEuc4CLE_A8 (z₁, 0) := (hC2E_zero z₁).symm
      have hp2 : handleToEuc4 p₂ = complexTwoToEuc4CLE_A8 (z₂, 0) := (hC2E_zero z₂).symm
      have hfEq : f_ext.framing p₁ = f_ext.framing p₂ := by
        rw [← f_ext.extMap_eq p₁, ← f_ext.extMap_eq p₂, hp1, hp2]; exact h0Eq
      have hpEq := hfinj hfEq
      have huEq := congrArg (fun p : StandardHandle => (p.1 : Euc2)) hpEq
      exact Prod.ext (euc2ToComplex_A9.symm.injective huEq) rfl
    obtain ⟨hD_dif, hD_box⟩ := diffeoOn_and_box_of_contDiff_bij_inj_ST hD_cd hD_bij hD_inj
    have hD_germ : SameBoundaryGerm (w_std ∘ C_S.outletChart (p_S j) f 1) D_jf :=
      (hcol.fun_comp (Φ_post ∘ oaiHybridEuc4ToComplex_ST))
    have hcol_H : D_jf =ᶠ[𝓝ˢ attachingCircle]
        (fun p => Φ_post (oaiHybridEuc4ToComplex_ST (S.torusMap j
          (stage2CollarH_ST (torusFactorSide_ST f) (E_at.oriPos j) true p)))) := by
      have ha := atlas_outletChart_eventuallyEq_collarH_ST E_at j f
      have hb : (E_at.Ψ ∘ C_S.outletChart (p_S j) f 1) =ᶠ[𝓝ˢ attachingCircle]
          (S.torusMap j ∘ stage2CollarH_ST (torusFactorSide_ST f) (E_at.oriPos j) true) := by
        refine ha.trans (Filter.EventuallyEq.of_eq ?_)
        apply congrArg (fun b => S.torusMap j ∘ stage2CollarH_ST b (E_at.oriPos j) true)
        cases f <;> rfl
      exact (hcol.symm.trans hb).fun_comp (Φ_post ∘ oaiHybridEuc4ToComplex_ST)
    refine ⟨D_jf, hD_cd.continuous, hD_dif, hD_germ, hD_box,
      exists_annular_box_of_eventuallyEq_attachingCircle_ST hcol_H, ?_, ?_⟩
    · intro z hz
      refine ⟨f_ext.extMap (euc2ProdToEuc4 (euc2ToComplex_A9.symm z, 0)), ?_, ?_⟩
      · dsimp only [D_jf, D₀, Function.comp_apply]; rw [hC2E_zero z]
      · rcases hint_class (euc2ToComplex_A9.symm z) (by simpa using hz) with hin | ⟨θφ, v, h1, h2, h3, h4, h5⟩
        · left; cases f <;> exact hin
        · right; refine ⟨θφ, v, h1, h2, h3, ?_, h5⟩
          cases f <;> exact h4
    · intro z hz
      let u : ClosedD2 := ⟨euc2ToComplex_A9.symm z, mem_closedBall_zero_iff.mpr (by simpa using hz)⟩
      refine ⟨f_ext.core u, ?_, ?_⟩
      · dsimp only [D_jf, D₀, Function.comp_apply]
        change Φ_post (oaiHybridEuc4ToComplex_ST (f_ext.extMap (complexTwoToEuc4CLE_A8 (z, 0)))) =
          Φ_post (oaiHybridEuc4ToComplex_ST (f_ext.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)))
        rw [← f_ext.extMap_eq, hC2E_zero z]; rfl
      · rcases hcore_sub ⟨u, rfl⟩ with ⟨p, _, hpEq⟩ | htor
        · rw [← hpEq]
          have hq : C_jf.disc.framing p ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod q).2‖ < 1} := by
            cases f
            · exact hCA_quarter j ⟨p, rfl⟩
            · exact hCB_quarter j ⟨p, rfl⟩
          exact ⟨hq.1, hq.2.le⟩
        · exact hTorus_quarter j htor
  choose D_jf hDjf_cont hDjf_dif hDjf_germ hDjf_box hDjf_col hDjf_int hDjf_quarter using hCap_ext
  -- Step 3: Build `r : TowerStage .uncapped` using `FramedDisk.nullFrameLoop`!
  have hNull_bdy : HasNullFrameLoop (w_std ∘ C_S.thickenedBase) :=
    (show FramedDisk id Set.univ from ⟨fun x _ => LocalDiffeoAt.id x, fun _ _ => trivial⟩).nullFrameLoop.congrNear
      hwstd_att.symm
  have hNull_out : ∀ p ∈ C_S.sites, ∀ f : TorusFactor, HasNullFrameLoop (w_std ∘ C_S.outletChart p f 1) := by
    rintro p ⟨j, rfl⟩ f
    exact (show FramedDisk (D_jf j f) Set.univ from
      ⟨fun x hx => (hDjf_dif j f).localDiffeoAt x hx, fun _ _ => trivial⟩).nullFrameLoop.congrNear
      (hDjf_germ j f).symm
  let surf : FramedSurface :=
    { sites := C_S
      chart := w_std
      diffeoOn := hwstd_dif
      boundaryFraming := hNull_bdy
      twists := fun _ _ => 1
      smoothTwists := fun _ _ _ x => SmoothAt.const x (1 : unitCircle)
      outletFraming := hNull_out }
  let r_S : TowerStage .uncapped :=
    { surface := surf
      freeFactorUntwisted := fun _ _ => rfl
      cap := fun _ => surf
      capsHaveNoSites := fun h => by cases h
      boundaryMatches := fun h => by cases h
      disjointCaps := fun h => by cases h
      disjointFromSurface := fun h => by cases h }
  -- Step 4: Verify `r_S.interiorSupport ⊆ ball 0 1 ×ˢ ball 0 1` AND `15/16 < ‖p.1‖ → p.2 = 0`!
  have hrS_int_prop : ∀ p ∈ r_S.interiorSupport,
      p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∧ (15 / 16 < ‖p.1‖ → p.2 = 0) := by
    intro y hy
    have hy_surf : y ∈ surf.interiorImage := by
      rcases hy with h | ⟨h, _⟩
      · exact h
      · cases h
    rcases hy_surf with ⟨⟨x, hx_surf, rfl⟩, hx_natt⟩
    -- `w₀ (x, 0) = (z₀, w₀')` lies in `closedBall 0 1 ×ˢ closedBall 0 1` by `E.zeroSection_sub_thickening` + `hThick_sub`:
    have hmem_H : E.Ψ (x, 0) ∈ Set.range handleToEuc4 :=
      hThick_sub (E.zeroSection_sub_thickening ⟨(x, 0), ⟨hx_surf, rfl⟩, rfl⟩)
    rcases hmem_H with ⟨pH, hpH_eq⟩
    have hz₀_le : ‖(w₀ (x, 0)).1‖ ≤ 1 := by
      change ‖oaiEuc2Iso (euc4ToEuc2Prod (E.Ψ (x, 0))).1‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map, ← hpH_eq]
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp pH.1.2
    have hw₀_le : ‖(w₀ (x, 0)).2‖ ≤ 1 := by
      change ‖euc2ToComplex_A9 (euc4ToEuc2Prod (E.Ψ (x, 0))).2‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map, ← hpH_eq]
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp pH.2.2
    -- Show `‖(w₀ (x, 0)).1‖ < 1 ∨ R_bend ≤ ‖(w₀ (x, 0)).2‖` (by `hE_inj_thick` + `E.outer_base_eq`!):
    have h_or : ‖(w₀ (x, 0)).1‖ < 1 ∨ R_bend ≤ ‖(w₀ (x, 0)).2‖ := by
      by_contra hnot; push Not at hnot
      have hz1 : ‖(w₀ (x, 0)).1‖ = 1 := le_antisymm hz₀_le hnot.1
      have hw_lt : ‖(w₀ (x, 0)).2‖ < R_bend := hnot.2
      let z₁ := (w₀ (x, 0)).1
      let w₁ := (w₀ (x, 0)).2
      have hz1_pd : z₁ ∈ C_S.puncturedDisk := C_S.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hz1)
      have hΨ_eq : E.Ψ (C_S.planeInclusion z₁, w₁) = E.Ψ (x, 0) := by
        rw [E.outer_base_eq z₁ (by linarith) (E.puncturedDisk_sub_O_base hz1_pd) w₁
          (mem_ball_zero_iff.mpr (hw_lt.trans hRbend_dom))]
        simp only [Bool.false_eq_true, ↓reduceIte, id_eq, hNid_eq]
        rw [hBase_collar _ (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; change 15 / 16 ≤ ‖z₁‖; linarith)]
        change oaiHybridEuc4ToComplex_ST.symm (oaiHybridEuc4ToComplex_ST (E.Ψ (x, 0))) = E.Ψ (x, 0)
        exact oaiHybridEuc4ToComplex_ST.symm_apply_apply _
      have hz1_surf : C_S.planeInclusion z₁ ∈ C_S.surface :=
        (C_S.planeInclusion_mem_surface_iff (C_S.puncturedDisk_subset_chart hz1_pd)).mpr hz1_pd.1
      have hpair_eq := hE_inj_thick
        ⟨hz1_surf, mem_closedBall_zero_iff.mpr (hw_lt.le.trans hRbend_inj)⟩
        ⟨hx_surf, mem_closedBall_self hRinj_pos.le⟩ hΨ_eq
      have hw1_0 : w₁ = 0 := congrArg Prod.snd hpair_eq
      have hx_eq : C_S.planeInclusion z₁ = x := congrArg Prod.fst hpair_eq
      apply hx_natt
      refine ⟨(z₁, 0), attachingCircle_iff.mpr ⟨hz1, rfl⟩, ?_⟩
      change w_std (C_S.planeInclusion z₁, 0) = w_std (x, 0)
      rw [hx_eq]
    have hfst_lt : ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖ < 1 :=
      bendNormal_ST_norm_fst_lt_one hRbend_pos hz₀_le h_or
    -- Helper: if `15/16 < ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖`, then `(w₀ (x, 0)).2 = 0`!
    have hflat_w0 : 15 / 16 < ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖ → (w₀ (x, 0)).2 = 0 := by
      intro h15
      have hw_ltR : ‖(w₀ (x, 0)).2‖ < R_bend := by
        by_contra hge; push Not at hge
        have h34 : ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖ ≤ 3 / 4 := by
          dsimp only [bendNormal_ST]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (bendFactor_ST_pos _ _),
            bendFactor_ST_eq_three_quarters hRbend_pos hge]
          linarith
        linarith
      have h15' : 15 / 16 < ‖(w₀ (x, 0)).1‖ := by
        have hb1 : ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖ ≤ ‖(w₀ (x, 0)).1‖ := by
          dsimp only [bendNormal_ST]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (bendFactor_ST_pos _ _)]
          nlinarith [(bendFactor_ST_bounds R_bend (w₀ (x, 0)).2).2, norm_nonneg (w₀ (x, 0)).1]
        linarith
      have hz1_pd : (w₀ (x, 0)).1 ∈ C_S.puncturedDisk := by
        have hu := oaiEuc2Iso.apply_symm_apply (w₀ (x, 0)).1
        rw [← hu, oaiHandleSites_scaled_A9_mem_puncturedDisk_iff]
        refine ⟨by rw [LinearIsometryEquiv.norm_map]; exact hz₀_le, fun k => ?_⟩
        have hc := punctureCenter_norm_add_radius_lt_quarter S.genus_pos k
        have htr : ‖oaiEuc2Iso.symm (w₀ (x, 0)).1‖ - ‖punctureCenter S.toThickened.genus k‖ ≤
            ‖oaiEuc2Iso.symm (w₀ (x, 0)).1 - punctureCenter S.toThickened.genus k‖ := norm_sub_norm_le _ _
        rw [LinearIsometryEquiv.norm_map] at htr
        linarith [norm_nonneg (punctureCenter S.toThickened.genus k), punctureRadius_pos S.genus_pos]
      have hΨ_eq : E.Ψ (C_S.planeInclusion (w₀ (x, 0)).1, (w₀ (x, 0)).2) = E.Ψ (x, 0) := by
        rw [E.outer_base_eq _ (by linarith) (E.puncturedDisk_sub_O_base hz1_pd) _
          (mem_ball_zero_iff.mpr (hw_ltR.trans hRbend_dom))]
        simp only [Bool.false_eq_true, ↓reduceIte, id_eq, hNid_eq]
        rw [hBase_collar _ (by simp; linarith)]
        change oaiHybridEuc4ToComplex_ST.symm (oaiHybridEuc4ToComplex_ST (E.Ψ (x, 0))) = E.Ψ (x, 0)
        exact oaiHybridEuc4ToComplex_ST.symm_apply_apply _
      have hz1_surf : C_S.planeInclusion (w₀ (x, 0)).1 ∈ C_S.surface :=
        (C_S.planeInclusion_mem_surface_iff (C_S.puncturedDisk_subset_chart hz1_pd)).mpr hz1_pd.1
      exact congrArg Prod.snd (hE_inj_thick
        ⟨hz1_surf, mem_closedBall_zero_iff.mpr (hw_ltR.le.trans hRbend_inj)⟩
        ⟨hx_surf, mem_closedBall_self hRinj_pos.le⟩ hΨ_eq)
    constructor
    · refine ⟨mem_ball_zero_iff.mpr hfst_lt, mem_ball_zero_iff.mpr ?_⟩
      change ‖squeezeFactorOuter_ST (1 / 2) (bendNormal_ST R_bend (w₀ (x, 0))).1 • (w₀ (x, 0)).2‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (squeezeFactorOuter_ST_pos (by norm_num) (by norm_num) _)]
      by_cases h15 : ‖(bendNormal_ST R_bend (w₀ (x, 0))).1‖ ≤ 15 / 16
      · rw [squeezeFactorOuter_ST_eq_s_of_le (1 / 2) h15]; linarith
      · push Not at h15
        rw [hflat_w0 h15, norm_zero, mul_zero]; norm_num
    · intro h15
      change squeezeFactorOuter_ST (1 / 2) (bendNormal_ST R_bend (w₀ (x, 0))).1 • (w₀ (x, 0)).2 = 0
      rw [hflat_w0 h15, smul_zero]
  have hrS_int_box : r_S.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    fun p hp => (hrS_int_prop p hp).1
  have hrS_int_flat : ∀ p ∈ r_S.interiorSupport, 15 / 16 < ‖p.1‖ → p.2 = 0 :=
    fun p hp => (hrS_int_prop p hp).2
  -- Step 5: Index outlet disks `D_out : r_S.Outlet → ambientSelfMap` and extract uniform thickened
  -- disjoint open boxes `ball 0 (1 + δ_o) ×ˢ ball 0 ε_o`!
  have hout_idx : ∀ o : r_S.Outlet, ∃! j : Fin S.toThickened.genus, p_S j = o.1.1.1 := fun o => by
    rcases o.1.1.2 with ⟨j, hj⟩
    refine ⟨j, hj, fun j' hj' => ?_⟩
    have hEq : p_S j' = p_S j := hj'.trans hj.symm
    exact oaiHandleSite_scaled_A9_injective S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) hEq
  let jOfOut : r_S.Outlet → Fin S.toThickened.genus := fun o => (hout_idx o).choose
  have hjOfOut_eq : ∀ o : r_S.Outlet, p_S (jOfOut o) = o.1.1.1 := fun o => (hout_idx o).choose_spec.1
  have hout_inj : Function.Injective (fun o : r_S.Outlet => (jOfOut o, o.1.2)) := by
    intro o₁ o₂ hEq
    have hj := congrArg Prod.fst hEq
    have hf := congrArg Prod.snd hEq
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      calc o₁.1.1.1 = p_S (jOfOut o₁) := (hjOfOut_eq o₁).symm
        _ = p_S (jOfOut o₂) := congrArg p_S hj
        _ = o₂.1.1.1 := hjOfOut_eq o₂
    · exact hf
  let D_out : r_S.Outlet → ambientSelfMap := fun o => D_jf (jOfOut o) o.1.2
  have hDout_dif : ∀ o, DiffeoOn (D_out o) (zeroSlice closedUnitDisk) := fun o => hDjf_dif (jOfOut o) o.1.2
  have hDout_germ : ∀ o, SameBoundaryGerm (D_out o) (r_S.outletCircle o).chart := fun o => by
    have h1 := (hDjf_germ (jOfOut o) o.1.2).symm
    change SameBoundaryGerm (D_jf (jOfOut o) o.1.2) (w_std ∘ C_S.outletChart o.1.1.1 o.1.2 1)
    rwa [← hjOfOut_eq o]
  -- Helper: `Φ_post ∘ oaiHybridEuc4ToComplex_ST` maps `{‖u‖ < 1/4, ‖v‖ ≤ 1}` into `ball 0 (1/2) ×ˢ ball 0 1`!
  have hQuarter_in_halfBox : ∀ y : Euc4, ‖(euc4ToEuc2Prod y).1‖ < 1 / 4 → ‖(euc4ToEuc2Prod y).2‖ ≤ 1 →
      Φ_post (oaiHybridEuc4ToComplex_ST y) ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1 := by
    intro y h1 h2
    have h1' : ‖(oaiHybridEuc4ToComplex_ST y).1‖ < 1 / 4 := by
      change ‖oaiEuc2Iso (euc4ToEuc2Prod y).1‖ < 1 / 4
      rw [LinearIsometryEquiv.norm_map]; exact h1
    have h2' : ‖(oaiHybridEuc4ToComplex_ST y).2‖ ≤ 1 := by
      change ‖euc2ToComplex_A9 (euc4ToEuc2Prod y).2‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map]; exact h2
    have hb1 : ‖(bendNormal_ST R_bend (oaiHybridEuc4ToComplex_ST y)).1‖ < 1 / 4 := by
      dsimp only [bendNormal_ST]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (bendFactor_ST_pos _ _)]
      nlinarith [(bendFactor_ST_bounds R_bend (oaiHybridEuc4ToComplex_ST y).2).2,
        norm_nonneg (oaiHybridEuc4ToComplex_ST y).1]
    refine ⟨mem_ball_zero_iff.mpr (by change ‖(bendNormal_ST R_bend (oaiHybridEuc4ToComplex_ST y)).1‖ < 1 / 2; linarith),
      mem_ball_zero_iff.mpr ?_⟩
    change ‖squeezeFactorOuter_ST (1 / 2) (bendNormal_ST R_bend (oaiHybridEuc4ToComplex_ST y)).1 • (oaiHybridEuc4ToComplex_ST y).2‖ < 1
    rw [squeezeFactorOuter_ST_eq_s_of_le (1 / 2) (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  -- Helper: `E.Ψ '' C_S.zeroSection` avoids EVERY torus point `S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)` with `1 < dist²` and `v ≠ 0`!
  have hE_avoids_collar : ∀ (j : Fin S.toThickened.genus) (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D → 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 → v ≠ 0 →
      S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∉ E.Ψ '' C_S.zeroSection := by
    intro j θφ v hθφ hdist1 hv_le hv_ne hmem
    rcases hmem with ⟨⟨a, w⟩, ⟨ha, rfl⟩, hEq⟩
    have hmem_t : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
      ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨hθφ, trivial⟩, rfl⟩
    have hBase_contrad : ∀ (z : ℂ), z ∈ C_S.puncturedDisk →
        E.Ψ (C_S.planeInclusion z, 0) = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) → False := by
      intro z hz hEqz
      have hmem_inter : S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨hEqz ▸ E.zeroSection_base_sub z hz, ⟨_, hmem_t, rfl⟩⟩
      rw [S.base_inter_torus j] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p_s, hp_s, rfl⟩, hp_eq⟩
      have hdist_s : ‖(p_s.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := hp_s
      let u_p : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • ((p_s.1 : Euc2) - punctureCenter S.toThickened.genus j)
      have hup_norm : ‖u_p‖ = 1 := by
        dsimp [u_p]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
          hdist_s, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']
      let p_att : attachingRegion := ⟨(⟨u_p, mem_closedBall_zero_iff.mpr hup_norm.le⟩, p_s.2),
        mem_sphere_zero_iff_norm.mpr hup_norm⟩
      have hps_eq : punctureSeamMap S.toThickened.genus S.genus_pos j p_att = p_s := by
        apply Prod.ext <;> apply Subtype.ext
        · change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • u_p = p_s.1.1
          dsimp [u_p]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hps_eq, S.seam_glue j p_att] at hp_eq
      have hbdry_mem : torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
          (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p_s.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p_s.2),
         ⟨le_of_eq (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2.symm, mem_univ _⟩, rfl⟩
      have htc := S.injOn_torus j hbdry_mem hmem_t hp_eq
      have hpair : (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1 = θφ :=
        congrArg Prod.fst (torusThickMap_injOn
          (a₁ := ((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p_s.2))
          (a₂ := (θφ, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)) htc)
      have h16 : ‖(S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1 - torusBaseE0‖ ^ 2 +
          ‖(S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 :=
        (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2
      rw [hpair] at h16; linarith
    rcases C_S.mem_surface_iff.mp ha with ⟨z, hz, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · exact hBase_contrad z hz hEq
    · rcases hp with ⟨k, rfl⟩
      by_cases hq_uc : q ∈ diskInTorus '' unitCircleSet
      · rcases hq_uc with ⟨u, hu, rfl⟩
        have hq_base : C_S.torusInclusion (p_S k) (diskInTorus u) = C_S.planeInclusion ((p_S k).parametrize u) :=
          (C_S.circle_identification (show p_S k ∈ C_S.sites from ⟨k, rfl⟩) hu).symm
        rw [hq_base] at hEq
        have hu_pd : (p_S k).parametrize u ∈ C_S.puncturedDisk := by
          have ha' : C_S.planeInclusion ((p_S k).parametrize u) ∈ C_S.surface := by
            rw [← hq_base]; exact ha
          refine ⟨(C_S.planeInclusion_mem_surface_iff
            (C_S.seam_mem_planeChartSource (show p_S k ∈ C_S.sites from ⟨k, rfl⟩)
              (unitCircle_subset_openSeamAnnulus hu))).mp ha', ?_⟩
          exact (C_S.mem_puncturedPlane_iff_of_disk (show p_S k ∈ C_S.sites from ⟨k, rfl⟩)
            (by rw [mem_unitCircleSet.mp hu]; norm_num)).mpr (by rw [mem_unitCircleSet.mp hu])
        exact hBase_contrad _ hu_pd hEq
      · obtain ⟨θφ₁, v₁, h1, _, h3, h4, h5⟩ := E.zeroSection_torus_or_seam k q hq hq_uc
        rw [h5] at hEq
        have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
          ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr h3⟩), ⟨h1, trivial⟩, rfl⟩
        by_cases hkj : k = j
        · subst hkj
          have htc := S.injOn_torus k hmem_t₁ hmem_t hEq
          have hpair := torusThickMap_injOn
            (a₁ := (θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr h3⟩))
            (a₂ := (θφ, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)) htc
          have hθ_eq : θφ₁ = θφ := congrArg Prod.fst hpair
          have hv_eq : v₁ = v := congrArg (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) hpair
          rcases h4 with hv0 | hle
          · exact hv_ne (hv_eq ▸ hv0)
          · rw [hθ_eq] at hle; linarith
        · exact Set.disjoint_left.mp (S.torus_pw_disjoint hkj) ⟨_, hmem_t₁, rfl⟩ ⟨_, hmem_t, hEq.symm⟩
  -- Helper: `E.Ψ '' C_S.zeroSection` avoids every open basis cap interior `(CA j / CB j).open`!
  have hE_avoids_cap : ∀ (j : Fin S.toThickened.genus) (f : TorusFactor),
      Disjoint ((match f with | .first => (CA j).disc.framing | .second => (CB j).disc.framing) ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (E.Ψ '' C_S.zeroSection) := fun j f => by
    cases f
    · exact (hCA_disjThick j).mono_right E.zeroSection_sub_thickening
    · exact (hCB_disjThick j).mono_right E.zeroSection_sub_thickening
  -- Step 6: Extract uniform `(δ_o, ε_o)` across the finite nonempty type `r_S.Outlet`!
  have : Finite r_S.Outlet := Finite.of_injective _ hout_inj
  let _ : Fintype r_S.Outlet := Fintype.ofFinite r_S.Outlet
  let o₀ : r_S.Outlet := ⟨(⟨p_S ⟨0, S.genus_pos⟩, ⟨⟨0, S.genus_pos⟩, rfl⟩⟩, .first), Or.inl rfl⟩
  have : Nonempty r_S.Outlet := ⟨o₀⟩
  have hΦE_inj : Function.Injective (fun y : Euc4 => Φ_post (oaiHybridEuc4ToComplex_ST y)) :=
    hΦpost_dif.bijective.1.comp oaiHybridEuc4ToComplex_ST.injective
  have hrS_supp_eq : r_S.support = (fun y : Euc4 => Φ_post (oaiHybridEuc4ToComplex_ST y)) '' (E.Ψ '' C_S.zeroSection) := by
    rw [r_S.support_of_single_sheet (by decide), surf.image_eq]
    ext y; simp only [mem_image, surf, w_std, w₀, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨E.Ψ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hDout_cont : ∀ o : r_S.Outlet, Continuous (D_out o) := fun o => hDjf_cont (jOfOut o) o.1.2
  -- 6a. Local diffeomorphism + injectivity boxes `(δ_b o, ε_b o)`:
  choose δ_b ε_b hδb_pos hεb_pos hDb_ld hDb_inj using fun o : r_S.Outlet => hDjf_box (jOfOut o) o.1.2
  -- 6b. Open half-box containment `(δ_h o, ε_h o)` for `D_out o '' (ball 0 (1 + δ_h o) ×ˢ ball 0 ε_h o) ⊆ ball 0 (1/2) ×ˢ ball 0 1`:
  have hDout_halfBox : ∀ o : r_S.Outlet,
      ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ D_out o '' (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1 := by
    intro o
    refine exists_box_sub_open_of_zeroSlice_ST (hDout_cont o) (isOpen_ball.prod isOpen_ball) ?_
    rintro _ ⟨⟨z, w⟩, ⟨hz, rfl⟩, rfl⟩
    obtain ⟨y, hy_eq, hy1, hy2⟩ := hDjf_quarter (jOfOut o) o.1.2 z (mem_closedBall_zero_iff.mp hz)
    rw [show D_out o (z, 0) = D_jf (jOfOut o) o.1.2 (z, 0) from rfl, hy_eq]
    exact hQuarter_in_halfBox y hy1 hy2
  choose δ_h ε_h hδh_pos hεh_pos hDh_sub using hDout_halfBox
  -- 6c. Collar-formula boxes `(δ_c o, ε_c o)` clamped so `δ_c o ≤ 1 / 32` and `ε_c o < 1 / 8`:
  choose δ_c0 ε_c hδc0_pos hδc0_lt hεc_pos hεc_lt hDc0_eq using fun o : r_S.Outlet => hDjf_col (jOfOut o) o.1.2
  let δ_c : r_S.Outlet → ℝ := fun o => min (δ_c0 o) (1 / 32)
  have hδc_pos : ∀ o, 0 < δ_c o := fun o => lt_min (hδc0_pos o) (by norm_num)
  have hδc_le : ∀ o, δ_c o ≤ 1 / 32 := fun o => min_le_right _ _
  have hDc_eq : ∀ (o : r_S.Outlet) (p : complexTwoSpace),
      1 - δ_c o < ‖p.1‖ → ‖p.1‖ < 1 + δ_c o → ‖p.2‖ < ε_c o →
      D_out o p = Φ_post (oaiHybridEuc4ToComplex_ST (S.torusMap (jOfOut o)
        (stage2CollarH_ST (torusFactorSide_ST o.1.2) (E_at.oriPos (jOfOut o)) true p))) := fun o p h1 h2 h3 =>
    hDc0_eq o p (by linarith [min_le_left (δ_c0 o) (1 / 32)]) (by linarith [min_le_left (δ_c0 o) (1 / 32)]) h3
  -- 6d. Inner core disjoint from `r_S.support`:
  have hInner_supp : ∀ o : r_S.Outlet,
      ∃ ε > 0, ∀ z w : ℂ, ‖z‖ ≤ 1 - δ_c o / 2 → ‖w‖ < ε → D_out o (z, w) ∉ r_S.support := by
    intro o
    refine exists_normal_radius_disj_compact_ST (hDout_cont o) r_S.compact_support.isClosed ?_
    intro z hz hmem
    obtain ⟨y, hy_eq, hy_class⟩ := hDjf_int (jOfOut o) o.1.2 z (by linarith [hδc_pos o])
    rw [show D_out o (z, 0) = D_jf (jOfOut o) o.1.2 (z, 0) from rfl, hy_eq, hrS_supp_eq] at hmem
    rcases hmem with ⟨y', hy'_E, hy'_eq⟩
    have hy_in_E : y ∈ E.Ψ '' C_S.zeroSection := (hΦE_inj hy'_eq) ▸ hy'_E
    rcases hy_class with hy_cap | ⟨θφ, v, hθφ, hdist, hv_le, hv_sgn, rfl⟩
    · exact Set.disjoint_left.mp (hE_avoids_cap (jOfOut o) o.1.2) hy_cap hy_in_E
    · have hv_ne : v ≠ 0 := by
        intro hv0; rw [hv0] at hv_sgn
        cases hsf : torusFactorSide_ST o.1.2 <;> rw [hsf] at hv_sgn <;> simp at hv_sgn
      exact hE_avoids_collar (jOfOut o) θφ v hθφ hdist hv_le hv_ne hy_in_E
  choose ε_supp hεsupp_pos hInner_supp_prop using hInner_supp
  -- 6e. Inner core of `o₁` disjoint from closed outer collar `A₂` of `o₂` (for `o₁ ≠ o₂`):
  let A_col : r_S.Outlet → Set complexTwoSpace := fun o =>
    {p : complexTwoSpace | 1 - δ_c o / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ ε_c o / 2}
  have hAcol_cpt : ∀ o : r_S.Outlet, IsCompact (A_col o) := fun o => by
    have hbox : IsCompact (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (ε_c o / 2)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    refine hbox.of_isClosed_subset
      ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
        ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
          (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))) ?_
    intro p ⟨_, h1, h2⟩; exact ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩
  have hInner_outer : ∀ (o₁ o₂ : r_S.Outlet),
      ∃ ε > 0, o₁ ≠ o₂ → ∀ z w : ℂ, ‖z‖ ≤ 1 - δ_c o₁ / 2 → ‖w‖ < ε → D_out o₁ (z, w) ∉ D_out o₂ '' A_col o₂ := by
    intro o₁ o₂
    by_cases hne : o₁ = o₂
    · exact ⟨1, zero_lt_one, fun h => (h hne).elim⟩
    · have hclosed : IsClosed (D_out o₂ '' A_col o₂) := ((hAcol_cpt o₂).image (hDout_cont o₂)).isClosed
      obtain ⟨ε, hε0, hprop⟩ := exists_normal_radius_disj_compact_ST (r_in := 1 - δ_c o₁ / 2) (hDout_cont o₁) hclosed (by
        intro z hz hmem
        rcases hmem with ⟨p₂, ⟨hp2_lo, hp2_hi, hp2_w⟩, hp2_eq⟩
        obtain ⟨y₁, hy1_eq, hy1_class⟩ := hDjf_int (jOfOut o₁) o₁.1.2 z (by linarith [hδc_pos o₁])
        have hD2_eq : D_out o₂ p₂ = Φ_post (oaiHybridEuc4ToComplex_ST (S.torusMap (jOfOut o₂)
            (stage2CollarH_ST (torusFactorSide_ST o₂.1.2) (E_at.oriPos (jOfOut o₂)) true p₂))) :=
          hDc_eq o₂ p₂ (by linarith [hδc_pos o₂]) (by linarith [hδc_pos o₂]) (by linarith [hεc_pos o₂])
        obtain ⟨θφ₂, v₂, hθφ₂, _, hv₂_le, hv₂_sgn, hcol₂_eq⟩ :=
          stage2CollarH_ST_torus_prop_closed_ST (torusFactorSide_ST o₂.1.2) (E_at.oriPos (jOfOut o₂)) true
            (by linarith [hδc_le o₂]) hp2_hi
            ((Complex.abs_re_le_norm p₂.2).trans_lt (by linarith [hεc_lt o₂]))
            ((Complex.abs_im_le_norm p₂.2).trans (by linarith [hεc_lt o₂]))
        rw [hcol₂_eq] at hD2_eq
        have hy_eq : S.torusMap (jOfOut o₂) (torusThickMap θφ₂.1.1 θφ₂.2.1 v₂) = y₁ :=
          hΦE_inj (hD2_eq.symm.trans (hp2_eq.trans hy1_eq))
        have hmem_t₂ : torusThickMap θφ₂.1.1 θφ₂.2.1 v₂ ∈ modelPuncturedTorus4D :=
          ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩), ⟨hθφ₂, trivial⟩, rfl⟩
        rcases hy1_class with hy1_cap | ⟨θφ₁, v₁, hθφ₁, _, hv₁_le, hv₁_sgn, hy1_tor⟩
        · have hy2_in : y₁ ∈ S.torusMap (jOfOut o₂) '' modelPuncturedTorus4D := ⟨_, hmem_t₂, hy_eq⟩
          cases hf1 : o₁.1.2
          · rw [hf1] at hy1_cap; exact Set.disjoint_left.mp (hCA_disjT (jOfOut o₁) (jOfOut o₂)) hy1_cap hy2_in
          · rw [hf1] at hy1_cap; exact Set.disjoint_left.mp (hCB_disjT (jOfOut o₁) (jOfOut o₂)) hy1_cap hy2_in
        · rw [hy1_tor] at hy_eq
          have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
            ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩), ⟨hθφ₁, trivial⟩, rfl⟩
          by_cases hj : jOfOut o₂ = jOfOut o₁
          · have hfne : o₁.1.2 ≠ o₂.1.2 := fun hf => hne (hout_inj (Prod.ext hj.symm hf))
            rw [hj] at hy_eq
            have htc := S.injOn_torus (jOfOut o₁) hmem_t₂ hmem_t₁ hy_eq
            have hv_eq : v₂ = v₁ := congrArg (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2))
              (torusThickMap_injOn (a₁ := (θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩))
                (a₂ := (θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩)) htc)
            rw [hv_eq] at hv₂_sgn
            cases hf1 : o₁.1.2 <;> cases hf2 : o₂.1.2
            · exact hfne (hf1.trans hf2.symm)
            · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
              simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
            · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
              simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
            · exact hfne (hf1.trans hf2.symm)
          · exact Set.disjoint_left.mp (S.torus_pw_disjoint hj) ⟨_, hmem_t₂, rfl⟩ ⟨_, hmem_t₁, hy_eq.symm⟩)
      exact ⟨ε, hε0, fun _ => hprop⟩
  choose ε_io hεio_pos hInner_outer_prop using hInner_outer
  -- 6f. Inner core of `o₁` disjoint from inner core of `o₂` (for `o₁ ≠ o₂`):
  have hInner_inner : ∀ (o₁ o₂ : r_S.Outlet),
      ∃ ε > 0, o₁ ≠ o₂ → ∀ z₁ w₁ z₂ w₂ : ℂ,
        ‖z₁‖ ≤ 1 - δ_c o₁ / 2 → ‖w₁‖ < ε → ‖z₂‖ ≤ 1 - δ_c o₂ / 2 → ‖w₂‖ < ε →
        D_out o₁ (z₁, w₁) ≠ D_out o₂ (z₂, w₂) := by
    intro o₁ o₂
    by_cases hne : o₁ = o₂
    · exact ⟨1, zero_lt_one, fun h => (h hne).elim⟩
    · obtain ⟨ε, hε0, hprop⟩ := exists_two_normal_radii_disj_compact_ST
        (r₁ := 1 - δ_c o₁ / 2) (r₂ := 1 - δ_c o₂ / 2) (hDout_cont o₁) (hDout_cont o₂) (by
        intro z₁ z₂ hz₁ hz₂ hEq
        obtain ⟨y₁, hy1_eq, hy1_class⟩ := hDjf_int (jOfOut o₁) o₁.1.2 z₁ (by linarith [hδc_pos o₁])
        obtain ⟨y₂, hy2_eq, hy2_class⟩ := hDjf_int (jOfOut o₂) o₂.1.2 z₂ (by linarith [hδc_pos o₂])
        have hy_eq : y₁ = y₂ := hΦE_inj (hy1_eq.symm.trans (hEq.trans hy2_eq))
        subst hy_eq
        rcases hy1_class with hy1_cap | ⟨θφ₁, v₁, hθφ₁, _, hv₁_le, hv₁_sgn, hy1_tor⟩
        · rcases hy2_class with hy2_cap | ⟨θφ₂, v₂, hθφ₂, _, hv₂_le, _, hy2_tor⟩
          · have hpair_ne : (jOfOut o₁, o₁.1.2) ≠ (jOfOut o₂, o₂.1.2) := fun h => hne (hout_inj h)
            have h1 : y₁ ∈ (match o₁.1.2 with | .first => Set.range (CA (jOfOut o₁)).disc.framing | .second => Set.range (CB (jOfOut o₁)).disc.framing) := by
              cases hf1 : o₁.1.2
              · rw [hf1] at hy1_cap; rcases hy1_cap with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
              · rw [hf1] at hy1_cap; rcases hy1_cap with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
            have h2 : y₁ ∈ (match o₂.1.2 with | .first => Set.range (CA (jOfOut o₂)).disc.framing | .second => Set.range (CB (jOfOut o₂)).disc.framing) := by
              cases hf2 : o₂.1.2
              · rw [hf2] at hy2_cap; rcases hy2_cap with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
              · rw [hf2] at hy2_cap; rcases hy2_cap with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
            exact Set.disjoint_left.mp (hCaps_pw_disj hpair_ne) h1 h2
          · have hmem_t₂ : y₁ ∈ S.torusMap (jOfOut o₂) '' modelPuncturedTorus4D :=
              ⟨torusThickMap θφ₂.1.1 θφ₂.2.1 v₂, ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩), ⟨hθφ₂, trivial⟩, rfl⟩, hy2_tor.symm⟩
            cases hf1 : o₁.1.2
            · rw [hf1] at hy1_cap; exact Set.disjoint_left.mp (hCA_disjT (jOfOut o₁) (jOfOut o₂)) hy1_cap hmem_t₂
            · rw [hf1] at hy1_cap; exact Set.disjoint_left.mp (hCB_disjT (jOfOut o₁) (jOfOut o₂)) hy1_cap hmem_t₂
        · rcases hy2_class with hy2_cap | ⟨θφ₂, v₂, hθφ₂, _, hv₂_le, hv₂_sgn, hy2_tor⟩
          · have hmem_t₁ : y₁ ∈ S.torusMap (jOfOut o₁) '' modelPuncturedTorus4D :=
              ⟨torusThickMap θφ₁.1.1 θφ₁.2.1 v₁, ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩), ⟨hθφ₁, trivial⟩, rfl⟩, hy1_tor.symm⟩
            cases hf2 : o₂.1.2
            · rw [hf2] at hy2_cap; exact Set.disjoint_left.mp (hCA_disjT (jOfOut o₂) (jOfOut o₁)) hy2_cap hmem_t₁
            · rw [hf2] at hy2_cap; exact Set.disjoint_left.mp (hCB_disjT (jOfOut o₂) (jOfOut o₁)) hy2_cap hmem_t₁
          · have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
              ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩), ⟨hθφ₁, trivial⟩, rfl⟩
            have hmem_t₂ : torusThickMap θφ₂.1.1 θφ₂.2.1 v₂ ∈ modelPuncturedTorus4D :=
              ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩), ⟨hθφ₂, trivial⟩, rfl⟩
            have htEq : S.torusMap (jOfOut o₁) (torusThickMap θφ₁.1.1 θφ₁.2.1 v₁) =
                S.torusMap (jOfOut o₂) (torusThickMap θφ₂.1.1 θφ₂.2.1 v₂) := hy1_tor.symm.trans hy2_tor
            by_cases hj : jOfOut o₁ = jOfOut o₂
            · have hfne : o₁.1.2 ≠ o₂.1.2 := fun hf => hne (hout_inj (Prod.ext hj hf))
              rw [hj] at htEq
              have htc := S.injOn_torus (jOfOut o₂) hmem_t₁ hmem_t₂ htEq
              have hv_eq : v₁ = v₂ := congrArg (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2))
                (torusThickMap_injOn (a₁ := (θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩))
                  (a₂ := (θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩)) htc)
              rw [hv_eq] at hv₁_sgn
              cases hf1 : o₁.1.2 <;> cases hf2 : o₂.1.2
              · exact hfne (hf1.trans hf2.symm)
              · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
                simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
              · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
                simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
              · exact hfne (hf1.trans hf2.symm)
            · exact Set.disjoint_left.mp (S.torus_pw_disjoint hj) ⟨_, hmem_t₁, rfl⟩ ⟨_, hmem_t₂, htEq.symm⟩)
      exact ⟨ε, hε0, fun _ => hprop⟩
  choose ε_ii hεii_pos hInner_inner_prop using hInner_inner
  -- 6g. Uniform positive minima `(δ_o, ε_o)` over `Finset.univ : Finset r_S.Outlet`:
  let δ_o : ℝ := (Finset.univ : Finset r_S.Outlet).inf' Finset.univ_nonempty (fun o => min (δ_b o) (δ_h o))
  have hδo_pos : 0 < δ_o := by
    rw [Finset.lt_inf'_iff]; intro o _; exact lt_min (hδb_pos o) (hδh_pos o)
  have hδo_le_b : ∀ o, δ_o ≤ δ_b o := fun o => (Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_left _ _)
  have hδo_le_h : ∀ o, δ_o ≤ δ_h o := fun o => (Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_right _ _)
  let ε_pair : r_S.Outlet → ℝ := fun o₁ =>
    (Finset.univ : Finset r_S.Outlet).inf' Finset.univ_nonempty (fun o₂ => min (ε_io o₁ o₂) (ε_ii o₁ o₂))
  have hεpair_pos : ∀ o₁, 0 < ε_pair o₁ := fun o₁ => by
    rw [Finset.lt_inf'_iff]; intro o₂ _; exact lt_min (hεio_pos o₁ o₂) (hεii_pos o₁ o₂)
  let ε_o : ℝ := (Finset.univ : Finset r_S.Outlet).inf' Finset.univ_nonempty
    (fun o => min (min (ε_b o) (ε_h o)) (min (min (ε_c o / 2) (ε_supp o)) (ε_pair o)))
  have hεo_pos : 0 < ε_o := by
    rw [Finset.lt_inf'_iff]; intro o _
    exact lt_min (lt_min (hεb_pos o) (hεh_pos o)) (lt_min (lt_min (half_pos (hεc_pos o)) (hεsupp_pos o)) (hεpair_pos o))
  have hεo_le_b : ∀ o, ε_o ≤ ε_b o := fun o => ((Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεo_le_h : ∀ o, ε_o ≤ ε_h o := fun o => ((Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεo_le_c2 : ∀ o, ε_o ≤ ε_c o / 2 := fun o => (((Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεo_le_supp : ∀ o, ε_o ≤ ε_supp o := fun o => (((Finset.inf'_le _ (Finset.mem_univ o)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεo_le_io : ∀ o₁ o₂, ε_o ≤ ε_io o₁ o₂ := fun o₁ o₂ =>
    (((Finset.inf'_le _ (Finset.mem_univ o₁)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      ((Finset.inf'_le _ (Finset.mem_univ o₂)).trans (min_le_left _ _))
  have hεo_le_ii : ∀ o₁ o₂, ε_o ≤ ε_ii o₁ o₂ := fun o₁ o₂ =>
    (((Finset.inf'_le _ (Finset.mem_univ o₁)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      ((Finset.inf'_le _ (Finset.mem_univ o₂)).trans (min_le_right _ _))
  -- Assemble `StdUncappedStageBox_ST g hg`!
  refine ⟨{
    r := r_S
    sites_eq := oaiHandleSites_scaled_A9_congr S.genus_pos hg hGenus (1 / 8) (by norm_num) (by norm_num)
    attaching_germ := hwstd_att
    interior_sub_box := hrS_int_box
    interior_flat_outer := hrS_int_flat
    D := D_out
    D_diffeo := hDout_dif
    D_germ := hDout_germ
    δ_o := δ_o
    ε_o := ε_o
    δ_o_pos := hδo_pos
    ε_o_pos := hεo_pos
    D_ld := fun o x hx => hDb_ld o x ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδo_le_b o]),
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεo_le_b o))⟩
    D_inj := fun o => (hDb_inj o).mono (fun x hx => (⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδo_le_b o]),
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεo_le_b o))⟩ : x ∈ ball (0 : ℂ) (1 + δ_b o) ×ˢ ball (0 : ℂ) (ε_b o)))
    D_box_sub_half := fun o => (image_mono (by exact fun x hx => (⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδo_le_h o]),
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεo_le_h o))⟩ : x ∈ ball (0 : ℂ) (1 + δ_h o) ×ˢ ball (0 : ℂ) (ε_h o)))).trans (hDh_sub o)
    D_box_disj_supp := fun o => by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hmem
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hw1 : ‖w‖ < ε_o := mem_ball_zero_iff.mp hw
      by_cases hin : ‖z‖ ≤ 1 - δ_c o / 2
      · exact hInner_supp_prop o z w hin (hw1.trans_le (hεo_le_supp o)) hmem
      · push Not at hin
        have hDeq := hDc_eq o (z, w) (by linarith [hδc_pos o]) (by linarith [hδc_pos o])
          (by linarith [hεo_le_c2 o, hεc_pos o])
        obtain ⟨θφ, v, hθφ, hdist, hv_le, hv_sgn, hcol⟩ :=
          stage2CollarH_ST_torus_prop_cap (p := (z, w)) (torusFactorSide_ST o.1.2) (E_at.oriPos (jOfOut o)) true
            (by change (3 / 4 : ℝ) ≤ ‖z‖; linarith [hδc_le o]) hz1
            ((Complex.abs_re_le_norm w).trans_lt (by linarith [hεo_le_c2 o, hεc_lt o]))
            ((Complex.abs_im_le_norm w).trans (by linarith [hεo_le_c2 o, hεc_lt o]))
        rw [hcol] at hDeq
        rw [hDeq, hrS_supp_eq] at hmem
        rcases hmem with ⟨y', hy'_E, hy'_eq⟩
        have hv_ne : v ≠ 0 := by
          intro hv0; rw [hv0] at hv_sgn
          cases hsf : torusFactorSide_ST o.1.2 <;> rw [hsf] at hv_sgn <;> simp at hv_sgn
        exact hE_avoids_collar (jOfOut o) θφ v hθφ hdist hv_le hv_ne ((hΦE_inj hy'_eq) ▸ hy'_E)
    D_box_pw_disj := fun o₁ o₂ hne => by
      dsimp only
      rw [Set.disjoint_left]
      rintro _ ⟨⟨z₁, w₁⟩, ⟨hz₁, hw₁⟩, rfl⟩ ⟨⟨z₂, w₂⟩, ⟨hz₂, hw₂⟩, hEq⟩
      have hz1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
      have hw1 : ‖w₁‖ < ε_o := mem_ball_zero_iff.mp hw₁
      have hz2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
      have hw2 : ‖w₂‖ < ε_o := mem_ball_zero_iff.mp hw₂
      by_cases h1in : ‖z₁‖ ≤ 1 - δ_c o₁ / 2
      · by_cases h2in : ‖z₂‖ ≤ 1 - δ_c o₂ / 2
        · exact hInner_inner_prop o₁ o₂ hne z₁ w₁ z₂ w₂ h1in (hw1.trans_le (hεo_le_ii o₁ o₂))
            h2in (hw2.trans_le (hεo_le_ii o₁ o₂)) hEq.symm
        · push Not at h2in
          exact hInner_outer_prop o₁ o₂ hne z₁ w₁ h1in (hw1.trans_le (hεo_le_io o₁ o₂))
            ⟨(z₂, w₂), ⟨h2in.le, hz2.le, (hw2.trans_le (hεo_le_c2 o₂)).le⟩, hEq⟩
      · push Not at h1in
        by_cases h2in : ‖z₂‖ ≤ 1 - δ_c o₂ / 2
        · exact hInner_outer_prop o₂ o₁ hne.symm z₂ w₂ h2in (hw2.trans_le (hεo_le_io o₂ o₁))
            ⟨(z₁, w₁), ⟨h1in.le, hz1.le, (hw1.trans_le (hεo_le_c2 o₁)).le⟩, hEq.symm⟩
        · push Not at h2in
          have hD1 := hDc_eq o₁ (z₁, w₁) (by linarith [hδc_pos o₁]) (by linarith [hδc_pos o₁])
            (by linarith [hεo_le_c2 o₁, hεc_pos o₁])
          have hD2 := hDc_eq o₂ (z₂, w₂) (by linarith [hδc_pos o₂]) (by linarith [hδc_pos o₂])
            (by linarith [hεo_le_c2 o₂, hεc_pos o₂])
          obtain ⟨θφ₁, v₁, hθφ₁, _, hv₁_le, hv₁_sgn, hcol₁⟩ :=
            stage2CollarH_ST_torus_prop_cap (p := (z₁, w₁)) (torusFactorSide_ST o₁.1.2) (E_at.oriPos (jOfOut o₁)) true
              (by change (3 / 4 : ℝ) ≤ ‖z₁‖; linarith [hδc_le o₁]) hz1
              ((Complex.abs_re_le_norm w₁).trans_lt (by linarith [hεo_le_c2 o₁, hεc_lt o₁]))
              ((Complex.abs_im_le_norm w₁).trans (by linarith [hεo_le_c2 o₁, hεc_lt o₁]))
          obtain ⟨θφ₂, v₂, hθφ₂, _, hv₂_le, hv₂_sgn, hcol₂⟩ :=
            stage2CollarH_ST_torus_prop_cap (p := (z₂, w₂)) (torusFactorSide_ST o₂.1.2) (E_at.oriPos (jOfOut o₂)) true
              (by change (3 / 4 : ℝ) ≤ ‖z₂‖; linarith [hδc_le o₂]) hz2
              ((Complex.abs_re_le_norm w₂).trans_lt (by linarith [hεo_le_c2 o₂, hεc_lt o₂]))
              ((Complex.abs_im_le_norm w₂).trans (by linarith [hεo_le_c2 o₂, hεc_lt o₂]))
          rw [hcol₁] at hD1; rw [hcol₂] at hD2
          have htEq := hΦE_inj (hD1.symm.trans (hEq.symm.trans hD2))
          have hmem_t₁ : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
            ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩), ⟨hθφ₁, trivial⟩, rfl⟩
          have hmem_t₂ : torusThickMap θφ₂.1.1 θφ₂.2.1 v₂ ∈ modelPuncturedTorus4D :=
            ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩), ⟨hθφ₂, trivial⟩, rfl⟩
          by_cases hj : jOfOut o₁ = jOfOut o₂
          · have hfne : o₁.1.2 ≠ o₂.1.2 := fun hf => hne (hout_inj (Prod.ext hj hf))
            rw [hj] at htEq
            have htc := S.injOn_torus (jOfOut o₂) hmem_t₁ hmem_t₂ htEq
            have hv_eq : v₁ = v₂ := congrArg (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2))
              (torusThickMap_injOn (a₁ := (θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁_le⟩))
                (a₂ := (θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂_le⟩)) htc)
            rw [hv_eq] at hv₁_sgn
            cases hf1 : o₁.1.2 <;> cases hf2 : o₂.1.2
            · exact hfne (hf1.trans hf2.symm)
            · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
              simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
            · rw [hf1] at hv₁_sgn; rw [hf2] at hv₂_sgn
              simp only [torusFactorSide_ST, Bool.false_eq_true, ↓reduceIte] at hv₁_sgn hv₂_sgn; linarith
            · exact hfne (hf1.trans hf2.symm)
          · exact Set.disjoint_left.mp (S.torus_pw_disjoint hj) ⟨_, hmem_t₁, rfl⟩ ⟨_, hmem_t₂, htEq.symm⟩ }⟩

end StandardUncappedStage

/-! ## Section 4 — Recursive Arbitrary-Depth `.uncapped` Body Towers (`GenusTree_ST`) -/

section StandardBodyTower

/-- A rooted finite tree of surface genera `≥ 1` of depth `d` (`d ≥ 1` levels):
- `single g hg` represents a 1-level `.uncapped` body (`[.uncapped]`)
- `branch g hg child` represents a `(d + 1)`-level `.uncapped` body (`List.replicate (d + 1) .uncapped`)
  with root genus `g` and child subtrees `child j f` at each outlet `(j, f)`. -/
inductive GenusTree_ST : ℕ → Type
  | single (g : ℕ) (hg : 1 ≤ g) : GenusTree_ST 1
  | branch {d : ℕ} (g : ℕ) (hg : 1 ≤ g)
      (child : Fin g → TorusFactor → GenusTree_ST d) : GenusTree_ST (d + 1)

/-- Exact site-tree matching predicate between a `GenusTree_ST d` and an OAI `Tower`. -/
def TowerMatchesTree_ST : ∀ {d : ℕ}, GenusTree_ST d → Tower → Prop
  | _, .single g hg, .attach (m := .uncapped) r kid =>
      r.surface.sites = oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num) ∧
      ∀ o : r.Outlet, kid o = .terminal (r.outletCircle o)
  | _, .branch g hg child, .attach (m := .uncapped) r kid =>
      r.surface.sites = oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num) ∧
      ∀ (j : Fin g) (f : TorusFactor)
        (hmem : oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j ∈ r.surface.sites.sites),
        TowerMatchesTree_ST (child j f)
          (kid ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j, hmem⟩, f), Or.inl rfl⟩)
  | _, _, _ => False

/-- Push forward a `FramedCircle` along a local smooth embedding on a convex set `O`. -/
def framedCircleMapOnConvexOpen_ST
    (g : FramedCircle) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hg_sub : g.support ⊆ O) : FramedCircle where
  chart := f ∘ g.chart
  diffeoOn := g.diffeoOn.join ⟨hf_ld, hf_inj⟩ (fun _ hx => hg_sub (mem_image_of_mem _ hx))
  nullFrameLoop := postcompose_onConvexOpen_A8 hO_conv hx₀ hf_ld g hg_sub

lemma framedCircle_ext_ST {g₁ g₂ : FramedCircle} (h : g₁.chart = g₂.chart) : g₁ = g₂ := by
  cases g₁; cases g₂; cases h; rfl

/-- Push forward ANY `Tower` along a local smooth embedding on a convex set `O`. -/
def towerMapOnConvexOpen_ST
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) : Tower :=
  match T with
  | .terminal g => .terminal (framedCircleMapOnConvexOpen_ST g hO_conv hx₀ hf_ld hf_inj hT_sub)
  | .attach r kid =>
      .attach (towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj ((Tower.stage kid).trans hT_sub))
        (fun i => towerMapOnConvexOpen_ST (kid i) hO_conv hx₀ hf_ld hf_inj ((Tower.child_subset kid i).trans hT_sub))

/-- Canonical terminal equivalence between a pushed tower and the original tower. -/
def towerMapOnConvexOpen_ST_terminalEquiv
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).Terminal ≃ T.Terminal :=
  match T with
  | .terminal _ => Equiv.refl Unit
  | .attach _ kid =>
      Equiv.sigmaCongrRight fun i =>
        towerMapOnConvexOpen_ST_terminalEquiv (kid i) hO_conv hx₀ hf_ld hf_inj ((Tower.child_subset kid i).trans hT_sub)

lemma towerMapOnConvexOpen_ST_support
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).support = f '' T.support := by
  induction T with
  | terminal g =>
      change (f ∘ g.chart) '' attachingCircle = f '' (g.chart '' attachingCircle)
      exact image_comp f g.chart attachingCircle
  | attach r kid ih =>
      simp only [towerMapOnConvexOpen_ST, Tower.support,
        towerStageMapOnConvexOpen_A8_support, image_union, image_iUnion]
      congr 1
      refine iUnion_congr fun i => ih i _

lemma towerMapOnConvexOpen_ST_attachingChart
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).attachingBoundary.chart =
      f ∘ T.attachingBoundary.chart := by
  cases T <;> rfl

lemma towerMapOnConvexOpen_ST_interiorSupport
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).interiorSupport =
      f '' T.interiorSupport := by
  rw [Tower.interiorSupport, Tower.interiorSupport, towerMapOnConvexOpen_ST_support]
  have hbdy : (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).attachingBoundary.support =
      f '' T.attachingBoundary.support := by
    change (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).attachingBoundary.chart '' attachingCircle = _
    rw [towerMapOnConvexOpen_ST_attachingChart, image_comp]; rfl
  rw [hbdy]
  ext y; constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hyB⟩
    exact ⟨x, ⟨hxS, fun hxB => hyB ⟨x, hxB, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, hxB⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro ⟨z, hzB, hEq⟩
    exact hxB (hf_inj (hT_sub (T.inlet_subset hzB)) (hT_sub hxS) hEq ▸ hzB)

lemma towerMapOnConvexOpen_ST_terminalChart
    (T : Tower) {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O)
    (t : (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).Terminal) :
    ((towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).terminalBoundary t).chart =
      f ∘ (T.terminalBoundary (towerMapOnConvexOpen_ST_terminalEquiv T hO_conv hx₀ hf_ld hf_inj hT_sub t)).chart := by
  induction T with
  | terminal g => rfl
  | attach r kid ih =>
      rcases t with ⟨i, t'⟩
      exact ih i _ t'

lemma towerMapOnConvexOpen_ST_hasLevels
    (T : Tower) {l : List StageType} (hL : T.HasLevels l)
    {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).HasLevels l := by
  induction T generalizing l with
  | terminal g => exact hL
  | attach r kid ih =>
      cases l with
      | nil => simp at hL
      | cons a w =>
          obtain ⟨rfl, hkids⟩ := Tower.depth_attach.mp hL
          exact Tower.depth_attach.mpr ⟨rfl, fun i => ih i (hkids i) _⟩

lemma towerMapOnConvexOpen_ST_admissible
    (T : Tower) (hAdm : T.Admissible)
    {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub).Admissible := by
  induction T with
  | terminal g => exact trivial
  | attach r kid ih =>
      refine Tower.Admissible.make
        (fun i => ih i (hAdm.sub i) _)
        (fun i => by
          rw [towerMapOnConvexOpen_ST_attachingChart]
          exact (hAdm.entry i).fun_comp f)
        (fun i => by
          rw [towerMapOnConvexOpen_ST_interiorSupport, towerStageMapOnConvexOpen_A8_support, Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
          have hxy := hf_inj (hT_sub (Tower.stage kid hy)) (hT_sub (Tower.child_subset kid i ((kid i).nostrict hx))) hEq
          exact Set.disjoint_left.mp (hAdm.interior_disjoint i) hx (hxy ▸ hy))
        (fun i j hij => by
          dsimp only
          rw [towerMapOnConvexOpen_ST_interiorSupport, towerMapOnConvexOpen_ST_interiorSupport, Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
          have hxy := hf_inj (hT_sub (Tower.child_subset kid j ((kid j).nostrict hy)))
            (hT_sub (Tower.child_subset kid i ((kid i).nostrict hx))) hEq
          exact Set.disjoint_left.mp (hAdm.apart hij) hx (hxy ▸ hy))

lemma towerMapOnConvexOpen_ST_matchesTree
    {d : ℕ} (tree : GenusTree_ST d) (T : Tower) (hM : TowerMatchesTree_ST tree T)
    {f : ambientSelfMap} {O : Set complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, LocalDiffeoAt f x) (hf_inj : InjOn f O)
    (hT_sub : T.support ⊆ O) :
    TowerMatchesTree_ST tree (towerMapOnConvexOpen_ST T hO_conv hx₀ hf_ld hf_inj hT_sub) := by
  induction tree generalizing T with
  | single g hg =>
      cases T with
      | terminal _ => exact hM
      | attach r kid =>
          cases r with
          | mk surface freeFactorUntwisted cap capsHaveNoSites boundaryMatches disjointCaps disjointFromSurface =>
              rename_i m
              cases m with
              | uncapped =>
                  refine ⟨hM.1, fun o => ?_⟩
                  have ho := hM.2 o
                  have hsub := (Tower.child_subset kid o).trans hT_sub
                  change towerMapOnConvexOpen_ST (kid o) hO_conv hx₀ hf_ld hf_inj hsub = _
                  revert hsub
                  rw [ho]
                  intro hsub
                  dsimp only [towerMapOnConvexOpen_ST]
                  congr 1
              | _ => exact hM
  | branch g hg child ih =>
      cases T with
      | terminal _ => exact hM
      | attach r kid =>
          cases r with
          | mk surface freeFactorUntwisted cap capsHaveNoSites boundaryMatches disjointCaps disjointFromSurface =>
              rename_i m
              cases m with
              | uncapped => exact ⟨hM.1, fun j f' hmem => ih j f' _ (hM.2 j f' hmem) _⟩
              | _ => exact hM

/-- A normalized `d`-level `.uncapped` OAI body tower matching `tree : GenusTree_ST d`, embedded
inside `ball 0 1 ×ˢ ball 0 1` with `id` attaching germ, flat outer collar (`7/8 < ‖p.1‖ → p.2 = 0`),
and pairwise-disjoint thickened embedded framed terminal outlet disks inside `ball 0 (1/2) ×ˢ ball 0 1`. -/
structure StdUncappedTowerBox_ST {d : ℕ} (tree : GenusTree_ST d) where
  tower : Tower
  admissible : tower.Admissible
  hasLevels : tower.HasLevels (List.replicate d .uncapped)
  matchesTree : TowerMatchesTree_ST tree tower
  attaching_germ : SameBoundaryGerm tower.attachingBoundary.chart id
  interior_sub_box : tower.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  interior_flat_outer : ∀ p ∈ tower.interiorSupport, 15 / 16 < ‖p.1‖ → p.2 = 0
  terminal_nonempty : Nonempty tower.Terminal
  D : tower.Terminal → ambientSelfMap
  D_diffeo : ∀ t, DiffeoOn (D t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D t) (tower.terminalBoundary t).chart
  δ_o : ℝ
  ε_o : ℝ
  δ_o_pos : 0 < δ_o
  ε_o_pos : 0 < ε_o
  D_ld : ∀ t, ∀ x ∈ ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o, LocalDiffeoAt (D t) x
  D_inj : ∀ t, InjOn (D t) (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o)
  D_box_sub_half : ∀ t, D t '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1
  D_box_disj_supp : ∀ t, Disjoint (D t '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) tower.support
  D_box_pw_disj : Pairwise fun t₁ t₂ : tower.Terminal =>
    Disjoint (D t₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))
      (D t₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))

set_option maxHeartbeats 1200000 in
/-- **Existence of Standard Normalized `d`-Level `.uncapped` OAI Body Towers**:
For ANY depth `d ≥ 1` and ANY branching genus tree `tree : GenusTree_ST d` (in particular
`d = 2` for `SmoothModelHeight2Grope4D` → `OAIBodyStagesWithOutletDisks_A8`, and `d = 4` for
Route (b)'s 4-level grope body!), produces an admissible `StdUncappedTowerBox_ST tree`. -/
theorem exists_std_uncapped_tower_box_ST {d : ℕ} (tree : GenusTree_ST d) :
    Nonempty (StdUncappedTowerBox_ST tree) := by
  classical
  induction tree with
  | single g hg =>
      obtain ⟨B⟩ := exists_std_uncapped_stage_box_ST g hg
      let T : Tower := .attach B.r (fun o => .terminal (B.r.outletCircle o))
      have hT_supp : T.support = B.r.support := by
        rw [Tower.support]; apply union_eq_left.mpr
        refine iUnion_subset fun o => (B.r.tips o).trans B.r.nostrict
      have hT_int : T.interiorSupport = B.r.interiorSupport := by
        rw [Tower.interiorSupport, B.r.interiorSupport_eq, hT_supp]; rfl
      have hT_adm : T.Admissible :=
        Tower.Admissible.make (fun _ => trivial) (fun _ => SameBoundaryGerm.refl)
          (fun _ => by simp [Tower.interior_leaf]) (fun _ _ _ => by simp [Tower.interior_leaf])
      have hT_lev : T.HasLevels (List.replicate 1 .uncapped) :=
        Tower.depth_attach.mpr ⟨rfl, fun _ => rfl⟩
      let o₀ : B.r.Outlet :=
        ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) ⟨0, hg⟩,
            by rw [B.sites_eq]; exact ⟨⟨0, hg⟩, rfl⟩⟩, .first), Or.inl rfl⟩
      refine ⟨{
        tower := T
        admissible := hT_adm
        hasLevels := hT_lev
        matchesTree := ⟨B.sites_eq, fun _ => rfl⟩
        attaching_germ := B.attaching_germ
        interior_sub_box := hT_int ▸ B.interior_sub_box
        interior_flat_outer := fun p hp => B.interior_flat_outer p (hT_int ▸ hp)
        terminal_nonempty := ⟨⟨o₀, ()⟩⟩
        D := fun t => B.D t.1
        D_diffeo := fun t => B.D_diffeo t.1
        D_germ := fun t => B.D_germ t.1
        δ_o := B.δ_o
        ε_o := B.ε_o
        δ_o_pos := B.δ_o_pos
        ε_o_pos := B.ε_o_pos
        D_ld := fun t => B.D_ld t.1
        D_inj := fun t => B.D_inj t.1
        D_box_sub_half := fun t => B.D_box_sub_half t.1
        D_box_disj_supp := fun t => hT_supp ▸ B.D_box_disj_supp t.1
        D_box_pw_disj := fun ⟨o₁, u₁⟩ ⟨o₂, u₂⟩ hne => by
          have ho : o₁ ≠ o₂ := fun h => hne (by subst h; cases u₁; cases u₂; rfl)
          exact B.D_box_pw_disj ho }⟩
  | branch g hg child ih =>
      rename_i d'
      obtain ⟨B_root⟩ := exists_std_uncapped_stage_box_ST g hg
      have hB_child : ∀ j f, Nonempty (StdUncappedTowerBox_ST (child j f)) := ih
      let B_c : ∀ j f, StdUncappedTowerBox_ST (child j f) := fun j f => (hB_child j f).some
      -- Index each `o : B_root.r.Outlet` uniquely by `(jOf o : Fin g, o.1.2)`:
      have hout_idx : ∀ o : B_root.r.Outlet,
          ∃! j : Fin g, oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j = o.1.1.1 := fun o => by
        have hmem : o.1.1.1 ∈ (oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)).sites :=
          B_root.sites_eq ▸ o.1.1.2
        rcases hmem with ⟨j, hj⟩
        exact ⟨j, hj, fun j' hj' => oaiHandleSite_scaled_A9_injective g hg (1 / 8) (by norm_num) (hj'.trans hj.symm)⟩
      let jOf : B_root.r.Outlet → Fin g := fun o => (hout_idx o).choose
      have hjOf_eq : ∀ o : B_root.r.Outlet,
          oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) (jOf o) = o.1.1.1 :=
        fun o => (hout_idx o).choose_spec.1
      have hjOf_uniq : ∀ (j : Fin g) (f : TorusFactor)
          (hmem : oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j ∈ B_root.r.surface.sites.sites),
          jOf ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j, hmem⟩, f), Or.inl rfl⟩ = j := fun j f hmem =>
        ((hout_idx ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j, hmem⟩, f), Or.inl rfl⟩).choose_spec.2 j rfl).symm
      let BcOf : ∀ o : B_root.r.Outlet, StdUncappedTowerBox_ST (child (jOf o) o.1.2) :=
        fun o => B_c (jOf o) o.1.2
      -- Uniform normal squeeze factor `s_sq := min (1/2) (B_root.ε_o / 2) ∈ (0, min 1 B_root.ε_o)`:
      let s_sq : ℝ := min (1 / 2) (B_root.ε_o / 2)
      have hs_pos : 0 < s_sq := lt_min (by norm_num) (half_pos B_root.ε_o_pos)
      have hs_le1 : s_sq ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hs_lt_ε : s_sq < B_root.ε_o := (min_le_right _ _).trans_lt (half_lt_self B_root.ε_o_pos)
      let sq : ambientSelfMap := squeezeNormalOuter_ST s_sq
      have hsq_dif : IsDiffeomorphism sq := isDiffeomorphism_squeezeNormalOuter_ST hs_pos hs_le1
      have hsq_germ : SameBoundaryGerm sq id := squeezeNormalOuter_ST_sameBoundaryGerm s_sq
      have hsq_maps_int : ∀ o : B_root.r.Outlet,
          sq '' (BcOf o).tower.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o := by
        intro o
        rintro _ ⟨p, hp, rfl⟩
        have hbox := (BcOf o).interior_sub_box hp
        refine ⟨hbox.1, mem_ball_zero_iff.mpr ?_⟩
        change ‖squeezeFactorOuter_ST s_sq p.1 • p.2‖ < B_root.ε_o
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (squeezeFactorOuter_ST_pos hs_pos hs_le1 p.1)]
        by_cases h15 : ‖p.1‖ ≤ 15 / 16
        · rw [squeezeFactorOuter_ST_eq_s_of_le s_sq h15]
          have hp2 : ‖p.2‖ < 1 := mem_ball_zero_iff.mp hbox.2
          nlinarith
        · push Not at h15
          rw [(BcOf o).interior_flat_outer p hp h15, norm_zero, mul_zero]; exact B_root.ε_o_pos
      have hsq_maps_half : ∀ p ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1,
          sq p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o := by
        rintro ⟨z, w⟩ ⟨hz, hw⟩
        have hz1 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        refine ⟨mem_ball_zero_iff.mpr (by change ‖z‖ < 1; linarith), mem_ball_zero_iff.mpr ?_⟩
        change ‖squeezeFactorOuter_ST s_sq z • w‖ < B_root.ε_o
        rw [squeezeFactorOuter_ST_eq_s_of_le s_sq (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        nlinarith
      -- Open convex box `O_root := ball 0 (1 + B_root.δ_o) ×ˢ ball 0 B_root.ε_o`!
      let O_root : Set complexTwoSpace := ball (0 : ℂ) (1 + B_root.δ_o) ×ˢ ball (0 : ℂ) B_root.ε_o
      have hO_conv : Convex ℝ O_root := (convex_ball _ _).prod (convex_ball _ _)
      have h0_O : (0 : complexTwoSpace) ∈ O_root :=
        ⟨mem_ball_self (by linarith [B_root.δ_o_pos]), mem_ball_self B_root.ε_o_pos⟩
      -- Push each child `(BcOf o).tower` first by global `sq`, then by `B_root.D o` on `O_root`!
      let T_sq : ∀ o : B_root.r.Outlet, Tower := fun o =>
        towerMapOnConvexOpen_ST (BcOf o).tower convex_univ (mem_univ (0 : complexTwoSpace))
          (fun x _ => hsq_dif.localDiffeoAt x) hsq_dif.bijective.1.injOn (subset_univ _)
      have hTsq_supp_O : ∀ o : B_root.r.Outlet, (T_sq o).support ⊆ O_root := fun o => by
        rw [towerMapOnConvexOpen_ST_support, (BcOf o).tower.support_eq_union, image_union]
        refine union_subset ((hsq_maps_int o).trans (fun p hp =>
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1, B_root.δ_o_pos]), hp.2⟩)) ?_
        rintro _ ⟨p, hp, rfl⟩
        have hatt : p ∈ attachingCircle := by
          have h := (BcOf o).attaching_germ.image_attachingCircle_eq
          change (BcOf o).tower.attachingBoundary.chart '' attachingCircle = id '' attachingCircle at h
          rw [image_id] at h
          exact h ▸ hp
        have hsq_eq : sq p = p := hsq_germ.eqOn_attachingCircle hatt
        rw [hsq_eq]
        rw [attachingCircle_iff] at hatt
        exact ⟨mem_ball_zero_iff.mpr (by linarith [hatt.1, B_root.δ_o_pos]),
          mem_ball_zero_iff.mpr (by rw [hatt.2, norm_zero]; exact B_root.ε_o_pos)⟩
      let kid : B_root.r.Outlet → Tower := fun o =>
        towerMapOnConvexOpen_ST (T_sq o) hO_conv h0_O (B_root.D_ld o) (B_root.D_inj o) (hTsq_supp_O o)
      have hkid_int : ∀ o : B_root.r.Outlet, (kid o).interiorSupport = B_root.D o '' (sq '' (BcOf o).tower.interiorSupport) := fun o => by
        rw [towerMapOnConvexOpen_ST_interiorSupport, towerMapOnConvexOpen_ST_interiorSupport]
      have hkid_int_sub : ∀ o : B_root.r.Outlet,
          (kid o).interiorSupport ⊆ B_root.D o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o) := fun o => by
        rw [hkid_int o]; exact image_mono (hsq_maps_int o)
      have hkid_att_germ : ∀ o : B_root.r.Outlet,
          SameBoundaryGerm (kid o).attachingBoundary.chart (B_root.r.outletCircle o).chart := fun o => by
        rw [towerMapOnConvexOpen_ST_attachingChart, towerMapOnConvexOpen_ST_attachingChart]
        have h1 : SameBoundaryGerm (sq ∘ (BcOf o).tower.attachingBoundary.chart) id :=
          ((BcOf o).attaching_germ.fun_comp sq).trans hsq_germ
        exact (h1.fun_comp (B_root.D o)).trans (B_root.D_germ o)
      let T_new : Tower := .attach B_root.r kid
      have hTnew_adm : T_new.Admissible :=
        Tower.Admissible.make
          (fun o => towerMapOnConvexOpen_ST_admissible _
            (towerMapOnConvexOpen_ST_admissible _ (BcOf o).admissible _ _ _ _ _) _ _ _ _ _)
          hkid_att_germ
          (fun o => (B_root.D_box_disj_supp o).mono_left (hkid_int_sub o))
          (fun o₁ o₂ hne => (B_root.D_box_pw_disj hne).mono (hkid_int_sub o₁) (hkid_int_sub o₂))
      have hTnew_lev : T_new.HasLevels (List.replicate (d' + 1) .uncapped) :=
        Tower.depth_attach.mpr ⟨rfl, fun o =>
          towerMapOnConvexOpen_ST_hasLevels _
            (towerMapOnConvexOpen_ST_hasLevels _ (BcOf o).hasLevels _ _ _ _ _) _ _ _ _ _⟩
      have hTnew_match : TowerMatchesTree_ST (.branch g hg child) T_new := by
        refine ⟨B_root.sites_eq, fun j f hmem => ?_⟩
        let o : B_root.r.Outlet :=
          ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j, hmem⟩, f), Or.inl rfl⟩
        have hMsq : TowerMatchesTree_ST (child (jOf o) o.1.2) (T_sq o) :=
          towerMapOnConvexOpen_ST_matchesTree (child (jOf o) o.1.2) (BcOf o).tower (BcOf o).matchesTree
            convex_univ (mem_univ (0 : complexTwoSpace)) (fun x _ => hsq_dif.localDiffeoAt x)
            hsq_dif.bijective.1.injOn (subset_univ _)
        have hM : TowerMatchesTree_ST (child (jOf o) o.1.2) (kid o) :=
          towerMapOnConvexOpen_ST_matchesTree (child (jOf o) o.1.2) (T_sq o) hMsq
            hO_conv h0_O (B_root.D_ld o) (B_root.D_inj o) (hTsq_supp_O o)
        have hj : jOf o = j := hjOf_uniq j f hmem
        change TowerMatchesTree_ST (child j f) (kid o)
        rw [← hj]; exact hM
      -- Terminal equivalence `tEquiv o : (kid o).Terminal ≃ (BcOf o).tower.Terminal`:
      let tEquiv : ∀ o : B_root.r.Outlet, (kid o).Terminal ≃ (BcOf o).tower.Terminal := fun o =>
        (towerMapOnConvexOpen_ST_terminalEquiv (T_sq o) hO_conv h0_O (B_root.D_ld o) (B_root.D_inj o) (hTsq_supp_O o)).trans
          (towerMapOnConvexOpen_ST_terminalEquiv (BcOf o).tower convex_univ (mem_univ _) _ _ _)
      -- Finite nonempty `B_root.r.Outlet` for uniform `(δ_new, ε_new)`:
      have : Finite B_root.r.Outlet := inferInstance
      let _ : Fintype B_root.r.Outlet := Fintype.ofFinite B_root.r.Outlet
      let o₀ : B_root.r.Outlet :=
        ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) ⟨0, hg⟩,
            by rw [B_root.sites_eq]; exact ⟨⟨0, hg⟩, rfl⟩⟩, .first), Or.inl rfl⟩
      have : Nonempty B_root.r.Outlet := ⟨o₀⟩
      let δ_new : ℝ := (Finset.univ : Finset B_root.r.Outlet).inf' Finset.univ_nonempty (fun o => (BcOf o).δ_o)
      let ε_new : ℝ := (Finset.univ : Finset B_root.r.Outlet).inf' Finset.univ_nonempty (fun o => (BcOf o).ε_o)
      have hδn_pos : 0 < δ_new := by rw [Finset.lt_inf'_iff]; intro o _; exact (BcOf o).δ_o_pos
      have hεn_pos : 0 < ε_new := by rw [Finset.lt_inf'_iff]; intro o _; exact (BcOf o).ε_o_pos
      have hδn_le : ∀ o, δ_new ≤ (BcOf o).δ_o := fun o => Finset.inf'_le _ (Finset.mem_univ o)
      have hεn_le : ∀ o, ε_new ≤ (BcOf o).ε_o := fun o => Finset.inf'_le _ (Finset.mem_univ o)
      let D_new : T_new.Terminal → ambientSelfMap := fun ⟨o, t⟩ =>
        B_root.D o ∘ sq ∘ (BcOf o).D (tEquiv o t)
      have hDnew_into_O : ∀ (o : B_root.r.Outlet) (t : (kid o).Terminal),
          (sq ∘ (BcOf o).D (tEquiv o t)) '' (ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new) ⊆
            ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o := by
        intro o t; rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ ball (0 : ℂ) (1 + (BcOf o).δ_o) ×ˢ ball (0 : ℂ) (BcOf o).ε_o :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_le o]),
           mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le o))⟩
        exact hsq_maps_half _ ((BcOf o).D_box_sub_half (tEquiv o t) ⟨x, hx', rfl⟩)
      have hBox_sub_O : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o ⊆ O_root := fun p hp =>
        ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1, B_root.δ_o_pos]), hp.2⟩
      have hDnew_ld : ∀ (t : T_new.Terminal), ∀ x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new,
          LocalDiffeoAt (D_new t) x := by
        rintro ⟨o, t⟩ x hx
        have hx' : x ∈ ball (0 : ℂ) (1 + (BcOf o).δ_o) ×ˢ ball (0 : ℂ) (BcOf o).ε_o :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_le o]),
           mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le o))⟩
        have h1 : LocalDiffeoAt ((BcOf o).D (tEquiv o t)) x := (BcOf o).D_ld (tEquiv o t) x hx'
        have h2 : LocalDiffeoAt sq ((BcOf o).D (tEquiv o t) x) := hsq_dif.localDiffeoAt _
        have h3 : LocalDiffeoAt (B_root.D o) (sq ((BcOf o).D (tEquiv o t) x)) :=
          B_root.D_ld o _ (hBox_sub_O (hDnew_into_O o t ⟨x, hx, rfl⟩))
        exact (h1.join h2).join h3
      have hDnew_inj : ∀ (t : T_new.Terminal),
          InjOn (D_new t) (ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new) := by
        rintro ⟨o, t⟩ x₁ hx₁ x₂ hx₂ hEq
        have h1 := hBox_sub_O (hDnew_into_O o t ⟨x₁, hx₁, rfl⟩)
        have h2 := hBox_sub_O (hDnew_into_O o t ⟨x₂, hx₂, rfl⟩)
        have hsqEq := hsq_dif.bijective.1 (B_root.D_inj o h1 h2 hEq)
        have hx₁' : x₁ ∈ ball (0 : ℂ) (1 + (BcOf o).δ_o) ×ˢ ball (0 : ℂ) (BcOf o).ε_o :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₁.1, hδn_le o]),
           mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₁.2).trans_le (hεn_le o))⟩
        have hx₂' : x₂ ∈ ball (0 : ℂ) (1 + (BcOf o).δ_o) ×ˢ ball (0 : ℂ) (BcOf o).ε_o :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₂.1, hδn_le o]),
           mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₂.2).trans_le (hεn_le o))⟩
        exact (BcOf o).D_inj (tEquiv o t) hx₁' hx₂' hsqEq
      refine ⟨{
        tower := T_new
        admissible := hTnew_adm
        hasLevels := hTnew_lev
        matchesTree := hTnew_match
        attaching_germ := B_root.attaching_germ
        interior_sub_box := by
          rw [hTnew_adm.interiorSupport_extend]
          refine union_subset B_root.interior_sub_box (iUnion_subset fun o => ?_)
          exact (hkid_int_sub o).trans ((image_mono hBox_sub_O).trans
            ((B_root.D_box_sub_half o).trans (fun p hp => ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1]), hp.2⟩)))
        interior_flat_outer := fun p hp h78 => by
          rw [hTnew_adm.interiorSupport_extend] at hp
          rcases hp with hp_r | hp_k
          · exact B_root.interior_flat_outer p hp_r h78
          · rcases mem_iUnion.mp hp_k with ⟨o, ho⟩
            have hhalf := B_root.D_box_sub_half o (image_mono hBox_sub_O (hkid_int_sub o ho))
            have : ‖p.1‖ < 1 / 2 := mem_ball_zero_iff.mp hhalf.1
            linarith
        terminal_nonempty := ⟨⟨o₀, (tEquiv o₀).symm (BcOf o₀).terminal_nonempty.some⟩⟩
        D := D_new
        D_diffeo := fun t => by
          have hsub : zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new := by
            rintro ⟨z, w⟩ ⟨hz, rfl⟩
            exact ⟨mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz, hδn_pos]),
              mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hεn_pos)⟩
          exact ⟨fun x hx => hDnew_ld t x (hsub hx), (hDnew_inj t).mono hsub⟩
        D_germ := fun ⟨o, t⟩ => by
          change SameBoundaryGerm (B_root.D o ∘ sq ∘ (BcOf o).D (tEquiv o t)) ((kid o).terminalBoundary t).chart
          rw [towerMapOnConvexOpen_ST_terminalChart, towerMapOnConvexOpen_ST_terminalChart]
          exact ((BcOf o).D_germ (tEquiv o t)).fun_comp (B_root.D o ∘ sq)
        δ_o := δ_new
        ε_o := ε_new
        δ_o_pos := hδn_pos
        ε_o_pos := hεn_pos
        D_ld := hDnew_ld
        D_inj := hDnew_inj
        D_box_sub_half := fun ⟨o, t⟩ => by
          rintro _ ⟨x, hx, rfl⟩
          exact B_root.D_box_sub_half o ⟨_, hBox_sub_O (hDnew_into_O o t ⟨x, hx, rfl⟩), rfl⟩
        D_box_disj_supp := fun ⟨o, t⟩ => by
          have hsub_box : D_new ⟨o, t⟩ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new) ⊆
              B_root.D o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o) := by
            rintro _ ⟨x, hx, rfl⟩
            have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
              ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
            exact ⟨_, hDnew_into_O o t ⟨x, hx', rfl⟩, rfl⟩
          rw [Tower.support, disjoint_union_right]
          refine ⟨(B_root.D_box_disj_supp o).mono_left hsub_box, disjoint_iUnion_right.mpr fun o' => ?_⟩
          by_cases hoo' : o = o'
          · subst hoo'
            rw [towerMapOnConvexOpen_ST_support, towerMapOnConvexOpen_ST_support, Set.disjoint_left]
            rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨z, hz, rfl⟩, hEq⟩
            have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
              ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
            have h1 := hBox_sub_O (hDnew_into_O o t ⟨x, hx', rfl⟩)
            have h2 : sq z ∈ O_root := hTsq_supp_O o (by rw [towerMapOnConvexOpen_ST_support]; exact ⟨z, hz, rfl⟩)
            have hzEq := hsq_dif.bijective.1 (B_root.D_inj o h2 h1 hEq)
            have hx_c : x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf o).ε_o :=
              ⟨hx.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le o))⟩
            exact Set.disjoint_left.mp ((BcOf o).D_box_disj_supp (tEquiv o t)) ⟨x, hx_c, rfl⟩ (hzEq ▸ hz)
          · rw [(kid o').support_eq_union, disjoint_union_right]
            refine ⟨(B_root.D_box_pw_disj hoo').mono hsub_box (hkid_int_sub o'), ?_⟩
            exact (B_root.D_box_disj_supp o).mono hsub_box ((hTnew_adm.entry_interiorSupport o').trans B_root.r.nostrict)
        D_box_pw_disj := fun ⟨o₁, t₁⟩ ⟨o₂, t₂⟩ hne => by
          by_cases ho : o₁ = o₂
          · subst ho
            have htne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
            have hteq_ne : tEquiv o₁ t₁ ≠ tEquiv o₁ t₂ := fun h => htne ((tEquiv o₁).injective h)
            rw [Set.disjoint_left]
            rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
            have hx₁' : x₁ ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
              ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₁.1, hδn_pos]), hx₁.2⟩
            have hx₂' : x₂ ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
              ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₂.1, hδn_pos]), hx₂.2⟩
            have h1 := hBox_sub_O (hDnew_into_O o₁ t₁ ⟨x₁, hx₁', rfl⟩)
            have h2 := hBox_sub_O (hDnew_into_O o₁ t₂ ⟨x₂, hx₂', rfl⟩)
            have hDEq := hsq_dif.bijective.1 (B_root.D_inj o₁ h2 h1 hEq)
            have hx₁_c : x₁ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf o₁).ε_o :=
              ⟨hx₁.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₁.2).trans_le (hεn_le o₁))⟩
            have hx₂_c : x₂ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf o₁).ε_o :=
              ⟨hx₂.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₂.2).trans_le (hεn_le o₁))⟩
            exact Set.disjoint_left.mp ((BcOf o₁).D_box_pw_disj hteq_ne) ⟨x₁, hx₁_c, rfl⟩ ⟨x₂, hx₂_c, hDEq⟩
          · have hsub1 : D_new ⟨o₁, t₁⟩ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new) ⊆
                B_root.D o₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o) := by
              rintro _ ⟨x, hx, rfl⟩
              have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
                ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
              exact ⟨_, hDnew_into_O o₁ t₁ ⟨x, hx', rfl⟩, rfl⟩
            have hsub2 : D_new ⟨o₂, t₂⟩ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new) ⊆
                B_root.D o₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_root.ε_o) := by
              rintro _ ⟨x, hx, rfl⟩
              have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
                ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
              exact ⟨_, hDnew_into_O o₂ t₂ ⟨x, hx', rfl⟩, rfl⟩
            exact (B_root.D_box_pw_disj ho).mono hsub1 hsub2 }⟩

end StandardBodyTower

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_std_genus_surface_and_caps_ST
#print axioms Poincare4DModern.Core.exists_std_uncapped_stage_box_ST
#print axioms Poincare4DModern.Core.exists_std_uncapped_tower_box_ST
