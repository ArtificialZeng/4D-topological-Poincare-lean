import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-2a: OAI Untwisted Seam Chart & Parent Torus Sign (`OAI_SwarmP1BDirect_Step2_PushDownSeamChart4D`)

Constructs the 90°-rotated untwisted seam chart `F_seam` at `z_seam = Complex.I` for any pair of
embedded OAI `FramedSurface`s `(parent, child)` satisfying
`SameBoundaryGerm child.attachingBoundary.chart (parent.outgoingBoundary o).chart`:
1. `p1bStep2_seamChart_near_I`: builds `(W_s, p1bStep2_seamChartMap parent Φ_emb o, inv_s)` around
   `![1, 0, 0, 0]` with exact `parent.image` (`x² + y² = 1 ∧ w₁ = 0`) and `child.image`
   (`x² + y² ≤ 1 ∧ w = 0`) characterizations and exact slice agreement on `{w = 0}` with
   `p1bStep2_planeChartMap child Φ_emb`.
2. `p1bStep2_seamChart_parentParam_to_torus`: identifies `F_seam ![cos θ, sin θ, w, 0]` (`|θ| < π/8`,
   `0 < |w| < 1/16`) with `parent.sites.torusInclusion p (torusParam w_tor) ∈ parent.sites.regularInterior`
   and proves the constant-Jacobian sign relation with `p1bStep2_surfaceOrientedSign4D` on `parent`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section PushDownSeamChart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- 90°-rotated untwisted seam map `complexTwoSpace → complexTwoSpace` at outlet `o` of `parent`. -/
def p1bStep2_seamMapOAI (parent : FramedSurface) (o : parent.Outlet) (ξ : complexTwoSpace) :
    complexTwoSpace :=
  parent.chart
    (parent.sites.torusInclusion o.1.1 (o.2.outletCoordinates (Complex.I * ξ.1, ξ.2)).1,
      (o.2.outletCoordinates (Complex.I * ξ.1, ξ.2)).2)

/-- 4D coordinate map `Euc4 → M` of the 90°-rotated untwisted seam chart at outlet `o`. -/
def p1bStep2_seamChartMap (parent : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (o : parent.Outlet) (z : Euc4) : M :=
  Φ_emb (p1bStep2_seamMapOAI parent o (complexTwoToEuc4CLE_A8.symm z))

/-- The unit complex number `Complex.I : unitCircle`. -/
def p1bStep2_unitI : unitCircle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

/-- Helper: `radialDirection (Complex.I * toComplex (cos θ) (sin θ)) = circleParam (1/4 + θ/(2π))`. -/
lemma p1bStep2_radialDirection_I_cos_sin (θ : ℝ) :
    radialDirection (Complex.I * toComplex (Real.cos θ) (Real.sin θ)) =
      circleParam (1 / 4 + θ / (2 * π)) := by
  have hval : (circleParam (1 / 4 + θ / (2 * π))).val = Complex.I * toComplex (Real.cos θ) (Real.sin θ) := by
    rw [circleParam_val]
    have hang : 2 * π * (1 / 4 + θ / (2 * π)) = θ + π / 2 := by
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [hpi]; ring
    rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    apply Complex.ext <;> simp [toComplex, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [← hval, radialDirection_at]

/-- Helper: explicit `toComplex` coordinate extraction for `complexTwoToEuc4CLE_A8.symm z`. -/
lemma p1bStep2_c2e4_symm_coords (z : Euc4) :
    (complexTwoToEuc4CLE_A8.symm z).1 = toComplex (z 0) (z 1) ∧
    (complexTwoToEuc4CLE_A8.symm z).2 = toComplex (z 2) (z 3) := by
  have h1 : complexTwoToEuc4CLE_A8.symm z =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2) := by
    have := complexTwoToEuc4CLE_A8_symm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
  constructor
  · rw [h1]; apply Complex.ext <;> rfl
  · rw [h1]; apply Complex.ext <;> rfl

/-- Helper: every `HandleSites` has a uniform radius `< 1` strictly enclosing all `p.doubleDisk`. -/
lemma p1bStep2_sites_doubleDisk_lt_one (C : HandleSites) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ p ∈ C.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < ρ := by
  let K_s : Set ℂ := ⋃ p ∈ C.sites, p.doubleDisk
  have hKs_cpt : IsCompact K_s := C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize
  by_cases hne : K_s.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hKs_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨p₀, hp₀, hz₀p⟩ := mem_iUnion₂.mp hz₀
    have hlt1 : ‖z₀‖ < 1 := C.norm_lt_one_on_doubleDisk hp₀ hz₀p
    refine ⟨(‖z₀‖ + 1) / 2, by linarith [norm_nonneg z₀], by linarith, fun p hp z hz => ?_⟩
    have hle : ‖z‖ ≤ ‖z₀‖ := hmax (mem_iUnion₂.mpr ⟨p, hp, hz⟩)
    linarith only [hle, hlt1]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, by norm_num, by norm_num, fun p hp z hz =>
      (by have : z ∈ K_s := mem_iUnion₂.mpr ⟨p, hp, hz⟩; rw [hne] at this; exact this : False).elim⟩

set_option maxHeartbeats 1600000 in
/-- **Seam Chart at `z_seam = I` (`p1bStep2_seamChart_near_I`)**:
Builds an open 4D coordinate chart `(W_s, p1bStep2_seamChartMap parent Φ_emb o, inv_s)` containing
`closedBall ![1, 0, 0, 0] δ_s` with exact `parent.image` and `child.image` characterizations and exact
slice agreement with `p1bStep2_planeChartMap child Φ_emb` on `{w = 0}`. -/
lemma p1bStep2_seamChart_near_I
    (parent child : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb) (hChi_sub : child.image ⊆ W_amb)
    (o : parent.Outlet)
    (hGerm : SameBoundaryGerm child.attachingBoundary.chart (parent.outgoingBoundary o).chart) :
    let F_s := p1bStep2_seamChartMap parent Φ_emb o
    ∃ (W_s : Set Euc4) (inv_s : M → Euc4) (δ_s : ℝ),
      0 < δ_s ∧ δ_s < 1 / 4 ∧ IsOpen W_s ∧ IsOpen (F_s '' W_s) ∧
      closedBall (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) δ_s ⊆ W_s ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_s W_s ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_s (F_s '' W_s) ∧
      (∀ z ∈ W_s, inv_s (F_s z) = z) ∧
      (∀ y ∈ F_s '' W_s, F_s (inv_s y) = y) ∧
      F_s (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) =
        Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∧
      (∀ z ∈ W_s, F_s z ∈ Φ_emb '' parent.image ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0) ∧
      (∀ z ∈ W_s, F_s z ∈ Φ_emb '' child.image ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0) ∧
      (∀ z ∈ W_s, z 2 = 0 → z 3 = 0 →
        F_s z = p1bStep2_planeChartMap child Φ_emb (WithLp.toLp 2 ![-z 1, z 0, 0, 0])) := by
  intro F_s
  let p := o.1.1; have hp : p ∈ parent.sites.sites := o.1.2; let r := o.2
  let ψ := p1bStep2_seamMapOAI parent o
  let rotI : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    ContinuousLinearEquiv.ofBijective
      (ContinuousLinearMap.prodMap ((ContinuousLinearMap.mul ℝ ℂ) Complex.I) (ContinuousLinearMap.id ℝ ℂ))
      (LinearMap.ker_eq_bot.mpr fun a b h => by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (mul_left_cancel₀ Complex.I_ne_zero h1) h2)
      (LinearMap.range_eq_top.mpr fun y => ⟨(-Complex.I * y.1, y.2), Prod.ext (by
        change Complex.I * (-Complex.I * y.1) = y.1; ring_nf; simp) rfl⟩)
  have hrotI_10 : rotI (1, 0) = circleInPlane p1bStep2_unitI := Prod.ext (by simp [rotI, p1bStep2_unitI, circleInPlane]) rfl
  have hcoord_10 : r.outletCoordinates (rotI (1, 0)) = (r.coordinateCircle p1bStep2_unitI, 0) := by
    rw [hrotI_10]; exact r.outletCoordinates_coordinateCircle p1bStep2_unitI
  have hloc_ψ : LocalDiffeoAt ψ ((1 : ℂ), (0 : ℂ)) := by
    have h1 : LocalDiffeoAt (rotI : complexTwoSpace → complexTwoSpace) (1, 0) := LocalDiffeoAt.lin rotI _
    have h2 : LocalDiffeoAt r.outletCoordinates (rotI (1, 0)) := hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI
    have h3 : LocalDiffeoAt (Prod.map (parent.sites.torusInclusion p) id) (r.outletCoordinates (rotI (1, 0))) := by
      rw [hcoord_10]
      exact LocalDiffeoAt.prodMap ((parent.sites.diffeoOn_torusInclusion hp).localDiffeoAt _
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r p1bStep2_unitI))))
        (InverseGerms.identity _).localDiffeoAt
    have h4 : LocalDiffeoAt parent.chart
        (Prod.map (parent.sites.torusInclusion p) id (r.outletCoordinates (rotI (1, 0)))) := by
      rw [hcoord_10]
      exact parent.diffeoOn.localDiffeoAt _
        ⟨(parent.sites.axisCircles_subset_interior (parent.sites.generatingCircle_axisCircles hp r p1bStep2_unitI)).1, rfl⟩
    exact ((h1.join h2).join h3).join h4
  have hD_sing : DiffeoOn ψ {((1 : ℂ), (0 : ℂ))} :=
    ⟨fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hloc_ψ, injOn_singleton _ _⟩
  obtain ⟨U₀, hU₀_open, h10_U₀, hU₀_diffeo⟩ := hD_sing.extends_to_open isCompact_singleton
  have h10_mem : ((1 : ℂ), (0 : ℂ)) ∈ U₀ := h10_U₀ rfl
  obtain ⟨O_p, hOp_open, hZp_Op, hOp_diffeo, hOp_W⟩ := p1bStep2_framedSurface_openTubular parent hW_open hPar_sub
  obtain ⟨O_c, hOc_open, hZc_Oc, hOc_diffeo, _⟩ := p1bStep2_framedSurface_openTubular child hW_open hChi_sub
  let mapP : complexTwoSpace → parent.sites.ambientSurface × ℂ := fun ξ =>
    (parent.sites.torusInclusion p (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1,
      (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).2)
  have hmapP_10 : mapP (1, 0) = (parent.sites.generatingCircle p r p1bStep2_unitI, 0) := by
    change Prod.map (parent.sites.torusInclusion p) id (r.outletCoordinates (rotI (1, 0))) = _
    rw [hcoord_10]; rfl
  have hO_tor_open : IsOpen ((diskInTorus '' closedDisk 1)ᶜ : Set twoTorus) :=
    ((isCompact_closedDisk (1 : ℝ)).image continuous_diskInTorus).isClosed.isOpen_compl
  have hO_tor_sub_pt : ((diskInTorus '' closedDisk 1)ᶜ : Set twoTorus) ⊆ puncturedTorus := fun t ht => by
    rw [← puncturedTorus_square]
    obtain ⟨w, hw_sq, rfl⟩ : ∃ w ∈ square, torusParam w = t := by
      obtain ⟨s, hs, hcs⟩ := circleParam_Ico 0 t.1
      obtain ⟨u, hu, hcu⟩ := circleParam_Ico 0 t.2
      exact ⟨toComplex s u, ⟨⟨by simpa using hs.1, by simp only [toComplex_re]; linarith [hs.2]⟩,
        ⟨by simpa using hu.1, by simp only [toComplex_im]; linarith [hu.2]⟩⟩, Prod.ext hcs hcu⟩
    refine ⟨w, ⟨hw_sq, fun hopen => ht ?_⟩, rfl⟩
    obtain ⟨q, hq, hqw⟩ := hopen
    exact ⟨q, closedDisk_mem.mpr (mem_ball_zero_iff.mp hq).le, congrArg torusParam hqw⟩
  have hcoord_in_Otor : (r.outletCoordinates (Complex.I * 1, 0)).1 ∈ (diskInTorus '' closedDisk 1)ᶜ := by
    have h1 : (r.outletCoordinates (Complex.I * 1, 0)).1 = r.coordinateCircle p1bStep2_unitI := by
      change (r.outletCoordinates (rotI (1, 0))).1 = _; rw [hcoord_10]
    rw [h1]; rintro ⟨q, hq, hEq⟩
    have hav := diskInTorus_avoids_axes ((closedDisk_mem.mp hq).trans (by norm_num))
    rcases coordinateCircle_axes r p1bStep2_unitI with h | h
    · exact hav.1 ((congrArg Prod.fst hEq).trans h)
    · exact hav.2 ((congrArg Prod.snd hEq).trans h)
  have hmapP_cont_at : ContinuousAt mapP (1, 0) := by
    have h1 : LocalDiffeoAt (Prod.map (parent.sites.torusInclusion p) id ∘ r.outletCoordinates ∘ rotI) (1, 0) := by
      have ha : LocalDiffeoAt (rotI : complexTwoSpace → complexTwoSpace) (1, 0) := LocalDiffeoAt.lin rotI _
      have hb : LocalDiffeoAt r.outletCoordinates (rotI (1, 0)) := hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI
      have hc : LocalDiffeoAt (Prod.map (parent.sites.torusInclusion p) id) (r.outletCoordinates (rotI (1, 0))) := by
        rw [hcoord_10]
        exact LocalDiffeoAt.prodMap ((parent.sites.diffeoOn_torusInclusion hp).localDiffeoAt _
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r p1bStep2_unitI))))
          (InverseGerms.identity _).localDiffeoAt
      exact (ha.join hb).join hc
    exact h1.smoothAt.continuousAt
  have hcoord_cont_at : ContinuousAt (fun ξ : complexTwoSpace => (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1) (1, 0) :=
    continuous_fst.continuousAt.comp ((hrotI_10 ▸ r.localDiffeoAt_outletCoordinates p1bStep2_unitI).smoothAt.continuousAt.comp rotI.continuous.continuousAt)
  let a := parent.outletRotation o
  let invRot : complexTwoSpace → complexTwoSpace := fun ξ =>
    (Complex.I * ξ.1, (a (radialDirection (Complex.I * ξ.1))).val⁻¹ * ξ.2)
  have hinvRot_10 : invRot (1, 0) = circleInPlane p1bStep2_unitI := by
    simp [invRot, p1bStep2_unitI, circleInPlane]
  have hinvRot_right : ∀ ξ : complexTwoSpace, ξ.1 ≠ 0 → rotateNormal a (invRot ξ) = (Complex.I * ξ.1, ξ.2) := fun ξ _ => by
    unfold rotateNormal invRot; dsimp only; refine Prod.ext rfl ?_
    change (a (radialDirection (Complex.I * ξ.1))).val * ((a (radialDirection (Complex.I * ξ.1))).val⁻¹ * ξ.2) = ξ.2
    rw [← mul_assoc, mul_inv_cancel₀ (unitSphere.ne _), one_mul]
  have hinvRot_cont : ContinuousAt invRot (1, 0) := by
    have ha_cont : ContinuousAt (fun ξ : complexTwoSpace => (a (radialDirection (Complex.I * ξ.1))).val) (1, 0) := by
      have h1 : SmoothAt (fun ξ : complexTwoSpace => Complex.I * ξ.1) (1, 0) :=
        SmoothAt.of_contDiff (contDiff_const.mul contDiff_fst)
      have hrad : SmoothAt (fun ξ : complexTwoSpace => radialDirection (Complex.I * ξ.1)) (1, 0) :=
        h1.thenComp (SmoothAt.radialDirection_smoothAt (by simp : Complex.I * (1 : ℂ) ≠ 0))
      have ha_sm : SmoothAt (fun ξ : complexTwoSpace => (a (radialDirection (Complex.I * ξ.1))).val) (1, 0) :=
        (hrad.thenComp (parent.smoothTwists p hp r _)).thenComp (SmoothAt.sphere_inclusion _)
      exact ha_sm.continuousAt
    exact (continuous_const.mul continuous_fst).continuousAt.prodMk
      ((ha_cont.inv₀ (unitSphere.ne _)).mul continuous_snd.continuousAt)
  have hgerm_ev : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
      child.chart (child.sites.thickenedBase (invRot ξ)) = ψ ξ := by
    have h1 := hGerm.compactOpenNhds (circleInPlane_attachingCircle p1bStep2_unitI)
    have h2 : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
        child.attachingBoundary.chart (invRot ξ) = (parent.outgoingBoundary o).chart (invRot ξ) :=
      hinvRot_cont.eventually (hinvRot_10.symm ▸ h1)
    have hne : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)), ξ.1 ≠ 0 :=
      (isOpen_ne.preimage continuous_fst).mem_nhds one_ne_zero
    filter_upwards [h2, hne] with ξ hEq hξ0
    change child.chart (child.sites.thickenedBase (invRot ξ)) =
      parent.chart (parent.sites.outletChart p r a (invRot ξ)) at hEq
    rw [hEq]; dsimp only [ψ, p1bStep2_seamMapOAI, HandleSites.outletChart, Function.comp_apply]
    rw [hinvRot_right ξ hξ0]; rfl
  have htb_cont : ContinuousAt (fun ξ : complexTwoSpace => child.sites.thickenedBase (invRot ξ)) (1, 0) := by
    have h1 : ContinuousAt child.sites.thickenedBase (circleInPlane p1bStep2_unitI) :=
      (child.sites.diffeoOn_thickenedBase_attachingCircle.localDiffeoAt _
        (circleInPlane_attachingCircle p1bStep2_unitI)).smoothAt.continuousAt
    exact (hinvRot_10 ▸ h1).comp hinvRot_cont
  have htb_10 : child.sites.thickenedBase (invRot (1, 0)) ∈ O_c := by
    rw [hinvRot_10]
    exact hZc_Oc (child.sites.thickenedBase_mapsTo_zeroSection (circleInPlane_attachingCircle p1bStep2_unitI))
  have hsrc_open : IsOpen child.sites.planeChartSource := by
    have hc : IsCompact (⋃ q ∈ child.sites.sites, q.parametrize '' closedDisk (1 / 2)) :=
      child.sites.finite.isCompact_biUnion fun q _ => (isCompact_closedDisk _).image q.continuous_parametrize
    have hEq : child.sites.planeChartSource = (⋃ q ∈ child.sites.sites, q.parametrize '' closedDisk (1 / 2))ᶜ := by
      ext z; simp only [HandleSites.planeChartSource, child.sites.remainingPlane_iff, mem_compl_iff, mem_iUnion,
        exists_prop, not_exists, not_and]
      constructor
      · intro h q hq hm; exact h q hq (ScaledDisk.mem_image_iff.mp hm)
      · intro h q hq hm; exact h q hq (ScaledDisk.mem_image_iff.mpr hm)
    rw [hEq]; exact hc.isClosed.isOpen_compl
  have hI_src : Complex.I * (1 : ℂ) ∈ child.sites.planeChartSource := by
    rw [mul_one]
    exact child.sites.puncturedDisk_subset_chart (child.sites.unitCircle_subset_puncturedDisk (by simp [unitCircleSet]))
  have hall_ev : ∀ᶠ ξ in 𝓝 ((1 : ℂ), (0 : ℂ)),
      ξ ∈ U₀ ∧ ξ.1 ≠ 0 ∧ mapP ξ ∈ O_p ∧
      (r.outletCoordinates (Complex.I * ξ.1, ξ.2)).1 ∈ (diskInTorus '' closedDisk 1)ᶜ ∧
      child.chart (child.sites.thickenedBase (invRot ξ)) = ψ ξ ∧
      child.sites.thickenedBase (invRot ξ) ∈ O_c ∧
      Complex.I * ξ.1 ∈ child.sites.planeChartSource := by
    filter_upwards [hU₀_open.mem_nhds h10_mem,
      (isOpen_ne.preimage continuous_fst).mem_nhds one_ne_zero,
      hmapP_cont_at.preimage_mem_nhds (hOp_open.mem_nhds (hmapP_10.symm ▸ hZp_Op
        ⟨(parent.sites.axisCircles_subset_interior (parent.sites.generatingCircle_axisCircles hp r p1bStep2_unitI)).1, rfl⟩)),
      hcoord_cont_at.preimage_mem_nhds (hO_tor_open.mem_nhds hcoord_in_Otor),
      hgerm_ev, htb_cont.preimage_mem_nhds (hOc_open.mem_nhds htb_10),
      (hsrc_open.preimage (continuous_const.mul continuous_fst)).mem_nhds hI_src]
      with ξ h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨U_c, hUc_sub, hUc_open, h10_Uc⟩ := _root_.mem_nhds_iff.mp hall_ev
  have hUc_diffeo : DiffeoOn ψ U_c := hU₀_diffeo.mono fun ξ hξ => (hUc_sub hξ).1
  have hUc_W : ψ '' U_c ⊆ W_amb := by rintro _ ⟨ξ, hξ, rfl⟩; exact hOp_W (mem_image_of_mem _ (hUc_sub hξ).2.2.1)
  let e10 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he10_c : complexToEuc2CLE_A8.symm e10 = (1 : ℂ) := by apply Complex.ext <;> rfl
  obtain ⟨W_s0, inv_s, r_n, hrn_pos, hWs0_o, hFWs0_o, hFs_cd, hinvs_cd, hleft, hright, hWs0_Uc, hBox⟩ :=
    p1bStep2_openDiffeo_of_OAI_diffeoOn hW_open hΦ_cd hΦ_inj hΦ_reg hUc_open hUc_diffeo hUc_W
      (isCompact_singleton (x := e10)) (fun u hu => by rw [mem_singleton_iff.mp hu, he10_c]; exact h10_Uc)
  have h10_Ws0 : (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) ∈ W_s0 := by
    have h := hBox e10 rfl 0 (by simpa using hrn_pos)
    convert h using 1; ext i; fin_cases i <;> rfl
  obtain ⟨δ₀, hδ₀_pos, hBδ₀⟩ := Metric.isOpen_iff.mp hWs0_o _ h10_Ws0
  let δ_s : ℝ := min (δ₀ / 2) (1 / 8)
  have hδs_pos : 0 < δ_s := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδs_lt : δ_s < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcl_sub : closedBall (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) δ_s ⊆ W_s0 :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))).trans hBδ₀
  refine ⟨W_s0, inv_s, δ_s, hδs_pos, hδs_lt, hWs0_o, hFWs0_o, hcl_sub, hFs_cd, hinvs_cd, hleft, hright, ?_, ?_, ?_, ?_⟩
  · change Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]))) = _
    have hsymm : complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = ((1 : ℂ), 0) := by
      have h := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0])
      exact Prod.ext (h.1.trans (by apply Complex.ext <;> simp [toComplex]))
        (h.2.trans (by apply Complex.ext <;> simp [toComplex]))
    rw [hsymm]; change Φ_emb (parent.chart (mapP (1, 0))) = _; rw [hmapP_10]; rfl
  · intro z hz
    have hξ := hUc_sub (hWs0_Uc z hz)
    let ξ := complexTwoToEuc4CLE_A8.symm z
    have hc := p1bStep2_c2e4_symm_coords z
    have hnorm_u : ‖Complex.I * ξ.1‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, hc.1, Complex.sq_norm, Complex.normSq_apply]
      simp [toComplex]; ring
    have hW1 : ψ ξ ∈ W_amb := hUc_W ⟨ξ, hWs0_Uc z hz, rfl⟩
    change Φ_emb (ψ ξ) ∈ Φ_emb '' parent.image ↔ z 0 ^ 2 + z 1 ^ 2 = 1 ∧ z 3 = 0
    rw [hΦ_inj.mem_image_iff hPar_sub hW1, parent.image_eq]
    have hEq_mem : ψ ξ ∈ parent.chart '' parent.sites.zeroSection ↔ mapP ξ ∈ parent.sites.zeroSection :=
      hOp_diffeo.injOn.mem_image_iff hZp_Op hξ.2.2.1
    rw [hEq_mem]
    have hsurf : (mapP ξ).1 ∈ parent.sites.surface :=
      parent.sites.torus_mem_surface hp _ (hO_tor_sub_pt hξ.2.2.2.1)
    constructor
    · intro hm
      have h20 : (mapP ξ).2 = 0 := hm.2
      have hre : r.signedDistance (1 - ‖Complex.I * ξ.1‖) = 0 := congrArg Complex.re h20
      have him : ξ.2.im = 0 := congrArg Complex.im h20
      have h1u : ‖Complex.I * ξ.1‖ = 1 := by
        have hsd : 1 - ‖Complex.I * ξ.1‖ = 0 := r.injective_signedDistance (hre.trans r.signedDistance_zero.symm)
        linarith
      refine ⟨by rw [← hnorm_u, h1u]; ring, ?_⟩
      rw [hc.2] at him; exact him
    · rintro ⟨hsq, hz3⟩
      refine ⟨hsurf, ?_⟩
      have h1u : ‖Complex.I * ξ.1‖ = 1 := by
        have h1 : ‖Complex.I * ξ.1‖ ^ 2 = 1 := hnorm_u.trans hsq
        nlinarith [norm_nonneg (Complex.I * ξ.1)]
      apply Complex.ext
      · change r.signedDistance (1 - ‖Complex.I * ξ.1‖) = 0; rw [h1u, sub_self, r.signedDistance_zero]
      · change ξ.2.im = 0; rw [hc.2]; exact hz3
  · intro z hz
    have hξ := hUc_sub (hWs0_Uc z hz)
    let ξ := complexTwoToEuc4CLE_A8.symm z
    have hc := p1bStep2_c2e4_symm_coords z
    have hnorm_u : ‖Complex.I * ξ.1‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, hc.1, Complex.sq_norm, Complex.normSq_apply]
      simp [toComplex]; ring
    have hW1 : ψ ξ ∈ W_amb := hUc_W ⟨ξ, hWs0_Uc z hz, rfl⟩
    change Φ_emb (ψ ξ) ∈ Φ_emb '' child.image ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0
    rw [hΦ_inj.mem_image_iff hChi_sub hW1, ← hξ.2.2.2.2.1, child.image_eq,
      hOc_diffeo.injOn.mem_image_iff hZc_Oc hξ.2.2.2.2.2.1]
    have hsurf_iff : (child.sites.thickenedBase (invRot ξ)).1 ∈ child.sites.surface ↔ ‖Complex.I * ξ.1‖ ≤ 1 := by
      change child.sites.planeInclusion (Complex.I * ξ.1) ∈ child.sites.surface ↔ _
      rw [child.sites.planeInclusion_mem_surface_iff hξ.2.2.2.2.2.2, mem_closedUnitDisk_iff]
    have hsnd_iff : (child.sites.thickenedBase (invRot ξ)).2 = 0 ↔ ξ.2 = 0 := by
      change (a (radialDirection (Complex.I * ξ.1))).val⁻¹ * ξ.2 = 0 ↔ ξ.2 = 0
      exact mul_eq_zero_iff_left (inv_ne_zero (unitSphere.ne _))
    have hξ2_iff : ξ.2 = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
      rw [hc.2]; constructor
      · intro h0; exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
      · rintro ⟨h2, h3⟩; apply Complex.ext <;> [exact h2; exact h3]
    constructor
    · rintro ⟨hs, h0⟩
      have hle := hsurf_iff.mp hs
      refine ⟨by rw [← hnorm_u]; nlinarith [norm_nonneg (Complex.I * ξ.1)], hξ2_iff.mp (hsnd_iff.mp h0)⟩
    · rintro ⟨hsq, h2, h3⟩
      refine ⟨hsurf_iff.mpr (by nlinarith [hnorm_u, norm_nonneg (Complex.I * ξ.1)]),
        hsnd_iff.mpr (hξ2_iff.mpr ⟨h2, h3⟩)⟩
  · intro z hz hz2 hz3
    have hξ := hUc_sub (hWs0_Uc z hz)
    let ξ := complexTwoToEuc4CLE_A8.symm z
    have hc := p1bStep2_c2e4_symm_coords z
    have hξ2 : ξ.2 = 0 := by rw [hc.2]; apply Complex.ext <;> [exact hz2; exact hz3]
    have hinv_eq : invRot ξ = complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![-z 1, z 0, 0, 0]) := by
      have hc' := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![-z 1, z 0, 0, 0])
      apply Prod.ext
      · rw [hc'.1]; change Complex.I * ξ.1 = toComplex (-z 1) (z 0)
        rw [hc.1]; apply Complex.ext <;> simp [toComplex]
      · rw [hc'.2]; change (a (radialDirection (Complex.I * ξ.1))).val⁻¹ * ξ.2 = toComplex 0 0
        rw [hξ2, mul_zero]; apply Complex.ext <;> simp [toComplex]
    change Φ_emb (ψ ξ) = Φ_emb (child.chart (child.sites.thickenedBase _))
    rw [← hξ.2.2.2.2.1, hinv_eq]

/-- **Parent Torus Parameter & Sign Identity (`p1bStep2_seamChart_parentParam_to_torus`)**. -/
lemma p1bStep2_seamChart_parentParam_to_torus
    (orient : SmoothOrientation4D M)
    (parent : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb)
    (o : parent.Outlet)
    {α : Euc2 → M} {u₀ : Euc2} {θ w : ℝ}
    (hθ : |θ| < π / 8) (hw_ne : w ≠ 0) (hw_sm : |w| < 1 / 16)
    (hEq : α u₀ = p1bStep2_seamChartMap parent Φ_emb o (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, w, 0])) :
    let s : ℝ := 1 / 4 + θ / (2 * π)
    let t' : ℝ := if 0 < w then w else w + 1
    let w_tor : ℂ := match o.2 with | .first => toComplex s t' | .second => toComplex t' s
    let parentParam : Euc2 → M := fun u =>
      p1bStep2_seamChartMap parent Φ_emb o (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])
    w_tor ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) ∧
    parent.sites.torusInclusion o.1.1 (torusParam w_tor) ∈ parent.sites.regularInterior ∧
    Φ_emb (parent.parametrization (parent.sites.torusInclusion o.1.1 (torusParam w_tor))) =
      parentParam (WithLp.toLp 2 ![θ, w]) ∧
    p1bStep2_surfaceOrientedSign4D orient parent Φ_emb α u₀
        (parent.sites.torusInclusion o.1.1 (torusParam w_tor)) =
      (match o.2 with | .first => (-1 : ℤ) | .second => 1) *
        manifoldTransverseSign4D orient α parentParam u₀ (WithLp.toLp 2 ![θ, w]) := by
  intro s t' w_tor parentParam
  have hs_bds : s ∈ Ioo (3 / 16 : ℝ) (5 / 16) := by
    have h1 : |θ / (2 * π)| < 1 / 16 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_lt_iff₀ (by positivity)]
      linarith [hθ, Real.pi_pos]
    dsimp [s]; constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
  have ht'_bds : (0 < t' ∧ t' < 1) ∧ (3 / 8 < |t' - 1 / 2|) := by
    dsimp [t']; split_ifs with hpos
    · have hlt : w < 1 / 16 := (abs_lt.mp hw_sm).2
      refine ⟨⟨hpos, by linarith⟩, ?_⟩
      rw [abs_of_neg (by linarith)]; linarith
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw_ne
      have hgt : -(1 / 16 : ℝ) < w := (abs_lt.mp hw_sm).1
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_of_pos (by linarith)]; linarith
  have hwtor_open : w_tor ∈ openUnitSquare := by
    cases h2 : o.2 <;> simp only [w_tor, h2, openUnitSquare, mem_ofPred_eq, toComplex_re, toComplex_im, mem_Ioo]
    · exact ⟨⟨by linarith [hs_bds.1], by linarith [hs_bds.2]⟩, ht'_bds.1⟩
    · exact ⟨ht'_bds.1, ⟨by linarith [hs_bds.1], by linarith [hs_bds.2]⟩⟩
  have hwtor_not_punc : w_tor ∉ punctureDisk.parametrize '' closedDisk (1 / 2) := by
    rintro ⟨q, hq, hqEq⟩
    have hbd := punctureDisk_coordinate_bounds ((closedDisk_mem.mp hq).trans (by norm_num))
    rw [hqEq] at hbd
    cases h2 : o.2 <;> simp only [w_tor, h2, toComplex_re, toComplex_im, mem_Icc] at hbd
    · have : |t' - 1 / 2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hbd.2.1], by linarith [hbd.2.2]⟩
      linarith [ht'_bds.2]
    · have : |t' - 1 / 2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hbd.1.1], by linarith [hbd.1.2]⟩
      linarith [ht'_bds.2]
  have hwtor_not_open : w_tor ∉ punctureDisk.openDisk := fun hopen => by
    obtain ⟨q, hq, hqw⟩ := hopen
    have hbd := punctureDisk_coordinate_bounds ((mem_ball_zero_iff.mp hq).le.trans (by norm_num))
    rw [hqw] at hbd
    cases h2 : o.2 <;> simp only [w_tor, h2, toComplex_re, toComplex_im, mem_Icc] at hbd
    · have : |t' - 1 / 2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hbd.2.1], by linarith [hbd.2.2]⟩
      linarith [ht'_bds.2]
    · have : |t' - 1 / 2| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [hbd.1.1], by linarith [hbd.1.2]⟩
      linarith [ht'_bds.2]
  have htor_reg : parent.sites.torusInclusion o.1.1 (torusParam w_tor) ∈ parent.sites.regularInterior := by
    have hpt : torusParam w_tor ∈ puncturedTorus := by
      rw [← puncturedTorus_square]; exact ⟨w_tor, ⟨openUnitSquare_subset hwtor_open, hwtor_not_open⟩, rfl⟩
    have hax : torusParam w_tor ∉ axes := by
      have hav := torusParam_avoids_axes hwtor_open
      rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
    exact ⟨parent.sites.torusInclusion_mem_interior o.1.2 (puncturedTorus_subset_chart hpt),
      (parent.sites.torusInclusion_axisCircles o.1.2 (puncturedTorus_subset_chart hpt)).not.mpr hax⟩
  let shift_w : ℝ := if 0 < w then 0 else 1
  let τ : Euc2 → Euc2 := fun u => match o.2 with
    | .first => WithLp.toLp 2 ![1 / 4 + u 0 / (2 * π), u 1 + shift_w]
    | .second => WithLp.toLp 2 ![u 1 + shift_w, 1 / 4 + u 0 / (2 * π)]
  have hτ_at : τ (WithLp.toLp 2 ![θ, w]) = complexToEuc2CLE_A8 w_tor := by
    have hsw : w + shift_w = t' := by dsimp [shift_w, t']; split_ifs <;> ring
    cases h2 : o.2 <;> (ext i; fin_cases i <;> simp [τ, w_tor, h2, s, hsw, complexToEuc2CLE_A8, toComplex])
  have hpar_eq : ∀ u : Euc2, parentParam u =
      p1bStep2_torusChartMap parent Φ_emb o.1.1 (euc2ProdToEuc4 (τ u, 0)) := fun u => by
    dsimp only [parentParam, p1bStep2_seamChartMap, p1bStep2_seamMapOAI, p1bStep2_torusChartMap]
    have hc := p1bStep2_c2e4_symm_coords (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])
    have hnorm1 : ‖Complex.I * (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])).1‖ = 1 := by
      rw [hc.1, norm_mul, Complex.norm_I, one_mul]
      change ‖toComplex (Real.cos (u 0)) (Real.sin (u 0))‖ = 1
      have hsq : ‖toComplex (Real.cos (u 0)) (Real.sin (u 0))‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [toComplex_re, toComplex_im, ← sq]; exact Real.cos_sq_add_sin_sq (u 0)
      nlinarith [norm_nonneg (toComplex (Real.cos (u 0)) (Real.sin (u 0)))]
    have hsnd0 : (o.2.outletCoordinates (Complex.I * (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])).1,
        (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])).2)).2 = 0 := by
      dsimp only [TorusFactor.outletCoordinates]; rw [hnorm1, sub_self, o.2.signedDistance_zero, hc.2]
      apply Complex.ext <;> simp [toComplex]
    have hcirc_w : circleParam (u 1) = circleParam (u 1 + shift_w) := by
      dsimp [shift_w]; split_ifs
      · simp
      · rw [circleParam_add, circleParam_one, mul_one]
    have hfst : (o.2.outletCoordinates (Complex.I * (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])).1,
        (complexTwoToEuc4CLE_A8.symm (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0])).2)).1 =
        torusParam (complexToEuc2CLE_A8.symm (τ u)) := by
      dsimp only [TorusFactor.outletCoordinates]; rw [hc.1, hc.2]
      change o.2.permute (radialDirection (Complex.I * toComplex (Real.cos (u 0)) (Real.sin (u 0))), circleParam (u 1)) = _
      rw [p1bStep2_radialDirection_I_cos_sin (u 0), hcirc_w]
      have hre (a b : ℝ) : (complexToEuc2CLE_A8.symm (WithLp.toLp 2 ![a, b])).re = a := rfl
      have him (a b : ℝ) : (complexToEuc2CLE_A8.symm (WithLp.toLp 2 ![a, b])).im = b := rfl
      cases h2 : o.2
      · simp only [TorusFactor.permute, torusParam, τ, h2, hre, him, id_eq]
      · simp only [TorusFactor.permute, torusParam, τ, h2, hre, him, Prod.swap_prod_mk]
    rw [hsnd0, hfst, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero]
  have hval_eq : Φ_emb (parent.parametrization (parent.sites.torusInclusion o.1.1 (torusParam w_tor))) =
      parentParam (WithLp.toLp 2 ![θ, w]) := by
    rw [hpar_eq, hτ_at]; simp [p1bStep2_torusChartMap, FramedSurface.parametrization, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨⟨hwtor_open, hwtor_not_punc⟩, htor_reg, hval_eq, ?_⟩
  have hEq_tor : α u₀ = p1bStep2_torusChartMap parent Φ_emb o.1.1 (euc2ProdToEuc4 (complexToEuc2CLE_A8 w_tor, 0)) := by
    rw [hEq, ← hτ_at]; exact hpar_eq (WithLp.toLp 2 ![θ, w])
  rw [p1bStep2_surfaceOrientedSign4D_torus orient parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub α u₀ o.1.2
    ⟨hwtor_open, hwtor_not_punc⟩ hEq_tor]
  let F_tor : Euc2 → M := fun u => p1bStep2_torusChartMap parent Φ_emb o.1.1 (euc2ProdToEuc4 (u, 0))
  obtain ⟨W_t, _, r_t, hr_t, hWt_o, _, hFt_cd, _, _, _, _, _, hBox_t⟩ :=
    p1bStep2_framedSurface_torusChart parent hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub o.1.2
      (isCompact_singleton (x := complexToEuc2CLE_A8 w_tor))
      (fun u hu => by rw [mem_singleton_iff.mp hu, complexToEuc2CLE_A8.symm_apply_apply]; exact ⟨hwtor_open, hwtor_not_punc⟩)
  have hFtor_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_tor (complexToEuc2CLE_A8 w_tor) := by
    have h1 := hFt_cd.contMDiffAt (hWt_o.mem_nhds (hBox_t _ rfl 0 (by simpa using hr_t)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (complexToEuc2CLE_A8 w_tor) :=
      (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)).contMDiffAt
    exact ContMDiffAt.comp (g := p1bStep2_torusChartMap parent Φ_emb o.1.1)
      (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (complexToEuc2CLE_A8 w_tor) h1 h2
  have hFtor_diff : DifferentiableAt ℝ (chartAt Euc4 (F_tor (τ (WithLp.toLp 2 ![θ, w]))) ∘ F_tor)
      (τ (WithLp.toLp 2 ![θ, w])) := by
    rw [hτ_at]
    exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFtor_at)).differentiableAt (by simp)
  have hτ_fd : HasFDerivAt τ
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match o.2, i with
          | .first, ⟨0, _⟩ => (1 / (2 * π)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | .first, ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | .second, ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | .second, ⟨1, _⟩ => (1 / (2 * π)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      (WithLp.toLp 2 ![θ, w]) := by
    have h0 : HasFDerivAt (fun u : Euc2 => 1 / 4 + u 0 / (2 * π))
        ((1 / (2 * π)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (WithLp.toLp 2 ![θ, w]) := by
      have h := ((hasFDerivAt_const (1 / 4 : ℝ) (WithLp.toLp 2 ![θ, w])).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_smul (1 / (2 * π)))).congr_fderiv (zero_add _)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [div_eq_inv_mul, mul_comm])
    have h1 : HasFDerivAt (fun u : Euc2 => u 1 + shift_w)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2 ![θ, w]) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add_const shift_w
    cases h2 : o.2
    · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · simpa [τ, h2] using h0
      · simpa [τ, h2] using h1
    · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · simpa [τ, h2] using h1
      · simpa [τ, h2] using h0
  have hdet_τ : LinearMap.det (fderiv ℝ τ (WithLp.toLp 2 ![θ, w])).toLinearMap =
      match o.2 with | .first => 1 / (2 * π) | .second => -(1 / (2 * π)) := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two, hτ_fd.fderiv]
    have hE (L : Euc2 →ₗ[ℝ] Euc2) (i j : Fin 2) : LinearMap.toMatrix b2 b2 L i j = (L (b2 j)) i := by
      rw [LinearMap.toMatrix_apply]; simp [b2]
    cases h2 : o.2 <;> simp [hE, b2, EuclideanSpace.basisFun_apply]
  have hdet_ne : LinearMap.det (fderiv ℝ τ (WithLp.toLp 2 ![θ, w])).toLinearMap ≠ 0 := by
    rw [hdet_τ]; cases o.2
    · positivity
    · exact neg_ne_zero.mpr (by positivity)
  have hpar_comp : parentParam = F_tor ∘ τ := funext hpar_eq
  rw [← manifoldTransverseSign4D_swap orient hEq_tor,
    ← manifoldTransverseSign4D_swap orient (show α u₀ = parentParam (WithLp.toLp 2 ![θ, w]) from hEq),
    hpar_comp,
    manifoldTransverseSign4D_comp_diffeo_left orient hFtor_diff hτ_fd.differentiableAt hdet_ne,
    hτ_at, hdet_τ]
  cases o.2
  · have hpos : (0 : ℝ) < 1 / (2 * π) := by positivity
    split_ifs with h
    · dsimp only; change -manifoldTransverseSign4D orient F_tor α (complexToEuc2CLE_A8 w_tor) u₀ = _; ring
    · exact (h hpos).elim
  · have hneg : ¬ ((0 : ℝ) < -(1 / (2 * π))) :=
      not_lt.mpr (neg_nonpos.mpr (le_of_lt (by positivity : (0 : ℝ) < 1 / (2 * π))))
    split_ifs with h
    · exact (hneg h).elim
    · dsimp only; change -manifoldTransverseSign4D orient F_tor α (complexToEuc2CLE_A8 w_tor) u₀ = _; ring

end PushDownSeamChart

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_seamChart_near_I
#print axioms Poincare4DModern.Core.p1bStep2_seamChart_parentParam_to_torus
