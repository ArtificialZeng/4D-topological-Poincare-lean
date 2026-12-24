import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAIStageToSmoothModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4B3a: OAI `FramedDisk` → `SmoothCap4D` & Collar Helpers

Provides the clean cap-level bridge lemmas needed to lift OAI towers into `SmoothModelGrope4D`:
1. **`p1bStep3_collarTwistEuc4_on_attaching`**: exact boundary agreement matching the `basisA`/`basisB`
   outputs of `p1bStep3_oaiStage_to_smoothModelSurface`.
2. **`p1bStep3_exists_puncturedTorus_axis_width`**: uniform width around `axes ⊂ puncturedTorus`.
3. **`p1bStep3_polarCollarMap_outlet_props`**: sign separation (`re > 0` for `.first`, `re < 0` for
   `.second`) and normal bounds in the outer collar.
4. **`p1bStep3_oai_open_contains_surfaceSliceTube`**, **`p1bStep3_oai_compact_disj_surfaceTube`**,
   and **`p1bStep3_oai_surface_innerCore_compact`**: uniform normal-tube separation on `FramedSurface`.
5. **`p1bStep3_framedDisk_to_smoothCap`**: lifts any OAI `FramedDisk d U` (`SameBoundaryGerm d g.chart`)
   into a literal `SmoothCap4D b` with a fixed compact interior core `K_in ⊆ U` and exact outer-collar
   formula for `1 - η / 8 ≤ ‖p.1‖`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Boundary Matching, Outlet Sign Separation & Tube Separation -/

section OutletAndTubeHelpers

lemma p1bStep3_radialDirection_euc2ToComplex {u : Euc 2} (hu : u ∈ BoundaryS1) :
    radialDirection (euc2ToComplex_A9 u) = unitCircleEquivBoundaryS1_A9.symm ⟨u, hu⟩ := by
  apply Subtype.ext
  have hnorm : ‖euc2ToComplex_A9 u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hu
  have hsc := scale_radialDirection (euc2ToComplex_A9 u)
  rw [hnorm, one_smul] at hsc
  exact hsc

lemma p1bStep3_collarTwistEuc4_on_attaching {η lam : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (p : attachingRegion) :
    p1bStep3_collarTwistEuc4 η (p1bStep3_pinchBridgeLift lam) (handleToEuc4 p.1) =
      euc2ProdToEuc4
        ((unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam
            (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1,
         p.1.2.1) := by
  unfold p1bStep3_collarTwistEuc4 handleToEuc4
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm : ‖euc2ToComplex_A9 p.1.1.1‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp p.2
  rw [p1bStep3_collarTwist_eq_circle hη0 hη1 (p1bStep3_pinchBridgeCircle_circleParam lam)
      (by rw [hnorm]; linarith),
    hnorm, Complex.ofReal_one, one_mul, p1bStep3_radialDirection_euc2ToComplex p.2]
  rfl

/-- Near `axes ⊂ puncturedTorus`, every `f.permute (θ, circleParam s)` lies in `puncturedTorus`. -/
lemma p1bStep3_exists_puncturedTorus_axis_width :
    ∃ δ_pt : ℝ, 0 < δ_pt ∧
      ∀ (f : TorusFactor) (θ : unitCircle) (s : ℝ), |s| < δ_pt →
        f.permute (θ, circleParam s) ∈ puncturedTorus := by
  have hK_cpt : IsCompact (torusParam '' punctureDisk.closedDisk) :=
    ((isCompact_closedBall (0 : ℂ) 1).image punctureDisk.continuous_parametrize).image continuous_torusParam
  have hK_disj : Disjoint (torusParam '' punctureDisk.closedDisk) axes := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hax
    have hz_open : punctureDisk.parametrize x ∈ openUnitSquare :=
      punctureDisk_mem_openUnitSquare ((mem_closedBall_zero_iff.mp hx).trans one_le_two)
    rcases hax with h1 | h2
    · have heq : circleParam (punctureDisk.parametrize x).re = circleParam 0 := by
        simpa [torusParam, circleParam_zero] using h1
      have hre := (circleParam_eq_of_close (by
        rw [abs_lt]; constructor <;> linarith [hz_open.1.1, hz_open.1.2])).mp heq
      linarith [hz_open.1.1]
    · have heq : circleParam (punctureDisk.parametrize x).im = circleParam 0 := by
        simpa [torusParam, circleParam_zero] using h2
      have him := (circleParam_eq_of_close (by
        rw [abs_lt]; constructor <;> linarith [hz_open.2.1, hz_open.2.2])).mp heq
      linarith [hz_open.2.1]
  have hU_open : IsOpen (torusParam '' punctureDisk.closedDisk)ᶜ := hK_cpt.isClosed.isOpen_compl
  have hU_sub : (torusParam '' punctureDisk.closedDisk)ᶜ ⊆ puncturedTorus := by
    intro t ht ⟨z, hz, hEq⟩
    exact ht ⟨punctureDisk.parametrize z, ⟨z, ball_subset_closedBall hz, rfl⟩, hEq⟩
  have h_one (f : TorusFactor) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ : unitCircle) (s : ℝ), |s| < δ → f.permute (θ, circleParam s) ∈ puncturedTorus := by
    let g : unitCircle × ℝ → twoTorus := fun p => f.permute (p.1, circleParam p.2)
    have hg_cont : Continuous g := by
      have hp : Continuous (fun p : unitCircle × ℝ => (p.1, circleParam p.2)) :=
        continuous_fst.prodMk (continuous_circleParam.comp continuous_snd)
      cases f <;> [exact hp; exact continuous_swap.comp hp]
    have hK0 : IsCompact ((univ : Set unitCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
      isCompact_univ.prod isCompact_singleton
    have hK0_sub : (univ : Set unitCircle) ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ g ⁻¹' (torusParam '' punctureDisk.closedDisk)ᶜ := by
      rintro ⟨θ, s⟩ ⟨_, hs⟩
      have hs0 : s = 0 := hs; subst hs0
      change f.permute (θ, circleParam 0) ∉ torusParam '' punctureDisk.closedDisk
      exact Set.disjoint_right.mp hK_disj (by
        rw [circleParam_zero]; exact coordinateCircle_axes f θ)
    obtain ⟨δ, hδ0, hthick⟩ := hK0.exists_thickening_subset_open (hU_open.preimage hg_cont) hK0_sub
    refine ⟨δ, hδ0, fun θ s hs => ?_⟩
    have hmem : (θ, s) ∈ g ⁻¹' (torusParam '' punctureDisk.closedDisk)ᶜ :=
      hthick (Metric.mem_thickening_iff.mpr ⟨(θ, 0), ⟨trivial, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
        exact hs⟩)
    exact hU_sub hmem
  obtain ⟨δ1, hδ1, h1⟩ := h_one .first
  obtain ⟨δ2, hδ2, h2⟩ := h_one .second
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun f θ s hs => ?_⟩
  cases f
  · exact h1 θ s (lt_of_lt_of_le hs (min_le_left _ _))
  · exact h2 θ s (lt_of_lt_of_le hs (min_le_right _ _))

/-- Exact sign & normal-bound properties of `f.outletCoordinates (p1bStep3_polarCollarMap η ρ sgn (u, v))`
in the outer collar `1 - η / 8 ≤ ‖u‖ ≤ 1`. -/
lemma p1bStep3_polarCollarMap_outlet_props {η ρ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) (hρ_rad : ρ < (1 - η / 8) / 2)
    {u v : Euc 2} (hlo : 1 - η / 8 ≤ ‖u‖) (hle : ‖u‖ ≤ 1) (hv0 : |v 0| ≤ 3 / 2) (hv1 : |v 1| ≤ 3 / 2)
    (f : TorusFactor) :
    let w := p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v))
    (f = .first → 0 < (f.outletCoordinates w).2.re) ∧
    (f = .second → (f.outletCoordinates w).2.re < 0) ∧
    ‖(f.outletCoordinates w).2‖ ≤ (1 - ‖u‖) + 2 * ρ ∧
    |w.2.re| ≤ ρ / 4 := by
  intro w
  have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  have hw_eq : w =
      (((‖u‖ - ρ * Real.cos (v 1 / 8)) / ‖u‖) • euc2ToComplex_A9 u,
        ⟨(ρ / 8) * v 0, sgn * (ρ * Real.sin (v 1 / 8))⟩) := by
    dsimp only [w]
    rw [p1bStep3_polarCollarMap_eq_outer hgt]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
      p1bStep3_collarChi_one hη0 hlo, mul_one, sub_self, zero_mul, zero_add, one_mul]
  have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
    have hv2 : (v 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
    nlinarith
  have hcos_le : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
  have hpos_r : 0 < ‖u‖ - ρ * Real.cos (v 1 / 8) := by nlinarith
  have hu_pos : 0 < ‖u‖ := by linarith
  have hnorm_z1 : ‖w.1‖ = ‖u‖ - ρ * Real.cos (v 1 / 8) := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le hu_pos.le),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
  have h1m_pos : 0 < 1 - ‖w.1‖ := by rw [hnorm_z1]; nlinarith
  have hsq : ‖(f.outletCoordinates w).2‖ ^ 2 ≤ ((1 - ‖u‖) + 2 * ρ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
    have htrig := Real.cos_sq_add_sin_sq (v 1 / 8)
    have him : w.2.im = sgn * (ρ * Real.sin (v 1 / 8)) := by rw [hw_eq]
    have h1 : (1 - ‖w.1‖) ^ 2 + w.2.im ^ 2 =
        (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) + ρ ^ 2 := by
      rw [hnorm_z1, him]
      calc (1 - (‖u‖ - ρ * Real.cos (v 1 / 8))) ^ 2 + (sgn * (ρ * Real.sin (v 1 / 8))) ^ 2
          = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) +
              ρ ^ 2 * Real.cos (v 1 / 8) ^ 2 + sgn ^ 2 * (ρ ^ 2 * Real.sin (v 1 / 8) ^ 2) := by ring
        _ = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) +
              ρ ^ 2 * (Real.cos (v 1 / 8) ^ 2 + Real.sin (v 1 / 8) ^ 2) := by rw [hsq_sgn]; ring
        _ = (1 - ‖u‖) ^ 2 + 2 * (1 - ‖u‖) * (ρ * Real.cos (v 1 / 8)) + ρ ^ 2 := by rw [htrig, mul_one]
    have hρcos : ρ * Real.cos (v 1 / 8) ≤ ρ := mul_le_of_le_one_right hρ0.le hcos_le
    have hle_rhs : (1 - ‖w.1‖) ^ 2 + w.2.im ^ 2 ≤ ((1 - ‖u‖) + 2 * ρ) ^ 2 := by
      rw [h1]; nlinarith [hρcos, hle, hρ0]
    cases f <;> simp only [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex_re, toComplex_im,
      id_eq, neg_mul, mul_neg, neg_neg] <;> nlinarith [hle_rhs]
  refine ⟨fun hf => ?_, fun hf => ?_, ?_, ?_⟩
  · subst hf; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, h1m_pos]
  · subst hf; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance]; linarith
  · nlinarith [norm_nonneg (f.outletCoordinates w).2]
  · rw [hw_eq]; change |(ρ / 8) * v 0| ≤ ρ / 4
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]; nlinarith

/-- Any open set `O ⊆ complexTwoSpace` containing `r.chart '' (K_s ×ˢ {0})` (for compact
`K_s ⊆ r.sites.surface`) contains a uniform normal tube `r.chart '' (K_s ×ˢ closedBall 0 (2 * ρ_sep))`. -/
lemma p1bStep3_oai_open_contains_surfaceSliceTube (r : FramedSurface)
    {W O : Set complexTwoSpace} (hWo : IsOpen W) (hr_W : r.image ⊆ W)
    {K_s : Set r.sites.ambientSurface} (hK_cpt : IsCompact K_s) (hK_sub : K_s ⊆ r.sites.surface)
    (hOo : IsOpen O) (hKO : r.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O) :
    ∃ ρ_sep : ℝ, 0 < ρ_sep ∧
      r.chart '' (K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_sep)) ⊆ O := by
  obtain ⟨e_r, _, _, _, ρ_tube, hzero_src, _, he_eq, _, _, hρ_tube_pos, _, _⟩ :=
    p1bStep3_oai_stage_openTube r hWo hr_W
  have hO_open : IsOpen (e_r.source ∩ r.chart ⁻¹' O) :=
    (he_eq ▸ e_r.continuousOn).isOpen_inter_preimage e_r.open_source hOo
  have htube : ∀ s : K_s, ∃ (Vs : Set r.sites.ambientSurface) (δs : ℝ),
      IsOpen Vs ∧ s.1 ∈ Vs ∧ 0 < δs ∧ Vs ×ˢ ball (0 : ℂ) δs ⊆ e_r.source ∩ r.chart ⁻¹' O := by
    intro s
    have hmem : (s.1, (0 : ℂ)) ∈ e_r.source ∩ r.chart ⁻¹' O :=
      ⟨hzero_src ⟨hK_sub s.2, rfl⟩, hKO ⟨(s.1, 0), ⟨s.2, rfl⟩, rfl⟩⟩
    obtain ⟨Vs, Ws, hVso, hWso, hsVs, h0Ws, hprod⟩ := isOpen_prod_iff.mp hO_open s.1 (0 : ℂ) hmem
    obtain ⟨δs, hδs0, hball⟩ := Metric.isOpen_iff.mp hWso 0 h0Ws
    exact ⟨Vs, δs, hVso, hsVs, hδs0, (Set.prod_mono Subset.rfl hball).trans hprod⟩
  choose Vs δs hVso hsVs hδs0 hsub_s using htube
  obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover Vs hVso
    (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsVs ⟨s, hs⟩⟩)
  let Rset : Finset ℝ := insert ρ_tube (F.image δs)
  have hRne : Rset.Nonempty := Finset.insert_nonempty _ _
  let ρ_min : ℝ := Rset.min' hRne
  have hρ_min_pos : 0 < ρ_min := by
    dsimp only [ρ_min]; rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hρ_tube_pos
    · rcases Finset.mem_image.mp hx' with ⟨s, -, rfl⟩; exact hδs0 s
  refine ⟨ρ_min / 4, by positivity, ?_⟩
  rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
  have hs_cov : s ∈ ⋃ i ∈ F, Vs i := hF_cov hs
  rcases mem_iUnion₂.mp hs_cov with ⟨i, hiF, hsi⟩
  have hle : ρ_min ≤ δs i :=
    Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiF, rfl⟩))
  have hw_lt : w ∈ ball (0 : ℂ) (δs i) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖w‖ ≤ 2 * (ρ_min / 4) := mem_closedBall_zero_iff.mp hw
    linarith
  exact (hsub_s i ⟨hsi, hw_lt⟩).2

/-- Any compact set `K_in ⊆ complexTwoSpace` disjoint from `r.image` avoids a uniform normal tube
around `r.sites.surface`. -/
lemma p1bStep3_oai_compact_disj_surfaceTube (r : FramedSurface)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr_W : r.image ⊆ W)
    {K_in : Set complexTwoSpace} (hKc : IsCompact K_in) (hDisj : Disjoint K_in r.image) :
    ∃ ρ_sep : ℝ, 0 < ρ_sep ∧
      Disjoint K_in (r.chart '' (r.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep))) := by
  obtain ⟨ρ_sep, hρ0, hsub⟩ := p1bStep3_oai_open_contains_surfaceSliceTube r hWo hr_W
    r.sites.isCompact_surface Subset.rfl hKc.isClosed.isOpen_compl
    (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact Set.disjoint_right.mp hDisj ⟨s, hs, rfl⟩)
  exact ⟨ρ_sep, hρ0, Set.disjoint_right.mpr fun x hx => hsub hx⟩

/-- Compact inner slice of a `FramedSurface` away from the attaching boundary collar `{‖z‖ > 1 - η / 8}`. -/
lemma p1bStep3_oai_surface_innerCore_compact (r : FramedSurface)
    {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η) :
    let K_s : Set r.sites.ambientSurface :=
      r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus
    IsCompact K_s ∧ K_s ⊆ r.sites.surface ∧
      Disjoint (r.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ))) r.attachingBoundary.support := by
  intro K_s
  let C := r.sites
  have hpd_cpt : IsCompact (C.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) := by
    have hcl : IsClosed C.puncturedDisk := by
      have hopen : IsOpen (⋃ p ∈ C.sites, p.openDisk) := isOpen_biUnion fun p _ => p.openDisk_open
      exact isClosed_closedBall.sdiff hopen
    exact (isCompact_closedBall (0 : ℂ) (1 - η / 8)).inter_left hcl
  have hK_cpt : IsCompact K_s :=
    (hpd_cpt.image_of_continuousOn
        (C.diffeoOn_planeInclusion.cont.mono (inter_subset_left.trans C.puncturedDisk_subset_chart))).union
      (C.finite.isCompact_biUnion fun p hp =>
        isCompact_puncturedTorus.image_of_continuousOn
          ((C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart))
  have hK_sub : K_s ⊆ C.surface :=
    union_subset
      (by rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact C.plane_mem_surface hz)
      (iUnion₂_subset fun p hp => by rintro _ ⟨t, ht, rfl⟩; exact C.torus_mem_surface hp t ht)
  have hK_disj : Disjoint (r.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ))) r.attachingBoundary.support := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩ ⟨⟨z1, z2⟩, hz, hEq⟩
    have hw0 : w = 0 := hw; subst hw0
    obtain ⟨hz1, hz2⟩ := attachingCircle_iff.mp hz
    have hz1_u : z1 ∈ unitCircleSet := mem_unitCircleSet.mpr hz1
    have hEq' : r.chart (C.planeInclusion z1, (0 : ℂ)) = r.chart (s, (0 : ℂ)) := by
      rw [r.attachingBoundary_eq] at hEq
      have hz2' : z2 = 0 := hz2; subst hz2'
      exact hEq
    have hmem1 : (C.planeInclusion z1, (0 : ℂ)) ∈ C.zeroSection :=
      ⟨C.plane_mem_surface (C.unitCircle_subset_puncturedDisk hz1_u), rfl⟩
    have hmem2 : (s, (0 : ℂ)) ∈ C.zeroSection := ⟨hK_sub hs, rfl⟩
    have hs_eq : C.planeInclusion z1 = s :=
      congrArg Prod.fst (r.diffeoOn.injOn hmem1 hmem2 hEq')
    rcases hs with ⟨u, ⟨hu_pd, hu_le⟩, hu_eq⟩ | htor
    · have hu_z : u = z1 := C.diffeoOn_planeInclusion.injOn
        (C.puncturedDisk_subset_chart hu_pd) (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz1_u))
        (hu_eq.trans hs_eq.symm)
      have h1 : ‖u‖ ≤ 1 - η / 8 := mem_closedBall_zero_iff.mp hu_le
      rw [hu_z, hz1] at h1; linarith
    · rcases mem_iUnion₂.mp htor with ⟨p, hp, t, ht, ht_eq⟩
      obtain ⟨x, hx_u, hx_eq, _⟩ := C.exists_circle_coordinates hp
        (C.unitCircle_subset_puncturedDisk hz1_u).2 ht (hs_eq.trans ht_eq.symm)
      have hnorm : ‖z1‖ < 1 - η := by
        rw [hx_eq, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • x‖ ≤ ‖p.center‖ + ‖p.radius • x‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites p hp, p.radius_pos]
      linarith
  exact ⟨hK_cpt, hK_sub, hK_disj⟩

end OutletAndTubeHelpers

/-! ## Section 2 — OAI `FramedDisk` → `SmoothCap4D` Bridge (`p1bStep3_framedDisk_to_smoothCap`) -/

section FramedDiskToSmoothCap

lemma p1bStep3_polarCollarMap_ext_bounds {η ρ sgn ε_g : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1)
    (hε0 : 0 < ε_g) (hε_lt : ε_g < η / 16) (hρ_lt : ρ < ε_g / 4)
    {u v : Euc 2} (hu : ‖u‖ < 1 + ε_g / 4) (hv : ‖v‖ < 5 / 4) :
    let w := p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v))
    ‖w.2‖ < 3 * ρ ∧
    (‖u‖ < 1 - ε_g / 2 → ‖w.1‖ < 1 - ε_g / 2) ∧
    (1 - ε_g / 2 ≤ ‖u‖ → |‖w.1‖ - 1| < 2 * ε_g ∧ ‖w.2‖ < 2 * ε_g) := by
  intro w
  have hv0 : |v 0| < 5 / 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0) hv
  have hv1 : |v 1| < 5 / 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1) hv
  have hcos_ge : 7 / 8 ≤ Real.cos (v 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
    have hv2 : (v 1) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
    nlinarith
  have hcos_le : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
  have hsin_le : |Real.sin (v 1 / 8)| ≤ 1 := Real.abs_sin_le_one _
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  have hw2_lt : ‖w.2‖ < 3 * ρ := by
    by_cases hle : ‖u‖ ≤ 1 - η / 2
    · have hw_eq : w = (euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩) := by
        dsimp only [w]
        rw [p1bStep3_polarCollarMap_eq_inner (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hw_eq]
      have hsq : ‖(⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ)‖ ^ 2 < (3 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have ha2 : (v 0) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [← sq_abs (v 0)]; nlinarith [abs_nonneg (v 0)]
        have hb2 : (v 1) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [← sq_abs (v 1)]; nlinarith [abs_nonneg (v 1)]
        calc (ρ / 8 * v 0) * (ρ / 8 * v 0) + (sgn * (ρ / 8 * v 1)) * (sgn * (ρ / 8 * v 1))
            = (ρ / 8) ^ 2 * (v 0) ^ 2 + sgn ^ 2 * ((ρ / 8) ^ 2 * (v 1) ^ 2) := by ring
          _ ≤ (ρ / 8) ^ 2 * (5 / 4) ^ 2 + 1 * ((ρ / 8) ^ 2 * (5 / 4) ^ 2) := by
              rw [hsq_sgn]; nlinarith [sq_nonneg (ρ / 8)]
          _ < (3 * ρ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩ : ℂ)]
    · push Not at hle
      have hw_eq : w = let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
          ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
        dsimp only [w]
        rw [p1bStep3_polarCollarMap_eq_outer (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hw_eq]; dsimp only [p1bStep3_radNorm2D]
      have hch := p1bStep3_collarChi_mem_Icc η ‖u‖
      have him_abs : |sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))| ≤ (5 / 4 : ℝ) * ρ := by
        rw [abs_mul, hsgn, one_mul]
        have htri := abs_add_le ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1)
          (p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))
        have ha : |(1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1| ≤ (1 - p1bStep3_collarChi η ‖u‖) * ((5 / 4) * ρ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hch.2]), abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]
          have h1 : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * |v 1| ≤ (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * (5 / 4) :=
            mul_le_mul_of_nonneg_left hv1.le (by nlinarith [hch.2, hρ0])
          nlinarith [hch.2, hρ0, h1]
        have hb : |p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)| ≤ p1bStep3_collarChi η ‖u‖ * ((5 / 4) * ρ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hch.1, abs_of_pos hρ0]
          have h1 : p1bStep3_collarChi η ‖u‖ * ρ * |Real.sin (v 1 / 8)| ≤ p1bStep3_collarChi η ‖u‖ * ρ * 1 :=
            mul_le_mul_of_nonneg_left hsin_le (mul_nonneg hch.1 hρ0.le)
          nlinarith [hch.1, hρ0, h1]
        linarith
      have hre_abs : |(ρ / 8) * v 0| ≤ ρ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]; nlinarith [hv0]
      have hsq : ‖(⟨(ρ / 8) * v 0, sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))⟩ : ℂ)‖ ^ 2 < (3 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have ha2 : ((ρ / 8) * v 0) ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((ρ / 8) * v 0)]
        have hb2 : (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
            p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))) ^ 2 ≤ ((5 / 4 : ℝ) * ρ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
            p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)))]
        nlinarith [sq ((ρ / 8) * v 0), sq (sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
          p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)))]
      nlinarith [norm_nonneg (⟨(ρ / 8) * v 0, sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
        p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8))⟩ : ℂ)]
  refine ⟨hw2_lt, fun hlt => ?_, fun hge => ?_⟩
  · by_cases hle : ‖u‖ ≤ 1 - η / 2
    · have hw_eq : w.1 = euc2ToComplex_A9 u := by
        dsimp only [w]
        rw [p1bStep3_polarCollarMap_eq_inner (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hw_eq, LinearIsometryEquiv.norm_map]; exact hlt
    · push Not at hle
      have hch := p1bStep3_collarChi_mem_Icc η ‖u‖
      have hrn_pos : 0 < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by
        have h1 : p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos_le]
        nlinarith
      have hnonneg : 0 ≤ ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) :=
        mul_nonneg (mul_nonneg hρ0.le hch.1) (by linarith)
      have hw1 : ‖w.1‖ = ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by
        dsimp only [w]
        rw [p1bStep3_polarCollarMap_eq_outer (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn_pos.le (by linarith)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
      linarith
  · have hgt : 1 - η / 2 < ‖u‖ := by linarith only [hge, hε_lt, hη0]
    have hge8 : 1 - η / 8 ≤ ‖u‖ := by linarith only [hge, hε_lt, hη0]
    have hu_pos : 0 < ‖u‖ := by linarith only [hgt, hη1]
    have hρc1 : ρ * Real.cos (v 1 / 8) ≤ ρ := mul_le_of_le_one_right hρ0.le hcos_le
    have hρc0 : 0 ≤ ρ * Real.cos (v 1 / 8) := mul_nonneg hρ0.le (by linarith only [hcos_ge])
    have hrn_pos : 0 < ‖u‖ - ρ * Real.cos (v 1 / 8) := by linarith only [hρc1, hρ_rad, hgt, hη1]
    have hgt_euc : 1 - η / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hgt
    have hw1 : ‖w.1‖ = ‖u‖ - ρ * Real.cos (v 1 / 8) := by
      dsimp only [w]
      rw [p1bStep3_polarCollarMap_eq_outer hgt_euc]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
        p1bStep3_collarChi_one hη0 hge8, mul_one]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
    refine ⟨?_, by linarith only [hw2_lt, hρ_lt, hε0]⟩
    rw [hw1, abs_lt]
    exact ⟨by linarith only [hge, hρc1, hρ_lt, hε0], by linarith only [hu, hρc0, hε0]⟩

set_option maxHeartbeats 1200000 in
/-- **OAI `FramedDisk` → `SmoothCap4D` Bridge**:
Lifts any OAI `FramedDisk d U` (`SameBoundaryGerm d g.chart`, `Disjoint U g.support`) embedded via
smooth injective regular `Φ : W → M` into a literal `SmoothCap4D b`, with a fixed compact interior
core `K_in ⊆ U` and exact outer-collar characterization on `1 - η / 8 ≤ ‖p.1‖ < 1`. -/
theorem p1bStep3_framedDisk_to_smoothCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (g : FramedCircle) (d : ambientSelfMap) {U W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUo : IsOpen U) (hUW : U ⊆ W) (hgW : g.support ⊆ W) (hUg : Disjoint U g.support)
    (hd : FramedDisk d U) (hgerm : SameBoundaryGerm d g.chart)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (K_in : Set complexTwoSpace) (ρ_max : ℝ),
      IsCompact K_in ∧ K_in ⊆ U ∧ 0 < ρ_max ∧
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
            b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Set.range C.disc.framing ⊆ Φ '' W ∧
            ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
              C.disc.framing p ∈ Φ '' K_in ∨
              (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                C.disc.framing p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  obtain ⟨e_g, hg_src, hg_dif, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_germ, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V_germ', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
  have hVg'_agree : ∀ w ∈ V_germ', d w = g.chart w := fun w hw => hVg_eq w (hVg'_mem hw)
  let V₀ : Set complexTwoSpace := V_germ' ∩ (e_g.source ∩ g.chart ⁻¹' W)
  have hV₀_open : IsOpen V₀ :=
    hVg'_open.inter ((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo)
  have hV₀_sub : attachingCircle ⊆ V₀ := fun w hw => ⟨hVg'_sub hw, hg_src hw, hgW ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV₀_open hV₀_sub
  let ε_g : ℝ := min (ε₀ / 4) (η / 32)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hεg_lt : ε_g < η / 16 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hball_V₀ : ∀ w : complexTwoSpace, |‖w.1‖ - 1| < 2 * ε_g → ‖w.2‖ < 2 * ε_g → w ∈ V₀ := by
    intro w h1 h2
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit (radialDirection w.1)
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    have hlt0 : 2 * ε_g < ε₀ := by have : ε_g ≤ ε₀ / 4 := min_le_left _ _; linarith
    exact max_lt (h1.trans hlt0) (h2.trans hlt0)
  obtain ⟨ρ_in, hρin_pos, hρin_good⟩ :=
    p1bStep3_framedDisk_uniformTube hUo hd (r_in := 1 - ε_g / 2) (by linarith)
  let K_in : Set complexTwoSpace := d '' (closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2))
  have hKin_cont : ContinuousOn d (closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2)) :=
    fun z hz => (hρin_good z ⟨hz.1, mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz.2).trans (by linarith))⟩).1.smoothAt.continuousAt.continuousWithinAt
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall (0 : ℂ) (1 - ε_g / 2)).prod (isCompact_closedBall (0 : ℂ) (ρ_in / 2))).image_of_continuousOn
      hKin_cont
  have hKin_sub : K_in ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρin_good z ⟨hz.1, mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz.2).trans (by linarith))⟩).2
  have hO₂_open : IsOpen (e_g.source ∩ g.chart ⁻¹' K_inᶜ) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hKin_cpt.isClosed.isOpen_compl
  have hO₂_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' K_inᶜ := fun w hw =>
    ⟨hg_src hw, Set.disjoint_right.mp (hUg.mono_left hKin_sub) ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO₂_open hO₂_sub
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min (ε_g / 4) (min (ρ_in / 6) (ε₁ / 4)))
  have hρ_max_pos : 0 < ρ_max := by
    dsimp only [ρ_max]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρ_max_pos,
    fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt (min_le_left _ _))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρε : ρ_base < ε_g / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρin6 : ρ_base < ρ_in / 6 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρε1 : ρ_base < ε₁ / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by linarith
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let F : Euc4 → M := fun z => Φ (d (baseCoord z))
  let U_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε_g / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUdom_open : IsOpen U_dom :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
  have hHandle_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.1.2]
    · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hbc_reg : ∀ z ∈ U_dom, ContDiffAt ℝ ∞ baseCoord z ∧ Function.Bijective (fderiv ℝ baseCoord z) := by
    intro z hz
    have hv1 : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by
      rw [hTW_snd]
      have hle : |(euc4ToEuc2Prod z).2 1| ≤ ‖(euc4ToEuc2Prod z).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
      linarith [hz.2]
    have hcd1 : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ_base sgn) (TW z) :=
      (hpol_cd _ hv1).contDiffAt (hU_pol_open.mem_nhds hv1)
    have hcd : ContDiffAt ℝ ∞ baseCoord z := hcd1.comp z hTW_cd.contDiffAt
    have hbij : Function.Bijective (fderiv ℝ baseCoord z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z (hcd1.differentiableAt (by simp)) (hTW_cd.differentiable (by simp) z)]
      exact (hpol_bij _ hv1).comp (hTW_bij z)
    exact ⟨hcd, hbij⟩
  have hF_reg : ∀ z ∈ U_dom,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) ∧
      d (baseCoord z) ∈ W := by
    intro z hz
    have hbd := p1bStep3_polarCollarMap_ext_bounds hη0 hη1 hρ0 hsgn hεg_pos hεg_lt hρε
      (u := (euc4ToEuc2Prod (TW z)).1) (v := (euc4ToEuc2Prod (TW z)).2)
      (by rw [hTW_norm]; exact hz.1) (by rw [hTW_snd]; exact hz.2)
    have hbc_eq : baseCoord z = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW z)).1, (euc4ToEuc2Prod (TW z)).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hld_and_W : LocalDiffeoAt d (baseCoord z) ∧ d (baseCoord z) ∈ W := by
      by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - ε_g / 2
      · have h1 : ‖(baseCoord z).1‖ < 1 - ε_g / 2 := by
          rw [hbc_eq]; exact hbd.2.1 (by rw [hTW_norm]; exact hlt)
        have h2 : ‖(baseCoord z).2‖ < 3 * ρ_base := by rw [hbc_eq]; exact hbd.1
        have hmem := hρin_good (baseCoord z)
          ⟨mem_closedBall_zero_iff.mpr h1.le, mem_closedBall_zero_iff.mpr (by linarith)⟩
        exact ⟨hmem.1, hUW hmem.2⟩
      · push Not at hlt
        have h3 := hbd.2.2 (by rw [hTW_norm]; exact hlt)
        have hwV₀ : baseCoord z ∈ V₀ := hball_V₀ (baseCoord z)
          (by simpa [hbc_eq] using h3.1) (by simpa [hbc_eq] using h3.2)
        have hev : d =ᶠ[𝓝 (baseCoord z)] g.chart :=
          Filter.eventually_of_mem (hVg'_open.mem_nhds hwV₀.1) hVg'_agree
        have hld_g : LocalDiffeoAt g.chart (baseCoord z) :=
          hg_eq ▸ hg_dif.localDiffeoAt _ hwV₀.2.1
        exact ⟨hld_g.congrNear hev, by rw [hVg'_agree _ hwV₀.1]; exact hwV₀.2.2⟩
    have hreg_d := hld_and_W.1.flat
    have hd_cd : ContDiffAt ℝ ∞ d (baseCoord z) := hreg_d.smoothNear.contDiffAt
    have hd_bij : Function.Bijective (fderiv ℝ d (baseCoord z)) := by
      obtain ⟨e_d, he_d⟩ := hreg_d.2
      rw [he_d.fderiv]
      exact e_d.bijective
    have hcomp_cd : ContDiffAt ℝ ∞ (d ∘ baseCoord) z := hd_cd.comp z (hbc_reg z hz).1
    have hcomp_bij : Function.Bijective (fderiv ℝ (d ∘ baseCoord) z) := by
      rw [fderiv_comp z (hd_cd.differentiableAt (by simp)) ((hbc_reg z hz).1.differentiableAt (by simp))]
      exact hd_bij.comp (hbc_reg z hz).2
    have hreg := p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hld_and_W.2
    exact ⟨hreg.1, hreg.2, hld_and_W.2⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub
      (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]
    exact (hF_reg (handleToEuc4 p) (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.1
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ V ∈ 𝓝 p, InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) V := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hZone : ∀ p : StandardHandle,
      (‖(p.1 : Euc2)‖ < 1 - ε_g / 2 → baseCoord (handleToEuc4 p) ∈
          closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2) ∧
          d (baseCoord (handleToEuc4 p)) ∈ K_in) ∧
      (1 - ε_g / 2 ≤ ‖(p.1 : Euc2)‖ →
          baseCoord (handleToEuc4 p) ∈ V₀ ∧
          d (baseCoord (handleToEuc4 p)) = g.chart (baseCoord (handleToEuc4 p))) := by
    intro p
    have hz : handleToEuc4 p ∈ U_dom := hHandle_sub ⟨p, mem_univ _, rfl⟩
    have hbd := p1bStep3_polarCollarMap_ext_bounds hη0 hη1 hρ0 hsgn hεg_pos hεg_lt hρε
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; exact hz.1) (by rw [hTW_snd]; exact hz.2)
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    constructor
    · intro hlt
      have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ < 1 - ε_g / 2 := by
        rw [hbc_eq]; exact hbd.2.1 (by rw [hTW_norm]; simpa [handleToEuc4] using hlt)
      have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ < 3 * ρ_base := by rw [hbc_eq]; exact hbd.1
      have hmem : baseCoord (handleToEuc4 p) ∈
          closedBall (0 : ℂ) (1 - ε_g / 2) ×ˢ closedBall (0 : ℂ) (ρ_in / 2) :=
        ⟨mem_closedBall_zero_iff.mpr h1.le, mem_closedBall_zero_iff.mpr (by linarith)⟩
      exact ⟨hmem, ⟨_, hmem, rfl⟩⟩
    · intro hge
      have h3 := hbd.2.2 (by rw [hTW_norm]; simpa [handleToEuc4] using hge)
      have hwV₀ : baseCoord (handleToEuc4 p) ∈ V₀ := hball_V₀ _ (by simpa [hbc_eq] using h3.1)
        (by simpa [hbc_eq] using h3.2)
      exact ⟨hwV₀, hVg'_agree _ hwV₀.1⟩
  have hBdy_O₂ : ∀ q : attachingRegion, baseCoord (handleToEuc4 q.1) ∈ e_g.source ∩ g.chart ⁻¹' K_inᶜ := by
    intro q
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)
    have hu1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1‖ = 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    have hbc_eq : baseCoord (handleToEuc4 q.1) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1, (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| ≤ ρ_base := by rw [hbc_eq]; exact hbd.2.2 hu1
    have h2 : ‖(baseCoord (handleToEuc4 q.1)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
    have hrad1 : ‖(radialDirection (baseCoord (handleToEuc4 q.1)).1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist (baseCoord (handleToEuc4 q.1)).1 (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
        |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection (baseCoord (handleToEuc4 q.1)).1
      have hsub : (baseCoord (handleToEuc4 q.1)).1 - (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
          (‖(baseCoord (handleToEuc4 q.1)).1‖ - 1) • (radialDirection (baseCoord (handleToEuc4 q.1)).1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₁_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection (baseCoord (handleToEuc4 q.1)).1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]; dsimp only [F]
        have hge : 1 - ε_g / 2 ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith
        rw [(hZone p.1).2 hge |>.2]
      disjoint_K := hW_K.mono_left (by
        rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
        rw [hE_eq p]; exact mem_image_of_mem Φ (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.2)
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : E_glob (handleToEuc4 p) = b.map q := hEq.symm
    rw [hE_eq p, hb_eq q] at hEq'
    have hq_ge : 1 - ε_g / 2 ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith
    have hq_V₀ := (hZone q.1).2 hq_ge |>.1
    have h1 : d (baseCoord (handleToEuc4 p)) = g.chart (baseCoord (handleToEuc4 q.1)) :=
      hΦ_inj (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.2 hq_V₀.2.2 hEq'
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
    · exact (hBdy_O₂ q).2 (h1 ▸ ((hZone p).1 hlt).2)
    · push Not at hlt
      have hp_V₀ := (hZone p).2 hlt
      rw [hp_V₀.2] at h1
      have h2 : baseCoord (handleToEuc4 p) = baseCoord (handleToEuc4 q.1) :=
        e_g.injOn hp_V₀.1.2.1 hq_V₀.2.1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact h1)
      have hp2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
        linarith
      have hq2 : |(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 q.1)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q.1)).2 (1 : Fin 2)
        linarith
      have h3 : TW (handleToEuc4 p) = TW (handleToEuc4 q.1) := hpol_inj hp2 hq2 h2
      have h4 : p = q.1 := isEmbedding_handleToEuc4.injective (hTW_inj h3)
      have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [h4, heq1] at hlt1; exact lt_irrefl 1 hlt1
  refine ⟨⟨D, hE_bij, hopen_disj⟩, ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
    rw [hE_eq p]; exact mem_image_of_mem Φ (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.2
  · change E_glob (handleToEuc4 p) ∈ Φ '' K_in ∨
        (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          E_glob (handleToEuc4 p) = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))))
    rw [hE_eq p]; dsimp only [F]
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
    · exact Or.inl (mem_image_of_mem Φ ((hZone p).1 hlt).2)
    · push Not at hlt
      exact Or.inr ⟨by linarith, by rw [((hZone p).2 hlt).2]⟩

end FramedDiskToSmoothCap

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_framedDisk_to_smoothCap
