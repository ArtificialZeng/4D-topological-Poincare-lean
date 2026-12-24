import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftTowerToGrope4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_TowerDecomp4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 3A: Stage-6 Shifted Mode-I Lift Avoiding External Caps
(`OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D`)

Constructs the `K_caps`-avoiding height-3 Mode-I polar lift of any Stage-2 child `dec.h₂ i₁ i₂`:
1. **`p1bStep3_sub1E_stage6_realNormal_nbhd`**: on any Stage-6 `r₆ : TowerStage .partiallyCapped`,
   near its `.second` outlet circles `B_out := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support`, every
   point of `r₆.support` (both `r₆.surface.image` and all `.first` caps `r₆.cap p`) has `w.im = 0`
   in the global surface-tube chart `e_r` from `p1bStep3_oai_stage_openTube`.
2. **`p1bStep3_sub1E_single_stage6_shift`**: explicit global `C^∞` shift `F(s, y)` on
   `ℝ × complexTwoSpace`, supported inside a compact `K_supp ⊆ W_slot` around `B_out`, equal to
   `(s_pt, w + Complex.I * ((ρ_tube / 4) * Real.sin s * b y))` in `e_r` coordinates, pushing
   `r₆.support` strictly off any closed `K_caps` whose intersection with `Φ '' r₆.support` lies in
   `Φ '' B_out` with `w.im = 0` near `B_out`.
3. **`p1bStep3_sub1E_lift_stage2_child_modeI_avoiding`**: composes the pairwise-disjoint Stage-6
   shifts across all Stage-6 descendants of `dec.h₂ i₁ i₂` into a single smooth injective regular
   `Φ_s := T6.Φ ∘ Ψ_s` equal to `T6.Φ` near `(dec.h₂ i₁ i₂).attachingBoundary.support`, then runs
   `p1bStep3_lift_oaiTower_step` 3× over `p1bStep3_lift_oaiStage6_inner` inside
   `W_clean := W_0 ∩ Φ_s ⁻¹' K_capsᶜ` to produce a height-3 `P1BStep3PolarLiftSpec` whose carriers
   sit strictly inside `(T6.Φ '' U_box) \ K_caps` and whose boundary uses `T6.Φ` verbatim!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Isotopy Regularity Helper & Stage-6 Real-Normal Neighborhood -/

section Stage6Shift

/-- If `f : ℝ × complexTwoSpace → complexTwoSpace` is `C^∞` with `f (0, y) = y`, then near any
compact `K`, for small `|s| < s₀` the slice `y ↦ f (s, y)` is injective with bijective `fderiv`
on an open neighborhood `U₀ ⊇ K`. -/
lemma p1bStep3_sub1E_isotopy_inj_and_bij
    (f : ℝ × complexTwoSpace → complexTwoSpace)
    (hf_cd : ContDiff ℝ ∞ f)
    (hf0 : ∀ y, f (0, y) = y)
    {K : Set complexTwoSpace} (hK : IsCompact K) :
    ∃ (s₀ : ℝ) (U₀ : Set complexTwoSpace),
      0 < s₀ ∧ IsOpen U₀ ∧ K ⊆ U₀ ∧
      (∀ s, |s| < s₀ → Set.InjOn (fun y => f (s, y)) U₀) ∧
      (∀ s, |s| < s₀ → ∀ y ∈ U₀, Function.Bijective (fderiv ℝ (fun x => f (s, x)) y)) := by
  classical
  have hfd_eq (s : ℝ) (y : complexTwoSpace) :
      fderiv ℝ (fun x => f (s, x)) y =
        (fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) := by
    have hc := (hf_cd.differentiable (by decide) (s, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    change fderiv ℝ (f ∘ fun x => (s, x)) y = _
    rw [hc.fderiv]; ext v <;> simp
  have hfd_zero (y : complexTwoSpace) :
      (fderiv ℝ f (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) =
        ContinuousLinearMap.id ℝ complexTwoSpace := by
    rw [← hfd_eq 0 y]
    have hfun : (fun x => f (0, x)) = id := funext hf0
    rw [hfun, fderiv_id]
  have hfd_cont : Continuous (fun p : ℝ × complexTwoSpace =>
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)) :=
    ((ContinuousLinearMap.compL ℝ complexTwoSpace (ℝ × complexTwoSpace) complexTwoSpace).flip
      (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)).continuous.comp
      (hf_cd.continuous_fderiv (by decide))
  let G_bij : Set (ℝ × complexTwoSpace) :=
    {p | ‖(fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) -
      ContinuousLinearMap.id ℝ complexTwoSpace‖ < 1 / 2}
  have hGbij_open : IsOpen G_bij :=
    isOpen_lt (hfd_cont.sub continuous_const).norm continuous_const
  have hGbij_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ G_bij := by
    rintro ⟨s, y⟩ ⟨hs, _⟩
    have hs0 : s = 0 := hs; subst hs0
    simp [G_bij, hfd_zero y]
  obtain ⟨I₁, U₁, hI₁_o, hU₁_o, h0_I₁, hK_U₁, hIU₁⟩ :=
    generalized_tube_lemma isCompact_singleton hK hGbij_open hGbij_sub
  let F : ℝ × complexTwoSpace → ℝ × complexTwoSpace := fun p => (p.1, f p)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf_cd
  have hF_locInj : ∀ x ∈ K, ∃ V ∈ 𝓝 ((0 : ℝ), x), Set.InjOn F V := by
    intro x _
    have hstr : HasStrictFDerivAt F (fderiv ℝ F (0, x)) (0, x) :=
      hF_cd.contDiffAt.hasStrictFDerivAt_fderiv (by decide)
    have hbij : Function.Bijective (fderiv ℝ F (0, x)) := by
      have hfdF : fderiv ℝ F (0, x) =
          (ContinuousLinearMap.fst ℝ ℝ complexTwoSpace).prod (fderiv ℝ f (0, x)) :=
        ((ContinuousLinearMap.fst ℝ ℝ complexTwoSpace).hasFDerivAt.prodMk
          (hf_cd.differentiable (by decide) (0, x)).hasFDerivAt).fderiv
      have hinj : Function.Injective (fderiv ℝ F (0, x)).toLinearMap := by
        intro v₁ v₂ hv
        have hz : fderiv ℝ F (0, x) (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hv
        set v := v₁ - v₂
        rw [hfdF] at hz
        have hv1 : v.1 = 0 := congrArg Prod.fst hz
        have hv2_raw : fderiv ℝ f (0, x) (0, v.2) = 0 := by
          have : v = (0, v.2) := Prod.ext hv1 rfl
          rw [← this]; exact congrArg Prod.snd hz
        have hv2 : v.2 = 0 := by
          have := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L v.2) (hfd_zero x)
          simpa using this.symm.trans hv2_raw
        exact sub_eq_zero.mp (Prod.ext hv1 hv2)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (0, x))
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hstr' : HasStrictFDerivAt F (e : (ℝ × complexTwoSpace) →L[ℝ] (ℝ × complexTwoSpace)) (0, x) :=
      hstr
    let hloc := hstr'.toOpenPartialHomeomorph F
    exact ⟨hloc.source, hloc.open_source.mem_nhds hstr'.mem_toOpenPartialHomeomorph_source, hloc.injOn⟩
  let Bad : Set (ℝ × (complexTwoSpace × complexTwoSpace)) :=
    {t | t.2.1 ≠ t.2.2 → f (t.1, t.2.1) ≠ f (t.1, t.2.2)}
  have hGood_nhd : ∀ p ∈ K ×ˢ K, ∃ W ∈ 𝓝 ((0 : ℝ), p), W ⊆ Bad := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨V, hV, hV_inj⟩ := hF_locInj x hx
      rw [nhds_prod_eq] at hV
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hV
      refine ⟨A ×ˢ (B ×ˢ B), prod_mem_nhds hA (prod_mem_nhds hB hB), ?_⟩
      rintro ⟨s, u, v⟩ ⟨hs, hu, hv⟩ huv heq
      have hFeq : F (s, u) = F (s, v) := Prod.ext rfl heq
      exact huv (congrArg Prod.snd (hV_inj (hAB ⟨hs, hu⟩) (hAB ⟨hs, hv⟩) hFeq))
    · have hcont : Continuous (fun t : ℝ × (complexTwoSpace × complexTwoSpace) =>
          f (t.1, t.2.1) - f (t.1, t.2.2)) :=
        (hf_cd.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
          (hf_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      have hne : f (0, x) - f (0, y) ≠ 0 := by rw [hf0 x, hf0 y]; exact sub_ne_zero.mpr hxy
      exact ⟨_, (isOpen_ne.preimage hcont).mem_nhds hne, fun _ ht _ heq => ht (sub_eq_zero.mpr heq)⟩
  have hGinj_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ (K ×ˢ K) ⊆ interior Bad := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    have hs0 : s = 0 := hs; subst hs0
    obtain ⟨W, hW, hWB⟩ := hGood_nhd p hp
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hW hWB)
  obtain ⟨I₂, P₂, hI₂_o, hP₂_o, h0_I₂, hKK_P₂, hIP₂⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.prod hK) isOpen_interior hGinj_sub
  obtain ⟨U₂, U₃, hU₂_o, hU₃_o, hK_U₂, hK_U₃, hU₂₃⟩ :=
    generalized_tube_lemma hK hK hP₂_o hKK_P₂
  obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := Metric.isOpen_iff.mp (hI₁_o.inter hI₂_o) 0 ⟨h0_I₁ rfl, h0_I₂ rfl⟩
  let U₀ : Set complexTwoSpace := U₁ ∩ (U₂ ∩ U₃)
  refine ⟨s₀, U₀, hs₀_pos, hU₁_o.inter (hU₂_o.inter hU₃_o),
    subset_inter hK_U₁ (subset_inter hK_U₂ hK_U₃), ?_, ?_⟩
  · intro s hs x hx y hy heq
    by_contra hne
    have hs_mem : s ∈ I₁ ∩ I₂ := hs₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    exact (interior_subset (hIP₂ (show (s, (x, y)) ∈ I₂ ×ˢ P₂ from ⟨hs_mem.2, hU₂₃ ⟨hx.2.1, hy.2.2⟩⟩))) hne heq
  · intro s hs y hy
    have hs_mem : s ∈ I₁ ∩ I₂ := hs₀_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hnorm : ‖fderiv ℝ (fun x => f (s, x)) y - ContinuousLinearMap.id ℝ complexTwoSpace‖ < 1 / 2 := by
      rw [hfd_eq s y]; exact hIU₁ ⟨hs_mem.1, hy.1⟩
    have hinj : Function.Injective (fderiv ℝ (fun x => f (s, x)) y).toLinearMap := by
      intro w₁ w₂ hw
      have hz : fderiv ℝ (fun x => f (s, x)) y (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hw
      set w := w₁ - w₂
      have hle := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun x => f (s, x)) y - ContinuousLinearMap.id ℝ complexTwoSpace) w
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, hz,
        zero_sub, norm_neg] at hle
      have hw0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact sub_eq_zero.mp (norm_eq_zero.mp hw0)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- On a `FramedSurface` with no sites (`sites.sites = ∅`), `image` is the image of
`closedUnitDisk ×ˢ {0}` under `attachingBoundary.chart`. -/
private lemma p1bStep3_noSites_image_eq (S : FramedSurface) (hempty : S.sites.sites = ∅) :
    S.image = S.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases S.sites.mem_surface_iff.mp hx with ⟨z, hz, rfl⟩ | ⟨p, hp, _, _, _⟩
    · exact ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩
    · rw [hempty] at hp; exact hp.elim
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_pd : z ∈ S.sites.puncturedDisk := ⟨hz, by
      rw [HandleSites.puncturedPlane, S.sites.remainingPlane_iff]; intro p hp; rw [hempty] at hp; exact hp.elim⟩
    exact ⟨S.sites.planeInclusion z, S.sites.plane_mem_surface hz_pd, rfl⟩

/-- **Stage-6 Real-Normal Neighborhood**: near the `.second` outlet circles
`B_out := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support` of any `r₆ : TowerStage .partiallyCapped`,
every point of `r₆.support` has `w.im = 0` in the global surface tube chart `e_r`. -/
lemma p1bStep3_sub1E_stage6_realNormal_nbhd (r₆ : TowerStage .partiallyCapped)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr₆_W : r₆.support ⊆ W) :
    ∃ (e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r₆.surface.sites.ambientSurface) (ρ_tube : ℝ) (V_supp : Set complexTwoSpace),
      r₆.surface.sites.zeroSection ⊆ e_r.source ∧
      DiffeoOn (⇑e_r) e_r.source ∧
      (⇑e_r = r₆.surface.chart) ∧
      IsOpen U_surf ∧ r₆.surface.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W ∧
      IsOpen V_supp ∧ (⋃ o : r₆.Outlet, (r₆.outletCircle o).support) ⊆ V_supp ∧
      V_supp ⊆ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧
      (∀ y ∈ V_supp, y ∈ r₆.support → (e_r.symm y).2.im = 0) := by
  classical
  obtain ⟨e_r, U_surf, _, _, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
  let B_out : Set complexTwoSpace := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
  have hBout_surf : B_out ⊆ r₆.surface.image :=
    iUnion_subset fun o => (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hSurf_Whalf : r₆.surface.image ⊆ W_half := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hU_sub hs, mem_ball_self (by positivity)⟩, ?_⟩
    rw [congrFun he_eq]; rfl
  have hCap_split (p : r₆.surface.sites.sites) :
      ∃ K_in : Set complexTwoSpace, IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).image, y ∉ K_in →
          y ∈ W_half ∧ (e_r.symm y).2.im = 0 := by
    have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
        (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
    obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
    obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    let K_in : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
          (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
        have hEq0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
            (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
        rwa [hu2] at hEq0
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq'
      have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hz_eq] at hz_lt1; linarith
    have hKin_cpt : IsCompact K_in := by
      have hcont : ContinuousOn (r₆.cap p.1).attachingBoundary.chart
          (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
        have heq : (r₆.cap p.1).attachingBoundary.chart = (r₆.cap p.1).chart ∘ (r₆.cap p.1).sites.thickenedBase := rfl
        rw [heq]
        refine (r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono ?_) ?_
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨(r₆.cap p.1).sites.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
      exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
    have hKin_disj : Disjoint K_in r₆.surface.image :=
      (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int
    refine ⟨K_in, hKin_cpt, hKin_disj, fun y hy hy_nK => ?_⟩
    rw [p1bStep3_noSites_image_eq (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)] at hy
    rcases hy with ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_gt : 1 - δ < ‖z‖ := by
      by_contra hle; push Not at hle
      exact hy_nK ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_Vg : (z, (0 : ℂ)) ∈ V_g := hVg'_mem (hδg_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsc := scale_radialDirection z
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        have hδ_g2 : δ ≤ δ_g / 2 := min_le_left _ _
        linarith⟩))
    have hEq_ch := hVg_eq (z, 0) hz_Vg
    rw [FramedSurface.outgoingBoundary_eq, Function.comp_apply, HandleSites.outletChart_base] at hEq_ch
    have hgen_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
      (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
    have ht_lt : ‖((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, TorusFactor.signedDistance, id_eq, abs_of_nonneg (by linarith)]
      have hδ_r : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hpt_mem : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2) :=
      ⟨hU_sub hgen_mem, mem_ball_zero_iff.mpr ht_lt⟩
    have hpt_src : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hpt_mem.1, ball_subset_ball (by linarith) hpt_mem.2⟩).1
    have hEq_er : (r₆.cap p.1).attachingBoundary.chart (z, 0) =
        e_r (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
          ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
      rw [hEq_ch, congrFun he_eq]
    refine ⟨⟨_, hpt_mem, hEq_er.symm⟩, ?_⟩
    rw [hEq_er, e_r.left_inv hpt_src]; simp
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  choose K_in hKin_cpt hKin_disj hKin_prop using hCap_split
  let K_bad : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_in p
  have hKbad_cl : IsClosed K_bad := (isCompact_iUnion hKin_cpt).isClosed
  let V_supp : Set complexTwoSpace := W_half \ K_bad
  have hVsupp_open : IsOpen V_supp := hWhalf_open.sdiff hKbad_cl
  have hBout_Vsupp : B_out ⊆ V_supp := fun y hy =>
    ⟨hSurf_Whalf (hBout_surf hy), by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKin_disj p) hp (hBout_surf hy)⟩
  refine ⟨e_r, U_surf, ρ_tube, V_supp, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, hVsupp_open, hBout_Vsupp, sdiff_subset, ?_⟩
  intro y hy hy_sup
  rw [r₆.support_eq_caps_union rfl] at hy_sup
  rcases hy_sup with hyS | hyC
  · rcases hyS with ⟨s, hs, rfl⟩
    have hmem_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hU_sub hs, mem_ball_self hρ_pos⟩).1
    have heq_e : r₆.surface.parametrization s = e_r (s, 0) := by
      rw [congrFun he_eq]; rfl
    rw [heq_e, e_r.left_inv hmem_src]; simp
  · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
    have hnot : y ∉ K_in ⟨p, hp⟩ := fun h => hy.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
    exact (hKin_prop ⟨p, hp⟩ y hyp hnot).2

/-- **Single Stage-6 Smooth `w.im`-Shift Family**:
Given `r₆ : TowerStage .partiallyCapped`, open `W_slot ⊆ W` containing
`B_out := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support`, and closed `K_caps` avoiding
`Φ '' (r₆.support \ B_out)` with small real normal coordinate `w.im = 0` near `B_out`, builds a
global `C^∞` shift family `F : ℝ × complexTwoSpace → complexTwoSpace` supported strictly inside a
compact `K_supp ⊆ W_slot`, equal to `id` at `s = 0`, keeping `K_supp` inside `W_slot` for small `s`,
and pushing `r₆.support` strictly off `Φ ⁻¹' K_caps` for every sufficiently small `s ≠ 0`! -/
theorem p1bStep3_sub1E_single_stage6_shift
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r₆ : TowerStage .partiallyCapped)
    {W W_slot : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W) (hΦ_cont : ContinuousOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hWslot_o : IsOpen W_slot) (_hWslot_W : W_slot ⊆ W)
    (hBout_slot : (⋃ o : r₆.Outlet, (r₆.outletCircle o).support) ⊆ W_slot)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ s ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (s, (t : ℂ))) :
    ∃ (F : ℝ × complexTwoSpace → complexTwoSpace) (K_supp : Set complexTwoSpace) (s_max : ℝ),
      ContDiff ℝ ∞ F ∧
      (∀ y, F (0, y) = y) ∧
      IsCompact K_supp ∧ K_supp ⊆ W_slot ∧
      (∀ s y, y ∉ K_supp → F (s, y) = y) ∧
      (∀ s y, |s| < s_max → y ∈ K_supp → F (s, y) ∈ W_slot) ∧
      0 < s_max ∧
      (∀ s, |s| < s_max → s ≠ 0 → Disjoint (Φ '' ((fun y => F (s, y)) '' r₆.support)) K_caps) := by
  classical
  let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
  let B_out : Set complexTwoSpace := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
  have hBout_cpt : IsCompact B_out := isCompact_iUnion fun o => (r₆.outletCircle o).isCompact_image
  obtain ⟨e_r, U_surf, ρ_tube, V_supp, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, hVsupp_open, hBout_Vsupp, hVsupp_Whalf, hVsupp_im⟩ :=
    p1bStep3_sub1E_stage6_realNormal_nbhd r₆ hWo hr₆_W
  choose V_o hVo_open hBout_Vo hVo_real using fun o => hK_real o ρ_tube hρ_pos
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  let W_tube : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) ρ_tube)
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hWtube_open : IsOpen W_tube :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball) (htube_sub.trans inter_subset_left)
  let V_real : Set complexTwoSpace := V_supp ∩ W_slot ∩ (⋃ o : r₆.Outlet, V_o o)
  have hVreal_open : IsOpen V_real :=
    (hVsupp_open.inter hWslot_o).inter (isOpen_iUnion hVo_open)
  have hBout_Vreal : B_out ⊆ V_real := fun y hy => by
    refine ⟨⟨hBout_Vsupp hy, hBout_slot hy⟩, ?_⟩
    rcases mem_iUnion.mp hy with ⟨o, ho⟩
    exact mem_iUnion.mpr ⟨o, hBout_Vo o ho⟩
  have hVreal_K_im : ∀ y ∈ V_real, Φ y ∈ K_caps → (e_r.symm y).2.im = 0 := by
    intro y hy hK
    rcases mem_iUnion.mp hy.2 with ⟨o, ho⟩
    obtain ⟨s, hs, t, ht_lt, hEq⟩ := hVo_real o y ho hK
    have hpt_src : (s, (t : ℂ)) ∈ e_r.source := (htube_sub ⟨hU_sub hs, by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht_lt⟩).1
    have hyEq : y = e_r (s, (t : ℂ)) := hEq.trans (congrFun he_eq _).symm
    rw [hyEq, e_r.left_inv hpt_src]; simp
  obtain ⟨b, hb_cut, hb_one, hb_supp⟩ := exists_smooth_cutoff hBout_cpt
    (p := fun y => y ∈ V_real) (fun x hx => hVreal_open.mem_nhds (hBout_Vreal hx))
  obtain ⟨V_one0, hVone0_o, hBout_Vone0, hVone0_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hb_one
  let V_one : Set complexTwoSpace := V_one0 ∩ V_real
  have hVone_o : IsOpen V_one := hVone0_o.inter hVreal_open
  have hBout_Vone : B_out ⊆ V_one := subset_inter hBout_Vone0 hBout_Vreal
  obtain ⟨V_one', hVone'_o, hBout_Vone', hVone'_cl_cpt, hVone'_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hBout_cpt hVone_o hBout_Vone
  let K_supp : Set complexTwoSpace := tsupport b
  have hKsupp_cpt : IsCompact K_supp := hb_cut.compactSupport
  have hKsupp_Vreal : K_supp ⊆ V_real := hb_supp
  have hKsupp_slot : K_supp ⊆ W_slot := fun y hy => (hKsupp_Vreal hy).1.2
  have hKsupp_Whalf : K_supp ⊆ W_half := fun y hy => hVsupp_Whalf (hKsupp_Vreal hy).1.1
  let F : ℝ × complexTwoSpace → complexTwoSpace := fun p =>
    if p.2 ∈ W_half then
      let q := e_r.symm p.2
      r₆.surface.chart (q.1, q.2 + Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ)))
    else p.2
  have hF_zero : ∀ y, F (0, y) = y := fun y => by
    dsimp only [F]; split_ifs with hy
    · simp only [Real.sin_zero, mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
      rcases hy with ⟨q, hq, rfl⟩
      have hq_src : q ∈ e_r.source :=
        (htube_sub ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩).1
      rw [e_r.left_inv hq_src, ← congrFun he_eq]
    · rfl
  have hF_off : ∀ s y, y ∉ K_supp → F (s, y) = y := fun s y hy => by
    have hb0 : b y = 0 := image_eq_zero_of_notMem_tsupport hy
    dsimp only [F]; split_ifs with hyh
    · simp only [hb0, mul_zero, Complex.ofReal_zero, add_zero]
      rcases hyh with ⟨q, hq, rfl⟩
      have hq_src : q ∈ e_r.source :=
        (htube_sub ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩).1
      rw [e_r.left_inv hq_src, ← congrFun he_eq]
    · rfl
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s, y⟩
    by_cases hy : y ∈ W_half
    · have hev : F =ᶠ[𝓝 (s, y)] fun p : ℝ × complexTwoSpace =>
          let q := e_r.symm p.2
          r₆.surface.chart (q.1, q.2 + Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ))) := by
        filter_upwards [(isOpen_univ.prod hWhalf_open).mem_nhds ⟨trivial, hy⟩] with p hp
        dsimp only [F]; exact ite_eq_left hp.2
      have hq_mem : e_r.symm y ∈ U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2) := by
        rcases hy with ⟨q, hq, rfl⟩
        have hq_src : q ∈ e_r.source :=
          (htube_sub ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩).1
        rwa [e_r.left_inv hq_src]
      have hy_tgt : y ∈ e_r.target := by
        rcases hy with ⟨q, hq, rfl⟩
        exact e_r.map_source (htube_sub ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩).1
      have hsymm_sm : SmoothAt (fun p : ℝ × complexTwoSpace => e_r.symm p.2) (s, y) :=
        (SmoothAt.of_contDiff contDiff_snd).thenComp (he_dif.symm.smoothAt _ hy_tgt)
      have hb_sm : SmoothAt (fun p : ℝ × complexTwoSpace => b p.2) (s, y) :=
        (SmoothAt.of_contDiff contDiff_snd).thenComp (hb_cut.smoothAt y)
      have hsin_sm : SmoothAt (fun p : ℝ × complexTwoSpace => (ρ_tube / 4) * Real.sin p.1) (s, y) :=
        SmoothAt.of_contDiff (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))
      have hshift_sm : SmoothAt (fun p : ℝ × complexTwoSpace =>
          ((e_r.symm p.2).1, (e_r.symm p.2).2 + Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ)))) (s, y) := by
        have h1 : SmoothAt (fun p : ℝ × complexTwoSpace => (e_r.symm p.2).1) (s, y) :=
          hsymm_sm.thenComp (SmoothAt.fst _)
        have h2a : SmoothAt (fun p : ℝ × complexTwoSpace => (e_r.symm p.2).2) (s, y) :=
          hsymm_sm.thenComp (SmoothAt.snd _)
        have h2b : SmoothAt (fun p : ℝ × complexTwoSpace =>
            Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ))) (s, y) := by
          have hreal : SmoothAt (fun p : ℝ × complexTwoSpace => ((ρ_tube / 4) * Real.sin p.1) * b p.2) (s, y) :=
            (hsin_sm.mk hb_sm).thenComp (SmoothAt.of_contDiff (contDiff_fst.mul contDiff_snd))
          have hcast : SmoothAt (fun t : ℝ => Complex.I * (t : ℂ)) (((ρ_tube / 4) * Real.sin s) * b y) :=
            SmoothAt.of_contDiff (contDiff_const.mul Complex.ofRealCLM.contDiff)
          exact hreal.thenComp hcast
        have h2 : SmoothAt (fun p : ℝ × complexTwoSpace =>
            (e_r.symm p.2).2 + Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ))) (s, y) :=
          (h2a.mk h2b).thenComp (SmoothAt.of_contDiff (contDiff_fst.add contDiff_snd))
        exact h1.mk h2
      have hshifted_src : ((e_r.symm y).1,
          (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) ∈ e_r.source := by
        have hbd_sin : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
        have hbd_b : |b y| ≤ 1 := by
          rw [abs_of_nonneg (hb_cut.values y).1]; exact (hb_cut.values y).2
        have hmul1 : |Real.sin s| * |b y| ≤ 1 :=
          (mul_le_mul_of_nonneg_right hbd_sin (abs_nonneg _)).trans (by linarith)
        have hnorm_add : ‖Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))‖ ≤ ρ_tube / 4 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < ρ_tube / 4), mul_assoc]
          exact mul_le_of_le_one_right (by positivity) hmul1
        have hlt : ‖(e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))‖ < ρ_tube := by
          have h1 := norm_add_le (e_r.symm y).2 (Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ)))
          have h2 : ‖(e_r.symm y).2‖ < ρ_tube / 2 := mem_ball_zero_iff.mp hq_mem.2
          linarith
        exact (htube_sub (show ((e_r.symm y).1,
            (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) ∈
            U_surf ×ˢ ball (0 : ℂ) ρ_tube from ⟨hq_mem.1, mem_ball_zero_iff.mpr hlt⟩)).1
      have hch_sm : SmoothAt r₆.surface.chart
          ((e_r.symm y).1, (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) := by
        rw [← he_eq]; exact he_dif.smoothAt _ hshifted_src
      have hcomp := hshift_sm.thenComp hch_sm
      have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × complexTwoSpace =>
          r₆.surface.chart ((e_r.symm p.2).1,
            (e_r.symm p.2).2 + Complex.I * ((((ρ_tube / 4) * Real.sin p.1 * b p.2 : ℝ) : ℂ)))) (s, y) := by
        unfold SmoothAt at hcomp; rw [ambientMap_vector] at hcomp; exact hcomp.contDiffAt
      exact hcd.congr_of_eventuallyEq hev
    · have hy_nK : y ∉ K_supp := fun h => hy (hKsupp_Whalf h)
      have hev : F =ᶠ[𝓝 (s, y)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKsupp_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hy_nK⟩] with p hp
        exact hF_off p.1 p.2 hp.2
      exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev
  -- Tube 1: Keep `K_supp` inside `W_slot`.
  have hT1_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K_supp ⊆ F ⁻¹' W_slot := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩; have hs0 : s = 0 := hs; subst hs0
    change F (0, y) ∈ W_slot; rw [hF_zero y]; exact hKsupp_slot hy
  obtain ⟨I₁, U₁, hI₁_o, _, h0_I₁, hKsupp_U₁, hIU₁⟩ :=
    generalized_tube_lemma isCompact_singleton hKsupp_cpt (hWslot_o.preimage hF_cd.continuous) hT1_sub
  -- Tube 2: Keep `r₆.support ∩ closure V_one'` inside `V_real`.
  let K_in1 : Set complexTwoSpace := r₆.support ∩ closure V_one'
  have hKin1_cpt : IsCompact K_in1 := r₆.compact_support.inter_right isClosed_closure
  have hT2_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K_in1 ⊆ F ⁻¹' V_real := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩; have hs0 : s = 0 := hs; subst hs0
    change F (0, y) ∈ V_real; rw [hF_zero y]; exact (hVone'_cl_sub hy.2).2
  obtain ⟨I₂, U₂, hI₂_o, _, h0_I₂, hKin1_U₂, hIU₂⟩ :=
    generalized_tube_lemma isCompact_singleton hKin1_cpt (hVreal_open.preimage hF_cd.continuous) hT2_sub
  -- Tube 3: Keep `r₆.support \ V_one'` inside `W ∩ Φ ⁻¹' K_capsᶜ`.
  let K_out1 : Set complexTwoSpace := r₆.support \ V_one'
  have hKout1_cpt : IsCompact K_out1 := r₆.compact_support.diff hVone'_o
  have hW_nK_open : IsOpen (W ∩ Φ ⁻¹' K_capsᶜ) :=
    hΦ_cont.isOpen_inter_preimage hWo hK_cl.isOpen_compl
  have hT3_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K_out1 ⊆ F ⁻¹' (W ∩ Φ ⁻¹' K_capsᶜ) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩; have hs0 : s = 0 := hs; subst hs0
    change F (0, y) ∈ W ∩ Φ ⁻¹' K_capsᶜ; rw [hF_zero y]
    refine ⟨hr₆_W hy.1, fun hmem => ?_⟩
    exact Set.disjoint_left.mp hK_rest ⟨y, ⟨hy.1, fun hB => hy.2 (hBout_Vone' hB)⟩, rfl⟩ hmem
  obtain ⟨I₃, U₃, hI₃_o, _, h0_I₃, hKout1_U₃, hIU₃⟩ :=
    generalized_tube_lemma isCompact_singleton hKout1_cpt (hW_nK_open.preimage hF_cd.continuous) hT3_sub
  obtain ⟨s₁, hs₁_pos, hs₁_sub⟩ := Metric.isOpen_iff.mp (hI₁_o.inter (hI₂_o.inter hI₃_o)) 0
    ⟨h0_I₁ rfl, h0_I₂ rfl, h0_I₃ rfl⟩
  let s_max : ℝ := min s₁ 1
  have hsmax_pos : 0 < s_max := lt_min hs₁_pos zero_lt_one
  refine ⟨F, K_supp, s_max, hF_cd, hF_zero, hKsupp_cpt, hKsupp_slot, hF_off, ?_, hsmax_pos, ?_⟩
  · intro s y hs hy
    have hs_in : s ∈ I₁ ∩ (I₂ ∩ I₃) := hs₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_left _ _))
    exact hIU₁ ⟨hs_in.1, hKsupp_U₁ hy⟩
  · intro s hs hsne
    have hs_in : s ∈ I₁ ∩ (I₂ ∩ I₃) := hs₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_left _ _))
    have hs_lt1 : |s| < 1 := lt_of_lt_of_le hs (min_le_right _ _)
    have hsin_ne : Real.sin s ≠ 0 := by
      rcases lt_or_gt_of_ne hsne with hneg | hpos
      · have hpi : -Real.pi < s := by linarith [(abs_lt.mp hs_lt1).1, Real.two_le_pi]
        exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hpi).ne
      · have hpi : s < Real.pi := by linarith [(abs_lt.mp hs_lt1).2, Real.two_le_pi]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hpi).ne'
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, hy_sup, rfl⟩, rfl⟩ hK
    by_cases hy1 : y ∈ V_one'
    · have hy_cl : y ∈ K_in1 := ⟨hy_sup, subset_closure hy1⟩
      have hFy_Vreal : F (s, y) ∈ V_real := hIU₂ ⟨hs_in.2.1, hKin1_U₂ hy_cl⟩
      have hFy_im0 : (e_r.symm (F (s, y))).2.im = 0 := hVreal_K_im (F (s, y)) hFy_Vreal hK
      have hy_Vone : y ∈ V_one := hVone'_cl_sub (subset_closure hy1)
      have hb1 : b y = 1 := hVone0_eq hy_Vone.1
      have hy_Vsupp : y ∈ V_supp := hy_Vone.2.1.1
      have hy_im0 : (e_r.symm y).2.im = 0 := hVsupp_im y hy_Vsupp hy_sup
      have hy_Wh : y ∈ W_half := hVsupp_Whalf hy_Vsupp
      have hq_mem : e_r.symm y ∈ U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2) := by
        rcases hy_Wh with ⟨q, hq, rfl⟩
        have hq_src : q ∈ e_r.source :=
          (htube_sub ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩).1
        rwa [e_r.left_inv hq_src]
      have hnorm_add : ‖Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))‖ ≤ ρ_tube / 4 := by
        rw [hb1, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ_tube / 4)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one s)
      have hshifted_src : ((e_r.symm y).1,
          (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) ∈ e_r.source := by
        have hlt : ‖(e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))‖ < ρ_tube := by
          have h1 := norm_add_le (e_r.symm y).2 (Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ)))
          have h2 : ‖(e_r.symm y).2‖ < ρ_tube / 2 := mem_ball_zero_iff.mp hq_mem.2
          linarith
        exact (htube_sub (show ((e_r.symm y).1,
            (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) ∈
            U_surf ×ˢ ball (0 : ℂ) ρ_tube from ⟨hq_mem.1, mem_ball_zero_iff.mpr hlt⟩)).1
      have hFy_eq : F (s, y) = e_r ((e_r.symm y).1,
          (e_r.symm y).2 + Complex.I * ((((ρ_tube / 4) * Real.sin s * b y : ℝ) : ℂ))) := by
        dsimp only [F]; rw [ite_eq_left hy_Wh, ← congrFun he_eq]
      rw [hFy_eq, e_r.left_inv hshifted_src] at hFy_im0
      simp only [Complex.add_im, hy_im0, zero_add, hb1, mul_one, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at hFy_im0
      exact mul_ne_zero (by positivity : (ρ_tube / 4 : ℝ) ≠ 0) hsin_ne hFy_im0
    · exact (hIU₃ ⟨hs_in.2.2, hKout1_U₃ ⟨hy_sup, hy1⟩⟩).2 hK

end Stage6Shift

/-! ## Section 2 — Composed Stage-6 Shifted Mode-I Lift of Any Stage-2 Child -/

section Stage2ChildShiftedLift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1200000 in
/-- **Stage-6 Shifted Mode-I Height-3 Polar Lift Avoiding Closed `K_caps`**:
Given `T6`, `dec`, `(i₁, i₂)`, open `U_box ⊆ T6.W` containing `(dec.h₂ i₁ i₂).interiorSupport`
and disjoint from `(dec.h₂ i₁ i₂).attachingBoundary.support`, and closed `K_caps` avoiding Stages
3..5 and every Stage-6 `r₆.support \ B_out` with real normal coordinate `w.im = 0` near every
Stage-6 `.second` circle `B_out`, produces a height-3 `P1BStep3PolarLiftSpec` whose lifted
`SmoothModelGrope4D b 3` satisfies:
- exact boundary agreement with `T6.Φ ∘ (dec.h₂ i₁ i₂).attachingBoundary.chart ∘ p1bStep3_polarCollarMap`,
- `G.carrier ⊆ (T6.Φ '' U_box) \ K_caps` (strictly inside `T6.Φ '' T6.W \ K_caps ⊆ H5.U k \ K_caps`)! -/
theorem p1bStep3_sub1E_lift_stage2_child_modeI_avoiding
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    (hU_disj : Disjoint U_box (dec.h₂ i₁ i₂).attachingBoundary.support)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_345 : Disjoint (T6.Φ '' ((dec.r₃ i₁ i₂).support ∪
      (⋃ i₃, (dec.r₄ i₁ i₂ i₃).support) ∪
      (⋃ i₃, ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).support))) K_caps)
    (hK_r6_rest : ∀ i₃ i₄ i₅,
      Disjoint (T6.Φ '' ((dec.r₆ i₁ i₂ i₃ i₄ i₅).support \
        ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet, ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support)) K_caps)
    (hK_r6_real : ∀ i₃ i₄ i₅ (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet) (ρ : ℝ), 0 < ρ →
      ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
        ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ V_o ∧
        ∀ y ∈ V_o, T6.Φ y ∈ K_caps →
          ∃ s ∈ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.surface, ∃ t : ℝ,
            |t| < ρ ∧ y = (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.chart (s, (t : ℂ))) :
    ∃ (W_clean U_clean : Set complexTwoSpace) (Ψ : complexTwoSpace → complexTwoSpace),
      IsOpen W_clean ∧ IsOpen U_clean ∧ U_clean ⊆ W_clean ∧
      ContDiff ℝ ∞ Ψ ∧
      Ψ '' W_clean ⊆ T6.W ∧ Ψ '' U_clean ⊆ U_box ∧
      (T6.Φ ∘ Ψ) '' W_clean ⊆ T6.Φ '' T6.W \ K_caps ∧
      (T6.Φ ∘ Ψ) '' U_clean ⊆ T6.Φ '' U_box \ K_caps ∧
      (∀ᶠ y in 𝓝ˢ (dec.h₂ i₁ i₂).attachingBoundary.support, Ψ y = y) ∧
      P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 3
        (dec.h₂ i₁ i₂).attachingBoundary W_clean U_clean (T6.Φ ∘ Ψ) ∅ ∅ := by
  classical
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  -- Index type `J` of all Stage-6 descendants of `dec.h₂ i₁ i₂`.
  let J := Σ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet), (dec.r₅ i₁ i₂ i₃ i₄).Outlet
  let _instJ : Fintype J := Fintype.ofFinite J
  let r6 (j : J) : TowerStage .partiallyCapped := dec.r₆ i₁ i₂ j.1 j.2.1 j.2.2
  let B6 (j : J) : Set complexTwoSpace := ⋃ o : (r6 j).Outlet, ((r6 j).outletCircle o).support
  have hB6_cpt : ∀ j : J, IsCompact (B6 j) := fun j =>
    isCompact_iUnion fun o => ((r6 j).outletCircle o).isCompact_image
  have hB6_r6int : ∀ j : J, B6 j ⊆ (r6 j).interiorSupport := fun j =>
    iUnion_subset fun o => (r6 j).tips o
  have hr6_sub_h5 : ∀ j : J, (r6 j).interiorSupport ⊆ (dec.h₅ i₁ i₂ j.1 j.2.1 j.2.2).interiorSupport := fun j x hx => by
    have h6 := dec.eq₆ i₁ i₂ j.1 j.2.1 j.2.2
    rw [h6]; exact Tower.stageInterior_subset _ hx
  have hr6_sub_h4 : ∀ j : J, (r6 j).interiorSupport ⊆ (dec.h₄ i₁ i₂ j.1 j.2.1).interiorSupport := fun j =>
    (hr6_sub_h5 j).trans (by
      rw [dec.eq₅ i₁ i₂ j.1 j.2.1]
      exact (dec.h₅ i₁ i₂ j.1 j.2.1 j.2.2).nostrict.trans ((ha₅ j.1 j.2.1).inside j.2.2))
  have hr6_sub_h3 : ∀ j : J, (r6 j).interiorSupport ⊆ (dec.h₃ i₁ i₂ j.1).interiorSupport := fun j =>
    (hr6_sub_h4 j).trans (by
      rw [dec.eq₄ i₁ i₂ j.1]
      exact (dec.h₄ i₁ i₂ j.1 j.2.1).nostrict.trans ((ha₄ j.1).inside j.2.1))
  have hr6_sub_h2 : ∀ j : J, (r6 j).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport := fun j =>
    (hr6_sub_h3 j).trans (by
      rw [dec.eq₃ i₁ i₂]
      exact (dec.h₃ i₁ i₂ j.1).nostrict.trans (ha₃.inside j.1))
  have hr6_sup_h5 (j : J) : (r6 j).support ⊆ (dec.h₅ i₁ i₂ j.1 j.2.1 j.2.2).support := by
    rw [dec.eq₆ i₁ i₂ j.1 j.2.1 j.2.2]; exact Tower.stage _
  have hr6_sup_h4 (j : J) : (r6 j).support ⊆ (dec.h₄ i₁ i₂ j.1 j.2.1).support :=
    (hr6_sup_h5 j).trans (by rw [dec.eq₅ i₁ i₂ j.1 j.2.1]; exact Tower.child_subset _ j.2.2)
  have hr6_sup_h3 (j : J) : (r6 j).support ⊆ (dec.h₃ i₁ i₂ j.1).support :=
    (hr6_sup_h4 j).trans (by rw [dec.eq₄ i₁ i₂ j.1]; exact Tower.child_subset _ j.2.1)
  have hr6_sup_W : ∀ j : J, (r6 j).support ⊆ T6.W := fun j =>
    (hr6_sup_h3 j).trans ((Tower.child_subset (dec.h₃ i₁ i₂) j.1).trans hs₃)
  -- Pairwise disjointness of `B6 j` across `j : J`, and disjointness from `(r6 j').support` for `j' ≠ j` and from Stages 3..5.
  have hB6_disj_other_r6 : ∀ j j' : J, j ≠ j' → Disjoint (B6 j) (r6 j').support := by
    intro j j' hne
    by_cases h1 : j.1 ≠ j'.1
    · exact (ha₃.sibling_interior_disjoint h1).mono ((hB6_r6int j).trans (hr6_sub_h3 j)) (hr6_sup_h3 j')
    · push Not at h1
      rcases j with ⟨i3, i4, i5⟩; rcases j' with ⟨i3', i4', i5'⟩; dsimp only at h1; subst h1
      by_cases h2 : i4 ≠ i4'
      · exact ((ha₄ i3).sibling_interior_disjoint h2).mono
          ((hB6_r6int ⟨i3, i4, i5⟩).trans (hr6_sub_h4 ⟨i3, i4, i5⟩)) (hr6_sup_h4 ⟨i3, i4', i5'⟩)
      · push Not at h2; subst h2
        have h3 : i5 ≠ i5' := fun h => hne (by subst h; rfl)
        exact ((ha₅ i3 i4).sibling_interior_disjoint h3).mono
          ((hB6_r6int ⟨i3, i4, i5⟩).trans (hr6_sub_h5 ⟨i3, i4, i5⟩)) (hr6_sup_h5 ⟨i3, i4, i5'⟩)
  let Body345 : Set complexTwoSpace :=
    (dec.r₃ i₁ i₂).support ∪ (⋃ i₃, (dec.r₄ i₁ i₂ i₃).support) ∪
      (⋃ i₃, ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).support)
  have hBody345_cpt : IsCompact Body345 :=
    ((dec.r₃ i₁ i₂).compact_support.union (isCompact_iUnion fun i₃ => (dec.r₄ i₁ i₂ i₃).compact_support)).union
      (isCompact_iUnion fun i₃ => isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂ i₃ i₄).compact_support)
  have hB6_disj_Body345 : ∀ j : J, Disjoint (B6 j) Body345 := fun j => by
    refine Disjoint.union_left ?_ ?_ |>.symm
    · refine Disjoint.union_left ?_ ?_
      · exact (ha₃.interior_disjoint j.1).symm.mono_right ((hB6_r6int j).trans (hr6_sub_h3 j))
      · refine disjoint_iUnion_left.mpr fun i₃' => ?_
        by_cases h : i₃' = j.1
        · subst h; exact ((ha₄ j.1).interior_disjoint j.2.1).symm.mono_right ((hB6_r6int j).trans (hr6_sub_h4 j))
        · exact (ha₃.sibling_interior_disjoint (Ne.symm h)).symm.mono
            (dec.eq₄ i₁ i₂ i₃' ▸ Tower.stage _) ((hB6_r6int j).trans (hr6_sub_h3 j))
    · refine disjoint_iUnion_left.mpr fun i₃' => disjoint_iUnion_left.mpr fun i₄' => ?_
      by_cases h1 : i₃' = j.1
      · subst h1
        by_cases h2 : i₄' = j.2.1
        · subst h2; exact ((ha₅ j.1 j.2.1).interior_disjoint j.2.2).symm.mono_right ((hB6_r6int j).trans (hr6_sub_h5 j))
        · exact ((ha₄ j.1).sibling_interior_disjoint (Ne.symm h2)).symm.mono
            (dec.eq₅ i₁ i₂ j.1 i₄' ▸ Tower.stage _) ((hB6_r6int j).trans (hr6_sub_h4 j))
      · have hsub : (dec.r₅ i₁ i₂ i₃' i₄').support ⊆ (dec.h₃ i₁ i₂ i₃').support :=
          (dec.eq₅ i₁ i₂ i₃' i₄' ▸ Tower.stage _).trans (dec.eq₄ i₁ i₂ i₃' ▸ Tower.child_subset _ i₄')
        exact (ha₃.sibling_interior_disjoint (Ne.symm h1)).symm.mono hsub ((hB6_r6int j).trans (hr6_sub_h3 j))
  -- Build pairwise-disjoint open slots `W_slot j ⊆ U_box` around `B6 j`, avoiding `Body345` and all `(r6 j').support` (`j' ≠ j`).
  have hSlot_each (j : J) : ∃ W_s : Set complexTwoSpace, IsOpen W_s ∧ B6 j ⊆ W_s ∧ W_s ⊆ U_box ∧
      Disjoint W_s Body345 ∧ (∀ j' : J, j ≠ j' → Disjoint W_s (r6 j').support) := by
    let F_bad : Set complexTwoSpace := Body345 ∪ ⋃ j' : {j' : J // j ≠ j'}, (r6 j'.1).support
    have hFbad_cl : IsClosed F_bad :=
      (hBody345_cpt.union (isCompact_iUnion fun j' : {j' : J // j ≠ j'} => (r6 j'.1).compact_support)).isClosed
    refine ⟨U_box \ F_bad, hU_o.sdiff hFbad_cl, fun y hy => ?_, sdiff_subset, ?_, ?_⟩
    · refine ⟨hU_int (hr6_sub_h2 j (hB6_r6int j hy)), ?_⟩
      rintro (hB | hR)
      · exact Set.disjoint_left.mp (hB6_disj_Body345 j) hy hB
      · rcases mem_iUnion.mp hR with ⟨⟨j', hne⟩, hj'⟩
        exact Set.disjoint_left.mp (hB6_disj_other_r6 j j' hne) hy hj'
    · exact Set.disjoint_left.mpr fun _ h hB => h.2 (Or.inl hB)
    · intro j' hne; exact Set.disjoint_left.mpr fun _ h hR => h.2 (Or.inr (mem_iUnion.mpr ⟨⟨j', hne⟩, hR⟩))
  choose W_s0 hWs0_o hB6_Ws0 hWs0_U hWs0_Body hWs0_r6 using hSlot_each
  -- Shrink `W_s0 j` to pairwise-disjoint open `W_slot j` via `p1bStep3_lf_compact_disjoint_open_nbhds`.
  have hB6_pw : Pairwise fun j₁ j₂ : J => Disjoint (B6 j₁) (B6 j₂) := fun j₁ j₂ hne =>
    (hB6_disj_other_r6 j₁ j₂ hne).mono_right ((hB6_r6int j₂).trans (r6 j₂).nostrict)
  obtain ⟨V_pw, hVpw_o, hB6_Vpw, hVpw_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds B6 hB6_cpt hB6_pw (locallyFinite_of_finite _)
  let W_slot (j : J) : Set complexTwoSpace := W_s0 j ∩ V_pw j
  have hWslot_o : ∀ j, IsOpen (W_slot j) := fun j => (hWs0_o j).inter (hVpw_o j)
  have hB6_slot : ∀ j, B6 j ⊆ W_slot j := fun j => subset_inter (hB6_Ws0 j) (hB6_Vpw j)
  have hWslot_U : ∀ j, W_slot j ⊆ U_box := fun j => inter_subset_left.trans (hWs0_U j)
  have hWslot_Body : ∀ j, Disjoint (W_slot j) Body345 := fun j => (hWs0_Body j).mono_left inter_subset_left
  have hWslot_r6 : ∀ j j', j ≠ j' → Disjoint (W_slot j) (r6 j').support :=
    fun j j' hne => (hWs0_r6 j j' hne).mono_left inter_subset_left
  have hWslot_pw : Pairwise fun j₁ j₂ : J => Disjoint (W_slot j₁) (W_slot j₂) :=
    fun j₁ j₂ hne => (hVpw_pw hne).mono inter_subset_right inter_subset_right
  -- Build a smooth single-stage shift `(F_j j, K_supp j, s_j j)` on each Stage-6 slot `W_slot j`.
  have hShift_each (j : J) :=
    p1bStep3_sub1E_single_stage6_shift (r6 j) T6.openW T6.smooth.continuousOn (hr6_sup_W j)
      (hWslot_o j) ((hWslot_U j).trans hU_W) (hB6_slot j) hK_cl
      (hK_r6_rest j.1 j.2.1 j.2.2) (hK_r6_real j.1 j.2.1 j.2.2)
  choose F_j K_supp s_j hFj_cd hFj_zero hKs_cpt hKs_slot hFj_off hFj_in hSj_pos hFj_disj using hShift_each
  let K_all : Set complexTwoSpace := ⋃ j : J, K_supp j
  have hKall_cpt : IsCompact K_all := isCompact_iUnion hKs_cpt
  let F_all : ℝ × complexTwoSpace → complexTwoSpace := fun p =>
    if h : ∃ j : J, p.2 ∈ W_slot j then F_j h.choose p else p.2
  have hFall_on_slot : ∀ (j : J) (s : ℝ) (y : complexTwoSpace), y ∈ W_slot j → F_all (s, y) = F_j j (s, y) := by
    intro j s y hy
    have hex : ∃ j' : J, y ∈ W_slot j' := ⟨j, hy⟩
    dsimp only [F_all]; rw [dite_eq_left hex]
    have heq : hex.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hWslot_pw hne) hex.choose_spec hy
    rw [heq]
  have hFall_off_Kall : ∀ (s : ℝ) (y : complexTwoSpace), y ∉ K_all → F_all (s, y) = y := by
    intro s y hy
    dsimp only [F_all]; split_ifs with hex
    · exact hFj_off hex.choose s y (fun h => hy (mem_iUnion.mpr ⟨hex.choose, h⟩))
    · rfl
  have hFall_zero : ∀ y, F_all (0, y) = y := fun y => by
    dsimp only [F_all]; split_ifs with hex
    · exact hFj_zero hex.choose y
    · rfl
  have hFall_cd : ContDiff ℝ ∞ F_all := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s, y⟩
    by_cases hex : ∃ j : J, y ∈ W_slot j
    · rcases hex with ⟨j, hj⟩
      have hev : F_all =ᶠ[𝓝 (s, y)] F_j j := by
        filter_upwards [(isOpen_univ.prod (hWslot_o j)).mem_nhds ⟨trivial, hj⟩] with p hp
        exact hFall_on_slot j p.1 p.2 hp.2
      exact (hFj_cd j).contDiffAt.congr_of_eventuallyEq hev
    · have hnotK : y ∉ K_all := by
        intro h; rcases mem_iUnion.mp h with ⟨j, hj⟩
        exact hex ⟨j, hKs_slot j hj⟩
      have hev : F_all =ᶠ[𝓝 (s, y)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKall_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hnotK⟩] with p hp
        exact hFall_off_Kall p.1 p.2 hp.2
      exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev
  have hFall_on_r6 : ∀ (j : J) (s : ℝ) (y : complexTwoSpace), y ∈ (r6 j).support → F_all (s, y) = F_j j (s, y) := by
    intro j s y hy
    by_cases hj : y ∈ W_slot j
    · exact hFall_on_slot j s y hj
    · have hnotK : y ∉ K_all := by
        intro h; rcases mem_iUnion.mp h with ⟨j', hj'⟩
        by_cases heq : j' = j
        · subst heq; exact hj (hKs_slot j' hj')
        · exact Set.disjoint_left.mp (hWslot_r6 j' j heq) (hKs_slot j' hj') hy
      rw [hFall_off_Kall s y hnotK, hFj_off j s y (fun h => hj (hKs_slot j h))]
  -- Apply isotopy regularity on compact `(dec.h₂ i₁ i₂).support` to pick a single tiny `s > 0`.
  obtain ⟨s₀, U₀, hs₀_pos, hU₀_o, hSup_U₀, hU₀_inj, hU₀_bij⟩ :=
    p1bStep3_sub1E_isotopy_inj_and_bij F_all hFall_cd hFall_zero (dec.h₂ i₁ i₂).compact_support
  let S_rad : Finset ℝ := insert s₀ (Finset.univ.image s_j)
  have hSrad_ne : S_rad.Nonempty := Finset.insert_nonempty _ _
  let s_min : ℝ := S_rad.min' hSrad_ne
  have hsmin_pos : 0 < s_min := by
    dsimp only [s_min]; rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hs₀_pos
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; exact hSj_pos j
  let s : ℝ := s_min / 2
  have hs_pos : 0 < s := half_pos hsmin_pos
  have hs_lt0 : |s| < s₀ := by
    rw [abs_of_pos hs_pos]
    have : s_min ≤ s₀ := Finset.min'_le S_rad _ (Finset.mem_insert_self _ _)
    dsimp only [s]; linarith
  have hs_ltj : ∀ j : J, |s| < s_j j := fun j => by
    rw [abs_of_pos hs_pos]
    have : s_min ≤ s_j j :=
      Finset.min'_le S_rad _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    dsimp only [s]; linarith
  let Ψ : complexTwoSpace → complexTwoSpace := fun y => F_all (s, y)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := hFall_cd.comp (contDiff_const.prodMk contDiff_id)
  have hΨ_Ubox : ∀ y ∈ U_box, Ψ y ∈ U_box := fun y hy => by
    by_cases hK : y ∈ K_all
    · rcases mem_iUnion.mp hK with ⟨j, hj⟩
      dsimp only [Ψ]
      rw [hFall_on_slot j s y (hKs_slot j hj)]
      exact hWslot_U j (hFj_in j s y (hs_ltj j) hj)
    · dsimp only [Ψ]; rwa [hFall_off_Kall s y hK]
  have hΨ_W : ∀ y ∈ T6.W, Ψ y ∈ T6.W := fun y hy => by
    by_cases hK : y ∈ K_all
    · rcases mem_iUnion.mp hK with ⟨j, hj⟩
      exact hU_W (hΨ_Ubox y (hWslot_U j (hKs_slot j hj)))
    · dsimp only [Ψ]; rwa [hFall_off_Kall s y hK]
  let Φ_s : complexTwoSpace → M := T6.Φ ∘ Ψ
  have hSup_sub_union : (dec.h₂ i₁ i₂).support ⊆ Body345 ∪ ⋃ j : J, (r6 j).support := by
    intro y hy
    rw [dec.eq₃ i₁ i₂, Tower.support] at hy
    rcases hy with h3 | h3c
    · exact Or.inl (Or.inl (Or.inl h3))
    · rcases mem_iUnion.mp h3c with ⟨i₃, hi₃⟩
      rw [dec.eq₄ i₁ i₂ i₃, Tower.support] at hi₃
      rcases hi₃ with h4 | h4c
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₃, h4⟩)))
      · rcases mem_iUnion.mp h4c with ⟨i₄, hi₄⟩
        rw [dec.eq₅ i₁ i₂ i₃ i₄, Tower.support] at hi₄
        rcases hi₄ with h5 | h5c
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, h5⟩⟩))
        · rcases mem_iUnion.mp h5c with ⟨i₅, hi₅⟩
          rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅, Tower.support] at hi₅
          rcases hi₅ with h6 | h6c
          · exact Or.inr (mem_iUnion.mpr ⟨⟨i₃, i₄, i₅⟩, h6⟩)
          · rcases mem_iUnion.mp h6c with ⟨i₆, hi₆⟩
            have hlf := dec.leaf₆ i₁ i₂ i₃ i₄ i₅ i₆
            have ha6 : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
              dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
            rw [hlf, Tower.support] at hi₆
            have hmem6 : y ∈ (dec.h₆ i₁ i₂ i₃ i₄ i₅ i₆).attachingBoundary.support := hi₆
            exact Or.inr (mem_iUnion.mpr ⟨⟨i₃, i₄, i₅⟩, (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict (ha6.entry_interiorSupport i₆ hmem6)⟩)
  have hSup_disj_K : Disjoint (Φ_s '' (dec.h₂ i₁ i₂).support) K_caps := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hK
    rcases hSup_sub_union hy with hB | hR
    · have hnotK : y ∉ K_all := by
        intro h; rcases mem_iUnion.mp h with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hWslot_Body j) (hKs_slot j hj) hB
      have hΨy : Ψ y = y := hFall_off_Kall s y hnotK
      change T6.Φ (Ψ y) ∈ K_caps at hK; rw [hΨy] at hK
      exact Set.disjoint_left.mp hK_345 ⟨y, hB, rfl⟩ hK
    · rcases mem_iUnion.mp hR with ⟨j, hj⟩
      have hEq : Ψ y = F_j j (s, y) := hFall_on_r6 j s y hj
      change T6.Φ (Ψ y) ∈ K_caps at hK; rw [hEq] at hK
      exact Set.disjoint_left.mp (hFj_disj j s (hs_ltj j) hs_pos.ne') ⟨_, ⟨y, hj, rfl⟩, rfl⟩ hK
  -- Build clean open ambient `W_clean` and `U_clean` containing `(dec.h₂ i₁ i₂).support` and `interiorSupport`.
  have hW_nK_open : IsOpen (T6.W ∩ T6.Φ ⁻¹' K_capsᶜ) :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hK_cl.isOpen_compl
  let W_clean : Set complexTwoSpace := (U₀ ∩ T6.W) ∩ Ψ ⁻¹' (T6.W ∩ T6.Φ ⁻¹' K_capsᶜ)
  let U_clean : Set complexTwoSpace := U_box ∩ W_clean
  have hWclean_o : IsOpen W_clean :=
    (hU₀_o.inter T6.openW).inter (hW_nK_open.preimage hΨ_cd.continuous)
  have hUclean_o : IsOpen U_clean := hU_o.inter hWclean_o
  have hSup_Wclean : (dec.h₂ i₁ i₂).support ⊆ W_clean := fun y hy => by
    have hyW : y ∈ T6.W := (dec.eq₃ i₁ i₂ ▸ hs₃) hy
    refine ⟨⟨hSup_U₀ hy, hyW⟩, hΨ_W y hyW, fun hK => ?_⟩
    exact Set.disjoint_left.mp hSup_disj_K ⟨y, hy, rfl⟩ hK
  have hInt_Uclean : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_clean := fun y hy =>
    ⟨hU_int hy, hSup_Wclean ((dec.h₂ i₁ i₂).nostrict hy)⟩
  have hΦs_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_s W_clean :=
    T6.smooth.comp hΨ_cd.contMDiff.contMDiffOn (fun _ hy => hy.2.1)
  have hΦs_inj : InjOn Φ_s W_clean := fun x hx y hy hEq =>
    hU₀_inj s hs_lt0 hx.1.1 hy.1.1 (T6.injective hx.2.1 hy.2.1 hEq)
  have hΦs_bij : ∀ y ∈ W_clean, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_s y) ∘ Φ_s) y) := fun y hy => by
    have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T6.Φ (Ψ y) :=
      T6.smooth.contMDiffAt (T6.openW.mem_nhds hy.2.1)
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (T6.Φ (Ψ y))) (T6.Φ (Ψ y)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T6.Φ (Ψ y))).contMDiffAt
        ((chartAt Euc4 (T6.Φ (Ψ y))).open_source.mem_nhds (mem_chart_source _ _))
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (T6.Φ (Ψ y)) ∘ T6.Φ) (Ψ y) :=
      ((hch_at.comp (Ψ y) hΦ_at).mdifferentiableAt (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ Ψ y := hΨ_cd.differentiable (by simp) y
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T6.Φ (Ψ y)) ∘ T6.Φ) ∘ Ψ) y)
    rw [fderiv_comp y h1 h2]
    exact (T6.regular (Ψ y) hy.2.1).comp (hU₀_bij s hs_lt0 y hy.1.1)
  have hWclean_img : Φ_s '' W_clean ⊆ T6.Φ '' T6.W \ K_caps := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨Ψ y, hy.2.1, rfl⟩, hy.2.2⟩
  have hUclean_img : Φ_s '' U_clean ⊆ T6.Φ '' U_box \ K_caps := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨Ψ y, hΨ_Ubox y hy.1, rfl⟩, hy.2.2.2⟩
  have hWclean_obs : Disjoint (Φ_s '' W_clean) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub (hWclean_img hx).1)
  have hΨ_att : ∀ᶠ y in 𝓝ˢ (dec.h₂ i₁ i₂).attachingBoundary.support, Ψ y = y := by
    have hsub : (dec.h₂ i₁ i₂).attachingBoundary.support ⊆ K_allᶜ := by
      intro y hy hK
      rcases mem_iUnion.mp hK with ⟨j, hj⟩
      exact Set.disjoint_left.mp hU_disj (hWslot_U j (hKs_slot j hj)) hy
    filter_upwards [hKall_cpt.isClosed.isOpen_compl.mem_nhdsSet.mpr hsub] with y hy
    exact hFall_off_Kall s y hy
  -- Run `p1bStep3_lift_oaiTower_step` 3× over `p1bStep3_lift_oaiStage6_inner` with `(W_clean, Φ_s)`.
  have hs₃' : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ W_clean :=
    dec.eq₃ i₁ i₂ ▸ hSup_Wclean
  have hStep3 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 2)
    (dec.r₃ i₁ i₂) (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
    (dec.h₃ i₁ i₂) ha₃ hWclean_o hΦs_cd hΦs_bij hΦs_inj hs₃' hWclean_obs
    hUclean_o inter_subset_right (dec.eq₃ i₁ i₂ ▸ hInt_Uclean)
    (by simpa [dec.eq₃ i₁ i₂] using hU_disj.mono_left inter_subset_left)
    (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
    (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
    (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int hU₃_disj => by
      have hs₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ W_clean :=
        dec.eq₄ i₁ i₂ i₃ ▸ (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃'
      have hStep4 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 1)
        (dec.r₄ i₁ i₂ i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩)
        (dec.h₄ i₁ i₂ i₃) (ha₄ i₃) hWclean_o hΦs_cd hΦs_bij hΦs_inj hs₄ hWclean_obs
        hU₃_o (hU₃_sub.trans inter_subset_right) (dec.eq₄ i₁ i₂ i₃ ▸ hU₃_int)
        (by simpa [dec.eq₄ i₁ i₂ i₃] using hU₃_disj)
        (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
        (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
        (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int hU₄_disj => by
          have hs₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ W_clean :=
            dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hs₄
          have hStep5 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 0)
            (dec.r₅ i₁ i₂ i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩)
            (dec.h₅ i₁ i₂ i₃ i₄) (ha₅ i₃ i₄) hWclean_o hΦs_cd hΦs_bij hΦs_inj hs₅ hWclean_obs
            hU₄_o (hU₄_sub.trans (hU₃_sub.trans inter_subset_right))
            (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hU₄_int) (by simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hU₄_disj)
            (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
            (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
            (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
              have hEq6 := dec.eq₆ i₁ i₂ i₃ i₄ i₅
              have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ W_clean :=
                (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
                  ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hs₅)
              have hr₆_int : (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ U₅ := by
                intro x hx
                have hx' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ hx
                apply hU₅_int
                rw [hEq6]
                exact ⟨Tower.stage _ hx'.1, hx'.2⟩
              have hres := p1bStep3_lift_oaiStage6_inner (K := OG.obstacleWExt)
                (dec.r₆ i₁ i₂ i₃ i₄ i₅) hWclean_o hΦs_cd hΦs_bij hΦs_inj hr₆_W hWclean_obs
                hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans inter_subset_right))) hr₆_int
                (by simpa [hEq6] using hU₅_disj)
              simpa [hEq6] using hres)
          simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hStep5)
      simpa [dec.eq₄ i₁ i₂ i₃] using hStep4)
  exact ⟨W_clean, U_clean, Ψ, hWclean_o, hUclean_o, inter_subset_right, hΨ_cd,
    (by rintro _ ⟨y, hy, rfl⟩; exact hy.2.1), (by rintro _ ⟨y, hy, rfl⟩; exact hΨ_Ubox y hy.1),
    hWclean_img, hUclean_img, hΨ_att, by simpa [dec.eq₃ i₁ i₂] using hStep3⟩

end Stage2ChildShiftedLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1E_single_stage6_shift
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_lift_stage2_child_modeI_avoiding

