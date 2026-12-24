import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_01_RodMap4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwist_01_GaugeAndTwist4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar B Step 2B (V2) — Module 02: Unconditional Closure of `Sub3a`, `P1B-2B`, and `P1BDirectV2Step2`

Closes `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist` unconditionally by assembling:
- `p1bStep2_bc_orient_and_blend_to_rotW` (`Step2_Sub3aAux_02`),
- `p1bStep2V2_rodSurfaceMap_smooth_and_reg`, `p1bStep2V2_rodSurfaceMap_normalBlock_at_unit`,
  `p1bStep2V2_collar_angleLift_from_unit_normalBlock`, `p1bStep2V2_rodSurfaceMap_stage6_hits`
  (`Step2B_BdyTwistV2_01_RodMap4D`),
- `p1bStep2_smoothCap_of_global_extMap` and `p1bStep2_goodTowerHits_of_only_stage6_hits`
  (`Step2_Sub3aAux_01`),
and immediately closes:
- `p1bStep2V2_2B_capsFromRimWithGauge_uncond : P1BDirectV2Step2Sub2_CapsFromRimWithGauge`
- `p1bStep2V2_step2Extra_uncond : P1BDirectV2Step2ExtraHyp (fun ... => True) P1BDirectV2RouteAExtra2`
- `p1bStep2V2_step2_uncond : P1BDirectV2Step2`

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Tower Support, Torus-Tube Compactness & Germ Annulus Helpers -/

section Helpers

lemma p1bStep2V2_exists_attach_of_hasLevels5 {B : Tower}
    (hB : B.HasLevels (List.replicate 5 .uncapped))
    (f : B.Terminal → TowerStage .partiallyCapped) :
    ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      B.extend (fun s => Tower.attach (f s) (fun o => Tower.terminal ((f s).outletCircle o))) =
        Tower.attach r₁ h₁ := by
  cases B with
  | terminal _ => simp [Tower.HasLevels] at hB
  | @attach m r₁ hB₁ =>
    rcases hB with ⟨w, hlist, _⟩
    have hm : m = .uncapped := (List.cons.inj hlist).1.symm
    subst hm
    exact ⟨r₁, fun o => (hB₁ o).extend (fun t =>
      Tower.attach (f ⟨o, t⟩) (fun o' => Tower.terminal ((f ⟨o, t⟩).outletCircle o'))), rfl⟩

lemma p1bStep2V2_leaf_interiorSupport_sub_extend (T : Tower) (a : T.Terminal → Tower)
    (hAdm : (T.extend a).Admissible) (s : T.Terminal) :
    (a s).interiorSupport ⊆ (T.extend a).interiorSupport := by
  induction T with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend] at hAdm ⊢
    exact ((ih s.1 (Tower.extensionAt a s.1) (hAdm.sub s.1) s.2).trans (Tower.nostrict _)).trans
      (hAdm.inside s.1)

lemma p1bStep2V2_stage6_interiorSupport_sub_child_interiorSupport {B : Tower}
    (hB_lv : B.HasLevels (List.replicate 5 .uncapped))
    (f : B.Terminal → TowerStage .partiallyCapped)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hEq : B.extend (fun s => Tower.attach (f s) (fun o => Tower.terminal ((f s).outletCircle o))) =
      Tower.attach r₁ h₁)
    (hAdm : (Tower.attach r₁ h₁).Admissible)
    (s : B.Terminal) :
    ∃ i : r₁.Outlet, (f s).support ⊆ (h₁ i).support ∧
      (Tower.singleStage (f s)).interiorSupport ⊆ (h₁ i).interiorSupport := by
  cases B with
  | terminal _ => simp [Tower.HasLevels] at hB_lv
  | attach rB hB =>
    rcases s with ⟨o, t⟩
    change Tower.attach rB (fun o' => (hB o').extend (fun u =>
      Tower.attach (f ⟨o', u⟩) (fun o'' => Tower.terminal ((f ⟨o', u⟩).outletCircle o'')))) =
      Tower.attach r₁ h₁ at hEq
    cases hEq
    refine ⟨o, ?_, ?_⟩
    · rw [p1bStep2B_extend_support_eq, ← p1bStep2B_stage6_leaf_support_eq (f ⟨o, t⟩)]
      exact (subset_iUnion (fun u => (Tower.attach (f ⟨o, u⟩)
        (fun o'' => Tower.terminal ((f ⟨o, u⟩).outletCircle o''))).support) t).trans subset_union_right
    · exact p1bStep2V2_leaf_interiorSupport_sub_extend (hB o)
        (fun u => Tower.singleStage (f ⟨o, u⟩)) (hAdm.sub o) t

lemma p1bStep2V2_towerNonTerminalSupport_sub_extend (B : Tower) (a : B.Terminal → Tower) :
    p1bStep2_towerNonTerminalSupport B ⊆ (B.extend a).support := by
  induction B with
  | terminal _ => exact empty_subset _
  | attach r h ih =>
    rw [p1bStep2_towerNonTerminalSupport, Tower.extend_extend, Tower.support]
    exact union_subset subset_union_left
      (iUnion_subset fun i => (ih i (Tower.extensionAt a i)).trans
        ((subset_iUnion (fun k => ((h k).extend (Tower.extensionAt a k)).support) i).trans
          subset_union_right))

lemma p1bStep2V2_leaf_support_sub_extend (B : Tower) (a : B.Terminal → Tower) (s : B.Terminal) :
    (a s).support ⊆ (B.extend a).support := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend, Tower.support]
    exact (ih s.1 (Tower.extensionAt a s.1) s.2).trans
      ((subset_iUnion (fun k => ((h k).extend (Tower.extensionAt a k)).support) s.1).trans
        subset_union_right)

lemma p1bStep2V2_extend_restSupport_sub_extend_support (B : Tower)
    (ch : B.Terminal → TowerStage .partiallyCapped) (s : B.Terminal) :
    p1bStep2_extend_restSupport B ch s ⊆
      (B.extend fun s' => Tower.attach (ch s') (fun o => Tower.terminal ((ch s').outletCircle o))).support := by
  let a : B.Terminal → Tower := fun s' => Tower.singleStage (ch s')
  refine union_subset (union_subset ?_ ?_) ?_
  · exact p1bStep2V2_towerNonTerminalSupport_sub_extend B a
  · refine iUnion₂_subset fun s' _ => ?_
    have h1 := p1bStep2V2_leaf_support_sub_extend B a s'
    change (Tower.singleStage (ch s')).support ⊆ _ at h1
    rwa [Tower.singleStage_W] at h1
  · refine iUnion₂_subset fun q hq => ?_
    have h1 := p1bStep2V2_leaf_support_sub_extend B a s
    change (Tower.singleStage (ch s)).support ⊆ _ at h1
    rw [Tower.singleStage_W] at h1
    exact (((ch s).caps rfl hq).trans (ch s).nostrict).trans h1

/-- Compactness tube helper on `S.sites.torusInclusion p`: given an open set `Q_open` in
`S.sites.ambientSurface × ℂ` containing `(torusInclusion p (1, θ), 0)` for all `θ` in a compact
set `K_θ ⊆ unitCircle`, yields `δ ∈ (0, 1/4)` so `|a| < δ, ‖ξ‖ < δ, θ ∈ K_θ` stay in `Q_open`. -/
lemma p1bStep2V2_torusTube_exists_delta (S : FramedSurface) {p : ScaledDisk}
    (hp : p ∈ S.sites.sites) {K_θ : Set unitCircle} (hKθ_cpt : IsCompact K_θ)
    {Q_open : Set (S.sites.ambientSurface × ℂ)} (hQ_open : IsOpen Q_open)
    (hKθ_in : ∀ θ ∈ K_θ, (S.sites.torusInclusion p (1, θ), (0 : ℂ)) ∈ Q_open) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ (a : ℝ) (θ : unitCircle) (ξ : ℂ), |a| < δ → θ ∈ K_θ → ‖ξ‖ < δ →
        (S.sites.torusInclusion p (circleParam a, θ), ξ) ∈ Q_open := by
  let U0 : Set (ℝ × unitCircle × ℂ) := Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ ×ˢ Set.univ
  have hU0_open : IsOpen U0 := isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ)
  let F : ℝ × unitCircle × ℂ → S.sites.ambientSurface × ℂ :=
    fun q => (S.sites.torusInclusion p (circleParam q.1, q.2.1), q.2.2)
  have hF_cont : ContinuousOn F U0 := by
    have hpair : Continuous (fun q : ℝ × unitCircle × ℂ => (circleParam q.1, q.2.1)) :=
      (continuous_circleParam.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have hmaps : MapsTo (fun q : ℝ × unitCircle × ℂ => (circleParam q.1, q.2.1)) U0 torusChartSource := by
      intro q hq
      exact puncturedTorus_subset_chart
        (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt (abs_lt.mpr hq.1) q.2.1)
    exact ((S.sites.diffeoOn_torusInclusion hp).cont.comp hpair.continuousOn hmaps).prodMk
      (continuous_snd.comp continuous_snd).continuousOn
  have hPre_open : IsOpen (U0 ∩ F ⁻¹' Q_open) := hF_cont.isOpen_inter_preimage hU0_open hQ_open
  let K_prod : Set (ℝ × unitCircle × ℂ) := {(0 : ℝ)} ×ˢ K_θ ×ˢ {(0 : ℂ)}
  have hKprod_cpt : IsCompact K_prod :=
    isCompact_singleton.prod (hKθ_cpt.prod isCompact_singleton)
  have hKprod_sub : K_prod ⊆ U0 ∩ F ⁻¹' Q_open := by
    rintro ⟨a, θ, ξ⟩ ⟨ha, hθ, hξ⟩
    have ha0 : a = 0 := ha; have hξ0 : ξ = 0 := hξ
    subst ha0; subst hξ0
    refine ⟨⟨⟨by norm_num, by norm_num⟩, trivial, trivial⟩, ?_⟩
    simpa [F, circleParam_zero] using hKθ_in θ hθ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hKprod_cpt.exists_thickening_subset_open hPre_open hKprod_sub
  refine ⟨min δ₀ (1 / 8), lt_min hδ₀_pos (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun a θ ξ ha hθ hξ => ?_⟩
  have hmem : (a, θ, ξ) ∈ Metric.thickening δ₀ K_prod := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, θ, 0), ⟨rfl, hθ, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, dist_zero_right]
    have ha' : |a| < δ₀ := lt_of_lt_of_le ha (min_le_left _ _)
    have hξ' : ‖ξ‖ < δ₀ := lt_of_lt_of_le hξ (min_le_left _ _)
    exact max_lt ha' (max_lt hδ₀_pos hξ')
  exact (hδ₀_sub hmem).2

/-- Extract a strict double-point radius `r_dp ∈ (0, 1)` bounding all double points of a generic cap. -/
lemma p1bStep2V2_exists_dp_radius
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} (hGen : P1BStep2GenericCap orient C) :
    ∃ r_dp : ℝ, 0 < r_dp ∧ r_dp < 1 ∧
      ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < r_dp ∧ ‖v‖ < r_dp := by
  let DP := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}
  let S_dp : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => p.1.1) '' DP ∪
    (fun p : ClosedD2 × ClosedD2 => p.2.1) '' DP
  have hS_fin : S_dp.Finite :=
    (hGen.dp_fin.image (fun p : ClosedD2 × ClosedD2 => p.1.1)).union
      (hGen.dp_fin.image (fun p : ClosedD2 × ClosedD2 => p.2.1))
  by_cases hne : S_dp.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hS_fin.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < 1 := by
      rcases hx₀ with ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩ | ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩
      · exact (hGen.dp_open a.1 a.2 c.1 c.2 (fun h => hac (Subtype.ext h))
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).1
      · exact (hGen.dp_open a.1 a.2 c.1 c.2 (fun h => hac (Subtype.ext h))
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).2
    refine ⟨(‖x₀‖ + 1) / 2, by linarith [norm_nonneg x₀], by linarith,
      fun u hu v hv huv hEq => ?_⟩
    have hdp : (⟨u, hu⟩, ⟨v, hv⟩) ∈ DP := ⟨fun h => huv (congrArg Subtype.val h), by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩
    have h1 : ‖u‖ ≤ ‖x₀‖ := hmax (Or.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), hdp, rfl⟩)
    have h2 : ‖v‖ ≤ ‖x₀‖ := hmax (Or.inr ⟨(⟨u, hu⟩, ⟨v, hv⟩), hdp, rfl⟩)
    exact ⟨by linarith, by linarith⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 2, by norm_num, by norm_num, fun u hu v hv huv hEq => ?_⟩
    have hdp : (⟨u, hu⟩, ⟨v, hv⟩) ∈ DP := ⟨fun h => huv (congrArg Subtype.val h), by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩
    have hm : u ∈ S_dp := Or.inl ⟨(⟨u, hu⟩, ⟨v, hv⟩), hdp, rfl⟩
    rw [hne] at hm; exact hm.elim

/-- Extract an explicit annulus `{d_g < ‖u‖ < R_g ∧ ‖v‖ < ε_g}` from a `𝓝ˢ (S¹ × {0})` germ equality. -/
lemma p1bStep2V2_germ_nhdsSet_annulus {X : Type*} {f g : Euc4 → X}
    (hGerm : f =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))] g) :
    ∃ d_g R_g ε_g : ℝ, 0 < d_g ∧ d_g < 1 ∧ 1 < R_g ∧ 0 < ε_g ∧
      ∀ q : Euc4, d_g < ‖(euc4ToEuc2Prod q).1‖ → ‖(euc4ToEuc2Prod q).1‖ < R_g →
        ‖(euc4ToEuc2Prod q).2‖ < ε_g → f q = g q := by
  let K_s : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKs_cpt : IsCompact K_s :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U, hU_open, hKs_U, hU_sub⟩ := mem_nhdsSet_iff_exists.mp hGerm
  obtain ⟨η, hη_pos, hη_sub⟩ := hKs_cpt.exists_thickening_subset_open hU_open hKs_U
  let δ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨1 - δ, 1 + δ, δ, by linarith, by linarith, by linarith, hδ_pos, fun q h1 h2 h3 => ?_⟩
  set u := (euc4ToEuc2Prod q).1
  set v := (euc4ToEuc2Prod q).2
  have hu_pos : 0 < ‖u‖ := by linarith
  let u_hat : Euc2 := ‖u‖⁻¹ • u
  have hu_hat : ‖u_hat‖ = 1 := by
    simp only [u_hat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    exact inv_mul_cancel₀ hu_pos.ne'
  have hq_eq : q = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod q).symm
  have hdist : dist q (euc2ProdToEuc4 (u_hat, 0)) < η := by
    rw [hq_eq, dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u v u_hat 0
    have hsub : ‖u - u_hat‖ = |‖u‖ - 1| := by
      have heq : u - u_hat = (1 - ‖u‖⁻¹) • u := by simp only [u_hat, sub_smul, one_smul]
      calc ‖u - u_hat‖ = |1 - ‖u‖⁻¹| * ‖u‖ := by rw [heq, norm_smul, Real.norm_eq_abs]
        _ = |1 - ‖u‖⁻¹| * |‖u‖| := by rw [abs_of_pos hu_pos]
        _ = |(1 - ‖u‖⁻¹) * ‖u‖| := (abs_mul _ _).symm
        _ = |‖u‖ - 1| := by congr 1; field_simp [hu_pos.ne']
    rw [sub_zero, hsub] at hle
    have habs : |‖u‖ - 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hδ_le : δ ≤ η / 2 := min_le_left _ _
    linarith
  exact hU_sub (hη_sub (Metric.mem_thickening_iff.mpr
    ⟨euc2ProdToEuc4 (u_hat, 0), ⟨(u_hat, 0), ⟨mem_sphere_zero_iff_norm.mpr hu_hat, rfl⟩, rfl⟩, hdist⟩))

end Helpers

/-! ## Section 2 — Double-Point & Self-Intersection Sign-Sum Invariance -/

section DPInvariance

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- If `C_new` and `C_old` agree on the closed inner core `{‖u‖ ≤ r_eq}`, every double point of
`C_old` lies in `{‖u‖ < r_eq}`, and every double point of `C_new` lies in `{‖u‖ < r_eq}`, then
`C_new` inherits `P1BStep2GenericCap` and the exact same `discSelfInterSignSum`. -/
lemma p1bStep2V2_generic_balanced_of_eq_inner
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_old b_new : FramedDiskBoundary M K_obs}
    (C_old : SmoothCap4D b_old) (C_new : SmoothCap4D b_new)
    {r_eq : ℝ} (hreq_lt1 : r_eq < 1)
    (hGen_old : P1BStep2GenericCap orient C_old)
    (hCore_eq : ∀ u : Euc2, ‖u‖ ≤ r_eq → discCoreMap4D C_new.disc u = discCoreMap4D C_old.disc u)
    (hDP_old_in : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_old.disc u = discCoreMap4D C_old.disc v → ‖u‖ < r_eq ∧ ‖v‖ < r_eq)
    (hDP_new_in : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_new.disc u = discCoreMap4D C_new.disc v → ‖u‖ < r_eq ∧ ‖v‖ < r_eq) :
    P1BStep2GenericCap orient C_new ∧
    discSelfInterSignSum orient C_new.disc = discSelfInterSignSum orient C_old.disc := by
  classical
  have hDP_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (discCoreMap4D C_new.disc u = discCoreMap4D C_new.disc v ↔
        discCoreMap4D C_old.disc u = discCoreMap4D C_old.disc v) := by
    intro u hu v hv huv
    constructor
    · intro hEq
      obtain ⟨hu', hv'⟩ := hDP_new_in u hu v hv huv hEq
      rw [← hCore_eq u hu'.le, ← hCore_eq v hv'.le]; exact hEq
    · intro hEq
      obtain ⟨hu', hv'⟩ := hDP_old_in u hu v hv huv hEq
      rw [hCore_eq u hu'.le, hCore_eq v hv'.le]; exact hEq
  have hEv : ∀ u : Euc2, ‖u‖ < r_eq → discCoreMap4D C_new.disc =ᶠ[𝓝 u] discCoreMap4D C_old.disc :=
    fun u hu => Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
      fun x hx => hCore_eq x (mem_ball_zero_iff.mp hx).le
  have hSign_eq : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_new.disc u = discCoreMap4D C_new.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D C_new.disc) (discCoreMap4D C_new.disc) u v =
        manifoldTransverseSign4D orient (discCoreMap4D C_old.disc) (discCoreMap4D C_old.disc) u v := by
    intro u hu v hv huv hEq
    obtain ⟨hu', hv'⟩ := hDP_new_in u hu v hv huv hEq
    exact p1bStep2_manifoldTransverseSign4D_congr_nhds orient (hEv u hu') (hEv v hv')
  have hGen_new : P1BStep2GenericCap orient C_new := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv hEq
      obtain ⟨hu', hv'⟩ := hDP_new_in u hu v hv huv hEq
      exact ⟨hu'.trans hreq_lt1, hv'.trans hreq_lt1⟩
    · intro u hu v hv huv hEq
      have hEq_old := (hDP_iff u hu v hv huv).mp hEq
      have htr_old := hGen_old.transverse u hu v hv huv hEq_old
      have hsgn_ne := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_old).mpr htr_old
      rw [← hSign_eq u hu v hv huv hEq] at hsgn_ne
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn_ne
    · intro u hu v hv w hw h12 h13
      by_contra hnot; push Not at hnot
      have h12' := (hDP_iff u hu v hv hnot.1).mp h12
      have h13' := (hDP_iff u hu w hw hnot.2.1).mp h13
      rcases hGen_old.no_triple u hu v hv w hw h12' h13' with h | h | h
      · exact hnot.1 h
      · exact hnot.2.1 h
      · exact hnot.2.2 h
    · refine hGen_old.dp_fin.subset ?_
      rintro ⟨p, q⟩ ⟨hpq, hEq⟩
      have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have hEq' : discCoreMap4D C_new.disc p.1 = discCoreMap4D C_new.disc q.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
      have hEq_old := (hDP_iff p.1 p.2 q.1 q.2 hne).mp hEq'
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hEq_old
      exact ⟨hpq, hEq_old⟩
  have hOrd_eq : orderedDPSet4D (discCoreMap4D C_new.disc) = orderedDPSet4D (discCoreMap4D C_old.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, huv, hEq⟩; exact ⟨hu, hv, huv, (hDP_iff u hu v hv huv).mp hEq⟩
    · rintro ⟨hu, hv, huv, hEq⟩; exact ⟨hu, hv, huv, (hDP_iff u hu v hv huv).mpr hEq⟩
  have hSum_eq : discSelfInterSignSum orient C_new.disc = discSelfInterSignSum orient C_old.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    change (if h : (orderedDPSet4D (discCoreMap4D C_new.disc)).Finite then _ else 0) =
      (if h : (orderedDPSet4D (discCoreMap4D C_old.disc)).Finite then _ else 0)
    have hfin_old : (orderedDPSet4D (discCoreMap4D C_old.disc)).Finite := by
      refine (hGen_old.dp_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
      rintro ⟨a, b⟩ ⟨ha, hb, hab, hEq⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h => hab (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    have hfin_new : (orderedDPSet4D (discCoreMap4D C_new.disc)).Finite := hOrd_eq ▸ hfin_old
    simp only [hfin_new, hfin_old, ↓reduceDIte]
    congr 1
    refine Finset.sum_bij (fun p _ => p) ?_ ?_ ?_ ?_
    · intro p hp
      exact hfin_old.mem_toFinset.mpr (hOrd_eq ▸ hfin_new.mem_toFinset.mp hp)
    · intro _ _ _ _ h; exact h
    · intro q hq
      exact ⟨q, hfin_new.mem_toFinset.mpr (hOrd_eq.symm ▸ hfin_old.mem_toFinset.mp hq), rfl⟩
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hfin_new.mem_toFinset.mp hp
      exact hSign_eq p.1 hu p.2 hv huv hEq
  exact ⟨hGen_new, hSum_eq⟩

end DPInvariance

/-! ## Section 3 — Unconditional Proof of `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist` -/

section CloseSub3a

set_option maxHeartbeats 800000 in
/-- **Unconditional Proof of 2nd-Level Sublemma `Sub3a` (`P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`)**. -/
theorem p1bStep2V2_sub3a_rodriguesBoundaryTwist :
    P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k t BC
  classical
  let E := (R6 k).extra
  let sp := p1bStep2_terminalStage6Site E t
  let st := E.stage6 sp.1
  let S := st.surface
  let p := sp.2.1
  have hp : p ∈ S.sites.sites := sp.2.2
  -- Step 1: Extract exact integer boundary-twist degree `w : ℤ` and blended collar map `G_bl` from `BC` alone!
  obtain ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D', _ha₁_pos, _ha₁₄, ha₄1, h1R₃, hεbl,
    _hCore_D', _hRng_fr_D', _hGen_D', _hBal_D',
    hGbl_cd, hGbl_core, _hGbl_in, hGbl_out, hGbl_bij, hGbl_Ω⟩ :=
    p1bStep2_bc_orient_and_blend_to_rotW BC
  -- Witness `m_t := w` (depends ONLY on `BC`, NOT on `m` or `TW`)!
  refine ⟨w, fun m hm TW => ?_⟩
  let t' : TW.T6_tw.tower.Terminal := p1bStep2_castTerminal TW.tower_eq.symm t
  let Ψ_tw : Euc4 → M :=
    TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm
  let Φ₀ : Euc4 → M :=
    E.T6.Φ ∘ S.chart ∘ S.sites.outletChart p .second 1 ∘ complexTwoToEuc4CLE_A8.symm
  let h_gauge := TW.h sp.1
  have hh_sm : ∀ x, SmoothAt h_gauge x := TW.h_smooth sp.1
  have hh_cont : Continuous h_gauge := TW.hh sp.1
  have hgen : h_gauge ∘ S.sites.generatingCircle p .second = l4BodyPush_localizedCirclePow w := by
    have h1 := TW.h_gen sp.1 p hp
    rwa [hm] at h1
  -- Step 2: Tower root decomposition `E.T6.tower = Tower.attach r₁ h₁` & Stage-6 containment!
  obtain ⟨r₁, h₁, hAtt_ext⟩ := p1bStep2V2_exists_attach_of_hasLevels5 E.B_levels E.stage6
  have hAtt : E.T6.tower = Tower.attach r₁ h₁ := E.tower_eq.trans hAtt_ext
  have hAdm_att : (Tower.attach r₁ h₁).Admissible := hAtt ▸ E.T6.admissible
  have hAdm_ext : (E.B_tower.extend fun s' => Tower.attach (E.stage6 s')
      (fun o => Tower.terminal ((E.stage6 s').outletCircle o))).Admissible := E.tower_eq ▸ E.T6.admissible
  obtain ⟨i₁, hst_sub_h1, hst_int_sub_h1⟩ :=
    p1bStep2V2_stage6_interiorSupport_sub_child_interiorSupport E.B_levels E.stage6 hAtt_ext hAdm_att sp.1
  have hst_sub_tower : st.support ⊆ E.T6.tower.support := by
    rw [hAtt, Tower.support]
    exact hst_sub_h1.trans ((subset_iUnion (fun i => (h₁ i).support) i₁).trans subset_union_right)
  have hS_sub_W : S.image ⊆ E.T6.W :=
    (st.body.trans hst_sub_tower).trans (subset_union_left.trans E.T6.base_sub)
  have hr1_sub_tower : r₁.surface.image ⊆ E.T6.tower.support := by
    rw [hAtt, Tower.support]; exact r₁.body.trans subset_union_left
  have hr1_sub_W : r₁.surface.image ⊆ E.T6.W :=
    hr1_sub_tower.trans (subset_union_left.trans E.T6.base_sub)
  have hRest_sub_tower : p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1 ⊆ E.T6.tower.support := by
    rw [E.tower_eq]; exact p1bStep2V2_extend_restSupport_sub_extend_support E.B_tower E.stage6 sp.1
  have hRest_sub_W : p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1 ⊆ E.T6.W :=
    hRest_sub_tower.trans (subset_union_left.trans E.T6.base_sub)
  -- Step 3: Open tubular neighborhood `O` of `S.sites.zeroSection` & twisted outlet local diffeomorphism!
  obtain ⟨O, hO_open, hZ_O, hO_diffeo, hO_W⟩ :=
    p1bStep2_framedSurface_openTubular S E.T6.openW hS_sub_W
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hd_c0, hd_c1, hR_c1, hε_c0,
    hAnn_U_col, hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep2_twisted_outlet_localDiffeo TW t'
  -- Step 4: Translate `TW.outlet_germ` to `Euc4` coordinates and extract germ annulus `(d_g, R_g, ε_g)`!
  have hBdy_t' : TW.T6_tw.tower.terminalBoundary t' = S.outgoingBoundary (sp.2, .second) := by
    rw [p1bStep2_castTerminal_boundary TW.tower_eq.symm t]
    exact p1bStep2_terminalBoundary_eq_stage6_outgoing E t
  have hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (E.T6.Φ ∘ S.chart ∘ swarmNormalGauge h_gauge hh_cont ∘ S.sites.outletChart p .second 1 ∘
        complexTwoToEuc4CLE_A8.symm) := by
    obtain ⟨U, hU_o, hAtt_U, hU_eq⟩ := mem_nhdsSet_iff_exists.mp (TW.outlet_germ sp.1 sp.2)
    refine mem_nhdsSet_iff_exists.mpr ⟨complexTwoToEuc4CLE_A8.symm ⁻¹' U,
      hU_o.preimage complexTwoToEuc4CLE_A8.symm.continuous, ?_, fun q hq => ?_⟩
    · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      have hnorm : ‖complexToEuc2CLE_A8.symm u‖ = 1 := by
        rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu
      apply hAtt_U
      refine ⟨⟨complexToEuc2CLE_A8.symm u, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
      change (complexToEuc2CLE_A8.symm u, (0 : ℂ)) = complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0))
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    · change (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) q = _
      rw [hBdy_t']
      exact hU_eq hq
  obtain ⟨d_g, R_g, ε_g, hd_g0, hd_g1, hR_g1, hε_g0, hGerm_ann⟩ :=
    p1bStep2V2_germ_nhdsSet_annulus hGerm_tw
  -- Step 5: Compactness radii `δ_O` (clearance + `O` + `Ω_star` + `restSupport`) and `δ_in` (disjoint from `K_in`)!
  have hTor_on_zero : ∀ θ : unitCircle,
      S.sites.torusInclusion p (1, θ) ∈ S.sites.interior := fun θ =>
    S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles hp .second θ)
  have hTor_zero_O : ∀ θ : unitCircle, (S.sites.torusInclusion p (circleParam 0, θ), (0 : ℂ)) ∈ O := fun θ => by
    rw [circleParam_zero]; exact hZ_O ⟨(hTor_on_zero θ).1, rfl⟩
  have hBdy_eq_BC : ∀ θ : unitCircle,
      E.T6.Φ (S.chart (S.sites.torusInclusion p (1, θ), (0 : ℂ))) =
        discCoreMap4D BC.C.disc (complexToEuc2CLE_A8 θ.val) := by
    intro θ
    set u_θ := complexToEuc2CLE_A8 θ.val
    have hu_θ : ‖u_θ‖ = 1 := by
      rw [show ‖u_θ‖ = ‖θ.val‖ from complexToEuc2CLE_A8_norm θ.val, unitSphere.unit]
    have hcm := BC.collar_match u_θ (by linarith [BC.hd_lt1]) (by linarith [BC.hR_gt1])
    change discCoreMap4D BC.C.disc u_θ = _ at hcm
    rw [hcm]; dsimp only [Function.comp_apply]
    rw [p1bStep2_terminalBoundary_eq_stage6_outgoing E t, FramedSurface.outgoingBoundary_eq]
    have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u_θ, 0)) = circleInPlane θ := by
      apply Prod.ext
      · change complexToEuc2CLE_A8.symm u_θ = θ.val; simp [u_θ]
      · simp [complexTwoToEuc4CLE_A8, circleInPlane]
    rw [h0, Function.comp_apply, S.sites.outletChart_on_circle]
    rfl
  -- Open clearance target `U_M` around the boundary circle:
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hCol_L_cl : IsClosed (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) :=
    ((isCompact_range E.T6.collar.isEmbedding.continuous).union
      (E.T6.compactL.image_of_continuousOn
        (E.T6.smooth.continuousOn.mono (subset_union_right.trans E.T6.base_sub)))).isClosed
  have hDual_cl : IsClosed (range (D.Q.dual k).framing) :=
    (isCompact_range (D.Q.dual k).framing.continuous).isClosed
  have hR1_cl : IsClosed (E.T6.Φ '' r₁.surface.image) :=
    (r₁.surface.isCompact_image.image_of_continuousOn
      (E.T6.smooth.continuousOn.mono hr1_sub_W)).isClosed
  have hRest_cl : IsClosed (E.T6.Φ '' p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1) :=
    ((p1bStep2_extend_restSupport_isCompact E.B_tower E.stage6 sp.1).image_of_continuousOn
      (E.T6.smooth.continuousOn.mono hRest_sub_W)).isClosed
  let U_M : Set M :=
    BC.Ω_star ∩ (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L)ᶜ ∩
      (range (D.Q.dual k).framing)ᶜ ∩ (E.T6.Φ '' r₁.surface.image)ᶜ
  have hUM_open : IsOpen U_M :=
    ((BC.Ω_open.inter hCol_L_cl.isOpen_compl).inter hDual_cl.isOpen_compl).inter hR1_cl.isOpen_compl
  have hΦS_cont : ContinuousOn (E.T6.Φ ∘ S.chart) O :=
    E.T6.smooth.continuousOn.comp hO_diffeo.cont (fun _ hx => hO_W (mem_image_of_mem _ hx))
  have hQ1_open : IsOpen (O ∩ (E.T6.Φ ∘ S.chart) ⁻¹' U_M) :=
    hΦS_cont.isOpen_inter_preimage hO_open hUM_open
  obtain ⟨δ_1, hδ1_pos, hδ1_lt, hδ1_prop⟩ :=
    p1bStep2V2_torusTube_exists_delta S hp isCompact_univ hQ1_open fun θ _ => by
      have hO_mem : (S.sites.torusInclusion p (1, θ), (0 : ℂ)) ∈ O :=
        hZ_O ⟨(hTor_on_zero θ).1, rfl⟩
      have hS_pt : S.chart (S.sites.torusInclusion p (1, θ), (0 : ℂ)) =
          S.parametrization (S.sites.torusInclusion p (1, θ)) := rfl
      have hin_h1 : S.parametrization (S.sites.torusInclusion p (1, θ)) ∈ (h₁ i₁).support :=
        hst_sub_h1 (st.body (S.mapsTo_image (hTor_on_zero θ).1))
      refine ⟨hO_mem, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · change E.T6.Φ (S.chart (S.sites.torusInclusion p (1, θ), 0)) ∈ BC.Ω_star
        rw [hBdy_eq_BC θ]
        set u_θ := complexToEuc2CLE_A8 θ.val
        have hu_θ : ‖u_θ‖ = 1 := by
          rw [show ‖u_θ‖ = ‖θ.val‖ from complexToEuc2CLE_A8_norm θ.val, unitSphere.unit]
        exact BC.framing_sub_Ω ⟨(⟨u_θ, mem_closedBall_zero_iff.mpr hu_θ.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩),
          (discCoreMap4D_eq_core BC.C.disc ⟨u_θ, mem_closedBall_zero_iff.mpr hu_θ.le⟩).symm⟩
      · change E.T6.Φ (S.chart _) ∉ _
        rw [hS_pt]
        exact disjoint_right.mp ((R6 k).collar_L_disj_higher r₁ h₁ hAtt i₁) ⟨_, hin_h1, rfl⟩
      · change E.T6.Φ (S.chart _) ∉ _
        rw [hS_pt]
        exact disjoint_right.mp (E.dual_higher_clear r₁ h₁ hAtt i₁) ⟨_, hin_h1, rfl⟩
      · change E.T6.Φ (S.chart _) ∉ _
        rw [hS_pt]
        rintro ⟨y, hy_r1, hy_eq⟩
        have hy_same : S.parametrization (S.sites.torusInclusion p (1, θ)) = y :=
          E.T6.injective (hS_sub_W (S.mapsTo_image (hTor_on_zero θ).1)) (hr1_sub_W hy_r1) hy_eq.symm
        have hin_int : S.parametrization (S.sites.torusInclusion p (1, θ)) ∈ (h₁ i₁).interiorSupport := by
          apply hst_int_sub_h1
          rw [Tower.singleStage_interiorSupport]
          apply st.surface_interior_subset
          rw [FramedSurface.interiorImage_eq_image]
          exact mem_image_of_mem _ (hTor_on_zero θ)
        rw [hy_same] at hin_int
        exact disjoint_left.mp (hAdm_att.interior_disjoint i₁) hin_int (r₁.body hy_r1)
  -- Arc clearance from `E.T6.Φ '' p1bStep2_extend_restSupport`:
  let Arc_θ : Set unitCircle := circleParam '' Icc (3 / 16 : ℝ) (5 / 16)
  have hArc_cpt : IsCompact Arc_θ := isCompact_Icc.image continuous_circleParam
  have hQ2_open : IsOpen (O ∩ (E.T6.Φ ∘ S.chart) ⁻¹'
      (E.T6.Φ '' p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1)ᶜ) :=
    hΦS_cont.isOpen_inter_preimage hO_open hRest_cl.isOpen_compl
  obtain ⟨δ_2, hδ2_pos, _hδ2_lt, hδ2_prop⟩ :=
    p1bStep2V2_torusTube_exists_delta S hp hArc_cpt hQ2_open fun θ hθ => by
      have hO_mem : (S.sites.torusInclusion p (1, θ), (0 : ℂ)) ∈ O :=
        hZ_O ⟨(hTor_on_zero θ).1, rfl⟩
      have hθ_ne1 : θ ≠ 1 := by
        obtain ⟨τ, hτ, rfl⟩ := hθ
        intro h1
        rw [← circleParam_zero] at h1
        have hclose : |τ - 0| < 1 := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have h0 := (circleParam_eq_of_close hclose).mp h1
        linarith [hτ.1]
      refine ⟨hO_mem, ?_⟩
      change E.T6.Φ (S.parametrization (S.sites.torusInclusion p (1, θ))) ∉ _
      rintro ⟨y, hy_rest, hy_eq⟩
      have hy_same : S.parametrization (S.sites.torusInclusion p (1, θ)) = y :=
        E.T6.injective (hS_sub_W (S.mapsTo_image (hTor_on_zero θ).1)) (hRest_sub_W hy_rest) hy_eq.symm
      rw [← hy_same] at hy_rest
      exact p1bStep2_extend_restSupport_not_mem_second_circle E.B_tower E.stage6 hAdm_ext sp.1 sp.2 θ hθ_ne1 hy_rest
  let δ_O : ℝ := min δ_1 δ_2
  have hδO_pos : 0 < δ_O := lt_min hδ1_pos hδ2_pos
  have hδO_lt : δ_O < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) hδ1_lt
  -- Strict double-point radius `r_dp` of `BC.C`:
  obtain ⟨r_dp, hrdp_pos, hrdp_lt1, hrdp_bound⟩ := p1bStep2V2_exists_dp_radius BC.generic
  -- Define `r_lo` and `a₅`:
  let r_lo : ℝ := max (max (max a₄ r_dp) (1 - δ_O / 4)) (7 / 8)
  have hrlo_lt1 : r_lo < 1 :=
    max_lt (max_lt (max_lt ha₄1 hrdp_lt1) (by linarith)) (by norm_num)
  have hrlo_ge78 : (7 / 8 : ℝ) ≤ r_lo := le_max_right _ _
  have hrlo_pos : 0 < r_lo := by linarith
  have hrlo_ge_a4 : a₄ ≤ r_lo := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrlo_ge_dp : r_dp ≤ r_lo := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrlo_ge_dO : 1 - δ_O / 4 ≤ r_lo := (le_max_right _ _).trans (le_max_left _ _)
  let a₅ : ℝ := (r_lo + 1) / 2
  have hrlo_lt_a5 : r_lo < a₅ := by dsimp [a₅]; linarith
  have ha5_lt1 : a₅ < 1 := by dsimp [a₅]; linarith
  -- Compact inner core `K_in := discCoreMap4D BC.C.disc '' closedBall 0 a₅` & separation radius `δ_in`:
  let K_in : Set M := discCoreMap4D BC.C.disc '' Metric.closedBall 0 a₅
  have hBC_core_cont : Continuous (discCoreMap4D BC.C.disc) :=
    BC.C.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hKin_cl : IsClosed K_in :=
    ((isCompact_closedBall (0 : Euc2) a₅).image hBC_core_cont).isClosed
  have hQ3_open : IsOpen (O ∩ (E.T6.Φ ∘ S.chart) ⁻¹' K_inᶜ) :=
    hΦS_cont.isOpen_inter_preimage hO_open hKin_cl.isOpen_compl
  obtain ⟨δ_in0, hδin0_pos, _hδin0_lt, hδin0_prop⟩ :=
    p1bStep2V2_torusTube_exists_delta S hp isCompact_univ hQ3_open fun θ _ => by
      refine ⟨hZ_O ⟨(hTor_on_zero θ).1, rfl⟩, ?_⟩
      change E.T6.Φ (S.chart (S.sites.torusInclusion p (1, θ), 0)) ∉ K_in
      rw [hBdy_eq_BC θ]
      rintro ⟨u, hu_a5, hu_eq⟩
      set u_θ := complexToEuc2CLE_A8 θ.val
      have hu_θ : ‖u_θ‖ = 1 := by
        rw [show ‖u_θ‖ = ‖θ.val‖ from complexToEuc2CLE_A8_norm θ.val, unitSphere.unit]
      have hu_lt1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu_a5).trans_lt ha5_lt1
      have hne : u ≠ u_θ := fun h => by rw [h, hu_θ] at hu_lt1; exact lt_irrefl 1 hu_lt1
      have hopen := BC.generic.dp_open u (mem_closedBall_zero_iff.mpr hu_lt1.le)
        u_θ (mem_closedBall_zero_iff.mpr hu_θ.le) hne hu_eq
      linarith [hopen.2]
  let δ_in : ℝ := min δ_in0 (δ_O / 4)
  have hδin_pos : 0 < δ_in := lt_min hδin0_pos (by linarith)
  have hδin_le_dO : δ_in ≤ δ_O / 4 := min_le_right _ _
  -- Step 6: Define Rodrigues parameters `s_b, s_a, r_hi, R_1, R_2, ρ` and check all bounds!
  let s_b : ℝ := min ((1 - a₅) / 2) (δ_in / 2)
  let s_a : ℝ := s_b / 2
  let r_hi : ℝ := 1 + s_a / 2
  let R_1 : ℝ := 1 + s_a / 4
  let R_2 : ℝ := 1 + 3 * s_a / 8
  let ρ : ℝ := min (ε_bl / 2) (δ_O / 4)
  have hsb_pos : 0 < s_b := lt_min (by linarith) (by linarith)
  have hsa_pos : 0 < s_a := by dsimp [s_a]; linarith
  have hab : s_a < s_b := by dsimp [s_a]; linarith
  have hsb_le_in : s_b ≤ δ_in / 2 := min_le_right _ _
  have hsb_le_a5 : s_b ≤ (1 - a₅) / 2 := min_le_left _ _
  have hsb_lt_q : s_b < 1 / 4 := by linarith
  have hsa_lt_half : s_a < 1 / 2 := by linarith
  have ha5_lt_1sb : a₅ < 1 - s_b := by linarith
  have hrlo_lt_1sb : r_lo < 1 - s_b := hrlo_lt_a5.trans ha5_lt_1sb
  have h1sb_lt_1sa : 1 - s_b < 1 - s_a := by linarith
  have h1sa_lt_1 : 1 - s_a < 1 := by linarith
  have h1_lt_R1 : 1 < R_1 := by dsimp [R_1]; linarith
  have hR1_lt_R2 : R_1 < R_2 := by dsimp [R_1, R_2]; linarith
  have hR2_lt_rhi : R_2 < r_hi := by dsimp [R_2, r_hi]; linarith
  have hρ_pos : 0 < ρ := lt_min (half_pos hεbl) (by linarith)
  have hρ_lt_ebl : ρ < ε_bl := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεbl)
  have hρ_le_dO4 : ρ ≤ δ_O / 4 := min_le_right _ _
  have hMax_lt_dO : max |1 - r_lo| |1 - r_hi| + ρ < δ_O := by
    have h1 : |1 - r_lo| ≤ δ_O / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |1 - r_hi| ≤ δ_O / 4 := by
      rw [show 1 - r_hi = -(s_a / 2) by dsimp [r_hi]; ring, abs_neg,
        abs_of_pos (half_pos hsa_pos)]
      dsimp [s_a]; linarith
    have h3 : max |1 - r_lo| |1 - r_hi| ≤ δ_O / 4 := max_le h1 h2
    linarith
  have hSmall_q : max |1 - r_lo| |1 - r_hi| + ρ ≤ 1 / 4 := by linarith
  -- Every point `z : Euc4` with `r_lo < ‖z.1‖ < r_hi` lands in `O ∩ (E.T6.Φ ∘ S.chart) ⁻¹' U_M`:
  have hRod_in_Q1 : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ z ∈ O ∩ (E.T6.Φ ∘ S.chart) ⁻¹' U_M := by
    intro z h1 h2
    obtain ⟨hc1, hc2⟩ := p1bStep2V2_rodCoords_bounds w s_a s_b hρ_pos z
    have habs : |1 - ‖(euc4ToEuc2Prod z).1‖| ≤ max |1 - r_lo| |1 - r_hi| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (1 - r_hi), le_max_right |1 - r_lo| |1 - r_hi|]
      · linarith [le_abs_self (1 - r_lo), le_max_left |1 - r_lo| |1 - r_hi|]
    exact hδ1_prop _ _ _ (lt_of_lt_of_le (hc1.trans_le (by linarith))
      (le_of_lt (hMax_lt_dO.trans_le (min_le_left _ _)))) trivial
      (lt_of_lt_of_le (hc2.trans_le (by linarith))
        (le_of_lt (hMax_lt_dO.trans_le (min_le_left _ _))))
  have hInO_rod : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ z ∈ O :=
    fun z h1 h2 => (hRod_in_Q1 z h1 h2).1
  have hRod_arc_rest : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < r_hi →
      radialDirection (complexToEuc2CLE_A8.symm u) ∈ Arc_θ →
      p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) ∉
        E.T6.Φ '' p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1 := by
    intro u h1 h2 harc
    obtain ⟨hc1, hc2⟩ := p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u
    have habs : |1 - ‖u‖| < δ_2 := by
      have hle : |1 - ‖u‖| ≤ max |1 - r_lo| |1 - r_hi| := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le (1 - r_hi), le_max_right |1 - r_lo| |1 - r_hi|]
        · linarith [le_abs_self (1 - r_lo), le_max_left |1 - r_lo| |1 - r_hi|]
      have hdO_le : δ_O ≤ δ_2 := min_le_right _ _
      linarith
    exact (hδ2_prop _ _ _ (hc1.trans_lt habs) harc (hc2.trans_lt habs)).2
  have hRod_not_Kin : ∀ u : Euc2, 1 - s_b ≤ ‖u‖ → ‖u‖ ≤ 1 →
      p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) ∉ K_in := by
    intro u h1 h2
    obtain ⟨hc1, hc2⟩ := p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u
    have habs : |1 - ‖u‖| < δ_in0 := by
      rw [abs_of_nonneg (by linarith)]
      have hle : δ_in ≤ δ_in0 := min_le_left _ _
      linarith
    exact (hδin0_prop _ _ _ (hc1.trans_lt habs) trivial (hc2.trans_lt habs)).2
  -- Smoothness & regularity of `rodSurfaceMap` on `{r_lo < ‖u‖ < r_hi}`:
  obtain ⟨hRod_cd, hRod_reg⟩ := p1bStep2V2_rodSurfaceMap_smooth_and_reg S E.T6.openW E.T6.smooth
    E.T6.regular hO_open hO_diffeo hO_W hp w hρ_pos hrlo_pos (by linarith) hSmall_q hInO_rod
  -- Step 7: Build globally smooth `G_glob : Euc4 → M` by gluing `G_in` and `G_out`!
  let G_in : Euc4 → M := fun z =>
    G_bl (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2))
  let G_out : Euc4 → M := fun z =>
    p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ
      (euc2ProdToEuc4 (p1bStep2V2_clampRad R_1 R_2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hOverlap : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b →
      G_in z = G_out z := by
    intro z h1 h2
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (hrlo_pos.trans h1)
    have hcl : p1bStep2V2_clampRad R_1 R_2 u = u :=
      p1bStep2V2_clampRad_eq_id hR1_lt_R2 hu_ne (by linarith)
    have hvb : ‖p1bStep2_euc2BallDiffeo 0 ρ v‖ < ε_bl := by
      have hlt : ‖p1bStep2_euc2BallDiffeo 0 ρ v‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using p1bStep2_euc2BallDiffeo_mem_ball 0 hρ_pos v
      exact hlt.trans hρ_lt_ebl
    dsimp only [G_in, G_out]
    rw [hcl, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hGbl_out u (p1bStep2_euc2BallDiffeo 0 ρ v) (hrlo_ge_a4.trans h1.le) (by linarith) hvb]
    dsimp only [p1bStep2V2_rodSurfaceMap, Function.comp_apply]
    rw [p1bStep2V2_rodBundleMap_eq_untwisted_of_le S.sites p w hab z h2.le]
    exact congrArg (E.T6.Φ ∘ S.chart ∘ S.sites.outletChart p .second 1)
      (Prod.ext (by simp [complexTwoToEuc4CLE_A8, u]) (by simp [complexTwoToEuc4CLE_A8, u, v]))
  let G_glob : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b then G_in z else G_out z
  have hGlob_eq_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b → G_glob z = G_in z :=
    fun z h => by simp [G_glob, h]
  have hGlob_eq_out : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → G_glob z = G_out z := by
    intro z h
    dsimp only [G_glob]
    split_ifs with hlt
    · exact hOverlap z h hlt
    · rfl
  have hGlob_eq_rod : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ R_1 →
      G_glob z = p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ z := by
    intro z h1 h2
    rw [hGlob_eq_out z h1]
    dsimp only [G_out]
    rw [p1bStep2V2_clampRad_eq_id hR1_lt_R2 (norm_pos_iff.mp (hrlo_pos.trans h1)) h2,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_in
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b} := by
    let φ_in : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)
    have hφ_cd : ContDiff ℝ ∞ φ_in :=
      contDiff_euc2ProdToEuc4.comp
        ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
          ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
    exact hGbl_cd.comp hφ_cd.contMDiff.contMDiffOn fun z hz => by
      change ‖(euc4ToEuc2Prod (φ_in z)).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod (φ_in z)).2‖ < ε_bl
      dsimp only [φ_in]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hvb : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using
          p1bStep2_euc2BallDiffeo_mem_ball 0 hρ_pos (euc4ToEuc2Prod z).2
      exact ⟨by linarith [mem_ofPred_eq.mp hz], hvb.trans hρ_lt_ebl⟩
  have hGout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_out
      {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} := by
    let φ_out : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 (p1bStep2V2_clampRad R_1 R_2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hφ_cd : ContDiffOn ℝ ∞ φ_out {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} :=
      contDiff_euc2ProdToEuc4.comp_contDiffOn
        (((p1bStep2V2_clampRad_contDiffOn (R_1 := R_1) (R_2 := R_2)).comp
            (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
            fun z hz => norm_pos_iff.mp (hrlo_pos.trans hz)).prodMk
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn)
    exact hRod_cd.comp hφ_cd.contMDiffOn fun z hz => by
      change r_lo < ‖(euc4ToEuc2Prod (φ_out z)).1‖ ∧ ‖(euc4ToEuc2Prod (φ_out z)).1‖ < r_hi
      dsimp only [φ_out]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hb := p1bStep2V2_clampRad_norm_bounds (by linarith : 0 < R_1) hR1_lt_R2
        (norm_pos_iff.mp (hrlo_pos.trans hz))
      exact ⟨lt_of_lt_of_le (lt_min hz (by linarith)) hb.1, hb.2.trans_lt hR2_lt_rhi⟩
  have hGlob_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_glob := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b
    · have hU_in : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
      exact (hGin_cd.contMDiffAt (hU_in.mem_nhds hlt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_in.mem_nhds hlt) fun q hq => hGlob_eq_in q hq)
    · have hgt : r_lo < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le hrlo_lt_1sb (le_of_not_gt hlt)
      have hU_out : IsOpen {q : Euc4 | r_lo < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
      exact (hGout_cd.contMDiffAt (hU_out.mem_nhds hgt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_out.mem_nhds hgt) fun q hq => hGlob_eq_out q hq)
  -- Step 8: Build `C : SmoothCap4D b` via `p1bStep2_smoothCap_of_global_extMap` with `d_i := a₅`!
  have hGlob_bij : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob) (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    set z₀ := euc2ProdToEuc4 (u, 0)
    by_cases hlt : ‖u‖ < 1 - s_b
    · let φ_in : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)
      have hU_in : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
      have hφ_z₀ : φ_in z₀ = z₀ := by
        simp [φ_in, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
      have hEq_ev : (chartAt Euc4 (G_glob z₀) ∘ G_glob) =ᶠ[𝓝 z₀]
          (chartAt Euc4 (G_bl z₀) ∘ G_bl) ∘ φ_in := by
        have hg0 : G_glob z₀ = G_bl z₀ := by
          rw [hGlob_eq_in z₀ (by simpa [z₀] using hlt)]; exact congrArg G_bl hφ_z₀
        rw [hg0]
        exact Filter.eventually_of_mem (hU_in.mem_nhds (by simpa [z₀] using hlt)) fun q hq =>
          congrArg (chartAt Euc4 (G_bl z₀)) (hGlob_eq_in q hq)
      rw [hEq_ev.fderiv_eq]
      have hUbl_o : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} :=
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod)) continuous_const)
      have hGbl_diff : DifferentiableAt ℝ (chartAt Euc4 (G_bl z₀) ∘ G_bl) (φ_in z₀) := by
        rw [hφ_z₀]
        exact (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (mem_chart_source Euc4 _))).comp z₀
            (hGbl_cd.contMDiffAt (hUbl_o.mem_nhds ⟨by simpa [z₀] using hlt.trans (by linarith),
              by simpa [z₀] using hεbl⟩)))).differentiableAt (by simp)
      let L_in : Euc4 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
          (((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).prod
            (ρ • ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)))
      have hφ_fd : HasFDerivAt φ_in L_in z₀ := by
        have h1 : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).1)
            ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap) z₀ :=
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt
        have h2a : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ)
            (ρ • ContinuousLinearMap.id ℝ Euc2) (euc4ToEuc2Prod z₀).2 := by
          rw [show (euc4ToEuc2Prod z₀).2 = 0 by simp [z₀], ← p1bStep2_euc2BallDiffeo_fderiv_zero ρ]
          exact ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0).hasFDerivAt
        have h2 : HasFDerivAt (fun q : Euc4 => p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod q).2)
            (ρ • ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)) z₀ := by
          have hc := h2a.comp z₀
            ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt
          exact hc.congr_fderiv (by ext x; simp)
        exact euc2ProdToEuc4CLE_A8.hasFDerivAt.comp z₀ (h1.prodMk h2)
      have hLin_bij : Function.Bijective L_in := by
        refine ⟨fun x y hxy => ?_, fun y =>
          ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, ρ⁻¹ • (euc4ToEuc2Prod y).2), ?_⟩⟩
        · have h1 := euc2ProdToEuc4CLE_A8.injective hxy
          have hfst := congrArg Prod.fst h1; have hsnd := congrArg Prod.snd h1
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply] at hfst hsnd
          have hsnd' := smul_right_injective Euc2 hρ_pos.ne' hsnd
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
          exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd')
        · simp [L_in, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ_pos.ne',
            euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [(hGbl_diff.hasFDerivAt.comp z₀ hφ_fd).fderiv, hφ_z₀]
      exact (hGbl_bij u (hlt.trans (by linarith))).comp hLin_bij
    · have hgt : r_lo < ‖u‖ := lt_of_lt_of_le hrlo_lt_1sb (le_of_not_gt hlt)
      have hlt_R1 : ‖u‖ < R_1 := (mem_closedBall_zero_iff.mp hu).trans_lt h1_lt_R1
      have hU_ann : IsOpen {q : Euc4 | r_lo < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_1} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const)
      have hEq_ev : (chartAt Euc4 (G_glob z₀) ∘ G_glob) =ᶠ[𝓝 z₀]
          (chartAt Euc4 (p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ z₀) ∘
            p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ) := by
        rw [hGlob_eq_rod z₀ (by simpa [z₀] using hgt) (by simpa [z₀] using hlt_R1.le)]
        exact Filter.eventually_of_mem
          (hU_ann.mem_nhds ⟨by simpa [z₀] using hgt, by simpa [z₀] using hlt_R1⟩)
          fun q hq => congrArg _ (hGlob_eq_rod q hq.1 hq.2.le)
      rw [hEq_ev.fderiv_eq]
      exact hRod_reg u hgt (hlt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi))
  have hRod_core_inj : InjOn (fun u : Euc2 =>
      p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | r_lo < ‖u‖ ∧ ‖u‖ < r_hi} := by
    have hB_inj := p1bStep2V2_rodBundleMap_core_injOn S.sites hp w hsa_pos hab hsa_lt_half
      (show 1 - r_lo < 1 / 4 by linarith) (ρ := ρ)
    intro u₁ hu₁ u₂ hu₂ hEq
    have hO1 := hInO_rod (euc2ProdToEuc4 (u₁, 0)) (by simpa using hu₁.1) (by simpa using hu₁.2)
    have hO2 := hInO_rod (euc2ProdToEuc4 (u₂, 0)) (by simpa using hu₂.1) (by simpa using hu₂.2)
    have hch := E.T6.injective (hO_W ⟨_, hO1, rfl⟩) (hO_W ⟨_, hO2, rfl⟩) hEq
    have hbd := hO_diffeo.injOn hO1 hO2 hch
    exact hB_inj ⟨by linarith [hu₁.1], hu₁.2⟩ ⟨by linarith [hu₂.1], hu₂.2⟩ hbd
  have hGlob_ann_inj : InjOn (fun u : Euc2 => G_glob (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | a₅ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only at hEq
    rw [hGlob_eq_rod (euc2ProdToEuc4 (u₁, 0)) (by simpa using hrlo_lt_a5.trans_le hu₁.1)
          (by simpa using hu₁.2.trans h1_lt_R1.le),
        hGlob_eq_rod (euc2ProdToEuc4 (u₂, 0)) (by simpa using hrlo_lt_a5.trans_le hu₂.1)
          (by simpa using hu₂.2.trans h1_lt_R1.le)] at hEq
    exact hRod_core_inj ⟨hrlo_lt_a5.trans_le hu₁.1, hu₁.2.trans_lt (by linarith)⟩
      ⟨hrlo_lt_a5.trans_le hu₂.1, hu₂.2.trans_lt (by linarith)⟩ hEq
  have hGlob_in_disj_bdy : ∀ u : Euc2, ‖u‖ ≤ a₅ →
      G_glob (euc2ProdToEuc4 (u, 0)) ∉
        (fun x : Euc2 => G_glob (euc2ProdToEuc4 (x, 0))) '' Metric.sphere 0 1 := by
    intro u hu
    rintro ⟨x, hx, hEq⟩
    dsimp only at hEq
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hGlob_eq_rod (euc2ProdToEuc4 (x, 0)) (by simpa [hx1] using hrlo_lt1) (by simpa [hx1] using h1_lt_R1.le),
        hGlob_eq_in (euc2ProdToEuc4 (u, 0)) (by simpa using hu.trans_lt ha5_lt_1sb)] at hEq
    have hin : G_in (euc2ProdToEuc4 (u, 0)) ∈ K_in := by
      refine ⟨u, mem_closedBall_zero_iff.mpr hu, ?_⟩
      dsimp only [G_in]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
      exact (hGbl_core u (by linarith)).symm
    exact hRod_not_Kin x (by linarith) hx1.le (hEq ▸ hin)
  have hGlob_Ω_core : (fun u : Euc2 => G_glob (euc2ProdToEuc4 (u, 0))) '' ClosedD2 ⊆ BC.Ω_star := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    by_cases hlt : ‖u‖ < 1 - s_b
    · rw [hGlob_eq_in (euc2ProdToEuc4 (u, 0)) (by simpa using hlt)]
      dsimp only [G_in]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
      exact hGbl_Ω u 0 hu1 (by simpa using hεbl)
    · rw [hGlob_eq_rod (euc2ProdToEuc4 (u, 0)) (by simpa using hrlo_lt_1sb.trans_le (le_of_not_gt hlt))
        (by simpa using hu1.trans h1_lt_R1.le)]
      exact (hRod_in_Q1 (euc2ProdToEuc4 (u, 0))
        (by simpa using hrlo_lt_1sb.trans_le (le_of_not_gt hlt))
        (by simpa using hu1.trans_lt (by linarith))).2.1.1.1
  obtain ⟨ρ_th, b_new, C_new, hρth_pos, _hρth_le1, hC_ext, hC_fr_Ω⟩ :=
    p1bStep2_smoothCap_of_global_extMap G_glob hGlob_cd ha5_lt1 hGlob_bij hGlob_ann_inj
      hGlob_in_disj_bdy BC.Ω_open BC.Ω_disj_obs hGlob_Ω_core
  -- Handy core equality lemmas for `C_new`:
  have hC_core_in : ∀ u : Euc2, ‖u‖ < 1 - s_b →
      discCoreMap4D C_new.disc u = discCoreMap4D BC.C.disc u := fun u hu => by
    change C_new.disc.extMap (euc2ProdToEuc4 (u, 0)) = _
    rw [hC_ext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, hGlob_eq_in _ (by simpa using hu)]
    dsimp only [G_in]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero]
    exact hGbl_core u (by linarith)
  have hC_core_rod : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ ≤ R_1 →
      discCoreMap4D C_new.disc u =
        p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) := fun u h1 h2 => by
    change C_new.disc.extMap (euc2ProdToEuc4 (u, 0)) = _
    rw [hC_ext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact hGlob_eq_rod (euc2ProdToEuc4 (u, 0)) (by simpa using h1) (by simpa using h2)
  have hC_core_le_1sb : ∀ u : Euc2, ‖u‖ ≤ 1 - s_b →
      discCoreMap4D C_new.disc u = discCoreMap4D BC.C.disc u := by
    intro u hu
    by_cases hlt : ‖u‖ < 1 - s_b
    · exact hC_core_in u hlt
    · have heq : ‖u‖ = 1 - s_b := le_antisymm hu (le_of_not_gt hlt)
      rw [hC_core_rod u (by linarith) (by linarith)]
      dsimp only [p1bStep2V2_rodSurfaceMap]
      rw [p1bStep2V2_rodBundleMap_eq_untwisted_of_le S.sites p w hab _ (by simpa using hu),
        euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, map_zero]
      have h1 := hGbl_out u 0 (by linarith) (by linarith) (by simpa using hεbl)
      rw [map_zero] at h1
      rw [← hGbl_core u (by linarith), h1]
      exact congrArg (E.T6.Φ ∘ S.chart ∘ S.sites.outletChart p .second 1)
        (Prod.ext (by simp [complexTwoToEuc4CLE_A8]) (by simp [complexTwoToEuc4CLE_A8]))
  have hC_core_off_arc : ∀ u : Euc2, ‖u‖ < 1 →
      radialDirection (complexToEuc2CLE_A8.symm u) ∉ Arc_θ →
      discCoreMap4D C_new.disc u = discCoreMap4D BC.C.disc u := by
    intro u hu1 hoff
    by_cases hle : ‖u‖ ≤ 1 - s_b
    · exact hC_core_le_1sb u hle
    · push Not at hle
      rw [hC_core_rod u (hrlo_lt_1sb.trans hle) (hu1.le.trans h1_lt_R1.le)]
      dsimp only [p1bStep2V2_rodSurfaceMap]
      rw [p1bStep2V2_rodBundleMap_core_eq_untwisted_off_arc S.sites p w s_a s_b ρ u hoff]
      have h1 := hGbl_out u 0 (hrlo_ge_a4.trans (hrlo_lt_1sb.trans hle).le)
        (hu1.trans h1R₃) (by simpa using hεbl)
      rw [map_zero] at h1
      rw [← hGbl_core u (hu1.trans h1R₃), h1]
      exact congrArg (E.T6.Φ ∘ S.chart ∘ S.sites.outletChart p .second 1)
        (Prod.ext (by simp [complexTwoToEuc4CLE_A8]) (by simp [complexTwoToEuc4CLE_A8]))
  -- Step 9: Collar matching on `{d_min < ‖u‖ < R_max}`, exact unit normal block & null-winding angle lift `θ`!
  let d_min : ℝ := max (max (1 - s_a) d_c) d_g
  let R_max : ℝ := min (min R_1 R_c) R_g
  have hdmin_pos : 0 < d_min := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hdmin_lt1 : d_min < 1 := max_lt (max_lt h1sa_lt_1 hd_c1) hd_g1
  have hRmax_gt1 : 1 < R_max := lt_min (lt_min h1_lt_R1 hR_c1) hR_g1
  have hCol_match_min : ∀ u : Euc2, d_min < ‖u‖ → ‖u‖ < R_max →
      C_new.disc.extMap (euc2ProdToEuc4 (u, 0)) = Ψ_tw (euc2ProdToEuc4 (u, 0)) := by
    intro u h1 h2
    have h1sa : 1 - s_a ≤ ‖u‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1.le
    have hleR1 : ‖u‖ ≤ R_1 := h2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdg : d_g < ‖u‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hRg : ‖u‖ < R_g := lt_of_lt_of_le h2 (min_le_right _ _)
    change discCoreMap4D C_new.disc u = _
    rw [hC_core_rod u (by linarith) hleR1]
    dsimp only [p1bStep2V2_rodSurfaceMap]
    rw [p1bStep2V2_rodBundleMap_core_eq_twisted_of_ge S.sites p w hab h_gauge hh_cont hgen u h1sa]
    have hga := hGerm_ann (euc2ProdToEuc4 (u, 0)) (by simpa using hdg) (by simpa using hRg)
      (by simpa using hε_g0)
    rw [hga]
    exact congrArg (E.T6.Φ ∘ S.chart ∘ swarmNormalGauge h_gauge hh_cont ∘ S.sites.outletChart p .second 1)
      (Prod.ext (by simp [complexTwoToEuc4CLE_A8]) (by simp [complexTwoToEuc4CLE_A8]))
  have hMaps_V : ∀ u : Euc2, d_min < ‖u‖ → ‖u‖ < R_max →
      C_new.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := by
    intro u h1 h2
    rw [hCol_match_min u h1 h2]
    exact hΨ_maps (hAnn_U_col ⟨by simpa using lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h1,
      by simpa using lt_of_lt_of_le h2 ((min_le_left _ _).trans (min_le_right _ _)),
      by simpa using hε_c0⟩)
  have hC_eq_near : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      C_new.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u₀, 0))]
        fun z => p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ
          (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2)) := by
    intro u₀ hu₀
    have hU_ann : IsOpen {q : Euc4 | r_lo < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_1} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const)
    refine Filter.eventually_of_mem
      (hU_ann.mem_nhds ⟨by simpa [hu₀] using hrlo_lt1, by simpa [hu₀] using h1_lt_R1⟩) fun q hq => ?_
    rw [hC_ext]
    exact hGlob_eq_rod (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, ρ_th • (euc4ToEuc2Prod q).2))
      (by simpa using hq.1) (by simpa using hq.2.le)
  have hNB_unit : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_new.disc.extMap) (euc2ProdToEuc4 (u₀, 0))) =
        (ρ_th * ρ) • l4Disk_complexMulCLM
          (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) := fun u₀ hu₀ =>
    p1bStep2V2_rodSurfaceMap_normalBlock_at_unit S E.T6.openW E.T6.smooth E.T6.regular
      hO_open hO_diffeo hO_W hp h_gauge hh_sm hh_cont w hgen hsa_pos hab hρ_pos hρth_pos
      hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U_col hΨ_cd hΨ_bij hΨ_maps hΦinv_cd
      hΦ_left hΦ_right hGerm_tw C_new.disc.contMDiff_extMap hC_eq_near hTor_zero_O hu₀
  obtain ⟨d_t, R_t, θ, hd_min_le, hd_t1, hR_t1, hR_t_le, hDet_pos, hθ_cd, hθ_cs⟩ :=
    p1bStep2V2_collar_angleLift_from_unit_normalBlock hVcol_o hΦinv_cd C_new.disc.contMDiff_extMap
      hdmin_pos hdmin_lt1 hRmax_gt1 hMaps_V w (mul_pos hρth_pos hρ_pos) hNB_unit
  let r_in : ℝ := (d_t + 1) / 2
  have hd_t_pos : 0 < d_t := hdmin_pos.trans_le hd_min_le
  have hd_rin : d_t < r_in := by dsimp [r_in]; linarith
  have hrin_lt1 : r_in < 1 := by dsimp [r_in]; linarith
  have h1sa_le_dt : 1 - s_a ≤ d_t :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hd_min_le
  have hRt_le_R1 : R_t ≤ R_1 := hR_t_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  -- Step 10: Verify `generic`, `balanced`, `collar_reg`, `core_disj_outer`, `outer_ann_disj_*`, `stage1_clear`, and `inner_good_hits`!
  -- 10a. Double points of `C_new` all lie in `{‖u‖ < 1 - s_b}`:
  have hDP_new_in : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_new.disc u = discCoreMap4D C_new.disc v → ‖u‖ < 1 - s_b ∧ ‖v‖ < 1 - s_b := by
    have hnot : ∀ a b : Euc2, a ∈ ClosedD2 → b ∈ ClosedD2 → a ≠ b →
        discCoreMap4D C_new.disc a = discCoreMap4D C_new.disc b → 1 - s_b ≤ ‖a‖ → False := by
      intro a b ha hb hab hEq ha_ge
      have ha1 : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha
      have hb1 : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
      have hCa : discCoreMap4D C_new.disc a =
          p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (a, 0)) :=
        hC_core_rod a (hrlo_lt_1sb.trans_le ha_ge) (ha1.trans h1_lt_R1.le)
      by_cases hb_le : ‖b‖ ≤ a₅
      · have hCb : discCoreMap4D C_new.disc b ∈ K_in := by
          rw [hC_core_le_1sb b (hb_le.trans ha5_lt_1sb.le)]
          exact ⟨b, mem_closedBall_zero_iff.mpr hb_le, rfl⟩
        exact hRod_not_Kin a ha_ge ha1 (hCa ▸ hEq.symm ▸ hCb)
      · push Not at hb_le
        have hCb : discCoreMap4D C_new.disc b =
            p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (b, 0)) :=
          hC_core_rod b (hrlo_lt_a5.trans hb_le) (hb1.trans h1_lt_R1.le)
        exact hab (hRod_core_inj ⟨hrlo_lt_1sb.trans_le ha_ge, ha1.trans_lt (by linarith)⟩
          ⟨hrlo_lt_a5.trans hb_le, hb1.trans_lt (by linarith)⟩ (hCa.symm.trans (hEq.trans hCb)))
    intro u hu v hv huv hEq
    exact ⟨lt_of_not_ge fun h => hnot u v hu hv huv hEq h,
      lt_of_not_ge fun h => hnot v u hv hu huv.symm hEq.symm h⟩
  obtain ⟨hGen_new, hSum_eq⟩ := p1bStep2V2_generic_balanced_of_eq_inner P.orient BC.C C_new
    (by linarith : 1 - s_b < 1) BC.generic hC_core_le_1sb
    (fun u hu v hv huv hEq => let ⟨h1, h2⟩ := hrdp_bound u hu v hv huv hEq;
      ⟨h1.trans (hrlo_ge_dp.trans_lt hrlo_lt_1sb), h2.trans (hrlo_ge_dp.trans_lt hrlo_lt_1sb)⟩)
    hDP_new_in
  have hBal_new : discSelfInterSignSum P.orient C_new.disc = 0 := hSum_eq.trans BC.balanced
  -- 10b. `collar_reg` on `{d_t < ‖u‖ < R_t}`:
  have hCol_reg : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_new.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_new.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u h1 h2
    set z₀ := euc2ProdToEuc4 (u, 0)
    have hgt : r_lo < ‖u‖ := by linarith
    have hlt_R1 : ‖u‖ < R_1 := h2.trans_le hRt_le_R1
    let S_th : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
        (((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).prod
          (ρ_th • ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)))
    have hSth_z₀ : S_th z₀ = z₀ := by
      simp [S_th, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hU_ann : IsOpen {q : Euc4 | r_lo < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_1} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const)
    have hEq_ev : (chartAt Euc4 (C_new.disc.extMap z₀) ∘ C_new.disc.extMap) =ᶠ[𝓝 z₀]
        (chartAt Euc4 (p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ z₀) ∘
          p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ) ∘ S_th := by
      have hc0 : C_new.disc.extMap z₀ = p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ z₀ :=
        hC_core_rod u hgt hlt_R1.le
      rw [hc0]
      refine Filter.eventually_of_mem
        (hU_ann.mem_nhds ⟨by simpa [z₀] using hgt, by simpa [z₀] using hlt_R1⟩) fun q hq => ?_
      change chartAt Euc4 _ (C_new.disc.extMap q) =
        chartAt Euc4 _ (p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (S_th q))
      rw [hC_ext]
      have hSq : S_th q = euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, ρ_th • (euc4ToEuc2Prod q).2) := by
        simp [S_th]
      rw [hSq, hGlob_eq_rod _ (by simpa using hq.1) (by simpa using hq.2.le)]
    rw [hEq_ev.fderiv_eq]
    have hRod_diff : DifferentiableAt ℝ
        (chartAt Euc4 (p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ z₀) ∘
          p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ) (S_th z₀) := by
      rw [hSth_z₀]
      have hU_rod : IsOpen {q : Euc4 | r_lo < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < r_hi} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const)
      exact (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp z₀
          (hRod_cd.contMDiffAt (hU_rod.mem_nhds ⟨by simpa [z₀] using hgt,
            by simpa [z₀] using hlt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)⟩)))).differentiableAt (by simp)
    have hSth_bij : Function.Bijective S_th := by
      refine ⟨fun x y hxy => ?_, fun y =>
        ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, ρ_th⁻¹ • (euc4ToEuc2Prod y).2), ?_⟩⟩
      · have h1 := euc2ProdToEuc4CLE_A8.injective hxy
        have hfst := congrArg Prod.fst h1; have hsnd := congrArg Prod.snd h1
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply] at hfst hsnd
        have hsnd' := smul_right_injective Euc2 hρth_pos.ne' hsnd
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
        exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd')
      · simp [S_th, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρth_pos.ne',
          euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [(hRod_diff.hasFDerivAt.comp z₀ S_th.hasFDerivAt).fderiv, hSth_z₀]
    exact (hRod_reg u hgt (hlt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi))).comp hSth_bij
  -- 10c. Stage-6 hits characterization via `p1bStep2V2_rodSurfaceMap_stage6_hits`:
  obtain ⟨hHit_fin, hHit_props⟩ := p1bStep2V2_rodSurfaceMap_stage6_hits P.orient S E.T6.openW
    E.T6.smooth E.T6.injective E.T6.regular hS_sub_W hO_open hZ_O hO_diffeo hO_W hp w
    hsa_pos hab hsb_lt_q hrlo_pos hrlo_lt_1sb (h1sa_le_dt.trans_lt hd_rin) hrin_lt1
    (fun u h1 h2 => hInO_rod (euc2ProdToEuc4 (u, 0)) (by simpa using h1) (by simpa using h2.trans (by linarith)))
  -- Assemble all 35 fields of `P1BStep2TwistedStage6HitCap`!
  refine ⟨⟨b_new, C_new, BC.Ω_star, BC.Ω_open, BC.Ω_ctrl, BC.Ω_disj_obs, BC.Ω_disj_foreign,
    BC.U_sub_Ω, BC.dual_sub_Ω, hC_fr_Ω,
    U_col, V_col, Φ_inv, hUcol_o, hVcol_o,
    d_t, r_in, R_t, ε_c,
    hd_t_pos, hd_rin, hrin_lt1, hR_t1, hε_c0,
    fun q hq => hAnn_U_col ⟨lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans hd_min_le) hq.1,
      lt_of_lt_of_le hq.2.1 (hR_t_le.trans ((min_le_left _ _).trans (min_le_right _ _))), hq.2.2⟩,
    hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right,
    fun u h1 h2 => hCol_match_min u (hd_min_le.trans_lt h1) (h2.trans_le hR_t_le),
    hCol_reg, hGen_new, hBal_new, θ, hDet_pos, hθ_cd,
    fun u h1 h2 => (hθ_cs u h1 h2).1, fun u h1 h2 => (hθ_cs u h1 h2).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `outer_ann_disj_base`:
    intro u hu1 hu2
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    have hrlo_lt_rin : r_lo < r_in := hrlo_lt_1sb.trans (h1sb_lt_1sa.trans (h1sa_le_dt.trans_lt hd_rin))
    by_cases harc : radialDirection (complexToEuc2CLE_A8.symm u) ∈ Arc_θ
    · rw [hC_core_rod u (hrlo_lt_rin.trans_le hu1) (hu2.le.trans h1_lt_R1.le)]
      rintro (⟨y, hy_tow | hy_L, hy_eq⟩ | hy_col)
      · rw [E.tower_eq] at hy_tow
        rcases p1bStep2_extend_support_sub_surface_union_rest E.B_tower E.stage6 sp.1 hy_tow with hy_S | hy_rest
        · have hu_hit : u ∈ {x : Euc2 | r_lo < ‖x‖ ∧ ‖x‖ < 1 ∧
              p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (x, 0)) ∈ E.T6.Φ '' S.image} :=
            ⟨hrlo_lt_rin.trans_le hu1, hu2, ⟨y, hy_S, hy_eq⟩⟩
          exact not_lt_of_ge hu1 (hHit_props u hu_hit).2.1
        · exact hRod_arc_rest u (hrlo_lt_rin.trans_le hu1) (hu2.trans h1_lt_rhi) harc ⟨y, hy_rest, hy_eq⟩
      · exact (hRod_in_Q1 (euc2ProdToEuc4 (u, 0)) (by simpa using hrlo_lt_rin.trans_le hu1)
          (by simpa using hu2.trans h1_lt_rhi)).2.1.1.2 (Or.inr ⟨y, hy_L, hy_eq⟩)
      · exact (hRod_in_Q1 (euc2ProdToEuc4 (u, 0)) (by simpa using hrlo_lt_rin.trans_le hu1)
          (by simpa using hu2.trans h1_lt_rhi)).2.1.1.2 (Or.inl hy_col)
    · rw [hC_core_off_arc u hu2 harc]
      exact BC.open_core_disj_own u hu2
  · -- `outer_ann_disj_dual`:
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    have hrlo_lt_rin : r_lo < r_in := hrlo_lt_1sb.trans (h1sb_lt_1sa.trans (h1sa_le_dt.trans_lt hd_rin))
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hdual
    have hxr : r_lo < ‖x.1‖ := hrlo_lt_rin.trans_le (mem_ofPred_eq.mp hx)
    rw [← discCoreMap4D_eq_core, hC_core_rod x.1 hxr
      ((mem_closedBall_zero_iff.mp x.2).trans h1_lt_R1.le)] at hdual
    exact (hRod_in_Q1 (euc2ProdToEuc4 (x.1, 0)) (by simpa using hxr)
      (by simpa using (mem_closedBall_zero_iff.mp x.2).trans_lt h1_lt_rhi)).2.1.2 hdual
  · -- `core_disj_outer`:
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    have h1sb_lt_rin : 1 - s_b < r_in := h1sb_lt_1sa.trans (h1sa_le_dt.trans_lt hd_rin)
    have hrlo_lt_rin : r_lo < r_in := hrlo_lt_1sb.trans h1sb_lt_rin
    intro u hu
    rintro ⟨x, hx, hEq⟩
    have hx_ge : r_in ≤ ‖x.1‖ := hx
    have hx_le : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    rw [← discCoreMap4D_eq_core] at hEq
    rw [hC_core_rod x.1 (hrlo_lt_rin.trans_le hx_ge) (hx_le.trans h1_lt_R1.le)] at hEq
    by_cases hu_le : ‖u‖ ≤ a₅
    · have hin : discCoreMap4D C_new.disc u ∈ K_in := by
        rw [hC_core_le_1sb u (hu_le.trans ha5_lt_1sb.le)]
        exact ⟨u, mem_closedBall_zero_iff.mpr hu_le, rfl⟩
      exact hRod_not_Kin x.1 (h1sb_lt_rin.le.trans hx_ge) hx_le (hEq ▸ hin)
    · push Not at hu_le
      have hu_lt1 : ‖u‖ < 1 := hu.trans_lt hd_t1
      rw [hC_core_rod u (hrlo_lt_a5.trans hu_le) (hu_lt1.le.trans h1_lt_R1.le)] at hEq
      have hxu : x.1 = u := hRod_core_inj ⟨hrlo_lt_rin.trans_le hx_ge, hx_le.trans_lt h1_lt_rhi⟩
        ⟨hrlo_lt_a5.trans hu_le, hu_lt1.trans h1_lt_rhi⟩ hEq
      exact not_lt_of_ge (hxu ▸ hx_ge) (hu.trans_lt hd_rin)
  · -- `collar_L_clear`:
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    have h1sb_lt1 : 1 - s_b < 1 := h1sb_lt_1sa.trans h1sa_lt_1
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ hcl
    rw [← discCoreMap4D_eq_core] at hcl
    by_cases hlt : ‖x.1‖ < 1 - s_b
    · rw [hC_core_in x.1 hlt] at hcl
      have hin_base : discCoreMap4D BC.C.disc x.1 ∈ E.T6.baseCarrier := by
        rcases hcl with hc | ⟨y, hy, hy_eq⟩
        · exact Or.inr hc
        · exact Or.inl ⟨y, Or.inr hy, hy_eq⟩
      exact BC.open_core_disj_own x.1 (hlt.trans h1sb_lt1) hin_base
    · push Not at hlt
      rw [hC_core_rod x.1 (hrlo_lt_1sb.trans_le hlt)
        ((mem_closedBall_zero_iff.mp x.2).trans h1_lt_R1.le)] at hcl
      exact (hRod_in_Q1 (euc2ProdToEuc4 (x.1, 0)) (by simpa using hrlo_lt_1sb.trans_le hlt)
        (by simpa using (mem_closedBall_zero_iff.mp x.2).trans_lt h1_lt_rhi)).2.1.1.2 hcl
  · -- `stage1_clear`:
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    have h1sb_lt1 : 1 - s_b < 1 := h1sb_lt_1sa.trans h1sa_lt_1
    intro r₁' h₁' hAtt'
    have hr1_eq : r₁' = r₁ := by
      have heq := hAtt'.symm.trans hAtt
      cases heq; rfl
    subst hr1_eq
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ hr1
    rw [← discCoreMap4D_eq_core] at hr1
    by_cases hlt : ‖x.1‖ < 1 - s_b
    · rw [hC_core_in x.1 hlt] at hr1
      obtain ⟨y, hy, hy_eq⟩ := hr1
      exact BC.open_core_disj_own x.1 (hlt.trans h1sb_lt1)
        (Or.inl ⟨y, Or.inl (hr1_sub_tower hy), hy_eq⟩)
    · push Not at hlt
      rw [hC_core_rod x.1 (hrlo_lt_1sb.trans_le hlt)
        ((mem_closedBall_zero_iff.mp x.2).trans h1_lt_R1.le)] at hr1
      exact (hRod_in_Q1 (euc2ProdToEuc4 (x.1, 0)) (by simpa using hrlo_lt_1sb.trans_le hlt)
        (by simpa using (mem_closedBall_zero_iff.mp x.2).trans_lt h1_lt_rhi)).2.2 hr1
  · -- `inner_good_hits`:
    have h1_lt_rhi : (1 : ℝ) < r_hi := h1_lt_R1.trans (hR1_lt_R2.trans hR2_lt_rhi)
    intro b_in C_in ρ_s _hρs hCin_ext
    have hCin_core : ∀ z : Euc2, discCoreMap4D C_in.disc z = discCoreMap4D C_new.disc (r_in • z) := fun z => by
      change C_in.disc.extMap (euc2ProdToEuc4 (z, 0)) = C_new.disc.extMap (euc2ProdToEuc4 (r_in • z, 0))
      rw [hCin_ext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    have hrin_pos : 0 < r_in := hd_t_pos.trans hd_rin
    have hRest_disj : Disjoint (range C_in.disc.core)
        (E.T6.Φ '' p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1) := by
      rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ hrest
      rw [← discCoreMap4D_eq_core, hCin_core z.1] at hrest
      set u := r_in • z.1
      have hu_lt1 : ‖u‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
        exact (mul_le_of_le_one_right hrin_pos.le (mem_closedBall_zero_iff.mp z.2)).trans_lt hrin_lt1
      by_cases h1 : ‖u‖ < 1 - s_b
      · rw [hC_core_in u h1] at hrest
        obtain ⟨y, hy, hy_eq⟩ := hrest
        exact BC.open_core_disj_own u hu_lt1 (Or.inl ⟨y, Or.inl (hRest_sub_tower hy), hy_eq⟩)
      · push Not at h1
        by_cases harc : radialDirection (complexToEuc2CLE_A8.symm u) ∈ Arc_θ
        · rw [hC_core_rod u (hrlo_lt_1sb.trans_le h1) (hu_lt1.le.trans h1_lt_R1.le)] at hrest
          exact hRod_arc_rest u (hrlo_lt_1sb.trans_le h1) (hu_lt1.trans h1_lt_rhi) harc hrest
        · rw [hC_core_off_arc u hu_lt1 harc] at hrest
          obtain ⟨y, hy, hy_eq⟩ := hrest
          exact BC.open_core_disj_own u hu_lt1 (Or.inl ⟨y, Or.inl (hRest_sub_tower hy), hy_eq⟩)
    have hSurf_good : P1BStep2GoodSurfaceHits P.orient C_in S E.T6.Φ := by
      have hz_to_hit : ∀ z : ClosedD2, C_in.disc.core z ∈ E.T6.Φ '' S.image →
          r_in • z.1 ∈ {x : Euc2 | r_lo < ‖x‖ ∧ ‖x‖ < 1 ∧
            p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (x, 0)) ∈ E.T6.Φ '' S.image} := by
        intro z hz
        rw [← discCoreMap4D_eq_core, hCin_core z.1] at hz
        set u := r_in • z.1
        have hu_lt1 : ‖u‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
          exact (mul_le_of_le_one_right hrin_pos.le (mem_closedBall_zero_iff.mp z.2)).trans_lt hrin_lt1
        have hu_ge : 1 - s_b ≤ ‖u‖ := by
          by_contra hlt; push Not at hlt
          rw [hC_core_in u hlt] at hz
          obtain ⟨y, hy, hy_eq⟩ := hz
          exact BC.open_core_disj_own u hu_lt1 (Or.inl ⟨y, Or.inl (hst_sub_tower (st.body hy)), hy_eq⟩)
        refine ⟨hrlo_lt_1sb.trans_le hu_ge, hu_lt1, ?_⟩
        rwa [← hC_core_rod u (hrlo_lt_1sb.trans_le hu_ge) (hu_lt1.le.trans h1_lt_R1.le)]
      refine ⟨?_, ?_⟩
      · refine (hHit_fin.preimage (f := fun z : ClosedD2 => r_in • z.1) ?_).subset fun z hz => hz_to_hit z hz
        intro z₁ _ z₂ _ hEq
        exact Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' hEq)
      · intro z hz
        have hhit := hz_to_hit z hz
        obtain ⟨hnorm_u, hlt_rin, x, hx_reg, hx_eq, hx_sign⟩ := hHit_props (r_in • z.1) hhit
        have hz_open : z.1 ∈ OpenD2 := by
          rw [OpenD2, mem_ball_zero_iff]
          rw [norm_smul, Real.norm_of_nonneg hrin_pos.le] at hlt_rin
          exact (mul_lt_iff_lt_one_right hrin_pos).mp hlt_rin
        have hz_simple : ∀ v : ClosedD2, C_in.disc.core v = C_in.disc.core z → v = z := by
          intro v hv
          by_contra hne
          have hne_u : r_in • v.1 ≠ r_in • z.1 := fun h =>
            hne (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' h))
          have hv_in : r_in • v.1 ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrin_pos.le]
            exact (mul_le_of_le_one_right hrin_pos.le (mem_closedBall_zero_iff.mp v.2)).trans hrin_lt1.le
          have hz_in : r_in • z.1 ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]; exact hhit.2.1.le
          have hEq_C : discCoreMap4D C_new.disc (r_in • v.1) = discCoreMap4D C_new.disc (r_in • z.1) := by
            rw [← hCin_core v.1, ← hCin_core z.1, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hv
          have hlt_1sb := (hDP_new_in (r_in • v.1) hv_in (r_in • z.1) hz_in hne_u hEq_C).2
          linarith only [hnorm_u, hlt_1sb, hab]
        have hinv_z : r_in⁻¹ • (r_in • z.1) = z.1 := by
          rw [smul_smul, inv_mul_cancel₀ hrin_pos.ne', one_smul]
        have hev_core : discCoreMap4D C_in.disc =ᶠ[𝓝 z.1]
            fun y : Euc2 => p1bStep2V2_rodSurfaceMap S E.T6.Φ p w s_a s_b ρ (euc2ProdToEuc4 (r_in • y, 0)) := by
          have hcont_sc : Continuous (fun y : Euc2 => ‖r_in • y‖) :=
            continuous_norm.comp (continuous_const_smul r_in)
          have hU_sc : IsOpen {y : Euc2 | r_lo < ‖r_in • y‖ ∧ ‖r_in • y‖ < R_1} :=
            (isOpen_lt continuous_const hcont_sc).inter (isOpen_lt hcont_sc continuous_const)
          refine Filter.eventually_of_mem
            (hU_sc.mem_nhds ⟨hhit.1, hhit.2.1.trans h1_lt_R1⟩) fun y hy => ?_
          rw [hCin_core y]
          exact hC_core_rod (r_in • y) hy.1 hy.2.le
        refine ⟨hz_open, hz_simple, x, hx_reg, ?_, ?_⟩
        · rw [hx_eq]; dsimp only
          rw [← hC_core_rod (r_in • z.1) hhit.1 (hhit.2.1.le.trans h1_lt_R1.le),
            ← hCin_core z.1, discCoreMap4D_eq_core]
        · rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S E.T6.Φ x hev_core]
          rwa [hinv_z] at hx_sign
    have hOut_disj : ∀ i : st.Outlet,
        Disjoint (range C_in.disc.core) (E.T6.Φ '' (st.outletCircle i).support) := by
      intro i
      have hAxis := (p1bStep2_goodSurfaceHits_disj_boundary_axis P.orient E.T6.injective hS_sub_W hSurf_good).2
      refine hAxis.mono_right (image_mono ?_)
      intro y hy
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle, S.circle_outgoingBoundary i.1] at hy
      obtain ⟨u, rfl⟩ := hy
      exact mem_image_of_mem _ (S.sites.generatingCircle_axisCircles i.1.1.2 i.1.2 u)
    rw [E.tower_eq]
    exact p1bStep2_goodTowerHits_of_only_stage6_hits P.orient C_in E.T6.Φ E.B_tower E.stage6 sp.1
      hRest_disj hOut_disj hSurf_good

end CloseSub3a

/-! ## Section 4 — Unconditional Closures of `P1B-2B` and `P1BDirectV2Step2` -/

section FinalClosures

/-- **UNCONDITIONAL CLOSURE OF ATOMIC ITEM `P1B-2B` (`P1BDirectV2Step2Sub2_CapsFromRimWithGauge`)**. -/
theorem p1bStep2V2_2B_capsFromRimWithGauge_uncond :
    P1BDirectV2Step2Sub2_CapsFromRimWithGauge :=
  swarm_p1b_2B_of_sub3a p1bStep2V2_sub3a_rodriguesBoundaryTwist

/-- **UNCONDITIONAL CLOSURE OF `P1BDirectV2Step2ExtraHyp True P1BDirectV2RouteAExtra2`**. -/
theorem p1bStep2V2_step2Extra_uncond :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 :=
  swarm_p1b_step2Extra_of_sub3a p1bStep2V2_sub3a_rodriguesBoundaryTwist

/-- **UNCONDITIONAL CLOSURE OF UNTOUCHED `P1BDirectV2Step2`**. -/
theorem p1bStep2V2_step2_uncond :
    P1BDirectV2Step2 :=
  swarm_p1b_step2_of_sub3a p1bStep2V2_sub3a_rodriguesBoundaryTwist

end FinalClosures

#print axioms p1bStep2V2_sub3a_rodriguesBoundaryTwist
#print axioms p1bStep2V2_2B_capsFromRimWithGauge_uncond
#print axioms p1bStep2V2_step2Extra_uncond
#print axioms p1bStep2V2_step2_uncond

end Poincare4DModern.Core
