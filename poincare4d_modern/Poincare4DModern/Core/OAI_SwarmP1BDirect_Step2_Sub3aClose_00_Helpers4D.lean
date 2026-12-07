import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub3aAux_02_WindingAndStep2Prep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BoundaryTwistRodMap4D

/-!
# Pillar 1B Direct V2 Step 2B — Sublemma 3a Helpers (`OAI_SwarmP1BDirect_Step2_Sub3aClose_00_Helpers4D`)

Modular geometric and topological helpers for `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`:
1. `sub3a_exists_max_dp_radius`: extracts `r_dp ∈ (0, 1)` strictly bounding every double-point
   preimage radius of a generic `SmoothCap4D`.
2. `sub3a_preserve_generic_and_signSum_of_inner_eq`: transfers `P1BStep2GenericCap` and exact
   `discSelfInterSignSum` across any cap modification that preserves the core on `{‖u‖ ≤ r_mid}`,
   is injective on `{r_mid < ‖u‖ ≤ 1}`, and keeps those two pieces disjoint.
3. `sub3a_tubular_bundle_delta` & `sub3a_tubular_ambient_delta`: uniform positive tubular radius
   `δ ∈ (0, 1/4)` around any compact arc `A_θ ⊆ unitCircle` of a `.second` generating circle
   landing inside any open bundle/ambient set.
4. `sub3a_stage6_in_higher`: extracts Stage-1 root `(r₁, h₁, i₁)` of `E.T6.tower` containing
   the Stage-6 piece `st = E.stage6 sp.1`, giving `st.surface.image ⊆ E.T6.W`, Stage-1 clearance
   of `st.interiorSupport`, `dual k` clearance, and `collar ∪ L` clearance.

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section GenericCapTransfer

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Extracts a radius `r_dp ∈ (0, 1)` strictly exceeding `‖u‖` and `‖v‖` for every double point
`(u, v)` of a generic `SmoothCap4D`. -/
lemma sub3a_exists_max_dp_radius
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hGen : P1BStep2GenericCap orient C) :
    ∃ r_dp : ℝ, 0 < r_dp ∧ r_dp < 1 ∧
      ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc v →
        ‖u‖ < r_dp ∧ ‖v‖ < r_dp := by
  classical
  let S : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}
  have hS_fin : S.Finite := hGen.dp_fin
  let F : Finset (ClosedD2 × ClosedD2) := hS_fin.toFinset
  let Rset : Finset ℝ := insert (0 : ℝ) (F.image fun p => max ‖p.1.1‖ ‖p.2.1‖)
  have hR_ne : Rset.Nonempty := Finset.insert_nonempty _ _
  let r₀ : ℝ := Rset.max' hR_ne
  have hr₀_ge0 : 0 ≤ r₀ := Finset.le_max' Rset 0 (Finset.mem_insert_self _ _)
  have hr₀_lt1 : r₀ < 1 := by
    rw [Finset.max'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · norm_num
    · rcases Finset.mem_image.mp hx_img with ⟨p, hp, rfl⟩
      have hpS : p ∈ S := hS_fin.mem_toFinset.mp hp
      have hne : p.1.1 ≠ p.2.1 := fun h => hpS.1 (Subtype.ext h)
      have heq : discCoreMap4D C.disc p.1.1 = discCoreMap4D C.disc p.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hpS.2
      obtain ⟨h1, h2⟩ := hGen.dp_open p.1.1 p.1.2 p.2.1 p.2.2 hne heq
      exact max_lt h1 h2
  refine ⟨(r₀ + 1) / 2, by linarith, by linarith, fun u hu v hv hne hEq => ?_⟩
  let p : ClosedD2 × ClosedD2 := (⟨u, hu⟩, ⟨v, hv⟩)
  have hpS : p ∈ S := ⟨fun h => hne (congrArg Subtype.val h), by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩
  have hmem : max ‖u‖ ‖v‖ ∈ Rset :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hS_fin.mem_toFinset.mpr hpS, rfl⟩)
  have hle : max ‖u‖ ‖v‖ ≤ r₀ := Finset.le_max' Rset _ hmem
  exact ⟨lt_of_le_of_lt (le_max_left _ _ |>.trans hle) (by linarith),
    lt_of_le_of_lt (le_max_right _ _ |>.trans hle) (by linarith)⟩

/-- If `C'` agrees with generic `C` on `{‖u‖ ≤ r_mid}`, all double points of `C` lie in `{‖u‖ < r_mid}`,
`C'` is injective on `{r_mid < ‖u‖ ≤ 1}`, and those two core regions are disjoint, then `C'` has
the EXACT same ordered double points, `P1BStep2GenericCap`, and `discSelfInterSignSum` as `C`! -/
theorem sub3a_preserve_generic_and_signSum_of_inner_eq
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b b' : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) (C' : SmoothCap4D b')
    {r_mid : ℝ} (_hrm0 : 0 < r_mid) (hrm1 : r_mid < 1)
    (hGen : P1BStep2GenericCap orient C)
    (hInner_eq : ∀ u : Euc2, ‖u‖ ≤ r_mid → discCoreMap4D C'.disc u = discCoreMap4D C.disc u)
    (hDP_inner : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < r_mid ∧ ‖v‖ < r_mid)
    (hOuter_inj : InjOn (discCoreMap4D C'.disc) {u : Euc2 | r_mid < ‖u‖ ∧ ‖u‖ ≤ 1})
    (hIn_disj_out : Disjoint
      (discCoreMap4D C'.disc '' Metric.closedBall 0 r_mid)
      (discCoreMap4D C'.disc '' {u : Euc2 | r_mid < ‖u‖ ∧ ‖u‖ ≤ 1})) :
    P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
  have hDP'_inner : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      ‖u‖ < r_mid ∧ ‖v‖ < r_mid ∧ discCoreMap4D C.disc u = discCoreMap4D C.disc v := by
    intro u hu v hv hne hEq
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    by_cases hur : ‖u‖ ≤ r_mid
    · by_cases hvr : ‖v‖ ≤ r_mid
      · have hEqC : discCoreMap4D C.disc u = discCoreMap4D C.disc v := by
          rwa [hInner_eq u hur, hInner_eq v hvr] at hEq
        obtain ⟨hu', hv'⟩ := hDP_inner u hu v hv hne hEqC
        exact ⟨hu', hv', hEqC⟩
      · push Not at hvr
        exfalso
        exact disjoint_left.mp hIn_disj_out ⟨u, mem_closedBall_zero_iff.mpr hur, rfl⟩
          ⟨v, ⟨hvr, hv1⟩, hEq.symm⟩
    · push Not at hur
      by_cases hvr : ‖v‖ ≤ r_mid
      · exfalso
        exact disjoint_left.mp hIn_disj_out ⟨v, mem_closedBall_zero_iff.mpr hvr, rfl⟩
          ⟨u, ⟨hur, hu1⟩, hEq⟩
      · push Not at hvr
        exact (hne (hOuter_inj ⟨hur, hu1⟩ ⟨hvr, hv1⟩ hEq)).elim
  have hev_inner : ∀ u : Euc2, ‖u‖ < r_mid → discCoreMap4D C'.disc =ᶠ[𝓝 u] discCoreMap4D C.disc :=
    fun u hu => Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
      fun w hw => hInner_eq w (mem_ball_zero_iff.mp hw).le
  have hsign_eq : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v =
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v := by
    intro u hu v hv hne hEq
    obtain ⟨hur, hvr⟩ := hDP_inner u hu v hv hne hEq
    have hev_u := hev_inner u hur
    have hev_v := hev_inner v hvr
    unfold manifoldTransverseSign4D
    rw [hev_u.self_of_nhds]
    dsimp only
    congr 1
    unfold transverseSign
    dsimp only
    have hT : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C'.disc)
          (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C'.disc) u v =
        transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C.disc)
          (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C.disc) u v := by
      apply ContinuousLinearMap.ext; intro z
      change fderiv ℝ (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C'.disc) u
          (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C'.disc) v
          (projRight (show 2 + 2 = 4 by norm_num) z) = _
      rw [(hev_u.fun_comp _).fderiv_eq, (hev_v.fun_comp _).fderiv_eq]; rfl
    rw [hT]
  have hdp_open' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv hne hEq
    obtain ⟨hu', hv', _⟩ := hDP'_inner u hu v hv hne hEq
    exact ⟨hu'.trans hrm1, hv'.trans hrm1⟩
  have htr' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v := by
    intro u hu v hv hne hEq
    obtain ⟨_, _, hEqC⟩ := hDP'_inner u hu v hv hne hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq,
      hsign_eq u hu v hv hne hEqC,
      manifoldTransverseSign4D_ne_zero_iff_transverse orient hEqC]
    exact hGen.transverse u hu v hv hne hEqC
  have hnt' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    by_cases huv : u = v
    · exact Or.inl huv
    · by_cases huw : u = w
      · exact Or.inr (Or.inl huw)
      · obtain ⟨_, _, h1C⟩ := hDP'_inner u hu v hv huv h1
        obtain ⟨_, _, h2C⟩ := hDP'_inner u hu w hw huw h2
        exact hGen.no_triple u hu v hv w hw h1C h2C
  have hdp_fin' : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    refine hGen.dp_fin.subset ?_
    rintro ⟨u, v⟩ ⟨hne, hEq⟩
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    have hEq' : discCoreMap4D C'.disc u.1 = discCoreMap4D C'.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    obtain ⟨_, _, hEqC⟩ := hDP'_inner u.1 u.2 v.1 v.2 hne' hEq'
    exact ⟨hne, by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEqC⟩
  have hdp_set : orderedDPSet4D (discCoreMap4D C'.disc) = orderedDPSet4D (discCoreMap4D C.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, hne, hEq⟩
      obtain ⟨_, _, hEqC⟩ := hDP'_inner u hu v hv hne hEq
      exact ⟨hu, hv, hne, hEqC⟩
    · rintro ⟨hu, hv, hne, hEqC⟩
      obtain ⟨hur, hvr⟩ := hDP_inner u hu v hv hne hEqC
      exact ⟨hu, hv, hne, by rw [hInner_eq u hur.le, hInner_eq v hvr.le]; exact hEqC⟩
  have hfinC : (orderedDPSet4D (discCoreMap4D C.disc)).Finite :=
    finite_orderedDPSet4D orient C.disc.contMDiff_extMap
      (fun u hu => C.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hGen.transverse
  have hfinC' : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := hdp_set ▸ hfinC
  refine ⟨⟨hdp_open', htr', hnt', hdp_fin'⟩, ?_⟩
  classical
  unfold discSelfInterSignSum selfInterSignSum4D
  change (if h : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) p.1 p.2) / 2
    else 0) =
    (if h : (orderedDPSet4D (discCoreMap4D C.disc)).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) p.1 p.2) / 2
    else 0)
  rw [dite_eq_left_of_eq_true (eq_true hfinC'), dite_eq_left_of_eq_true (eq_true hfinC)]
  congr 1
  have hfs : hfinC'.toFinset = hfinC.toFinset := by
    ext p; simp only [Set.Finite.mem_toFinset, hdp_set]
  rw [hfs]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := hfinC.mem_toFinset.mp hp
  exact hsign_eq p.1 hp'.1 p.2 hp'.2.1 hp'.2.2.1 hp'.2.2.2

end GenericCapTransfer

section TubularDeltas

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Uniform positive tubular radius `δ ∈ (0, 1/4)` around any compact subset `A_θ ⊆ unitCircle`
on a `.second` generating circle landing in any open bundle subset `U ⊆ ambientSurface × ℂ`. -/
lemma sub3a_tubular_bundle_delta
    (S : FramedSurface) {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {A_θ : Set unitCircle} (hA_cpt : IsCompact A_θ)
    {U : Set (S.sites.ambientSurface × ℂ)} (hU_open : IsOpen U)
    (hHit : ∀ θ ∈ A_θ, (S.sites.torusInclusion p (1, θ), (0 : ℂ)) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ a : ℝ, |a| < δ → ∀ θ ∈ A_θ, ∀ ξ : ℂ, ‖ξ‖ < δ →
        (S.sites.torusInclusion p (circleParam a, θ), ξ) ∈ U := by
  let f : ℝ × unitCircle × ℂ → S.sites.ambientSurface × ℂ :=
    fun q => (S.sites.torusInclusion p (circleParam q.1, q.2.1), q.2.2)
  let U_dom : Set (ℝ × unitCircle × ℂ) := {q | |q.1| < 1 / 4}
  have hUdom_o : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hf_cont : ContinuousOn f U_dom := by
    have hmap : ContinuousOn (fun q : ℝ × unitCircle × ℂ => (circleParam q.1, q.2.1)) U_dom :=
      ((continuous_iff_continuousAt.mpr fun t => (smoothAt_circleParam t).continuousAt).comp
        continuous_fst).continuousOn.prodMk (continuous_fst.comp continuous_snd).continuousOn
    have hsub : MapsTo (fun q : ℝ × unitCircle × ℂ => (circleParam q.1, q.2.1)) U_dom torusChartSource :=
      fun q hq => puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt hq q.2.1)
    exact ((S.sites.diffeoOn_torusInclusion hp).cont.comp hmap hsub).prodMk
      (continuous_snd.comp continuous_snd).continuousOn
  let W_pre : Set (ℝ × unitCircle × ℂ) := U_dom ∩ f ⁻¹' U
  have hWpre_o : IsOpen W_pre := hf_cont.isOpen_inter_preimage hUdom_o hU_open
  let K_base : Set (ℝ × unitCircle × ℂ) := {(0 : ℝ)} ×ˢ (A_θ ×ˢ {(0 : ℂ)})
  have hKbase_cpt : IsCompact K_base :=
    isCompact_singleton.prod (hA_cpt.prod isCompact_singleton)
  have hKbase_sub : K_base ⊆ W_pre := by
    rintro ⟨a, θ, ξ⟩ ⟨ha, hθ, hξ⟩
    have ha0 : a = 0 := ha; have hξ0 : ξ = 0 := hξ; subst ha0; subst hξ0
    refine ⟨by show |(0 : ℝ)| < 1 / 4; norm_num, ?_⟩
    simpa [f, circleParam_zero] using hHit θ hθ
  obtain ⟨η, hη0, hη_sub⟩ := hKbase_cpt.exists_thickening_subset_open hWpre_o hKbase_sub
  let δ : ℝ := min (1 / 8) (η / 2)
  refine ⟨δ, lt_min (by norm_num) (half_pos hη0), (min_le_left _ _).trans_lt (by norm_num),
    fun a ha θ hθ ξ hξ => ?_⟩
  have hmem : (a, θ, ξ) ∈ W_pre := hη_sub (Metric.mem_thickening_iff.mpr
    ⟨(0, θ, 0), ⟨rfl, hθ, rfl⟩, by
      have hδ_lt : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη0)
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, dist_zero_right]
      exact max_lt (ha.trans hδ_lt) (max_lt hη0 (hξ.trans hδ_lt))⟩)
  exact hmem.2

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Uniform positive tubular radius `δ ∈ (0, 1/4)` around a compact arc `A_θ ⊆ unitCircle` landing
in both the open tubular chart `O` and any ambient open set `V ⊆ M`. -/
lemma sub3a_tubular_ambient_delta
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (_hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    (hZ_O : S.sites.zeroSection ⊆ O)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {A_θ : Set unitCircle} (hA_cpt : IsCompact A_θ)
    {V : Set M} (hV_open : IsOpen V)
    (hV_hit : ∀ θ ∈ A_θ, Φ_emb (S.parametrization (S.sites.torusInclusion p (1, θ))) ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ a : ℝ, |a| < δ → ∀ θ ∈ A_θ, ∀ ξ : ℂ, ‖ξ‖ < δ →
        (S.sites.torusInclusion p (circleParam a, θ), ξ) ∈ O ∧
        Φ_emb (S.chart (S.sites.torusInclusion p (circleParam a, θ), ξ)) ∈ V := by
  have hcomp_cont : ContinuousOn (Φ_emb ∘ S.chart) O :=
    hΦ_cd.continuousOn.comp hO_diffeo.cont (fun _ hx => hO_W (mem_image_of_mem _ hx))
  let U : Set (S.sites.ambientSurface × ℂ) := O ∩ (Φ_emb ∘ S.chart) ⁻¹' V
  have hU_open : IsOpen U := hcomp_cont.isOpen_inter_preimage hO_open hV_open
  have hHit : ∀ θ ∈ A_θ, (S.sites.torusInclusion p (1, θ), (0 : ℂ)) ∈ U := fun θ hθ =>
    ⟨hZ_O ⟨(S.sites.axisCircles_subset_interior (S.sites.generatingCircle_axisCircles hp .second θ)).1, rfl⟩,
      hV_hit θ hθ⟩
  obtain ⟨δ, hδ0, hδq, hδ⟩ := sub3a_tubular_bundle_delta S hp hA_cpt hU_open hHit
  exact ⟨δ, hδ0, hδq, fun a ha θ hθ ξ hξ => hδ a ha θ hθ ξ hξ⟩

end TubularDeltas

section Stage6Hierarchy

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma sub3a_oneStage_support_eq (st : TowerStage .partiallyCapped) :
    (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).support = st.support :=
  Tower.singleStage_W st

private lemma sub3a_oneStage_interior_eq (st : TowerStage .partiallyCapped) :
    (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).interiorSupport = st.interiorSupport := by
  rw [Tower.interiorSupport, sub3a_oneStage_support_eq, st.interiorSupport_eq]; rfl

private lemma sub3a_extend_child_sub (B : Tower) (ch : B.Terminal → Tower) (s : B.Terminal) :
    (ch s).support ⊆ (B.extend ch).support := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend]
    exact (ih s.1 (Tower.extensionAt ch s.1) s.2).trans
      (Tower.child_subset (Tower.extendedChild ch) s.1)

private lemma sub3a_extend_child_interior_sub (B : Tower) (ch : B.Terminal → Tower)
    (hAdm : (B.extend ch).Admissible) (s : B.Terminal) :
    (ch s).interiorSupport ⊆ (B.extend ch).interiorSupport := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; exact Subset.rfl
  | attach r h ih =>
    rw [Tower.extend_extend] at hAdm ⊢
    exact ((ih s.1 (Tower.extensionAt ch s.1) (hAdm.sub s.1) s.2).trans (Tower.nostrict _)).trans
      (hAdm.inside s.1)

/-- Extracts the Stage-1 decomposition `E.T6.tower = Tower.attach r₁ h₁` together with the
child index `i₁ : r₁.Outlet` containing the Stage-6 stage `st = E.stage6 sp.1`, giving
all Stage-6 / Stage-1 / `dual k` / `collar ∪ L` clearances in one place. -/
lemma sub3a_stage6_in_higher
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 k)
    (t : ER.extra.T6.tower.Terminal) :
    let E := ER.extra
    let sp := p1bStep2_terminalStage6Site E t
    let st := E.stage6 sp.1
    ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower) (i₁ : r₁.Outlet),
      E.T6.tower = Tower.attach r₁ h₁ ∧
      st.support ⊆ (h₁ i₁).support ∧
      st.interiorSupport ⊆ (h₁ i₁).interiorSupport ∧
      st.surface.image ⊆ E.T6.W ∧
      Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' st.support) ∧
      Disjoint (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) (E.T6.Φ '' st.support) ∧
      Disjoint (E.T6.Φ '' st.interiorSupport) (E.T6.Φ '' r₁.surface.image) := by
  intro E sp st
  let ch : E.B_tower.Terminal → Tower := fun s' =>
    Tower.attach (E.stage6 s') (fun o => Tower.terminal ((E.stage6 s').outletCircle o))
  have hBlev := E.B_levels
  cases hB : E.B_tower with
  | terminal _ => rw [hB] at hBlev; simp [Tower.HasLevels] at hBlev
  | @attach m₀ r₁ kid₁ =>
    rw [hB] at hBlev; rcases hBlev with ⟨_, hhead, _⟩
    have hm₀ : m₀ = .uncapped :=
      (by simpa using congrArg List.head? hhead : StageType.uncapped = m₀).symm
    subst hm₀
    let h₁ : r₁.Outlet → Tower := fun i => (kid₁ i).extend fun j => ch (hB.symm ▸ ⟨i, j⟩)
    have hT_att : E.T6.tower = Tower.attach r₁ h₁ := by
      rw [E.tower_eq]
      exact (show ∀ (B' : Tower) (he : B' = Tower.attach r₁ kid₁) (f : B'.Terminal → Tower),
        B'.extend f = Tower.attach r₁ (fun i => (kid₁ i).extend fun j => f (he.symm ▸ ⟨i, j⟩))
        from by rintro _ rfl _; rfl) E.B_tower hB ch
    let s_att : (Tower.attach r₁ kid₁).Terminal := hB ▸ sp.1
    have hs_back : hB.symm ▸ s_att = sp.1 :=
      (show ∀ (B' : Tower) (he : B' = Tower.attach r₁ kid₁) (x : B'.Terminal),
        he.symm ▸ (he ▸ x) = x from by rintro _ rfl _; rfl) E.B_tower hB sp.1
    have hAdm_att : (Tower.attach r₁ h₁).Admissible := hT_att ▸ E.T6.admissible
    have hst_sub_h1 : st.support ⊆ (h₁ s_att.1).support := by
      rw [← sub3a_oneStage_support_eq st]
      change (ch sp.1).support ⊆ _
      rw [← hs_back]
      exact sub3a_extend_child_sub (kid₁ s_att.1) (fun j => ch (hB.symm ▸ ⟨s_att.1, j⟩)) s_att.2
    have hst_int_sub_h1 : st.interiorSupport ⊆ (h₁ s_att.1).interiorSupport := by
      rw [← sub3a_oneStage_interior_eq st]
      change (ch sp.1).interiorSupport ⊆ _
      rw [← hs_back]
      exact sub3a_extend_child_interior_sub (kid₁ s_att.1) (fun j => ch (hB.symm ▸ ⟨s_att.1, j⟩))
        (hAdm_att.sub s_att.1) s_att.2
    have hst_sub_tower : st.support ⊆ E.T6.tower.support := by
      rw [hT_att]
      exact hst_sub_h1.trans (Tower.child_subset h₁ s_att.1)
    have hImg_W : st.surface.image ⊆ E.T6.W :=
      st.body.trans (hst_sub_tower.trans (subset_union_left.trans E.T6.base_sub))
    have hDual : Disjoint (range (D.Q.dual k).framing) (E.T6.Φ '' st.support) :=
      (E.dual_higher_clear r₁ h₁ hT_att s_att.1).mono_right (image_mono hst_sub_h1)
    have hColL : Disjoint (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) (E.T6.Φ '' st.support) :=
      (ER.collar_L_disj_higher r₁ h₁ hT_att s_att.1).mono_right (image_mono hst_sub_h1)
    have hSt1 : Disjoint (E.T6.Φ '' st.interiorSupport) (E.T6.Φ '' r₁.surface.image) := by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have hxW : x ∈ E.T6.W :=
        E.T6.base_sub (Or.inl (hst_sub_tower (st.nostrict hx)))
      have hyW : y ∈ E.T6.W := by
        apply E.T6.base_sub; left; rw [hT_att]
        exact Tower.stage h₁ (r₁.body hy)
      have heq : y = x := E.T6.injective hyW hxW hxy
      subst heq
      exact disjoint_left.mp (hAdm_att.interior_disjoint s_att.1) (hst_int_sub_h1 hx) (r₁.body hy)
    exact ⟨r₁, h₁, s_att.1, hT_att, hst_sub_h1, hst_int_sub_h1, hImg_W, hDual, hColL, hSt1⟩

/-- Helper: `p1bStep2_extend_restSupport E.B_tower E.stage6 s ⊆ E.T6.tower.support`. -/
lemma sub3a_extend_restSupport_sub_tower
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k) (s : E.B_tower.Terminal) :
    p1bStep2_extend_restSupport E.B_tower E.stage6 s ⊆ E.T6.tower.support := by
  rw [E.tower_eq]
  let ch : E.B_tower.Terminal → Tower := fun s' =>
    Tower.attach (E.stage6 s') (fun o => Tower.terminal ((E.stage6 s').outletCircle o))
  have hnt : ∀ (B : Tower) (a : B.Terminal → Tower),
      p1bStep2_towerNonTerminalSupport B ⊆ (B.extend a).support := by
    intro B; induction B with
    | terminal _ => intro _; exact empty_subset _
    | attach r h ih =>
      intro a; rw [p1bStep2_towerNonTerminalSupport, Tower.extend_extend]
      exact union_subset (Tower.stage _)
        (iUnion_subset fun i => (ih i _).trans (Tower.child_subset (Tower.extendedChild a) i))
  refine union_subset (union_subset (hnt E.B_tower ch) ?_) ?_
  · refine iUnion₂_subset fun s' _ => ?_
    rw [← sub3a_oneStage_support_eq (E.stage6 s')]
    exact sub3a_extend_child_sub E.B_tower ch s'
  · refine iUnion₂_subset fun q hq => ?_
    have hsub : ((E.stage6 s).cap q).image ⊆ (E.stage6 s).support :=
      ((E.stage6 s).caps rfl hq).trans (E.stage6 s).nostrict
    rw [← sub3a_oneStage_support_eq (E.stage6 s)] at hsub
    exact hsub.trans (sub3a_extend_child_sub E.B_tower ch s)

end Stage6Hierarchy

#print axioms sub3a_exists_max_dp_radius
#print axioms sub3a_preserve_generic_and_signSum_of_inner_eq
#print axioms sub3a_tubular_bundle_delta
#print axioms sub3a_tubular_ambient_delta
#print axioms sub3a_stage6_in_higher
#print axioms sub3a_extend_restSupport_sub_tower

end Poincare4DModern.Core
