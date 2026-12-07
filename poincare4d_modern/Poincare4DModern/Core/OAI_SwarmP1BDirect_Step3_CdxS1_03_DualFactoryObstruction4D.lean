import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import OAI.DifferentialTopology.Handles.LocalDegree

/-!
# Normal-coordinate obstruction to a single transverse dual hit

A putative dual sphere confined to a framed surface's product neighborhood
would have a normal-coordinate map on its two hemispheres. The meridian
would have one regular zero, and the cap would have no zero. The seam
equalities cannot hold: their glued sphere map into the normal plane
would have nonzero degree after stereographic compactification, while
omitting the opposite pole.

The theorem below is the exact degree obstruction for the two disk maps.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Two continuous normal-coordinate disks with the same boundary cannot
have one regular zero in the first disk and no zero in the second. -/
theorem cdxS1_no_single_normal_zero
    (f g : Euc2 → Euc2)
    (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1))
    (hbdy : ∀ u : Euc2, ‖u‖ = 1 → f u = g u)
    (hfzero : ∀ u ∈ closedBall (0 : Euc2) 1, f u = 0 ↔ u = 0)
    (hgzero : ∀ u ∈ closedBall (0 : Euc2) 1, g u ≠ 0)
    (hfreg : LocalDiffeoAt f 0) : False := by
  classical
  let p := splitLastAxis 2
  let A : Set twoSphere := {x | 0 ≤ p.latitude x}
  let B : Set twoSphere := {x | p.latitude x ≤ 0}
  have hlat : Continuous p.latitude :=
    continuous_iff_continuousAt.mpr fun x => (p.smoothAt_latitude x).continuousAt
  have hA : IsClosed A := isClosed_le continuous_const hlat
  have hB : IsClosed B := isClosed_le hlat continuous_const
  have hAcB : Aᶜ ⊆ B := by
    intro x hx
    change ¬ 0 ≤ p.latitude x at hx
    exact (lt_of_not_ge hx).le
  have hA_noSouth : ∀ x ∈ A, x ≠ south := by
    intro x hx heq
    change 0 ≤ p.latitude x at hx
    rw [heq, show south = p.reflect.pole from rfl, p.latitude_op] at hx
    norm_num at hx
  have hB_noNorth : ∀ x ∈ B, x ≠ north := by
    intro x hx heq
    change p.latitude x ≤ 0 at hx
    rw [heq, show north = p.pole from rfl, p.latitude_pole] at hx
    norm_num at hx
  have hAproj : MapsTo p.projection A (closedBall (0 : Euc2) 1) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (p.closed_cap ▸ hx : x ∈ p.stereographic '' closedBall 0 1)
    rwa [p.projection_stereographic]
  have hBproj : MapsTo p.reflect.projection B (closedBall (0 : Euc2) 1) := by
    intro x hx
    have hx' : x ∈ {y | 0 ≤ p.reflect.latitude y} := by
      change 0 ≤ p.reflect.latitude x
      rw [p.latitude_reflect]
      exact neg_nonneg.mpr hx
    obtain ⟨u, hu, rfl⟩ := (p.reflect.closed_cap ▸ hx' : x ∈ p.reflect.stereographic '' closedBall 0 1)
    rwa [p.reflect.projection_stereographic]
  have hAcont : ContinuousOn p.projection A := fun x hx =>
    (p.smoothAt_projection (hA_noSouth x hx)).continuousAt.continuousWithinAt
  have hBcont : ContinuousOn p.reflect.projection B := fun x hx =>
    (p.reflect.smoothAt_projection (by
      rw [p.reflect_reflect]
      exact hB_noNorth x hx)).continuousAt.continuousWithinAt
  let F : twoSphere → Euc2 := A.piecewise (f ∘ p.projection) (g ∘ p.reflect.projection)
  have hF : Continuous F := by
    apply continuous_piecewise
    · intro x hx
      have hxA : x ∈ A := hA.closure_eq ▸ frontier_subset_closure hx
      have hxB : x ∈ B := (closure_minimal hAcB hB) (frontier_subset_closure (by rwa [frontier_compl]))
      have hlat0 : p.latitude x = 0 := le_antisymm hxB hxA
      have heq : p.stereographic (p.projection x) = x := p.stereographic_projection (hA_noSouth x hxA)
      have hnorm : ‖p.projection x‖ = 1 := by
        have h1 := congrArg p.latitude heq
        rw [p.latitude_stereographic, hlat0, div_eq_zero_iff] at h1
        rcases h1 with hz | hz
        · nlinarith [norm_nonneg (p.projection x)]
        · exact (False.elim ((by positivity : 0 < 1 + ‖p.projection x‖ ^ 2).ne' hz))
      have hproj : p.reflect.projection x = p.projection x := by
        calc
          p.reflect.projection x = p.reflect.projection (p.stereographic (p.projection x)) :=
            congrArg p.reflect.projection heq.symm
          _ = sphereInversion (p.projection x) := p.reflect_projection_stereographic _
          _ = p.projection x := by simp [sphereInversion, hnorm]
      change f (p.projection x) = g (p.reflect.projection x)
      rw [hproj]
      exact hbdy _ hnorm
    · rw [hA.closure_eq]
      exact hf.comp hAcont hAproj
    · exact (hg.comp hBcont hBproj).mono (closure_minimal hAcB hB)
  have hF0 (x : twoSphere) : F x = 0 ↔ x = north := by
    by_cases hx : x ∈ A
    · rw [show F x = f (p.projection x) from Set.piecewise_eq_of_mem A _ _ hx,
        hfzero _ (hAproj hx)]
      constructor
      · intro hz
        have he := p.stereographic_projection (hA_noSouth x hx)
        rw [hz, p.zero_stereographic] at he
        exact he.symm
      · rintro rfl
        change p.projection p.pole = 0
        rw [← p.zero_stereographic, p.projection_stereographic]
    · rw [show F x = g (p.reflect.projection x) from Set.piecewise_eq_of_notMem A _ _ hx]
      exact iff_of_false (hgzero _ (hBproj (hAcB hx))) (fun he => hx (he.symm ▸ (show north ∈ A from by
        change 0 ≤ p.latitude p.pole; rw [p.latitude_pole]; norm_num)))
  have hEv : F =ᶠ[𝓝 north] f ∘ p.projection := by
    have hpos : 0 < p.latitude north := by change 0 < p.latitude p.pole; rw [p.latitude_pole]; norm_num
    have he : ∀ᶠ x in 𝓝 north, 0 < p.latitude x := (isOpen_lt continuous_const hlat).mem_nhds hpos
    exact he.mono fun x hx => Set.piecewise_eq_of_mem A _ _ (le_of_lt hx)
  have hprojN : p.projection north = 0 := by
    change p.projection p.pole = 0
    rw [← p.zero_stereographic, p.projection_stereographic]
  have hlocal : LocalDiffeoAt F north := by
    apply LocalDiffeoAt.congrNear _ hEv
    exact (p.localDiffeoAt_projection north_ne_south).join (hprojN.symm ▸ hfreg)
  let H := p.stereographic ∘ F
  have hH : Continuous H := (continuous_iff_continuousAt.mpr fun x =>
    (p.smoothAt_stereographic x).continuousAt).comp hF
  have hH0 (x : twoSphere) : H x = north ↔ x = north := by
    change p.stereographic (F x) = p.pole ↔ x = north
    rw [← p.zero_stereographic, p.stereographic_inj.eq_iff, hF0]
  have hHloc : LocalDiffeoAt H north := hlocal.join (p.inverseGerms_stereographic _).localDiffeoAt
  have hdegree := degree_of_unique_preimage hH hH0 hHloc
  have hzero : degree H = 0 := degree_eq_zero_of_omitted_point hH
    (fun x => p.stereographic_ne (F x))
  rw [hzero] at hdegree
  exact Units.ne_zero (localSign H north) hdegree.symm

section PacketObstruction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact packet-level form of the degree obstruction, for any continuous
normal-coordinate map on the permitted region whose normal derivative at
the meridian's center is regular. -/
theorem cdxS1_dualPacket_normal_obstruction
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    {S : FramedSurface} {Φ : complexTwoSpace → M} {V Z : Set M}
    (DS : P1BStep3SurfaceDualSpheres orient K_obs S Φ V Z 1)
    (ν : M → Euc2)
    (hν : ContinuousOn ν (V \ Z))
    (hνzero : ∀ x ∈ V \ Z, ν x = 0 ↔ x ∈ Φ '' S.image)
    (hνreg : LocalDiffeoAt (ν ∘ discCoreMap4D (DS.M0 0).disc) 0) : False := by
  let A := V \ Z
  let m := discCoreMap4D (DS.M0 0).disc
  let d := discCoreMap4D (DS.Δ0 0).disc
  have hm_cont : Continuous m :=
    (DS.M0 0).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hd_cont : Continuous d :=
    (DS.Δ0 0).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hm_sub : MapsTo m (closedBall (0 : Euc2) 1) A := by
    intro u hu
    rw [show m u = (DS.M0 0).disc.core ⟨u, hu⟩ from discCoreMap4D_eq_core (DS.M0 0).disc ⟨u, hu⟩]
    exact DS.sp_sub 0 (Or.inl (Or.inr ((DS.M0 0).disc.range_core_subset (mem_range_self _))))
  have hd_sub : MapsTo d (closedBall (0 : Euc2) 1) A := by
    intro u hu
    rw [show d u = (DS.Δ0 0).disc.core ⟨u, hu⟩ from discCoreMap4D_eq_core (DS.Δ0 0).disc ⟨u, hu⟩]
    exact DS.sp_sub 0 (Or.inl (Or.inl ((DS.Δ0 0).disc.range_core_subset (mem_range_self _))))
  apply cdxS1_no_single_normal_zero (ν ∘ m) (ν ∘ d)
    (hν.comp hm_cont.continuousOn hm_sub)
    (hν.comp hd_cont.continuousOn hd_sub) _ _ _ hνreg
  · intro u hu
    let p : attachingRegion :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu⟩
    have hm : m u = (DS.M0 0).disc.framing p.1 :=
      (DS.M0 0).disc.extMap_eq p.1
    have hd : d u = (DS.Δ0 0).disc.framing p.1 :=
      (DS.Δ0 0).disc.extMap_eq p.1
    change ν (m u) = ν (d u)
    rw [hm, hd, (DS.M0 0).disc.agrees_boundary p, (DS.Δ0 0).disc.agrees_boundary p]
  · intro u hu
    change ν (m u) = 0 ↔ u = 0
    rw [hνzero _ (hm_sub hu)]
    constructor
    · intro hx
      exact DS.M_core_S_only 0 ⟨u, hu⟩ ((discCoreMap4D_eq_core (DS.M0 0).disc ⟨u, hu⟩) ▸ hx)
    · rintro rfl
      change discCoreMap4D (DS.M0 0).disc 0 ∈ Φ '' S.image
      rw [DS.M_hit_eq 0, discCoreMap4D_eq_core _ ⟨DS.x_end 0, ball_subset_closedBall (DS.x_end_open 0)⟩]
      rw [(DS.z_props ⟨DS.x_end 0, ball_subset_closedBall (DS.x_end_open 0)⟩).2]
      have hz := (DS.z_props ⟨DS.x_end 0, ball_subset_closedBall (DS.x_end_open 0)⟩).1
      have hzrem := S.sites.remainingPlane_iff.mp hz.2
      refine mem_image_of_mem Φ (mem_image_of_mem S.parametrization
        (S.sites.plane_mem_surface ⟨ball_subset_closedBall hz.1, ?_⟩))
      intro h
      rcases mem_iUnion₂.mp h with ⟨p, hp, z, hz1, hzeq⟩
      apply hzrem p hp
      rw [← hzeq, p.op_parametrize]
      exact closedDisk_mem.mpr ((mem_ball_zero_iff.mp hz1).le.trans (by norm_num))
  · intro u hu hz
    have hs := (hνzero _ (hd_sub hu)).mp hz
    have hdmem : d u ∈ range (DS.Δ0 0).disc.framing := by
      rw [show d u = (DS.Δ0 0).disc.core ⟨u, hu⟩ from discCoreMap4D_eq_core (DS.Δ0 0).disc ⟨u, hu⟩]
      exact (DS.Δ0 0).disc.range_core_subset (mem_range_self _)
    exact Set.disjoint_left.mp (DS.Δ_V_disj_S 0) (Or.inl hdmem) hs

/-- A normal submersion annihilating the first tangent plane sends a
transverse second disk to a locally regular normal map. -/
theorem cdxS1_normal_transverse_regular
    {a b : Euc2 → M} {x y : Euc2} (ν : M → Euc2)
    (hEq : a x = b y)
    (ha : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ a x)
    (hb : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ b y)
    (ht : IsManifoldTransverseAt 4 a b x y)
    (hc : ContDiffAt ℝ ∞ (ν ∘ (chartAt Euc4 (a x)).symm) (chartAt Euc4 (a x) (a x)))
    (hs : Surjective (fderiv ℝ (ν ∘ (chartAt Euc4 (a x)).symm) (chartAt Euc4 (a x) (a x))))
    (hz : ν ∘ a =ᶠ[𝓝 x] (fun _ => 0))
    (hsm : SmoothAt (ν ∘ b) y) :
    LocalDiffeoAt (ν ∘ b) y := by
  let e := chartAt Euc4 (a x)
  let h := ν ∘ e.symm
  have hecd (q : M) (hq : q ∈ e.source) :
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e q :=
    (contMDiffOn_chart (x := a x)).contMDiffAt (e.open_source.mem_nhds hq)
  have hax : a x ∈ e.source := mem_chart_source Euc4 _
  have hby : b y ∈ e.source := hEq ▸ hax
  have ha_cd : ContDiffAt ℝ ∞ (e ∘ a) x :=
    contMDiffAt_iff_contDiffAt.mp ((hecd _ hax).comp x ha)
  have hb_cd : ContDiffAt ℝ ∞ (e ∘ b) y :=
    contMDiffAt_iff_contDiffAt.mp ((hecd _ hby).comp y hb)
  have ha_ev : h ∘ (e ∘ a) =ᶠ[𝓝 x] ν ∘ a :=
    (ha.continuousAt.eventually (e.open_source.mem_nhds hax)).mono fun z hz =>
      congrArg ν (e.left_inv hz)
  have hb_ev : h ∘ (e ∘ b) =ᶠ[𝓝 y] ν ∘ b :=
    (hb.continuousAt.eventually (e.open_source.mem_nhds hby)).mono fun z hz =>
      congrArg ν (e.left_inv hz)
  have hb_h : ContDiffAt ℝ ∞ h ((e ∘ b) y) := by
    change ContDiffAt ℝ ∞ h (e (b y))
    rw [← hEq]; exact hc
  let L := fderiv ℝ h (e (a x))
  let A := fderiv ℝ (e ∘ a) x
  let B := fderiv ℝ (e ∘ b) y
  have hL_A : L.comp A = 0 := by
    change (fderiv ℝ h ((e ∘ a) x)).comp (fderiv ℝ (e ∘ a) x) = 0
    rw [← fderiv_comp x (hc.differentiableAt (by simp)) (ha_cd.differentiableAt (by simp)), (ha_ev.trans hz).fderiv_eq]
    exact fderiv_const_apply (0 : Euc2)
  have hL_B : fderiv ℝ (ν ∘ b) y = L.comp B := by
    rw [← hb_ev.fderiv_eq, fderiv_comp y (hb_h.differentiableAt (by simp)) (hb_cd.differentiableAt (by simp))]
    change (fderiv ℝ h (e (b y))).comp B = L.comp B
    rw [← hEq]
  have hsp : LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap = ⊤ :=
    ht hEq
  have hsurj : Surjective (L.comp B) := by
    intro z
    obtain ⟨w, rfl⟩ := hs z
    have hw : w ∈ LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap := by
      rw [hsp]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hw
    obtain ⟨s, rfl⟩ := hu
    obtain ⟨t, rfl⟩ := hv
    refine ⟨t, ?_⟩
    change L (B t) = L w
    rw [← huv, map_add]
    have ha0 : L (A s) = 0 :=
      congrFun (congrArg DFunLike.coe hL_A) s
    change L (B t) = L (A s) + L (B t)
    rw [ha0, zero_add]
  apply LocalDiffeoAt.of_iso hsm
  rw [differential_eq_fderiv, hL_B]
  exact iso_surj hsurj

end PacketObstruction

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_no_single_normal_zero

#print axioms Poincare4DModern.Core.cdxS1_dualPacket_normal_obstruction

#print axioms Poincare4DModern.Core.cdxS1_normal_transverse_regular
