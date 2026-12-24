import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1RimSlide4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section Stage1PatchTarget

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Abstract open target ball inside `F.core '' OpenD2` on Stage 1 (`r₁.surface`), with constant
orientation sign `ε_F ∈ {±1}` and universal off-rim crossing slide into any point of `ball u_c ρ`. -/
structure P1BDirectStage1PatchTarget
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F) where
  u_c : Euc2
  ρ : ℝ
  hρ_pos : 0 < ρ
  pts : Euc2 → r₁.surface.sites.ambientSurface
  toF : Euc2 → ClosedD2
  hpts_surf : ∀ u ∈ ball u_c ρ, pts u ∈ r₁.surface.sites.surface
  hpts_inj : InjOn (fun u => ER.extra.T6.Φ (r₁.surface.parametrization (pts u))) (ball u_c ρ)
  htoF_open : ∀ u ∈ ball u_c ρ, (toF u).1 ∈ OpenD2
  htoF_eq : ∀ u ∈ ball u_c ρ, F.core (toF u) = ER.extra.T6.Φ (r₁.surface.parametrization (pts u))
  ε_F : ℤ
  hε_pm : ε_F = 1 ∨ ε_F = -1
  hSign : ∀ u ∈ ball u_c ρ, ∀ (α : Euc2 → M) (u₀ : Euc2),
    α u₀ = F.core (toF u) →
    manifoldTransverseSign4D P.orient (discCoreMap4D F) α (toF u).1 u₀ =
      ε_F * p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ α u₀ (pts u)
  slide_to_target : ∀ {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    {x₀ : r₁.surface.sites.ambientSurface}, x₀ ∈ r₁.surface.sites.regularInterior →
    ER.extra.T6.Φ (r₁.surface.parametrization x₀) ∉
      range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L →
    ∀ {u₁ : Euc2}, u₁ ∈ ball u_c ρ →
    ∀ {Ω_room Z_prot O_bdy X_forbid : Set M},
    IsOpen Ω_room → ER.extra.T6.Φ '' r₁.surface.image ⊆ Ω_room →
    IsOpen O_bdy → range b_C.map ⊆ O_bdy →
    O_bdy ⊆ Z_prot → OG.obstacleWExt ⊆ Z_prot →
    X_forbid.Finite →
    Disjoint (closure Z_prot)
      (ER.extra.T6.Φ '' (r₁.surface.parametrization '' (r₁.surface.sites.planeInclusion ''
        (ball (0 : ℂ) ER.t_rim ∩ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)))))) →
    (∀ p ∈ r₁.surface.sites.sites, Disjoint (closure Z_prot)
      (ER.extra.T6.Φ '' (r₁.surface.parametrization '' (r₁.surface.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))))) →
    ER.extra.T6.Φ (r₁.surface.parametrization x₀) ∈
      range C.disc.core ∩ ER.extra.T6.Φ '' r₁.surface.image →
    (range C.disc.core ∩ ER.extra.T6.Φ '' r₁.surface.image) \
      {ER.extra.T6.Φ (r₁.surface.parametrization x₀)} ⊆ X_forbid →
    ER.extra.T6.Φ (r₁.surface.parametrization x₀) ∉ X_forbid →
    F.core (toF u₁) ∉ X_forbid →
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) →
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v) →
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) →
    let p_pt := ER.extra.T6.Φ (r₁.surface.parametrization x₀)
    let q_pt := F.core (toF u₁)
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ ER.extra.T6.Φ '' r₁.surface.image =
        ((range C.disc.core ∩ ER.extra.T6.Φ '' r₁.surface.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C'.disc) u₀ (pts u₁) =
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C.disc) u₀ x₀)

/-- Helper: given a 4D flat chart `(W_G, inv_G)` around `ball u_c ρ ×ˢ {0}` whose `0`-slice `G` maps
`ball u_c ρ` into `F.core '' OpenD2`, extracts the smooth coordinate transition `τ : Euc2 → Euc2`
with constant nonzero Jacobian sign `s_τ ∈ {±1}` on `ball u_c ρ`! -/
private lemma p1bStep2_constant_sign_ball_to_F
    {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
    {W_G : Set Euc4} {G_4 : Euc4 → M} {inv_G : M → Euc4} {r_G : ℝ}
    (hrG_pos : 0 < r_G) (_hWG_o : IsOpen W_G) (hG4W_o : IsOpen (G_4 '' W_G))
    (hG4_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_4 W_G)
    (hinvG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_G (G_4 '' W_G))
    (hG_left : ∀ z ∈ W_G, inv_G (G_4 z) = z)
    {u_c : Euc2} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hBox_G : ∀ u ∈ closedBall u_c ρ, ∀ w : Euc2, ‖w‖ < r_G → euc2ProdToEuc4 (u, w) ∈ W_G)
    (hG_in_F : ∀ u ∈ closedBall u_c ρ, ∃ x : ClosedD2, x.1 ∈ OpenD2 ∧ F.core x = G_4 (euc2ProdToEuc4 (u, 0))) :
    ∃ (toF : Euc2 → ClosedD2) (s_τ : ℤ),
      (s_τ = 1 ∨ s_τ = -1) ∧
      (∀ u ∈ ball u_c ρ, (toF u).1 ∈ OpenD2 ∧ F.core (toF u) = G_4 (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u ∈ ball u_c ρ, ∀ (α : Euc2 → M) (u₀ : Euc2),
        α u₀ = F.core (toF u) →
        manifoldTransverseSign4D P.orient (discCoreMap4D F) α (toF u).1 u₀ =
          s_τ * manifoldTransverseSign4D P.orient α (fun v => G_4 (euc2ProdToEuc4 (v, 0))) u₀ u) := by
  classical
  let G : Euc2 → M := fun u => G_4 (euc2ProdToEuc4 (u, 0))
  have hG_cd_cl : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ G (closedBall u_c ρ) :=
    hG4_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun u hu => hBox_G u hu 0 (by simpa using hrG_pos))
  -- Build an open smooth inverse `inv_F` of `F.extMap` on open `U_int` containing compact `K_sub`!
  let U_int : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUint_open : IsOpen U_int :=
    (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  have hFst_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hUint_handle (z : Euc4) (hz : z ∈ U_int) : ∃ p : StandardHandle, handleToEuc4 p = z := by
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩)
    exact ⟨p, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hF_bij_U : ∀ z ∈ U_int, Function.Bijective (fderiv ℝ (chartAt Euc4 (F.extMap z) ∘ F.extMap) z) := by
    intro z hz; obtain ⟨p, rfl⟩ := hUint_handle z hz; exact hF_bij p
  let K_h : Set Euc4 := range handleToEuc4
  have hKh_cpt : IsCompact K_h := by
    have : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
      exact inferInstance
    exact isCompact_range (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  let K_sub : Set Euc4 := K_h ∩ F.extMap ⁻¹' (G '' closedBall u_c ρ)
  have hKsub_cpt : IsCompact K_sub :=
    hKh_cpt.inter_right (((isCompact_closedBall u_c ρ).image_of_continuousOn hG_cd_cl.continuousOn).isClosed.preimage
      F.contMDiff_extMap.continuous)
  have hKsub_U : K_sub ⊆ U_int := by
    rintro z ⟨⟨p, rfl⟩, ⟨u, hu, hEq⟩⟩
    obtain ⟨x, hxO, hxEq⟩ := hG_in_F u hu
    have hEqp : p = (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      hF_inj ((F.extMap_eq p).symm.trans (hEq.symm.trans hxEq.symm))
    rw [hEqp]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x.1, 0))).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x.1, 0))).2‖ < 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp [mem_ball_zero_iff.mp hxO]
  have hF_inj_K : InjOn F.extMap K_sub := by
    rintro _ ⟨⟨p₁, rfl⟩, _⟩ _ ⟨⟨p₂, rfl⟩, _⟩ hEq
    exact congrArg handleToEuc4 (hF_inj ((F.extMap_eq p₁).symm.trans (hEq.trans (F.extMap_eq p₂))))
  obtain ⟨W_F, inv_F, hWF_o, hKsub_WF, _, _, hFWF_o, hinvF_cd, hF_left, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUint_open hKsub_cpt hKsub_U
      F.contMDiff_extMap.contMDiffOn hF_bij_U hF_inj_K
  let τ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv_F (G u))).1
  have hG_cd_ball : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ G (ball u_c ρ) :=
    hG_cd_cl.mono Metric.ball_subset_closedBall
  have hτ_open_eq : ∀ u ∈ ball u_c ρ, ∃ x : ClosedD2, x.1 ∈ OpenD2 ∧ τ u = x.1 ∧ F.core x = G u := fun u hu => by
    obtain ⟨x, hxO, hEq⟩ := hG_in_F u (Metric.ball_subset_closedBall hu)
    let p_x : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpx_eq : F.extMap (handleToEuc4 p_x) = G u := (F.extMap_eq p_x).trans hEq
    have hp_K : handleToEuc4 p_x ∈ K_sub :=
      ⟨⟨p_x, rfl⟩, ⟨u, Metric.ball_subset_closedBall hu, hpx_eq.symm⟩⟩
    have h1 : inv_F (G u) = handleToEuc4 p_x := by
      rw [← hpx_eq]; exact hF_left _ (hKsub_WF hp_K)
    have h2 : τ u = x.1 := by dsimp [τ]; rw [h1]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    exact ⟨x, hxO, h2, hEq⟩
  have hτ_prop : ∀ u ∈ ball u_c ρ, τ u ∈ OpenD2 := fun u hu => by
    obtain ⟨x, hxO, h2, _⟩ := hτ_open_eq u hu; exact h2 ▸ hxO
  have hτ_core : ∀ (u : Euc2) (hu : u ∈ ball u_c ρ),
      F.core ⟨τ u, Metric.ball_subset_closedBall (hτ_prop u hu)⟩ = G u := fun u hu => by
    obtain ⟨x, _, h2, hEq⟩ := hτ_open_eq u hu
    have hsub : (⟨τ u, Metric.ball_subset_closedBall (hτ_prop u hu)⟩ : ClosedD2) = x := Subtype.ext h2
    rw [hsub]; exact hEq
  have hτ_cd : ContDiffOn ℝ ∞ τ (ball u_c ρ) := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_F ∘ G) (ball u_c ρ) :=
      hinvF_cd.comp hG_cd_ball fun u hu => by
        obtain ⟨x, _, _, hEq⟩ := hτ_open_eq u hu
        let p_x : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpx_eq : F.extMap (handleToEuc4 p_x) = G u := (F.extMap_eq p_x).trans hEq
        have hp_K : handleToEuc4 p_x ∈ K_sub :=
          ⟨⟨p_x, rfl⟩, ⟨u, Metric.ball_subset_closedBall hu, hpx_eq.symm⟩⟩
        exact ⟨handleToEuc4 p_x, hKsub_WF hp_K, hpx_eq⟩
    exact contMDiffOn_iff_contDiffOn.mp (hFst_cd.contMDiff.comp_contMDiffOn h1)
  have hτ_det_ne : ∀ u ∈ ball u_c ρ, LinearMap.det (fderiv ℝ τ u).toLinearMap ≠ 0 := fun u hu => by
    let σ : Euc2 → Euc2 := fun v => (euc4ToEuc2Prod (inv_G (discCoreMap4D F v))).1
    have hG_at : G u ∈ G_4 '' W_G := mem_image_of_mem G_4 (hBox_G u (Metric.ball_subset_closedBall hu) 0 (by simpa using hrG_pos))
    have hFτ_eq : discCoreMap4D F (τ u) = G u := by
      rw [discCoreMap4D_eq_core F ⟨τ u, Metric.ball_subset_closedBall (hτ_prop u hu)⟩]
      exact hτ_core u hu
    have hσ_diff : DifferentiableAt ℝ σ (τ u) := by
      have hFc : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) (τ u) :=
        F.contMDiff_extMap.contMDiffAt.comp (τ u)
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hiG : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_G (discCoreMap4D F (τ u)) :=
        hinvG_cd.contMDiffAt (hG4W_o.mem_nhds (hFτ_eq.symm ▸ hG_at))
      exact (contMDiffAt_iff_contDiffAt.mp (hFst_cd.contMDiff.contMDiffAt.comp (τ u) (hiG.comp (τ u) hFc))).differentiableAt (by simp)
    have hτ_diff : DifferentiableAt ℝ τ u := (hτ_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hev : σ ∘ τ =ᶠ[𝓝 u] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun u' hu' => by
      change (euc4ToEuc2Prod (inv_G (discCoreMap4D F (τ u')))).1 = u'
      rw [discCoreMap4D_eq_core F ⟨τ u', Metric.ball_subset_closedBall (hτ_prop u' hu')⟩,
        hτ_core u' hu', hG_left _ (hBox_G u' (Metric.ball_subset_closedBall hu') 0 (by simpa using hrG_pos))]
      exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    have hcomp : (fderiv ℝ σ (τ u)).comp (fderiv ℝ τ u) = ContinuousLinearMap.id ℝ Euc2 := by
      have h1 := (hσ_diff.hasFDerivAt.comp u hτ_diff.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at h1; exact h1.symm
    have hmul := LinearMap.det_comp (fderiv ℝ σ (τ u)).toLinearMap (fderiv ℝ τ u).toLinearMap
    rw [show (fderiv ℝ σ (τ u)).toLinearMap ∘ₗ (fderiv ℝ τ u).toLinearMap = LinearMap.id from
      LinearMap.ext fun v => congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v) hcomp, LinearMap.det_id] at hmul
    exact right_ne_zero_of_mul_eq_one hmul.symm
  -- Constant sign of `det(D τ)` on connected open ball `ball u_c ρ`!
  let detFn : Euc2 → ℝ := fun u => LinearMap.det (fderiv ℝ τ u).toLinearMap
  have hdet_cont : ContinuousOn detFn (ball u_c ρ) := by
    have hfd : ContinuousOn (fderiv ℝ τ) (ball u_c ρ) :=
      (hτ_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := 1) (by simp)).continuousOn.congr fun u hu =>
        (fderivWithin_of_isOpen isOpen_ball hu).symm
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hEq_det : detFn = fun u => (fderiv ℝ τ u (b2 0)) 0 * (fderiv ℝ τ u (b2 1)) 1 -
        (fderiv ℝ τ u (b2 1)) 0 * (fderiv ℝ τ u (b2 0)) 1 := funext fun u => by
      dsimp [detFn]; rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      have hE (i j : Fin 2) : LinearMap.toMatrix b2 b2 (fderiv ℝ τ u).toLinearMap i j = (fderiv ℝ τ u (b2 j)) i := by
        rw [LinearMap.toMatrix_apply]; simp [b2]
      rw [hE, hE, hE, hE]
    have hEntry (i j : Fin 2) : ContinuousOn (fun u => (fderiv ℝ τ u (b2 j)) i) (ball u_c ρ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ Euc2 (b2 j)).continuous)).comp_continuousOn hfd
    rw [hEq_det]
    exact ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 0 1).mul (hEntry 1 0))
  have hSign_const : (∀ u ∈ ball u_c ρ, 0 < detFn u) ∨ (∀ u ∈ ball u_c ρ, detFn u < 0) := by
    have hNoCross : ∀ u ∈ ball u_c ρ, ∀ v ∈ ball u_c ρ, detFn u < 0 → 0 < detFn v → False := fun u hu v hv hneg hpos => by
      let seg : ℝ → Euc2 := fun t => (1 - t) • u + t • v
      have hseg_in : MapsTo seg (Icc 0 1) (ball u_c ρ) := fun t ht =>
        (convex_ball u_c ρ) hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hseg_cont : ContinuousOn (detFn ∘ seg) (Icc 0 1) :=
        hdet_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn hseg_in
      have h0 : (0 : ℝ) ∈ (detFn ∘ seg) '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hseg_cont
          ⟨by simp [seg]; exact hneg.le, by simp [seg]; exact hpos.le⟩
      obtain ⟨t, ht, ht0⟩ := h0
      exact hτ_det_ne (seg t) (hseg_in ht) ht0
    by_cases hpos : 0 < detFn u_c
    · left; intro u hu; by_contra hle; push Not at hle
      exact hNoCross u hu u_c (mem_ball_self hρ_pos) (lt_of_le_of_ne hle (hτ_det_ne u hu)) hpos
    · right; intro u hu; by_contra hge; push Not at hge
      have hneg0 : detFn u_c < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hτ_det_ne u_c (mem_ball_self hρ_pos))
      exact hNoCross u_c (mem_ball_self hρ_pos) u hu hneg0 (lt_of_le_of_ne hge (hτ_det_ne u hu).symm)
  let toF : Euc2 → ClosedD2 := fun u =>
    if h : u ∈ ball u_c ρ then ⟨τ u, Metric.ball_subset_closedBall (hτ_prop u h)⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  let s_τ : ℤ := if 0 < detFn u_c then 1 else -1
  refine ⟨toF, s_τ, by dsimp [s_τ]; split_ifs <;> simp, fun u hu => ?_, fun u hu α u₀ hEq => ?_⟩
  · dsimp [toF]; simp only [hu, ↓reduceDIte]; exact ⟨hτ_prop u hu, hτ_core u hu⟩
  · have htoF_u : (toF u).1 = τ u := by dsimp [toF]; simp [hu]
    have hG_ev : G =ᶠ[𝓝 u] discCoreMap4D F ∘ τ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun u' hu' => by
      change G u' = discCoreMap4D F (τ u')
      rw [discCoreMap4D_eq_core F ⟨τ u', Metric.ball_subset_closedBall (hτ_prop u' hu')⟩]
      exact (hτ_core u' hu').symm
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F (τ u)) ∘ discCoreMap4D F) (τ u) := by
      have hFc : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) (τ u) :=
        F.contMDiff_extMap.contMDiffAt.comp (τ u)
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (discCoreMap4D F (τ u))) (discCoreMap4D F (τ u)) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (τ u) hFc)).differentiableAt (by simp)
    have hτ_diff : DifferentiableAt ℝ τ u := (hτ_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hEq_G : α u₀ = G u := hEq.trans (by dsimp [toF]; simp only [hu, ↓reduceDIte]; exact hτ_core u hu)
    have hSwap1 : manifoldTransverseSign4D P.orient α G u₀ u = manifoldTransverseSign4D P.orient G α u u₀ :=
      (manifoldTransverseSign4D_swap P.orient hEq_G).symm
    have hCongr : manifoldTransverseSign4D P.orient G α u u₀ =
        manifoldTransverseSign4D P.orient (discCoreMap4D F ∘ τ) α u u₀ :=
      p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hG_ev EventuallyEq.rfl
    have hComp := manifoldTransverseSign4D_comp_diffeo_left P.orient hF_diff hτ_diff (hτ_det_ne u hu) (β := α) (y := u₀)
    rw [hSwap1, hCongr, hComp, htoF_u]
    rcases hSign_const with hAllPos | hAllNeg
    · have h1 := hAllPos u_c (mem_ball_self hρ_pos); have h2 := hAllPos u hu
      dsimp [s_τ, detFn] at h1 h2 ⊢; simp [h1, h2]
    · have h1 := hAllNeg u_c (mem_ball_self hρ_pos); have h2 := hAllNeg u hu
      dsimp [s_τ, detFn] at h1 h2 ⊢; simp [not_lt.mpr h1.le, not_lt.mpr h2.le]

/-- Helper: every point `t₀ ∈ puncturedTorus` has a preimage `z₀ ∈ square` under `torusParam`,
and any open neighborhood of `z₀` meets `openUnitSquare \ punctureDisk.closedDisk`! -/
private lemma p1bStep2_exists_torus_openSquare_near {t₀ : twoTorus} (ht₀ : t₀ ∈ puncturedTorus)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_pre : ∀ z : ℂ, torusParam z = t₀ → z ∈ U) :
    ∃ w₁ ∈ U, w₁ ∈ openUnitSquare ∧ (1 / 64 : ℝ) < ‖w₁ - squareCenter‖ := by
  let a : ℝ := argumentLift 0 t₀.1; let b : ℝ := argumentLift 0 t₀.2
  have ha : a ∈ Ico (0 : ℝ) 1 := by simpa [a] using argumentLift_mem 0 t₀.1
  have hb : b ∈ Ico (0 : ℝ) 1 := by simpa [b] using argumentLift_mem 0 t₀.2
  let z₀ : ℂ := toComplex a b
  have hz₀_eq : torusParam z₀ = t₀ := Prod.ext (by simp [z₀, torusParam, a]) (by simp [z₀, torusParam, b])
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ (hU_pre z₀ hz₀_eq)
  have hz₀_ge : (1 / 64 : ℝ) ≤ ‖z₀ - squareCenter‖ := by
    by_contra! hlt
    let q : ℂ := (64 : ℝ) • (z₀ - squareCenter)
    have hq_norm : ‖q‖ < 1 := by dsimp [q]; rw [norm_mul, Complex.norm_ofNat]; linarith
    have hq_eq : punctureDisk.parametrize q = z₀ := by dsimp [q]; rw [ScaledDisk.parametrize]; simp [Complex.real_smul]
    exact ht₀ ⟨q, mem_ball_zero_iff.mpr hq_norm, by simp [diskInTorus, hq_eq, hz₀_eq]⟩
  by_cases hIn : z₀ ∈ openUnitSquare
  · have hdb : 0 < min (min a (1 - a)) (min b (1 - b)) :=
      lt_min (lt_min (by simpa [z₀] using hIn.1.1) (sub_pos.mpr (by simpa [z₀] using hIn.1.2)))
        (lt_min (by simpa [z₀] using hIn.2.1) (sub_pos.mpr (by simpa [z₀] using hIn.2.2)))
    let η : ℝ := min (r / 2) (min (min a (1 - a)) (min b (1 - b)) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hdb)
    have hd_pos : 0 < ‖z₀ - squareCenter‖ := lt_of_lt_of_le (by norm_num) hz₀_ge
    let w₁ : ℂ := z₀ + (η / ‖z₀ - squareCenter‖) • (z₀ - squareCenter)
    have hw₁_d : ‖w₁ - z₀‖ = η := by
      dsimp [w₁]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hη_pos.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
    have h1 := abs_le.mp (show |w₁.re - a| ≤ η by simpa [z₀, hw₁_d] using Complex.abs_re_le_norm (w₁ - z₀))
    have h2 := abs_le.mp (show |w₁.im - b| ≤ η by simpa [z₀, hw₁_d] using Complex.abs_im_le_norm (w₁ - z₀))
    have hη_le : η ≤ min (min a (1 - a)) (min b (1 - b)) / 2 := min_le_right _ _
    refine ⟨w₁, hr_sub (by rw [Metric.mem_ball, dist_eq_norm, hw₁_d]; linarith [min_le_left (r / 2) (min (min a (1 - a)) (min b (1 - b)) / 2)]),
      ⟨⟨by linarith [min_le_left (min a (1 - a)) (min b (1 - b)), min_le_left a (1 - a)],
        by linarith [min_le_left (min a (1 - a)) (min b (1 - b)), min_le_right a (1 - a)]⟩,
       ⟨by linarith [min_le_right (min a (1 - a)) (min b (1 - b)), min_le_left b (1 - b)],
        by linarith [min_le_right (min a (1 - a)) (min b (1 - b)), min_le_right b (1 - b)]⟩⟩, ?_⟩
    have hsub : w₁ - squareCenter = ((1 + η / ‖z₀ - squareCenter‖ : ℝ) : ℂ) * (z₀ - squareCenter) := by dsimp [w₁]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  · let δ : ℝ := min (r / 4) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let a' : ℝ := if a < 1 / 2 then a + δ else a - δ; let b' : ℝ := if b < 1 / 2 then b + δ else b - δ
    let w₁ : ℂ := toComplex a' b'
    have hre : |(w₁ - z₀).re| = δ := by dsimp [w₁, z₀, a']; split_ifs <;> simp [abs_of_pos hδ_pos]
    have him : |(w₁ - z₀).im| = δ := by dsimp [w₁, z₀, b']; split_ifs <;> simp [abs_of_pos hδ_pos]
    have hle2 : ‖w₁ - z₀‖ ≤ 2 * δ := by linarith [Complex.norm_le_abs_re_add_abs_im (w₁ - z₀)]
    have hz₀_far : (1 / 2 : ℝ) ≤ ‖z₀ - squareCenter‖ := by
      have h0 : a = 0 ∨ b = 0 := by
        by_contra h; push Not at h
        exact hIn ⟨⟨lt_of_le_of_ne ha.1 (Ne.symm h.1), ha.2⟩, ⟨lt_of_le_of_ne hb.1 (Ne.symm h.2), hb.2⟩⟩
      rcases h0 with ha0 | hb0
      · exact (by simp [z₀, ha0] : (1 / 2 : ℝ) = |(z₀ - squareCenter).re|).trans_le (Complex.abs_re_le_norm _)
      · exact (by simp [z₀, hb0] : (1 / 2 : ℝ) = |(z₀ - squareCenter).im|).trans_le (Complex.abs_im_le_norm _)
    have htri : ‖z₀ - squareCenter‖ - ‖w₁ - squareCenter‖ ≤ ‖w₁ - z₀‖ := by
      have h := norm_sub_norm_le (z₀ - squareCenter) (w₁ - squareCenter)
      rwa [show (z₀ - squareCenter) - (w₁ - squareCenter) = -(w₁ - z₀) by ring, norm_neg] at h
    refine ⟨w₁, hr_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_left (r / 4) (1 / 8)]),
      ⟨⟨by change 0 < (toComplex a' b').re; rw [toComplex_re]; dsimp [a']; split_ifs <;> linarith [ha.1, ha.2, min_le_right (r / 4) (1 / 8)],
        by change (toComplex a' b').re < 1; rw [toComplex_re]; dsimp [a']; split_ifs <;> linarith [ha.1, ha.2, min_le_right (r / 4) (1 / 8)]⟩,
       ⟨by change 0 < (toComplex a' b').im; rw [toComplex_im]; dsimp [b']; split_ifs <;> linarith [hb.1, hb.2, min_le_right (r / 4) (1 / 8)],
        by change (toComplex a' b').im < 1; rw [toComplex_im]; dsimp [b']; split_ifs <;> linarith [hb.1, hb.2, min_le_right (r / 4) (1 / 8)]⟩⟩,
      by linarith [htri, hle2, min_le_right (r / 4) (1 / 8), hz₀_far]⟩

/-- Public helper: `range (D.Q.dual l).framing` is disjoint from BOTH `range E.T6.collar.collarMap`
AND `E.T6.Φ '' E.T6.L`! -/
theorem p1bStep2_dual_disj_collar_L
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l) :
    Disjoint (range (D.Q.dual l).framing) (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) := by
  rw [disjoint_left]; rintro _ ⟨⟨s, v₀⟩, rfl⟩ hx
  rcases hx with hcol | hL
  · exact disjoint_left.mp E.dual_collar_clear (mem_range_self _) hcol
  · have hs : s = D.Q.hitSphere l :=
      (p1bStep2_stage1_dual_unique_hit E v₀ s).mp (Or.inl (image_mono subset_union_right hL))
    subst hs
    have hEq0 : (D.Q.dual l).framing (D.Q.hitSphere l, v₀) =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + D.Q.patchRadius l • v₀.1, 0)) := by
      rw [← D.Q.patch_center l, D.Q.product_patch l ⟨0, mem_closedBall_self zero_le_one⟩ v₀]
    rw [hEq0] at hL
    obtain ⟨_, ⟨⟨w', v'⟩, ⟨hlo', hhi', hv'⟩, rfl⟩, hEqL⟩ := E.collar_L_sub_pushBox (Or.inr hL)
    let S1 := (D.G_W l).stage1
    have hstr := D.Q.patchBase_strict l v₀
    have hw'1 : ‖w'‖ ≤ 1 := by
      have hm : w' ∈ D.Q.diskReparam l '' ClosedD2 :=
        ⟨(D.Q.diskReparam l).symm w', mem_closedBall_zero_iff.mpr hhi', (D.Q.diskReparam l).apply_symm_apply w'⟩
      rw [D.Q.diskReparam_closed l] at hm; exact mem_closedBall_zero_iff.mp hm
    have hw'_pd : ∀ j, punctureRadius S1.toThickened.genus ≤ ‖w' - punctureCenter S1.toThickened.genus j‖ := fun j => by
      by_contra! hlt
      have h2 := E.hδ_push_punc j ((D.Q.diskReparam l).symm w') (by rw [(D.Q.diskReparam l).apply_symm_apply]; exact hlt.le)
      linarith [E.hδ_push_pos]
    let p₁ : StandardHandle := (⟨w', mem_closedBall_zero_iff.mpr hw'1⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
    let p₂ : StandardHandle := (⟨_, mem_closedBall_zero_iff.mpr hstr.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hEq4 := S1.injOn_base ⟨p₁, hw'_pd, rfl⟩ ⟨p₂, fun j => (hstr.2 j).le, rfl⟩ hEqL
    have hww' : w' = D.Q.hitBase l + D.Q.patchRadius l • v₀.1 := by
      simpa [handleToEuc4, p₁, p₂] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq4
    linarith [hww' ▸ hlo', E.hδ_push_patch v₀, E.hδ_push_pos]

set_option maxHeartbeats 2400000 in
/-- **Main Target Constructor (`p1bStep2_stage1_patch_target`)**:
Constructs a `P1BDirectStage1PatchTarget` inside `F.core '' OpenD2` for ANY Stage-1 flat patch `F`! -/
theorem p1bStep2_stage1_patch_target
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
    (hF_dual : range F.framing ⊆ range (D.Q.dual l).framing)
    (hF_core_r1 : range F.core ⊆ ER.extra.T6.Φ '' r₁.surface.image)
    (hF_base : range F.framing ∩ ER.extra.T6.baseCarrier ⊆ range F.core) :
    Nonempty (P1BDirectStage1PatchTarget ER hT F) := by
  classical
  let E := ER.extra
  let Φ_e := E.T6.Φ
  let W_e := E.T6.W
  have hW_o : IsOpen W_e := E.T6.openW
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_e W_e := E.T6.smooth
  have hΦ_inj : InjOn Φ_e W_e := E.T6.injective
  have hΦ_reg : ∀ y ∈ W_e, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_e y) ∘ Φ_e) y) := E.T6.regular
  have hImg_sub : r₁.surface.image ⊆ W_e := fun y hy =>
    E.T6.base_sub (Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hy))
  have hDual_disj_colL := p1bStep2_dual_disj_collar_L E
  have hFInt_open : IsOpen (F.framing '' handleInterior) :=
    framing_open_on_interior_of_bijective_fderiv F hF_bij handleInterior Subset.rfl
      ((isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)))
  have hFInt_r1 : ∀ x ∈ r₁.surface.sites.surface,
      Φ_e (r₁.surface.parametrization x) ∈ F.framing '' handleInterior →
      ∃ u : ClosedD2, u.1 ∈ OpenD2 ∧ F.core u = Φ_e (r₁.surface.parametrization x) := fun x hx hInt => by
    have hbase : Φ_e (r₁.surface.parametrization x) ∈ E.T6.baseCarrier :=
      Or.inl (mem_image_of_mem Φ_e (Or.inl (by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl (mem_image_of_mem _ hx))))
    obtain ⟨p, hpInt, hpEq⟩ := hInt
    obtain ⟨u, huEq⟩ := hF_base ⟨⟨p, hpEq⟩, hbase⟩
    have hEqp : p = (u, ⟨0, mem_closedBall_self zero_le_one⟩) := hF_inj (hpEq.trans huEq.symm)
    rw [hEqp] at hpInt
    exact ⟨u, hpInt.1, huEq⟩
  let u0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have h0_mem : F.core u0 ∈ Φ_e '' r₁.surface.image := hF_core_r1 (mem_range_self u0)
  obtain ⟨_, ⟨x₀, hx₀_s, rfl⟩, h0_eq⟩ := h0_mem
  have h0_nRim : Φ_e (r₁.surface.parametrization x₀) ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L := fun h =>
    disjoint_left.mp hDual_disj_colL (hF_dual (F.range_core_subset ⟨u0, h0_eq.symm⟩)) h
  have h0_Int : Φ_e (r₁.surface.parametrization x₀) ∈ F.framing '' handleInterior :=
    ⟨(u0, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩, h0_eq.symm⟩
  -- Split by `r₁.surface.sites.mem_surface_iff`: planar vs torus!
  have hSites_rim := ER.stage1_sites_in_rim r₁ h₁ hT
  have hCollar_iff := ER.stage1_collar_L_iff r₁ h₁ hT
  have hrem_sub_src : r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) ⊆ r₁.surface.sites.planeChartSource := fun z hz => by
    rw [HandleSites.planeChartSource, r₁.surface.sites.remainingPlane_iff]
    intro p hp hm
    exact r₁.surface.sites.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
  -- Common off-rim helper: slide any off-rim `x ∈ regularInterior` to any planar `z₁ ∈ ball 0 t_rim ∩ remPlane(3/4)`!
  have hSlide_to_plane : ∀ {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
      {x : r₁.surface.sites.ambientSurface} (_ : x ∈ r₁.surface.sites.regularInterior)
      (_ : Φ_e (r₁.surface.parametrization x) ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L)
      {z₁ : ℂ} (_ : z₁ ∈ ball (0 : ℂ) ER.t_rim) (_ : z₁ ∈ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)))
      {Ω_room Z_prot O_bdy X_forbid : Set M} (_ : IsOpen Ω_room) (_ : Φ_e '' r₁.surface.image ⊆ Ω_room)
      (_ : IsOpen O_bdy) (_ : range b_C.map ⊆ O_bdy) (_ : O_bdy ⊆ Z_prot) (_ : OG.obstacleWExt ⊆ Z_prot) (_ : X_forbid.Finite)
      (_ : Disjoint (closure Z_prot) (Φ_e '' (r₁.surface.parametrization '' (r₁.surface.sites.planeInclusion '' (ball (0 : ℂ) ER.t_rim ∩ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)))))))
      (_ : ∀ p ∈ r₁.surface.sites.sites, Disjoint (closure Z_prot) (Φ_e '' (r₁.surface.parametrization '' (r₁.surface.sites.torusInclusion p '' (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
      (_ : Φ_e (r₁.surface.parametrization x) ∈ range C.disc.core ∩ Φ_e '' r₁.surface.image)
      (_ : (range C.disc.core ∩ Φ_e '' r₁.surface.image) \ {Φ_e (r₁.surface.parametrization x)} ⊆ X_forbid)
      (_ : Φ_e (r₁.surface.parametrization x) ∉ X_forbid) (_ : Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion z₁)) ∉ X_forbid)
      (_ : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
      (_ : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v → IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
      (_ : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2, discCoreMap4D C.disc u = discCoreMap4D C.disc v → discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w),
      let p_pt := Φ_e (r₁.surface.parametrization x); let q_pt := Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion z₁))
      ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C) (O_X : Set M),
        IsOpen O_X ∧ X_forbid ⊆ O_X ∧ (∀ y ∉ Ω_room, Φ y = y) ∧ (∀ y ∈ Z_prot, Φ y = y) ∧ (∀ y ∈ O_X, Φ y = y) ∧ Φ p_pt = q_pt ∧
        range C'.disc.framing = Φ '' range C.disc.framing ∧ range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
        range C'.disc.core = Φ '' range C.disc.core ∧ (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
        range C'.disc.core ∩ Φ_e '' r₁.surface.image = ((range C.disc.core ∩ Φ_e '' r₁.surface.image) \ {p_pt}) ∪ {q_pt} ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2, discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
        discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt → p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C'.disc) u₀ (r₁.surface.sites.planeInclusion z₁) = p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) u₀ x) := by
    intro b_C C x hx_reg hx_rim z₁ hz₁_b hz₁_r Ω_room Z_prot O_bdy X_forbid
      hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z hX_fin hZ_disj_pl hZ_disj_tor
      hp_mem hOther_X hp_nX hq_nX h_dp_open h_tr h_no_triple p_pt q_pt
    rcases r₁.surface.sites.mem_surface_iff.mp hx_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
    · have hz_lt : ‖z‖ < ER.t_rim := by
        by_contra! hge; exact hx_rim ((hCollar_iff _ hx_reg.1.1).mpr ⟨z, hz, hge, rfl⟩)
      have hz_rem : z ∈ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
        rw [r₁.surface.sites.remainingPlane_iff]; intro q hq hm
        linarith [r₁.surface.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
      exact p1bStep2_slide_plane_to_plane_in_ball P.orient C r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub
        ER.ht_rim_pos ER.ht_rim_lt.le hSites_rim (mem_ball_zero_iff.mpr hz_lt) hz₁_b hz_rem hz₁_r
        hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z hX_fin hZ_disj_pl hp_mem hOther_X hp_nX hq_nX
        h_dp_open h_tr h_no_triple
    · have ht_nax : t ∉ axes :=
        (r₁.surface.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx_reg.2
      have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
        rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
      obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
      have hsq_open : IsOpen openUnitSquare :=
        (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
      have hsq_conv : Convex ℝ openUnitSquare := fun a ha b hb s t hs ht hst => by
        refine ⟨?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        · exact convex_Ioo (0 : ℝ) 1 ha.1 hb.1 hs ht hst
        · exact convex_Ioo (0 : ℝ) 1 ha.2 hb.2 hs ht hst
      by_cases hpq : p_pt = q_pt
      · refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hpq, by simp [SmoothDiffeo4D.refl], subset_union_left,
          by simp [SmoothDiffeo4D.refl], fun _ => rfl, ?_, h_dp_open, h_tr, h_no_triple, rfl, EventuallyEq.rfl, fun u₀ _ _ => ?_⟩
        · rw [hpq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
          exact ⟨fun hy => by by_cases h : y = q_pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
            by rintro (⟨hy, _⟩ | rfl); exact hy; exact hpq ▸ hp_mem⟩
        · have hz₁_surf : r₁.surface.sites.planeInclusion z₁ ∈ r₁.surface.sites.surface :=
            (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz₁_r)).mpr
              (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz₁_b).le.trans ER.ht_rim_lt.le))
          have hxEq : r₁.surface.sites.torusInclusion p (torusParam w₀) = r₁.surface.sites.planeInclusion z₁ :=
            r₁.surface.embeddingOn_parametrization.injOn hx_reg.1.1 hz₁_surf
              (hΦ_inj (hImg_sub (mem_image_of_mem _ hx_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz₁_surf)) hpq)
          rw [hxEq]
      · obtain ⟨θ, Φ₁, C₁, O_X₁, hθ_unit, hmid_nX₁, hOX₁_o, hX₁_OX₁, hΦ₁_out, hΦ₁_Z, hΦ₁_OX₁, hΦ₁p,
            hFr₁_eq, hFr₁_sub, hCo₁_eq, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
          p1bStep2_slide_torus_to_seam P.orient C r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
            hsq_open hsq_conv Subset.rfl
            (by rintro _ ⟨u, hu, rfl⟩; exact punctureDisk_mem_openUnitSquare (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num))
            hw₀.1 hw₀.2 hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z (hX_fin.union (finite_singleton q_pt))
            (hZ_disj_tor p hp) hp_mem (hOther_X.trans subset_union_left)
            (fun h => h.elim hp_nX hpq) h_dp_open h_tr h_no_triple
        let z_mid : ℂ := p.parametrize θ
        let mid_pt : M := Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion z_mid))
        have hzmid_ball : z_mid ∈ ball (0 : ℂ) ER.t_rim := mem_ball_zero_iff.mpr
          (hSites_rim p hp z_mid (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr
            (by rw [ScaledDisk.op_parametrize, mem_sphere_zero_iff_norm.mp hθ_unit]; norm_num))))
        have hzmid_rem : z_mid ∈ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
          have hpd := r₁.surface.sites.circle_mem_puncturedDisk hp hθ_unit
          rw [r₁.surface.sites.remainingPlane_iff]; intro q hq hm
          linarith [r₁.surface.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
        have hmid_mem₁ : mid_pt ∈ range C₁.disc.core ∩ Φ_e '' r₁.surface.image := by rw [hHit₁]; exact Or.inr rfl
        have hOther₁ : (range C₁.disc.core ∩ Φ_e '' r₁.surface.image) \ {mid_pt} ⊆ X_forbid := by
          rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩; exact hOther_X hy; exact (hne rfl).elim
        obtain ⟨Φ₂, C₂, O_X₂, hOX₂_o, hX_OX₂, hΦ₂_out, hΦ₂_Z, hΦ₂_OX₂, hΦ₂p,
            hFr₂_eq, hFr₂_sub, hCo₂_eq, hCo₂_pt, hHit₂, hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hsign₂⟩ :=
          p1bStep2_slide_plane_to_plane_in_ball P.orient C₁ r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub
            ER.ht_rim_pos ER.ht_rim_lt.le hSites_rim hzmid_ball hz₁_b hzmid_rem hz₁_r
            hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z hX_fin hZ_disj_pl hmid_mem₁ hOther₁
            (fun h => hmid_nX₁ (Or.inl h)) hq_nX hdp₁ htr₁ hnt₁
        refine ⟨Φ₁.trans Φ₂, C₂, O_X₁ ∩ O_X₂, hOX₁_o.inter hOX₂_o,
          subset_inter (subset_union_left.trans hX₁_OX₁) hX_OX₂,
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_out y hy, hΦ₂_out y hy],
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_Z y hy, hΦ₂_Z y hy],
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_OX₁ y hy.1, hΦ₂_OX₂ y hy.2],
          by change Φ₂ (Φ₁ p_pt) = q_pt; rw [hΦ₁p, hΦ₂p],
          by rw [hFr₂_eq, hFr₁_eq, ← image_comp]; rfl,
          hFr₂_sub.trans (union_subset hFr₁_sub subset_union_right),
          by rw [hCo₂_eq, hCo₁_eq, ← image_comp]; rfl,
          fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
          ?_, hdp₂, htr₂, hnt₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
        · rw [hHit₂, hHit₁]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
          constructor
          · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
            · exact Or.inl ⟨hy, hnp⟩
            · exact (hnm rfl).elim
            · exact Or.inr rfl
          · rintro (⟨hy, hnp⟩ | rfl)
            · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX₁ (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
            · exact Or.inr rfl
        · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
          exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)
  -- Now construct the target ball from `x₀` (`Case 1`: planar, `Case 2`: torus)!
  rcases r₁.surface.sites.mem_surface_iff.mp hx₀_s with ⟨z₀, hz₀, rfl⟩ | ⟨p_F, hp_F, t₀, ht₀, rfl⟩
  · -- Case 1: `x₀ = planeInclusion z₀` inside `ball 0 t_rim ∩ remainingPlane (closedDisk (3/4))`!
    have hz₀_lt : ‖z₀‖ < ER.t_rim := by
      by_contra! hge; exact h0_nRim ((hCollar_iff _ hx₀_s).mpr ⟨z₀, hz₀, hge, rfl⟩)
    have hz₀_rem : z₀ ∈ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
      rw [r₁.surface.sites.remainingPlane_iff]; intro q hq hm
      linarith [r₁.surface.sites.mem_puncturedPlane_iff.mp hz₀.2 q hq, closedDisk_mem.mp hm]
    let U_pl : Set ℂ := ball (0 : ℂ) ER.t_rim ∩ r₁.surface.sites.remainingPlane (closedDisk (3 / 4))
    have hUpl_open : IsOpen U_pl := by
      have hcpt : IsCompact (⋃ p ∈ r₁.surface.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
        r₁.surface.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
      exact isOpen_ball.inter hcpt.isClosed.isOpen_compl
    let ψ_pl : ℂ → M := fun z => Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion z))
    have hψ_cont : ContinuousOn ψ_pl U_pl := by
      have h1 : ContinuousOn (fun z : ℂ => r₁.surface.parametrization (r₁.surface.sites.planeInclusion z)) U_pl :=
        r₁.surface.continuousOn_parametrization.comp
          (r₁.surface.sites.diffeoOn_planeInclusion.cont.mono fun z hz => hrem_sub_src hz.2)
          (fun z hz => (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz.2)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1).le.trans ER.ht_rim_lt.le)))
      exact hΦ_cd.continuousOn.comp h1 fun z hz => hImg_sub (mem_image_of_mem _
        ((r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz.2)).mpr
          (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1).le.trans ER.ht_rim_lt.le))))
    have hV_open : IsOpen (U_pl ∩ ψ_pl ⁻¹' (F.framing '' handleInterior)) :=
      hψ_cont.isOpen_inter_preimage hUpl_open hFInt_open
    obtain ⟨ρ_0, hρ0_pos, hρ0_sub⟩ := Metric.isOpen_iff.mp hV_open z₀ ⟨⟨mem_ball_zero_iff.mpr hz₀_lt, hz₀_rem⟩, h0_Int⟩
    let ρ : ℝ := ρ_0 / 2
    have hρ_pos : 0 < ρ := half_pos hρ0_pos
    let u_c : Euc2 := complexToEuc2CLE_A8 z₀
    have hcl_sub : closedBall u_c ρ ⊆ complexToEuc2CLE_A8 '' (U_pl ∩ ψ_pl ⁻¹' (F.framing '' handleInterior)) := by
      intro u hu
      refine ⟨complexToEuc2CLE_A8.symm u, hρ0_sub ?_, complexToEuc2CLE_A8.apply_symm_apply u⟩
      rw [Metric.mem_ball, dist_eq_norm, ← complexToEuc2CLE_A8_norm, map_sub, complexToEuc2CLE_A8.apply_symm_apply]
      have h1 : ‖u - u_c‖ ≤ ρ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      dsimp only [u_c, ρ] at h1 ⊢; linarith
    obtain ⟨W_G, inv_G, r_G, hrG_pos, hWG_o, hG4W_o, hG4_cd, hinvG_cd, hG_left, _, _, _, hBox_G⟩ :=
      p1bStep2_framedSurface_planeChart r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub
        (isCompact_closedBall u_c ρ)
        (fun u hu => by obtain ⟨z, hz, hzEq⟩ := hcl_sub hu; rw [← hzEq, complexToEuc2CLE_A8.symm_apply_apply]; exact hrem_sub_src hz.1.2)
        (fun u hu => by
          obtain ⟨z, hz, hzEq⟩ := hcl_sub hu; rw [← hzEq, complexToEuc2CLE_A8_norm]
          exact (mem_ball_zero_iff.mp hz.1.1).le.trans ER.ht_rim_lt.le)
    have hG0_eq (u : Euc2) :
        p1bStep2_planeChartMap r₁.surface Φ_e (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
      simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization, HandleSites.thickenedBase]
    obtain ⟨toF, s_τ, hsτ_pm, htoF_p, hSign_G⟩ :=
      p1bStep2_constant_sign_ball_to_F F hF_bij hF_inj hrG_pos hWG_o hG4W_o hG4_cd hinvG_cd hG_left hρ_pos
        (fun u hu w hw => hBox_G u hu w hw)
        (fun u hu => by
          obtain ⟨z, hz, hzEq⟩ := hcl_sub hu
          rw [hG0_eq, ← hzEq, complexToEuc2CLE_A8.symm_apply_apply]
          have hsurf : r₁.surface.sites.planeInclusion z ∈ r₁.surface.sites.surface :=
            (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz.1.2)).mpr
              (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1.1).le.trans ER.ht_rim_lt.le))
          exact hFInt_r1 _ hsurf hz.2)
    refine ⟨{
      u_c := u_c, ρ := ρ, hρ_pos := hρ_pos
      pts := fun u => r₁.surface.sites.planeInclusion (complexToEuc2CLE_A8.symm u)
      toF := toF
      hpts_surf := fun u hu => by
        obtain ⟨z, hz, hzEq⟩ := hcl_sub (Metric.ball_subset_closedBall hu)
        rw [← hzEq, complexToEuc2CLE_A8.symm_apply_apply]
        exact (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz.1.2)).mpr
          (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1.1).le.trans ER.ht_rim_lt.le))
      hpts_inj := fun a ha b hb hEq => by
        obtain ⟨za, hza, hzaEq⟩ := hcl_sub (Metric.ball_subset_closedBall ha)
        obtain ⟨zb, hzb, hzbEq⟩ := hcl_sub (Metric.ball_subset_closedBall hb)
        dsimp only at hEq
        rw [← hzaEq, ← hzbEq, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply] at hEq
        have hsa : r₁.surface.sites.planeInclusion za ∈ r₁.surface.sites.surface :=
          (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hza.1.2)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hza.1.1).le.trans ER.ht_rim_lt.le))
        have hsb : r₁.surface.sites.planeInclusion zb ∈ r₁.surface.sites.surface :=
          (r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hzb.1.2)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hzb.1.1).le.trans ER.ht_rim_lt.le))
        have h1 := r₁.surface.sites.diffeoOn_planeInclusion.injOn (hrem_sub_src hza.1.2) (hrem_sub_src hzb.1.2)
          (r₁.surface.embeddingOn_parametrization.injOn hsa hsb
            (hΦ_inj (hImg_sub (mem_image_of_mem _ hsa)) (hImg_sub (mem_image_of_mem _ hsb)) hEq))
        rw [← hzaEq, ← hzbEq, h1]
      htoF_open := fun u hu => (htoF_p u hu).1
      htoF_eq := fun u hu => (htoF_p u hu).2.trans (hG0_eq u)
      ε_F := s_τ, hε_pm := hsτ_pm
      hSign := fun u hu α u₀ hEq => by
        obtain ⟨z, hz, hzEq⟩ := hcl_sub (Metric.ball_subset_closedBall hu)
        rw [hSign_G u hu α u₀ hEq]
        have hsrc : complexToEuc2CLE_A8.symm u ∈ r₁.surface.sites.planeChartSource := by
          rw [← hzEq, complexToEuc2CLE_A8.symm_apply_apply]; exact hrem_sub_src hz.1.2
        rw [p1bStep2_surfaceOrientedSign4D_plane P.orient r₁.surface Φ_e α u₀ hsrc,
          complexToEuc2CLE_A8.apply_symm_apply]
      slide_to_target := by
        intro b_C C x_cur hx_reg hx_rim u₁ hu₁ Ω_room Z_prot O_bdy X_forbid
          hΩ hImg hO hb hOZ hKZ hX hZpl hZtor hp hOth hpn hqn hdp htr hnt
        obtain ⟨z₁, hz₁, hz₁Eq⟩ := hcl_sub (Metric.ball_subset_closedBall hu₁)
        have hEq1 : F.core (toF u₁) = Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion (complexToEuc2CLE_A8.symm u₁))) :=
          (htoF_p u₁ hu₁).2.trans (hG0_eq u₁)
        rw [hEq1] at hqn ⊢
        have hz₁_symm : complexToEuc2CLE_A8.symm u₁ = z₁ := by rw [← hz₁Eq, complexToEuc2CLE_A8.symm_apply_apply]
        exact hSlide_to_plane C hx_reg hx_rim (hz₁_symm ▸ hz₁.1.1) (hz₁_symm ▸ hz₁.1.2)
          hΩ hImg hO hb hOZ hKZ hX hZpl hZtor hp hOth hpn hqn hdp htr hnt }⟩
  · -- Case 2: `x₀ = torusInclusion p_F t₀` on torus handle `p_F`!
    let ψ_tor : ℂ → M := fun w => Φ_e (r₁.surface.parametrization (r₁.surface.sites.torusInclusion p_F (torusParam w)))
    let U_src : Set ℂ := torusParam ⁻¹' torusChartSource
    have hUsrc_open : IsOpen U_src := open_torusChartSource.preimage continuous_torusParam
    have hψ_cont : ContinuousOn ψ_tor U_src := by
      have h1 : ContinuousOn (fun z : ℂ => r₁.surface.parametrization (r₁.surface.sites.torusInclusion p_F (torusParam z))) U_src :=
        r₁.surface.continuousOn_parametrization.comp
          ((r₁.surface.sites.diffeoOn_torusInclusion hp_F).cont.comp continuous_torusParam.continuousOn (fun _ hw => hw))
          (fun _ hw => r₁.surface.sites.torusInclusion_mem_surface hp_F hw)
      exact hΦ_cd.continuousOn.comp h1 fun _ hw =>
        hImg_sub (mem_image_of_mem _ (r₁.surface.sites.torusInclusion_mem_surface hp_F hw))
    have hV_open : IsOpen (U_src ∩ ψ_tor ⁻¹' (F.framing '' handleInterior)) :=
      hψ_cont.isOpen_inter_preimage hUsrc_open hFInt_open
    obtain ⟨w_c, ⟨hwc_src, hwc_F⟩, hwc_sq, hwc_out⟩ :=
      p1bStep2_exists_torus_openSquare_near ht₀ hV_open fun z hz =>
        ⟨show torusParam z ∈ torusChartSource by rw [hz]; exact puncturedTorus_subset_chart ht₀,
         show ψ_tor z ∈ F.framing '' handleInterior by dsimp [ψ_tor]; rw [hz]; exact h0_Int⟩
    have hsq_open : IsOpen openUnitSquare :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    have hU_tgt_open : IsOpen (U_src ∩ ψ_tor ⁻¹' (F.framing '' handleInterior) ∩ openUnitSquare ∩
        {w : ℂ | (1 / 64 : ℝ) < ‖w - squareCenter‖}) :=
      ((hV_open.inter hsq_open).inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
    obtain ⟨ρ_0, hρ0_pos, hρ0_sub⟩ := Metric.isOpen_iff.mp hU_tgt_open w_c ⟨⟨⟨hwc_src, hwc_F⟩, hwc_sq⟩, hwc_out⟩
    let ρ : ℝ := ρ_0 / 2
    have hρ_pos : 0 < ρ := half_pos hρ0_pos
    let u_c : Euc2 := complexToEuc2CLE_A8 w_c
    have hcl_sub : closedBall u_c ρ ⊆ complexToEuc2CLE_A8 ''
        (U_src ∩ ψ_tor ⁻¹' (F.framing '' handleInterior) ∩ openUnitSquare ∩ {w : ℂ | (1 / 64 : ℝ) < ‖w - squareCenter‖}) := by
      intro u hu
      refine ⟨complexToEuc2CLE_A8.symm u, hρ0_sub ?_, complexToEuc2CLE_A8.apply_symm_apply u⟩
      rw [Metric.mem_ball, dist_eq_norm, ← complexToEuc2CLE_A8_norm, map_sub, complexToEuc2CLE_A8.apply_symm_apply]
      have h1 : ‖u - u_c‖ ≤ ρ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      dsimp only [u_c, ρ] at h1 ⊢; linarith
    have hNotHalf : ∀ w : ℂ, (1 / 64 : ℝ) < ‖w - squareCenter‖ → w ∉ punctureDisk.parametrize '' closedDisk (1 / 2) := by
      rintro w hw ⟨q, hq, rfl⟩
      have hq_le : ‖q‖ ≤ 1 / 2 := closedDisk_mem.mp hq
      rw [ScaledDisk.parametrize] at hw; simp only [punctureDisk_center, punctureDisk_scale, add_sub_cancel_left] at hw
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hw; linarith
    obtain ⟨W_G, inv_G, r_G, hrG_pos, hWG_o, hG4W_o, hG4_cd, hinvG_cd, hG_left, _, _, _, hBox_G⟩ :=
      p1bStep2_framedSurface_torusChart r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub hp_F
        (isCompact_closedBall u_c ρ) fun u hu => by
          obtain ⟨w, hw, hwEq⟩ := hcl_sub hu
          rw [← hwEq, complexToEuc2CLE_A8.symm_apply_apply]
          exact ⟨hw.1.2, hNotHalf w hw.2⟩
    have hG0_eq (u : Euc2) :
        p1bStep2_torusChartMap r₁.surface Φ_e p_F (euc2ProdToEuc4 (u, 0)) = ψ_tor (complexToEuc2CLE_A8.symm u) := by
      simp [p1bStep2_torusChartMap, ψ_tor, FramedSurface.parametrization]
    obtain ⟨toF, s_τ, hsτ_pm, htoF_p, hSign_G⟩ :=
      p1bStep2_constant_sign_ball_to_F F hF_bij hF_inj hrG_pos hWG_o hG4W_o hG4_cd hinvG_cd hG_left hρ_pos
        (fun u hu w hw => hBox_G u hu w hw)
        (fun u hu => by
          obtain ⟨w, hw, hwEq⟩ := hcl_sub hu
          rw [hG0_eq, ← hwEq, complexToEuc2CLE_A8.symm_apply_apply]
          exact hFInt_r1 _ (r₁.surface.sites.torusInclusion_mem_surface hp_F hw.1.1.1) hw.1.1.2)
    refine ⟨{
      u_c := u_c, ρ := ρ, hρ_pos := hρ_pos
      pts := fun u => r₁.surface.sites.torusInclusion p_F (torusParam (complexToEuc2CLE_A8.symm u))
      toF := toF
      hpts_surf := fun u hu => by
        obtain ⟨w, hw, hwEq⟩ := hcl_sub (Metric.ball_subset_closedBall hu)
        rw [← hwEq, complexToEuc2CLE_A8.symm_apply_apply]
        exact r₁.surface.sites.torusInclusion_mem_surface hp_F hw.1.1.1
      hpts_inj := fun a ha b hb hEq => by
        obtain ⟨wa, hwa, hwaEq⟩ := hcl_sub (Metric.ball_subset_closedBall ha)
        obtain ⟨wb, hwb, hwbEq⟩ := hcl_sub (Metric.ball_subset_closedBall hb)
        dsimp only at hEq
        rw [← hwaEq, ← hwbEq, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply] at hEq
        have hsa := r₁.surface.sites.torusInclusion_mem_surface hp_F hwa.1.1.1
        have hsb := r₁.surface.sites.torusInclusion_mem_surface hp_F hwb.1.1.1
        have h1 := (r₁.surface.sites.diffeoOn_torusInclusion hp_F).injOn hwa.1.1.1 hwb.1.1.1
          (r₁.surface.embeddingOn_parametrization.injOn hsa hsb
            (hΦ_inj (hImg_sub (mem_image_of_mem _ hsa)) (hImg_sub (mem_image_of_mem _ hsb)) hEq))
        rw [← hwaEq, ← hwbEq, torusParam_eq_of_interior (openUnitSquare_subset hwa.1.2) hwb.1.2 h1]
      htoF_open := fun u hu => (htoF_p u hu).1
      htoF_eq := fun u hu => (htoF_p u hu).2.trans (hG0_eq u)
      ε_F := -s_τ
      hε_pm := by rcases hsτ_pm with h | h <;> [right; left] <;> simp [h]
      hSign := fun u hu α u₀ hEq => by
        obtain ⟨w, hw, hwEq⟩ := hcl_sub (Metric.ball_subset_closedBall hu)
        rw [hSign_G u hu α u₀ hEq]
        have hwD : complexToEuc2CLE_A8.symm u ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) := by
          rw [← hwEq, complexToEuc2CLE_A8.symm_apply_apply]; exact ⟨hw.1.2, hNotHalf w hw.2⟩
        have hEq_tor : α u₀ = p1bStep2_torusChartMap r₁.surface Φ_e p_F
            (euc2ProdToEuc4 (complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm u), 0)) := by
          rw [complexToEuc2CLE_A8.apply_symm_apply]; exact hEq.trans (htoF_p u hu).2
        rw [p1bStep2_surfaceOrientedSign4D_torus P.orient r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub α u₀ hp_F hwD hEq_tor,
          complexToEuc2CLE_A8.apply_symm_apply]
        ring
      slide_to_target := by
        intro b_C C x_cur hx_reg hx_rim u₁ hu₁ Ω_room Z_prot O_bdy X_forbid
          hΩ hImg hO hb hOZ hKZ hX hZpl hZtor hp hOth hpn hqn hdp htr hnt
        obtain ⟨w₁, hw₁, hw₁Eq⟩ := hcl_sub (Metric.ball_subset_closedBall hu₁)
        have hw₁_symm : complexToEuc2CLE_A8.symm u₁ = w₁ := by rw [← hw₁Eq, complexToEuc2CLE_A8.symm_apply_apply]
        have hEq1 : F.core (toF u₁) = ψ_tor w₁ := (htoF_p u₁ hu₁).2.trans (by rw [hG0_eq, hw₁_symm])
        by_cases hpq : Φ_e (r₁.surface.parametrization x_cur) = ψ_tor w₁
        · have hxEq : x_cur = r₁.surface.sites.torusInclusion p_F (torusParam (complexToEuc2CLE_A8.symm u₁)) := by
            rw [hw₁_symm]
            have hs1 := r₁.surface.sites.torusInclusion_mem_surface hp_F hw₁.1.1.1
            exact r₁.surface.embeddingOn_parametrization.injOn hx_reg.1.1 hs1
              (hΦ_inj (hImg_sub (mem_image_of_mem _ hx_reg.1.1)) (hImg_sub (mem_image_of_mem _ hs1)) hpq)
          refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hpq.trans hEq1.symm,
            by simp [SmoothDiffeo4D.refl], subset_union_left,
            by simp [SmoothDiffeo4D.refl], fun _ => rfl, ?_, hdp, htr, hnt, rfl, EventuallyEq.rfl, fun _ _ _ => by rw [hxEq]⟩
          dsimp only [Φ_e, E] at hpq
          rw [hEq1, hpq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
          exact ⟨fun hy => by by_cases h : y = ψ_tor w₁ <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
            by rintro (⟨hy, _⟩ | rfl); exact hy; exact hpq ▸ hp⟩
        let d : ℂ := w₁ - squareCenter
        have hd_pos : 0 < ‖d‖ := lt_trans (by norm_num) hw₁.2
        let θ₀ : ℂ := (‖d‖⁻¹ : ℝ) • d
        have hθ₀_norm : ‖θ₀‖ = 1 := by
          dsimp [θ₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
        let θ_map : ℝ → ℂ := fun s => θ₀ * Complex.exp ((s : ℂ) * Complex.I)
        have hθ_inj : InjOn θ_map (Ioo (-(1 / 8 : ℝ)) (1 / 8)) := fun s₁ hs₁ s₂ hs₂ hEq => by
          have h1 : Complex.exp ((s₁ : ℂ) * Complex.I) = Complex.exp ((s₂ : ℂ) * Complex.I) :=
            mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hθ₀_norm]; norm_num)) hEq
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
          have hre : (s₁ : ℝ) = s₂ + k * (2 * Real.pi) := by
            have := congrArg Complex.im hk; simp at this; linarith
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hk0 : k = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
            have h2 : |s₁ - s₂| = |(k : ℝ)| * (2 * Real.pi) := by
              rw [show s₁ - s₂ = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
                abs_of_pos (show (0 : ℝ) < 2 * Real.pi by linarith [hpi])]
            have h3 : |s₁ - s₂| < 1 / 4 := abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
            nlinarith
          subst hk0; simp at hre; exact hre
        let seamPt : ℂ → M := fun θ => Φ_e (r₁.surface.parametrization (r₁.surface.sites.planeInclusion (p_F.parametrize θ)))
        have hseam_inj : InjOn seamPt unitCircleSet := fun θ₁ h₁ θ₂ h₂ hEq => by
          have hpd1 := r₁.surface.sites.circle_mem_puncturedDisk hp_F h₁
          have hpd2 := r₁.surface.sites.circle_mem_puncturedDisk hp_F h₂
          have hs1 : r₁.surface.sites.planeInclusion (p_F.parametrize θ₁) ∈ r₁.surface.sites.surface :=
            (r₁.surface.sites.planeInclusion_mem_surface_iff (r₁.surface.sites.puncturedDisk_subset_chart hpd1)).mpr hpd1.1
          have hs2 : r₁.surface.sites.planeInclusion (p_F.parametrize θ₂) ∈ r₁.surface.sites.surface :=
            (r₁.surface.sites.planeInclusion_mem_surface_iff (r₁.surface.sites.puncturedDisk_subset_chart hpd2)).mpr hpd2.1
          have h1 := r₁.surface.sites.diffeoOn_planeInclusion.injOn
            (r₁.surface.sites.puncturedDisk_subset_chart hpd1)
            (r₁.surface.sites.puncturedDisk_subset_chart hpd2)
            (r₁.surface.embeddingOn_parametrization.injOn hs1 hs2
              (hΦ_inj (hImg_sub (mem_image_of_mem _ hs1)) (hImg_sub (mem_image_of_mem _ hs2)) hEq))
          exact p_F.injective_parametrize h1
        let badS : Set ℝ := Ioo (-(1 / 8 : ℝ)) (1 / 8) ∩ (seamPt ∘ θ_map) ⁻¹' (X_forbid ∪ {ψ_tor w₁})
        have hθ_unit_on : ∀ s : ℝ, θ_map s ∈ unitCircleSet := fun s => by
          rw [unitCircleSet, mem_sphere_zero_iff_norm]
          dsimp [θ_map]; rw [norm_mul, hθ₀_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
        have hbadS_fin : badS.Finite :=
          Set.Finite.of_finite_image
            ((hX.union (finite_singleton _)).subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2))
            ((hseam_inj.comp hθ_inj (fun s _ => hθ_unit_on s)).mono inter_subset_left)
        obtain ⟨s, hsIoo, hs_good⟩ := ((Set.Ioo_infinite (show -(1 / 8 : ℝ) < 1 / 8 by norm_num)).sdiff hbadS_fin).nonempty
        let θ : ℂ := θ_map s
        have hθ_unit : θ ∈ unitCircleSet := hθ_unit_on s
        have hθ_close : ‖θ - θ₀‖ < 1 / 4 := by
          have h1 : θ - θ₀ = θ₀ * (Complex.exp ((s : ℂ) * Complex.I) - 1) := by dsimp [θ, θ_map]; ring
          rw [h1, norm_mul, hθ₀_norm, one_mul, Complex.exp_mul_I]
          have hsub : Complex.cos s + Complex.sin s * Complex.I - 1 =
              ((Real.cos s - 1 : ℝ) : ℂ) + ((Real.sin s : ℝ) : ℂ) * Complex.I := by
            push_cast [Complex.ofReal_cos, Complex.ofReal_sin]; ring
          rw [hsub]
          have htri := norm_add_le ((Real.cos s - 1 : ℝ) : ℂ) (((Real.sin s : ℝ) : ℂ) * Complex.I)
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one] at htri
          have hc : ‖Real.cos s - 1‖ ≤ |s| := by
            rw [Real.norm_eq_abs]; simpa [Real.cos_zero] using Real.abs_cos_sub_cos_le s 0
          have hs_b : ‖Real.sin s‖ ≤ |s| := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_abs
          have h3 : |s| < 1 / 8 := abs_lt.mpr hsIoo
          linarith
        have hseam_nBad : seamPt θ ∉ X_forbid ∪ {ψ_tor w₁} := fun h => hs_good ⟨hsIoo, h⟩
        let z_mid : ℂ := p_F.parametrize θ
        have hzmid_ball : z_mid ∈ ball (0 : ℂ) ER.t_rim := mem_ball_zero_iff.mpr
          (hSites_rim p_F hp_F z_mid (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by rw [ScaledDisk.op_parametrize, mem_sphere_zero_iff_norm.mp hθ_unit]; norm_num))))
        have hzmid_rem : z_mid ∈ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
          have hpd := r₁.surface.sites.circle_mem_puncturedDisk hp_F hθ_unit
          rw [r₁.surface.sites.remainingPlane_iff]; intro q hq hm
          linarith [r₁.surface.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
        obtain ⟨Φ₁, C₁, O_X₁, hOX₁_o, hX₁_OX₁, hΦ₁_out, hΦ₁_Z, hΦ₁_OX₁, hΦ₁p,
            hFr₁_eq, hFr₁_sub, hCo₁_eq, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
          hSlide_to_plane C hx_reg hx_rim hzmid_ball hzmid_rem hΩ hImg hO hb hOZ hKZ
            (hX.union (finite_singleton (ψ_tor w₁))) hZpl hZtor hp (hOth.trans subset_union_left)
            (fun h => h.elim hpn hpq) hseam_nBad hdp htr hnt
        have hmid_mem₁ : seamPt θ ∈ range C₁.disc.core ∩ Φ_e '' r₁.surface.image := by rw [hHit₁]; exact Or.inr rfl
        have hOther₁ : (range C₁.disc.core ∩ Φ_e '' r₁.surface.image) \ {seamPt θ} ⊆ X_forbid := by
          rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩; exact hOth hy; exact (hne rfl).elim
        have hqn' : Φ_e (r₁.surface.parametrization (r₁.surface.sites.torusInclusion p_F (torusParam w₁))) ∉ X_forbid := by
          change ψ_tor w₁ ∉ X_forbid; rw [← hEq1]; exact hqn
        obtain ⟨Φ₂, C₂, O_X₂, hOX₂_o, hX_OX₂, hΦ₂_out, hΦ₂_Z, hΦ₂_OX₂, hΦ₂p,
            hFr₂_eq, hFr₂_sub, hCo₂_eq, hCo₂_pt, hHit₂, hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hsign₂⟩ :=
          p1bStep2_slide_seam_to_torus P.orient C₁ r₁.surface hW_o hΦ_cd hΦ_inj hΦ_reg hImg_sub hp_F
            hw₁.1.2 hw₁.2 hθ_unit hθ_close hΩ hImg hO hb hOZ hKZ hX (hZtor p_F hp_F) hmid_mem₁ hOther₁
            (fun h => hseam_nBad (Or.inl h)) hqn' hdp₁ htr₁ hnt₁
        refine ⟨Φ₁.trans Φ₂, C₂, O_X₁ ∩ O_X₂, hOX₁_o.inter hOX₂_o,
          subset_inter (subset_union_left.trans hX₁_OX₁) hX_OX₂,
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_out y hy, hΦ₂_out y hy],
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_Z y hy, hΦ₂_Z y hy],
          fun y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_OX₁ y hy.1, hΦ₂_OX₂ y hy.2],
          by change Φ₂ (Φ₁ _) = F.core (toF u₁); rw [hΦ₁p, hΦ₂p]; exact hEq1.symm,
          by rw [hFr₂_eq, hFr₁_eq, ← image_comp]; rfl,
          hFr₂_sub.trans (union_subset hFr₁_sub subset_union_right),
          by rw [hCo₂_eq, hCo₁_eq, ← image_comp]; rfl,
          fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
          ?_, hdp₂, htr₂, hnt₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
        · rw [hHit₂, hHit₁, hEq1]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
          constructor
          · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
            · exact Or.inl ⟨hy, hnp⟩
            · exact (hnm rfl).elim
            · exact Or.inr rfl
          · rintro (⟨hy, hnp⟩ | rfl)
            · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hseam_nBad (Or.inl (show seamPt θ ∈ X_forbid from by
                dsimp only [seamPt]; rw [← h]; exact hOth ⟨hy, hnp⟩))⟩
            · exact Or.inr rfl
        · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = seamPt θ := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
          rw [hw₁_symm]
          exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀) }⟩

end Stage1PatchTarget

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_stage1_patch_target
