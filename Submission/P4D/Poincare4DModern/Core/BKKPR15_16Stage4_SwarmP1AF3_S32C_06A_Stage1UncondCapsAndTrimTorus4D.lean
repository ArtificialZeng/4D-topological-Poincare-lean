import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06A: Unconditional Stage-1 Meridian Caps
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06A_Stage1UncondCapsAndTrimTorus4D`)

Builds the complete unconditional Stage-1 meridian cap family on top of `S32C_06A0` (ZERO
`hExit_pull`, `hSlide_tube_clear`, `hSeam_clear`, or `hPath_tube` hypotheses!):

1. `s32c_sphere_refl_transverse_of_hit`: converts `S'.hHit_transv l` into `IsManifoldTransverseAt 4`
   for the Householder-reflected hemisphere around `S'.u_hit l`.
2. `s32c_stage1_hit_meridian_cap_uncond`: unconditional meridian cap at `S'.x_hit l` avoiding
   `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside open `U_shell`.
3. `s32c_stage1_retainedBase_meridian_cap_uncond` & `_at_radius`: unconditional meridian cap
   at ANY `u₀ ∈ A_open` (plus radial-collar lift to any prescribed radius `1 + ε_base`).
4. `s32c_stage1_torus_meridian_cap_path_uncond`, `s32c_stage1_torus_meridian_cap_uncond`,
   `s32c_stage1_torus_meridian_cap_at_radius`: unconditional torus meridian caps avoiding
   `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`.
5. `s32c_stage1_ortho_meridian_cap_A_uncond` & `_B_uncond`: positive-quadrant Stage-1 ortho
   meridian caps at `(s32cOrthoS1, torusBaseE0)` and `(torusBaseE0, s32cOrthoS1)` additionally
   avoiding ALL Stage-2 bodies `⋃ m j', (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section Stage1UncondMeridianCaps

private lemma s32c06_norm_euc2Prod_zero_left (v : Euc 2) :
    ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]

private lemma s32c06_norm_euc2Prod_le_add (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: `sphereReflectTo u₀` is an involution on `Euc 3`. -/
lemma s32c_sphereReflectTo_involutive (u₀ : SphereS2) (y : Euc 3) :
    sphereReflectTo u₀ (sphereReflectTo u₀ y) = y := by
  unfold sphereReflectTo
  split_ifs with h
  · rfl
  · dsimp only
    set w : Euc 3 := u₀.1 - northPoleS2.1
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    have hmul : 2 * inner ℝ y w / ‖w‖ ^ 2 * ‖w‖ ^ 2 = 2 * inner ℝ y w := div_mul_cancel₀ _ hw2
    have hc : 2 * (inner ℝ y w - 2 * inner ℝ y w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ y w / ‖w‖ ^ 2) := by rw [hmul]; ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Converts `S'.hHit_transv l` into `IsManifoldTransverseAt 4` between the thinned base core
`u ↦ (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, 0))` and the Householder-reflected hemisphere
`v ↦ (S'.sphere l).extMap (sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus v), 0)` at `((S'.x_hit l).1, 0)`. -/
lemma s32c_sphere_refl_transverse_of_hit
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) :
    IsManifoldTransverseAt 4
      (fun u : Euc 2 => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, 0)))
      (fun v : Euc 2 => (S'.sphere l).extMap (sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus v), 0))
      (S'.x_hit l).1 0 := by
  let u₀ : SphereS2 := S'.u_hit l
  let x₀ : Euc 2 := (S'.x_hit l).1
  let g := S'.sphere l
  have hbase_eq : (fun u : Euc 2 => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, 0))) =
      discCoreMap4D (Qv.Q.S.whitney l) := by
    funext u
    change (Qv.Q.S.whitney l).extMap
      (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, (0 : Euc 2)))) = _
    rw [preparedThinMap_product_eq_v3, smul_zero]; rfl
  rw [hbase_eq]
  have hparam_eq : sphereLocalParam4D u₀ (sphereLocalCoord4D u₀) = u₀.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D
    split_ifs with hz
    · exact sphereS2HemispherePlus_uPlus (y := u₀) (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (y := u₀) (by linarith)
  have hhit_local : discCoreMap4D (Qv.Q.S.whitney l) x₀ =
      sphereLocalCoreMap4D g u₀ (sphereLocalCoord4D u₀) := by
    unfold discCoreMap4D sphereLocalCoreMap4D
    rw [hparam_eq]
    have h1 : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (x₀, 0)) = (Qv.Q.S.whitney l).core (S'.x_hit l) :=
      (Qv.Q.S.whitney l).extMap_eq (S'.x_hit l, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 : g.extMap (u₀.1, (0 : Euc 2)) = g.core u₀ :=
      g.extMap_eq u₀ ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h1, h2, ← S'.hHit_eq l]
  have htr_orig : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (sphereLocalCoreMap4D g u₀) x₀ (sphereLocalCoord4D u₀) :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hhit_local).mp (S'.hHit_transv l)
  let φ : Euc 2 → Euc 3 := fun v => sphereReflectTo u₀ (sphereS2HemispherePlus v)
  have hφ_S2 : ∀ v : Euc 2, φ v ∈ SphereS2 := fun v =>
    sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere v)
  have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_sphereReflectTo u₀).comp contDiff_sphereS2HemispherePlus
  have hφ0 : φ 0 = u₀.1 := by
    have h0 : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    dsimp only [φ]; rw [h0, sphereReflectTo_northPole]
  let ψ : Euc 2 → Euc 2 := fun v =>
    if 0 ≤ u₀.1 2 then WithLp.toLp 2 ![φ v 0 / (1 + φ v 2), φ v 1 / (1 + φ v 2)]
    else WithLp.toLp 2 ![φ v 0 / (1 - φ v 2), -(φ v 1 / (1 - φ v 2))]
  have hψ0 : ψ 0 = sphereLocalCoord4D u₀ := by unfold ψ sphereLocalCoord4D; rw [hφ0]
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 := by
    have h0 : ContDiff ℝ ∞ (fun v => φ v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hφ_cd
    have h1 : ContDiff ℝ ∞ (fun v => φ v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hφ_cd
    have h2 : ContDiff ℝ ∞ (fun v => φ v 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hφ_cd
    by_cases hz : 0 ≤ u₀.1 2
    · have hne : 1 + φ 0 2 ≠ 0 := by rw [hφ0]; linarith
      have hEq : ψ = fun v => WithLp.toLp 2 ![φ v 0 / (1 + φ v 2), φ v 1 / (1 + φ v 2)] := by funext v; simp [ψ, hz]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0.contDiffAt.div (contDiffAt_const.add h2.contDiffAt) hne
      · exact h1.contDiffAt.div (contDiffAt_const.add h2.contDiffAt) hne
    · push Not at hz
      have hne : 1 - φ 0 2 ≠ 0 := by rw [hφ0]; linarith
      have hEq : ψ = fun v => WithLp.toLp 2 ![φ v 0 / (1 - φ v 2), -(φ v 1 / (1 - φ v 2))] := by
        funext v; simp [ψ, not_le.mpr hz]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0.contDiffAt.div (contDiffAt_const.sub h2.contDiffAt) hne
      · exact (h1.contDiffAt.div (contDiffAt_const.sub h2.contDiffAt) hne).neg
  have hev_param : ∀ᶠ v in 𝓝 (0 : Euc 2), sphereLocalParam4D u₀ (ψ v) = φ v := by
    by_cases hz : 0 ≤ u₀.1 2
    · have hO : IsOpen {v : Euc 2 | -(1 / 2 : ℝ) < φ v 2} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous)
      filter_upwards [hO.mem_nhds (by show -(1 / 2 : ℝ) < φ 0 2; rw [hφ0]; linarith)] with v hv
      unfold sphereLocalParam4D; simp only [ψ, hz, ↓reduceIte]
      exact sphereS2HemispherePlus_uPlus (y := ⟨φ v, hφ_S2 v⟩) (by linarith [show -(1 / 2 : ℝ) < φ v 2 from hv])
    · push Not at hz
      have hO : IsOpen {v : Euc 2 | φ v 2 < 1 / 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous) continuous_const
      filter_upwards [hO.mem_nhds (by show φ 0 2 < 1 / 2; rw [hφ0]; linarith)] with v hv
      unfold sphereLocalParam4D; simp only [ψ, not_le.mpr hz, ↓reduceIte]
      exact sphereS2HemisphereMinusOriented_uMinus (y := ⟨φ v, hφ_S2 v⟩) (by linarith [show φ v 2 < 1 / 2 from hv])
  have hψ_bij : Function.Bijective (fderiv ℝ ψ 0) := by
    let reflParam : Euc 2 → Euc 3 := fun w => sphereReflectTo u₀ (sphereLocalParam4D u₀ w)
    have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D u₀) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hrp_cd : ContDiff ℝ ∞ reflParam := (contDiff_sphereReflectTo u₀).comp hpar_cd
    let g_inv : Euc 2 → Euc 2 := fun w =>
      WithLp.toLp 2 ![reflParam w 0 / (1 + reflParam w 2), reflParam w 1 / (1 + reflParam w 2)]
    have hrp0 : reflParam (ψ 0) = northPoleS2.1 := by
      dsimp only [reflParam]; rw [hψ0, hparam_eq, ← sphereReflectTo_northPole u₀]
      exact s32c_sphereReflectTo_involutive u₀ northPoleS2.1
    have hginv_cd : ContDiffAt ℝ ∞ g_inv (ψ 0) := by
      have h0 : ContDiff ℝ ∞ (fun w => reflParam w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hrp_cd
      have h1 : ContDiff ℝ ∞ (fun w => reflParam w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hrp_cd
      have h2 : ContDiff ℝ ∞ (fun w => reflParam w 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hrp_cd
      have hne : 1 + reflParam (ψ 0) 2 ≠ 0 := by rw [hrp0]; simp [northPoleS2]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp (ψ 0) (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0.contDiffAt.div (contDiffAt_const.add h2.contDiffAt) hne
      · exact h1.contDiffAt.div (contDiffAt_const.add h2.contDiffAt) hne
    have hcomp_id : (g_inv ∘ ψ) =ᶠ[𝓝 (0 : Euc 2)] id := by
      filter_upwards [hev_param] with v hv
      have hrp_v : reflParam (ψ v) = sphereS2HemispherePlus v := by
        dsimp only [reflParam]; rw [hv]; exact s32c_sphereReflectTo_involutive u₀ _
      change g_inv (ψ v) = v; dsimp only [g_inv]; rw [hrp_v]
      exact sphereUPlus_sphereS2HemispherePlus v
    have hfd_comp : (fderiv ℝ g_inv (ψ 0)).comp (fderiv ℝ ψ 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp 0 (hginv_cd.differentiableAt (by simp)) (hψ_cd.differentiableAt (by simp)),
        hcomp_id.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ ψ 0).toLinearMap := fun v₁ v₂ h => by
      have h0 := congrArg (fderiv ℝ g_inv (ψ 0)) h
      change (fderiv ℝ g_inv (ψ 0)) ((fderiv ℝ ψ 0) v₁) = (fderiv ℝ g_inv (ψ 0)) ((fderiv ℝ ψ 0) v₂) at h0
      have h1 : (fderiv ℝ g_inv (ψ 0)) ((fderiv ℝ ψ 0) v₁) = v₁ := by
        rw [← ContinuousLinearMap.comp_apply, hfd_comp]; rfl
      have h2 : (fderiv ℝ g_inv (ψ 0)) ((fderiv ℝ ψ 0) v₂) = v₂ := by
        rw [← ContinuousLinearMap.comp_apply, hfd_comp]; rfl
      rw [h1, h2] at h0; exact h0
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  intro _
  let e := chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) x₀)
  have htr_e : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D g u₀) (sphereLocalCoord4D u₀)).toLinearMap = ⊤ :=
    htr_orig hhit_local
  have hlocal_diff : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D g u₀) (sphereLocalCoord4D u₀) := by
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
    have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D u₀) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hsc_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g u₀) :=
      g.contMDiff_extMap.comp (hpar_cd.prodMk contDiff_const).contMDiff
    have hsrc : sphereLocalCoreMap4D g u₀ (sphereLocalCoord4D u₀) ∈ e.source := hhit_local ▸ mem_chart_source Euc4 _
    exact (contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hsrc)).comp _ hsc_cd.contMDiffAt)).differentiableAt (by simp)
  have hev_eq : (e ∘ fun v => g.extMap (φ v, 0)) =ᶠ[𝓝 (0 : Euc 2)] (e ∘ sphereLocalCoreMap4D g u₀) ∘ ψ := by
    filter_upwards [hev_param] with v hv; simp only [Function.comp_apply, sphereLocalCoreMap4D, hv]
  have hfd_eq : fderiv ℝ (e ∘ fun v => g.extMap (φ v, 0)) 0 =
      (fderiv ℝ (e ∘ sphereLocalCoreMap4D g u₀) (sphereLocalCoord4D u₀)).comp (fderiv ℝ ψ 0) := by
    rw [hev_eq.fderiv_eq, fderiv_comp 0 (hψ0.symm ▸ hlocal_diff) (hψ_cd.differentiableAt (by simp)), hψ0]
  change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ fun v => g.extMap (φ v, 0)) 0).toLinearMap = ⊤
  rw [hfd_eq]
  have hr : LinearMap.range ((fderiv ℝ (e ∘ sphereLocalCoreMap4D g u₀) (sphereLocalCoord4D u₀)).comp
      (fderiv ℝ ψ 0)).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D g u₀) (sphereLocalCoord4D u₀)).toLinearMap := by
    ext z; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ ψ 0 w, rfl⟩
    · rintro ⟨u, rfl⟩; obtain ⟨w, rfl⟩ := hψ_bij.2 u; exact ⟨w, rfl⟩
  rw [hr]; exact htr_e

/-- Helper: compactness of the closed retained base domain `A_closed`. -/
lemma s32c_isCompact_retainedBaseDomain
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    IsCompact {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
  have hEq : {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} =
      {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
    ext u; simp
  rw [hEq]
  exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    (fun u hu => mem_closedBall_zero_iff.mpr hu.1)

/-- Helper: every point of `F '' (A_open × ClosedD2)` misses every Stage-1 torus `torusMap j '' modelPuncturedTorus4D`. -/
lemma s32c_baseOpen_disj_torus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {u : Euc 2} (hu : ‖u‖ < 1) (hret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
    (v : ClosedD2) (j : Fin (S1.C l).g) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro hj
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hret_m : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
      (S1.B.base l).F (S1.ρ l) ''
        (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖}) :=
    ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
  have hinter : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
      (S1.B.base l).F (S1.ρ l) ''
        (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
    rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hret_m, hj⟩
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  have hpj' : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hpj
  have hp_ret : ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; exact hpj'.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((p.1 : Euc 2) - (S1.C l).u j)
      rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) = (S1.C l).u m - p.1 by abel,
        norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
      linarith
  have hzinj := hOK.2.2.2.2.1 ⟨p, hp_ret, rfl⟩
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩ hEq
  have hu_eq : (p.1 : Euc 2) = u := by
    have := congrArg (fun q => (euc4ToEuc2Prod q).1) hzinj
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  rw [hu_eq] at hpj'; linarith [hret j]

set_option maxHeartbeats 1800000 in
/-- **Unconditional Stage-1 Hit-Point Meridian Cap (`s32c_stage1_hit_meridian_cap_uncond`)**:
ZERO `hExit_pull` assumption! Avoids `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`! -/
theorem s32c_stage1_hit_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hBase_shell : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_hit : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_hit) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_hit ⊆ U_shell := by
  classical
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let x₀ : Euc 2 := (S'.x_hit l).1
  let u₀ : SphereS2 := S'.u_hit l
  let g := S'.sphere l
  let A_closed : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAclosed_cpt : IsCompact A_closed := s32c_isCompact_retainedBaseDomain Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huret, rfl⟩
      exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu, huret⟩, hv⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAclosed_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := hKret_eq ▸ hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := hKret_eq ▸ hOK.2.2.2.2.1
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  let bdA : Set (Euc 2) := {u ∈ A_closed | ‖u‖ = 1 ∨ ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
  have hbdA_cpt : IsCompact bdA := by
    have hEq : bdA = A_closed ∩ ({u : Euc 2 | ‖u‖ = 1} ∪ ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      ext u; simp only [bdA, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
    rw [hEq]
    exact hAclosed_cpt.of_isClosed_subset
      (hAclosed_cpt.isClosed.inter
        ((isClosed_eq continuous_norm continuous_const).union
          (isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)))
      (fun _ h => h.1)
  have hbdA_disj_sph : Disjoint (F '' (euc2ProdToEuc4 '' (bdA ×ˢ ClosedD2))) (Set.range g.core) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hbd⟩, hv⟩, rfl⟩, rfl⟩ hySph
    rcases hbd with hu1 | ⟨j, huj⟩
    · let p_att : attachingRegion :=
        ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbw : F (euc2ProdToEuc4 (u, v)) = (Qv.Q.S.b_W l).map p_att :=
        hOK.2.2.2.2.2.2.1 p_att
      have hcol : (Qv.Q.S.b_W l).map p_att ∈
          Set.range (Qv.Q.S.outerCollar l).collarMap :=
        ⟨_, (Qv.Q.S.outerCollar l).seam_eq p_att⟩
      rw [hbw] at hySph
      exact Set.disjoint_left.mp (S'.hDisj_collar l l) hySph hcol
    · let z_dir : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • (u - (S1.C l).u j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((S1.C l).size_pos (S1.δ l) j).le),
          huj, inv_mul_cancel₀ ((S1.C l).size_pos (S1.δ l) j).ne']⟩
      have hu_eq : (S1.C l).u j + (S1.δ l).1 j • z_dir.1 = u := by
        dsimp only [z_dir]; rw [smul_smul, mul_inv_cancel₀ ((S1.C l).size_pos (S1.δ l) j).ne', one_smul, add_sub_cancel]
      let p_att : attachingRegion := ⟨(⟨z_dir.1, sphere_subset_closedBall z_dir.2⟩, ⟨v, hv⟩), z_dir.2⟩
      have htor := (S1.t l).hseam_glue j p_att
      have hmem_tor : F (euc2ProdToEuc4 (u, v)) ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
        have heq_f : F (euc2ProdToEuc4 (u, v)) = (S1.t l).torusMap j (torusThickMap
            ((S1.t l).seamParam j ⟨p_att.1.1.1, p_att.2⟩).1.1.1
            ((S1.t l).seamParam j ⟨p_att.1.1.1, p_att.2⟩).1.2.1 v) := by
          simpa [handleToEuc4, hu_eq, p_att] using htor
        rw [heq_f]
        exact ⟨_, ⟨(((S1.t l).seamParam j ⟨p_att.1.1.1, p_att.2⟩).1, ⟨v, hv⟩),
          ⟨show (1 / 16 : ℝ) ≤ _ from ((S1.t l).seamParam j ⟨p_att.1.1.1, p_att.2⟩).2.ge, Set.mem_univ _⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (S'.hDisj_tor l l j) hySph hmem_tor
  have hSph_cl : IsClosed (Set.range g.core) := (isCompact_range g.core.continuous).isClosed
  let U_nsph : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (Set.range g.core)ᶜ)
  have hUnsph_open : IsOpen U_nsph :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hSph_cl.isOpen_compl).preimage euc2ProdToEuc4CLM.continuous
  have hbdA_sub_U : bdA ×ˢ ClosedD2 ⊆ U_nsph := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    exact ⟨hKret_sub ⟨(u, v), ⟨hu.1, hv⟩, rfl⟩,
      fun hmem => Set.disjoint_left.mp hbdA_disj_sph ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩ hmem⟩
  obtain ⟨δ_s, hδs0, hδs_sub⟩ :=
    (hbdA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hUnsph_open hbdA_sub_U
  have hx0_open : ‖x₀‖ < 1 := mem_ball_zero_iff.mp (S'.hx_open l)
  have hx0_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x₀ - (S1.C l).u j‖ := S'.hx_retained l
  let m_x0 : ℝ := min (1 - ‖x₀‖)
    (if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => ‖x₀ - (S1.C l).u j‖ - (S1.δ l).1 j).min' (h.image _) else 1)
  have hmx0_pos : 0 < m_x0 := by
    refine lt_min (by linarith) ?_; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; linarith [hx0_ret j]
    · exact zero_lt_one
  let η_bd : ℝ := min (min (δ_s / 2) (m_x0 / 2)) (1 / 4)
  have hηbd0 : 0 < η_bd := lt_min (lt_min (half_pos hδs0) (half_pos hmx0_pos)) (by norm_num)
  let A_in : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_bd} ∩ ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + η_bd ≤ ‖u - (S1.C l).u j‖}
  have hAin_cpt : IsCompact A_in :=
    (isCompact_closedBall (0 : Euc 2) (1 - η_bd)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      (fun u hu => mem_closedBall_zero_iff.mpr hu.1)
  have hx0_intAin : x₀ ∈ interior A_in := by
    let O_in : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ < 1 - η_bd} ∩ ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + η_bd < ‖u - (S1.C l).u j‖}
    have hO_open : IsOpen O_in :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hO_sub : O_in ⊆ A_in := fun u hu =>
      ⟨show ‖u‖ ≤ 1 - η_bd from le_of_lt hu.1,
       Set.mem_iInter.mpr fun j => show (S1.δ l).1 j + η_bd ≤ ‖u - (S1.C l).u j‖ from le_of_lt (Set.mem_iInter.mp hu.2 j)⟩
    have hx0_O : x₀ ∈ O_in := by
      refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
      · show ‖x₀‖ < 1 - η_bd
        have : η_bd ≤ m_x0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have : m_x0 ≤ 1 - ‖x₀‖ := min_le_left _ _
        linarith [hmx0_pos]
      · have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
        have h1 : η_bd ≤ m_x0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have h2 : m_x0 ≤ ‖x₀ - (S1.C l).u j‖ - (S1.δ l).1 j := by
          refine (min_le_right _ _).trans ?_
          simp only [hne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        show (S1.δ l).1 j + η_bd < ‖x₀ - (S1.C l).u j‖; linarith
    exact interior_maximal hO_sub hO_open hx0_O
  have hAin_ne : A_in.Nonempty := ⟨x₀, interior_subset hx0_intAin⟩
  have hSph_avoid_outer : ∀ u ∈ A_closed, u ∉ A_in → ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u, v.1)) ∉ Set.range g.core := by
    intro u huA huNA v
    have hnot : 1 - η_bd < ‖u‖ ∨ ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ < (S1.δ l).1 j + η_bd := by
      by_contra h; push Not at h
      exact huNA ⟨h.1, Set.mem_iInter.mpr h.2⟩
    have hmem_th : (u, v.1) ∈ Metric.thickening δ_s (bdA ×ˢ ClosedD2) := by
      rw [Metric.mem_thickening_iff]
      rcases hnot with hu_big | ⟨j, hu_near⟩
      · have hu_pos : 0 < ‖u‖ := by have : η_bd ≤ 1 / 4 := min_le_right _ _; linarith
        let u' : Euc 2 := ‖u‖⁻¹ • u
        have hu'1 : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
        have hu'_bdA : u' ∈ bdA := by
          refine ⟨⟨hu'1.le, fun j => ?_⟩, Or.inl hu'1⟩
          have hhalf := (S1.C l).size_half (S1.δ l) j
          have htri := norm_sub_norm_le u' ((S1.C l).u j)
          rw [hu'1] at htri; linarith
        refine ⟨(u', v.1), ⟨hu'_bdA, v.2⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : u - u' = (1 - ‖u‖⁻¹) • u := by dsimp only [u']; module
        have hle1 : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hu_pos.ne'
        have hnorm : ‖u - u'‖ = 1 - ‖u‖ := by
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_inv₀ hu_pos]; exact huA.1)]
          nlinarith [huA.1, hle1]
        have : η_bd ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      · have hdu_pos : 0 < ‖u - (S1.C l).u j‖ := lt_of_lt_of_le ((S1.C l).size_pos (S1.δ l) j) (huA.2 j)
        let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
        have hu'_j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
          dsimp only [u']
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdu_pos.le),
            div_mul_cancel₀ _ hdu_pos.ne']
        have hu'_bdA : u' ∈ bdA := by
          refine ⟨⟨?_, fun k => ?_⟩, Or.inr ⟨j, hu'_j⟩⟩
          · calc ‖u'‖ ≤ ‖(S1.C l).u j‖ + ‖u' - (S1.C l).u j‖ := by
                  have := norm_add_le ((S1.C l).u j) (u' - (S1.C l).u j); simpa using this
              _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by rw [hu'_j]
              _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
          · by_cases hkj : k = j
            · subst hkj; exact hu'_j.ge
            · have hgap := (S1.C l).size_gap (S1.δ l) hkj
              have htri := norm_sub_norm_le ((S1.C l).u k - (S1.C l).u j) (u' - (S1.C l).u j)
              rw [show ((S1.C l).u k - (S1.C l).u j) - (u' - (S1.C l).u j) = (S1.C l).u k - u' by abel,
                norm_sub_rev ((S1.C l).u k) u', hu'_j] at htri
              linarith
        refine ⟨(u', v.1), ⟨hu'_bdA, v.2⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : u - u' = (1 - (S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by dsimp only [u']; module
        have hnonneg : 0 ≤ 1 - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ := by rw [sub_nonneg, div_le_one hdu_pos]; exact huA.2 j
        have hnorm : ‖u - u'‖ = ‖u - (S1.C l).u j‖ - (S1.δ l).1 j := by
          rw [hsub, norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, one_mul, div_mul_cancel₀ _ hdu_pos.ne']
        have : η_bd ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
    exact (hδs_sub hmem_th).2
  let δ_u : ℝ := η_bd / 2
  have hδu0 : 0 < δ_u := half_pos hηbd0
  have hcth_open : ∀ u ∈ Metric.cthickening δ_u A_in,
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖ := by
    intro u hu
    obtain ⟨u', hu', hinf_eq⟩ := hAin_cpt.exists_infDist_eq_dist hAin_ne u
    have hdu' : dist u u' ≤ δ_u := by
      have hinf_le : Metric.infDist u A_in ≤ δ_u :=
        ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
      rwa [hinf_eq] at hinf_le
    have hdu'_le : ‖u - u'‖ ≤ η_bd / 2 := by
      dsimp only [δ_u] at hdu'; rwa [← dist_eq_norm]
    have hu'1 : ‖u'‖ ≤ 1 - η_bd := hu'.1
    refine ⟨by have := norm_add_le (u - u') u'; rw [sub_add_cancel] at this; linarith [hηbd0], fun j => ?_⟩
    have htri := norm_sub_norm_le (u' - (S1.C l).u j) (u' - u)
    rw [show (u' - (S1.C l).u j) - (u' - u) = u - (S1.C l).u j by abel, norm_sub_rev u' u] at htri
    have hj' : (S1.δ l).1 j + η_bd ≤ ‖u' - (S1.C l).u j‖ := Set.mem_iInter.mp hu'.2 j
    linarith [hηbd0]
  have hcth_sub_Aclosed : Metric.cthickening δ_u A_in ⊆ A_closed := fun u hu =>
    ⟨(hcth_open u hu).1.le, fun j => ((hcth_open u hu).2 j).le⟩
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  let K_tot_ext : Set M := K_ext ∪ K_tor
  have hKtot_ext_cl : IsClosed K_tot_ext := hK_cl.union hKtor_cl
  have hSph_avoid_tot : Disjoint (Set.range g.core) K_tot_ext :=
    Disjoint.union_right hSph_avoid (Set.disjoint_iUnion_right.mpr fun j => S'.hDisj_tor l l j)
  have hcth_avoid_tot : ∀ u ∈ Metric.cthickening δ_u A_in, ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u, v.1)) ∉ K_tot_ext := by
    intro u hu v hmem
    have huo := hcth_open u hu
    rcases hmem with hK | hT
    · exact hBase_avoid u huo.1 huo.2 v hK
    · rcases Set.mem_iUnion.mp hT with ⟨j, hj⟩
      exact s32c_baseOpen_disj_torus Qv hLift S1 l huo.1 huo.2 v j hj
  have hcth_cpt : IsCompact (Metric.cthickening δ_u A_in) :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset Metric.isClosed_cthickening
      (fun u hu => mem_closedBall_zero_iff.mpr (hcth_sub_Aclosed hu).1)
  let W_good : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (U_shell ∩ K_tot_extᶜ))
  have hWgood_open : IsOpen W_good :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 (hU_open.inter hKtot_ext_cl.isOpen_compl)).preimage
      euc2ProdToEuc4CLM.continuous
  have hcth_sub_W : Metric.cthickening δ_u A_in ×ˢ ClosedD2 ⊆ W_good := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have huo := hcth_open u hu
    exact ⟨hKret_sub ⟨(u, v), ⟨hcth_sub_Aclosed hu, hv⟩, rfl⟩,
      hBase_shell u huo.1 huo.2 ⟨v, hv⟩, hcth_avoid_tot u hu ⟨v, hv⟩⟩
  obtain ⟨δ_e, hδe0, hδe_sub⟩ :=
    (hcth_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWgood_open hcth_sub_W
  let ε₀ : ℝ := min (r_inj / 4) (δ_e / 4)
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  let W : Euc 2 → M := fun v => g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus v), 0)
  have hW_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W Set.univ :=
    (g.contMDiff_extMap.comp (((contDiff_sphereReflectTo u₀).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff).contMDiffOn
  have hW0 : W 0 = F (euc2ProdToEuc4 (x₀, 0)) := by
    have h0 : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    dsimp only [W]; rw [h0, sphereReflectTo_northPole, g.extMap_eq u₀ ⟨0, mem_closedBall_self zero_le_one⟩]
    change g.core u₀ = F (euc2ProdToEuc4 (x₀, 0))
    rw [S'.hHit_eq l, ← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l (S'.x_hit l)]; rfl
  have hTr := s32c_sphere_refl_transverse_of_hit Qv hLift S1 S2_r1 S' l
  have hz0_UF : euc2ProdToEuc4 (x₀, 0) ∈ UF := hKret_sub ⟨(x₀, 0),
    ⟨hcth_sub_Aclosed (Metric.self_subset_cthickening _ (interior_subset hx0_intAin)), mem_closedBall_self zero_le_one⟩, rfl⟩
  obtain ⟨ρ, r₀, sgn, H, hρ0, _, hr₀0, hr₀1, hH0, hH1, hHimg, -⟩ :=
    r2b_transverse_hit_to_meridian_circle hOK.1 hz0_UF hOK.2.1 (hOK.2.2.1 _ hz0_UF) isOpen_univ (Set.mem_univ 0) hW_cd hW0 hTr
      isOpen_interior hx0_intAin zero_lt_one zero_lt_one (fun _ _ => Set.mem_univ _)
      (fun u hu v hv => hKret_sub ⟨(u, v), ⟨hcth_sub_Aclosed (Metric.self_subset_cthickening _ (interior_subset hu)), mem_closedBall_zero_iff.mpr hv⟩, rfl⟩)
  let D_sph : C(ClosedD2, M) := ⟨fun w => g.core (puncturedSphereCap u₀ hρ0 w), g.core.continuous.comp (puncturedSphereCap u₀ hρ0).continuous⟩
  have hDsph_bdry : ∀ z : BoundaryS1, D_sph (boundaryS1ToD2 z) = W (ρ • z.1) := fun z => by
    change g.framing (puncturedSphereCap u₀ hρ0 (boundaryS1ToD2 z), ⟨0, mem_closedBall_self zero_le_one⟩) = g.extMap _
    rw [← g.extMap_eq (puncturedSphereCap u₀ hρ0 (boundaryS1ToD2 z)) ⟨0, mem_closedBall_self zero_le_one⟩,
      puncturedSphereCap_boundary u₀ hρ0 z]
  have hDsph_sub_sph : Set.range D_sph ⊆ Set.range g.core := by
    rintro _ ⟨w, rfl⟩; exact ⟨puncturedSphereCap u₀ hρ0 w, rfl⟩
  let K_cap : Set M := Set.range D_sph ∪ Set.range H
  have hKcap_cl : IsClosed K_cap :=
    (isCompact_range D_sph.continuous).isClosed.union (isCompact_range H.continuous).isClosed
  have hA0_disj_Kcap : ∀ u ∈ A_in, F (euc2ProdToEuc4 (u, 0)) ∉ K_cap := by
    intro u hu hmem
    rcases hmem with ⟨w, hw⟩ | ⟨⟨t, z⟩, hEq⟩
    · have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hcth_sub_Aclosed (Metric.self_subset_cthickening _ hu)).1
      have hcore : F (euc2ProdToEuc4 (u, 0)) = (Qv.Q.S.whitney l).core ⟨u, hu_cl⟩ :=
        s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, hu_cl⟩
      have hp_eq : puncturedSphereCap u₀ hρ0 w = u₀ :=
        S'.hHit_unique l (puncturedSphereCap u₀ hρ0 w) ⟨⟨u, hu_cl⟩, hcore.symm.trans hw.symm⟩
      exact puncturedSphereCap_avoids_pole u₀ hρ0 w hp_eq
    · obtain ⟨u', hu', v', hv'0, hv'1, hHuv⟩ := hHimg t z
      have hz_eq := hKret_inj ⟨(u, 0), ⟨hcth_sub_Aclosed (Metric.self_subset_cthickening _ hu), mem_closedBall_self zero_le_one⟩, rfl⟩
        ⟨(u', v'), ⟨hcth_sub_Aclosed (Metric.self_subset_cthickening _ (interior_subset hu')), mem_closedBall_zero_iff.mpr (hv'1.trans hr₀1)⟩, rfl⟩
        (hEq.symm.trans hHuv)
      have hv_zero : (0 : Euc 2) = v' := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hv_zero, norm_zero] at hv'0; exact lt_irrefl 0 hv'0
  obtain ⟨r_lo, hrlo0, hrlo_lt_r0, hrlo_disj⟩ :=
    s32c_exists_normal_clearance_radius hOK.1 hOK.2.1.continuousOn hAin_cpt hr₀0
      (fun u hu v hv => hKret_sub ⟨(u, v), ⟨hcth_sub_Aclosed (Metric.self_subset_cthickening _ hu), mem_closedBall_zero_iff.mpr (hv.trans hr₀1)⟩, rfl⟩)
      hKcap_cl hA0_disj_Kcap
  have hrlo1 : r_lo < 1 := lt_of_lt_of_le hrlo_lt_r0 hr₀1
  refine ⟨ε₀, hε₀0, fun ε hε0 hε_le => ?_⟩
  have h2ε_rinj : 2 * ε < r_inj := by have : ε₀ ≤ r_inj / 4 := min_le_left _ _; linarith
  have h2ε_δe : 2 * ε < δ_e := by have : ε₀ ≤ δ_e / 4 := min_le_right _ _; linarith
  have hAclosed_th : ∀ u ∈ A_closed, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_inj K_ret := by
    intro u hu v hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrinj0 _ ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      have hvpos : 0 < ‖v‖ := by linarith
      let v1 : Euc 2 := ‖v‖⁻¹ • v
      have hv1_norm : ‖v1‖ = 1 := by
        dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (u, v1), ⟨(u, v1), ⟨hu, mem_closedBall_zero_iff.mpr hv1_norm.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v1) = euc2ProdToEuc4 (0, v - v1) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4], s32c06_norm_euc2Prod_zero_left]
      have hsub : v - v1 = (1 - ‖v‖⁻¹) • v := by dsimp only [v1]; module
      have hnn : 0 ≤ 1 - ‖v‖⁻¹ := by rw [sub_nonneg, inv_le_one₀ hvpos]; exact hv1.le
      have hnv : ‖v - v1‖ = ‖v‖ - 1 := by
        rw [hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']
      linarith
  have hNfull_sub_th : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_in ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_inj K_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hAclosed_th u (hcth_sub_Aclosed hu) v (mem_closedBall_zero_iff.mp hv)
  have hNfull_good : ∀ u ∈ Metric.cthickening δ_u A_in, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ UF ∧ F (euc2ProdToEuc4 (u, v)) ∈ U_shell ∧ F (euc2ProdToEuc4 (u, v)) ∉ K_tot_ext := by
    intro u hu v hv
    by_cases hv1 : ‖v‖ ≤ 1
    · have huo := hcth_open u hu
      exact ⟨hKret_sub ⟨(u, v), ⟨hcth_sub_Aclosed hu, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩,
        hBase_shell u huo.1 huo.2 ⟨v, mem_closedBall_zero_iff.mpr hv1⟩,
        hcth_avoid_tot u hu ⟨v, mem_closedBall_zero_iff.mpr hv1⟩⟩
    · push Not at hv1
      have hvpos : 0 < ‖v‖ := by linarith
      let v1 : Euc 2 := ‖v‖⁻¹ • v
      have hv1_norm : ‖v1‖ = 1 := by
        dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hmem_th : (u, v) ∈ Metric.thickening δ_e (Metric.cthickening δ_u A_in ×ˢ ClosedD2) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨(u, v1), ⟨hu, mem_closedBall_zero_iff.mpr hv1_norm.le⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        have hsub : v - v1 = (1 - ‖v‖⁻¹) • v := by dsimp only [v1]; module
        have hnn : 0 ≤ 1 - ‖v‖⁻¹ := by rw [sub_nonneg, inv_le_one₀ hvpos]; exact hv1.le
        have hnv : ‖v - v1‖ = ‖v‖ - 1 := by
          rw [hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']
        linarith
      have hW : (u, v) ∈ W_good := hδe_sub hmem_th; exact ⟨hW.1, hW.2.1, hW.2.2⟩
  obtain ⟨P, hP_out, hP_push, hP_box, _⟩ :=
    r2b_chart_radial_pushout_box hOK.1 hOK.2.1 hOK.2.2.1 hAin_cpt hAin_ne hδu0 hrlo0 hrlo1 hε0
      (hNfull_sub_th.trans hrinj_sub) (hrinj_inj.mono hNfull_sub_th)
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A_in ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  let rev : unitInterval → unitInterval := fun s => ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  have hrev_c : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let D_ori : C(ClosedD2, M) :=
    if sgn then P.comp D_sph else (P.comp D_sph).comp ⟨r2bReflD2, r2bReflD2_continuous⟩
  let H_rev : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => P (H (rev p.1, if sgn then p.2 else r2bReflS1 p.2)),
     P.continuous.comp (H.continuous.comp ((hrev_c.comp continuous_fst).prodMk
       (by cases sgn; exact r2bReflS1_continuous.comp continuous_snd; exact continuous_snd)))⟩
  let γ_out : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (x₀, (1 + ε) • z.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk ((continuous_subtype_val).const_smul (1 + ε))))
       fun z => (hNfull_good x₀ (Metric.self_subset_cthickening _ (interior_subset hx0_intAin)) ((1 + ε) • z.1) (by
         rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).1⟩
  have hHrev0 : ∀ z : BoundaryS1, H_rev (0, z) = γ_out z := fun z => by
    change P (H (rev 0, if sgn then z else r2bReflS1 z)) = F (euc2ProdToEuc4 (x₀, (1 + ε) • z.1))
    have hrev0 : rev 0 = 1 := Subtype.ext (by simp [rev])
    rw [hrev0, hH1]
    have hinv : (if sgn then (if sgn then z else r2bReflS1 z) else r2bReflS1 (if sgn then z else r2bReflS1 z)) = z := by
      cases sgn <;> simp
    rw [hinv]
    have hnv : ‖r₀ • z.1‖ = r₀ := by rw [norm_smul, Real.norm_of_nonneg hr₀0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    rw [hP_push x₀ (interior_subset hx0_intAin) (r₀ • z.1) (by rw [hnv]; exact hrlo_lt_r0.le) (by rw [hnv]; linarith),
      hnv, smul_smul, div_mul_cancel₀ _ hr₀0.ne']
  have hHrev1 : ∀ z : BoundaryS1, H_rev (1, z) = D_ori (boundaryS1ToD2 z) := fun z => by
    have hrev1 : rev 1 = 0 := Subtype.ext (by simp [rev])
    change P (H (rev 1, if sgn then z else r2bReflS1 z)) = _
    rw [hrev1, hH0]
    dsimp only [D_ori]; cases sgn
    · change P (W (0 + ρ • (r2bReflS1 z).1)) = P (D_sph (r2bReflD2 (boundaryS1ToD2 z)))
      rw [zero_add, r2bReflD2_boundary, hDsph_bdry]
    · change P (W (0 + ρ • z.1)) = P (D_sph (boundaryS1ToD2 z))
      rw [zero_add, hDsph_bdry]
  obtain ⟨D_hit, hDhit_bdry, hDhit_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_ori γ_out H_rev hHrev0 hHrev1
  have hDhit_P : ∀ w : ClosedD2, ∃ x ∈ K_cap, D_hit w = P x := fun w => by
    rcases hDhit_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · dsimp only [D_ori] at hw'; cases sgn
      · exact ⟨D_sph (r2bReflD2 w'), Or.inl ⟨_, rfl⟩, hw'.symm⟩
      · exact ⟨D_sph w', Or.inl ⟨_, rfl⟩, hw'.symm⟩
    · exact ⟨H (rev t, if sgn then z else r2bReflS1 z), Or.inr ⟨_, rfl⟩, hEq.symm⟩
  have hKcap_props : ∀ x ∈ K_cap,
      P x ∈ U_shell ∧ P x ∉ K_tot_ext ∧ P x ∉ S1.B.swarmRetainedBase S1.ρ l := by
    intro x hx
    have hx_good : x ∈ U_shell ∧ x ∉ K_tot_ext ∧
        ∀ u ∈ A_closed, u ∉ A_in → ∀ v : ClosedD2, x ≠ F (euc2ProdToEuc4 (u, v.1)) := by
      rcases hx with ⟨w, rfl⟩ | ⟨⟨t, z⟩, rfl⟩
      · have hs : D_sph w ∈ Set.range g.core := hDsph_sub_sph ⟨w, rfl⟩
        exact ⟨hSph_shell hs, fun hk => Set.disjoint_left.mp hSph_avoid_tot hs hk,
          fun u hu huNA v hEq => hSph_avoid_outer u hu huNA v (hEq ▸ hs)⟩
      · obtain ⟨u, hu, v, _, hv1, hHuv⟩ := hHimg t z
        have hu_cth : u ∈ Metric.cthickening δ_u A_in := Metric.self_subset_cthickening _ (interior_subset hu)
        have hng := hNfull_good u hu_cth v (by linarith [hr₀1])
        refine ⟨hHuv ▸ hng.2.1, hHuv ▸ hng.2.2, fun u' hu' hu'NA v' hEq => ?_⟩
        have hz_eq := hKret_inj ⟨(u, v), ⟨hcth_sub_Aclosed hu_cth, mem_closedBall_zero_iff.mpr (hv1.trans hr₀1)⟩, rfl⟩
          ⟨(u', v'), ⟨hu', v'.2⟩, rfl⟩ (hHuv.symm.trans hEq)
        have hu_eq : u = u' := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hu'NA (hu_eq ▸ interior_subset hu)
    by_cases hxB : x ∈ F '' B_box
    · rcases hxB with ⟨z, hzB, rfl⟩
      obtain ⟨t, ht1, htzB, hPEq⟩ := hP_box z hzB
      rcases hzB with ⟨⟨u, v⟩, ⟨hu_cth, hv_lo, hv_hi⟩, rfl⟩
      rcases htzB with ⟨⟨u', v'⟩, ⟨hu'_cth, _, hv'_hi⟩, hz'_eq⟩
      have hng' := hNfull_good u' hu'_cth v' hv'_hi
      refine ⟨by rw [hPEq, ← hz'_eq]; exact hng'.2.1,
        by rw [hPEq, ← hz'_eq]; exact hng'.2.2, fun hret => ?_⟩
      rcases hret with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩
      have hu₂_cl : u₂ ∈ A_closed := ⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩
      have hv₂_le1 : ‖v₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hv₂
      have hpair : (u, t • v) = (u', v') := by
        have := congrArg euc4ToEuc2Prod hz'_eq.symm
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have htv_hi : ‖t • v‖ ≤ 1 + 2 * ε := by
        have hveq : t • v = v' := (Prod.mk.inj hpair).2
        rw [hveq]; exact hv'_hi
      by_cases hv1 : 1 < ‖v‖
      · have htv_gt1 : 1 < ‖t • v‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
        have hPEq' : P (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, t • v)) := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hPEq
        have hzinj := hrinj_inj (hAclosed_th u (hcth_sub_Aclosed hu_cth) (t • v) htv_hi)
          (hAclosed_th u₂ hu₂_cl v₂ (by linarith))
          (hPEq'.symm.trans hEq₂.symm)
        have hv_eq : t • v = v₂ := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzinj
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hv_eq] at htv_gt1; linarith
      · push Not at hv1
        have hu_in : u ∈ A_in := by
          by_contra huNA; exact hx_good.2.2 u (hcth_sub_Aclosed hu_cth) huNA ⟨v, mem_closedBall_zero_iff.mpr hv1⟩ rfl
        have hv_ge_rlo : r_lo ≤ ‖v‖ := by
          by_contra hlt; push Not at hlt; exact hrlo_disj u hu_in v hlt hx
        have hPval : P (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v)) :=
          hP_push u hu_in v hv_ge_rlo (by linarith)
        have hnv_pos : 0 < ‖v‖ := by linarith
        have hpush_norm : ‖((1 + ε) / ‖v‖) • v‖ = 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnv_pos.le), div_mul_cancel₀ _ hnv_pos.ne']
        have hzinj := hrinj_inj (hAclosed_th u (hcth_sub_Aclosed hu_cth) (((1 + ε) / ‖v‖) • v) (by rw [hpush_norm]; linarith))
          (hAclosed_th u₂ hu₂_cl v₂ (by linarith)) (hPval.symm.trans hEq₂.symm)
        have hv_eq : ((1 + ε) / ‖v‖) • v = v₂ := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzinj
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hv_eq] at hpush_norm; linarith
    · rw [hP_out x hxB]
      refine ⟨hx_good.1, hx_good.2.1, fun hret => ?_⟩
      rcases hret with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩
      have hu₂_cl : u₂ ∈ A_closed := ⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩
      by_cases hu₂_in : u₂ ∈ A_in
      · have hv_ge : r_lo ≤ ‖v₂‖ := by
          by_contra hlt; push Not at hlt; exact hrlo_disj u₂ hu₂_in v₂ hlt (hEq₂ ▸ hx)
        exact hxB ⟨euc2ProdToEuc4 (u₂, v₂),
          ⟨(u₂, v₂), ⟨Metric.self_subset_cthickening _ hu₂_in, by linarith,
            (mem_closedBall_zero_iff.mp hv₂).trans (by linarith)⟩, rfl⟩, hEq₂⟩
      · exact hx_good.2.2 u₂ hu₂_cl hu₂_in ⟨v₂, hv₂⟩ hEq₂.symm
  refine ⟨D_hit, hDhit_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hmem
    obtain ⟨x, hx, hEq⟩ := hDhit_P w
    have hp := hKcap_props x hx
    rw [hEq] at hmem
    rcases hmem with hKe | hS1
    · exact hp.2.1 (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · exact hp.2.2 hbase
      · exact hp.2.1 (Or.inr htor)
  · rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx, hEq⟩ := hDhit_P w; rw [hEq]; exact (hKcap_props x hx).1

/-- **Unconditional Stage-1 Retained-Base Meridian Cap (`s32c_stage1_retainedBase_meridian_cap_uncond`)**. -/
theorem s32c_stage1_retainedBase_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hBase_shell : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ U_shell)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1) (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_mer : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_mer) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_mer ⊆ U_shell := by
  classical
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  obtain ⟨ε_hit, hεhit0, hDhit⟩ :=
    s32c_stage1_hit_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hBase_avoid hBase_shell
  obtain ⟨α, hα0, hα1, hα_open⟩ := s32c_puncturedDisk_path_avoiding_balls
    ((S1.C l).size_pos (S1.δ l)) ((S1.C l).size_in (S1.δ l)) ((S1.C l).size_gap (S1.δ l))
    hu₀_lt1 (mem_ball_zero_iff.mp (S'.hx_open l)) hu₀_ret (S'.hx_retained l)
  let A_closed : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAclosed_cpt : IsCompact A_closed := s32c_isCompact_retainedBaseDomain Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩; exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huret, rfl⟩; exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu, huret⟩, hv⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAclosed_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := hKret_eq ▸ hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := hKret_eq ▸ hOK.2.2.2.2.1
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  let W_good : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (U_shell ∩ (K_ext ∪ K_tor)ᶜ))
  have hW_open : IsOpen W_good :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1
      (hU_open.inter (hK_cl.union hKtor_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  have hα_sub_W : Set.range α ×ˢ ClosedD2 ⊆ W_good := by
    rintro ⟨u, v⟩ ⟨⟨t, rfl⟩, hv⟩
    have ho := hα_open t
    refine ⟨(hKret_eq ▸ hOK.2.2.2.1) ⟨(α t, v), ⟨⟨ho.1.le, fun j => (ho.2 j).le⟩, hv⟩, rfl⟩,
      hBase_shell (α t) ho.1 ho.2 ⟨v, hv⟩, fun hmem => ?_⟩
    rcases hmem with hKe | hT
    · exact hBase_avoid (α t) ho.1 ho.2 ⟨v, hv⟩ hKe
    · rcases Set.mem_iUnion.mp hT with ⟨j, hj⟩
      exact s32c_baseOpen_disj_torus Qv hLift S1 l ho.1 ho.2 ⟨v, hv⟩ j hj
  obtain ⟨δ_s, hδs0, hδs_sub⟩ :=
    ((isCompact_range α.continuous).prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hW_open hα_sub_W
  let ε₀ : ℝ := min (min ε_hit (r_inj / 2)) (δ_s / 2)
  have hε₀0 : 0 < ε₀ := lt_min (lt_min hεhit0 (half_pos hrinj0)) (half_pos hδs0)
  refine ⟨ε₀, hε₀0, fun ε hε0 hε_le => ?_⟩
  have hε_hit : ε ≤ ε_hit := hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_inj : ε < r_inj := (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hrinj0)
  have hε_δs : ε < δ_s := (hε_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδs0)
  obtain ⟨D_hit, hDhit_bdry, hDhit_avoid, hDhit_shell⟩ := hDhit ε hε0 hε_hit
  have hTube_prop : ∀ (t : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ UF ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell := fun t z => by
    have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hmem_th : (α t, (1 + ε) • z.1) ∈ Metric.thickening δ_s (Set.range α ×ˢ ClosedD2) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(α t, z.1), ⟨⟨t, rfl⟩, mem_closedBall_zero_iff.mpr hz1.le⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
        show (1 + ε) • z.1 - z.1 = ε • z.1 by module, norm_smul, Real.norm_of_nonneg hε0.le, hz1, mul_one]
      exact hε_δs
    have hW := hδs_sub hmem_th
    refine ⟨hW.1, fun hmem => ?_, hW.2.1⟩
    rcases hmem with hKe | hS1
    · exact hW.2.2 (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rcases hbase with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩
        have hmem_inj1 : euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ Metric.thickening r_inj K_ret := by
          rw [Metric.mem_thickening_iff]
          refine ⟨euc2ProdToEuc4 (α t, z.1),
            ⟨(α t, z.1), ⟨⟨(hα_open t).1.le, fun j => ((hα_open t).2 j).le⟩, mem_closedBall_zero_iff.mpr hz1.le⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm, show euc2ProdToEuc4 (α t, (1 + ε) • z.1) - euc2ProdToEuc4 (α t, z.1) =
            euc2ProdToEuc4 (0, ε • z.1) by ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring,
            s32c06_norm_euc2Prod_zero_left, norm_smul, Real.norm_of_nonneg hε0.le, hz1, mul_one]
          exact hε_inj
        have hmem_inj2 : handleToEuc4 (⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩) ∈ Metric.thickening r_inj K_ret :=
          Metric.self_subset_thickening hrinj0 _ ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩, hv₂⟩, rfl⟩
        have hzinj := hrinj_inj hmem_inj1 hmem_inj2 hEq₂.symm
        have hv_eq : (1 + ε) • z.1 = v₂ := by
          have := congrArg (fun q => (euc4ToEuc2Prod q).2) hzinj
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hn1 : ‖(1 + ε) • z.1‖ = 1 + ε := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]
        rw [hv_eq] at hn1; linarith [mem_closedBall_zero_iff.mp hv₂]
      · exact hW.2.2 (Or.inr htor)
  let H_slide : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hTube_prop p.1 p.2).1⟩
  let γ_u0 : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)),
     H_slide.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
       change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
  obtain ⟨D_mer, hDmer_bdry, hDmer_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_hit γ_u0 H_slide
      (fun z => by change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)); rw [hα0])
      (fun z => by change F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = _; rw [hα1, hDhit_bdry z])
  refine ⟨D_mer, hDmer_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hDhit_avoid ⟨w', hw'⟩ hK
    · rw [← hEq] at hK; exact (hTube_prop t z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hDhit_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (hTube_prop t z).2.2

/-- **Radial-Collar Radius Lift (`s32c_stage1_retainedBase_meridian_cap_at_radius`)**. -/
theorem s32c_stage1_retainedBase_meridian_cap_at_radius
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hBase_shell : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ U_shell)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1) (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖)
    {ε_base : ℝ} (hεbase0 : 0 < ε_base)
    (hCollar : ∀ (s : ℝ) (z : BoundaryS1), 1 < s → s ≤ 1 + ε_base →
      euc2ProdToEuc4 (u₀, s • z.1) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, s • z.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, s • z.1)) ∈ U_shell) :
    ∃ D_mer : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε_base) • z.1))) ∧
      Disjoint (Set.range D_mer) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
      Set.range D_mer ⊆ U_shell := by
  obtain ⟨ε₀, hε₀0, hD⟩ :=
    s32c_stage1_retainedBase_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hBase_avoid hBase_shell hu₀_lt1 hu₀_ret
  let ε₁ : ℝ := min ε₀ ε_base
  have hε₁0 : 0 < ε₁ := lt_min hε₀0 hεbase0
  obtain ⟨D₁, hD1_bdry, hD1_avoid, hD1_shell⟩ := hD ε₁ hε₁0 (min_le_left _ _)
  let F := (S1.B.base l).F (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε_base) + (t : ℝ) * (1 + ε₁)
  have hrad_c : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε_base := fun t => by
    have hle : ε₁ ≤ ε_base := min_le_right _ _
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u₀, rad p.1 • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))))
       fun p => (hCollar (rad p.1) p.2 (hrad_b p.1).1 (hrad_b p.1).2).1⟩
  let γ_b : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε_base) • z.1)),
     H_rad.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
       change F (euc2ProdToEuc4 (u₀, rad 0 • z.1)) = _; simp [rad]⟩
  obtain ⟨D_mer, hDmer_bdry, hDmer_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
      (fun z => by change F (euc2ProdToEuc4 (u₀, rad 0 • z.1)) = F (euc2ProdToEuc4 (u₀, (1 + ε_base) • z.1)); simp [rad])
      (fun z => by change F (euc2ProdToEuc4 (u₀, rad 1 • z.1)) = D₁ (boundaryS1ToD2 z); simp [rad, hD1_bdry z, F])
  refine ⟨D_mer, hDmer_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD1_avoid ⟨w', hw'⟩ hK
    · rw [← hEq] at hK; exact (hCollar (rad t) z (hrad_b t).1 (hrad_b t).2).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hD1_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (hCollar (rad t) z (hrad_b t).1 (hrad_b t).2).2.2

set_option maxHeartbeats 2400000 in
/-- **Unconditional Stage-1 Torus Meridian Cap Along Any Clean Path (`s32c_stage1_torus_meridian_cap_path_uncond`)**. -/
theorem s32c_stage1_torus_meridian_cap_path_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 → (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hBase_shell : ∀ u : Euc 2, ‖u‖ < 1 → (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ U_shell)
    (hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext)
    (hγ_shell : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let θ_s : BoundaryS1 := (γ 1).1
  let φ_s : BoundaryS1 := (γ 1).2
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hu_seam_props : ∀ z : BoundaryS1,
      ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ < 1 ∧
      ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u m‖ := fun z => by
    constructor
    · calc ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z.1‖ := norm_add_le _ _
        _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
            rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one]
        _ < 1 := (S1.C l).size_in (S1.δ l) j
    · intro m hmj
      have hd : ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j‖ = (S1.δ l).1 j := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
          norm_eq_one_of_boundaryS1 z, mul_one]
      have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) (((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j)
      have hrev : ‖(S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • z.1)‖ =
          ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u m‖ := norm_sub_rev _ _
      rw [show ((S1.C l).u m - (S1.C l).u j) - (((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j) =
        (S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • z.1) by abel, hrev, hd] at htri
      linarith
  have hu_s_lt1 : ‖u_s‖ < 1 := (hu_seam_props z_s).1
  have hu_s_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := (hu_seam_props z_s).2
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hu_s_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_max : ℝ := min ((1 - ‖u_s‖) / 2) (m_other / 2)
  have htmax0 : 0 < t_max := lt_min (by linarith) (half_pos hmo0)
  have hstrip_open : ∀ t : ℝ, 0 < t → t ≤ t_max →
      ‖u_s + t • z_s.1‖ < 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖(u_s + t • z_s.1) - (S1.C l).u m‖ := by
    intro t ht0 htt
    have ht1 : t ≤ (1 - ‖u_s‖) / 2 := htt.trans (min_le_left _ _)
    have ht2 : t ≤ m_other / 2 := htt.trans (min_le_right _ _)
    have hnz : ‖t • z_s.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one]
    refine ⟨by have := norm_add_le u_s (t • z_s.1); linarith, fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show (u_s + t • z_s.1) - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), norm_eq_one_of_boundaryS1 z_s, mul_one]
      linarith
    · have hne : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩⟩
      have hm_le : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [m_other]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
      have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
      rw [show (u_s - (S1.C l).u m) - -(t • z_s.1) = (u_s + t • z_s.1) - (S1.C l).u m by abel, norm_neg, hnz] at htri
      linarith
  have hseam_all : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v)) =
        G (torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v) := fun z v hv => by
    have hp := hu_seam_props z
    have huz_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u m‖ := fun m => by
      by_cases hmj : m = j
      · subst hmj
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
          norm_eq_one_of_boundaryS1 z, mul_one]
      · exact (hp.2 m hmj).le
    let p_att : attachingRegion := ⟨(⟨z.1, sphere_subset_closedBall z.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
    exact ⟨hOK.2.2.2.1 ⟨(⟨_, mem_closedBall_zero_iff.mpr hp.1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), huz_ret, rfl⟩,
      (S1.t l).hseam_glue j p_att⟩
  have hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
      euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v)) ∉ G '' modelPuncturedTorus4D := fun t ht0 htt v hv => by
    have hu_eq : (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1 = u_s + t • z_s.1 := by dsimp only [u_s]; module
    rw [hu_eq]
    have ho := hstrip_open t ht0 htt
    exact ⟨hOK.2.2.2.1 ⟨(⟨_, mem_closedBall_zero_iff.mpr ho.1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩),
        fun m => (ho.2 m).le, rfl⟩,
      s32c_baseOpen_disj_torus Qv hLift S1 l ho.1 ho.2 ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩ j⟩
  obtain ⟨t₀, ε_strip, ht₀0, ht₀_le, hεstrip0, hStrip_ntor⟩ :=
    s32c_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j) hseam_all z_s htmax0 hbase_out
  let u_in : Euc 2 := u_s + t₀ • z_s.1
  have hu_in_open := hstrip_open t₀ ht₀0 ht₀_le
  obtain ⟨ε_in, hεin0, hDin⟩ :=
    s32c_stage1_retainedBase_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hBase_avoid hBase_shell hu_in_open.1 hu_in_open.2
  let A_closed : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hAclosed_cpt : IsCompact A_closed := s32c_isCompact_retainedBaseDomain Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩; exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huret, rfl⟩; exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu, huret⟩, hv⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAclosed_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := hKret_eq ▸ hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := hKret_eq ▸ hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) s32c_isCompact_modelPuncturedTorus4D ((S1.t l).htor_dom j)
      ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  let K_other : Set M := ⋃ j' ∈ ({j' : Fin (S1.C l).g | j' ≠ j} : Set (Fin (S1.C l).g)),
    (S1.t l).torusMap j' '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other := by
    have hEq : K_other = ⋃ j' : Fin (S1.C l).g,
        if j' ≠ j then (S1.t l).torusMap j' '' modelPuncturedTorus4D else ∅ := by
      ext y; simp only [K_other, Set.mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨j', hne, hy⟩; exact ⟨j', by simp [hne, hy]⟩
      · rintro ⟨j', hy⟩; by_cases hne : j' ≠ j
        · rw [if_pos hne] at hy; exact ⟨j', hne, hy⟩
        · rw [if_neg hne] at hy; exact False.elim hy
    rw [hEq]
    refine isClosed_iUnion_of_finite fun j' => ?_
    by_cases hne : j' ≠ j
    · rw [if_pos hne]
      exact (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j').continuousOn.mono ((S1.t l).htor_dom j'))).isClosed
    · rw [if_neg hne]; exact isClosed_empty
  have hStrip_K : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∈ U_shell ∧
      F (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∉ K_ext ∪ K_other := by
    intro t ht v
    by_cases ht0 : t = 0
    · subst ht0; simp only [zero_smul, add_zero]
      have hsp : ((S1.t l).seamParam j z_s).1 = (θ_s, φ_s) := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
      have hEq : F (euc2ProdToEuc4 (u_s, v.1)) = G (torusThickMap θ_s.1 φ_s.1 v.1) := by
        have h1 := (hseam_all z_s v.1 (mem_closedBall_zero_iff.mp v.2)).2
        rw [show ((S1.t l).seamParam j z_s).1.1.1 = θ_s.1 from congrArg (fun p => p.1.1) hsp,
            show ((S1.t l).seamParam j z_s).1.2.1 = φ_s.1 from congrArg (fun p => p.2.1) hsp] at h1
        exact h1
      rw [hEq]
      refine ⟨hγ_shell 1 v, fun hmem => hmem.elim (hγ_avoid 1 v) fun hO => ?_⟩
      rcases Set.mem_iUnion₂.mp hO with ⟨j', hne, hj'⟩
      have hGmem : G (torusThickMap θ_s.1 φ_s.1 v.1) ∈ G '' modelPuncturedTorus4D :=
        ⟨_, ⟨((θ_s, φ_s), v), ⟨hγ_mem 1, Set.mem_univ _⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hne.symm) hGmem hj'
    · have ho := hstrip_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (ht.2.trans ht₀_le)
      refine ⟨hBase_shell _ ho.1 ho.2 v, fun hmem => hmem.elim (hBase_avoid _ ho.1 ho.2 v) fun hO => ?_⟩
      rcases Set.mem_iUnion₂.mp hO with ⟨j', _, hj'⟩
      exact s32c_baseOpen_disj_torus Qv hLift S1 l ho.1 ho.2 v j' hj'
  let S_strip : Set (Euc 2 × Euc 2) := ((fun t : ℝ => u_s + t • z_s.1) '' Set.Icc 0 t₀) ×ˢ ClosedD2
  have hSstrip_cpt : IsCompact S_strip :=
    (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).prod
      (isCompact_closedBall (0 : Euc 2) 1)
  let W_F_good : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (U_shell ∩ (K_ext ∪ K_other)ᶜ))
  have hWF_open : IsOpen W_F_good :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  have hSstrip_sub : S_strip ⊆ W_F_good := by
    rintro ⟨u, v⟩ ⟨⟨t, ht, rfl⟩, hv⟩
    have hK := hStrip_K t ht ⟨v, hv⟩
    have hu_A : u_s + t • z_s.1 ∈ A_closed := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [zero_smul, add_zero]
        refine ⟨hu_s_lt1.le, fun m => ?_⟩
        by_cases hmj : m = j
        · subst hmj; dsimp only [u_s]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
            norm_eq_one_of_boundaryS1 z_s, mul_one]
        · exact (hu_s_other m hmj).le
      · have ho := hstrip_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (ht.2.trans ht₀_le)
        exact ⟨ho.1.le, fun m => (ho.2 m).le⟩
    exact ⟨(hKret_eq ▸ hOK.2.2.2.1) ⟨(u_s + t • z_s.1, v), ⟨hu_A, hv⟩, rfl⟩, hK.1, hK.2⟩
  obtain ⟨δ_st, hδst0, hδst_sub⟩ := hSstrip_cpt.exists_thickening_subset_open hWF_open hSstrip_sub
  let K_γ : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ :=
    isCompact_univ.image (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
        (continuous_subtype_val.comp continuous_snd))))
  let W_G_good : Set Euc4 := UG ∩ Metric.thickening r_G modelPuncturedTorus4D ∩ G ⁻¹' (U_shell ∩ (K_ext ∪ K_other)ᶜ)
  have hWG_open : IsOpen W_G_good := by
    have hEq : W_G_good = Metric.thickening r_G modelPuncturedTorus4D ∩ (UG ∩ G ⁻¹' (U_shell ∩ (K_ext ∪ K_other)ᶜ)) := by
      ext z; simp [W_G_good, and_assoc, and_comm, and_left_comm]
    rw [hEq]
    exact Metric.isOpen_thickening.inter
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
        (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl))
  have hKγ_sub : K_γ ⊆ W_G_good := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩
    refine ⟨⟨(S1.t l).htor_dom j hmod, Metric.self_subset_thickening hrG0 _ hmod⟩,
      hγ_shell s v, fun hmem => hmem.elim (hγ_avoid s v) fun hO => ?_⟩
    rcases Set.mem_iUnion₂.mp hO with ⟨j', hne, hj'⟩
    exact Set.disjoint_left.mp ((S1.t l).htor_pw hne.symm) ⟨_, hmod, rfl⟩ hj'
  obtain ⟨δ_γ, hδγ0, hδγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open hWG_open hKγ_sub
  -- Torus normal-shell base clearance via `S32C_06A0.s32c_torus_normal_shell_avoids_base`:
  have hbase_inter_sub : (F '' K_ret) ∩ (G '' modelPuncturedTorus4D) ⊆
      F '' (euc2ProdToEuc4 '' ({u ∈ A_closed | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} ×ˢ ClosedD2)) := by
    rintro y ⟨hFmem, hGmem⟩
    have hFmem' : y ∈ F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖}) := by
      rwa [← hKret_eq]
    have hinter : y ∈ F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hFmem', hGmem⟩
    rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, rfl⟩
    have hpj' : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hpj
    have hp_ret : ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
      by_cases hmj : m = j
      · subst hmj; exact hpj'.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((p.1 : Euc 2) - (S1.C l).u j)
        rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) = (S1.C l).u m - p.1 by abel,
          norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
        linarith
    exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp_ret⟩, hpj'⟩, p.2.2⟩, rfl⟩, rfl⟩
  have hstrip_rad_all : ∀ z : BoundaryS1, ∃ tm > 0, ∀ t : ℝ, 0 < t → t ≤ tm →
      (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 ∈ A_closed := fun z => by
    let u_z := (S1.C l).u j + (S1.δ l).1 j • z.1
    have hp := hu_seam_props z
    let mz : ℝ :=
      if h : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty then
        ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_z - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
      else 1
    have hmz0 : 0 < mz := by
      dsimp only [mz]; split_ifs with h
      · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
        linarith [hp.2 m (Finset.mem_filter.mp hmF).2]
      · exact zero_lt_one
    refine ⟨min ((1 - ‖u_z‖) / 2) (mz / 2), lt_min (by linarith [hp.1]) (half_pos hmz0), fun t ht0 htt => ?_⟩
    have hu_eq : (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 = u_z + t • z.1 := by dsimp only [u_z]; module
    rw [hu_eq]
    have hnz : ‖t • z.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    refine ⟨by have := norm_add_le u_z (t • z.1); linarith [htt.trans (min_le_left _ _)], fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show u_z + t • z.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z.1 by dsimp only [u_z]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), norm_eq_one_of_boundaryS1 z, mul_one]
      linarith
    · have hne : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩⟩
      have hm_le : mz ≤ ‖u_z - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [mz]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
      have htri := norm_sub_norm_le (u_z - (S1.C l).u m) (-(t • z.1))
      rw [show (u_z - (S1.C l).u m) - -(t • z.1) = (u_z + t • z.1) - (S1.C l).u m by abel, norm_neg, hnz] at htri
      linarith [htt.trans (min_le_right _ _)]
  obtain ⟨ε_nb, hεnb0, hTor_nbase⟩ :=
    s32c_torus_normal_shell_avoids_base hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAclosed_cpt hKret_sub hKret_inj
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j)
      (fun u hu => hu.2 j)
      (fun z => ⟨(hu_seam_props z).1.le, fun m => by
        by_cases hmj : m = j
        · subst hmj
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
            norm_eq_one_of_boundaryS1 z, mul_one]
        · exact ((hu_seam_props z).2 m hmj).le⟩)
      (fun z v hv => (hseam_all z v hv).2) hbase_inter_sub hstrip_rad_all
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = (θ_s, φ_s) := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  have hmatch_seam : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_s, v) ∈ UF ∧ torusThickMap θ_s.1 φ_s.1 v ∈ UG ∧
      F (euc2ProdToEuc4 (u_s, v)) = G (torusThickMap θ_s.1 φ_s.1 v) := fun v hv => by
    have h1 := hseam_all z_s v hv
    rw [show ((S1.t l).seamParam j z_s).1.1.1 = θ_s.1 from congrArg (fun p => p.1.1) hsp_eq,
        show ((S1.t l).seamParam j z_s).1.2.1 = φ_s.1 from congrArg (fun p => p.2.1) hsp_eq] at h1
    exact ⟨h1.1, (S1.t l).htor_dom j ⟨((θ_s, φ_s), ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hγ_mem 1, Set.mem_univ _⟩, rfl⟩, h1.2⟩
  have hF_inj_fiber : Set.InjOn F ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1) :=
    (hKret_eq ▸ hOK.2.2.2.2.1).mono (by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(u_s, v), ⟨⟨hu_s_lt1.le, fun m => ?_⟩, hv⟩, rfl⟩
      by_cases hmj : m = j
      · subst hmj; dsimp only [u_s]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
          norm_eq_one_of_boundaryS1 z_s, mul_one]
      · exact (hu_s_other m hmj).le)
  let η_ang : ℝ := min (1 / 4) (δ_γ / 16)
  have hηang0 : 0 < η_ang := lt_min (by norm_num) (by positivity)
  obtain ⟨ε_tay, hεtay0, hTay⟩ :=
    r2b_seam_normal_taylor hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hF_inj_fiber hmatch_seam hηang0
  let ε₀ : ℝ := min (min (min ε_strip ε_in) (min ε_nb ε_tay)) (min (min (r_F / 4) (δ_st / 2)) (min (δ_γ / 16) (1 / 4)))
  have hε₀0 : 0 < ε₀ :=
    lt_min (lt_min (lt_min hεstrip0 hεin0) (lt_min hεnb0 hεtay0))
      (lt_min (lt_min (by positivity) (half_pos hδst0)) (lt_min (by positivity) (by norm_num)))
  refine ⟨ε₀, hε₀0, fun ε hε0 hε_le => ?_⟩
  have hε_strip : ε ≤ ε_strip := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_in : ε ≤ ε_in := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_nb : ε ≤ ε_nb := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_tay : ε ≤ ε_tay := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_rF : 3 * ε < r_F := by
    have : ε ≤ r_F / 4 := hε_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)); linarith
  have hε_δst : ε < δ_st := by
    have : ε ≤ δ_st / 2 := hε_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)); linarith
  have hε_δγ : ε ≤ δ_γ / 16 := hε_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_qtr : ε ≤ 1 / 4 := hε_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨D_in, hDin_bdry, hDin_avoid, hDin_shell⟩ := hDin ε hε0 hε_in
  obtain ⟨H_seam, hHseam0, hHseam1, hHseam_prop⟩ := hTay ε hε0 hε_tay
  have hStrip_good : ∀ (t : unitInterval) (w : BoundaryS1),
      euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      F (euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) ∈ U_shell := fun t w => by
    have ht_b : 0 ≤ (t : ℝ) * t₀ ∧ (t : ℝ) * t₀ ≤ t₀ := ⟨mul_nonneg t.2.1 ht₀0.le, mul_le_of_le_one_left ht₀0.le t.2.2⟩
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    have hmem_th : (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening δ_st S_strip := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u_s + ((t : ℝ) * t₀) • z_s.1, w.1), ⟨⟨(t : ℝ) * t₀, ht_b, rfl⟩, mem_closedBall_zero_iff.mpr hw1.le⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
        show (1 + ε) • w.1 - w.1 = ε • w.1 by module, norm_smul, Real.norm_of_nonneg hε0.le, hw1, mul_one]
      exact hε_δst
    have hW := hδst_sub hmem_th
    refine ⟨hW.1, fun hmem => ?_, hW.2.1⟩
    rcases hmem with hKe | hS1
    · exact hW.2.2 (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rcases hbase with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩
        have hu_A : u_s + ((t : ℝ) * t₀) • z_s.1 ∈ A_closed := by
          by_cases h0 : (t : ℝ) * t₀ = 0
          · rw [h0, zero_smul, add_zero]
            refine ⟨hu_s_lt1.le, fun m => ?_⟩
            by_cases hmj : m = j
            · subst hmj; dsimp only [u_s]
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
                norm_eq_one_of_boundaryS1 z_s, mul_one]
            · exact (hu_s_other m hmj).le
          · have ho := hstrip_open _ (lt_of_le_of_ne ht_b.1 (Ne.symm h0)) (ht_b.2.trans ht₀_le)
            exact ⟨ho.1.le, fun m => (ho.2 m).le⟩
        have hm1 : euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening r_F K_ret := by
          rw [Metric.mem_thickening_iff]
          refine ⟨euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, w.1), ⟨(_, w.1), ⟨hu_A, mem_closedBall_zero_iff.mpr hw1.le⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm, show euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) -
            euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, w.1) = euc2ProdToEuc4 (0, ε • w.1) by
              ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring,
            s32c06_norm_euc2Prod_zero_left, norm_smul, Real.norm_of_nonneg hε0.le, hw1, mul_one]
          linarith
        have hm2 : handleToEuc4 (⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩) ∈ Metric.thickening r_F K_ret :=
          Metric.self_subset_thickening hrF0 _ ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩, hv₂⟩, rfl⟩
        have hzinj := hrF_inj hm1 hm2 hEq₂.symm
        have hv_eq : (1 + ε) • w.1 = v₂ := by
          have := congrArg (fun q => (euc4ToEuc2Prod q).2) hzinj
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hn1 : ‖(1 + ε) • w.1‖ = 1 + ε := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
        rw [hv_eq] at hn1; linarith [mem_closedBall_zero_iff.mp hv₂]
      · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact (hStrip_ntor _ ht_b.1 ht_b.2 ε hε0 hε_strip w).2 hj'
        · exact hW.2.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hjj, hj'⟩))
  let H_strip : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hStrip_good p.1 p.2).1⟩
  have hPath_good : ∀ (s : unitInterval) (w : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ UG ∧
      G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈ U_shell := fun s w => by
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    have hmem_th : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ Metric.thickening δ_γ K_γ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨torusThickMap (γ s).1.1 (γ s).2.1 w.1, ⟨(s, ⟨w.1, mem_closedBall_zero_iff.mpr hw1.le⟩), Set.mem_univ _, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) - torusThickMap (γ s).1.1 (γ s).2.1 w.1 =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1, ((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1) := by
        ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
      rw [hsub]
      have hle := s32c06_norm_euc2Prod_le_add (((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1) (((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1)
      have h0 : |w.1 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le
      have h1 : |w.1 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le
      have hn1 : ‖((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1‖ ≤ ε / 4 := by
        rw [norm_smul, norm_eq_one_of_boundaryS1 (γ s).1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hε0]; nlinarith
      have hn2 : ‖((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1‖ ≤ ε / 4 := by
        rw [norm_smul, norm_eq_one_of_boundaryS1 (γ s).2, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hε0]; nlinarith
      linarith
    have hW := hδγ_sub hmem_th
    refine ⟨hW.1.1, fun hmem => ?_, hW.2.1⟩
    rcases hmem with hKe | hS1
    · exact hW.2.2 (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · exact (hTor_nbase (γ s) (hγ_mem s) w ε hε0 hε_nb).2 (by
          change G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈ F '' K_ret
          rw [hKret_eq]; exact hbase)
      · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          rcases hj' with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
          have hz_eq := hrG_inj hW.1.2 (Metric.self_subset_thickening hrG0 _
            ⟨((θ₂, φ₂), v₂), ⟨hq₂, Set.mem_univ _⟩, rfl⟩) hEq.symm
          have hv2_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
          have hU1 := r2bTorusUnpack_torusThickMap (θ := (γ s).1) (φ := (γ s).2) (v := (1 + ε) • w.1)
            (by have h1 : |(1 + ε) * w.1 0| ≤ 1 + ε := by
                  rw [abs_mul, abs_of_pos (by linarith)]
                  have := (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le
                  rw [Real.norm_eq_abs] at this; nlinarith
                change -4 < (1 + ε) * w.1 0
                linarith [(abs_le.mp h1).1])
            (by have h1 : |(1 + ε) * w.1 1| ≤ 1 + ε := by
                  rw [abs_mul, abs_of_pos (by linarith)]
                  have := (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le
                  rw [Real.norm_eq_abs] at this; nlinarith
                change -4 < (1 + ε) * w.1 1
                linarith [(abs_le.mp h1).1])
          have hU2 := r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v₂.1 (0 : Fin 2)).trans hv2_le); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v₂.1 (1 : Fin 2)).trans hv2_le); linarith)
          have hveq : (1 + ε) • w.1 = v₂.1 := by
            have := congrArg r2bTorusUnpackV hz_eq; rwa [hU1.2.1, hU2.2.1] at this
          have hn1 : ‖(1 + ε) • w.1‖ = 1 + ε := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
          rw [hveq] at hn1; linarith
        · exact hW.2.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hjj, hj'⟩))
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
       fun p => (hPath_good p.1 p.2).1⟩
  have hSeam_good : ∀ (t : unitInterval) (w : BoundaryS1),
      H_seam (t, w) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧ H_seam (t, w) ∈ U_shell := fun t w => by
    obtain ⟨⟨u', v', _, hEqF, hu'd, hv'lo, hv'hi⟩, ⟨zG, _, hzGdom, hEqG, hvglo, hvghi, hθd, hφd⟩⟩ := hHseam_prop t w
    let vG := r2bTorusUnpackV zG
    have hvGpos : 0 < ‖vG‖ := by linarith
    let vG1 : Euc 2 := ‖vG‖⁻¹ • vG
    have hvG1_n : ‖vG1‖ = 1 := by
      dsimp only [vG1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvGpos.le), inv_mul_cancel₀ hvGpos.ne']
    have hzG_th : zG ∈ Metric.thickening δ_γ K_γ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨torusThickMap θ_s.1 φ_s.1 vG1, ⟨(1, ⟨vG1, mem_closedBall_zero_iff.mpr hvG1_n.le⟩), Set.mem_univ _, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← r2bTorusUnpack_reconstruct hzGdom]
      have hvv1 : ‖vG - vG1‖ = ‖vG‖ - 1 := by
        have hsub : vG - vG1 = (1 - ‖vG‖⁻¹) • vG := by dsimp only [vG1]; module
        have hnn : 0 ≤ 1 - ‖vG‖⁻¹ := by rw [sub_nonneg, inv_le_one₀ hvGpos]; linarith
        rw [hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hvGpos.ne']
      have hc0_le : |1 + (1 / 4 : ℝ) * vG 0| ≤ 2 := by
        have h := (PiLp.norm_apply_le vG (0 : Fin 2)).trans hvghi.le; rw [Real.norm_eq_abs] at h
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hc1_le : |1 + (1 / 4 : ℝ) * vG 1| ≤ 2 := by
        have h := (PiLp.norm_apply_le vG (1 : Fin 2)).trans hvghi.le; rw [Real.norm_eq_abs] at h
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
      have hdv0 : |vG 0 - vG1 0| ≤ 2 * ε := by
        have h := PiLp.norm_apply_le (vG - vG1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; change |(vG - vG1) 0| ≤ 2 * ε; linarith
      have hdv1 : |vG 1 - vG1 1| ≤ 2 * ε := by
        have h := PiLp.norm_apply_le (vG - vG1) (1 : Fin 2); rw [Real.norm_eq_abs] at h; change |(vG - vG1) 1| ≤ 2 * ε; linarith
      have hsub1 : (1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG - (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1 =
          (1 + (1 / 4 : ℝ) * vG 0) • (r2bTorusUnpackTheta zG - θ_s.1) + ((1 / 4 : ℝ) * (vG 0 - vG1 0)) • θ_s.1 := by module
      have hsub2 : (1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG - (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1 =
          (1 + (1 / 4 : ℝ) * vG 1) • (r2bTorusUnpackPhi zG - φ_s.1) + ((1 / 4 : ℝ) * (vG 1 - vG1 1)) • φ_s.1 := by module
      have hn1 : ‖(1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG - (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1‖ ≤ 2 * η_ang + ε / 2 := by
        rw [hsub1]
        have htri := norm_add_le ((1 + (1 / 4 : ℝ) * vG 0) • (r2bTorusUnpackTheta zG - θ_s.1)) (((1 / 4 : ℝ) * (vG 0 - vG1 0)) • θ_s.1)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_one_of_boundaryS1 θ_s, mul_one,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
        have hd : ‖r2bTorusUnpackTheta zG - θ_s.1‖ < η_ang := by simpa [dist_eq_norm] using hθd
        nlinarith [norm_nonneg (r2bTorusUnpackTheta zG - θ_s.1)]
      have hn2 : ‖(1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG - (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1‖ ≤ 2 * η_ang + ε / 2 := by
        rw [hsub2]
        have htri := norm_add_le ((1 + (1 / 4 : ℝ) * vG 1) • (r2bTorusUnpackPhi zG - φ_s.1)) (((1 / 4 : ℝ) * (vG 1 - vG1 1)) • φ_s.1)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_one_of_boundaryS1 φ_s, mul_one,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
        have hd : ‖r2bTorusUnpackPhi zG - φ_s.1‖ < η_ang := by simpa [dist_eq_norm] using hφd
        nlinarith [norm_nonneg (r2bTorusUnpackPhi zG - φ_s.1)]
      have htot := s32c06_norm_euc2Prod_le_add
        ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG - (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1)
        ((1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG - (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1)
      have hsp : torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG - torusThickMap θ_s.1 φ_s.1 vG1 =
          euc2ProdToEuc4
            ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG - (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1,
             (1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG - (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1) := by
        ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]
      rw [hsp]; have hη_le : η_ang ≤ δ_γ / 16 := min_le_right _ _; linarith
    have hWG := hδγ_sub hzG_th
    refine ⟨fun hmem => ?_, by rw [hEqG]; exact hWG.2.1⟩
    rcases hmem with hKe | hS1
    · rw [hEqG] at hKe; exact hWG.2.2 (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rcases hbase with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩
        have hv'pos : 0 < ‖v'‖ := by linarith
        let v'1 : Euc 2 := ‖v'‖⁻¹ • v'
        have hv'1_n : ‖v'1‖ = 1 := by
          dsimp only [v'1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'pos.le), inv_mul_cancel₀ hv'pos.ne']
        have hu_s_A : u_s ∈ A_closed := by
          refine ⟨hu_s_lt1.le, fun m => ?_⟩
          by_cases hmj : m = j
          · subst hmj; dsimp only [u_s]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
              norm_eq_one_of_boundaryS1 z_s, mul_one]
          · exact (hu_s_other m hmj).le
        have hm1 : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_F K_ret := by
          rw [Metric.mem_thickening_iff]
          refine ⟨euc2ProdToEuc4 (u_s, v'1), ⟨(u_s, v'1), ⟨hu_s_A, mem_closedBall_zero_iff.mpr hv'1_n.le⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm, show euc2ProdToEuc4 (u', v') - euc2ProdToEuc4 (u_s, v'1) = euc2ProdToEuc4 (u' - u_s, v' - v'1) by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
          have hle := s32c06_norm_euc2Prod_le_add (u' - u_s) (v' - v'1)
          have hnv : ‖v' - v'1‖ = ‖v'‖ - 1 := by
            have hsub : v' - v'1 = (1 - ‖v'‖⁻¹) • v' := by dsimp only [v'1]; module
            have hnn : 0 ≤ 1 - ‖v'‖⁻¹ := by rw [sub_nonneg, inv_le_one₀ hv'pos]; linarith
            rw [hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hv'pos.ne']
          linarith
        have hm2 : handleToEuc4 (⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩) ∈ Metric.thickening r_F K_ret :=
          Metric.self_subset_thickening hrF0 _ ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩, hv₂⟩, rfl⟩
        have hzinj := hrF_inj hm1 hm2 (hEqF.symm.trans hEq₂.symm)
        have hv_eq : v' = v₂ := by
          have := congrArg (fun q => (euc4ToEuc2Prod q).2) hzinj
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hv_eq] at hv'lo; linarith [mem_closedBall_zero_iff.mp hv₂]
      · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          rcases hj' with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
          have hz_eq := hrG_inj hWG.1.2 (Metric.self_subset_thickening hrG0 _
            ⟨((θ₂, φ₂), v₂), ⟨hq₂, Set.mem_univ _⟩, rfl⟩) (hEqG.symm.trans hEq.symm)
          have hv2_le : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
          have hU2 := r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v₂.1 (0 : Fin 2)).trans hv2_le); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v₂.1 (1 : Fin 2)).trans hv2_le); linarith)
          have hveq : r2bTorusUnpackV zG = v₂.1 := by
            have := congrArg r2bTorusUnpackV hz_eq; rwa [hU2.2.1] at this
          rw [hveq] at hvglo; linarith
        · rw [hEqG] at hj'; exact hWG.2.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hjj, hj'⟩))
  obtain ⟨H₁₂, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H_path H_seam (fun w => by rw [hHseam0 w]; rfl)
  obtain ⟨H_tot, hHtot0, hHtot1, hHtot_sub⟩ :=
    r2b_homotopy_trans H₁₂ H_strip (fun w => by
      rw [hH12_1 w, hHseam1 w]; change F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) =
        F (euc2ProdToEuc4 (u_s + ((0 : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)); simp)
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => G (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)),
     H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_in γ_in H_tot
      (fun w => by rw [hHtot0 w, hH12_0 w]; rfl)
      (fun w => by
        rw [hHtot1 w, hDin_bdry w]
        change F (euc2ProdToEuc4 (u_s + ((1 : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) =
          F (euc2ProdToEuc4 (u_in, (1 + ε) • w.1))
        simp [u_in])
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with hD | hH
    · exact Set.disjoint_left.mp hDin_avoid hD hK
    · rcases hHtot_sub hH with h12 | ⟨⟨t, z⟩, hEq⟩
      · rcases hH12_sub h12 with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
        · rw [← hEq] at hK; exact (hPath_good s z).2.1 hK
        · rw [← hEq] at hK; exact (hSeam_good t z).1 hK
      · rw [← hEq] at hK; exact (hStrip_good t z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with hD | hH
    · exact hDin_shell hD
    · rcases hHtot_sub hH with h12 | ⟨⟨t, z⟩, hEq⟩
      · rcases hH12_sub h12 with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
        · rw [← hEq]; exact (hPath_good s z).2.2
        · rw [← hEq]; exact (hSeam_good t z).2
      · rw [← hEq]; exact (hStrip_good t z).2.2

/-- **Unconditional Stage-1 Torus Meridian Cap (`s32c_stage1_torus_meridian_cap_uncond`)**. -/
theorem s32c_stage1_torus_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨-, -, -, γ, -, -, -, -, -, -, -, -, -, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  have hBase_mem : ∀ u : Euc 2, ‖u‖ < 1 → (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
    intro u hu hret v; rw [S1.stage1_thickening_eq l]; left
    exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
  have hγ_S1 : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
    intro s v; rw [S1.stage1_thickening_eq l]; right
    exact Set.mem_iUnion.mpr ⟨j, _, ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩, rfl⟩
  obtain ⟨ε₀, hε₀0, hD⟩ :=
    s32c_stage1_torus_meridian_cap_path_uncond Qv hLift S1 S2_r1 S' l j γ hγ_mem hγ1
      hK_cl hU_open hSph_avoid hSph_shell
      (fun u hu hr v => Set.disjoint_left.mp hS1_avoid (hBase_mem u hu hr v))
      (fun u hu hr v => hS1_shell (hBase_mem u hu hr v))
      (fun s v => Set.disjoint_left.mp hS1_avoid (hγ_S1 s v))
      (fun s v => hS1_shell (hγ_S1 s v))
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D_tor, hbdry, havoid, hsh⟩ := hD ε hε0 hεle
  exact ⟨D_tor, fun w => by rw [hbdry w, hγ0], havoid, hsh⟩

/-- **Radial-Collar Radius Lift for Stage-1 Torus Meridian Cap (`s32c_stage1_torus_meridian_cap_at_radius`)**. -/
theorem s32c_stage1_torus_meridian_cap_at_radius
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    {ε_tor : ℝ} (hεtor0 : 0 < ε_tor)
    (hCollar : ∀ (s : ℝ) (w : BoundaryS1), 1 < s → s ≤ 1 + ε_tor →
      torusThickMap θ₀.1 φ₀.1 (s • w.1) ∈ (S1.t l).torusOpenDom j ∧
      (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∈ U_shell) :
    ∃ D_tor : C(ClosedD2, M),
      (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
        (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε_tor) • w.1))) ∧
      Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
      Set.range D_tor ⊆ U_shell := by
  obtain ⟨ε₀, hε₀0, hD⟩ :=
    s32c_stage1_torus_meridian_cap_uncond Qv hLift S1 S2_r1 S' l j θ₀ φ₀ hmem
      hK_cl hU_open hSph_avoid hSph_shell hS1_avoid hS1_shell
  let ε₁ : ℝ := min ε₀ ε_tor
  have hε₁0 : 0 < ε₁ := lt_min hε₀0 hεtor0
  obtain ⟨D₁, hD1_bdry, hD1_avoid, hD1_shell⟩ := hD ε₁ hε₁0 (min_le_left _ _)
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε_tor) + (t : ℝ) * (1 + ε₁)
  have hrad_c : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε_tor := fun t => by
    have hle : ε₁ ≤ ε_tor := min_le_right _ _
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (rad p.1 • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       ((contDiff_torusThickMap_v θ₀.1 φ₀.1).continuous.comp
         ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
       fun p => (hCollar (rad p.1) p.2 (hrad_b p.1).1 (hrad_b p.1).2).1⟩
  let γ_b : C(BoundaryS1, M) :=
    ⟨fun w => (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε_tor) • w.1)),
     H_rad.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun w => by
       change (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (rad 0 • w.1)) = _; simp [rad]⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
      (fun w => by change (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (rad 0 • w.1)) =
                     (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε_tor) • w.1)); simp [rad])
      (fun w => by change (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 (rad 1 • w.1)) = D₁ (boundaryS1ToD2 w); simp [rad, hD1_bdry w])
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD1_avoid ⟨w', hw'⟩ hK
    · rw [← hEq] at hK; exact (hCollar (rad t) z (hrad_b t).1 (hrad_b t).2).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hD1_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (hCollar (rad t) z (hrad_b t).1 (hrad_b t).2).2.2

/-- Helper: `torusBasisAMap p ∈ modelPuncturedTorus4D` and its `φ 0 < -1/2`. -/
lemma s32c_torusBasisAMap_props (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D ∧
    (r2bTorusUnpackPhi (torusBasisAMap p)) 0 < -(1 / 2 : ℝ) := by
  let φ_p : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D]
    have h1 : ‖(torusAntiE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]⟩
  let v_p : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D]
    have h1 : ‖(torusBaseE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]⟩
  have hcos : 1 / 2 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg ((p.1.2 : Euc 2) 0)]
    linarith
  have hφp_0 : φ_p.1 0 < -(1 / 2 : ℝ) := by
    change Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) * (-1) - Real.sin _ * 0 < -(1 / 2 : ℝ); linarith
  have hvp1 : ‖v_p.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v_p.2
  have hU := r2bTorusUnpack_torusThickMap (θ := ⟨p.1.1.1, p.2⟩) (φ := φ_p) (v := v_p.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v_p.1 (0 : Fin 2)).trans hvp1); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v_p.1 (1 : Fin 2)).trans hvp1); linarith)
  refine ⟨⟨((⟨p.1.1.1, p.2⟩, φ_p), v_p), ⟨?_, Set.mem_univ _⟩, rfl⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖φ_p.1 - torusBaseE0‖ ^ 2
    have hφd : (1 : ℝ) ≤ ‖φ_p.1 - torusBaseE0‖ ^ 2 := by
      have h0 : |φ_p.1 0 - 1| ≤ ‖φ_p.1 - torusBaseE0‖ := by
        simpa [Real.norm_eq_abs, torusBaseE0] using PiLp.norm_apply_le (φ_p.1 - torusBaseE0) (0 : Fin 2)
      have : 3 / 2 < |φ_p.1 0 - 1| := by rw [abs_of_neg (by linarith)]; linarith
      nlinarith [norm_nonneg (φ_p.1 - torusBaseE0)]
    nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  · change (r2bTorusUnpackPhi (torusThickMap p.1.1.1 φ_p.1 v_p.1)) 0 < -(1 / 2 : ℝ)
    rw [hU.2.2.2]; exact hφp_0

/-- Helper: `torusBasisBMap p ∈ modelPuncturedTorus4D` and its `θ 0 < -1/2`. -/
lemma s32c_torusBasisBMap_props (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D ∧
    (r2bTorusUnpackTheta (torusBasisBMap p)) 0 < -(1 / 2 : ℝ) := by
  let θ_p : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D]
    have h1 : ‖(torusAntiE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]⟩
  let v_p : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D]
    have h1 : ‖(torusAntiE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]⟩
  have hcos : 1 / 2 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg ((p.1.2 : Euc 2) 0)]
    linarith
  have hθp_0 : θ_p.1 0 < -(1 / 2 : ℝ) := by
    change Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) * (-1) - Real.sin _ * 0 < -(1 / 2 : ℝ); linarith
  have hvp1 : ‖v_p.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v_p.2
  have hU := r2bTorusUnpack_torusThickMap (θ := θ_p) (φ := ⟨p.1.1.1, p.2⟩) (v := v_p.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v_p.1 (0 : Fin 2)).trans hvp1); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v_p.1 (1 : Fin 2)).trans hvp1); linarith)
  refine ⟨⟨((θ_p, ⟨p.1.1.1, p.2⟩), v_p), ⟨?_, Set.mem_univ _⟩, rfl⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖θ_p.1 - torusBaseE0‖ ^ 2 + ‖p.1.1.1 - torusBaseE0‖ ^ 2
    have hθd : (1 : ℝ) ≤ ‖θ_p.1 - torusBaseE0‖ ^ 2 := by
      have h0 : |θ_p.1 0 - 1| ≤ ‖θ_p.1 - torusBaseE0‖ := by
        simpa [Real.norm_eq_abs, torusBaseE0] using PiLp.norm_apply_le (θ_p.1 - torusBaseE0) (0 : Fin 2)
      have : 3 / 2 < |θ_p.1 0 - 1| := by rw [abs_of_neg (by linarith)]; linarith
      nlinarith [norm_nonneg (θ_p.1 - torusBaseE0)]
    nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  · change (r2bTorusUnpackTheta (torusThickMap θ_p.1 p.1.1.1 v_p.1)) 0 < -(1 / 2 : ℝ)
    rw [hU.2.2.1]; exact hθp_0

/-- Helper: every point of the open retained base `F '' (A_open × ClosedD2)` avoids ALL Stage-2 bodies! -/
lemma s32c_baseOpen_disj_stage2_bodies
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ)
    {u : Euc 2} (hu : ‖u‖ < 1) (hret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
    (v : ClosedD2) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
  have hS1m : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; left
    exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun k => (hret k).le, rfl⟩, rfl⟩
  by_cases hml : m = l
  · subst hml
    obtain ⟨hG, -, hA_eq, hB_eq⟩ := S1.stage1_basis_props m
    let j0 : Fin (S1.C m).g := j'.cast hG
    have hj'_eq : j' = j0.cast hG.symm := by ext; simp [j0]
    rcases hj' with hGA | hGB
    · rcases (by rw [← S2_r1.seamA m j']; exact ⟨hGA, hS1m⟩ : _ ∈ Set.range ((S1.T m).stage.toThickened.basisA j').map) with ⟨p, hp⟩
      rw [hj'_eq, hA_eq j0 p] at hp
      exact s32c_baseOpen_disj_torus Qv hLift S1 m hu hret v j0 ⟨torusBasisAMap p, (s32c_torusBasisAMap_props p).1, hp⟩
    · rcases (by rw [← S2_r1.seamB m j']; exact ⟨hGB, hS1m⟩ : _ ∈ Set.range ((S1.T m).stage.toThickened.basisB j').map) with ⟨p, hp⟩
      rw [hj'_eq, hB_eq j0 p] at hp
      exact s32c_baseOpen_disj_torus Qv hLift S1 m hu hret v j0 ⟨torusBasisBMap p, (s32c_torusBasisBMap_props p).1, hp⟩
  · rcases hj' with hGA | hGB
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inl j')) hGA hS1m
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inr j')) hGB hS1m

/-- Helper: every positive-quadrant torus point (`θ 0 ≥ 0 ∧ φ 0 ≥ 0`) avoids ALL Stage-2 bodies! -/
lemma s32c_posQuad_disj_stage2_bodies
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ φ : BoundaryS1} (hq : (θ, φ) ∈ torusPunctured2D)
    (hθ0 : 0 ≤ θ.1 0) (hφ0 : 0 ≤ φ.1 0) (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
  have hS1_mem : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; right
    exact Set.mem_iUnion.mpr ⟨j, _, ⟨((θ, φ), v), ⟨hq, Set.mem_univ _⟩, rfl⟩, rfl⟩
  by_cases hml : m = l
  · subst hml
    obtain ⟨hG, -, hA_eq, hB_eq⟩ := S1.stage1_basis_props m
    let j0 : Fin (S1.C m).g := j'.cast hG
    have hj'_eq : j' = j0.cast hG.symm := by ext; simp [j0]
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hU := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv1); linarith)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv1); linarith)
    rcases hj' with hGA | hGB
    · rcases (by rw [← S2_r1.seamA m j']; exact ⟨hGA, hS1_mem⟩ : _ ∈ Set.range ((S1.T m).stage.toThickened.basisA j').map) with ⟨p, hp⟩
      rw [hj'_eq, hA_eq j0 p] at hp
      have hpA := s32c_torusBasisAMap_props p
      by_cases hjj : j0 = j
      · subst hjj
        have hz_eq := (S1.t m).htor_inj j0 hpA.1 ⟨((θ, φ), v), ⟨hq, Set.mem_univ _⟩, rfl⟩ hp
        have h0 := congrArg (fun z => (r2bTorusUnpackPhi z) 0) hz_eq
        rw [hU.2.2.2] at h0; linarith [hpA.2]
      · exact Set.disjoint_left.mp ((S1.t m).htor_pw hjj) ⟨_, hpA.1, rfl⟩
          ⟨_, ⟨((θ, φ), v), ⟨hq, Set.mem_univ _⟩, rfl⟩, hp.symm⟩
    · rcases (by rw [← S2_r1.seamB m j']; exact ⟨hGB, hS1_mem⟩ : _ ∈ Set.range ((S1.T m).stage.toThickened.basisB j').map) with ⟨p, hp⟩
      rw [hj'_eq, hB_eq j0 p] at hp
      have hpB := s32c_torusBasisBMap_props p
      by_cases hjj : j0 = j
      · subst hjj
        have hz_eq := (S1.t m).htor_inj j0 hpB.1 ⟨((θ, φ), v), ⟨hq, Set.mem_univ _⟩, rfl⟩ hp
        have h0 := congrArg (fun z => (r2bTorusUnpackTheta z) 0) hz_eq
        rw [hU.2.2.1] at h0; linarith [hpB.2]
      · exact Set.disjoint_left.mp ((S1.t m).htor_pw hjj) ⟨_, hpB.1, rfl⟩
          ⟨_, ⟨((θ, φ), v), ⟨hq, Set.mem_univ _⟩, rfl⟩, hp.symm⟩
  · rcases hj' with hGA | hGB
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inl j')) hGA hS1_mem
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 m l hml (Sum.inr j')) hGB hS1_mem

/-- Helper: `‖(r2bUnitCircle t : Euc 2) - torusBaseE0‖^2 = 2 - 2 * Real.cos t`. -/
lemma s32c_r2bUnitCircle_dist_sq_base (t : ℝ) :
    ‖(r2bUnitCircle t : Euc 2) - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [r2bUnitCircle, rotAngle2D, torusBaseE0, PiLp.sub_apply, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero,
    Real.norm_eq_abs, sq_abs]
  nlinarith [Real.cos_sq_add_sin_sq t]

/-- **Positive-Quadrant Stage-1 Ortho Meridian Cap for `basisA` (`s32c_stage1_ortho_meridian_cap_A_uncond`)**. -/
theorem s32c_stage1_ortho_meridian_cap_A_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hS2_cl : IsClosed (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier))
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_μ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_μ (boundaryS1ToD2 z) =
            (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 torusBaseE0 ((1 + ε) • z.1))) ∧
          Disjoint (Set.range D_μ)
            (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
              ⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) ∧
          Set.range D_μ ⊆ U_shell := by
  let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
    (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier
  let α_seam : ℝ := Real.arccos (31 / 32)
  have hα_pos : 0 < α_seam := Real.arccos_pos.mpr (by norm_num)
  have hα_lt : α_seam < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  let e0S1 : BoundaryS1 := ⟨torusBaseE0, by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖(torusBaseE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]⟩
  let ang : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * α_seam
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (r2bUnitCircle (ang s), e0S1),
     (r2bUnitCircle_continuous.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
       (continuous_subtype_val.mul continuous_const))).prodMk continuous_const⟩
  have hγ_cos : ∀ s : unitInterval, 0 ≤ Real.cos (ang s) ∧ Real.cos (ang s) ≤ 31 / 32 := fun s => by
    have hlo : α_seam ≤ ang s := by dsimp only [ang]; nlinarith [s.2.1, s.2.2]
    have hhi : ang s ≤ Real.pi / 2 := by dsimp only [ang]; nlinarith [s.2.1, s.2.2]
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩, ?_⟩
    have hdec := Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hdec
  have hγ_Q : ∀ s : unitInterval,
      ‖(γ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ s).2.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (ang s) := fun s => by
    have h1 : ‖(γ s).1.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (ang s) := s32c_r2bUnitCircle_dist_sq_base (ang s)
    have h2 : ‖(γ s).2.1 - torusBaseE0‖ ^ 2 = 0 := by simp [γ, e0S1]
    linarith
  have hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D := fun s => by
    show (1 / 16 : ℝ) ≤ _; rw [hγ_Q s]; linarith [(hγ_cos s).2]
  have hγ1 : γ 1 ∈ torusPuncturedBdry := by
    show ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [hγ_Q 1]; simp only [ang, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hγ0_eq : (γ 0).1 = s32cOrthoS1 ∧ (γ 0).2 = e0S1 := by
    constructor
    · apply Subtype.ext; ext i; fin_cases i <;>
        simp [γ, ang, r2bUnitCircle, rotAngle2D, torusBaseE0, s32cOrthoS1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · rfl
  have hSph_avoid_s2 : Disjoint (Set.range (S'.sphere l).core) (K_ext ∪ K_s2) :=
    Disjoint.union_right hSph_avoid (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j' => S'.hDisj_s2Body l m j')
  have hBase_mem : ∀ u : Euc 2, ‖u‖ < 1 → (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
    intro u hu hret v; rw [S1.stage1_thickening_eq l]; left
    exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
  have hγ_S1 : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
    intro s v; rw [S1.stage1_thickening_eq l]; right
    exact Set.mem_iUnion.mpr ⟨j, _, ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩, rfl⟩
  obtain ⟨ε₀, hε₀0, hD⟩ :=
    s32c_stage1_torus_meridian_cap_path_uncond Qv hLift S1 S2_r1 S' l j γ hγ_mem hγ1
      (hK_cl.union hS2_cl) hU_open hSph_avoid_s2 hSph_shell
      (fun u hu hr v hmem => hmem.elim (Set.disjoint_left.mp hS1_avoid (hBase_mem u hu hr v))
        (s32c_baseOpen_disj_stage2_bodies Qv hLift S1 S2_r1 l hu hr v))
      (fun u hu hr v => hS1_shell (hBase_mem u hu hr v))
      (fun s v hmem => hmem.elim (Set.disjoint_left.mp hS1_avoid (hγ_S1 s v))
        (s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j (hγ_mem s)
          (by change 0 ≤ Real.cos (ang s) * 1 - Real.sin (ang s) * 0; linarith [(hγ_cos s).1])
          (by change (0 : ℝ) ≤ 1; norm_num) v))
      (fun s v => hS1_shell (hγ_S1 s v))
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D_μ, hbdry, havoid, hsh⟩ := hD ε hε0 hεle
  refine ⟨D_μ, fun z => by rw [hbdry z, hγ0_eq.1, hγ0_eq.2], ?_, hsh⟩
  rw [Set.disjoint_left]; intro y hy hU
  exact Set.disjoint_left.mp havoid hy (by
    rcases hU with (hK | hS1) | hS2
    · exact Or.inl (Or.inl hK)
    · exact Or.inr hS1
    · exact Or.inl (Or.inr hS2))

/-- **Positive-Quadrant Stage-1 Ortho Meridian Cap for `basisB` (`s32c_stage1_ortho_meridian_cap_B_uncond`)**. -/
theorem s32c_stage1_ortho_meridian_cap_B_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hS2_cl : IsClosed (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier))
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_μ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_μ (boundaryS1ToD2 z) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • (-(z.1))))) ∧
          Disjoint (Set.range D_μ)
            (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
              ⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) ∧
          Set.range D_μ ⊆ U_shell := by
  let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
    (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier
  let α_seam : ℝ := Real.arccos (31 / 32)
  have hα_pos : 0 < α_seam := Real.arccos_pos.mpr (by norm_num)
  have hα_lt : α_seam < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  let e0S1 : BoundaryS1 := ⟨torusBaseE0, by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖(torusBaseE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]⟩
  let ang : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * α_seam
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (e0S1, r2bUnitCircle (ang s)),
     continuous_const.prodMk (r2bUnitCircle_continuous.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
       (continuous_subtype_val.mul continuous_const)))⟩
  have hγ_cos : ∀ s : unitInterval, 0 ≤ Real.cos (ang s) ∧ Real.cos (ang s) ≤ 31 / 32 := fun s => by
    have hlo : α_seam ≤ ang s := by dsimp only [ang]; nlinarith [s.2.1, s.2.2]
    have hhi : ang s ≤ Real.pi / 2 := by dsimp only [ang]; nlinarith [s.2.1, s.2.2]
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩, ?_⟩
    have hdec := Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hdec
  have hγ_Q : ∀ s : unitInterval,
      ‖(γ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ s).2.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (ang s) := fun s => by
    have h1 : ‖(γ s).1.1 - torusBaseE0‖ ^ 2 = 0 := by simp [γ, e0S1]
    have h2 : ‖(γ s).2.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (ang s) := s32c_r2bUnitCircle_dist_sq_base (ang s)
    linarith
  have hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D := fun s => by
    show (1 / 16 : ℝ) ≤ _; rw [hγ_Q s]; linarith [(hγ_cos s).2]
  have hγ1 : γ 1 ∈ torusPuncturedBdry := by
    show ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [hγ_Q 1]; simp only [ang, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hγ0_eq : (γ 0).1 = e0S1 ∧ (γ 0).2 = s32cOrthoS1 := by
    constructor
    · rfl
    · apply Subtype.ext; ext i; fin_cases i <;>
        simp [γ, ang, r2bUnitCircle, rotAngle2D, torusBaseE0, s32cOrthoS1, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hSph_avoid_s2 : Disjoint (Set.range (S'.sphere l).core) (K_ext ∪ K_s2) :=
    Disjoint.union_right hSph_avoid (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j' => S'.hDisj_s2Body l m j')
  have hBase_mem : ∀ u : Euc 2, ‖u‖ < 1 → (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
    intro u hu hret v; rw [S1.stage1_thickening_eq l]; left
    exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
  have hγ_S1 : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
    intro s v; rw [S1.stage1_thickening_eq l]; right
    exact Set.mem_iUnion.mpr ⟨j, _, ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩, rfl⟩
  obtain ⟨ε₀, hε₀0, hD⟩ :=
    s32c_stage1_torus_meridian_cap_path_uncond Qv hLift S1 S2_r1 S' l j γ hγ_mem hγ1
      (hK_cl.union hS2_cl) hU_open hSph_avoid_s2 hSph_shell
      (fun u hu hr v hmem => hmem.elim (Set.disjoint_left.mp hS1_avoid (hBase_mem u hu hr v))
        (s32c_baseOpen_disj_stage2_bodies Qv hLift S1 S2_r1 l hu hr v))
      (fun u hu hr v => hS1_shell (hBase_mem u hu hr v))
      (fun s v hmem => hmem.elim (Set.disjoint_left.mp hS1_avoid (hγ_S1 s v))
        (s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j (hγ_mem s)
          (by change (0 : ℝ) ≤ 1; norm_num)
          (by change 0 ≤ Real.cos (ang s) * 1 - Real.sin (ang s) * 0; linarith [(hγ_cos s).1]) v))
      (fun s v => hS1_shell (hγ_S1 s v))
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D_raw, hbdry, havoid, hsh⟩ := hD ε hε0 hεle
  let negD2 : C(ClosedD2, ClosedD2) :=
    ⟨fun w => ⟨-w.1, by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp w.2⟩,
     continuous_subtype_val.neg.subtype_mk
       (fun w => by change -w.1 ∈ ClosedD2; rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp w.2)⟩
  let D_μ : C(ClosedD2, M) := D_raw.comp negD2
  have hDμ_sub : Set.range D_μ ⊆ Set.range D_raw := by rintro _ ⟨w, rfl⟩; exact ⟨negD2 w, rfl⟩
  refine ⟨D_μ, fun z => ?_, ?_, hDμ_sub.trans hsh⟩
  · let nz : BoundaryS1 := ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_one_of_boundaryS1 z⟩
    have hneg_bdry : negD2 (boundaryS1ToD2 z) = boundaryS1ToD2 nz := Subtype.ext rfl
    change D_raw (negD2 (boundaryS1ToD2 z)) = _
    rw [hneg_bdry, hbdry nz, hγ0_eq.1, hγ0_eq.2]
  · rw [Set.disjoint_left]; intro y hy hU
    exact Set.disjoint_left.mp havoid (hDμ_sub hy) (by
      rcases hU with (hK | hS1) | hS2
      · exact Or.inl (Or.inl hK)
      · exact Or.inr hS1
      · exact Or.inl (Or.inr hS2))

end Stage1UncondMeridianCaps

#print axioms s32c_stage1_hit_meridian_cap_uncond
#print axioms s32c_stage1_retainedBase_meridian_cap_uncond
#print axioms s32c_stage1_retainedBase_meridian_cap_at_radius
#print axioms s32c_stage1_torus_meridian_cap_path_uncond
#print axioms s32c_stage1_torus_meridian_cap_uncond
#print axioms s32c_stage1_torus_meridian_cap_at_radius
#print axioms s32c_stage1_ortho_meridian_cap_A_uncond
#print axioms s32c_stage1_ortho_meridian_cap_B_uncond

end Poincare4DModern.Core
