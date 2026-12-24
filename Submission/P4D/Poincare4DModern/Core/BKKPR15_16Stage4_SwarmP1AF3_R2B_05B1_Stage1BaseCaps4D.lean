import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module R2B_05B1: Unconditional Stage-1 Hit & Retained-Base Meridian Caps
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_05B1_Stage1BaseCaps4D`)

Eliminates ALL exit-pullback hypotheses of `S32C_03`–`S32C_05` for ANY
`S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1`, simultaneously supporting `v0AllCapBdy Qv`
clearance (`V0_02B` + `W.hRetBase_clear_capBdy`) AND full Stage-1 torus avoidance:

1. **`r2b_local_hit_transverse_reflected`**:
   Transfers `IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x (sphereLocalCoord4D q)`
   to the reflected north-pole chart `u ↦ D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)`
   at `0`.
2. **`r2b_stage1_hit_meridian_cap_trim`**:
   Unconditional Stage-1 hit-point meridian cap at `(S'.x_hit l).1` for ANY trimmed compact base
   `A_in ⊆ A_ret` (`(S'.x_hit l).1 ∈ interior A_in`) with `F '' (A_in × D²) ⊆ U_shell \ K_avoid`
   and `Set.range (S'.sphere l).core` disjoint from `K_avoid ∪ F '' ((A_ret \ A_in) × D²)`, using
   `S32C_02.s32c_radial_push_handle_chart` + `R2B_03A.r2b_gl2_circle_homotopy`.
3. **`r2b_stage1_retainedBase_meridian_cap_uncond`**:
   Unconditional meridian cap at ANY interior retained-base point `u₀` (`‖u₀‖ < 1`,
   `∀ j, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖`) avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening`
   inside `U_shell`, requiring ONLY `K_avoid` closed and disjoint from
   `S1.B.swarmRetainedBase S1.ρ l ∪ Set.range (S'.sphere l).core` (so `K_avoid` may include
   `v0AllCapBdy Qv` even when Stage-1 parallel tori meet `b_B`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section Stage1BaseCaps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Transfers `IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x (sphereLocalCoord4D q)`
to the reflected north-pole parametrization `u ↦ D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)`
at `u = 0`. -/
theorem r2b_local_hit_transverse_reflected
    {K : Set M} (D : CInfFramedSphere M K) (q : SphereS2)
    {α : Euc 2 → M} {x : Euc 2}
    (h : IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x (sphereLocalCoord4D q)) :
    IsManifoldTransverseAt 4 α
      (fun u : Euc 2 => D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)) x 0 := by
  let τ : Euc 2 → Euc 3 := fun u => sphereReflectTo q (sphereS2HemispherePlus u)
  let σ_p : Euc 2 → Euc 3 := fun v => sphereReflectTo q (sphereLocalParam4D q v)
  have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D q) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hσp_cd : ContDiff ℝ ∞ σ_p := (contDiff_sphereReflectTo q).comp hpar_cd
  have hσp_at : σ_p (sphereLocalCoord4D q) = northPoleS2.1 := by
    dsimp only [σ_p]
    rw [sphereLocalParam4D_sphereLocalCoord4D q]
    have h1 := congrArg (sphereReflectTo q) (sphereReflectTo_northPole q)
    rw [sphereReflectTo_involutive] at h1
    exact h1.symm
  have hσp_mem : ∀ v : Euc 2, σ_p v ∈ Metric.sphere (0 : Euc 3) 1 := fun v => by
    refine sphereReflectTo_mem_sphere q ?_
    unfold sphereLocalParam4D; split_ifs
    · exact sphereS2HemispherePlus_mem_sphere v
    · exact sphereS2HemisphereMinus_mem_sphere _
  let uPlusVec : Euc 3 → Euc 2 := fun w => WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
  let φ : Euc 2 → Euc 2 := fun v => uPlusVec (σ_p v)
  have hφ_at : φ (sphereLocalCoord4D q) = 0 := by
    dsimp only [φ, uPlusVec]; rw [hσp_at]
    ext i; fin_cases i <;> simp [northPoleS2]
  have hU_open : IsOpen {v : Euc 2 | -(1 : ℝ) < (σ_p v) 2} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hσp_cd.continuous)
  have hU_mem : sphereLocalCoord4D q ∈ {v : Euc 2 | -(1 : ℝ) < (σ_p v) 2} := by
    change -(1 : ℝ) < (σ_p (sphereLocalCoord4D q)) 2
    rw [hσp_at]; simp [northPoleS2]
  have hφ_cd : ContDiffAt ℝ ∞ φ (sphereLocalCoord4D q) := by
    have hden_ne : 1 + (σ_p (sphereLocalCoord4D q)) 2 ≠ 0 := by rw [hσp_at]; simp [northPoleS2]
    have hc0 : ContDiffAt ℝ ∞ (fun v => (σ_p v) 0) (sphereLocalCoord4D q) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hσp_cd).contDiffAt
    have hc1 : ContDiffAt ℝ ∞ (fun v => (σ_p v) 1) (sphereLocalCoord4D q) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hσp_cd).contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (fun v => 1 + (σ_p v) 2) (sphereLocalCoord4D q) :=
      contDiffAt_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hσp_cd).contDiffAt)
    have hpi : ContDiffAt ℝ ∞ (fun v => fun i : Fin 2 =>
        (![((σ_p v) 0) / (1 + (σ_p v) 2), ((σ_p v) 1) / (1 + (σ_p v) 2)] : Fin 2 → ℝ) i)
        (sphereLocalCoord4D q) := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hc0.div hc2 hden_ne
      · exact hc1.div hc2 hden_ne
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ hpi
  have hpar_eq : sphereLocalCoreMap4D D q =ᶠ[𝓝 (sphereLocalCoord4D q)]
      (fun u : Euc 2 => D.extMap (τ u, 0)) ∘ φ := by
    filter_upwards [hU_open.mem_nhds hU_mem] with v hv
    change D.extMap (sphereLocalParam4D q v, 0) =
      D.extMap (sphereReflectTo q (sphereS2HemispherePlus (uPlusVec (σ_p v))), 0)
    have hhp : sphereS2HemispherePlus (uPlusVec (σ_p v)) = σ_p v :=
      sphereS2HemispherePlus_uPlus (y := ⟨σ_p v, hσp_mem v⟩) hv
    rw [hhp]; dsimp only [σ_p]; rw [sphereReflectTo_involutive]
  intro heq
  have hτ0 : τ 0 = q.1 := by
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    exact (congrArg (sphereReflectTo q) h0).trans (sphereReflectTo_northPole q)
  have heq_loc : α x = sphereLocalCoreMap4D D q (sphereLocalCoord4D q) := by
    change α x = D.extMap (sphereLocalParam4D q (sphereLocalCoord4D q), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D q, ← hτ0]
    exact heq
  have hspan := h heq_loc
  let e := chartAt Euc4 (α x)
  change LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D q) (sphereLocalCoord4D q)).toLinearMap = ⊤ at hspan
  have hβ_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => D.extMap (τ u, 0)) :=
    D.contMDiff_extMap.comp (((contDiff_sphereReflectTo q).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hβ_diff : DifferentiableAt ℝ (e ∘ fun u : Euc 2 => D.extMap (τ u, 0)) (φ (sphereLocalCoord4D q)) := by
    rw [hφ_at]
    have hm : D.extMap (τ 0, 0) ∈ e.source := by
      have h0 : (fun u : Euc 2 => D.extMap (τ u, 0)) 0 = α x := heq.symm
      change (fun u : Euc 2 => D.extMap (τ u, 0)) 0 ∈ e.source
      rw [h0]; exact mem_chart_source Euc4 (α x)
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (e ∘ fun u : Euc 2 => D.extMap (τ u, 0)) 0 :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hm)).comp (0 : Euc 2) (hβ_cd (0 : Euc 2))
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hderiv : fderiv ℝ (e ∘ sphereLocalCoreMap4D D q) (sphereLocalCoord4D q) =
      (fderiv ℝ (e ∘ fun u : Euc 2 => D.extMap (τ u, 0)) (φ (sphereLocalCoord4D q))).comp
        (fderiv ℝ φ (sphereLocalCoord4D q)) := by
    rw [(hpar_eq.fun_comp e).fderiv_eq]
    exact fderiv_comp (sphereLocalCoord4D q) hβ_diff (hφ_cd.differentiableAt (by simp))
  rw [hderiv, hφ_at] at hspan
  change LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => D.extMap (τ u, 0)) 0).toLinearMap = ⊤
  apply top_unique
  rw [← hspan]
  apply sup_le_sup le_rfl
  rintro z ⟨v, rfl⟩
  exact ⟨(fderiv ℝ φ (sphereLocalCoord4D q)) v, rfl⟩

/-- Helper: `‖euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u₂, v₂)‖ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖`. -/
private lemma r2b_05b1_euc2Prod_dist_le (u₁ v₁ u₂ v₂ : Euc 2) :
    dist (euc2ProdToEuc4 (u₁, v₁)) (euc2ProdToEuc4 (u₂, v₂)) ≤ dist u₁ u₂ + dist v₁ v₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u₂, v₂) = euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂)), norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)]

/-- Helper: Euclidean-product compactness thickening containment. -/
private lemma r2b_05b1_exists_prod_thick_in_open
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) {U : Set Euc4} (hU_open : IsOpen U)
    (hsub : euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      euc2ProdToEuc4 '' (Metric.cthickening δ A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U := by
  by_cases hAne : A.Nonempty
  · have hK_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r₀, hr₀0, hr₀_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hsub
    refine ⟨r₀ / 4, r₀ / 8, by positivity, by positivity, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨u₀, hu₀, hdu⟩ := hA_cpt.exists_infDist_eq_dist hAne u
    have hdu_le : dist u u₀ ≤ r₀ / 4 := by
      rw [← hdu]
      change (Metric.infEDist u A).toReal ≤ r₀ / 4
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hu)
    have hv_le : ‖v‖ ≤ 1 + 2 * (r₀ / 8) := mem_closedBall_zero_iff.mp hv
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_mem : v₀ ∈ Metric.closedBall (0 : Euc 2) 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact mem_closedBall_zero_iff.mpr h1
      · push Not at h1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith)]
    have hdv_le : dist v v₀ ≤ 2 * (r₀ / 8) := by
      dsimp only [v₀]; split_ifs with h1
      · rw [dist_self]; positivity
      · push Not at h1
        have hv_pos : 0 < ‖v‖ := by linarith
        have hdiff : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg, inv_le_one₀ hv_pos]; exact h1.le), sub_mul, one_mul,
          inv_mul_cancel₀ hv_pos.ne']
        linarith
    refine hr₀_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, v₀), ⟨(u₀, v₀), ⟨hu₀, hv₀_mem⟩, rfl⟩, ?_⟩)
    exact (r2b_05b1_euc2Prod_dist_le u v u₀ v₀).trans_lt (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    simp [Metric.cthickening_empty]

end Stage1BaseCaps

section UncondStage1BaseCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- **Unconditional Stage-1 Hit-Point Meridian Cap on Any Trimmed Base `A_in` (`r2b_stage1_hit_meridian_cap_trim`)**:
Zero `hExit_pull` assumption! Given ANY trimmed compact base `A_in ⊆ A_ret` containing
`(S'.x_hit l).1` in its interior, with `F '' (A_in × D²) ⊆ U_shell \ K_avoid` and
`Set.range (S'.sphere l).core` avoiding `K_avoid ∪ F '' ((A_ret \ A_in) × D²)`, constructs
for ALL sufficiently small `0 < ε ≤ ε₀` a continuous meridian cap `D_hit : C(ClosedD2, M)`
around `S'.x_hit l` inside `U_shell \ (K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l)`! -/
theorem r2b_stage1_hit_meridian_cap_trim
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    {A_in : Set (Euc 2)} (hAin_cpt : IsCompact A_in)
    (hAin_sub : A_in ⊆ {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖})
    (hx_int_Ain : (S'.x_hit l).1 ∈ interior A_in)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hAin_avoid : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1))) K_avoid)
    (hAin_shell : (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆ U_shell)
    (hSph_miss_rim : Disjoint (Set.range (S'.sphere l).core)
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} \ A_in) ×ˢ
          Metric.closedBall (0 : Euc 2) 1)))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_hit : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_hit) (K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
          Set.range D_hit ⊆ U_shell := by
  classical
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_ret]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huj⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), huj, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hRet_eq : S1.B.swarmRetainedBase S1.ρ l = F '' K_ret := by rw [hKret_eq]; rfl
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  let V_big : Set Euc4 := Metric.thickening r_inj K_ret
  have hVbig_open : IsOpen V_big := Metric.isOpen_thickening
  -- Open neighborhood `U_good` of `A_in × D²` inside `V_big` mapping into `U_shell \ K_avoid`:
  let U_good : Set Euc4 := V_big ∩ F ⁻¹' (U_shell ∩ K_avoidᶜ)
  have hUgood_open : IsOpen U_good :=
    (hOK.2.1.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hVbig_open (hU_open.inter hK_cl.isOpen_compl)
  have hAin_sub_Ugood : euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_good := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, v), ⟨hAin_sub hu, hv⟩, rfl⟩, ?_, ?_⟩
    · exact hAin_shell ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩
    · exact Set.disjoint_left.mp hAin_avoid ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩
  obtain ⟨δ_big, ε_1, hδbig0, hε10, hSupp_sub_Ugood⟩ :=
    r2b_05b1_exists_prod_thick_in_open hAin_cpt hUgood_open hAin_sub_Ugood
  let K_big : Set (Euc 2) := Metric.cthickening δ_big A_in
  have hKbig_cpt : IsCompact K_big := by
    refine (isCompact_closedBall (0 : Euc 2) (1 + δ_big)).of_isClosed_subset Metric.isClosed_cthickening ?_
    intro u hu
    obtain ⟨u₀, hu₀, hdu⟩ := hAin_cpt.exists_infDist_eq_dist ⟨(S'.x_hit l).1, interior_subset hx_int_Ain⟩ u
    have hdu_le : dist u u₀ ≤ δ_big := by
      rw [← hdu]
      change (Metric.infEDist u A_in).toReal ≤ δ_big
      exact ENNReal.toReal_le_of_le_ofReal hδbig0.le (Metric.mem_cthickening_iff.mp hu)
    rw [mem_closedBall_zero_iff]
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ δ_big + 1 := add_le_add (by simpa [dist_eq_norm] using hdu_le) (hAin_sub hu₀).1
      _ = 1 + δ_big := add_comm _ _
  have hAin_sub_int_Kbig : A_in ⊆ interior K_big :=
    (Metric.self_subset_thickening hδbig0 A_in).trans
      (interior_maximal (Metric.thickening_subset_cthickening δ_big A_in) Metric.isOpen_thickening)
  -- Local chart pullback `ψ = (a, b)` of the reflected north-pole chart of `S'.sphere l` at `0`:
  let x₀ : Euc 2 := (S'.x_hit l).1
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  have hx₀_ret : x₀ ∈ A_ret := ⟨mem_closedBall_zero_iff.mp (S'.x_hit l).2, fun j => (S'.hx_retained l j).le⟩
  have hz₀_Kret : z₀ ∈ K_ret := ⟨(x₀, 0), ⟨hx₀_ret, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hz₀_UF : z₀ ∈ UF := hKret_sub hz₀_Kret
  have hFz₀_eq : F z₀ = (S'.sphere l).core (S'.u_hit l) := by
    have h1 := s32c_baseF_zero_eq_whitney_core Qv hLift S1 l (S'.x_hit l)
    exact h1.trans (S'.hHit_eq l).symm
  let β : Euc 2 → M := fun w =>
    (S'.sphere l).extMap (sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus w), 0)
  have hβ_core : ∀ w : Euc 2, β w = (S'.sphere l).core
      ⟨sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus w),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere w)⟩ := fun w => by
    have := (S'.sphere l).extMap_eq
      ⟨sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus w),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere w)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
    exact this
  have hβ_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β :=
    (S'.sphere l).contMDiff_extMap.comp
      (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hβ0 : β 0 = F z₀ := by
    rw [hβ_core 0, hFz₀_eq]; congr 1; apply Subtype.ext
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    exact (congrArg (sphereReflectTo (S'.u_hit l)) h0).trans (sphereReflectTo_northPole _)
  -- Transversality of `u ↦ F (u, 0)` and `β` at `(x₀, 0)`:
  have hhit_local : discCoreMap4D (Qv.Q.S.whitney l) x₀ =
      sphereLocalCoreMap4D (S'.sphere l) (S'.u_hit l) (sphereLocalCoord4D (S'.u_hit l)) := by
    rw [discCoreMap4D_eq_core _ (S'.x_hit l), ← S'.hHit_eq l]
    change (S'.sphere l).core (S'.u_hit l) =
      (S'.sphere l).extMap (sphereLocalParam4D (S'.u_hit l) (sphereLocalCoord4D (S'.u_hit l)), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D (S'.u_hit l)]
    exact ((S'.sphere l).extMap_eq (S'.u_hit l) ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hTr_ref : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l)) β x₀ 0 :=
    r2b_local_hit_transverse_reflected (S'.sphere l) (S'.u_hit l)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hhit_local).mp (S'.hHit_transv l))
  let e := chartAt Euc4 (F z₀)
  have hFz₀_src : F z₀ ∈ e.source := mem_chart_source Euc4 (F z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
  have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz₀_src)).comp z₀ (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hz₀_UF)))
  let LF : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap (hOK.2.2.1 z₀ hz₀_UF)).toContinuousLinearEquiv
  have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z₀ := by ext v; rfl
    rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
  have hβ_e_cd : ContDiffAt ℝ ∞ (e ∘ β) 0 := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hβ0.symm ▸ hFz₀_src))).comp 0 hβ_cd.contMDiffAt)
  let ψ : Euc 2 → Euc4 := fun w => ph.symm (e (β w))
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 := by
    have hinv : ContDiffAt ℝ ∞ ph.symm (e (β 0)) := by
      rw [hβ0]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp)
    exact hinv.comp 0 hβ_e_cd
  have hψ0 : ψ 0 = z₀ := by dsimp only [ψ]; rw [hβ0]; exact ph.left_inv hz₀_ph
  let a : Euc 2 → Euc 2 := fun w => euc4FstCLM (ψ w)
  let b : Euc 2 → Euc 2 := fun w => euc4SndCLM (ψ w)
  have ha_cd : ContDiffAt ℝ ∞ a 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have ha0 : a 0 = x₀ := by
    dsimp only [a]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (x₀, 0))).1 = x₀
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hb0 : b 0 = 0 := by
    dsimp only [b]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (x₀, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Derive bijectivity of `L := fderiv ℝ b 0` from `hTr_ref`:
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  have hL_bij : Function.Bijective L := by
    have hα_eq : discCoreMap4D (Qv.Q.S.whitney l) =ᶠ[𝓝 x₀] fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (S'.hx_open l)] with u hu
      have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
      rw [discCoreMap4D_eq_core _ ⟨u, hu_cl⟩]
      exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, hu_cl⟩).symm
    have hα0 : discCoreMap4D (Qv.Q.S.whitney l) x₀ = β 0 :=
      (discCoreMap4D_eq_core _ (S'.x_hit l)).trans ((S'.hHit_eq l).symm.trans (hFz₀_eq.symm.trans hβ0.symm))
    have hspan := hTr_ref hα0
    have he_eq : chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) x₀) = e := by rw [hα0, hβ0]
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) x₀) ∘
        discCoreMap4D (Qv.Q.S.whitney l)) x₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) x₀) ∘ β) 0).toLinearMap = ⊤ at hspan
    rw [he_eq] at hspan
    have hfd_α : fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀ =
        (LF : Euc4 →L[ℝ] Euc4).comp (euc2ProdToEuc4CLM.comp
          ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      rw [(hα_eq.fun_comp e).fderiv_eq]
      have h_emb : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const 0 x₀))
      exact (hLF_st.hasFDerivAt.comp x₀ h_emb).fderiv
    have hfd_β : fderiv ℝ (e ∘ β) 0 = (LF : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ ψ 0) := by
      have hev : (e ∘ β) =ᶠ[𝓝 (0 : Euc 2)] (e ∘ F) ∘ ψ := by
        filter_upwards [hβ_e_cd.continuousAt (ph.open_target.mem_nhds
          (show (e ∘ β) 0 ∈ ph.target by dsimp only [Function.comp_apply]; rw [hβ0]; exact ph.map_source hz₀_ph))] with w hw
        exact (ph.right_inv hw).symm
      rw [hev.fderiv_eq]
      have hLF_at : HasFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) (ψ 0) := by
        rw [hψ0]; exact hLF_st.hasFDerivAt
      exact (hLF_at.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hsurj : Function.Surjective L := by
      intro y
      have hmem : LF (euc2ProdToEuc4 (0, y)) ∈
          LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap := by rw [hspan]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, hadd⟩
      refine ⟨w, ?_⟩
      rw [hfd_α, hfd_β] at hadd
      have h1 : LF (euc2ProdToEuc4 (u, 0) + fderiv ℝ ψ 0 w) = LF (euc2ProdToEuc4 (0, y)) := by
        rw [map_add]; exact hadd
      have h2 := LF.injective h1
      have h3 := congrArg euc4SndCLM h2
      have hfd_b : L w = euc4SndCLM (fderiv ℝ ψ 0 w) := by
        change (fderiv ℝ (⇑euc4SndCLM ∘ ψ) 0) w = euc4SndCLM ((fderiv ℝ ψ 0) w)
        rw [(euc4SndCLM.hasFDerivAt.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
        rfl
      rw [hfd_b]
      simpa [map_add, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h3
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Choose `δ_x > 0` with `ball x₀ δ_x ⊆ interior A_in` and `r_exit > 0` for clean local pullback!
  obtain ⟨δ_x, hδx0, hδx_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx_int_Ain
  let L_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hcL : ∃ c_L : ℝ, 0 < c_L ∧ ∀ z : BoundaryS1, c_L ≤ ‖L z.1‖ := by
    let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
    refine ⟨c_L, by positivity, fun z => ?_⟩
    have h1 : 1 = ‖L_inv.symm (L z.1)‖ := by
      have h0 : L_inv.symm (L z.1) = z.1 := by
        change L_inv.symm (L_inv z.1) = z.1
        exact L_inv.symm_apply_apply z.1
      rw [h0, norm_eq_one_of_boundaryS1 z]
    have h2 : ‖L_inv.symm (L z.1)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L z.1‖ := by
      have hle : ‖L_inv.symm (L z.1)‖ ≤ ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L z.1‖ :=
        (L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L z.1)
      nlinarith [norm_nonneg (L z.1)]
    rw [← h1] at h2; dsimp only [c_L]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  obtain ⟨c_L, hcL0, hcL_ge⟩ := hcL
  have hb_o := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO)
      (show 0 < c_L / 2 by positivity))
  obtain ⟨r_o, hro0, hro⟩ := hb_o
  have hβ_pull_ev : ∀ᶠ w in 𝓝 (0 : Euc 2),
      a w ∈ Metric.ball x₀ δ_x ∧ ‖b w‖ ≤ 1 / 2 ∧
      β w ∈ e.source ∧ e (β w) ∈ ph.target ∧
      β w = F (euc2ProdToEuc4 (a w, b w)) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc 2), a w ∈ Metric.ball x₀ δ_x :=
      ha_cd.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [ha0]; exact Metric.mem_ball_self hδx0))
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc 2), ‖b w‖ < 1 / 2 :=
      (hb_cd.continuousAt.norm) (isOpen_lt continuous_id continuous_const |>.mem_nhds
        (by dsimp only [Set.mem_ofPred_eq, id_eq]; rw [hb0, norm_zero]; norm_num))
    have h3 : ∀ᶠ w in 𝓝 (0 : Euc 2), e (β w) ∈ ph.target ∧ ψ w ∈ ph.source ∧ ψ w ∈ UF ∧ F (ψ w) ∈ e.source := by
      have h3a : ∀ᶠ w in 𝓝 (0 : Euc 2), e (β w) ∈ ph.target :=
        hβ_e_cd.continuousAt (ph.open_target.mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hβ0]; exact ph.map_source hz₀_ph))
      have h3b : ∀ᶠ w in 𝓝 (0 : Euc 2), ψ w ∈ ph.source :=
        hψ_cd.continuousAt (ph.open_source.mem_nhds (by rw [hψ0]; exact hz₀_ph))
      have h3c : ∀ᶠ w in 𝓝 (0 : Euc 2), ψ w ∈ UF :=
        hψ_cd.continuousAt (hOK.1.mem_nhds (by rw [hψ0]; exact hz₀_UF))
      have h3d : ∀ᶠ w in 𝓝 (0 : Euc 2), F (ψ w) ∈ e.source := by
        have hF_c : ContinuousAt F (ψ 0) := by
          rw [hψ0]; exact hOK.2.1.continuousOn.continuousAt (hOK.1.mem_nhds hz₀_UF)
        exact (hF_c.comp hψ_cd.continuousAt) (e.open_source.mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hψ0]; exact hFz₀_src))
      exact h3a.and (h3b.and (h3c.and h3d))
    have h4 : ∀ᶠ w in 𝓝 (0 : Euc 2), β w ∈ e.source :=
      hβ_cd.continuous.continuousAt (e.open_source.mem_nhds (by rw [hβ0]; exact hFz₀_src))
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 ⟨hw3a, _, _, hw3d⟩ hw4
    have hψ_split : euc2ProdToEuc4 (a w, b w) = ψ w := by
      ext i; fin_cases i <;> simp [a, b, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
    refine ⟨hw1, hw2.le, hw4, hw3a, ?_⟩
    rw [hψ_split]
    exact e.injOn hw4 hw3d (ph.right_inv hw3a).symm
  obtain ⟨r_p, hrp0, hrp⟩ := Metric.eventually_nhds_iff.mp hβ_pull_ev
  let r_exit : ℝ := min (r_o / 2) (r_p / 2)
  have hrexit0 : 0 < r_exit := lt_min (half_pos hro0) (half_pos hrp0)
  have hrexit_o : ∀ z : BoundaryS1, ‖b (r_exit • z.1) - L (r_exit • z.1)‖ ≤ (c_L / 2) * r_exit := fun z => by
    have hz_n : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have hlt : dist (r_exit • z.1) 0 < r_o := by
      rw [dist_zero_right, hz_n]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hro0)
    have h := hro hlt
    rw [hb0, sub_zero, sub_zero, hz_n] at h
    exact h
  have hrexit_p : ∀ z : BoundaryS1, a (r_exit • z.1) ∈ Metric.ball x₀ δ_x ∧
      ‖b (r_exit • z.1)‖ ≤ 1 / 2 ∧
      β (r_exit • z.1) = F (euc2ProdToEuc4 (a (r_exit • z.1), b (r_exit • z.1))) := fun z => by
    have hz_n : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have hlt : dist (r_exit • z.1) 0 < r_p := by
      rw [dist_zero_right, hz_n]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrp0)
    have h := hrp hlt
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  have hb_line_ge : ∀ (t : ℝ) (z : BoundaryS1), 0 ≤ t → t ≤ 1 →
      (c_L / 2) * r_exit ≤ ‖(1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1)‖ := fun t z ht0 ht1 => by
    have hL_ge : c_L * r_exit ≤ ‖L (r_exit • z.1)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hrexit0.le]
      nlinarith [hcL_ge z]
    have hdiff : ((1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1)) - L (r_exit • z.1) =
        (1 - t) • (b (r_exit • z.1) - L (r_exit • z.1)) := by module
    have h1 : ‖L (r_exit • z.1)‖ - ‖(1 - t) • (b (r_exit • z.1) - L (r_exit • z.1))‖ ≤
        ‖(1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1)‖ := by
      have htri := norm_sub_norm_le (L (r_exit • z.1)) (-((1 - t) • (b (r_exit • z.1) - L (r_exit • z.1))))
      rw [sub_neg_eq_add, norm_neg] at htri
      have heq : L (r_exit • z.1) + (1 - t) • (b (r_exit • z.1) - L (r_exit • z.1)) =
          (1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1) := by module
      rw [heq] at htri; exact htri
    have h2 : ‖(1 - t) • (b (r_exit • z.1) - L (r_exit • z.1))‖ ≤ (c_L / 2) * r_exit := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have := hrexit_o z
      nlinarith [norm_nonneg (b (r_exit • z.1) - L (r_exit • z.1))]
    linarith
  -- Compact punctured sphere cap `C_cap` avoids `F '' (A_ret × {0})`, hence has positive normal floor `c_min`!
  let capMap : C(ClosedD2, M) := (S'.sphere l).core.comp (puncturedSphereCap (S'.u_hit l) hrexit0)
  let C_cap : Set M := Set.range capMap
  have hCcap_cpt : IsCompact C_cap := isCompact_range capMap.continuous
  have hCcap_sub_sph : C_cap ⊆ Set.range (S'.sphere l).core := by
    rintro _ ⟨w, rfl⟩; exact ⟨puncturedSphereCap (S'.u_hit l) hrexit0 w, rfl⟩
  have hCcap_disj_core : Disjoint C_cap (F '' (euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2))))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩, hEq⟩
    have hv_eq : v = 0 := hv0
    subst hv_eq
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu.1
    have hW_eq : F (euc2ProdToEuc4 (u, 0)) = (Qv.Q.S.whitney l).core ⟨u, hu_cl⟩ :=
      s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, hu_cl⟩
    rw [hW_eq] at hEq
    exact puncturedSphereCap_avoids_pole (S'.u_hit l) hrexit0 w
      (S'.hHit_unique l _ ⟨⟨u, hu_cl⟩, hEq⟩)
  -- Find `c_min ∈ (0, 1]` such that `F (u, v) ∈ C_cap` with `u ∈ A_ret, ‖v‖ ≤ 1` forces `c_min ≤ ‖v‖`!
  have hCore_sub_Vbig : euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2))) ⊆ V_big ∩ F ⁻¹' C_capᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩
    have hv_eq : v = 0 := hv0; subst hv_eq
    exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one⟩, rfl⟩,
      fun hC => Set.disjoint_left.mp hCcap_disj_core hC ⟨_, ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, rfl⟩⟩
  have hCore_cpt : IsCompact (euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2)))) :=
    (hAret_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hOffC_open : IsOpen (V_big ∩ F ⁻¹' C_capᶜ) :=
    (hOK.2.1.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hVbig_open hCcap_cpt.isClosed.isOpen_compl
  obtain ⟨r_c, hrc0, hrc_sub⟩ := hCore_cpt.exists_thickening_subset_open hOffC_open hCore_sub_Vbig
  let c_min : ℝ := min 1 (min (r_c / 2) ((c_L / 2) * r_exit))
  have hcmin0 : 0 < c_min := lt_min zero_lt_one (lt_min (half_pos hrc0) (by positivity))
  have hcmin1 : c_min ≤ 1 := min_le_left _ _
  have hcmin_rc : c_min < r_c := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hrc0)
  have hcmin_exit : c_min ≤ (c_L / 2) * r_exit := (min_le_right _ _).trans (min_le_right _ _)
  -- Now construct `D_hit` for EVERY `0 < ε ≤ ε_1`!
  refine ⟨ε_1, hε10, fun ε hε0 hε_le => ?_⟩
  let K_supp : Set Euc4 := euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKsupp_sub_Ugood : K_supp ⊆ U_good := by
    refine Set.Subset.trans ?_ hSupp_sub_Ugood
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
  have hKsupp_sub_Vbig : K_supp ⊆ V_big := hKsupp_sub_Ugood.trans Set.inter_subset_left
  obtain ⟨Ψ, scale, hΨ_cont, hscale_cont, hΨ_out, hΨ_in, _, hΨ_all, hΨ_push⟩ :=
    s32c_radial_push_handle_chart hOK.1 hVbig_open hr_inj_sub hOK.2.1 hOK.2.2.1 hr_inj
      hAin_cpt.isClosed hKbig_cpt hAin_sub_int_Kbig hcmin0 hcmin1 hε0 hKsupp_sub_Vbig
  -- Check `Ψ '' C_cap` avoids `K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l` and lies in `U_shell`!
  have hΨ_cap_good : ∀ y ∈ C_cap, Ψ y ∉ K_avoid ∧ Ψ y ∉ S1.B.swarmRetainedBase S1.ρ l ∧ Ψ y ∈ U_shell := by
    intro y hyC
    have hy_notK : y ∉ K_avoid := Set.disjoint_left.mp hSph_avoid (hCcap_sub_sph hyC)
    have hy_U : y ∈ U_shell := hSph_shell (hCcap_sub_sph hyC)
    by_cases hyS : y ∈ F '' K_supp
    · have hΨyS : Ψ y ∈ F '' K_supp := hΨ_in y hyS
      rcases hΨyS with ⟨z', hz'S, hEq'⟩
      have hz'U := hKsupp_sub_Ugood hz'S
      refine ⟨by rw [← hEq']; exact hz'U.2.2, ?_, by rw [← hEq']; exact hz'U.2.1⟩
      -- Prove `Ψ y ∉ S1.B.swarmRetainedBase S1.ρ l`:
      intro hRet
      rw [hRet_eq] at hRet
      rcases hyS with ⟨_, ⟨⟨u, v⟩, ⟨hu_big, hv_le⟩, rfl⟩, hy_eq⟩
      rcases hRet with ⟨_, ⟨⟨u', v'⟩, ⟨hu'_ret, hv'_le⟩, rfl⟩, hret_eq⟩
      have hv_norm : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv_le
      have hv'_norm : ‖v'‖ ≤ 1 := mem_closedBall_zero_iff.mp hv'_le
      obtain ⟨hsc1, _, hΨ_uv⟩ := hΨ_all u hu_big v hv_norm
      rw [← hy_eq, hΨ_uv] at hret_eq
      have hz_sc_Vbig : euc2ProdToEuc4 (u, scale u v • v) ∈ V_big := by
        by_cases hv_lt : ‖v‖ < 1 + 2 * ε
        · exact hKsupp_sub_Vbig ⟨(u, scale u v • v), ⟨hu_big, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
            exact ((hΨ_all u hu_big v hv_norm).2.1 hv_lt).le⟩, rfl⟩
        · have hv_eq : ‖v‖ = 1 + 2 * ε := le_antisymm hv_norm (not_lt.mp hv_lt)
          -- From `F z_s = F (u, scale u v • v)` wait: if `‖v‖ = 1 + 2*ε`, use `hΨ_all`: `‖scale u v • v‖ ≥ ‖v‖ = 1 + 2*ε`,
          -- wait we also know `F (u, scale u v • v) = F (u', v')`, let's instead check `scale u v * ‖v‖ ≤ 1 + 2*ε` by continuity!
          have hle_lim : scale u v * ‖v‖ ≤ 1 + 2 * ε := by
            have hseq : Tendsto (fun n : ℕ => scale u (((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v) *
                ‖((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v‖) atTop (𝓝 (scale u v * ‖v‖)) := by
              have hc1 : Tendsto (fun n : ℕ => (1 : ℝ) - (n + 2 : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              rw [sub_zero] at hc1
              have hv_t : Tendsto (fun n : ℕ => ((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v) atTop (𝓝 v) := by
                simpa [one_smul] using hc1.smul_const v
              exact ((hscale_cont.tendsto (u, v)).comp (tendsto_const_nhds.prodMk_nhds hv_t)).mul hv_t.norm
            refine le_of_tendsto hseq (Filter.Eventually.of_forall fun n => ?_)
            have hpos_f : 0 < (1 : ℝ) - (n + 2 : ℝ)⁻¹ := by
              have h2 : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
              have := inv_lt_one_of_one_lt₀ h2; linarith
            have hlt_f : (1 : ℝ) - (n + 2 : ℝ)⁻¹ < 1 := by
              have h2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
              have := inv_pos.mpr h2; linarith
            have hvn_lt : ‖((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v‖ < 1 + 2 * ε := by
              rw [norm_smul, Real.norm_of_nonneg hpos_f.le, hv_eq]; nlinarith
            exact ((hΨ_all u hu_big _ hvn_lt.le).2.1 hvn_lt).le
          exact hKsupp_sub_Vbig ⟨(u, scale u v • v), ⟨hu_big, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]; exact hle_lim⟩, rfl⟩
      have hz'_Vbig : euc2ProdToEuc4 (u', v') ∈ V_big :=
        Metric.self_subset_thickening hr_inj0 K_ret ⟨(u', v'), ⟨hu'_ret, hv'_le⟩, rfl⟩
      have hEq_z := hr_inj hz'_Vbig hz_sc_Vbig hret_eq
      have hu_eq : u' = u := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq_z
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hv_eq : v' = scale u v • v := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hu_ret : u ∈ A_ret := hu_eq ▸ hu'_ret
      have hv_le1 : ‖v‖ ≤ 1 := by
        have h1 : ‖scale u v • v‖ ≤ 1 := hv_eq ▸ hv'_norm
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
        nlinarith [norm_nonneg v]
      have hu_Ain : u ∈ A_in := by
        by_contra hnot
        exact Set.disjoint_left.mp hSph_miss_rim (hCcap_sub_sph hyC)
          ⟨_, ⟨(u, v), ⟨⟨hu_ret, hnot⟩, mem_closedBall_zero_iff.mpr hv_le1⟩, rfl⟩, hy_eq⟩
      have hv_ge : c_min ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_c (euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2)))) := by
          refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu_ret, rfl⟩, rfl⟩, ?_⟩
          refine (r2b_05b1_euc2Prod_dist_le u v u 0).trans_lt ?_
          rw [dist_self, zero_add, dist_zero_right]; linarith
        exact (hrc_sub hth).2 (hy_eq.symm ▸ hyC)
      obtain ⟨_, hge_eps, _, _⟩ := hΨ_push u hu_Ain v hv_ge (hv_le1.trans (by linarith))
      have h1 : scale u v * ‖v‖ ≤ 1 := by
        have : ‖scale u v • v‖ ≤ 1 := hv_eq ▸ hv'_norm
        rwa [norm_smul, Real.norm_of_nonneg (by linarith)] at this
      linarith
    · rw [hΨ_out y hyS]
      refine ⟨hy_notK, ?_, hy_U⟩
      intro hRet
      rw [hRet_eq] at hRet
      rcases hRet with ⟨_, ⟨⟨u, v⟩, ⟨hu_ret, hv_le⟩, rfl⟩, hEq⟩
      by_cases hu_Ain : u ∈ A_in
      · exact hyS ⟨_, ⟨(u, v), ⟨Metric.self_subset_cthickening A_in hu_Ain,
          Metric.closedBall_subset_closedBall (by linarith) hv_le⟩, rfl⟩, hEq⟩
      · exact Set.disjoint_left.mp hSph_miss_rim (hCcap_sub_sph hyC)
          ⟨_, ⟨(u, v), ⟨⟨hu_ret, hu_Ain⟩, hv_le⟩, rfl⟩, hEq⟩
  -- Build pushed sphere cap `D_push` and 3-stage collar homotopy to `z ↦ F (x₀, (1 + ε) • z)`!
  let D_push : C(ClosedD2, M) := ⟨Ψ ∘ capMap, hΨ_cont.comp capMap.continuous⟩
  have hDpush_bdy : ∀ z : BoundaryS1, D_push (boundaryS1ToD2 z) =
      F (euc2ProdToEuc4 (a (r_exit • z.1),
        scale (a (r_exit • z.1)) (b (r_exit • z.1)) • b (r_exit • z.1))) := fun z => by
    change Ψ ((S'.sphere l).core (puncturedSphereCap (S'.u_hit l) hrexit0 (boundaryS1ToD2 z))) = _
    have hpt : (S'.sphere l).core (puncturedSphereCap (S'.u_hit l) hrexit0 (boundaryS1ToD2 z)) =
        β (r_exit • z.1) := by
      rw [hβ_core]; congr 1; apply Subtype.ext; exact puncturedSphereCap_boundary _ hrexit0 z
    rw [hpt, (hrexit_p z).2.2]
    have ha_in : a (r_exit • z.1) ∈ A_in := interior_subset (hδx_sub (hrexit_p z).1)
    have hb_ge : c_min ≤ ‖b (r_exit • z.1)‖ := by
      have := hb_line_ge 0 z le_rfl zero_le_one
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact hcmin_exit.trans this
    have hb_le : ‖b (r_exit • z.1)‖ ≤ 1 + ε := (hrexit_p z).2.1.trans (by linarith)
    exact (hΨ_push _ ha_in _ hb_ge hb_le).2.2.2
  -- Helper: any point `F (u, v)` with `u ∈ ball x₀ δ_x` and `1 + ε ≤ ‖v‖ < 1 + 2 * ε` lies in `U_shell \ (K_avoid ∪ RetBase)`!
  have hCol_good : ∀ (u v : Euc 2), u ∈ Metric.ball x₀ δ_x → 1 + ε ≤ ‖v‖ → ‖v‖ < 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u, v)) ∉ K_avoid ∧
      F (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ l ∧
      F (euc2ProdToEuc4 (u, v)) ∈ U_shell := fun u v hu hlo hhi => by
    have hzS : euc2ProdToEuc4 (u, v) ∈ K_supp :=
      ⟨(u, v), ⟨Metric.self_subset_cthickening A_in (interior_subset (hδx_sub hu)),
        mem_closedBall_zero_iff.mpr hhi.le⟩, rfl⟩
    have hzU := hKsupp_sub_Ugood hzS
    refine ⟨hr_inj_sub hzU.1, hzU.2.2, ?_, hzU.2.1⟩
    intro hRet; rw [hRet_eq] at hRet
    rcases hRet with ⟨_, ⟨⟨u', v'⟩, ⟨hu'_ret, hv'_le⟩, rfl⟩, hEq⟩
    have hz'_V : euc2ProdToEuc4 (u', v') ∈ V_big :=
      Metric.self_subset_thickening hr_inj0 K_ret ⟨(u', v'), ⟨hu'_ret, hv'_le⟩, rfl⟩
    have hz_eq := hr_inj hz'_V hzU.1 hEq
    have hv_eq : v' = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hv1 : ‖v‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp hv'_le
    linarith
  -- Continuity of `z ↦ a (r_exit • z.1)` and `z ↦ b (r_exit • z.1)` on `BoundaryS1`:
  have hψ_ball_c : ContinuousOn ψ (Metric.ball (0 : Euc 2) r_p) := by
    have h1 : ContinuousOn (e ∘ β) (Metric.ball (0 : Euc 2) r_p) :=
      e.continuousOn.comp hβ_cd.continuous.continuousOn fun w hw =>
        (hrp (by simpa [Metric.mem_ball] using hw)).2.2.1
    exact ph.continuousOn_symm.comp h1 fun w hw =>
      (hrp (by simpa [Metric.mem_ball] using hw)).2.2.2.1
  have hrz_mem : ∀ z : BoundaryS1, r_exit • z.1 ∈ Metric.ball (0 : Euc 2) r_p := fun z => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrp0)
  have hrz_c : Continuous (fun z : BoundaryS1 => r_exit • z.1) :=
    (continuous_subtype_val).const_smul r_exit
  have ha_bdy_c : Continuous (fun z : BoundaryS1 => a (r_exit • z.1)) :=
    (euc4FstCLM.continuous.comp_continuousOn hψ_ball_c).comp_continuous hrz_c hrz_mem
  have hb_bdy_c : Continuous (fun z : BoundaryS1 => b (r_exit • z.1)) :=
    (euc4SndCLM.continuous.comp_continuousOn hψ_ball_c).comp_continuous hrz_c hrz_mem
  have hb_pos : ∀ z : BoundaryS1, 0 < ‖b (r_exit • z.1)‖ := fun z => by
    have h := hb_line_ge 0 z le_rfl zero_le_one
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h
    exact lt_of_lt_of_le (by positivity) h
  have hsc_bds : ∀ z : BoundaryS1,
      1 + ε ≤ scale (a (r_exit • z.1)) (b (r_exit • z.1)) * ‖b (r_exit • z.1)‖ ∧
      scale (a (r_exit • z.1)) (b (r_exit • z.1)) * ‖b (r_exit • z.1)‖ < 1 + 2 * ε := fun z => by
    have ha_in : a (r_exit • z.1) ∈ A_in := interior_subset (hδx_sub (hrexit_p z).1)
    have hb_ge : c_min ≤ ‖b (r_exit • z.1)‖ := by
      have h := hb_line_ge 0 z le_rfl zero_le_one
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h
      exact hcmin_exit.trans h
    have hb_le : ‖b (r_exit • z.1)‖ ≤ 1 + ε := (hrexit_p z).2.1.trans (by linarith)
    have hp := hΨ_push _ ha_in _ hb_ge hb_le
    exact ⟨hp.2.1, hp.2.2.1⟩
  -- Homotopy 1 (reversed): from `F (x₀, (1 + ε) • unit(b(r_exit z)))` to `D_push (boundaryS1ToD2 z)`:
  let uH1 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • x₀ + (p.1 : ℝ) • a (r_exit • p.2.1)
  let rH1 : unitInterval × BoundaryS1 → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (1 + ε) +
      (p.1 : ℝ) * (scale (a (r_exit • p.2.1)) (b (r_exit • p.2.1)) * ‖b (r_exit • p.2.1)‖)
  let vH1 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (rH1 p / ‖b (r_exit • p.2.1)‖) • b (r_exit • p.2.1)
  have hH1_good : ∀ p : unitInterval × BoundaryS1,
      uH1 p ∈ Metric.ball x₀ δ_x ∧ 1 + ε ≤ ‖vH1 p‖ ∧ ‖vH1 p‖ < 1 + 2 * ε := fun p => by
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hu_b : uH1 p ∈ Metric.ball x₀ δ_x := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : uH1 p - x₀ = (p.1 : ℝ) • (a (r_exit • p.2.1) - x₀) := by dsimp only [uH1]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
      have hd : ‖a (r_exit • p.2.1) - x₀‖ < δ_x := by simpa [Metric.mem_ball, dist_eq_norm] using (hrexit_p p.2).1
      nlinarith [norm_nonneg (a (r_exit • p.2.1) - x₀)]
    have hr_lo : 1 + ε ≤ rH1 p := by dsimp only [rH1]; nlinarith [(hsc_bds p.2).1]
    have hr_hi : rH1 p < 1 + 2 * ε := by
      dsimp only [rH1]
      have hsc_lt := (hsc_bds p.2).2
      by_cases hp0 : (p.1 : ℝ) = 0
      · rw [hp0]; linarith
      · have hp_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm hp0)
        nlinarith
    have hvn : ‖vH1 p‖ = rH1 p := by
      dsimp only [vH1]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (hb_pos p.2).le),
        div_mul_cancel₀ _ (hb_pos p.2).ne']
    exact ⟨hu_b, by rw [hvn]; exact hr_lo, by rw [hvn]; exact hr_hi⟩
  let H1 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (uH1 p, vH1 p)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
           ((continuous_subtype_val.comp continuous_fst).smul (ha_bdy_c.comp continuous_snd))).prodMk
          (((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((hscale_cont.comp ((ha_bdy_c.comp continuous_snd).prodMk (hb_bdy_c.comp continuous_snd))).mul
                  (hb_bdy_c.comp continuous_snd).norm))).div
            (hb_bdy_c.comp continuous_snd).norm fun p => (hb_pos p.2).ne').smul
            (hb_bdy_c.comp continuous_snd))))
       fun p => (hCol_good _ _ (hH1_good p).1 (hH1_good p).2.1 (hH1_good p).2.2).1⟩
  -- Homotopy 2 (reversed): from `F (x₀, (1 + ε) • unit(L z))` to `F (x₀, (1 + ε) • unit(b(r_exit z)))`:
  let wH2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (p.1 : ℝ) • b (r_exit • p.2.1) + (1 - (p.1 : ℝ)) • L (r_exit • p.2.1)
  have hwH2_pos : ∀ p : unitInterval × BoundaryS1, 0 < ‖wH2 p‖ := fun p => by
    have h := hb_line_ge (1 - (p.1 : ℝ)) p.2 (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
    have heq : (1 - (1 - (p.1 : ℝ))) • b (r_exit • p.2.1) + (1 - (p.1 : ℝ)) • L (r_exit • p.2.1) = wH2 p := by
      dsimp only [wH2]; module
    rw [heq] at h; exact lt_of_lt_of_le (by positivity) h
  let vH2 : unitInterval × BoundaryS1 → Euc 2 := fun p => ((1 + ε) / ‖wH2 p‖) • wH2 p
  have hvH2_norm : ∀ p : unitInterval × BoundaryS1, ‖vH2 p‖ = 1 + ε := fun p => by
    dsimp only [vH2]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (hwH2_pos p).le),
      div_mul_cancel₀ _ (hwH2_pos p).ne']
  have hwH2_c : Continuous wH2 :=
    ((continuous_subtype_val.comp continuous_fst).smul (hb_bdy_c.comp continuous_snd)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (L.continuous.comp (hrz_c.comp continuous_snd)))
  let H2 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (x₀, vH2 p)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk
           ((continuous_const.div hwH2_c.norm fun p => (hwH2_pos p).ne').smul hwH2_c)))
       fun p => (hCol_good _ _ (Metric.mem_ball_self hδx0) (by rw [hvH2_norm])
         (by rw [hvH2_norm]; linarith)).1⟩
  -- Homotopy 3: `r2b_gl2_circle_homotopy L hL_bij` from `if sgn then id else r2bReflS1` to `unit(L z)`:
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy L hL_bij
  let H3 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_gl p : Euc 2))),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((continuous_subtype_val.comp H_gl.continuous).const_smul (1 + ε))))
       fun p => (hCol_good _ _ (Metric.mem_ball_self hδx0)
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)).1⟩
  have h32_join : ∀ z : BoundaryS1, H3 (1, z) = H2 (0, z) := fun z => by
    change F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_gl (1, z) : Euc 2))) = F (euc2ProdToEuc4 (x₀, vH2 (0, z)))
    congr 2
    rw [hHgl1 z]
    dsimp only [vH2, wH2]
    simp only [Set.Icc.coe_zero, zero_smul, sub_zero, one_smul, zero_add, map_smul,
      norm_smul, Real.norm_of_nonneg hrexit0.le]
    rw [smul_smul, smul_smul]
    congr 1; field_simp [hrexit0.ne', (norm_pos_iff.mpr (fun h0 : L z.1 = 0 => by
      have := hcL_ge z; rw [h0, norm_zero] at this; linarith)).ne']
  have h21_join : ∀ z : BoundaryS1, H2 (1, z) = H1 (0, z) := fun z => by
    change F (euc2ProdToEuc4 (x₀, vH2 (1, z))) = F (euc2ProdToEuc4 (uH1 (0, z), vH1 (0, z)))
    congr 2; apply Prod.ext
    · dsimp only [uH1]; simp
    · dsimp only [vH2, wH2, vH1, rH1]; simp
  obtain ⟨H32, hH32_0, hH32_1, hH32_sub⟩ := r2b_homotopy_trans H3 H2 h32_join
  obtain ⟨Htot, hHtot_0, hHtot_1, hHtot_sub⟩ := r2b_homotopy_trans H32 H1 (fun z => (hH32_1 z).trans (h21_join z))
  let γ_tgt : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (x₀, (1 + ε) • (if sgn then z else r2bReflS1 z).1)),
     H3.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
       change F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_gl (0, z) : Euc 2))) = _
       rw [hHgl0 z]⟩
  obtain ⟨D_raw, hDraw_bdy, hDraw_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_push γ_tgt Htot
      (fun z => (hHtot_0 z).trans (by
        rw [hH32_0 z]
        change F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_gl (0, z) : Euc 2))) = _
        rw [hHgl0 z]; rfl))
      (fun z => (hHtot_1 z).trans (by
        rw [hDpush_bdy z]
        change F (euc2ProdToEuc4 (uH1 (1, z), vH1 (1, z))) = _
        congr 2; apply Prod.ext
        · dsimp only [uH1]; simp
        · dsimp only [vH1, rH1]; simp [mul_div_cancel_right₀ _ (hb_pos z).ne']))
  have hDraw_good : Disjoint (Set.range D_raw) (K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      Set.range D_raw ⊆ U_shell := by
    have hHtot_good : ∀ y ∈ Set.range Htot,
        y ∉ K_avoid ∧ y ∉ S1.B.swarmRetainedBase S1.ρ l ∧ y ∈ U_shell := by
      intro y hy
      rcases hHtot_sub hy with h32 | ⟨p, rfl⟩
      · rcases hH32_sub h32 with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · have hg := hCol_good x₀ ((1 + ε) • (H_gl p : Euc 2)) (Metric.mem_ball_self hδx0)
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
          exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
        · have hg := hCol_good x₀ (vH2 p) (Metric.mem_ball_self hδx0)
            (by rw [hvH2_norm]) (by rw [hvH2_norm]; linarith)
          exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
      · have hg := hCol_good (uH1 p) (vH1 p) (hH1_good p).1 (hH1_good p).2.1 (hH1_good p).2.2
        exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
    constructor
    · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hKR
      rcases hDraw_sub w with ⟨w', hw'⟩ | hH
      · have hg := hΨ_cap_good (capMap w') ⟨w', rfl⟩
        rw [← hw'] at hKR; exact hKR.elim hg.1 hg.2.1
      · have hg := hHtot_good _ hH; exact hKR.elim hg.1 hg.2.1
    · rintro _ ⟨w, rfl⟩
      rcases hDraw_sub w with ⟨w', hw'⟩ | hH
      · rw [← hw']; exact (hΨ_cap_good (capMap w') ⟨w', rfl⟩).2.2
      · exact (hHtot_good _ hH).2.2
  cases sgn
  · let reflC : C(ClosedD2, ClosedD2) := ⟨r2bReflD2, r2bReflD2_continuous⟩
    refine ⟨D_raw.comp reflC, fun z => ?_,
      hDraw_good.1.mono_left (by rintro _ ⟨w, rfl⟩; exact ⟨reflC w, rfl⟩),
      (by rintro _ ⟨w, rfl⟩; exact ⟨reflC w, rfl⟩ : Set.range (D_raw.comp reflC) ⊆ Set.range D_raw).trans hDraw_good.2⟩
    change D_raw (r2bReflD2 (boundaryS1ToD2 z)) = _
    rw [r2bReflD2_boundary z, hDraw_bdy (r2bReflS1 z)]
    simp [γ_tgt]; rfl
  · refine ⟨D_raw, fun z => by simpa [γ_tgt] using hDraw_bdy z, hDraw_good.1, hDraw_good.2⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional Stage-1 Retained-Base Meridian Cap (`r2b_stage1_retainedBase_meridian_cap_uncond`)**:
Zero `hExit_pull` assumption, and requires ONLY `K_avoid` closed and disjoint from
`S1.B.swarmRetainedBase S1.ρ l ∪ Set.range (S'.sphere l).core` (NOT from Stage-1 tori `K_tor`, so
`K_avoid` may freely include `v0AllCapBdy Qv`!). Produces for ALL sufficiently small `0 < ε ≤ ε₀`
a continuous meridian cap `D_base : C(ClosedD2, M)` around ANY interior retained-base point `u₀`
avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`! -/
theorem r2b_stage1_retainedBase_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {u₀ : Euc 2}
    (hu₀_open : ‖u₀‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_base) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  classical
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  -- Step 1: Explicit path `α` from `u₀` to `(S'.x_hit l).1` inside the punctured open disk!
  obtain ⟨α, hα0, hα1, hα_open⟩ :=
    s32c_puncturedDisk_path_avoiding_balls
      (fun j => (S1.C l).size_pos (S1.δ l) j)
      (fun j => (S1.C l).size_in (S1.δ l) j)
      (fun i j hij => (S1.C l).size_gap (S1.δ l) hij)
      hu₀_open.1 (mem_ball_zero_iff.mp (S'.hx_open l))
      hu₀_open.2 (S'.hx_retained l)
  -- Step 2: Compactness trimming `A_in ⊆ A_ret` separating `F '' (A_in × D²)` from `K_tor`!
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor :=
    isClosed_iUnion_of_finite fun j =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hSph_disj_Ktor : Disjoint (Set.range (S'.sphere l).core) K_tor :=
    disjoint_iUnion_right.mpr fun j => S'.hDisj_tor l l j
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_ret]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huj⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), huj, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hRet_eq : S1.B.swarmRetainedBase S1.ρ l = F '' K_ret := by rw [hKret_eq]; rfl
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  have hSph_cl : IsClosed (Set.range (S'.sphere l).core) := (isCompact_range (S'.sphere l).core.continuous).isClosed
  have hSeam_in_Ktor : ∀ (j : Fin (S1.C l).g) (u v : Euc 2),
      u ∈ A_ret → ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ K_tor := fun j u v hu hdist hv => by
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hmem_rhs : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hdist, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem_rhs
    exact hmem_rhs.2
  have hδs_each : ∀ j : Fin (S1.C l).g, ∃ d > 0,
      (∀ t : unitInterval, (S1.δ l).1 j + 2 * d < ‖α t - (S1.C l).u j‖) ∧
      (∀ u ∈ A_ret, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * d → ∀ v : Euc 2, ‖v‖ ≤ 1 →
        F (euc2ProdToEuc4 (u, v)) ∉ Set.range (S'.sphere l).core) := by
    intro j
    have hα_min : ∃ d1 > 0, ∀ t : unitInterval, (S1.δ l).1 j + 2 * d1 < ‖α t - (S1.C l).u j‖ := by
      let g : unitInterval → ℝ := fun t => ‖α t - (S1.C l).u j‖ - (S1.δ l).1 j
      have hg_c : Continuous g := ((α.continuous.sub continuous_const).norm).sub continuous_const
      obtain ⟨t_m, _, ht_m⟩ := isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ 0⟩ hg_c.continuousOn
      have hpos : 0 < g t_m := sub_pos.mpr ((hα_open t_m).2 j)
      refine ⟨g t_m / 4, by positivity, fun t => ?_⟩
      have hmin : g t_m ≤ g t := ht_m (Set.mem_univ t)
      dsimp only [g] at hmin ⊢; linarith
    obtain ⟨d1, hd10, hd1⟩ := hα_min
    let S_j : Set Euc4 := euc2ProdToEuc4 '' ({u ∈ A_ret | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hSj_cpt : IsCompact S_j := by
      have hcl : IsClosed {u ∈ A_ret | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} :=
        hAret_cl.inter (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
      exact ((hAret_cpt.of_isClosed_subset hcl fun _ hu => hu.1).prod (isCompact_closedBall (0 : Euc 2) 1)).image
        euc2ProdToEuc4CLM.continuous
    let U_off : Set Euc4 := Metric.thickening r_inj K_ret ∩ F ⁻¹' (Set.range (S'.sphere l).core)ᶜ
    have hUoff_open : IsOpen U_off :=
      (hOK.2.1.continuousOn.mono hr_inj_sub).isOpen_inter_preimage Metric.isOpen_thickening hSph_cl.isOpen_compl
    have hSj_sub : S_j ⊆ U_off := by
      rintro _ ⟨⟨u, v⟩, ⟨⟨hu, hdj⟩, hv⟩, rfl⟩
      exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, v), ⟨hu, hv⟩, rfl⟩,
        fun hS => Set.disjoint_left.mp hSph_disj_Ktor hS (hSeam_in_Ktor j u v hu hdj (mem_closedBall_zero_iff.mp hv))⟩
    obtain ⟨r_s, hrs0, hrs_sub⟩ := hSj_cpt.exists_thickening_subset_open hUoff_open hSj_sub
    refine ⟨min d1 (r_s / 4), lt_min hd10 (by positivity), fun t => by
      have := hd1 t; linarith [min_le_left d1 (r_s / 4)], fun u hu hle v hv => ?_⟩
    have hδpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
    have hpos_d : 0 < ‖u - (S1.C l).u j‖ := lt_of_lt_of_le hδpos (hu.2 j)
    let u_s : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
    have hus_dj : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hδpos.le hpos_d.le),
        div_mul_cancel₀ _ hpos_d.ne']
    have hus_1 : ‖u_s‖ ≤ 1 := by
      have h1 := (S1.C l).size_in (S1.δ l) j
      calc ‖u_s‖ ≤ ‖(S1.C l).u j‖ + ‖((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)‖ := norm_add_le _ _
        _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδpos.le hpos_d.le), div_mul_cancel₀ _ hpos_d.ne']
        _ ≤ 1 := h1.le
    have hus_ret : u_s ∈ A_ret := ⟨hus_1, fun j' => by
      by_cases hjj : j' = j
      · subst hjj; exact hus_dj.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hjj
        have htri : ‖(S1.C l).u j' - (S1.C l).u j‖ - ‖u_s - (S1.C l).u j‖ ≤
            ‖((S1.C l).u j' - (S1.C l).u j) - (u_s - (S1.C l).u j)‖ := norm_sub_norm_le _ _
        rw [show ((S1.C l).u j' - (S1.C l).u j) - (u_s - (S1.C l).u j) = (S1.C l).u j' - u_s by abel,
          norm_sub_rev ((S1.C l).u j') u_s, hus_dj] at htri
        linarith⟩
    have hdu : ‖u - u_s‖ ≤ 2 * min d1 (r_s / 4) := by
      have hdiff : u - u_s = (1 - (S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
        dsimp only [u_s]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg]
      · rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos_d.ne']; linarith
      · rw [sub_nonneg, div_le_one hpos_d]; exact hu.2 j
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_s S_j := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v), ⟨(u_s, v), ⟨⟨hus_ret, hus_dj⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, ?_⟩
      refine (r2b_05b1_euc2Prod_dist_le u v u_s v).trans_lt ?_
      rw [dist_self, add_zero, dist_eq_norm]
      exact hdu.trans_lt (by linarith [min_le_right d1 (r_s / 4)])
    exact (hrs_sub hth).2
  choose d_j hd_pos hd_α hd_sph using hδs_each
  let j0 : Fin (S1.C l).g := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (S1.C l).hg⟩
  let δ_s : ℝ := (Finset.univ.image d_j).min' ⟨d_j j0, Finset.mem_image_of_mem d_j (Finset.mem_univ j0)⟩
  have hδs0 : 0 < δ_s := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨d_j j0, Finset.mem_image_of_mem d_j (Finset.mem_univ j0)⟩)
    dsimp only [δ_s]; rw [← hj]; exact hd_pos j
  have hδs_le : ∀ j, δ_s ≤ d_j j := fun j => Finset.min'_le _ _ (Finset.mem_image_of_mem d_j (Finset.mem_univ j))
  let A_in : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s ≤ ‖u - (S1.C l).u j‖}
  have hAin_sub : A_in ⊆ A_ret := fun u hu => ⟨hu.1, fun j => by linarith [hu.2 j]⟩
  have hAin_cl : IsClosed A_in := by
    have hEq : A_in = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + δ_s ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_in]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAin_cpt : IsCompact A_in :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAin_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  have hAin_disj_Ktor : Disjoint (F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1))) K_tor := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hKt
    rcases Set.mem_iUnion.mp hKt with ⟨j, hj⟩
    have hmem_inter : F (euc2ProdToEuc4 (u, v)) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, hv⟩), (hAin_sub hu).2, rfl⟩, rfl⟩, hj⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    have hz1 : euc2ProdToEuc4 (u, v) ∈ K_ret := ⟨(u, v), ⟨hAin_sub hu, hv⟩, rfl⟩
    have hz2 : handleToEuc4 p ∈ K_ret := by
      rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
      by_cases hmj : m = j
      · subst hmj; exact hpj.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri : ‖(S1.C l).u m - (S1.C l).u j‖ - ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤
            ‖((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j)‖ := norm_sub_norm_le _ _
        rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) = (S1.C l).u m - (p.1 : Euc 2) by abel,
          norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
        linarith
    have hzEq := hKret_inj hz2 hz1 hEq
    have huEq : (p.1 : Euc 2) = u := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hpj
    rw [huEq] at hpj; linarith [hu.2 j]
  have hSph_miss_rim : Disjoint (Set.range (S'.sphere l).core)
      (F '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro _ hS ⟨_, ⟨⟨u, v⟩, ⟨⟨hu_ret, hu_not⟩, hv⟩, rfl⟩, hEq⟩
    have hex : ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ < (S1.δ l).1 j + δ_s := by
      by_contra hall; push Not at hall
      exact hu_not ⟨hu_ret.1, hall⟩
    rcases hex with ⟨j, hj⟩
    exact hd_sph j u hu_ret (by linarith [hδs_le j]) v (mem_closedBall_zero_iff.mp hv) (hEq ▸ hS)
  have hx_int_Ain : (S'.x_hit l).1 ∈ interior A_in := by
    let U_in : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s < ‖u - (S1.C l).u j‖}
    have hUin_open : IsOpen U_in := by
      have hEq : U_in = {u : Euc 2 | ‖u‖ < 1} ∩
          ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + δ_s < ‖u - (S1.C l).u j‖} := by
        ext u; simp [U_in]
      rw [hEq]
      exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hUin_sub : U_in ⊆ A_in := fun u hu => ⟨hu.1.le, fun j => (hu.2 j).le⟩
    refine interior_maximal hUin_sub hUin_open ⟨mem_ball_zero_iff.mp (S'.hx_open l), fun j => ?_⟩
    have := hd_α j 1; rw [hα1] at this; linarith [hδs_le j]
  -- Step 3: Unconditional hit-point meridian cap avoiding `K_avoid ∪ K_tor ∪ S1.B.swarmRetainedBase S1.ρ l`!
  have hAin_sub_Ret : F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆
      S1.B.swarmRetainedBase S1.ρ l := by
    rw [hRet_eq]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(u, v), ⟨hAin_sub hu, hv⟩, rfl⟩, rfl⟩
  obtain ⟨ε_hit, hεhit0, hDhit_ex⟩ :=
    r2b_stage1_hit_meridian_cap_trim Qv hLift S1 S2_r1 S' l (hK_cl.union hKtor_cl) hU_open
      hAin_cpt hAin_sub hx_int_Ain (Disjoint.union_right hSph_avoid hSph_disj_Ktor) hSph_shell
      (Disjoint.union_right (hRet_avoid.mono_left hAin_sub_Ret) hAin_disj_Ktor)
      (hAin_sub_Ret.trans hRet_shell) hSph_miss_rim
  -- Step 4: Collar radius `ε_tube > 0` keeping the normal slide tube along `α` in `U_shell \ (K_avoid ∪ S1.T l)`!
  let K_α : Set Euc4 := euc2ProdToEuc4 '' (Set.range α ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKα_cpt : IsCompact K_α :=
    ((isCompact_range α.continuous).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let U_tube : Set Euc4 := Metric.thickening r_inj K_ret ∩ F ⁻¹' (U_shell ∩ (K_avoid ∪ K_tor)ᶜ)
  have hUtube_open : IsOpen U_tube :=
    (hOK.2.1.continuousOn.mono hr_inj_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter (hK_cl.union hKtor_cl).isOpen_compl)
  have hKα_sub : K_α ⊆ U_tube := by
    rintro _ ⟨⟨_, v⟩, ⟨⟨t, rfl⟩, hv⟩, rfl⟩
    have hαt_Ain : α t ∈ A_in := ⟨(hα_open t).1.le, fun j => by have := hd_α j t; linarith [hδs_le j]⟩
    have hF_in_Ain : F (euc2ProdToEuc4 (α t, v)) ∈
        F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      ⟨_, ⟨(α t, v), ⟨hαt_Ain, hv⟩, rfl⟩, rfl⟩
    exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(α t, v), ⟨hAin_sub hαt_Ain, hv⟩, rfl⟩,
      hRet_shell (hAin_sub_Ret hF_in_Ain),
      fun hKT => hKT.elim (Set.disjoint_left.mp hRet_avoid (hAin_sub_Ret hF_in_Ain))
        (Set.disjoint_left.mp hAin_disj_Ktor hF_in_Ain)⟩
  obtain ⟨r_t, hrt0, hrt_sub⟩ := hKα_cpt.exists_thickening_subset_open hUtube_open hKα_sub
  refine ⟨min ε_hit (r_t / 2), lt_min hεhit0 (half_pos hrt0), fun ε hε0 hε_le => ?_⟩
  obtain ⟨D_hit, hDhit_bdy, hDhit_avoid, hDhit_shell⟩ :=
    hDhit_ex ε hε0 (hε_le.trans (min_le_left _ _))
  have hTube_pt : ∀ (t : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ UF ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_avoid ∪ (S1.T l).stage.toThickened.thickening ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell := fun t z => by
    have hth : euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ Metric.thickening r_t K_α := by
      refine Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (α t, z.1), ⟨(α t, z.1), ⟨⟨t, rfl⟩, sphere_subset_closedBall z.2⟩, rfl⟩, ?_⟩
      refine (r2b_05b1_euc2Prod_dist_le (α t) ((1 + ε) • z.1) (α t) z.1).trans_lt ?_
      rw [dist_self, zero_add, dist_eq_norm, show (1 + ε) • z.1 - z.1 = ε • z.1 by module,
        norm_smul, Real.norm_of_nonneg hε0.le, norm_eq_one_of_boundaryS1 z, mul_one]
      exact lt_of_le_of_lt (hε_le.trans (min_le_right _ _)) (half_lt_self hrt0)
    have hU := hrt_sub hth
    refine ⟨hr_inj_sub hU.1, ?_, hU.2.1⟩
    rintro (hK | hS1)
    · exact hU.2.2 (Or.inl hK)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hRet | hKt
      · rw [hRet_eq] at hRet
        rcases hRet with ⟨z', hz'K, hEq⟩
        have hz'V : z' ∈ Metric.thickening r_inj K_ret := Metric.self_subset_thickening hr_inj0 K_ret hz'K
        have hEq_z := hr_inj hz'V hU.1 hEq
        rcases hz'K with ⟨⟨u', v'⟩, ⟨_, hv'⟩, rfl⟩
        have hv_eq : v' = (1 + ε) • z.1 := by
          have := congrArg (fun p => (euc4ToEuc2Prod p).2) hEq_z
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hnorm : ‖(1 + ε) • z.1‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp hv'
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one] at hnorm
        linarith
      · exact hU.2.2 (Or.inr hKt)
  let H_slide : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hTube_pt p.1 p.2).1⟩
  let γ_u0 : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)),
     H_slide.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
       change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
  obtain ⟨D_base, hDbase_bdy, hDbase_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_hit γ_u0 H_slide
      (fun z => by change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]; rfl)
      (fun z => by change F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = D_hit (boundaryS1ToD2 z); rw [hα1, hDhit_bdy z])
  refine ⟨D_base, hDbase_bdy, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hKS
    rcases hDbase_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · refine Set.disjoint_left.mp hDhit_avoid ⟨w', hw'⟩ ?_
      rcases hKS with hK | hS1
      · exact Or.inl (Or.inl hK)
      · rw [S1.stage1_thickening_eq l] at hS1
        rcases hS1 with hRet | hKt
        · exact Or.inr hRet
        · exact Or.inl (Or.inr hKt)
    · rw [← hEq] at hKS; exact (hTube_pt t z).2.1 hKS
  · rintro _ ⟨w, rfl⟩
    rcases hDbase_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hDhit_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (hTube_pt t z).2.2

end UncondStage1BaseCaps

#print axioms r2b_local_hit_transverse_reflected
#print axioms r2b_stage1_hit_meridian_cap_trim
#print axioms r2b_stage1_retainedBase_meridian_cap_uncond

end Poincare4DModern.Core
