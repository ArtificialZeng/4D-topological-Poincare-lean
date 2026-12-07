import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_03: Unconditional Stage-1 Meridian Caps & Seam Strip Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03_Stage1UncondMeridianCaps4D`)

Eliminates ALL unproved exit/seam/tube hypotheses of `S32C_03`–`S32C_05` for ANY
`S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1`, providing reusable unconditional engines
for BOTH Stage-1 and Stage-2 push-down:

1. **`bdyV2_local_hit_transverse_reflected`**:
   Transfers `IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x (sphereLocalCoord4D q)`
   to the reflected north-pole chart `u ↦ D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)` at `0`.
2. **`bdyV2_stage1_hit_meridian_cap_uncond`**:
   Unconditional Stage-1 hit-point meridian cap at `S'.x_hit l` for ALL small `0 < ε ≤ ε₀` avoiding
   `K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l` inside `U_shell` (using `S32C_02.s32c_radial_push_handle_chart`
   + `R2B_03A.r2b_gl2_circle_homotopy` — ZERO `hExit_pull` assumption!).
3. **`bdyV2_seam_radial_strip_avoids_torus`**:
   Reusable `HasStrictFDerivAt` seam-collar clearance theorem (used for BOTH Stage 1 and Stage 2!):
   near any seam point `u_s` (`‖u_s - u_c‖ = δ_c`), the entire `(t, s) ∈ [0, t₀] × (0, ε₀]` radial
   strip `F (u_s + t • e_rad, (1 + s) • w)` stays 100% disjoint from `G '' modelPuncturedTorus4D`!
4. **`bdyV2_stage1_retainedBase_meridian_cap_uncond`**:
   Unconditional meridian cap at ANY interior retained-base point `u₀` avoiding
   `K_avoid ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`.
5. **`bdyV2_stage1_torus_meridian_cap_uncond`**:
   Unconditional meridian cap at ANY `(θ₀, φ₀) ∈ torusPunctured2D` on `(S1.t l).torusMap j`
   avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`, ready for both
   Stage-1 torus push-down AND Stage-2 commutator caps (`S32C_03.s32c_stage2_basisA/B_commutator_cap`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Sphere Reflected-Chart Transversality & Unconditional Stage-1 Hit Meridian Cap -/

section Stage1HitMeridianCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Reverse of `swarm_reflected_hit_transverse_local`: transfers transversality from the canonical
hemisphere chart `sphereLocalCoreMap4D D q` at `sphereLocalCoord4D q` to the reflected north-pole
parametrization `u ↦ D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)` at `u = 0`. -/
theorem bdyV2_local_hit_transverse_reflected
    {K : Set M} (D : CInfFramedSphere M K) (q : SphereS2)
    {α : Euc 2 → M} {x : Euc 2}
    (h : IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x (sphereLocalCoord4D q)) :
    IsManifoldTransverseAt 4 α
      (fun u : Euc 2 => D.extMap (sphereReflectTo q (sphereS2HemispherePlus u), 0)) x 0 := by
  let τ : Euc 2 → Euc 3 := fun u => sphereReflectTo q (sphereS2HemispherePlus u)
  let σ : Euc 2 → Euc 3 := fun v => sphereReflectTo q (sphereLocalParam4D q v)
  have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D q) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hσ_cd : ContDiff ℝ ∞ σ := (contDiff_sphereReflectTo q).comp hpar_cd
  have hσ_at : σ (sphereLocalCoord4D q) = northPoleS2.1 := by
    dsimp only [σ]
    rw [sphereLocalParam4D_sphereLocalCoord4D q]
    have h1 := congrArg (sphereReflectTo q) (sphereReflectTo_northPole q)
    rw [sphereReflectTo_involutive] at h1
    exact h1.symm
  have hσ_mem : ∀ v : Euc 2, σ v ∈ Metric.sphere (0 : Euc 3) 1 := fun v => by
    refine sphereReflectTo_mem_sphere q ?_
    unfold sphereLocalParam4D; split_ifs
    · exact sphereS2HemispherePlus_mem_sphere v
    · exact sphereS2HemisphereMinus_mem_sphere _
  let uPlusVec : Euc 3 → Euc 2 := fun w => WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
  let φ : Euc 2 → Euc 2 := fun v => uPlusVec (σ v)
  have hφ_at : φ (sphereLocalCoord4D q) = 0 := by
    dsimp only [φ, uPlusVec]; rw [hσ_at]
    ext i; fin_cases i <;> simp [northPoleS2]
  have hU_open : IsOpen {v : Euc 2 | -(1 : ℝ) < (σ v) 2} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hσ_cd.continuous)
  have hU_mem : sphereLocalCoord4D q ∈ {v : Euc 2 | -(1 : ℝ) < (σ v) 2} := by
    change -(1 : ℝ) < (σ (sphereLocalCoord4D q)) 2
    rw [hσ_at]; simp [northPoleS2]
  have hφ_cd : ContDiffAt ℝ ∞ φ (sphereLocalCoord4D q) := by
    have hden_ne : 1 + (σ (sphereLocalCoord4D q)) 2 ≠ 0 := by rw [hσ_at]; simp [northPoleS2]
    have hc0 : ContDiffAt ℝ ∞ (fun v => (σ v) 0) (sphereLocalCoord4D q) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hσ_cd).contDiffAt
    have hc1 : ContDiffAt ℝ ∞ (fun v => (σ v) 1) (sphereLocalCoord4D q) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hσ_cd).contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (fun v => 1 + (σ v) 2) (sphereLocalCoord4D q) :=
      contDiffAt_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hσ_cd).contDiffAt)
    have hpi : ContDiffAt ℝ ∞ (fun v => fun i : Fin 2 =>
        (![((σ v) 0) / (1 + (σ v) 2), ((σ v) 1) / (1 + (σ v) 2)] : Fin 2 → ℝ) i)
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
      D.extMap (sphereReflectTo q (sphereS2HemispherePlus (uPlusVec (σ v))), 0)
    have hhp : sphereS2HemispherePlus (uPlusVec (σ v)) = σ v :=
      sphereS2HemispherePlus_uPlus (y := ⟨σ v, hσ_mem v⟩) hv
    rw [hhp]; dsimp only [σ]; rw [sphereReflectTo_involutive]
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
      have h0 : α x = D.extMap (τ 0, 0) := heq
      rw [← h0]; exact mem_chart_source Euc4 (α x)
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (e ∘ fun u : Euc 2 => D.extMap (τ u, 0)) 0 :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hm)).comp 0 hβ_cd.contMDiffAt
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

/-- Helper: `‖r2bTorusUnpackTheta z - e₀‖² + ‖r2bTorusUnpackPhi z - e₀‖²` has nonzero `fderiv` at
every point `z = torusThickMap θ_s φ_s w` with `(θ_s, φ_s) ∈ torusPuncturedBdry` (`Q = 1/16`). -/
lemma bdyV2_r2bTorusQ_fderiv_ne_zero {θ_s φ_s w : BoundaryS1}
    (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry) :
    fderiv ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) ≠ 0 := by
  have hQeq : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hseam
  have hw0 : -4 < w.1 0 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
    linarith [(abs_le.mp this).1]
  have hw1 : -4 < w.1 1 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
    linarith [(abs_le.mp this).1]
  -- Parameterize the two tangent curves in `θ` and `φ` through `torusThickMap θ_s φ_s w`:
  let γ₁ : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t θ_s.1) φ_s.1 w.1
  let γ₂ : ℝ → Euc4 := fun t => torusThickMap θ_s.1 (rotAngle2D t φ_s.1) w.1
  have hrot_cd (u : Euc 2) : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t u) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
    · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)
  have hγ₁_cd : ContDiff ℝ ∞ γ₁ :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 0))).smul (hrot_cd θ_s.1)).prodMk
        (contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 1) • φ_s.1)))
  have hγ₂_cd : ContDiff ℝ ∞ γ₂ :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 0) • θ_s.1)).prodMk
        ((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 1))).smul (hrot_cd φ_s.1)))
  have hQ_eval (θ φ : BoundaryS1) : r2bTorusQ (torusThickMap θ.1 φ.1 w.1) =
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
    obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hw0 hw1
    simp [r2bTorusQ, hθ, hφ]
  have hnorm_sub_rot (u : Euc 2) (hu : ‖u‖ = 1) (t : ℝ) :
      ‖rotAngle2D t u - torusBaseE0‖ ^ 2 = 2 - 2 * (Real.cos t * u 0 - Real.sin t * u 1) := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_two, hu, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  have hderiv1 : HasDerivAt (r2bTorusQ ∘ γ₁) (2 * θ_s.1 1) 0 := by
    have hfun : (r2bTorusQ ∘ γ₁) = fun t : ℝ =>
        (2 - 2 * (Real.cos t * θ_s.1 0 - Real.sin t * θ_s.1 1)) + ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
      funext t
      let θt : BoundaryS1 := ⟨rotAngle2D t θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      change r2bTorusQ (torusThickMap θt.1 φ_s.1 w.1) = _
      rw [hQ_eval θt φ_s, hnorm_sub_rot θ_s.1 (norm_eq_one_of_boundaryS1 θ_s) t]
    rw [hfun]
    have hd := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
      ((((Real.hasDerivAt_cos 0).mul_const (θ_s.1 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (θ_s.1 1))).const_mul 2)).add
      (hasDerivAt_const (0 : ℝ) (‖φ_s.1 - torusBaseE0‖ ^ 2))
    simpa using hd
  have hderiv2 : HasDerivAt (r2bTorusQ ∘ γ₂) (2 * φ_s.1 1) 0 := by
    have hfun : (r2bTorusQ ∘ γ₂) = fun t : ℝ =>
        ‖θ_s.1 - torusBaseE0‖ ^ 2 + (2 - 2 * (Real.cos t * φ_s.1 0 - Real.sin t * φ_s.1 1)) := by
      funext t
      let φt : BoundaryS1 := ⟨rotAngle2D t φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      change r2bTorusQ (torusThickMap θ_s.1 φt.1 w.1) = _
      rw [hQ_eval θ_s φt, hnorm_sub_rot φ_s.1 (norm_eq_one_of_boundaryS1 φ_s) t]
    rw [hfun]
    have hd := (hasDerivAt_const (0 : ℝ) (‖θ_s.1 - torusBaseE0‖ ^ 2)).add
      ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
        ((((Real.hasDerivAt_cos 0).mul_const (φ_s.1 0)).sub
          ((Real.hasDerivAt_sin 0).mul_const (φ_s.1 1))).const_mul 2))
    simpa using hd
  have hQ_diff : DifferentiableAt ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) := by
    have hdom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0 hw1).1
    have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta (torusThickMap θ_s.1 φ_s.1 w.1) := by
      unfold r2bTorusUnpackTheta
      exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hdom.1).inv (norm_ne_zero_iff.mpr hdom.1)).smul
        euc4FstCLM.contDiff.contDiffAt
    have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi (torusThickMap θ_s.1 φ_s.1 w.1) := by
      unfold r2bTorusUnpackPhi
      exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hdom.2).inv (norm_ne_zero_iff.mpr hdom.2)).smul
        euc4SndCLM.contDiff.contDiffAt
    have hcd : ContDiffAt ℝ ∞ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) :=
      ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    exact hcd.differentiableAt (by simp)
  intro hzero
  have hγ₁0 : γ₁ 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [γ₁, rotAngle2D_zero]
  have hγ₂0 : γ₂ 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [γ₂, rotAngle2D_zero]
  have h10 : 2 * θ_s.1 1 = 0 := by
    have hc := (hQ_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ₁_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt)
    rw [hγ₁0, hzero, ContinuousLinearMap.zero_apply] at hc
    exact hderiv1.unique hc
  have h20 : 2 * φ_s.1 1 = 0 := by
    have hc := (hQ_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ₂_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt)
    rw [hγ₂0, hzero, ContinuousLinearMap.zero_apply] at hc
    exact hderiv2.unique hc
  have hθ1 : θ_s.1 1 = 0 := by linarith
  have hφ1 : φ_s.1 1 = 0 := by linarith
  have hθ0_sq : θ_s.1 0 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ_s.1
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ_s, one_pow, hθ1] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hφ0_sq : φ_s.1 0 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq φ_s.1
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 φ_s, one_pow, hφ1] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hθ_cases : θ_s.1 0 = 1 ∨ θ_s.1 0 = -1 := sq_eq_one_iff.mp hθ0_sq
  have hφ_cases : φ_s.1 0 = 1 ∨ φ_s.1 0 = -1 := sq_eq_one_iff.mp hφ0_sq
  have hdθ : ‖θ_s.1 - torusBaseE0‖ ^ 2 = (θ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusBaseE0, hθ1, Real.norm_eq_abs, sq_abs]
  have hdφ : ‖φ_s.1 - torusBaseE0‖ ^ 2 = (φ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusBaseE0, hφ1, Real.norm_eq_abs, sq_abs]
  rw [hdθ, hdφ] at hQeq
  rcases hθ_cases with h | h <;> rcases hφ_cases with h' | h' <;> rw [h, h'] at hQeq <;> norm_num at hQeq

set_option maxHeartbeats 1200000 in
/-- **Unconditional Stage-1 Hit-Point Meridian Cap (`bdyV2_stage1_hit_meridian_cap_uncond`)**:
Given ANY `S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1`, `l : Qv.Q.S.κ`, any closed
`K_avoid` and open `U_shell` avoiding `Set.range (S'.sphere l).core` and `S1.B.swarmRetainedBase S1.ρ l`
and containing both in `U_shell`, produces `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a
continuous meridian cap `D_hit : C(ClosedD2, M)` with boundary
`z ↦ (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))`,
**100% disjoint from `K_avoid ∪ (S1.T l).stage.toThickened.thickening`** (BOTH the retained base
AND every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D`!) and inside `U_shell`!
Uses `S32C_02.s32c_radial_push_handle_chart` on a seam-trimmed `A_in ⊂ A_ret` + `R2B_03A.r2b_gl2_circle_homotopy`
— ZERO `hExit_pull` assumption, and ONLY needs `K_avoid` disjoint from `S1.B.swarmRetainedBase` (not `basisA`/`basisB`)! -/
theorem bdyV2_stage1_hit_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius} {K : Set M} {ι : Type} {r : M → HalfLine}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_hit : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_hit) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_hit ⊆ U_shell := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hUF_open : IsOpen UF := hOK.1
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF := hOK.2.1
  have hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := hOK.2.2.1
  -- 1. Retained base 2D domain `A_ret`, Stage-1 torus union `K_tor`, and injective open thickening `V_big`.
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        rw [show {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} =
            ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} by ext u; simp]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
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
  have hRet_eq : S1.B.swarmRetainedBase S1.ρ l = F '' K_ret := by
    rw [hKret_eq]; rfl
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hF_cd hF_bij hKret_inj
  let V_big : Set Euc4 := Metric.thickening r_inj K_ret
  have hV_open : IsOpen V_big := Metric.isOpen_thickening
  -- Closed Stage-1 torus union `K_tor`:
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (hMod_cpt.image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hSph_disj_Ktor : Disjoint (Set.range (S'.sphere l).core) K_tor :=
    disjoint_iUnion_right.mpr fun j => S'.hDisj_tor l l j
  have hSph_cl : IsClosed (Set.range (S'.sphere l).core) :=
    (isCompact_range (S'.sphere l).core.continuous).isClosed
  have hSeam_in_Ktor : ∀ (j : Fin (S1.C l).g) (u : Euc 2) (v : Euc 2),
      u ∈ A_ret → ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ K_tor := fun j u v hu hdist hv => by
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hmem_rhs : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hdist, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem_rhs
    exact hmem_rhs.2
  -- Seam margin `δ_s > 0` keeping `x_hit` strictly inside `A_in` and `S'.sphere l` disjoint from `F '' ((A_ret \ A_in) × D²)`!
  have hδs_each : ∀ j : Fin (S1.C l).g, ∃ d > 0,
      (S1.δ l).1 j + 2 * d < ‖(S'.x_hit l).1 - (S1.C l).u j‖ ∧
      (∀ u ∈ A_ret, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * d → ∀ v : Euc 2, ‖v‖ ≤ 1 →
        F (euc2ProdToEuc4 (u, v)) ∉ Set.range (S'.sphere l).core) := by
    intro j
    let d1 : ℝ := (‖(S'.x_hit l).1 - (S1.C l).u j‖ - (S1.δ l).1 j) / 4
    have hd10 : 0 < d1 := by dsimp only [d1]; linarith [S'.hx_retained l j]
    let S_j : Set Euc4 := euc2ProdToEuc4 '' ({u ∈ A_ret | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hSj_cpt : IsCompact S_j := by
      have hcl : IsClosed {u ∈ A_ret | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} :=
        hAret_cl.inter (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
      exact ((hAret_cpt.of_isClosed_subset hcl fun _ hu => hu.1).prod (isCompact_closedBall (0 : Euc 2) 1)).image
        euc2ProdToEuc4CLM.continuous
    let U_off : Set Euc4 := V_big ∩ F ⁻¹' (Set.range (S'.sphere l).core)ᶜ
    have hUoff_open : IsOpen U_off :=
      (hF_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hV_open hSph_cl.isOpen_compl
    have hSj_sub : S_j ⊆ U_off := by
      rintro _ ⟨⟨u, v⟩, ⟨⟨hu, hdj⟩, hv⟩, rfl⟩
      exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, v), ⟨hu, hv⟩, rfl⟩,
        fun hS => Set.disjoint_left.mp hSph_disj_Ktor hS (hSeam_in_Ktor j u v hu hdj (mem_closedBall_zero_iff.mp hv))⟩
    obtain ⟨r_s, hrs0, hrs_sub⟩ := hSj_cpt.exists_thickening_subset_open hUoff_open hSj_sub
    refine ⟨min d1 (r_s / 4), lt_min hd10 (by positivity), by
      have : (S1.δ l).1 j + 2 * d1 < ‖(S'.x_hit l).1 - (S1.C l).u j‖ := by
        dsimp only [d1]; linarith [S'.hx_retained l j]
      linarith [min_le_left d1 (r_s / 4)], fun u hu hle v hv => ?_⟩
    have hpos_d : 0 < ‖u - (S1.C l).u j‖ := lt_of_lt_of_le ((S1.C l).size_pos (S1.δ l) j) (hu.2 j)
    let u_s : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
    have hus_dj : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [div_mul_cancel₀ _ hpos_d.ne']
    have hus_1 : ‖u_s‖ ≤ 1 := by
      have h1 := (S1.C l).size_in (S1.δ l) j
      calc ‖u_s‖ = ‖(S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)‖ := rfl
        _ ≤ ‖(S1.C l).u j‖ + ‖((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)‖ := norm_add_le _ _
        _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos_d.ne']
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
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_s, v) = euc2ProdToEuc4 (u - u_s, 0) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
      have hsq : ‖euc2ProdToEuc4 (u - u_s, (0 : Euc 2))‖ ^ 2 = ‖u - u_s‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hlt : ‖u - u_s‖ < r_s := hdu.trans_lt (by linarith [min_le_right d1 (r_s / 4)])
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u_s, (0 : Euc 2))), norm_nonneg (u - u_s)]
    exact (hrs_sub hth).2
  choose d_j hd_pos hd_hit hd_sph using hδs_each
  let j0 : Fin (S1.C l).g := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (S1.C l).hg⟩
  let δ_s : ℝ := (Finset.univ.image d_j).min' ⟨d_j j0, Finset.mem_image_of_mem d_j (Finset.mem_univ j0)⟩
  have hδs0 : 0 < δ_s := by
    dsimp only [δ_s]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩; exact hd_pos j
  have hδs_le : ∀ j, δ_s ≤ d_j j := fun j => Finset.min'_le _ _ (Finset.mem_image_of_mem d_j (Finset.mem_univ j))
  -- Trimmed compact base `A_in ⊆ A_ret` strictly away from all seams (hence `F '' K_in` avoids `K_avoid ∪ K_tor`!):
  let A_in : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s ≤ ‖u - (S1.C l).u j‖}
  have hAin_sub : A_in ⊆ A_ret := fun u hu => ⟨hu.1, fun j => by linarith [hu.2 j]⟩
  have hAin_cl : IsClosed A_in :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        rw [show {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s ≤ ‖u - (S1.C l).u j‖} =
            ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + δ_s ≤ ‖u - (S1.C l).u j‖} by ext u; simp]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAin_cpt : IsCompact A_in :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAin_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_in : Set Euc4 := euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKin_sub_Kret : K_in ⊆ K_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨hAin_sub hu, hv⟩, rfl⟩
  have hKin_cpt : IsCompact K_in :=
    (hAin_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKin_disj_Ktor : Disjoint (F '' K_in) K_tor := by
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
    rw [huEq] at hpj
    linarith [hu.2 j]
  -- 2. Find `δ_big, ε₀ > 0` so `K_supp := cthickening δ_big A_in × closedBall 0 (1 + 2*ε₀) ⊆ V_big`
  --    and `F '' K_supp ⊆ U_shell \ (K_avoid ∪ K_tor)`!
  let W_ok : Set Euc4 := V_big ∩ F ⁻¹' (U_shell ∩ (K_avoid ∪ K_tor)ᶜ)
  have hWok_open : IsOpen W_ok :=
    (hF_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hV_open
      (hU_open.inter (hK_cl.union hKtor_cl).isOpen_compl)
  have hKin_Wok : K_in ⊆ W_ok := fun z hz => by
    refine ⟨Metric.self_subset_thickening hr_inj0 K_ret (hKin_sub_Kret hz), ?_, ?_⟩
    · exact hRet_shell (by rw [hRet_eq]; exact ⟨z, hKin_sub_Kret hz, rfl⟩)
    · rintro (hK | hKt)
      · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨z, hKin_sub_Kret hz, rfl⟩) hK
      · exact Set.disjoint_left.mp hKin_disj_Ktor ⟨z, hz, rfl⟩ hKt
  obtain ⟨r_ok, hrok0, hrok_sub⟩ := hKin_cpt.exists_thickening_subset_open hWok_open hKin_Wok
  let δ_big : ℝ := min (r_ok / 8) (1 / 4)
  let ε₀ : ℝ := min (r_ok / 16) (1 / 8)
  have hδbig0 : 0 < δ_big := lt_min (by positivity) (by norm_num)
  have hε0_pos : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  let K_big : Set (Euc 2) := Metric.cthickening δ_big A_in
  have hKbig_cpt : IsCompact K_big := hAin_cpt.cthickening
  have hAin_int_Kbig : A_in ⊆ interior K_big :=
    (Metric.self_subset_thickening hδbig0 A_in).trans
      (interior_maximal (Metric.thickening_subset_cthickening δ_big A_in) Metric.isOpen_thickening)
  have hKsupp_Wok : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ W_ok := by
    intro ε hε0 hε_le
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine hrok_sub (Metric.mem_thickening_iff.mpr ?_)
    have hAin_ne : A_in.Nonempty :=
      ⟨(S'.x_hit l).1, mem_closedBall_zero_iff.mp (S'.x_hit l).2, fun j => by
        linarith [hd_hit j, hδs_le j]⟩
    obtain ⟨u_a, hua, hdu⟩ := hAin_cpt.exists_infDist_eq_dist hAin_ne u
    have hdu_le : dist u u_a ≤ δ_big := hdu ▸ Metric.mem_cthickening_iff.mp hu
    let v_a : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hva_mem : v_a ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_a]; split_ifs with h1
      · exact h1
      · have hpos : 0 < ‖v‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv_le : dist v v_a ≤ 2 * ε := by
      dsimp only [v_a]; split_ifs with h1
      · rw [dist_self]; linarith
      · push Not at h1
        have hpos : 0 < ‖v‖ := by linarith
        rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul, Real.norm_of_nonneg]
        · have hmul : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
          rw [hmul]; linarith [mem_closedBall_zero_iff.mp hv]
        · have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le; linarith
    refine ⟨euc2ProdToEuc4 (u_a, v_a), ⟨(u_a, v_a), ⟨hua, hva_mem⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hnsq : ‖euc2ProdToEuc4 (u - u_a, v - v_a)‖ ^ 2 = ‖u - u_a‖ ^ 2 + ‖v - v_a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖u - u_a‖ ≤ r_ok / 8 := by
      rw [← dist_eq_norm]; exact hdu_le.trans (min_le_left _ _)
    have h2 : ‖v - v_a‖ ≤ r_ok / 8 := by
      rw [← dist_eq_norm]; exact hdv_le.trans (by linarith [min_le_left (r_ok / 16) (1 / 8)])
    have hprod_eq : (u, v) - (u_a, v_a) = (u - u_a, v - v_a) := rfl
    rw [hprod_eq]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u_a, v - v_a)), norm_nonneg (u - u_a), norm_nonneg (v - v_a)]
  -- 3. Local pullback `(a, b)` of `S'.sphere l` near `u_hit l` into `F`-coordinates around `(x_hit l, 0)`.
  let u₀ : Euc 2 := (S'.x_hit l).1
  let p_hit : SphereS2 := S'.u_hit l
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  have hu₀_Ain : u₀ ∈ A_in := ⟨mem_closedBall_zero_iff.mp (S'.x_hit l).2, fun j => by linarith [hd_hit j, hδs_le j]⟩
  have hu₀_int : u₀ ∈ interior A_in := by
    have hO : IsOpen {u : Euc 2 | ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s < ‖u - (S1.C l).u j‖} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (by
          rw [show {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + δ_s < ‖u - (S1.C l).u j‖} =
              ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j + δ_s < ‖u - (S1.C l).u j‖} by ext u; simp]
          exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    exact mem_interior.mpr ⟨_, fun u hu => ⟨hu.1.le, fun j => (hu.2 j).le⟩, hO,
      mem_ball_zero_iff.mp (S'.hx_open l), fun j => by linarith [hd_hit j, hδs_le j]⟩
  obtain ⟨δ_u, hδu0, hδu_sub⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀_int
  have hball_Ain : Metric.ball u₀ δ_u ⊆ A_in := hδu_sub.trans interior_subset
  have hz₀_Kret : z₀ ∈ K_ret := hKin_sub_Kret ⟨(u₀, 0), ⟨hu₀_Ain, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hz₀_UF : z₀ ∈ UF := hKret_sub hz₀_Kret
  let g_sp : Euc 2 → M := fun w =>
    (S'.sphere l).extMap (sphereReflectTo p_hit (sphereS2HemispherePlus w), 0)
  have hg_sp_eq : ∀ w : Euc 2, g_sp w = (S'.sphere l).core
      ⟨sphereReflectTo p_hit (sphereS2HemispherePlus w),
        sphereReflectTo_mem_sphere p_hit (sphereS2HemispherePlus_mem_sphere w)⟩ := fun w =>
    (S'.sphere l).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩
  have hg_sp_0 : g_sp 0 = F z₀ := by
    rw [hg_sp_eq 0]
    have h0 : (⟨sphereReflectTo p_hit (sphereS2HemispherePlus 0),
        sphereReflectTo_mem_sphere p_hit (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = p_hit := by
      apply Subtype.ext
      have hp0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
      rw [hp0, sphereReflectTo_northPole]
    rw [h0, S'.hHit_eq l, ← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l (S'.x_hit l)]
    rfl
  have hF0_eq_W : (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 u₀]
      discCoreMap4D (Qv.Q.S.whitney l) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (S'.hx_open l)] with u hu
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu).le⟩
    rw [discCoreMap4D_eq_core (Qv.Q.S.whitney l) uc, ← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l uc]
    rfl
  have hTr_loc : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (sphereLocalCoreMap4D (S'.sphere l) p_hit) u₀ (sphereLocalCoord4D p_hit) :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient _ _ _ _).mp (S'.hHit_transv l)
  have hTr_ref : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l)) g_sp u₀ 0 :=
    bdyV2_local_hit_transverse_reflected (S'.sphere l) p_hit hTr_loc
  have hTr_F : IsManifoldTransverseAt 4 (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) g_sp u₀ 0 := by
    intro hEq
    have hEqW : discCoreMap4D (Qv.Q.S.whitney l) u₀ = g_sp 0 :=
      (hF0_eq_W.self_of_nhds).symm.trans hEq
    have hsp := hTr_ref hEqW
    let e_ch := chartAt Euc4 (F z₀)
    have hch_eq : chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) u₀) = chartAt Euc4 (F z₀) := by
      rw [← hF0_eq_W.self_of_nhds]
    have hfd_eq : fderiv ℝ (chartAt Euc4 (F z₀) ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀ =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney l) u₀) ∘ discCoreMap4D (Qv.Q.S.whitney l)) u₀ := by
      rw [hch_eq]; exact (hF0_eq_W.fun_comp (chartAt Euc4 (F z₀))).fderiv_eq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (F z₀) ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (F z₀) ∘ g_sp) 0).toLinearMap = ⊤
    rw [hfd_eq, ← hch_eq]; exact hsp
  -- Build local inverse `ph` of `e ∘ F` around `z₀`:
  let e := chartAt Euc4 (F z₀)
  have hFz_src : F z₀ ∈ e.source := mem_chart_source Euc4 (F z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
  have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz_src)).comp z₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hz₀_UF)))
  let LF : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap (hF_bij z₀ hz₀_UF)).toContinuousLinearEquiv
  have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z₀ := by ext v; rfl
    rw [this]; exact hfF_cd.hasStrictFDerivAt (by simp)
  let ph := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
  have hg_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_sp :=
    (S'.sphere l).contMDiff_extMap.comp
      (((contDiff_sphereReflectTo p_hit).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hg_e_cd : ContDiffAt ℝ ∞ (e ∘ g_sp) 0 := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hg_sp_0.symm ▸ hFz_src))).comp 0 hg_cd.contMDiffAt)
  let ψ : Euc 2 → Euc4 := fun w => ph.symm (e (g_sp w))
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 :=
    ((by rw [hg_sp_0]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp) :
      ContDiffAt ℝ ∞ ph.symm (e (g_sp 0)))).comp 0 hg_e_cd
  have hψ0 : ψ 0 = z₀ := by dsimp only [ψ]; rw [hg_sp_0]; exact ph.left_inv hz₀_ph
  let a : Euc 2 → Euc 2 := fun w => euc4FstCLM (ψ w)
  let b : Euc 2 → Euc 2 := fun w => euc4SndCLM (ψ w)
  have ha_cd : ContDiffAt ℝ ∞ a 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have ha0 : a 0 = u₀ := by
    dsimp only [a]; rw [hψ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = u₀
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hb0 : b 0 = 0 := by
    dsimp only [b]; rw [hψ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Bijectivity of `fderiv ℝ b 0` from transversality `hTr_F`:
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    have hsp := hTr_F hg_sp_0.symm
    change LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ g_sp) 0).toLinearMap = ⊤ at hsp
    have hF_tr : fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀ =
        (LF : Euc4 →L[ℝ] Euc4).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) := by
      have hcomp : (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) =
          (e ∘ F) ∘ fun u : Euc 2 => euc2ProdToEuc4 (u, 0) := rfl
      rw [hcomp]
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2)))
          (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) u₀ := by
        have h := euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const _ u₀))
        convert h using 1; ext v; simp
      exact (hLF_st.hasFDerivAt.comp u₀ h1).fderiv
    have hψ_tr : fderiv ℝ (e ∘ g_sp) 0 = (LF : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ ψ 0) := by
      have hev : (e ∘ g_sp) =ᶠ[𝓝 (0 : Euc 2)] (e ∘ F) ∘ ψ := by
        have hmem_t : e (g_sp 0) ∈ ph.target := by rw [hg_sp_0]; exact ph.map_source hz₀_ph
        filter_upwards [hg_e_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds hmem_t)] with w hw
        change e (g_sp w) = (e ∘ F) (ph.symm (e (g_sp w)))
        exact (ph.right_inv hw).symm
      rw [hev.fderiv_eq]
      have h1 := hLF_st.hasFDerivAt
      rw [← hψ0] at h1
      exact (h1.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hsurj : Function.Surjective (fderiv ℝ b 0) := by
      intro w₂
      let target : Euc4 := LF (euc2ProdToEuc4 (0, w₂))
      have hmem_sup : target ∈ LinearMap.range (fderiv ℝ (e ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ g_sp) 0).toLinearMap := hsp.symm ▸ trivial
      rcases Submodule.mem_sup.mp hmem_sup with ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, hadd⟩
      rw [hF_tr, hψ_tr] at hadd
      have h1 : LF (euc2ProdToEuc4 (v₁, 0) + fderiv ℝ ψ 0 v₂) = LF (euc2ProdToEuc4 (0, w₂)) := by
        simpa [map_add] using hadd
      have h2 := LF.injective h1
      have h3 := congrArg euc4SndCLM h2
      have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp (fderiv ℝ ψ 0) :=
        (euc4SndCLM.hasFDerivAt.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      refine ⟨v₂, ?_⟩
      rw [hb_fd, ContinuousLinearMap.comp_apply]
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h3
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Local radius `r_exit > 0` where `g_sp w = F (a w, b w)`, `a w ∈ ball u₀ δ_u`, `b w ≠ 0` (`w ≠ 0`), `‖b w‖ ≤ 1/2`:
  let Lb : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  let Lb_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective Lb.toLinearMap hb_bij).toContinuousLinearEquiv
  have hcL : ∃ c_L > 0, ∀ v : Euc 2, c_L * ‖v‖ ≤ ‖Lb v‖ := by
    refine ⟨(‖(Lb_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
    have h1 : ‖v‖ = ‖Lb_inv.symm (Lb v)‖ := by rw [Lb_inv.symm_apply_apply]
    have h2 : ‖Lb_inv.symm (Lb v)‖ ≤ (‖(Lb_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖Lb v‖ := by
      have := (Lb_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (Lb v)
      nlinarith [norm_nonneg (Lb v)]
    rw [← h1] at h2
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c_L, hcL0, hcL_ge⟩ := hcL
  have hb_o := (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
    (show 0 < c_L / 2 by positivity)
  have hmem_t : e (g_sp 0) ∈ ph.target := by rw [hg_sp_0]; exact ph.map_source hz₀_ph
  have hpull_ev : ∀ᶠ w in 𝓝 (0 : Euc 2),
      g_sp w = F (euc2ProdToEuc4 (a w, b w)) ∧
      a w ∈ Metric.ball u₀ δ_u ∧
      ‖b w‖ ≤ 1 / 2 ∧
      ‖b w - b 0 - Lb (w - 0)‖ ≤ (c_L / 2) * ‖w - 0‖ := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc 2), g_sp w ∈ e.source :=
      hg_cd.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hg_sp_0.symm ▸ hFz_src))
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc 2), e (g_sp w) ∈ ph.target :=
      hg_e_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds hmem_t)
    have h3 : ∀ᶠ w in 𝓝 (0 : Euc 2), ψ w ∈ UF :=
      hψ_cd.continuousAt.preimage_mem_nhds (hUF_open.mem_nhds (hψ0.symm ▸ hz₀_UF))
    have h4 : ∀ᶠ w in 𝓝 (0 : Euc 2), F (ψ w) ∈ e.source :=
      ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hψ0.symm ▸ hz₀_UF))).comp hψ_cd.continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by rw [hψ0]; exact hFz_src))
    have h5 : ∀ᶠ w in 𝓝 (0 : Euc 2), a w ∈ Metric.ball u₀ δ_u :=
      ha_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [ha0]; exact Metric.mem_ball_self hδu0))
    have h6 : ∀ᶠ w in 𝓝 (0 : Euc 2), ‖b w‖ < 1 / 2 :=
      hb_cd.continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds (by rw [hb0, norm_zero]; norm_num))
    filter_upwards [h1, h2, h3, h4, h5, h6, hb_o] with w h1w h2w h3w h4w h5w h6w hbw
    refine ⟨?_, h5w, h6w.le, hbw⟩
    have hph_r : e (F (ψ w)) = e (g_sp w) := ph.right_inv h2w
    have hFg : F (ψ w) = g_sp w := e.injOn h4w h1w hph_r
    rw [← hFg]; congr 1; exact (euc2ProdToEuc4_euc4ToEuc2Prod (ψ w)).symm
  -- Pick `r_exit > 0` inside the open neighborhood where BOTH `a, b` are `ContDiffAt` AND `hpull_ev` holds!
  obtain ⟨r_sm, hrsm0, hrsm_sub⟩ := Metric.mem_nhds_iff.mp
    ((ha_cd.eventually (by simp)).and ((hb_cd.eventually (by simp)).and hpull_ev))
  let r_exit : ℝ := r_sm / 2
  have hrexit0 : 0 < r_exit := half_pos hrsm0
  have hcb_sub : Metric.closedBall (0 : Euc 2) r_exit ⊆ Metric.ball (0 : Euc 2) r_sm :=
    Metric.closedBall_subset_ball (half_lt_self hrsm0)
  have ha_cont : ContinuousOn a (Metric.closedBall (0 : Euc 2) r_exit) :=
    fun w hw => (hrsm_sub (hcb_sub hw)).1.continuousAt.continuousWithinAt
  have hb_cont : ContinuousOn b (Metric.closedBall (0 : Euc 2) r_exit) :=
    fun w hw => (hrsm_sub (hcb_sub hw)).2.1.continuousAt.continuousWithinAt
  have hb_ne : ∀ w : Euc 2, 0 < ‖w‖ → ‖w‖ ≤ r_exit → b w ≠ 0 := fun w hw0 hwle h0 => by
    have hmem : w ∈ Metric.ball (0 : Euc 2) r_sm := hcb_sub (mem_closedBall_zero_iff.mpr hwle)
    have herr := (hrsm_sub hmem).2.2.2.2.2
    rw [h0, hb0, sub_zero, zero_sub, sub_zero, norm_neg] at herr
    have hge := hcL_ge w
    nlinarith
  have hb_ex_lb : ∀ z : BoundaryS1, (c_L / 2) * r_exit ≤ ‖b (r_exit • z.1)‖ := fun z => by
    have hnorm : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have hmem : r_exit • z.1 ∈ Metric.ball (0 : Euc 2) r_sm :=
      hcb_sub (mem_closedBall_zero_iff.mpr hnorm.le)
    have herr := (hrsm_sub hmem).2.2.2.2.2
    rw [hb0, sub_zero, sub_zero] at herr
    have hge := hcL_ge (r_exit • z.1)
    have htri : ‖Lb (r_exit • z.1)‖ - ‖b (r_exit • z.1)‖ ≤ ‖b (r_exit • z.1) - Lb (r_exit • z.1)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [hnorm] at herr hge
    linarith
  -- 4. Punctured sphere cap `K_cap` avoids `F '' (A_ret × {0})`, hence avoids `F '' (A_ret × closedBall 0 c_1)`!
  let S_cap : C(ClosedD2, M) := (S'.sphere l).core.comp (puncturedSphereCap p_hit hrexit0)
  have hScap_cl : IsClosed (Set.range S_cap) := (isCompact_range S_cap.continuous).isClosed
  have hScap_disj_core : ∀ u ∈ A_ret, F (euc2ProdToEuc4 (u, 0)) ∉ Set.range S_cap := by
    rintro u hu ⟨w, hw⟩
    have hEq : (S'.sphere l).core (puncturedSphereCap p_hit hrexit0 w) =
        (Qv.Q.S.whitney l).core ⟨u, mem_closedBall_zero_iff.mpr hu.1⟩ := by
      rw [← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, mem_closedBall_zero_iff.mpr hu.1⟩]
      exact hw
    have hp_eq := S'.hHit_unique l (puncturedSphereCap p_hit hrexit0 w) ⟨_, hEq.symm⟩
    exact puncturedSphereCap_avoids_pole p_hit hrexit0 w hp_eq
  obtain ⟨c_1, hc10, hc1_lt, hc1_clear⟩ :=
    s32c_exists_normal_clearance_radius hUF_open hF_cd.continuousOn hAin_cpt zero_lt_one
      (fun u hu v hv => hKret_sub (hKin_sub_Kret ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩))
      hScap_cl (fun u hu => hScap_disj_core u (hAin_sub hu))
  let c_min : ℝ := min (min (c_1 / 2) ((c_L / 2) * r_exit)) (1 / 2)
  have hcmin0 : 0 < c_min := lt_min (lt_min (half_pos hc10) (by positivity)) (by norm_num)
  have hcmin1 : c_min ≤ 1 := (min_le_right _ _).trans (by norm_num)
  -- 5. For ANY `0 < ε ≤ ε₀`, apply `S32C_02.s32c_radial_push_handle_chart` on `A_in` to `S_cap` and glue via `r2b_gl2_circle_homotopy`!
  refine ⟨ε₀, hε0_pos, fun ε hε0 hε_le => ?_⟩
  let K_supp : Set Euc4 := euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKsupp_ok : K_supp ⊆ W_ok := hKsupp_Wok ε hε0 hε_le
  have hKsupp_Vbig : K_supp ⊆ V_big := hKsupp_ok.trans Set.inter_subset_left
  obtain ⟨Ψ, scale, hΨ_cont, hscale_cont, hΨ_out, hΨ_in, _, hΨ_big, hΨ_push⟩ :=
    s32c_radial_push_handle_chart hUF_open hV_open hr_inj_sub hF_cd hF_bij hr_inj
      hAin_cl hKbig_cpt hAin_int_Kbig hcmin0 hcmin1 hε0 hKsupp_Vbig
  let D_sp : C(ClosedD2, M) := ⟨Ψ ∘ S_cap, hΨ_cont.comp S_cap.continuous⟩
  have hDsp_avoid : Disjoint (Set.range D_sp) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) := by
    rw [S1.stage1_thickening_eq l, Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ (hK | hRet | hKt)
    · by_cases hmem : S_cap w ∈ F '' K_supp
      · rcases hΨ_in _ hmem with ⟨z, hz, hEq⟩
        exact (hKsupp_ok hz).2.2 (Or.inl (hEq ▸ hK))
      · rw [hΨ_out _ hmem] at hK
        exact Set.disjoint_left.mp hSph_avoid ⟨puncturedSphereCap p_hit hrexit0 w, rfl⟩ hK
    · rw [hRet_eq] at hRet
      rcases hRet with ⟨z_r, ⟨⟨u_r, v_r⟩, ⟨hur, hvr⟩, rfl⟩, hEq_r⟩
      by_cases hmem : S_cap w ∈ F '' K_supp
      · rcases hmem with ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq_s⟩
        rw [← hEq_s] at hEq_r
        have hsc := hΨ_big u hu v (mem_closedBall_zero_iff.mp hv)
        rw [hsc.2.2] at hEq_r
        have hzu_V : euc2ProdToEuc4 (u, scale u v • v) ∈ V_big := by
          by_cases hlt : ‖v‖ < 1 + 2 * ε
          · exact hKsupp_Vbig ⟨(u, scale u v • v), ⟨hu, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [hsc.1])]; exact (hsc.2.1 hlt).le)⟩, rfl⟩
          · have hle_bd : scale u v * ‖v‖ ≤ 1 + 2 * ε := by
              have hlim : Tendsto (fun t : ℝ => scale u (t • v) * ‖t • v‖) (𝓝[<] (1 : ℝ)) (𝓝 (scale u v * ‖v‖)) := by
                have hc : Continuous (fun t : ℝ => scale u (t • v) * ‖t • v‖) :=
                  (hscale_cont.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).mul
                    (continuous_id.smul continuous_const).norm
                simpa using hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              refine le_of_tendsto hlim ?_
              filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
              have htv : ‖t • v‖ < 1 + 2 * ε := by
                rw [norm_smul, Real.norm_of_nonneg ht0.le]
                have hvle : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv
                have hvpos : 0 < ‖v‖ := by linarith [not_lt.mp hlt]
                nlinarith
              exact (hΨ_big u hu (t • v) htv.le).2.1 htv |>.le
            exact hKsupp_Vbig ⟨(u, scale u v • v), ⟨hu, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [hsc.1])]; exact hle_bd)⟩, rfl⟩
        have hzr_V : euc2ProdToEuc4 (u_r, v_r) ∈ V_big :=
          Metric.self_subset_thickening hr_inj0 K_ret ⟨(u_r, v_r), ⟨hur, hvr⟩, rfl⟩
        have hz_eq := hr_inj hzu_V hzr_V hEq_r.symm
        have hu_eq : u = u_r := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hv_eq : scale u v • v = v_r := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        subst hu_eq
        have hvr_le1 : ‖v_r‖ ≤ 1 := mem_closedBall_zero_iff.mp hvr
        rw [← hv_eq, norm_smul, Real.norm_of_nonneg (by linarith [hsc.1])] at hvr_le1
        have hv_le1 : ‖v‖ ≤ 1 := by nlinarith [hsc.1, norm_nonneg v]
        -- Either `u ∈ A_in` (contradicting `hΨ_push`) OR `u ∈ A_ret \ A_in` (contradicting `hd_sph`!)
        by_cases hu_in : u ∈ A_in
        · have hvn_ge_c1 : c_1 ≤ ‖v‖ := by
            by_contra hlt; push Not at hlt
            exact hc1_clear u hu_in v hlt ⟨w, hEq_s.symm⟩
          have hvn_ge_cmin : c_min ≤ ‖v‖ :=
            ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
          have hp := hΨ_push u hu_in v hvn_ge_cmin (hv_le1.trans (by linarith))
          linarith [hp.2.1]
        · have hbad_j : ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ < (S1.δ l).1 j + δ_s := by
            by_contra hall; push Not at hall; exact hu_in ⟨hur.1, hall⟩
          rcases hbad_j with ⟨j, hj⟩
          exact hd_sph j u hur (by linarith [hδs_le j]) v hv_le1
            ⟨puncturedSphereCap p_hit hrexit0 w, hEq_s.symm⟩
      · rw [hΨ_out _ hmem] at hEq_r
        by_cases hu_in : u_r ∈ A_in
        · have hzr_supp : euc2ProdToEuc4 (u_r, v_r) ∈ K_supp :=
            ⟨(u_r, v_r), ⟨interior_subset (hAin_int_Kbig hu_in),
              mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hvr).trans (by linarith))⟩, rfl⟩
          exact hmem ⟨_, hzr_supp, hEq_r⟩
        · have hbad_j : ∃ j : Fin (S1.C l).g, ‖u_r - (S1.C l).u j‖ < (S1.δ l).1 j + δ_s := by
            by_contra hall; push Not at hall; exact hu_in ⟨hur.1, hall⟩
          rcases hbad_j with ⟨j, hj⟩
          exact hd_sph j u_r hur (by linarith [hδs_le j]) v_r (mem_closedBall_zero_iff.mp hvr)
            ⟨puncturedSphereCap p_hit hrexit0 w, hEq_r.symm⟩
    · by_cases hmem : S_cap w ∈ F '' K_supp
      · rcases hΨ_in _ hmem with ⟨z, hz, hEq⟩
        exact (hKsupp_ok hz).2.2 (Or.inr (hEq ▸ hKt))
      · rw [hΨ_out _ hmem] at hKt
        exact Set.disjoint_left.mp hSph_disj_Ktor ⟨puncturedSphereCap p_hit hrexit0 w, rfl⟩ hKt
  have hDsp_shell : Set.range D_sp ⊆ U_shell := by
    rintro _ ⟨w, rfl⟩
    by_cases hmem : S_cap w ∈ F '' K_supp
    · rcases hΨ_in _ hmem with ⟨z, hz, hEq⟩
      exact hEq ▸ (hKsupp_ok hz).2.1
    · rw [hΨ_out _ hmem]; exact hSph_shell ⟨puncturedSphereCap p_hit hrexit0 w, rfl⟩
  -- 6. Connect `z ↦ F (u₀, (1+ε)•z)` to `z ↦ D_sp (boundaryS1ToD2 z)` inside `F '' (ball u₀ δ_u × {1+ε ≤ ‖v‖ < 1+2*ε})`!
  let r₁ : ℝ := r_exit
  have hlin_ne : ∀ (t : ℝ) (z : BoundaryS1), 0 ≤ t → t ≤ 1 →
      (1 - t) • Lb (r₁ • z.1) + t • b (r₁ • z.1) ≠ 0 := fun t z ht0 ht1 h0 => by
    have hnorm : ‖r₁ • z.1‖ = r₁ := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have herr := (hrsm_sub (hcb_sub (mem_closedBall_zero_iff.mpr hnorm.le))).2.2.2.2.2
    rw [hb0, sub_zero, sub_zero, hnorm] at herr
    have hge := hcL_ge (r₁ • z.1)
    rw [hnorm] at hge
    have heq : Lb (r₁ • z.1) = t • (Lb (r₁ • z.1) - b (r₁ • z.1)) := by
      have : (1 - t) • Lb (r₁ • z.1) + t • b (r₁ • z.1) = Lb (r₁ • z.1) - t • (Lb (r₁ • z.1) - b (r₁ • z.1)) := by module
      rw [this] at h0; exact sub_eq_zero.mp h0
    have hle : ‖Lb (r₁ • z.1)‖ ≤ t * (c_L / 2 * r₁) := by
      rw [heq, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left herr ht0
    nlinarith [mul_le_of_le_one_left (show 0 ≤ c_L / 2 * r₁ by positivity) ht1]
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy Lb hb_bij
  let linVec : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • Lb (r₁ • p.2.1) + (p.1 : ℝ) • b (r₁ • p.2.1)
  have hlinVec_c : Continuous linVec :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (Lb.continuous.comp ((continuous_subtype_val.comp continuous_snd).const_smul r₁))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hb_cont.comp_continuous ((continuous_subtype_val.comp continuous_snd).const_smul r₁) fun p => by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 p.2, mul_one]))
  have hHlin_mem : ∀ p : unitInterval × BoundaryS1,
      ‖linVec p‖⁻¹ • linVec p ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlin_ne p.1 p.2 p.1.2.1 p.1.2.2))]
  let H_lin : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖linVec p‖⁻¹ • linVec p, hHlin_mem p⟩,
     Continuous.subtype_mk
       ((hlinVec_c.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hlin_ne p.1 p.2 p.1.2.1 p.1.2.2)).smul hlinVec_c)
       hHlin_mem⟩
  have hgl_lin : ∀ z : BoundaryS1, H_gl (1, z) = H_lin (0, z) := fun z => by
    apply Subtype.ext; rw [hHgl1 z]
    change ‖Lb z.1‖⁻¹ • Lb z.1 = ‖linVec (0, z)‖⁻¹ • linVec (0, z)
    have hlv : linVec (0, z) = r₁ • Lb z.1 := by dsimp only [linVec]; simp [map_smul]
    rw [hlv, norm_smul, Real.norm_of_nonneg hrexit0.le, mul_inv, smul_smul]
    congr 1; field_simp [hrexit0.ne']
  obtain ⟨H_s1, hHs1_0, hHs1_1, -⟩ := r2b_homotopy_trans H_gl H_lin hgl_lin
  let a_ex : BoundaryS1 → Euc 2 := fun z => a (r_exit • z.1)
  let b_ex : BoundaryS1 → Euc 2 := fun z => b (r_exit • z.1)
  let sc_ex : BoundaryS1 → ℝ := fun z => scale (a_ex z) (b_ex z)
  have haex_c : Continuous a_ex := ha_cont.comp_continuous (continuous_subtype_val.const_smul r_exit) fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  have hbex_c : Continuous b_ex := hb_cont.comp_continuous (continuous_subtype_val.const_smul r_exit) fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  have hscex_c : Continuous sc_ex := hscale_cont.comp (haex_c.prodMk hbex_c)
  have hex_props : ∀ z : BoundaryS1,
      a_ex z ∈ Metric.ball u₀ δ_u ∧
      c_min ≤ ‖b_ex z‖ ∧ ‖b_ex z‖ ≤ 1 + ε ∧
      1 ≤ sc_ex z ∧ 1 + ε ≤ sc_ex z * ‖b_ex z‖ ∧ sc_ex z * ‖b_ex z‖ < 1 + 2 * ε ∧
      D_sp (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (a_ex z, sc_ex z • b_ex z)) := fun z => by
    have hnorm : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have hpr := (hrsm_sub (hcb_sub (mem_closedBall_zero_iff.mpr hnorm.le))).2.2
    have ha_b : a_ex z ∈ Metric.ball u₀ δ_u := hpr.2.1
    have hb_ge : c_min ≤ ‖b_ex z‖ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (hb_ex_lb z)
    have hb_le : ‖b_ex z‖ ≤ 1 + ε := hpr.2.2.1.trans (by linarith)
    have hps := hΨ_push (a_ex z) (hball_Ain ha_b) (b_ex z) hb_ge hb_le
    refine ⟨ha_b, hb_ge, hb_le, hps.1, hps.2.1, hps.2.2.1, ?_⟩
    have hbd_eq : S_cap (boundaryS1ToD2 z) = g_sp (r_exit • z.1) := by
      rw [hg_sp_eq (r_exit • z.1)]
      change (S'.sphere l).core (puncturedSphereCap p_hit hrexit0 (boundaryS1ToD2 z)) = _
      congr 1; apply Subtype.ext; exact puncturedSphereCap_boundary p_hit hrexit0 z
    change Ψ (S_cap (boundaryS1ToD2 z)) = _
    rw [hbd_eq, hpr.1]
    exact hps.2.2.2
  have hCol_ok : ∀ u ∈ Metric.ball u₀ δ_u, ∀ v : Euc 2, 1 + ε ≤ ‖v‖ → ‖v‖ < 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u, v)) ∉ (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
      F (euc2ProdToEuc4 (u, v)) ∈ U_shell := fun u hu v hv_lo hv_hi => by
    have hz_supp : euc2ProdToEuc4 (u, v) ∈ K_supp :=
      ⟨(u, v), ⟨interior_subset (hAin_int_Kbig (hball_Ain hu)), mem_closedBall_zero_iff.mpr hv_hi.le⟩, rfl⟩
    have hz_ok := hKsupp_ok hz_supp
    refine ⟨hr_inj_sub hz_ok.1, ?_, hz_ok.2.1⟩
    rw [S1.stage1_thickening_eq l]
    rintro (hK | hRet | hKt)
    · exact hz_ok.2.2 (Or.inl hK)
    · rw [hRet_eq] at hRet
      rcases hRet with ⟨z_r, hz_r, hEq⟩
      have hzr_V : z_r ∈ V_big := Metric.self_subset_thickening hr_inj0 K_ret hz_r
      have hzeq := hr_inj hz_ok.1 hzr_V hEq.symm
      rcases hz_r with ⟨⟨u_r, v_r⟩, ⟨_, hvr⟩, rfl⟩
      have hv_eq : v = v_r := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hv_eq] at hv_lo
      linarith [mem_closedBall_zero_iff.mp hvr]
    · exact hz_ok.2.2 (Or.inr hKt)
  let H_M1 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 p : Euc 2))),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((continuous_subtype_val.comp H_s1.continuous).const_smul (1 + ε))))
       fun p => (hCol_ok u₀ (Metric.mem_ball_self hδu0) ((1 + ε) • (H_s1 p : Euc 2))
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)).1⟩
  let u_M2 : unitInterval × BoundaryS1 → Euc 2 := fun p => (1 - (p.1 : ℝ)) • u₀ + (p.1 : ℝ) • a_ex p.2
  let v_M2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    ((1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * (sc_ex p.2 * ‖b_ex p.2‖)) • (‖b_ex p.2‖⁻¹ • b_ex p.2)
  have hM2_ok : ∀ p : unitInterval × BoundaryS1,
      u_M2 p ∈ Metric.ball u₀ δ_u ∧ 1 + ε ≤ ‖v_M2 p‖ ∧ ‖v_M2 p‖ < 1 + 2 * ε := fun p => by
    have hp := hex_props p.2
    have hnb_pos : 0 < ‖b_ex p.2‖ := lt_of_lt_of_le hcmin0 hp.2.1
    have hsc_lo : 1 + ε ≤ (1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * (sc_ex p.2 * ‖b_ex p.2‖) := by
      nlinarith [p.1.2.1, p.1.2.2, hp.2.2.2.2.1]
    have hsc_hi : (1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * (sc_ex p.2 * ‖b_ex p.2‖) < 1 + 2 * ε := by
      nlinarith [p.1.2.1, p.1.2.2, hp.2.2.2.2.2.1]
    have hnv : ‖v_M2 p‖ = (1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * (sc_ex p.2 * ‖b_ex p.2‖) := by
      dsimp only [v_M2]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnb_pos.le), inv_mul_cancel₀ hnb_pos.ne', mul_one]
    refine ⟨?_, hnv.symm ▸ hsc_lo, hnv.symm ▸ hsc_hi⟩
    rw [Metric.mem_ball, dist_eq_norm, show u_M2 p - u₀ = (p.1 : ℝ) • (a_ex p.2 - u₀) by dsimp only [u_M2]; module,
      norm_smul, Real.norm_of_nonneg p.1.2.1]
    have ha_lt : ‖a_ex p.2 - u₀‖ < δ_u := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt ha_lt
  let H_M2 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_M2 p, v_M2 p)),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
           ((continuous_subtype_val.comp continuous_fst).smul (haex_c.comp continuous_snd))).prodMk
          ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).mul
              ((hscex_c.comp continuous_snd).mul (hbex_c.comp continuous_snd).norm))).smul
           (((hbex_c.comp continuous_snd).norm.inv₀ fun p => (lt_of_lt_of_le hcmin0 (hex_props p.2).2.1).ne').smul
             (hbex_c.comp continuous_snd)))))
       fun p => (hCol_ok (u_M2 p) (hM2_ok p).1 (v_M2 p) (hM2_ok p).2.1 (hM2_ok p).2.2).1⟩
  have hM12 : ∀ z : BoundaryS1, H_M1 (1, z) = H_M2 (0, z) := fun z => by
    change F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 (1, z) : Euc 2))) = F (euc2ProdToEuc4 (u_M2 (0, z), v_M2 (0, z)))
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp [u_M2]
    · rw [hHs1_1 z]
      have hlv : linVec (1, z) = b_ex z := by dsimp only [linVec, b_ex]; simp
      change (1 + ε) • (‖linVec (1, z)‖⁻¹ • linVec (1, z)) = v_M2 (0, z)
      rw [hlv]; dsimp only [v_M2]; simp
  obtain ⟨H_M, hHM0, hHM1, hHM_sub⟩ := r2b_homotopy_trans H_M1 H_M2 hM12
  have hHM1_eq : ∀ z : BoundaryS1, H_M (1, z) = D_sp (boundaryS1ToD2 z) := fun z => by
    rw [hHM1 z, (hex_props z).2.2.2.2.2.2]
    change F (euc2ProdToEuc4 (u_M2 (1, z), v_M2 (1, z))) = _
    congr 1; congr 1; apply Prod.ext
    · dsimp only [u_M2]; simp
    · dsimp only [v_M2]; simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      have hnb_pos : 0 < ‖b_ex z‖ := lt_of_lt_of_le hcmin0 (hex_props z).2.1
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnb_pos.ne', mul_one]
  let f_sgn : BoundaryS1 → BoundaryS1 := if sgn then id else r2bReflS1
  have hf_sgn_c : Continuous f_sgn := by
    dsimp only [f_sgn]; split_ifs
    · exact continuous_id
    · exact r2bReflS1_continuous
  let γ_sgn : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε) • (f_sgn z).1)),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((continuous_subtype_val.comp hf_sgn_c).const_smul (1 + ε))))
       fun z => (hCol_ok u₀ (Metric.mem_ball_self hδu0) ((1 + ε) • (f_sgn z).1)
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)).1⟩
  have hHM0_eq : ∀ z : BoundaryS1, H_M (0, z) = γ_sgn z := fun z => by
    rw [hHM0 z]; change F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 (0, z) : Euc 2))) = _
    rw [hHs1_0 z, hHgl0 z]
    dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk]; cases sgn <;> rfl
  obtain ⟨D_raw, hDraw_bdry, hDraw_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_sp γ_sgn H_M hHM0_eq hHM1_eq
  let D_hit : C(ClosedD2, M) := if sgn then D_raw else D_raw.comp ⟨r2bReflD2, r2bReflD2_continuous⟩
  have hDhit_range : Set.range D_hit ⊆ Set.range D_raw := by
    dsimp only [D_hit]; split_ifs
    · exact subset_rfl
    · rintro _ ⟨w, rfl⟩; exact ⟨r2bReflD2 w, rfl⟩
  have hHM_ok : ∀ p : unitInterval × BoundaryS1,
      H_M p ∉ (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧ H_M p ∈ U_shell := fun p => by
    rcases hHM_sub p with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [← hq]
      have h := hCol_ok u₀ (Metric.mem_ball_self hδu0) ((1 + ε) • (H_s1 q : Euc 2))
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      exact h.2
    · rw [← hq]
      exact (hCol_ok (u_M2 q) (hM2_ok q).1 (v_M2 q) (hM2_ok q).2.1 (hM2_ok q).2.2).2
  refine ⟨D_hit, fun z => ?_, ?_, ?_⟩
  · dsimp only [D_hit]; split_ifs with hs
    · have h1 := hDraw_bdry z; dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk] at h1
      simpa [hs] using h1
    · change D_raw (r2bReflD2 (boundaryS1ToD2 z)) = _
      rw [r2bReflD2_boundary z, hDraw_bdry (r2bReflS1 z)]
      dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk]; simp only [hs, ↓reduceIte]
      have hinv : r2bReflS1 (r2bReflS1 z) = z := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [r2bReflS1]
      rw [hinv]
  · rw [Set.disjoint_left]; rintro y hy hbad
    rcases hDhit_range hy with ⟨w, rfl⟩
    rcases hDraw_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact Set.disjoint_left.mp hDsp_avoid ⟨w', hw'⟩ hbad
    · exact (hHM_ok p).1 (hp ▸ hbad)
  · intro y hy
    rcases hDhit_range hy with ⟨w, rfl⟩
    rcases hDraw_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact hDsp_shell ⟨w', hw'⟩
    · exact hp ▸ (hHM_ok p).2

end Stage1HitMeridianCap

/-! ## Section 2: Reusable `HasStrictFDerivAt` Seam Radial-Strip Clearance Theorem -/

section SeamRadialStrip

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Reusable Seam Radial-Strip Clearance (`bdyV2_seam_radial_strip_avoids_torus`)**:
At ANY puncture seam point `u_s = u_c + δ_c • e_rad` (`‖e_rad‖ = 1`) where `F` and `G` glue along
`‖u - u_c‖ = δ_c` preserving normal fiber `v ∈ ClosedD2` and `F (u, v) ∉ G '' modelPuncturedTorus4D`
for `‖u - u_c‖ > δ_c, ‖v‖ ≤ 1`, there exist uniform `t₀, ε₀ > 0` such that on the ENTIRE rectangle
`0 ≤ t ≤ t₀, 0 < s ≤ ε₀, w ∈ BoundaryS1`,
`F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D`!
Reusable identically for BOTH Stage-1 seams AND Stage-2 seams! -/
theorem bdyV2_seam_radial_strip_avoids_torus
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_c e_rad : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c) (herad : ‖e_rad‖ = 1)
    {seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry}
    (hglue : ∀ (α : BoundaryS1) (v : ClosedD2),
      euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1))
    {t_max : ℝ} (htmax0 : 0 < t_max)
    (houtside : ∀ (t : ℝ), 0 < t → t ≤ t_max → ∀ v : ClosedD2,
      euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1)) ∉ G '' modelPuncturedTorus4D) :
    let u_s : Euc 2 := u_c + δ_c • e_rad
    ∃ (t₀ ε₀ : ℝ), 0 < t₀ ∧ t₀ ≤ t_max ∧ 0 < ε₀ ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ t₀ → ∀ (s : ℝ), 0 < s → s ≤ ε₀ → ∀ w : BoundaryS1,
        euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1) ∈ UF ∧
        F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let u_s : Euc 2 := u_c + δ_c • e_rad
  let α₀ : BoundaryS1 := ⟨e_rad, mem_sphere_zero_iff_norm.mpr herad⟩
  let θ_s : BoundaryS1 := (seamParam α₀).1.1
  let φ_s : BoundaryS1 := (seamParam α₀).1.2
  have hseam : (θ_s, φ_s) ∈ torusPuncturedBdry := (seamParam α₀).2
  -- Extend `G` injectively to an open `rG`-thickening of compact `modelPuncturedTorus4D`:
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let e_tan : Euc 2 := rotAngle2D (Real.pi / 2) e_rad
  have hetan_norm : ‖e_tan‖ = 1 := by rw [norm_rotAngle2D, herad]
  -- Pointwise around each `w₀ ∈ BoundaryS1`:
  have hloc : ∀ w₀ : BoundaryS1,
      ∃ (r_w t_w ε_w : ℝ), 0 < r_w ∧ 0 < t_w ∧ t_w ≤ t_max ∧ 0 < ε_w ∧
        ∀ w : BoundaryS1, dist w w₀ < r_w →
          ∀ t : ℝ, 0 ≤ t → t ≤ t_w → ∀ s : ℝ, 0 < s → s ≤ ε_w →
            euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1) ∈ UF ∧
            F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
    intro w₀
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hgl₀ := hglue α₀ (boundaryS1ToD2 w₀)
    have hzF₀_UF : zF₀ ∈ UF := hgl₀.1
    have hFG₀ : F zF₀ = G zG₀ := hgl₀.2
    have hzG₀_mod : zG₀ ∈ modelPuncturedTorus4D :=
      ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_mod
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    -- Local chart & inverse `Φ = phG.symm ∘ e ∘ F`:
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hFG₀]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hFG₀]; exact phG.left_inv hzG₀_ph
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ zF₀) := by
      have hfd_F : Function.Bijective (fderiv ℝ (e ∘ F) zF₀) := by
        simpa [e, hFG₀] using hF_bij zF₀ hzF₀_UF
      have hev : ((e ∘ G) ∘ Φ) =ᶠ[𝓝 zF₀] (e ∘ F) := by
        filter_upwards [hfF_cd.continuousAt.preimage_mem_nhds
          (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))] with z hz
        exact phG.right_inv hz
      have hcomp : (LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ Φ zF₀) = fderiv ℝ (e ∘ F) zF₀ := by
        rw [← hev.fderiv_eq]
        have h1 := hLG_st.hasFDerivAt
        rw [← hΦ0] at h1
        exact ((h1.comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
      have hEq : fderiv ℝ Φ zF₀ = (LG.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ F) zF₀) := by
        apply ContinuousLinearMap.ext; intro v
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LG.symm (L v)) hcomp
        simpa using this
      rw [hEq]; exact LG.symm.bijective.comp hfd_F
    -- Smooth functions `q := r2bTorusQ ∘ Φ` and `n := ‖r2bTorusUnpackV ∘ Φ‖²`:
    have hQ_cdG : ContDiffAt ℝ ∞ r2bTorusQ zG₀ := by
      have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta zG₀ := by
        unfold r2bTorusUnpackTheta
        exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.1).inv (norm_ne_zero_iff.mpr hzG₀_dom.1)).smul
          euc4FstCLM.contDiff.contDiffAt
      have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi zG₀ := by
        unfold r2bTorusUnpackPhi
        exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.2).inv (norm_ne_zero_iff.mpr hzG₀_dom.2)).smul
          euc4SndCLM.contDiff.contDiffAt
      exact ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    have hN_cdG : ContDiffAt ℝ ∞ (fun z => ‖r2bTorusUnpackV z‖ ^ 2) zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp _
        (contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom))
    let q : Euc4 → ℝ := r2bTorusQ ∘ Φ
    let n : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (Φ z)‖ ^ 2
    have hq_cd : ContDiffAt ℝ ∞ q zF₀ := (hΦ0.symm ▸ hQ_cdG).comp zF₀ hΦ_cd
    have hn_cd : ContDiffAt ℝ ∞ n zF₀ := (hΦ0.symm ▸ hN_cdG).comp zF₀ hΦ_cd
    have hq_st : HasStrictFDerivAt q (fderiv ℝ q zF₀) zF₀ := hq_cd.hasStrictFDerivAt (by simp)
    have hn_st : HasStrictFDerivAt n (fderiv ℝ n zF₀) zF₀ := hn_cd.hasStrictFDerivAt (by simp)
    -- Eventual `G (Φ z) = F z` and `Φ z ∈ thickening r_G modelPuncturedTorus4D ∩ r2bTorusUnpackDom`:
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀,
        z ∈ UF ∧ Φ z ∈ UG ∧ Φ z ∈ Metric.thickening r_G modelPuncturedTorus4D ∧
        Φ z ∈ r2bTorusUnpackDom ∧ G (Φ z) = F z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ Metric.thickening r_G modelPuncturedTorus4D :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_mod))
      have h5 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ r2bTorusUnpackDom :=
        hΦ_cd.continuousAt.preimage_mem_nhds (r2bTorusUnpackDom_isOpen.mem_nhds (hΦ0.symm ▸ hzG₀_dom))
      have h6 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5, h6] with z h1z h2z h3z h4z h5z h6z
      refine ⟨h1z, hrG_sub h4z, h4z, h5z, e.injOn h6z h2z (phG.right_inv h3z)⟩
    -- Compute directional derivatives of `q` and `n` along the 4 basis vectors at `zF₀`:
    -- Helper: if `γ 0 = zF₀`, `HasDerivAt γ v 0`, and `F (γ r) = G (torusThickMap θ φ (v_r))` near `0`!
    have hΦ_eq_on_seam : ∀ᶠ z in 𝓝 zF₀,
        ∀ (α : BoundaryS1) (v : ClosedD2), z = euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) →
          Φ z = torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 := by
      filter_upwards [hΦ_ev] with z hz α v hEq
      have hFG : G (Φ z) = G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1) :=
        hz.2.2.2.2.trans (hEq ▸ (hglue α v).2)
      have hmem_m : torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam α).1, v), ⟨le_of_eq (seamParam α).2.symm, trivial⟩, rfl⟩
      exact hrG_inj hz.2.2.1 (Metric.self_subset_thickening hrG0 _ hmem_m) hFG
    -- (a) `v = (0, w₀)`: radial in `v`, along `r ↦ (u_s, (1 - r) • w₀)` (`r ∈ [0, 1]`):
    have hdq_w0 : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 0 ∧
        fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 2 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, -w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => ((u_s : Euc 2), (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (by simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const w₀.1)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hq_ev_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), q (γ r) = 1 / 16 ∧ n (γ r) = (1 - r) ^ 2 := by
        have hmem := (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγ0.symm ▸ hΦ_eq_on_seam)
        filter_upwards [hmem, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hΦr := hr α₀ vc rfl
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, hv_eq, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        constructor
        · dsimp only [q]; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact hseam
        · dsimp only [n]; rw [hΦr, hv_eq]
          change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hq_hd := (hγ0.symm ▸ (hq_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
      have hn_hd := (hγ0.symm ▸ (hn_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
      have hq_0 : HasDerivWithinAt (q ∘ γ) 0 (Set.Ioi 0) 0 :=
        (hasDerivWithinAt_const 0 (Set.Ioi 0) (1 / 16 : ℝ)).congr_of_eventuallyEq
          (hq_ev_r.mono fun r hr => hr.1) (by
            dsimp only [Function.comp_apply, q]; rw [hγ0, hΦ0]
            obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
            simp only [r2bTorusQ, hθ, hφ]; exact hseam)
      have hn_0 : HasDerivWithinAt (n ∘ γ) (-2) (Set.Ioi 0) 0 := by
        have hsq : HasDerivAt (fun r : ℝ => (1 - r) ^ 2) (-2) 0 := by
          have := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2)
          simpa using this
        exact hsq.hasDerivWithinAt.congr_of_eventuallyEq (hq_ev_r.mono fun r hr => hr.2) (by
          dsimp only [Function.comp_apply, n]; rw [hγ0, hΦ0]
          obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          rw [hv, norm_eq_one_of_boundaryS1 w₀]; norm_num)
      have hq_eq := hq_hd.hasDerivWithinAt.unique (uniqueDiffWithinAt_Ioi 0) hq_0
      have hn_eq := hn_hd.hasDerivWithinAt.unique (uniqueDiffWithinAt_Ioi 0) hn_0
      have hneg : euc2ProdToEuc4 (0, -w₀.1) = -euc2ProdToEuc4 (0, w₀.1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hneg, map_neg] at hq_eq hn_eq
      exact ⟨by linarith, by linarith⟩
    -- (b) `v = (0, rotAngle2D (π/2) w₀)`: tangent to `S¹_v`, `q` and `n` constant!
    let w_perp : Euc 2 := rotAngle2D (Real.pi / 2) w₀.1
    have hdq_wperp : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w_perp)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, rotAngle2D r w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, w_perp)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r w₀.1) w_perp 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r w₀.1) i) (fun i => w_perp i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_
            fin_cases i
            · have := ((Real.hasDerivAt_cos 0).mul_const (w₀.1 0)).sub ((Real.hasDerivAt_sin 0).mul_const (w₀.1 1))
              convert this using 1; simp [rotAngle2D, w_perp, Real.cos_pi_div_two, Real.sin_pi_div_two]
            · have := ((Real.hasDerivAt_sin 0).mul_const (w₀.1 0)).add ((Real.hasDerivAt_cos 0).mul_const (w₀.1 1))
              convert this using 1; simp [rotAngle2D, w_perp, Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u_s).prodMk hrot_hd)
      have hq_ev_r : ∀ᶠ r in 𝓝 (0 : ℝ), q (γ r) = 1 / 16 := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_eq_on_seam)] with r hr
        have hvn : ‖rotAngle2D r w₀.1‖ = 1 := by rw [norm_rotAngle2D, norm_eq_one_of_boundaryS1]
        let vc : ClosedD2 := ⟨rotAngle2D r w₀.1, mem_closedBall_zero_iff.mpr hvn.le⟩
        have hΦr := hr α₀ vc rfl
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact hseam
      have hq_hd := (hγ0.symm ▸ (hq_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
      exact hq_hd.unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hq_ev_r)
    -- (c) `v = (e_tan, 0)`: tangent to the seam circle `u_c + δ_c • rotAngle2D r e_rad`, `q = 1/16` identically!
    have hdq_etan : fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_tan, 0)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_c + δ_c • rotAngle2D r e_rad, w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, u_s, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (δ_c • e_tan, 0)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r e_rad) e_tan 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r e_rad) i) (fun i => e_tan i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_
            fin_cases i
            · have := ((Real.hasDerivAt_cos 0).mul_const (e_rad 0)).sub ((Real.hasDerivAt_sin 0).mul_const (e_rad 1))
              convert this using 1; simp [rotAngle2D, e_tan, Real.cos_pi_div_two, Real.sin_pi_div_two]
            · have := ((Real.hasDerivAt_sin 0).mul_const (e_rad 0)).add ((Real.hasDerivAt_cos 0).mul_const (e_rad 1))
              convert this using 1; simp [rotAngle2D, e_tan, Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hrot_hd.const_smul δ_c).const_add u_c).prodMk (hasDerivAt_const (0 : ℝ) w₀.1))
      have hq_ev_r : ∀ᶠ r in 𝓝 (0 : ℝ), q (γ r) = 1 / 16 := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_eq_on_seam)] with r hr
        let αr : BoundaryS1 := ⟨rotAngle2D r e_rad, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, herad]⟩
        have hΦr := hr αr (boundaryS1ToD2 w₀) rfl
        obtain ⟨_, _, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap
          (θ := (seamParam αr).1.1) (φ := (seamParam αr).1.2) hw₀0 hw₀1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact (seamParam αr).2
      have hq_hd := (hγ0.symm ▸ (hq_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
      have h0 := hq_hd.unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hq_ev_r)
      have hsm : euc2ProdToEuc4 (δ_c • e_tan, (0 : Euc 2)) = δ_c • euc2ProdToEuc4 (e_tan, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsm, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδc0.ne'
    -- (d) Show `fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)) < 0` strictly!
    let a_val : ℝ := -(fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)))
    let b_val : ℝ := fderiv ℝ n zF₀ (euc2ProdToEuc4 (e_rad, 0))
    have ha_ne : fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)) ≠ 0 := by
      intro h0
      -- Since `{e_rad, e_tan}` spans `Euc 2` and `{w₀, w_perp}` spans `Euc 2`, `fderiv ℝ q zF₀ = 0`!
      have hspan2 (u : Euc 2) (hu : ‖u‖ = 1) (x : Euc 2) :
          x = (inner ℝ x u) • u + (inner ℝ x (rotAngle2D (Real.pi / 2) u)) • rotAngle2D (Real.pi / 2) u := by
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        ext i; fin_cases i <;>
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> nlinarith
      have hq_zero : fderiv ℝ q zF₀ = 0 := by
        ext z
        have hdecomp : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
        rw [hdecomp, hspan2 e_rad herad (euc4ToEuc2Prod z).1,
          hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
        have hsplit : euc2ProdToEuc4
            (inner ℝ (euc4ToEuc2Prod z).1 e_rad • e_rad + inner ℝ (euc4ToEuc2Prod z).1 e_tan • e_tan,
             inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • w₀.1 + inner ℝ (euc4ToEuc2Prod z).2 w_perp • w_perp) =
            inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
            inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
            inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
            inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
        change fderiv ℝ q zF₀ _ = 0
        rw [hsplit]
        simp only [map_add, map_smul, h0, hdq_etan, hdq_w0.1, hdq_wperp, smul_zero, add_zero]
      have hchain : fderiv ℝ q zF₀ = (fderiv ℝ r2bTorusQ zG₀).comp (fderiv ℝ Φ zF₀) := by
        have h1 : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ zG₀) (Φ zF₀) :=
          hΦ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain] at hq_zero
      apply bdyV2_r2bTorusQ_fderiv_ne_zero hseam
      ext v; obtain ⟨u, rfl⟩ := hΦ_bij.2 v
      exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L u) hq_zero
    have ha_pos : 0 < a_val := by
      -- Along `γ_M(r) = (u_s + r • e_rad, (1 - M * r) • w₀)` (`M = |b_val| + 2`), `n < 1`, so `houtside` forces `q < 1/16`!
      let M_sl : ℝ := |b_val| + 2
      have hMpos : 0 < M_sl := by positivity
      let γM : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s + r • e_rad, (1 - M_sl * r) • w₀.1)
      have hγM0 : γM 0 = zF₀ := by simp [γM, zF₀]
      have hγM_hd : HasDerivAt γM (euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => u_s + r • e_rad) e_rad 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_rad).const_add u_s
        have h2 : HasDerivAt (fun r : ℝ => (1 - M_sl * r) • w₀.1) ((-M_sl) • w₀.1) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_mul M_sl).const_sub (1 : ℝ)).smul_const w₀.1
          convert this using 1; simp
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk h2)
      have hsplitM : euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1) =
          euc2ProdToEuc4 (e_rad, 0) + (-M_sl) • euc2ProdToEuc4 (0, w₀.1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hqM_hd : HasDerivAt (q ∘ γM) (-a_val) 0 := by
        have hc := (hγM0.symm ▸ (hq_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγM_hd
        rw [hsplitM, map_add, map_smul, hdq_w0.1, smul_zero, add_zero] at hc
        simpa [a_val] using hc
      have hnM_hd : HasDerivAt (n ∘ γM) (b_val - 2 * M_sl) 0 := by
        have hc := (hγM0.symm ▸ (hn_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγM_hd
        rw [hsplitM, map_add, map_smul, hdq_w0.2, smul_eq_mul] at hc
        convert hc using 1; ring
      have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), n (γM r) < 1 := by
        have hslope_neg : b_val - 2 * M_sl < 0 := by
          dsimp only [M_sl]; linarith [(abs_le.mp le_rfl).2]
        have ho := (Asymptotics.isLittleO_iff.mp hnM_hd.isLittleO)
          (show 0 < -(b_val - 2 * M_sl) / 2 by linarith)
        filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
        have hn0 : n (γM 0) = 1 := by
          dsimp only [n]; rw [hγM0, hΦ0]
          obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          rw [hv, norm_eq_one_of_boundaryS1 w₀]; norm_num
        simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
        have := (abs_le.mp hr).2
        nlinarith
      have hqM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), q (γM r) < 1 / 16 := by
        have hmem := (hγM_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγM0.symm ▸ hΦ_ev)
        filter_upwards [hmem, hnM_lt, Ioo_mem_nhdsGT (lt_min htmax0 (inv_pos.mpr hMpos))] with r hr hnr ⟨hr0, hr1⟩
        have hr_le_tmax : r ≤ t_max := hr1.le.trans (min_le_left _ _)
        have hMr_lt1 : M_sl * r < 1 := by
          have : r < M_sl⁻¹ := lt_of_lt_of_le hr1 (min_le_right _ _)
          exact (lt_inv_iff₀' hMpos).mp this
        let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
        have hγ_eq : γM r = euc2ProdToEuc4 (u_c + (δ_c + r) • e_rad, vc.1) := by
          dsimp only [γM, u_s, vc]; rw [add_smul, add_assoc]
        have hout := (houtside r hr0 hr_le_tmax vc).2
        rw [← hγ_eq, ← hr.2.2.2.2] at hout
        by_contra hge; push Not at hge
        have hdom := hr.2.2.2.1
        have hv_le1 : ‖r2bTorusUnpackV (Φ (γM r))‖ ≤ 1 := by
          dsimp only [n] at hnr; nlinarith [norm_nonneg (r2bTorusUnpackV (Φ (γM r)))]
        have hth1 : ‖r2bTorusUnpackTheta (Φ (γM r))‖ = 1 := by
          unfold r2bTorusUnpackTheta
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.1)]
        have hph1 : ‖r2bTorusUnpackPhi (Φ (γM r))‖ = 1 := by
          unfold r2bTorusUnpackPhi
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.2)]
        refine hout ⟨Φ (γM r), ?_, rfl⟩
        refine ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hth1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hph1⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hv_le1⟩), ⟨hge, trivial⟩, r2bTorusUnpack_reconstruct hdom⟩
      have ha_nn : 0 ≤ a_val := by
        by_contra hlt; push Not at hlt
        have ho := (Asymptotics.isLittleO_iff.mp hqM_hd.isLittleO) (show 0 < -a_val / 2 by linarith)
        have hcomb := (ho.filter_mono nhdsWithin_le_nhds).and (hqM_lt.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r))
        obtain ⟨r, hr, hqr, hr0⟩ := hcomb.exists
        have hq0 : q (γM 0) = 1 / 16 := by
          dsimp only [q]; rw [hγM0, hΦ0]
          obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          simp only [r2bTorusQ, hθ, hφ]; exact hseam
        simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
        have := (abs_le.mp hr).1
        nlinarith
      exact lt_of_le_of_ne ha_nn (fun h0 => ha_ne (by dsimp only [a_val] at h0; linarith))
    -- (e) Apply `HasStrictFDerivAt` on a uniform neighborhood of `zF₀`!
    let η_err : ℝ := min (1 / 4) (a_val / (4 * (|b_val| + 2)))
    have hη_pos : 0 < η_err := lt_min (by norm_num) (by positivity)
    have hη_4 : η_err ≤ 1 / 4 := min_le_left _ _
    have hη_a : η_err ≤ a_val / (4 * (|b_val| + 2)) := min_le_right _ _
    have hq_o := (Asymptotics.isLittleO_iff.mp hq_st.isLittleO) hη_pos
    have hn_o := (Asymptotics.isLittleO_iff.mp hn_st.isLittleO) hη_pos
    have hprod_ev : ∀ᶠ p : Euc4 × Euc4 in 𝓝 (zF₀, zF₀),
        ‖q p.1 - q p.2 - fderiv ℝ q zF₀ (p.1 - p.2)‖ ≤ η_err * ‖p.1 - p.2‖ ∧
        ‖n p.1 - n p.2 - fderiv ℝ n zF₀ (p.1 - p.2)‖ ≤ η_err * ‖p.1 - p.2‖ :=
      hq_o.and hn_o
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hprod_ev
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hprod_ev
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.mem_nhds_iff.mp (hΦ_ev.and (hΦ_eq_on_seam.and (hp1.and hp2)))
    -- Also require `fderiv ℝ q zF₀ (0, w.1) = 0` and `fderiv ℝ n zF₀ (0, w.1) ≥ 3/2` for `w` close to `w₀`:
    have hw_cont : Continuous (fun w : BoundaryS1 => fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1))) :=
      (fderiv ℝ n zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    have hqn_w : Continuous (fun w : BoundaryS1 => |fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w.1))|) :=
      ((fderiv ℝ q zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))).abs
    obtain ⟨r_w1, hrw10, hrw1_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hw_cont) w₀ (by
      change (3 / 2 : ℝ) < fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w₀.1)); linarith [hdq_w0.2])
    let r_w : ℝ := min r_w1 (r_b / 4)
    let t_w : ℝ := min t_max (r_b / 4)
    let ε_w : ℝ := r_b / 4
    refine ⟨r_w, t_w, ε_w, lt_min hrw10 (by positivity), lt_min htmax0 (by positivity), min_le_left _ _, by positivity,
      fun w hw t ht0 ht_le s hs0 hs_le => ?_⟩
    let z₁ : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    let z₂ : Euc4 := euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)
    have hdist_z1 : dist z₁ zF₀ < r_b := by
      rw [dist_eq_norm, show z₁ - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by
        ext i; fin_cases i <;> simp [z₁, zF₀, euc2ProdToEuc4]]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w.1 - w₀.1)‖ ^ 2 = ‖w.1 - w₀.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hdw : ‖w.1 - w₀.1‖ < r_b / 4 := (show dist w w₀ < r_b / 4 from hw.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w.1 - w₀.1)), norm_nonneg (w.1 - w₀.1)]
    have hdiff_eq : z₂ - z₁ = euc2ProdToEuc4 (t • e_rad, s • w.1) := by
      ext i; fin_cases i <;> simp [z₁, z₂, euc2ProdToEuc4] <;> ring
    have hdiff_norm : ‖z₂ - z₁‖ ≤ t + s := by
      rw [hdiff_eq]
      have hsq : ‖euc2ProdToEuc4 (t • e_rad, s • w.1)‖ ^ 2 = t ^ 2 + s ^ 2 := by
        have h1 : ‖t • e_rad‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0, herad, mul_one]
        have h2 : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs1 := EuclideanSpace.norm_sq_eq (t • e_rad)
        have hs2 := EuclideanSpace.norm_sq_eq (s • w.1)
        rw [h1, Fin.sum_univ_two] at hs1; rw [h2, Fin.sum_univ_two] at hs2
        simp only [euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] at hs1 hs2 ⊢
        linarith
      nlinarith [norm_nonneg (euc2ProdToEuc4 (t • e_rad, s • w.1))]
    have hdist_z2 : dist z₂ zF₀ < r_b := by
      have htri := dist_triangle z₂ z₁ zF₀
      have ht4 : t ≤ r_b / 4 := ht_le.trans (min_le_right _ _)
      have hs4 : s ≤ r_b / 4 := hs_le
      rw [dist_eq_norm] at htri
      linarith
    have hz₁_pr := hrb_sub hdist_z1
    have hz₂_pr := hrb_sub hdist_z2
    refine ⟨hz₂_pr.1.1, fun hmem_G => ?_⟩
    -- Unpack `Φ z₂ ∈ modelPuncturedTorus4D` via `hrG_inj`:
    rcases hmem_G with ⟨z_m, hzm_mod, hEq_m⟩
    have hΦ2_eq : Φ z₂ = z_m := hrG_inj hz₂_pr.1.2.2.1 (Metric.self_subset_thickening hrG0 _ hzm_mod)
      (hz₂_pr.1.2.2.2.2.trans hEq_m.symm)
    -- Hence `q z₂ ≥ 1/16` AND `n z₂ ≤ 1`:
    have hq2_ge : 1 / 16 ≤ q z₂ := by
      dsimp only [q]; rw [hΦ2_eq]
      rcases hzm_mod with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, _⟩, rfl⟩
      have hv0 : -4 < v.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      have hv1 : -4 < v.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      simp only [r2bTorusQ, hθ, hφ]; exact hQ
    have hn2_le : n z₂ ≤ 1 := by
      dsimp only [n]; rw [hΦ2_eq]
      rcases hzm_mod with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
      have hv0 : -4 < v.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      have hv1 : -4 < v.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      rw [hv]; have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      nlinarith [norm_nonneg v.1]
    -- Compute `q z₁ = 1/16`, `n z₁ = 1`, and `fderiv ℝ q zF₀ (0, w.1) = 0`:
    have hΦ1 : Φ z₁ = torusThickMap θ_s.1 φ_s.1 w.1 := hz₁_pr.2.1 α₀ (boundaryS1ToD2 w) rfl
    have hw0' : -4 < w.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
      linarith [(abs_le.mp this).1]
    have hw1' : -4 < w.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
      linarith [(abs_le.mp this).1]
    obtain ⟨_, hv1_eq, hθ1_eq, hφ1_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0' hw1'
    have hq1 : q z₁ = 1 / 16 := by dsimp only [q]; rw [hΦ1]; simp only [r2bTorusQ, hθ1_eq, hφ1_eq]; exact hseam
    have hn1 : n z₁ = 1 := by dsimp only [n]; rw [hΦ1, hv1_eq, norm_eq_one_of_boundaryS1 w]; norm_num
    -- `fderiv ℝ q zF₀ (0, w.1) = 0` for EVERY `w : BoundaryS1` (since `{w₀, w_perp}` spans `Euc 2`!)
    have hdq_w : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w.1)) = 0 := by
      have hsq : w₀.1 0 ^ 2 + w₀.1 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq w₀.1
        rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 w₀, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hsp : w.1 = (inner ℝ w.1 w₀.1) • w₀.1 + (inner ℝ w.1 w_perp) • w_perp := by
        ext i; fin_cases i <;>
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> nlinarith
      have hlin : euc2ProdToEuc4 (0, w.1) =
          (inner ℝ w.1 w₀.1) • euc2ProdToEuc4 (0, w₀.1) + (inner ℝ w.1 w_perp) • euc2ProdToEuc4 (0, w_perp) := by
        rw [hsp]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hlin, map_add, map_smul, map_smul, hdq_w0.1, hdq_wperp, smul_zero, smul_zero, add_zero]
    have hdn_w : (3 / 2 : ℝ) < fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1)) :=
      hrw1_sub (hw.trans_le (min_le_left _ _))
    have hpair := hp12 hz₂_pr.2.2.1 hz₁_pr.2.2.2
    have hdiff_split : z₂ - z₁ = t • euc2ProdToEuc4 (e_rad, 0) + s • euc2ProdToEuc4 (0, w.1) := by
      rw [hdiff_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hq_lin : fderiv ℝ q zF₀ (z₂ - z₁) = -a_val * t := by
      rw [hdiff_split, map_add, map_smul, map_smul, hdq_w, smul_zero, add_zero, smul_eq_mul]
      dsimp only [a_val]; ring
    have hn_lin : fderiv ℝ n zF₀ (z₂ - z₁) = b_val * t + s * fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1)) := by
      rw [hdiff_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [b_val]; ring
    have hq_est : q z₂ - 1 / 16 ≤ -a_val * t + η_err * (t + s) := by
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair.1)).2
      rw [hq1, hq_lin] at h1
      nlinarith [hdiff_norm]
    have hn_est : b_val * t + (3 / 2 : ℝ) * s - η_err * (t + s) ≤ n z₂ - 1 := by
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair.2)).1
      rw [hn1, hn_lin] at h1
      nlinarith [hdiff_norm, hs0, hdn_w]
    -- Two cases: `t ≤ s / (|b_val| + 1)` gives `n z₂ > 1`; `t > s / (|b_val| + 1)` gives `q z₂ < 1/16`!
    by_cases hcase : t ≤ s / (|b_val| + 1)
    · have hbt : -|b_val| * t ≤ b_val * t := by
        have := (abs_le.mp le_rfl).1; nlinarith [ht0]
      have hbt2 : |b_val| * t ≤ s * (|b_val| / (|b_val| + 1)) := by
        have := mul_le_mul_of_nonneg_left hcase (abs_nonneg b_val)
        linarith [show |b_val| * (s / (|b_val| + 1)) = s * (|b_val| / (|b_val| + 1)) by ring]
      have hfrac : |b_val| / (|b_val| + 1) ≤ 1 :=
        (div_le_one (by positivity : 0 < |b_val| + 1)).mpr (by linarith)
      have hts : t ≤ s := hcase.trans ((div_le_self hs0.le (by linarith [abs_nonneg b_val])))
      nlinarith [hη_4, hn_est, hn2_le]
    · push Not at hcase
      have hts : s < (|b_val| + 1) * t := (div_lt_iff₀ (by positivity : 0 < |b_val| + 1)).mp hcase
      have ht_pos : 0 < t := lt_trans (by positivity) hcase
      have hsum : t + s < (|b_val| + 2) * t := by linarith
      have hη_mul : η_err * (t + s) ≤ (a_val / 4) * t := by
        have h1 : η_err * (t + s) ≤ (a_val / (4 * (|b_val| + 2))) * ((|b_val| + 2) * t) :=
          mul_le_mul hη_a hsum.le (by linarith) (by positivity)
        have h2 : (a_val / (4 * (|b_val| + 2))) * ((|b_val| + 2) * t) = (a_val / 4) * t := by
          field_simp [show (|b_val| + 2 : ℝ) ≠ 0 by positivity]
        linarith
      linarith [hq_est, hq2_ge]
  -- Compactness of `BoundaryS1` gives uniform `t₀, ε₀ > 0`!
  choose r_w t_w ε_w hrw0 htw0 htw_le hεw0 hloc_w using hloc
  obtain ⟨fs, hfs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun w₀ : BoundaryS1 => Metric.ball w₀ (r_w w₀)) (fun _ => Metric.isOpen_ball)
    (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hrw0 w)⟩)
  have hfs_ne : fs.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ basePointS1)) with ⟨w₀, hw₀, _⟩
    exact ⟨w₀, hw₀⟩
  let t₀ : ℝ := (fs.image t_w).min' (hfs_ne.image t_w)
  let ε₀ : ℝ := (fs.image ε_w).min' (hfs_ne.image ε_w)
  have ht0_pos : 0 < t₀ := by
    dsimp only [t₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact htw0 w₀
  have hε0_pos : 0 < ε₀ := by
    dsimp only [ε₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact hεw0 w₀
  have ht0_le_tmax : t₀ ≤ t_max := by
    rcases hfs_ne with ⟨w₀, hw₀⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)).trans (htw_le w₀)
  refine ⟨t₀, ε₀, ht0_pos, ht0_le_tmax, hε0_pos, fun t ht0 ht_le s hs0 hs_le w => ?_⟩
  rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ w)) with ⟨w₀, hw₀, hww₀⟩
  exact hloc_w w₀ w (Metric.mem_ball.mp hww₀) t ht0
    (ht_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)))
    s hs0 (hs_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_w hw₀)))

set_option maxHeartbeats 1200000 in
/-- **Reusable Seam Normal-Fiber Homotopy Avoiding BOTH Base and Torus (`bdyV2_seam_normal_homotopy_clear`)**:
At ANY seam point `u_s = u_c + δ_c • α₀` (`(θ_s, φ_s) = seamParam α₀`) where `F(u_s, v) = G(torusThickMap θ_s φ_s v)`
for `‖v‖ ≤ 1`, produces `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a continuous homotopy
`H : C(unitInterval × BoundaryS1, M)` connecting `G(torusThickMap θ_s φ_s ((1+ε)•w))` (`t = 0`) to
`F(u_s, (1+ε)•w)` (`t = 1`) that stays inside `U_shell` and avoids **ALL of `K_avoid ∪ F '' K_ret ∪ G '' modelPuncturedTorus4D`**!
Because `d/ds|_{s=0} Φ(u_s, (1+s)•w) = d/ds|_{s=0} torusThickMap θ_s φ_s ((1+s)•w)`, the straight-line
homotopy in `G`-coordinates has BOTH `‖v_G‖ = 1 + ε + o(ε) > 1` AND `‖v_F‖ = 1 + ε + o(ε) > 1`! -/
theorem bdyV2_seam_normal_homotopy_clear
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    (hF_dom : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_s : Euc 2} {θ_s φ_s : BoundaryS1} (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry)
    (hu_s_mem : u_s ∈ A_ret)
    (hmatch : ∀ v : ClosedD2, F (euc2ProdToEuc4 (u_s, v.1)) = G (torusThickMap θ_s.1 φ_s.1 v.1))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSeam_ok : ∀ w : BoundaryS1, F (euc2ProdToEuc4 (u_s, w.1)) ∉ K_avoid ∧ F (euc2ProdToEuc4 (u_s, w.1)) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ w : BoundaryS1, H (0, w) = G (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1))) ∧
          (∀ w : BoundaryS1, H (1, w) = F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) ∧
          Disjoint (Set.range H)
            (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∪
              G '' modelPuncturedTorus4D) ∧
          Set.range H ⊆ U_shell := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hF_dom hF_cd hF_bij hF_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let V_F : Set Euc4 := Metric.thickening r_F K_ret
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  -- Global canonical transition map `Φ_glob : Euc4 → Euc4` (unique on `V_G` by `hrG_inj`!):
  let Φ_glob : Euc4 → Euc4 := fun z =>
    if h : ∃ y ∈ V_G, G y = F z then Classical.choose h else 0
  have hΦ_glob_eq : ∀ z y, y ∈ V_G → G y = F z → Φ_glob z = y := fun z y hy hEq => by
    have hex : ∃ y' ∈ V_G, G y' = F z := ⟨y, hy, hEq⟩
    dsimp only [Φ_glob]; split_ifs with h
    · exact hrG_inj (Classical.choose_spec h).1 hy ((Classical.choose_spec h).2.trans hEq.symm)
    · exact absurd hex h
  -- Local analysis around each `w₀ ∈ BoundaryS1`:
  have hloc : ∀ w₀ : BoundaryS1,
      ∃ (r_w ε_w : ℝ), 0 < r_w ∧ 0 < ε_w ∧
        (∀ w : BoundaryS1, dist w w₀ < r_w → ∀ s : ℝ, 0 < s → s ≤ ε_w →
          ContinuousAt Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∧
          Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∈ V_G ∧
          G (Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1))) = F (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∧
          ∀ t : unitInterval,
            let zt := (1 - (t : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + s) • w.1) +
              (t : ℝ) • Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1))
            zt ∈ V_G ∧
            G zt ∉ K_avoid ∧ G zt ∈ U_shell ∧
            G zt ∉ F '' K_ret ∧ G zt ∉ G '' modelPuncturedTorus4D) := by
    intro w₀
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hzF₀_K : zF₀ ∈ K_ret := ⟨(u_s, w₀.1), ⟨hu_s_mem, sphere_subset_closedBall w₀.2⟩, rfl⟩
    have hzF₀_UF : zF₀ ∈ UF := hF_dom hzF₀_K
    have hzG₀_M : zG₀ ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_M
    have hFG₀ : F zF₀ = G zG₀ := hmatch (boundaryS1ToD2 w₀)
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) zF₀).toLinearMap (by simpa [e, hFG₀] using hF_bij zF₀ hzF₀_UF)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt (by simp)
    have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) zF₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) zF₀ := by ext v; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    have hzF₀_ph : zF₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    let Ψ : Euc4 → Euc4 := fun z => phF.symm (e (G z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hFG₀]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ zG₀ :=
      ((by rw [← hFG₀]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phF.symm (e (G zG₀)))).comp zG₀ hfG_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hFG₀]; exact phG.left_inv hzG₀_ph
    have hΨ0 : Ψ zG₀ = zF₀ := by dsimp only [Ψ]; rw [← hFG₀]; exact phF.left_inv hzF₀_ph
    -- Eventual `Φ_glob = Φ` near `zF₀`, and `F (Ψ z) = G z` near `zG₀`:
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀, z ∈ UF ∧ Φ z ∈ V_G ∧ G (Φ z) = F z ∧ Φ_glob z = Φ z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ V_G :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_M))
      have h5 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5] with z h1z h2z h3z h4z h5z
      have hGF : G (Φ z) = F z := e.injOn h5z h2z (phG.right_inv h3z)
      exact ⟨h1z, h4z, hGF, hΦ_glob_eq z (Φ z) h4z hGF⟩
    have hΨ_ev : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G ∧ z ∈ r2bTorusUnpackDom ∧ Ψ z ∈ V_F ∧ F (Ψ z) = G z ∧
        G z ∉ K_avoid ∧ G z ∈ U_shell := by
      have h1 : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G := Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrG0 _ hzG₀_M)
      have h2 : ∀ᶠ z in 𝓝 zG₀, z ∈ r2bTorusUnpackDom := r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom
      have h3 : ∀ᶠ z in 𝓝 zG₀, Ψ z ∈ V_F :=
        hΨ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΨ0.symm ▸ Metric.self_subset_thickening hrF0 _ hzF₀_K))
      have h4 : ∀ᶠ z in 𝓝 zG₀, G z ∈ e.source :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds (e.open_source.mem_nhds hG0_src)
      have h5 : ∀ᶠ z in 𝓝 zG₀, e (G z) ∈ phF.target :=
        hfG_cd.continuousAt.preimage_mem_nhds (phF.open_target.mem_nhds (by change e (G zG₀) ∈ phF.target; rw [← hFG₀]; exact phF.map_source hzF₀_ph))
      have h6 : ∀ᶠ z in 𝓝 zG₀, F (Ψ z) ∈ e.source :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hΨ0.symm ▸ hzF₀_UF))).comp hΨ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (Ψ zG₀) ∈ e.source; rw [hΨ0, hFG₀]; exact hG0_src))
      have h7 : ∀ᶠ z in 𝓝 zG₀, G z ∈ U_shell ∩ K_avoidᶜ :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds
          ((hU_open.inter hK_cl.isOpen_compl).mem_nhds ⟨hFG₀ ▸ (hSeam_ok w₀).2, hFG₀ ▸ (hSeam_ok w₀).1⟩)
      filter_upwards [h1, h2, h3, h4, h5, h6, h7] with z h1z h2z h3z h4z h5z h6z h7z
      exact ⟨h1z, h2z, h3z, e.injOn h6z h4z (phF.right_inv h5z), h7z.2, h7z.1⟩
    -- Smooth normal-squared functions `nG z = ‖r2bTorusUnpackV z‖²` and `nF z = ‖euc4SndCLM (Ψ z)‖²`:
    let nG : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV z‖ ^ 2
    let nF : Euc4 → ℝ := fun z => ‖euc4SndCLM (Ψ z)‖ ^ 2
    have hnG_cd : ContDiffAt ℝ ∞ nG zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀
        (contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom))
    have hnF_cd : ContDiffAt ℝ ∞ nF zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀ (euc4SndCLM.contDiff.contDiffAt.comp zG₀ hΨ_cd)
    -- Compute `dΦ_{zF₀}(0, w) = d(torusThickMap θ_s φ_s)(w)` for EVERY `w : Euc 2`!
    -- Indeed, `Φ(u_s, v) = torusThickMap θ_s φ_s v` for all `v` near `w₀` with `‖v‖ ≤ 1`!
    let v_tor : Euc 2 → Euc4 := fun v => euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ_s.1, ((1 / 4 : ℝ) * v 1) • φ_s.1)
    have htor_eq : ∀ v : Euc 2, torusThickMap θ_s.1 φ_s.1 v = torusThickMap θ_s.1 φ_s.1 0 + v_tor v := fun v => by
      ext i; fin_cases i <;> simp [torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
    have hvtor_add : ∀ v₁ v₂ : Euc 2, v_tor (v₁ + v₂) = v_tor v₁ + v_tor v₂ := fun v₁ v₂ => by
      ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring
    have hvtor_smul : ∀ (c : ℝ) (v : Euc 2), v_tor (c • v) = c • v_tor v := fun c v => by
      ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring
    have hdΦ_eq : fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w₀.1)) = v_tor w₀.1 := by
      let γF : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      let γG : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγF0 : γF 0 = zF₀ := by simp [γF, zF₀]
      have hγF_hd : HasDerivAt γF (-euc2ProdToEuc4 (0, w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => (u_s, (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (by have := ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).smul_const w₀.1; convert this using 1; simp)
        have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        convert h2 using 1; ext i; fin_cases i <;> simp
      have hγG_hd : HasDerivAt γG (-v_tor w₀.1) 0 := by
        have hfun : γG = fun r => zG₀ + (-r) • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γG, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        have := (((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor w₀.1)).const_add zG₀
        convert this using 1; simp
      have hev : (Φ ∘ γF) =ᶠ[𝓝[>] (0 : ℝ)] γG := by
        have hm := (hγF_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγF0.symm ▸ hΦ_ev)
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hGeq : G (Φ (γF r)) = G (γG r) := hr.2.2.1.trans (hmatch vc)
        have hM : γG r ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), vc), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
        exact hrG_inj hr.2.1 (Metric.self_subset_thickening hrG0 _ hM) hGeq
      have hd1 := ((hγF0.symm ▸ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγF_hd).hasDerivWithinAt
      have hd2 := hγG_hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        change Φ (γF 0) = γG 0; rw [hγF0, hΦ0]; simp [γG, zG₀])
      have heq := hd1.unique (uniqueDiffWithinAt_Ioi 0) hd2
      rw [map_neg] at heq; exact neg_inj.mp heq
    have hdnG_v : fderiv ℝ nG zG₀ (v_tor w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 + r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (v_tor w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + r • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (v_tor w₀.1)).const_add zG₀
        convert this using 1; simp
      have hev : (nG ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun r => (1 + r) ^ 2 := by
        filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)] with r ⟨hr1, hr2⟩
        have hvn : ‖(1 + r) • w₀.1‖ ≤ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        have hv0 : -4 < ((1 + r) • w₀.1) 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < ((1 + r) • w₀.1) 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, hv_eq, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change ‖r2bTorusUnpackV (γ r)‖ ^ 2 = (1 + r) ^ 2
        rw [hv_eq, norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hd1 := (hγ0.symm ▸ (hnG_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
      have hd2 : HasDerivAt (fun r : ℝ => (1 + r) ^ 2) 2 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).pow 2)
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    have hdnF_v : fderiv ℝ nF zG₀ (v_tor w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (-v_tor w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + (-r) • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        have := (((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor w₀.1)).const_add zG₀
        convert this using 1; simp
      have hev : (nF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun r => (1 - r) ^ 2 := by
        have hm := (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγ0.symm ▸ hΨ_ev)
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hFeq : F (Ψ (γ r)) = F (euc2ProdToEuc4 (u_s, vc.1)) := hr.2.2.2.1.trans (hmatch vc).symm
        have hK : euc2ProdToEuc4 (u_s, vc.1) ∈ K_ret := ⟨(u_s, vc.1), ⟨hu_s_mem, vc.2⟩, rfl⟩
        have hΨeq : Ψ (γ r) = euc2ProdToEuc4 (u_s, vc.1) :=
          hrF_inj hr.2.2.1 (Metric.self_subset_thickening hrF0 _ hK) hFeq
        change ‖euc4SndCLM (Ψ (γ r))‖ ^ 2 = (1 - r) ^ 2
        rw [hΨeq]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, vc.1))).2‖ ^ 2 = (1 - r) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hd1 := ((hγ0.symm ▸ (hnF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun r : ℝ => (1 - r) ^ 2) (-2) (Set.Ioi 0) 0 := by
        simpa using ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2)).hasDerivWithinAt
      have h0eq : (nF ∘ γ) 0 = (1 - (0 : ℝ)) ^ 2 := by
        change ‖euc4SndCLM (Ψ (γ 0))‖ ^ 2 = 1
        rw [hγ0, hΨ0]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
      have heq := hd1.unique (uniqueDiffWithinAt_Ioi 0) (hd2.congr_of_eventuallyEq hev h0eq)
      rw [map_neg] at heq; linarith
    -- Strict-derivative estimates on `Φ`, `nG`, `nF` around `zF₀`, `zG₀`:
    have hΦ_st := hΦ_cd.hasStrictFDerivAt (by simp)
    have hnG_st := hnG_cd.hasStrictFDerivAt (by simp)
    have hnF_st := hnF_cd.hasStrictFDerivAt (by simp)
    let C_d : ℝ := max (‖fderiv ℝ nG zG₀‖) (‖fderiv ℝ nF zG₀‖) + 1
    have hCd_pos : 0 < C_d := by positivity
    let η₁ : ℝ := 1 / (8 * C_d)
    let η₂ : ℝ := 1 / 4
    have hΦ_o := (Asymptotics.isLittleO_iff.mp hΦ_st.isLittleO) (show 0 < η₁ by positivity)
    have hnG_o := (Asymptotics.isLittleO_iff.mp hnG_st.isLittleO) (show 0 < η₂ by positivity)
    have hnF_o := (Asymptotics.isLittleO_iff.mp hnF_st.isLittleO) (show 0 < η₂ by positivity)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hΦ_o hnG_o hnF_o
    obtain ⟨pF1, hpF1, pF2, hpF2, hΦ_pair⟩ := hΦ_o
    obtain ⟨pG1, hpG1, pG2, hpG2, hnG_pair⟩ := hnG_o
    obtain ⟨qG1, hqG1, qG2, hqG2, hnF_pair⟩ := hnF_o
    obtain ⟨r_bF, hrbF0, hrbF_sub⟩ := Metric.mem_nhds_iff.mp (hΦ_ev.and (hpF1.and hpF2))
    obtain ⟨r_bG, hrbG0, hrbG_sub⟩ := Metric.mem_nhds_iff.mp (hΨ_ev.and (hpG1.and (hpG2.and (hqG1.and hqG2))))
    -- Continuity of `w ↦ fderiv ℝ Φ zF₀ (0, w) - v_tor w`, `w ↦ dnG (v_tor w)`, `w ↦ dnF (v_tor w)`:
    have hvtor_c : Continuous v_tor :=
      euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).smul continuous_const).prodMk
          ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).smul continuous_const))
    have hc_diff : Continuous (fun w : BoundaryS1 => ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖) :=
      (((fderiv ℝ Φ zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk continuous_subtype_val))).sub (hvtor_c.comp continuous_subtype_val)).norm
    have hc_nG : Continuous (fun w : BoundaryS1 => fderiv ℝ nG zG₀ (v_tor w.1)) :=
      (fderiv ℝ nG zG₀).continuous.comp (hvtor_c.comp continuous_subtype_val)
    have hc_nF : Continuous (fun w : BoundaryS1 => fderiv ℝ nF zG₀ (v_tor w.1)) :=
      (fderiv ℝ nF zG₀).continuous.comp (hvtor_c.comp continuous_subtype_val)
    have hO_w : IsOpen {w : BoundaryS1 |
        ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ < η₁ ∧
        (3 / 2 : ℝ) < fderiv ℝ nG zG₀ (v_tor w.1) ∧
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor w.1)} :=
      (isOpen_lt hc_diff continuous_const).inter
        ((isOpen_lt continuous_const hc_nG).inter (isOpen_lt continuous_const hc_nF))
    have hw₀_Ow : w₀ ∈ {w : BoundaryS1 |
        ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ < η₁ ∧
        (3 / 2 : ℝ) < fderiv ℝ nG zG₀ (v_tor w.1) ∧
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor w.1)} := by
      refine ⟨?_, by linarith [hdnG_v], by linarith [hdnF_v]⟩
      rw [hdΦ_eq, sub_self, norm_zero]; positivity
    obtain ⟨r_w1, hrw10, hrw1_sub⟩ := Metric.isOpen_iff.mp hO_w w₀ hw₀_Ow
    -- Also require `Φ` continuous on `ball zF₀ r_bF` and `Φ (u_s, (1+s)•w) ∈ ball zG₀ r_bG`:
    have hΦ_ev_c : ∀ᶠ z in 𝓝 zF₀, ContinuousAt Φ z ∧ dist (Φ z) zG₀ < r_bG / 2 :=
      ((hΦ_cd.eventually (by simp)).mono fun _ h => h.continuousAt).and
        (hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hΦ0]; exact Metric.mem_ball_self (half_pos hrbG0))))
    obtain ⟨r_bF2, hrbF20, hrbF2_sub⟩ := Metric.mem_nhds_iff.mp hΦ_ev_c
    let r_Fmin : ℝ := min r_bF r_bF2
    let r_w : ℝ := min (min r_w1 (r_Fmin / 4)) (r_bG / 4)
    let ε_w : ℝ := min (min (r_Fmin / 4) (r_bG / 4)) (1 / 2)
    have hrw0 : 0 < r_w := lt_min (lt_min hrw10 (by positivity)) (by positivity)
    have hεw0 : 0 < ε_w := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    refine ⟨r_w, ε_w, hrw0, hεw0, fun w hw s hs0 hs_le => ?_⟩
    have hdw_F : ‖w.1 - w₀.1‖ < r_Fmin / 4 := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdw_G : ‖w.1 - w₀.1‖ < r_bG / 4 := hw.trans_le (min_le_right _ _)
    have hs_F : s ≤ r_Fmin / 4 := hs_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs_G : s ≤ r_bG / 4 := hs_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    let zF1 : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    let zF2 : Euc4 := euc2ProdToEuc4 (u_s, (1 + s) • w.1)
    have hnorm_euc2_0 : ∀ v : Euc 2, ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := fun v => by
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v)), norm_nonneg v]
    have hdist_F1 : dist zF1 zF₀ < r_Fmin := by
      rw [dist_eq_norm, show zF1 - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by ext i; fin_cases i <;> simp [zF1, zF₀, euc2ProdToEuc4],
        hnorm_euc2_0]
      linarith
    have hdist_F2 : dist zF2 zF₀ < r_Fmin := by
      have hsub : zF2 - zF₀ = euc2ProdToEuc4 (0, (w.1 - w₀.1) + s • w.1) := by
        ext i; fin_cases i <;> simp [zF2, zF₀, euc2ProdToEuc4] <;> ring
      rw [dist_eq_norm, hsub, hnorm_euc2_0]
      calc ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖s • w.1‖ := norm_add_le _ _
        _ = ‖w.1 - w₀.1‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
        _ < r_Fmin := by linarith
    have hzF1_b : dist zF1 zF₀ < r_bF := hdist_F1.trans_le (min_le_left _ _)
    have hzF2_b : dist zF2 zF₀ < r_bF := hdist_F2.trans_le (min_le_left _ _)
    have hzF2_b2 : dist zF2 zF₀ < r_bF2 := hdist_F2.trans_le (min_le_right _ _)
    have hprF1 := hrbF_sub hzF1_b
    have hprF2 := hrbF_sub hzF2_b
    have hprF2_c := hrbF2_sub hzF2_b2
    have hΦglob_ca : ContinuousAt Φ_glob zF2 := by
      have hev_nhds : Φ_glob =ᶠ[𝓝 zF2] Φ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show zF2 ∈ Metric.ball zF₀ r_bF from hzF2_b)] with z hz
        exact (hrbF_sub hz).1.2.2.2
      exact hprF2_c.1.congr hev_nhds.symm
    refine ⟨hΦglob_ca, hprF2.1.2.2.2.symm ▸ hprF2.1.2.1, hprF2.1.2.2.2.symm ▸ hprF2.1.2.2.1, fun t => ?_⟩
    -- Compare `zt` against `zG1 := torusThickMap θ_s φ_s w.1`!
    let zG1 : Euc4 := torusThickMap θ_s.1 φ_s.1 w.1
    let zG2 : Euc4 := torusThickMap θ_s.1 φ_s.1 ((1 + s) • w.1)
    let zt : Euc4 := (1 - (t : ℝ)) • zG2 + (t : ℝ) • Φ_glob zF2
    have hΦ1_eq : Φ zF1 = zG1 := by
      have hGeq : G (Φ zF1) = G zG1 := hprF1.1.2.2.1.trans (hmatch (boundaryS1ToD2 w))
      have hM : zG1 ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
      exact hrG_inj hprF1.1.2.1 (Metric.self_subset_thickening hrG0 _ hM) hGeq
    have hvtor_norm : ∀ u : Euc 2, ‖v_tor u‖ = (1 / 4 : ℝ) * ‖u‖ := fun u => by
      have hsq : ‖v_tor u‖ ^ 2 = ((1 / 4 : ℝ) * ‖u‖) ^ 2 := by
        have hθ1 := EuclideanSpace.norm_sq_eq θ_s.1
        have hφ1 := EuclideanSpace.norm_sq_eq φ_s.1
        rw [norm_eq_one_of_boundaryS1 θ_s, one_pow, Fin.sum_univ_two] at hθ1
        rw [norm_eq_one_of_boundaryS1 φ_s, one_pow, Fin.sum_univ_two] at hφ1
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [v_tor, euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 ⊢
        nlinarith
      nlinarith [norm_nonneg (v_tor u), norm_nonneg u]
    have hdist_G1 : dist zG1 zG₀ < r_bG := by
      rw [dist_eq_norm, show zG1 - zG₀ = v_tor (w.1 - w₀.1) by
        dsimp only [zG1, zG₀]; rw [htor_eq, htor_eq]; ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring,
        hvtor_norm]
      linarith
    have hdist_G2 : dist zG2 zG₀ < r_bG / 2 := by
      rw [dist_eq_norm, show zG2 - zG₀ = v_tor ((w.1 - w₀.1) + s • w.1) by
        dsimp only [zG2, zG₀]; rw [htor_eq, htor_eq]; ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring,
        hvtor_norm]
      have hle : ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + s := by
        calc ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖s • w.1‖ := norm_add_le _ _
          _ = ‖w.1 - w₀.1‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
      linarith
    have hdist_zt : dist zt zG₀ < r_bG := by
      have hconv : zt - zG₀ = (1 - (t : ℝ)) • (zG2 - zG₀) + (t : ℝ) • (Φ zF2 - zG₀) := by
        dsimp only [zt]; rw [hprF2.1.2.2.2]; module
      rw [dist_eq_norm, hconv]
      calc ‖(1 - (t : ℝ)) • (zG2 - zG₀) + (t : ℝ) • (Φ zF2 - zG₀)‖
          ≤ ‖(1 - (t : ℝ)) • (zG2 - zG₀)‖ + ‖(t : ℝ) • (Φ zF2 - zG₀)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * dist zG2 zG₀ + (t : ℝ) * dist (Φ zF2) zG₀ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
              Real.norm_of_nonneg t.2.1, dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - (t : ℝ)) * (r_bG / 2) + (t : ℝ) * (r_bG / 2) := by
            nlinarith [t.2.1, t.2.2, hdist_G2, hprF2_c.2]
        _ < r_bG := by linarith
    have hprG1 := hrbG_sub hdist_G1
    have hprGt := hrbG_sub hdist_zt
    refine ⟨hprGt.1.1, hprGt.1.2.2.2.2.1, hprGt.1.2.2.2.2.2, ?_, ?_⟩
    -- Estimate `‖(zt - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s`!
    have herr_zt : ‖(zt - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s := by
      have hzG2_sub : zG2 - zG1 = s • v_tor w.1 := by
        dsimp only [zG2, zG1]; rw [htor_eq, htor_eq]
        have : (1 + s) • w.1 = w.1 + s • w.1 := by module
        rw [this, hvtor_add, hvtor_smul]; abel
      have hzF2_sub : zF2 - zF1 = s • euc2ProdToEuc4 (0, w.1) := by
        ext i; fin_cases i <;> simp [zF2, zF1, euc2ProdToEuc4] <;> ring
      have hzF2_n : ‖zF2 - zF1‖ = s := by
        rw [hzF2_sub, norm_smul, Real.norm_of_nonneg hs0.le, hnorm_euc2_0, norm_eq_one_of_boundaryS1 w, mul_one]
      have hpairF := hΦ_pair hprF2.2.1 hprF1.2.2
      rw [hΦ1_eq, hzF2_n, hzF2_sub, map_smul] at hpairF
      have hOw := hrw1_sub (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hΦ_err : ‖(Φ zF2 - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s := by
        have htri : (Φ zF2 - zG1) - s • v_tor w.1 =
            (Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))) +
            s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1) := by module
        rw [htri]
        calc ‖(Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))) +
              s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1)‖
            ≤ ‖Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))‖ +
              ‖s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1)‖ := norm_add_le _ _
          _ ≤ η₁ * s + s * ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs0.le]; linarith
          _ ≤ 2 * η₁ * s := by nlinarith [hOw.1]
      have hconv_err : (zt - zG1) - s • v_tor w.1 = (t : ℝ) • ((Φ zF2 - zG1) - s • v_tor w.1) := by
        dsimp only [zt]; rw [hprF2.1.2.2.2]
        have : (1 - (t : ℝ)) • zG2 + (t : ℝ) • Φ zF2 - zG1 - s • v_tor w.1 =
            (1 - (t : ℝ)) • (zG2 - zG1 - s • v_tor w.1) + (t : ℝ) • ((Φ zF2 - zG1) - s • v_tor w.1) := by module
        rw [this, hzG2_sub, sub_self, smul_zero, zero_add]
      rw [hconv_err, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hΦ_err
    have hnorm_dz : ‖zt - zG1‖ ≤ s := by
      have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
      rw [this]
      calc ‖s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1)‖
          ≤ ‖s • v_tor w.1‖ + ‖(zt - zG1) - s • v_tor w.1‖ := norm_add_le _ _
        _ = (1 / 4) * s + ‖(zt - zG1) - s • v_tor w.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le, hvtor_norm, norm_eq_one_of_boundaryS1 w]; ring
        _ ≤ (1 / 4) * s + 2 * η₁ * s := by linarith
        _ ≤ s := by
            have hη1_le : η₁ ≤ 1 / 8 := by
              dsimp only [η₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              dsimp only [C_d]; linarith [le_max_left ‖fderiv ℝ nG zG₀‖ ‖fderiv ℝ nF zG₀‖, norm_nonneg (fderiv ℝ nG zG₀)]
            nlinarith
    have hOw := hrw1_sub (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2ηC : 2 * η₁ * C_d = 1 / 4 := by
      dsimp only [η₁]; field_simp [hCd_pos.ne']; norm_num
    -- (1) `G zt ∉ F '' K_ret` because `nF zt > 1`!
    · rintro ⟨z_r, hzr_K, hEq_r⟩
      have hΨeq : Ψ zt = z_r :=
        hrF_inj hprGt.1.2.2.1 (Metric.self_subset_thickening hrF0 _ hzr_K) (hprGt.1.2.2.2.1.trans hEq_r.symm)
      have hnFt_le : nF zt ≤ 1 := by
        dsimp only [nF]; rw [hΨeq]
        rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨_, hv_r⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).2‖ ^ 2 ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : ‖v_r‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_r
        nlinarith [norm_nonneg v_r]
      have hnF1 : nF zG1 = 1 := by
        have hΨ1 : Ψ zG1 = zF1 :=
          hrF_inj hprG1.1.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_s, w.1), ⟨hu_s_mem, sphere_subset_closedBall w.2⟩, rfl⟩)
            (hprG1.1.2.2.2.1.trans (hmatch (boundaryS1ToD2 w)).symm)
        dsimp only [nF]; rw [hΨ1]
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w.1))).2‖ ^ 2 = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w]; norm_num
      have hpair := hnF_pair hprGt.2.2.2.1 hprG1.2.2.2.2
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair)).1
      rw [hnF1] at h1
      have hlin : fderiv ℝ nF zG₀ (zt - zG1) ≥ s * fderiv ℝ nF zG₀ (v_tor w.1) - ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) := by
        have hsp : fderiv ℝ nF zG₀ (zt - zG1) =
            s * fderiv ℝ nF zG₀ (v_tor w.1) + fderiv ℝ nF zG₀ ((zt - zG1) - s • v_tor w.1) := by
          have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
          conv_lhs => rw [this]
          rw [map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nF zG₀ ((zt - zG1) - s • v_tor w.1)| ≤ ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nF zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left herr_zt (norm_nonneg _))
        linarith [(abs_le.mp hbd).1]
      have hnorm_le_C : ‖fderiv ℝ nF zG₀‖ ≤ C_d :=
        (le_max_right _ _).trans (by dsimp only [C_d]; linarith)
      nlinarith [hOw.2.2, hnorm_dz, h2ηC, hnorm_le_C]
    -- (2) `G zt ∉ G '' modelPuncturedTorus4D` because `nG zt > 1`!
    · rintro ⟨z_m, hzm_M, hEq_m⟩
      have hzeq : zt = z_m := hrG_inj hprGt.1.1 (Metric.self_subset_thickening hrG0 _ hzm_M) hEq_m.symm
      have hnGt_le : nG zt ≤ 1 := by
        dsimp only [nG]; rw [hzeq]
        rcases hzm_M with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
        have hv0 : -4 < v.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
          linarith [(abs_le.mp this).1]
        have hv1 : -4 < v.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
          linarith [(abs_le.mp this).1]
        obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
        rw [hv]; have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        nlinarith [norm_nonneg v.1]
      have hnG1 : nG zG1 = 1 := by
        have hw0' : -4 < w.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
          linarith [(abs_le.mp this).1]
        have hw1' : -4 < w.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
          linarith [(abs_le.mp this).1]
        obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0' hw1'
        dsimp only [nG, zG1]; rw [hv, norm_eq_one_of_boundaryS1 w]; norm_num
      have hpair := hnG_pair hprGt.2.1 hprG1.2.2.1
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair)).1
      rw [hnG1] at h1
      have hlin : fderiv ℝ nG zG₀ (zt - zG1) ≥ s * fderiv ℝ nG zG₀ (v_tor w.1) - ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) := by
        have hsp : fderiv ℝ nG zG₀ (zt - zG1) =
            s * fderiv ℝ nG zG₀ (v_tor w.1) + fderiv ℝ nG zG₀ ((zt - zG1) - s • v_tor w.1) := by
          have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
          conv_lhs => rw [this]
          rw [map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nG zG₀ ((zt - zG1) - s • v_tor w.1)| ≤ ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nG zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left herr_zt (norm_nonneg _))
        linarith [(abs_le.mp hbd).1]
      have hnorm_le_C : ‖fderiv ℝ nG zG₀‖ ≤ C_d :=
        (le_max_left _ _).trans (by dsimp only [C_d]; linarith)
      nlinarith [hOw.2.1, hnorm_dz, h2ηC, hnorm_le_C]
  -- Compactness of `BoundaryS1` gives uniform `ε₀ > 0`!
  choose r_w ε_w hrw0 hεw0 hloc_w using hloc
  obtain ⟨fs, hfs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun w₀ : BoundaryS1 => Metric.ball w₀ (r_w w₀)) (fun _ => Metric.isOpen_ball)
    (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hrw0 w)⟩)
  have hfs_ne : fs.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ basePointS1)) with ⟨w₀, hw₀, _⟩
    exact ⟨w₀, hw₀⟩
  let ε₀ : ℝ := (fs.image ε_w).min' (hfs_ne.image ε_w)
  have hε0_pos : 0 < ε₀ := by
    dsimp only [ε₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact hεw0 w₀
  refine ⟨ε₀, hε0_pos, fun ε hε0 hε_le => ?_⟩
  have hε_ok : ∀ w : BoundaryS1,
      ContinuousAt Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∧
      Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∈ V_G ∧
      G (Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) = F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∧
      ∀ t : unitInterval,
        let zt := (1 - (t : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1) +
          (t : ℝ) • Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))
        zt ∈ V_G ∧ G zt ∉ K_avoid ∧ G zt ∈ U_shell ∧ G zt ∉ F '' K_ret ∧ G zt ∉ G '' modelPuncturedTorus4D := fun w => by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ w)) with ⟨w₀, hw₀, hww₀⟩
    exact hloc_w w₀ w (Metric.mem_ball.mp hww₀) ε hε0
      (hε_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_w hw₀)))
  let Φ_b : BoundaryS1 → Euc4 := fun w => Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))
  have hΦb_c : Continuous Φ_b := continuous_iff_continuousAt.mpr fun w =>
    ContinuousAt.comp (g := Φ_glob) (f := fun w' : BoundaryS1 => euc2ProdToEuc4 (u_s, (1 + ε) • w'.1))
      (hε_ok w).1
      (euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε)))).continuousAt
  let zH : unitInterval × BoundaryS1 → Euc4 := fun p =>
    (1 - (p.1 : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + ε) • p.2.1) + (p.1 : ℝ) • Φ_b p.2
  have hzH_c : Continuous zH :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (s32c_torusThickMap_continuous.comp
        ((continuous_const.prodMk continuous_const).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))).add
      ((continuous_subtype_val.comp continuous_fst).smul (hΦb_c.comp continuous_snd))
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (zH p), (hG_cd.continuousOn.mono hrG_sub).comp_continuous hzH_c fun p => (hε_ok p.2).2.2.2 p.1 |>.1⟩
  refine ⟨H, fun w => by change G (zH (0, w)) = _; simp [zH], fun w => by
    change G (zH (1, w)) = _; simp only [zH, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    exact (hε_ok w).2.2.1, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ((hK | hF) | hG)
    · exact ((hε_ok p.2).2.2.2 p.1).2.1 hK
    · exact ((hε_ok p.2).2.2.2 p.1).2.2.2.1 hF
    · exact ((hε_ok p.2).2.2.2 p.1).2.2.2.2 hG
  · rintro _ ⟨p, rfl⟩; exact ((hε_ok p.2).2.2.2 p.1).2.2.1

set_option maxHeartbeats 1200000 in
/-- **Reusable Global Punctured-Torus Normal-Collar Clearance (`bdyV2_torus_collar_avoids_base`)**:
Given `F` (retained base on `K_ret = A_ret × D²`) and `G` (punctured torus on `modelPuncturedTorus4D`)
gluing along `u_c + δ_c • α` ↔ `torusPuncturedBdry`, produces a UNIFORM `ε₀ > 0` such that for ALL
`0 < s ≤ ε₀`, ALL `(θ, φ) ∈ torusPunctured2D`, and ALL `w ∈ BoundaryS1`,
`torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ UG` AND
`G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉ F '' K_ret ∪ G '' modelPuncturedTorus4D`!
Reusable identically for BOTH Stage 1 AND Stage 2! -/
theorem bdyV2_torus_collar_avoids_base
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    (hF_dom : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    {seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry}
    (hglue : ∀ (α : BoundaryS1) (v : ClosedD2),
      u_c + δ_c • α.1 ∈ A_ret ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1))
    (hAret_ge : ∀ u ∈ A_ret, δ_c ≤ ‖u - u_c‖)
    (hAret_local : ∀ α : BoundaryS1, ∃ r_loc > 0,
      ∀ u : Euc 2, dist u (u_c + δ_c • α.1) < r_loc → δ_c ≤ ‖u - u_c‖ → u ∈ A_ret)
    (hinter : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D → (θ, φ) ∉ torusPuncturedBdry →
      G (torusThickMap θ.1 φ.1 v.1) ∉ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ ε₀ →
        ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ w : BoundaryS1,
          torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ UG ∧
          G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉
            F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∪ G '' modelPuncturedTorus4D := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hF_dom hF_cd hF_bij hF_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let V_F : Set Euc4 := Metric.thickening r_F K_ret
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  -- Helper: elementary `arcsin` radial projection from any `(θ, φ) ∈ torusPunctured2D` with `q ≤ 1/4` onto `torusPuncturedBdry`!
  have hproj_seam : ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4 →
      ∃ (θ_p φ_p : BoundaryS1) (t : ℝ),
        (θ_p, φ_p) ∈ torusPuncturedBdry ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (1 / 16 : ℝ) * t ≤ (‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2) - 1 / 16 ∧
        ‖θ.1 - θ_p.1‖ ≤ t ∧ ‖φ.1 - φ_p.1‖ ≤ t := by
    intro θ φ hmem hq_le
    have hθ_sq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq θ.1; rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hφ_sq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq φ.1; rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hθ_d : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]; nlinarith
    have hφ_d : ‖φ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]; nlinarith
    have hθ0_ge : 7 / 8 ≤ θ.1 0 := by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    have hφ0_ge : 7 / 8 ≤ φ.1 0 := by nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
    have hθ1_bd : |θ.1 1| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hφ1_bd : |φ.1 1| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    let α : ℝ := Real.arcsin (θ.1 1)
    let β : ℝ := Real.arcsin (φ.1 1)
    have hα_bd : |α| ≤ 1 := by
      have h1 : |Real.arcsin (θ.1 1)| ≤ Real.pi / 6 := by
        have hlo : -(1 / 2 : ℝ) ≤ θ.1 1 := (abs_le.mp hθ1_bd).1
        have hhi : θ.1 1 ≤ 1 / 2 := (abs_le.mp hθ1_bd).2
        rw [abs_le]
        have hsin6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        constructor
        · have := Real.arcsin_le_arcsin.mpr hlo
          rw [Real.arcsin_neg, hsin6] at this; exact this
        · exact (Real.arcsin_le_arcsin.mpr hhi).trans hsin6.le
      exact h1.trans (by linarith [Real.pi_lt_four])
    have hβ_bd : |β| ≤ 1 := by
      have h1 : |Real.arcsin (φ.1 1)| ≤ Real.pi / 6 := by
        have hlo : -(1 / 2 : ℝ) ≤ φ.1 1 := (abs_le.mp hφ1_bd).1
        have hhi : φ.1 1 ≤ 1 / 2 := (abs_le.mp hφ1_bd).2
        rw [abs_le]
        have hsin6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        constructor
        · have := Real.arcsin_le_arcsin.mpr hlo
          rw [Real.arcsin_neg, hsin6] at this; exact this
        · exact (Real.arcsin_le_arcsin.mpr hhi).trans hsin6.le
      exact h1.trans (by linarith [Real.pi_lt_four])
    have huc_α : r2bUnitCircle α = θ := by
      apply Subtype.ext; ext i; fin_cases i
      · change Real.cos α * 1 - Real.sin α * 0 = θ.1 0
        rw [mul_one, mul_zero, sub_zero, Real.cos_arcsin]
        have : 1 - θ.1 1 ^ 2 = θ.1 0 ^ 2 := by linarith
        rw [this, Real.sqrt_sq (by linarith)]
      · change Real.sin α * 1 + Real.cos α * 0 = θ.1 1
        rw [mul_one, mul_zero, add_zero, Real.sin_arcsin (by linarith [(abs_le.mp hθ1_bd).1]) (by linarith [(abs_le.mp hθ1_bd).2])]
    have huc_β : r2bUnitCircle β = φ := by
      apply Subtype.ext; ext i; fin_cases i
      · change Real.cos β * 1 - Real.sin β * 0 = φ.1 0
        rw [mul_one, mul_zero, sub_zero, Real.cos_arcsin]
        have : 1 - φ.1 1 ^ 2 = φ.1 0 ^ 2 := by linarith
        rw [this, Real.sqrt_sq (by linarith)]
      · change Real.sin β * 1 + Real.cos β * 0 = φ.1 1
        rw [mul_one, mul_zero, add_zero, Real.sin_arcsin (by linarith [(abs_le.mp hφ1_bd).1]) (by linarith [(abs_le.mp hφ1_bd).2])]
    let g : ℝ → ℝ := fun lam => (2 - 2 * Real.cos (lam * α)) + (2 - 2 * Real.cos (lam * β))
    have hg_c : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have h1 := s32c_unitCircle_dist_sq α
      have h2 := s32c_unitCircle_dist_sq β
      rw [huc_α] at h1; rw [huc_β] at h2
      dsimp only [g]; rw [one_mul, one_mul, ← h1, ← h2]
    have hmem_ivt : (1 / 16 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by rw [hg0]; norm_num, by rw [hg1]; exact hmem⟩
    obtain ⟨lam₀, ⟨hlam0, hlam1⟩, hglam0⟩ := intermediate_value_Icc zero_le_one hg_c.continuousOn hmem_ivt
    let θ_p : BoundaryS1 := r2bUnitCircle (lam₀ * α)
    let φ_p : BoundaryS1 := r2bUnitCircle (lam₀ * β)
    have hp_seam : (θ_p, φ_p) ∈ torusPuncturedBdry := by
      change ‖(r2bUnitCircle (lam₀ * α) : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖(r2bUnitCircle (lam₀ * β) : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [s32c_unitCircle_dist_sq, s32c_unitCircle_dist_sq]; exact hglam0
    -- Auxiliary inequalities on `|x| ≤ 1`: `1 - cos x ≤ x²/2` and `x * sin x ≥ x²/2`:
    have hcos_ub : ∀ x : ℝ, 1 - Real.cos x ≤ x ^ 2 / 2 := fun x => by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := x); linarith
    have hsin_lb : ∀ x : ℝ, |x| ≤ 1 → x ^ 2 / 2 ≤ x * Real.sin x := fun x hx => by
      have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y / 2 ≤ Real.sin y := fun y hy0 hy1 => by
        by_cases h0 : y = 0
        · subst h0; simp
        · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
          obtain ⟨c, ⟨hc0, hcy⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => Real.sin u - u / 2)
            (fun u => Real.cos u - 1 / 2) hypos
            (by fun_prop) (fun u _ => (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).div_const 2))
          have hcos_gt : 1 / 2 ≤ Real.cos c := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := c)
            have hc1 : c ≤ 1 := hcy.le.trans hy1
            nlinarith
          simp only [Real.sin_zero, zero_div, sub_zero] at hslope
          have : 0 ≤ (Real.sin y - y / 2) / y := hslope ▸ sub_nonneg.mpr hcos_gt
          have := mul_nonneg this hy0
          rw [div_mul_cancel₀ _ hypos.ne'] at this; linarith
      rcases le_total 0 x with hx0 | hx0
      · have h1 := hnonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx); nlinarith
      · have h1 := hnonneg (-x) (by linarith) (by rwa [abs_of_nonpos hx0] at hx)
        rw [Real.sin_neg] at h1; nlinarith
    have hlam_sq : 1 / 16 ≤ lam₀ * (α ^ 2 + β ^ 2) := by
      have h1 := hcos_ub (lam₀ * α)
      have h2 := hcos_ub (lam₀ * β)
      have h3 : (lam₀ * α) ^ 2 + (lam₀ * β) ^ 2 ≥ 1 / 16 := by dsimp only [g] at hglam0; linarith
      have : (lam₀ * α) ^ 2 + (lam₀ * β) ^ 2 = lam₀ ^ 2 * (α ^ 2 + β ^ 2) := by ring
      rw [this] at h3
      nlinarith [sq_nonneg α, sq_nonneg β]
    have hg_lb : (1 / 16 : ℝ) * (1 - lam₀) ≤ g 1 - g lam₀ := by
      by_cases heq : lam₀ = 1
      · subst heq; simp
      · have hlt : lam₀ < 1 := lt_of_le_of_ne hlam1 heq
        obtain ⟨c, ⟨hc0, hc1⟩, hslope⟩ := exists_hasDerivAt_eq_slope g
          (fun lam => 2 * α * Real.sin (lam * α) + 2 * β * Real.sin (lam * β)) hlt hg_c.continuousOn
          (fun lam _ => by
            have h1 := (hasDerivAt_const lam (2 : ℝ)).sub
              (((Real.hasDerivAt_cos (lam * α)).comp lam ((hasDerivAt_id lam).mul_const α)).const_mul 2)
            have h2 := (hasDerivAt_const lam (2 : ℝ)).sub
              (((Real.hasDerivAt_cos (lam * β)).comp lam ((hasDerivAt_id lam).mul_const β)).const_mul 2)
            convert h1.add h2 using 1; ring)
        have hcα : |c * α| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hlam0.trans hc0.le)]
          exact (mul_le_of_le_one_left (abs_nonneg α) hc1.le).trans hα_bd
        have hcβ : |c * β| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hlam0.trans hc0.le)]
          exact (mul_le_of_le_one_left (abs_nonneg β) hc1.le).trans hβ_bd
        have hsα := hsin_lb (c * α) hcα
        have hsβ := hsin_lb (c * β) hcβ
        have hderiv_ge : 1 / 16 ≤ 2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β) := by
          have hcpos : 0 < c := lt_of_le_of_lt hlam0 hc0
          have hmul : c * (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) ≥ c ^ 2 * (α ^ 2 + β ^ 2) := by
            have : c * (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) =
                2 * ((c * α) * Real.sin (c * α)) + 2 * ((c * β) * Real.sin (c * β)) := by ring
            rw [this]; nlinarith
          have hdiv : c * (α ^ 2 + β ^ 2) ≤ 2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β) := by
            nlinarith [sq_nonneg α, sq_nonneg β]
          have : lam₀ * (α ^ 2 + β ^ 2) ≤ c * (α ^ 2 + β ^ 2) :=
            mul_le_mul_of_nonneg_right hc0.le (by positivity)
          linarith
        have hval : g 1 - g lam₀ = (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) * (1 - lam₀) := by
          rw [← hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hval]; exact mul_le_mul_of_nonneg_right hderiv_ge (by linarith)
    -- `r2bUnitCircle` is 1-Lipschitz (`‖(cos u, sin u) - (cos v, sin v)‖ ≤ |u - v|`):
    have huc_lip : ∀ u v : ℝ, ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ≤ |u - v| := fun u v => by
      have hsq : ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ^ 2 = 2 - 2 * Real.cos (u - v) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, r2bUnitCircle, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
        rw [Real.cos_sub]
        nlinarith [Real.cos_sq_add_sin_sq u, Real.cos_sq_add_sin_sq v]
      have h1 := hcos_ub (u - v)
      have h2 : ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ^ 2 ≤ |u - v| ^ 2 := by
        rw [hsq, sq_abs]; linarith
      nlinarith [norm_nonneg ((r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)), abs_nonneg (u - v)]
    refine ⟨θ_p, φ_p, 1 - lam₀, hp_seam, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [← hg1, ← hglam0]; exact hg_lb
    · rw [← huc_α]
      refine (huc_lip α (lam₀ * α)).trans ?_
      rw [show α - lam₀ * α = (1 - lam₀) * α by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hα_bd
    · rw [← huc_β]
      refine (huc_lip β (lam₀ * β)).trans ?_
      rw [show β - lam₀ * β = (1 - lam₀) * β by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hβ_bd
  -- Piece 1: local neighborhood around every seam point `((θ_s, φ_s), w₀) ∈ torusPuncturedBdry × BoundaryS1`:
  have hloc_seam : ∀ (p₀ : (BoundaryS1 × BoundaryS1) × BoundaryS1), p₀.1 ∈ torusPuncturedBdry →
      ∃ (r_p ε_p : ℝ), 0 < r_p ∧ 0 < ε_p ∧
        ∀ (p : (BoundaryS1 × BoundaryS1) × BoundaryS1), dist p p₀ < r_p → p.1 ∈ torusPunctured2D →
          ∀ s : ℝ, 0 < s → s ≤ ε_p →
            torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1) ∈ V_G ∧
            G (torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1)) ∉ F '' K_ret := by
    intro ⟨⟨θ_s, φ_s⟩, w₀⟩ hseam
    let α₀ : BoundaryS1 := seamParam.symm ⟨(θ_s, φ_s), hseam⟩
    have hsp0 : seamParam α₀ = ⟨(θ_s, φ_s), hseam⟩ := seamParam.apply_symm_apply _
    let e_rad : Euc 2 := α₀.1
    let e_tan : Euc 2 := rotAngle2D (Real.pi / 2) e_rad
    let u_s : Euc 2 := u_c + δ_c • e_rad
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hgl₀ : u_s ∈ A_ret ∧ F zF₀ = G zG₀ := by
      have h := hglue α₀ (boundaryS1ToD2 w₀)
      rw [hsp0] at h; exact h
    have hzF₀_K : zF₀ ∈ K_ret := ⟨(u_s, w₀.1), ⟨hgl₀.1, sphere_subset_closedBall w₀.2⟩, rfl⟩
    have hzF₀_UF : zF₀ ∈ UF := hF_dom hzF₀_K
    have hzG₀_M : zG₀ ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_M
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hgl₀.2.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) zF₀).toLinearMap (by simpa [e, hgl₀.2] using hF_bij zF₀ hzF₀_UF)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt (by simp)
    have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) zF₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) zF₀ := by ext v; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    have hzF₀_ph : zF₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    let Ψ : Euc4 → Euc4 := fun z => phF.symm (e (G z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hgl₀.2]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ zG₀ :=
      ((by rw [← hgl₀.2]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phF.symm (e (G zG₀)))).comp zG₀ hfG_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hgl₀.2]; exact phG.left_inv hzG₀_ph
    have hΨ0 : Ψ zG₀ = zF₀ := by dsimp only [Ψ]; rw [← hgl₀.2]; exact phF.left_inv hzF₀_ph
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ zF₀) := by
      have hfd_F : Function.Bijective (fderiv ℝ (e ∘ F) zF₀) := by simpa [e, hgl₀.2] using hF_bij zF₀ hzF₀_UF
      have hev : ((e ∘ G) ∘ Φ) =ᶠ[𝓝 zF₀] (e ∘ F) := by
        filter_upwards [hfF_cd.continuousAt.preimage_mem_nhds
          (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hgl₀.2]; exact phG.map_source hzG₀_ph))] with z hz
        exact phG.right_inv hz
      have hcomp : (LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ Φ zF₀) = fderiv ℝ (e ∘ F) zF₀ := by
        rw [← hev.fderiv_eq]
        exact (((hΦ0.symm ▸ hLG_st.hasFDerivAt).comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
      have hEq : fderiv ℝ Φ zF₀ = (LG.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ F) zF₀) := by
        apply ContinuousLinearMap.ext; intro v
        simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => LG.symm (L v)) hcomp
      rw [hEq]; exact LG.symm.bijective.comp hfd_F
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀, z ∈ UF ∧ Φ z ∈ V_G ∧ G (Φ z) = F z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hgl₀.2.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hgl₀.2]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ V_G :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_M))
      have h5 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5] with z h1z h2z h3z h4z h5z
      exact ⟨h1z, h4z, e.injOn h5z h2z (phG.right_inv h3z)⟩
    have hΨ_ev : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G ∧ z ∈ r2bTorusUnpackDom ∧ Ψ z ∈ V_F ∧ F (Ψ z) = G z ∧ Φ (Ψ z) = z := by
      have h1 : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G := Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrG0 _ hzG₀_M)
      have h2 : ∀ᶠ z in 𝓝 zG₀, z ∈ r2bTorusUnpackDom := r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom
      have h3 : ∀ᶠ z in 𝓝 zG₀, Ψ z ∈ V_F :=
        hΨ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΨ0.symm ▸ Metric.self_subset_thickening hrF0 _ hzF₀_K))
      have h4 : ∀ᶠ z in 𝓝 zG₀, G z ∈ e.source :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds (e.open_source.mem_nhds hG0_src)
      have h5 : ∀ᶠ z in 𝓝 zG₀, e (G z) ∈ phF.target :=
        hfG_cd.continuousAt.preimage_mem_nhds (phF.open_target.mem_nhds (by change e (G zG₀) ∈ phF.target; rw [← hgl₀.2]; exact phF.map_source hzF₀_ph))
      have h6 : ∀ᶠ z in 𝓝 zG₀, F (Ψ z) ∈ e.source :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hΨ0.symm ▸ hzF₀_UF))).comp hΨ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (Ψ zG₀) ∈ e.source; rw [hΨ0, hgl₀.2]; exact hG0_src))
      have h7 : ∀ᶠ z in 𝓝 zG₀, Φ (Ψ z) ∈ V_G ∧ G (Φ (Ψ z)) = F (Ψ z) :=
        hΨ_cd.continuousAt.preimage_mem_nhds (hΨ0.symm ▸ hΦ_ev.mono fun _ h => ⟨h.2.1, h.2.2⟩)
      filter_upwards [h1, h2, h3, h4, h5, h6, h7] with z h1z h2z h3z h4z h5z h6z h7z
      have hFG : F (Ψ z) = G z := e.injOn h6z h4z (phF.right_inv h5z)
      exact ⟨h1z, h2z, h3z, hFG, hrG_inj h7z.1 h1z (h7z.2.trans hFG)⟩
    have hQ_cdG : ContDiffAt ℝ ∞ r2bTorusQ zG₀ := by
      have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta zG₀ := by
        unfold r2bTorusUnpackTheta
        exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.1).inv (norm_ne_zero_iff.mpr hzG₀_dom.1)).smul
          euc4FstCLM.contDiff.contDiffAt
      have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi zG₀ := by
        unfold r2bTorusUnpackPhi
        exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.2).inv (norm_ne_zero_iff.mpr hzG₀_dom.2)).smul
          euc4SndCLM.contDiff.contDiffAt
      exact ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    let qF : Euc4 → ℝ := r2bTorusQ ∘ Φ
    let dF0 : Euc4 → ℝ := fun z => ‖euc4FstCLM z - u_c‖ ^ 2
    let dF : Euc4 → ℝ := dF0 ∘ Ψ
    let nF : Euc4 → ℝ := fun z => ‖euc4SndCLM (Ψ z)‖ ^ 2
    have hqF_cd : ContDiffAt ℝ ∞ qF zF₀ := (hΦ0.symm ▸ hQ_cdG).comp zF₀ hΦ_cd
    have hdF0_cd : ContDiffAt ℝ ∞ dF0 zF₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp _ (euc4FstCLM.contDiff.contDiffAt.sub contDiffAt_const)
    have hdF_cd : ContDiffAt ℝ ∞ dF zG₀ := (hΨ0.symm ▸ hdF0_cd).comp zG₀ hΨ_cd
    have hnF_cd : ContDiffAt ℝ ∞ nF zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀ (euc4SndCLM.contDiff.contDiffAt.comp zG₀ hΨ_cd)
    -- Show `fderiv ℝ dF zG₀ = (-a') • fderiv ℝ r2bTorusQ zG₀` with `a' > 0`!
    have hΦ_seam : ∀ᶠ z in 𝓝 zF₀, ∀ (α : BoundaryS1) (v : ClosedD2),
        z = euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) →
        Φ z = torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 := by
      filter_upwards [hΦ_ev] with z hz α v hEq
      have hFG : G (Φ z) = G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1) :=
        hz.2.2.trans (hEq ▸ (hglue α v).2)
      have hM : torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam α).1, v), ⟨le_of_eq (seamParam α).2.symm, trivial⟩, rfl⟩
      exact hrG_inj hz.2.1 (Metric.self_subset_thickening hrG0 _ hM) hFG
    let w_perp : Euc 2 := rotAngle2D (Real.pi / 2) w₀.1
    have hdqF_w0 : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀]
      have hγ_hd : HasDerivAt γ (-euc2ProdToEuc4 (0, w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => (u_s, (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (by have := ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).smul_const w₀.1; convert this using 1; simp)
        convert euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 using 1; ext i; fin_cases i <;> simp
      have hev : (qF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        have hm := (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγ0.symm ▸ hΦ_seam)
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hΦr := hr α₀ vc rfl; rw [hsp0] at hΦr
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
      have hd1 := ((hγ0.symm ▸ (hqF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).hasDerivWithinAt
      have hd2 := (hasDerivWithinAt_const 0 (Set.Ioi 0) (1 / 16 : ℝ)).congr_of_eventuallyEq hev (by
        change r2bTorusQ (Φ (γ 0)) = 1 / 16; rw [hγ0, hΦ0]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
        simp only [r2bTorusQ, hθ, hφ]; exact hseam)
      have heq := hd1.unique (uniqueDiffWithinAt_Ioi 0) hd2
      rw [map_neg] at heq; linarith
    have hdqF_wperp : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (0, w_perp)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, rotAngle2D r w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, w_perp)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r w₀.1) w_perp 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r w₀.1) i) (fun i => w_perp i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
            · have := ((Real.hasDerivAt_cos 0).mul_const (w₀.1 0)).sub ((Real.hasDerivAt_sin 0).mul_const (w₀.1 1))
              convert this using 1; simp [rotAngle2D, w_perp, Real.cos_pi_div_two, Real.sin_pi_div_two]
            · have := ((Real.hasDerivAt_sin 0).mul_const (w₀.1 0)).add ((Real.hasDerivAt_cos 0).mul_const (w₀.1 1))
              convert this using 1; simp [rotAngle2D, w_perp, Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u_s).prodMk hrot_hd)
      have hev : (qF ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_seam)] with r hr
        have hvn : ‖rotAngle2D r w₀.1‖ = 1 := by rw [norm_rotAngle2D, norm_eq_one_of_boundaryS1]
        let vc : ClosedD2 := ⟨rotAngle2D r w₀.1, mem_closedBall_zero_iff.mpr hvn.le⟩
        have hΦr := hr α₀ vc rfl; rw [hsp0] at hΦr
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
      exact ((hγ0.symm ▸ (hqF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).unique
        ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hev)
    have hdqF_etan : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_tan, 0)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_c + δ_c • rotAngle2D r e_rad, w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, u_s, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (δ_c • e_tan, 0)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r e_rad) e_tan 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r e_rad) i) (fun i => e_tan i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
            · have := ((Real.hasDerivAt_cos 0).mul_const (e_rad 0)).sub ((Real.hasDerivAt_sin 0).mul_const (e_rad 1))
              convert this using 1; simp [rotAngle2D, e_tan, Real.cos_pi_div_two, Real.sin_pi_div_two]
            · have := ((Real.hasDerivAt_sin 0).mul_const (e_rad 0)).add ((Real.hasDerivAt_cos 0).mul_const (e_rad 1))
              convert this using 1; simp [rotAngle2D, e_tan, Real.cos_pi_div_two, Real.sin_pi_div_two]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hrot_hd.const_smul δ_c).const_add u_c).prodMk (hasDerivAt_const (0 : ℝ) w₀.1))
      have hev : (qF ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_seam)] with r hr
        let αr : BoundaryS1 := ⟨rotAngle2D r e_rad, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1 α₀]⟩
        have hΦr := hr αr (boundaryS1ToD2 w₀) rfl
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := (seamParam αr).1.1) (φ := (seamParam αr).1.2) hw₀0 hw₀1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact (seamParam αr).2
      have h0 := ((hγ0.symm ▸ (hqF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).unique
        ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hev)
      have hsm : euc2ProdToEuc4 (δ_c • e_tan, (0 : Euc 2)) = δ_c • euc2ProdToEuc4 (e_tan, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsm, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδc0.ne'
    have hspan2 : ∀ (u : Euc 2), ‖u‖ = 1 → ∀ x : Euc 2,
        x = (inner ℝ x u) • u + (inner ℝ x (rotAngle2D (Real.pi / 2) u)) • rotAngle2D (Real.pi / 2) u := fun u hu x => by
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, star_trivial, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] <;> nlinarith
    have herad_norm : ‖e_rad‖ = 1 := norm_eq_one_of_boundaryS1 α₀
    let a_q : ℝ := -(fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)))
    have haq_ne : a_q ≠ 0 := by
      intro h0
      have hq0 : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)) = 0 := by dsimp only [a_q] at h0; linarith
      have hq_zero : fderiv ℝ qF zF₀ = 0 := by
        ext z
        have hd : z = inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
            inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
            inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
            inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
          conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hspan2 e_rad herad_norm (euc4ToEuc2Prod z).1,
            hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
        conv_lhs => rw [hd]
        simp only [map_add, map_smul, hq0, hdqF_etan, hdqF_w0, hdqF_wperp, smul_zero, add_zero]
      have hchain : fderiv ℝ qF zF₀ = (fderiv ℝ r2bTorusQ zG₀).comp (fderiv ℝ Φ zF₀) :=
        ((hΦ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt).comp zF₀
          (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain] at hq_zero
      apply bdyV2_r2bTorusQ_fderiv_ne_zero hseam
      ext v; obtain ⟨u, rfl⟩ := hΦ_bij.2 v
      exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L u) hq_zero
    -- Exact proportionality `fderiv ℝ dF0 zF₀ = (-(2 * δ_c / a_q)) • fderiv ℝ qF zF₀`!
    let a_pr : ℝ := 2 * δ_c / a_q
    have hdF0_eq_qF : fderiv ℝ dF0 zF₀ = (-a_pr) • fderiv ℝ qF zF₀ := by
      have hdF0_eval : ∀ z : Euc4, fderiv ℝ dF0 zF₀ z = 2 * δ_c * inner ℝ (euc4ToEuc2Prod z).1 e_rad := by
        intro z
        have h1 : HasFDerivAt dF0
            ((2 : ℝ) • ((innerSL ℝ (u_s - u_c)).comp euc4FstCLM)) zF₀ := by
          have hn : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u_s - u_c)) (u_s - u_c) := by
            simpa [two_smul] using hasFDerivAt_norm_sq (𝕜 := ℝ) (u_s - u_c)
          have hsub : HasFDerivAt (fun y : Euc4 => euc4FstCLM y - u_c) euc4FstCLM zF₀ := by
            simpa using euc4FstCLM.hasFDerivAt.sub (hasFDerivAt_const u_c zF₀)
          have hpt : euc4FstCLM zF₀ - u_c = u_s - u_c := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 - u_c = u_s - u_c
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          convert hn.comp zF₀ (hpt.symm ▸ hsub) using 1; ext v; simp
        rw [h1.fderiv]; simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul]
        have hus : u_s - u_c = δ_c • e_rad := by dsimp only [u_s]; abel
        rw [hus, real_inner_comm, real_inner_smul_right]; ring
      ext z
      have hd : z = inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
          inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
          inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
          inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hspan2 e_rad herad_norm (euc4ToEuc2Prod z).1,
          hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hdF0_eval z]
      conv_rhs => rw [hd]
      simp only [map_add, map_smul, hdqF_etan, hdqF_w0, hdqF_wperp, smul_zero, add_zero, smul_eq_mul]
      have : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)) = -a_q := by dsimp only [a_q]; ring
      rw [this]; dsimp only [a_pr]; field_simp [haq_ne]
    have hdF_eq_qG : fderiv ℝ dF zG₀ = (-a_pr) • fderiv ℝ r2bTorusQ zG₀ := by
      have h1 : fderiv ℝ dF zG₀ = (fderiv ℝ dF0 zF₀).comp (fderiv ℝ Ψ zG₀) :=
        ((hΨ0.symm ▸ (hdF0_cd.differentiableAt (by simp)).hasFDerivAt).comp zG₀
          (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have h2 : fderiv ℝ r2bTorusQ zG₀ = (fderiv ℝ qF zF₀).comp (fderiv ℝ Ψ zG₀) := by
        have hev : (qF ∘ Ψ) =ᶠ[𝓝 zG₀] r2bTorusQ := hΨ_ev.mono fun z hz => by
          change r2bTorusQ (Φ (Ψ z)) = r2bTorusQ z; rw [hz.2.2.2.2]
        rw [← hev.fderiv_eq]
        exact ((hΨ0.symm ▸ (hqF_cd.differentiableAt (by simp)).hasFDerivAt).comp zG₀
          (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h1, hdF0_eq_qF, ContinuousLinearMap.smul_comp, ← h2]
    -- Compute `dnF (v_tor w₀) = 2` and show `a_pr > 0` strictly!
    let v_tor_at : BoundaryS1 → BoundaryS1 → Euc 2 → Euc4 := fun θ φ v =>
      euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ.1, ((1 / 4 : ℝ) * v 1) • φ.1)
    have hdnF_v0 : fderiv ℝ nF zG₀ (v_tor_at θ_s φ_s w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (-v_tor_at θ_s φ_s w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + (-r) • v_tor_at θ_s φ_s w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor_at, euc2ProdToEuc4] <;> ring
        rw [hfun]
        have := (((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor_at θ_s φ_s w₀.1)).const_add zG₀
        convert this using 1; simp
      have hev : (nF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun r => (1 - r) ^ 2 := by
        have hm := (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγ0.symm ▸ hΨ_ev)
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hgl := hglue α₀ vc; rw [hsp0] at hgl
        have hΨeq : Ψ (γ r) = euc2ProdToEuc4 (u_s, vc.1) :=
          hrF_inj hr.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_s, vc.1), ⟨hgl.1, vc.2⟩, rfl⟩)
            (hr.2.2.2.1.trans hgl.2.symm)
        change ‖euc4SndCLM (Ψ (γ r))‖ ^ 2 = (1 - r) ^ 2
        rw [hΨeq]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, vc.1))).2‖ ^ 2 = (1 - r) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hd1 := ((hγ0.symm ▸ (hnF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun r : ℝ => (1 - r) ^ 2) (-2) (Set.Ioi 0) 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2).hasDerivWithinAt
      have h0eq : (nF ∘ γ) 0 = (1 - (0 : ℝ)) ^ 2 := by
        change ‖euc4SndCLM (Ψ (γ 0))‖ ^ 2 = 1
        rw [hγ0, hΨ0]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
      have heq := hd1.unique (uniqueDiffWithinAt_Ioi 0) (hd2.congr_of_eventuallyEq hev h0eq)
      rw [map_neg] at heq; linarith
    have hapr_pos : 0 < a_pr := by
      -- Pick a curve `γ_M(r)` in `torusPuncturedInt2D` with `d/dr q(γ_M r) > 0` and `nF(γ_M r) < 1`:
      have hθφ_ne : θ_s.1 1 ≠ 0 ∨ φ_s.1 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        have hθ0 : θ_s.1 0 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq θ_s.1; rw [norm_eq_one_of_boundaryS1 θ_s, one_pow, Fin.sum_univ_two, hboth.1] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hφ0 : φ_s.1 0 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq φ_s.1; rw [norm_eq_one_of_boundaryS1 φ_s, one_pow, Fin.sum_univ_two, hboth.2] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hQ : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hseam
        have hd1 : ‖θ_s.1 - torusBaseE0‖ ^ 2 = (θ_s.1 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hboth.1, Real.norm_eq_abs, sq_abs]
        have hd2 : ‖φ_s.1 - torusBaseE0‖ ^ 2 = (φ_s.1 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hboth.2, Real.norm_eq_abs, sq_abs]
        rw [hd1, hd2] at hQ
        rcases sq_eq_one_iff.mp hθ0 with h | h <;> rcases sq_eq_one_iff.mp hφ0 with h' | h' <;>
          rw [h, h'] at hQ <;> norm_num at hQ
      -- Prove `0 ≤ a_pr` from a single curve `γM` moving into `torusPuncturedInt2D` with `nF < 1`:
      obtain ⟨r_loc, hrloc0, hrloc⟩ := hAret_local α₀
      have hfrom_curve : ∀ (γM : ℝ → Euc4) (v_M : Euc4) (c_q : ℝ),
          0 < c_q → γM 0 = zG₀ → HasDerivAt γM v_M 0 →
          fderiv ℝ r2bTorusQ zG₀ v_M = c_q →
          (∀ᶠ r in 𝓝[>] (0 : ℝ), G (γM r) ∉ F '' K_ret ∧ nF (γM r) < 1) → 0 ≤ a_pr := by
        intro γM v_M c_q hcq0 hγ0 hγ_hd hq_val hev_bad
        have hdF_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), dF (γM r) < δ_c ^ 2 := by
          have hm := (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hγ0.symm ▸ hΨ_ev)
          have hloc_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (euc4FstCLM (Ψ (γM r))) u_s < r_loc := by
            have hca : ContinuousAt (fun r => euc4FstCLM (Ψ (γM r))) 0 :=
              (euc4FstCLM.continuous.continuousAt.comp (hγ0.symm ▸ hΨ_cd.continuousAt)).comp hγ_hd.continuousAt
            have hval0 : euc4FstCLM (Ψ (γM 0)) = u_s := by
              rw [hγ0, hΨ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 = u_s
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            exact (hca.tendsto.mono_left nhdsWithin_le_nhds) (Metric.isOpen_ball.mem_nhds (by rw [hval0]; exact Metric.mem_ball_self hrloc0))
          filter_upwards [hm, hev_bad, hloc_ev] with r hr ⟨hnotF, hnF_lt⟩ hdist_u
          by_contra hge; push Not at hge
          have hdu_ge : δ_c ≤ ‖euc4FstCLM (Ψ (γM r)) - u_c‖ := by
            nlinarith [norm_nonneg (euc4FstCLM (Ψ (γM r)) - u_c)]
          have hu_A : euc4FstCLM (Ψ (γM r)) ∈ A_ret := hrloc _ hdist_u hdu_ge
          have hv_D : ‖euc4SndCLM (Ψ (γM r))‖ ≤ 1 := by
            dsimp only [nF] at hnF_lt; nlinarith [norm_nonneg (euc4SndCLM (Ψ (γM r)))]
          refine hnotF ⟨Ψ (γM r), ?_, hr.2.2.2.1⟩
          refine ⟨(euc4FstCLM (Ψ (γM r)), euc4SndCLM (Ψ (γM r))), ⟨hu_A, mem_closedBall_zero_iff.mpr hv_D⟩, ?_⟩
          exact euc2ProdToEuc4_euc4ToEuc2Prod (Ψ (γM r))
        have hdF_hd : HasDerivAt (dF ∘ γM) (-a_pr * c_q) 0 := by
          have hc := (hγ0.symm ▸ (hdF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
          rw [hdF_eq_qG, ContinuousLinearMap.smul_apply, smul_eq_mul, hq_val] at hc; exact hc
        by_contra hneg; push Not at hneg
        have ho := (Asymptotics.isLittleO_iff.mp hdF_hd.isLittleO) (show 0 < (-a_pr * c_q) / 2 by nlinarith)
        obtain ⟨r, hr, hdr, hr0⟩ := ((ho.filter_mono nhdsWithin_le_nhds).and (hdF_lt.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r))).exists
        have hd0 : dF (γM 0) = δ_c ^ 2 := by
          dsimp only [dF, dF0]; rw [hγ0, hΨ0]
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 - u_c‖ ^ 2 = δ_c ^ 2
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, show u_s - u_c = δ_c • e_rad by dsimp only [u_s]; abel,
            norm_smul, Real.norm_of_nonneg hδc0.le, herad_norm, mul_one]
        simp only [Function.comp_apply, hd0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
        have := (abs_le.mp hr).1
        nlinarith
      have hnorm_sub_rot : ∀ (u : Euc 2), ‖u‖ = 1 → ∀ t : ℝ,
          ‖rotAngle2D t u - torusBaseE0‖ ^ 2 = 2 - 2 * (Real.cos t * u 0 - Real.sin t * u 1) := fun u hu t => by
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq t]
      have hapr_nn : 0 ≤ a_pr := by
        rcases hθφ_ne with hθ1 | hφ1
        · let σ : ℝ := if 0 < θ_s.1 1 then 1 else -1
          have hστ : 0 < σ * θ_s.1 1 := by
            dsimp only [σ]; split_ifs with h
            · linarith
            · have : θ_s.1 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hθ1; linarith
          let v_rot : Euc4 := euc2ProdToEuc4
            (((1 + (1 / 4 : ℝ) * w₀.1 0) * σ) • rotAngle2D (Real.pi / 2) θ_s.1, 0)
          let M_sl : ℝ := |fderiv ℝ nF zG₀ v_rot| + 2
          let γM : ℝ → Euc4 := fun r => torusThickMap (rotAngle2D (σ * r) θ_s.1) φ_s.1 ((1 - M_sl * r) • w₀.1)
          have hγ0 : γM 0 = zG₀ := by simp [γM, zG₀, rotAngle2D_zero]
          have hγ_hd : HasDerivAt γM (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) 0 := by
            have hrot : HasDerivAt (fun r : ℝ => rotAngle2D (σ * r) θ_s.1) (σ • rotAngle2D (Real.pi / 2) θ_s.1) 0 := by
              have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D (σ * r) θ_s.1) i)
                  (fun i => (σ • rotAngle2D (Real.pi / 2) θ_s.1) i) 0 := by
                refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
                · have h1 := (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).sub
                    (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
                · have h1 := (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).add
                    (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
              exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
            have hsc0 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 0))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 0) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 0)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hsc1 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 1))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 1) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 1)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hp1 := hsc0.smul hrot
            have hp2 := hsc1.smul_const φ_s.1
            have hcomb := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hp1.prodMk hp2)
            convert hcomb using 1
            · funext r; simp [γM, torusThickMap]
            · ext i; fin_cases i <;> simp [v_rot, v_tor_at, euc2ProdToEuc4, rotAngle2D_zero] <;> ring
          have hqM_hd : HasDerivAt (r2bTorusQ ∘ γM) (2 * σ * θ_s.1 1) 0 := by
            have hev_q : (r2bTorusQ ∘ γM) =ᶠ[𝓝 (0 : ℝ)]
                fun r => (2 - 2 * (Real.cos (σ * r) * θ_s.1 0 - Real.sin (σ * r) * θ_s.1 1)) +
                  ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
              have hMpos : 0 < M_sl := by positivity
              filter_upwards [Ioo_mem_nhds (show -(1 / M_sl) < 0 by positivity) (show (0 : ℝ) < 1 / M_sl by positivity)] with r ⟨hr1, hr2⟩
              have hvn : ‖(1 - M_sl * r) • w₀.1‖ ≤ 2 := by
                have h1 : |M_sl * r| < 1 := by
                  rw [abs_mul, abs_of_pos hMpos]; rw [abs_lt]; constructor
                  · have := (lt_div_iff₀' hMpos).mp hr1; linarith
                  · have := (lt_div_iff₀' hMpos).mp hr2; linarith
                rw [norm_smul, norm_eq_one_of_boundaryS1 w₀, mul_one, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
              have hv0 : -4 < ((1 - M_sl * r) • w₀.1) 0 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              have hv1 : -4 < ((1 - M_sl * r) • w₀.1) 1 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              let θr : BoundaryS1 := ⟨rotAngle2D (σ * r) θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
              obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θr) (φ := φ_s) hv0 hv1
              change r2bTorusQ (torusThickMap θr.1 φ_s.1 ((1 - M_sl * r) • w₀.1)) = _
              simp only [r2bTorusQ, hθ_e, hφ_e]
              rw [hnorm_sub_rot θ_s.1 (norm_eq_one_of_boundaryS1 θ_s) (σ * r)]
            have hd := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
              (((((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).sub
                (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))).const_mul 2)).add
              (hasDerivAt_const (0 : ℝ) (‖φ_s.1 - torusBaseE0‖ ^ 2))
            have hd' : HasDerivAt (fun r => (2 - 2 * (Real.cos (σ * r) * θ_s.1 0 - Real.sin (σ * r) * θ_s.1 1)) +
                ‖φ_s.1 - torusBaseE0‖ ^ 2) (2 * σ * θ_s.1 1) 0 := by
              convert hd using 1; simp; ring
            exact hd'.congr_of_eventuallyEq hev_q
          have hq_val : fderiv ℝ r2bTorusQ zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) = 2 * σ * θ_s.1 1 :=
            ((hγ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).unique hqM_hd
          refine hfrom_curve γM _ (2 * σ * θ_s.1 1) (by nlinarith) hγ0 hγ_hd hq_val ?_
          have hnM_hd : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ v_rot - 2 * M_sl) 0 := by
            have hc := (hγ0.symm ▸ (hnF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
            rw [map_add, map_smul, hdnF_v0, smul_eq_mul] at hc; convert hc using 1; ring
          have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), nF (γM r) < 1 := by
            have hsn : fderiv ℝ nF zG₀ v_rot - 2 * M_sl < 0 := by dsimp only [M_sl]; linarith [(abs_le.mp le_rfl).2]
            have ho := (Asymptotics.isLittleO_iff.mp hnM_hd.isLittleO) (show 0 < -(fderiv ℝ nF zG₀ v_rot - 2 * M_sl) / 2 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hn0 : nF (γM 0) = 1 := by
              dsimp only [nF]; rw [hγ0, hΨ0]
              change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
            simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).2]
          have hqM_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 16 < r2bTorusQ (γM r) := by
            have ho := (Asymptotics.isLittleO_iff.mp hqM_hd.isLittleO) (show 0 < σ * θ_s.1 1 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hq0 : r2bTorusQ (γM 0) = 1 / 16 := by
              rw [hγ0]; obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
              simp only [r2bTorusQ, hθ, hφ]; exact hseam
            simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).1]
          have hMpos : 0 < M_sl := by positivity
          filter_upwards [hqM_gt, hnM_lt, Ioo_mem_nhdsGT (inv_pos.mpr hMpos)] with r hqr hnr ⟨hr0, hr1⟩
          refine ⟨?_, hnr⟩
          have hMr_lt : M_sl * r < 1 := (lt_inv_iff₀' hMpos).mp hr1
          let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
          let θr : BoundaryS1 := ⟨rotAngle2D (σ * r) θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
          have hv0 : -4 < vc.1 0 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          have hv1 : -4 < vc.1 1 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θr) (φ := φ_s) hv0 hv1
          have hq_gt' : (1 / 16 : ℝ) < ‖θr.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
            simpa [γM, r2bTorusQ, hθ_e, hφ_e, vc, θr] using hqr
          exact hinter θr φ_s vc hq_gt'.le (ne_of_gt hq_gt')
        · let σ : ℝ := if 0 < φ_s.1 1 then 1 else -1
          have hσφ : 0 < σ * φ_s.1 1 := by
            dsimp only [σ]; split_ifs with h
            · linarith
            · have : φ_s.1 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hφ1; linarith
          let v_rot : Euc4 := euc2ProdToEuc4
            (0, ((1 + (1 / 4 : ℝ) * w₀.1 1) * σ) • rotAngle2D (Real.pi / 2) φ_s.1)
          let M_sl : ℝ := |fderiv ℝ nF zG₀ v_rot| + 2
          let γM : ℝ → Euc4 := fun r => torusThickMap θ_s.1 (rotAngle2D (σ * r) φ_s.1) ((1 - M_sl * r) • w₀.1)
          have hγ0 : γM 0 = zG₀ := by simp [γM, zG₀, rotAngle2D_zero]
          have hγ_hd : HasDerivAt γM (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) 0 := by
            have hrot : HasDerivAt (fun r : ℝ => rotAngle2D (σ * r) φ_s.1) (σ • rotAngle2D (Real.pi / 2) φ_s.1) 0 := by
              have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D (σ * r) φ_s.1) i)
                  (fun i => (σ • rotAngle2D (Real.pi / 2) φ_s.1) i) 0 := by
                refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
                · have h1 := (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).sub
                    (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
                · have h1 := (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).add
                    (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
              exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
            have hsc0 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 0))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 0) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 0)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hsc1 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 1))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 1) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 1)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hp1 := hsc0.smul_const θ_s.1
            have hp2 := hsc1.smul hrot
            have hcomb := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hp1.prodMk hp2)
            convert hcomb using 1
            · funext r; simp [γM, torusThickMap]
            · ext i; fin_cases i <;> simp [v_rot, v_tor_at, euc2ProdToEuc4, rotAngle2D_zero] <;> ring
          have hqM_hd : HasDerivAt (r2bTorusQ ∘ γM) (2 * σ * φ_s.1 1) 0 := by
            have hev_q : (r2bTorusQ ∘ γM) =ᶠ[𝓝 (0 : ℝ)]
                fun r => ‖θ_s.1 - torusBaseE0‖ ^ 2 +
                  (2 - 2 * (Real.cos (σ * r) * φ_s.1 0 - Real.sin (σ * r) * φ_s.1 1)) := by
              have hMpos : 0 < M_sl := by positivity
              filter_upwards [Ioo_mem_nhds (show -(1 / M_sl) < 0 by positivity) (show (0 : ℝ) < 1 / M_sl by positivity)] with r ⟨hr1, hr2⟩
              have hvn : ‖(1 - M_sl * r) • w₀.1‖ ≤ 2 := by
                have h1 : |M_sl * r| < 1 := by
                  rw [abs_mul, abs_of_pos hMpos]; rw [abs_lt]; constructor
                  · have := (lt_div_iff₀' hMpos).mp hr1; linarith
                  · have := (lt_div_iff₀' hMpos).mp hr2; linarith
                rw [norm_smul, norm_eq_one_of_boundaryS1 w₀, mul_one, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
              have hv0 : -4 < ((1 - M_sl * r) • w₀.1) 0 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              have hv1 : -4 < ((1 - M_sl * r) • w₀.1) 1 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              let φr : BoundaryS1 := ⟨rotAngle2D (σ * r) φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
              obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φr) hv0 hv1
              change r2bTorusQ (torusThickMap θ_s.1 φr.1 ((1 - M_sl * r) • w₀.1)) = _
              simp only [r2bTorusQ, hθ_e, hφ_e]
              rw [hnorm_sub_rot φ_s.1 (norm_eq_one_of_boundaryS1 φ_s) (σ * r)]
            have hd := (hasDerivAt_const (0 : ℝ) (‖θ_s.1 - torusBaseE0‖ ^ 2)).add
              ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
                (((((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).sub
                  (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))).const_mul 2))
            have hd' : HasDerivAt (fun r => ‖θ_s.1 - torusBaseE0‖ ^ 2 +
                (2 - 2 * (Real.cos (σ * r) * φ_s.1 0 - Real.sin (σ * r) * φ_s.1 1))) (2 * σ * φ_s.1 1) 0 := by
              convert hd using 1; simp; ring
            exact hd'.congr_of_eventuallyEq hev_q
          have hq_val : fderiv ℝ r2bTorusQ zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) = 2 * σ * φ_s.1 1 :=
            ((hγ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd).unique hqM_hd
          refine hfrom_curve γM _ (2 * σ * φ_s.1 1) (by nlinarith) hγ0 hγ_hd hq_val ?_
          have hnM_hd : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ v_rot - 2 * M_sl) 0 := by
            have hc := (hγ0.symm ▸ (hnF_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd
            rw [map_add, map_smul, hdnF_v0, smul_eq_mul] at hc; convert hc using 1; ring
          have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), nF (γM r) < 1 := by
            have hsn : fderiv ℝ nF zG₀ v_rot - 2 * M_sl < 0 := by dsimp only [M_sl]; linarith [(abs_le.mp le_rfl).2]
            have ho := (Asymptotics.isLittleO_iff.mp hnM_hd.isLittleO) (show 0 < -(fderiv ℝ nF zG₀ v_rot - 2 * M_sl) / 2 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hn0 : nF (γM 0) = 1 := by
              dsimp only [nF]; rw [hγ0, hΨ0]
              change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
            simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).2]
          have hqM_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 16 < r2bTorusQ (γM r) := by
            have ho := (Asymptotics.isLittleO_iff.mp hqM_hd.isLittleO) (show 0 < σ * φ_s.1 1 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hq0 : r2bTorusQ (γM 0) = 1 / 16 := by
              rw [hγ0]; obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
              simp only [r2bTorusQ, hθ, hφ]; exact hseam
            simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0, smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).1]
          have hMpos : 0 < M_sl := by positivity
          filter_upwards [hqM_gt, hnM_lt, Ioo_mem_nhdsGT (inv_pos.mpr hMpos)] with r hqr hnr ⟨hr0, hr1⟩
          refine ⟨?_, hnr⟩
          have hMr_lt : M_sl * r < 1 := (lt_inv_iff₀' hMpos).mp hr1
          let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
          let φr : BoundaryS1 := ⟨rotAngle2D (σ * r) φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
          have hv0 : -4 < vc.1 0 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          have hv1 : -4 < vc.1 1 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φr) hv0 hv1
          have hq_gt' : (1 / 16 : ℝ) < ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φr.1 - torusBaseE0‖ ^ 2 := by
            simpa [γM, r2bTorusQ, hθ_e, hφ_e, vc, φr] using hqr
          exact hinter θ_s φr vc hq_gt'.le (ne_of_gt hq_gt')
      have hapr_ne : a_pr ≠ 0 := div_ne_zero (by positivity) haq_ne
      exact lt_of_le_of_ne hapr_nn hapr_ne.symm
    -- Now apply `HasStrictFDerivAt` to `dF`, `nF`, `r2bTorusQ` at `zG₀` + `hproj_seam`!
    let B_sl : ℝ := 4 * ‖fderiv ℝ nF zG₀‖ + 1
    have hBpos : 0 < B_sl := by positivity
    let η_err : ℝ := min (1 / 20) (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1)))
    have hη_pos : 0 < η_err := lt_min (by norm_num) (by positivity)
    have hη_20 : η_err ≤ 1 / 20 := min_le_left _ _
    have hη_a : η_err ≤ a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1)) := min_le_right _ _
    have hdF_o := (Asymptotics.isLittleO_iff.mp (hdF_cd.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    have hnF_o := (Asymptotics.isLittleO_iff.mp (hnF_cd.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    have hQ_o := (Asymptotics.isLittleO_iff.mp (hQ_cdG.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hdF_o hnF_o hQ_o
    obtain ⟨pd1, hpd1, pd2, hpd2, hdF_pair⟩ := hdF_o
    obtain ⟨pn1, hpn1, pn2, hpn2, hnF_pair⟩ := hnF_o
    obtain ⟨pq1, hpq1, pq2, hpq2, hQ_pair⟩ := hQ_o
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.mem_nhds_iff.mp
      (hΨ_ev.and (hpd1.and (hpd2.and (hpn1.and (hpn2.and (hpq1.and hpq2))))))
    have hc_dnF : Continuous (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
        fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1)) :=
      (fderiv ℝ nF zG₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    have hc_Q : Continuous (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2) :=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2)
    have hO_p : IsOpen {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1) ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 < 1 / 4} :=
      (isOpen_lt continuous_const hc_dnF).inter (isOpen_lt hc_Q continuous_const)
    have hp0_O : ((θ_s, φ_s), w₀) ∈ {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1) ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 < 1 / 4} :=
      ⟨by linarith [hdnF_v0], by change ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 < 1 / 4; linarith [hseam]⟩
    obtain ⟨r_p1, hrp10, hrp1_sub⟩ := Metric.isOpen_iff.mp hO_p ((θ_s, φ_s), w₀) hp0_O
    -- Also bound `dist (torusThickMap θ φ w) zG₀ < r_b / 4` and `q(θ, φ) - 1/16 < r_b / 64` near `((θ_s, φ_s), w₀)`:
    have hO_p2 : IsOpen {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        dist (torusThickMap p.1.1.1 p.1.2.1 p.2.1) zG₀ < r_b / 4 ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256} :=
      (isOpen_lt ((s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))).dist continuous_const) continuous_const).inter
        (isOpen_lt (hc_Q.sub continuous_const) continuous_const)
    have hp0_O2 : ((θ_s, φ_s), w₀) ∈ {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        dist (torusThickMap p.1.1.1 p.1.2.1 p.2.1) zG₀ < r_b / 4 ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256} :=
      ⟨by simp [zG₀]; positivity, by
        change ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256
        rw [show ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 from hseam]; simp; positivity⟩
    obtain ⟨r_p2, hrp20, hrp2_sub⟩ := Metric.isOpen_iff.mp hO_p2 ((θ_s, φ_s), w₀) hp0_O2
    let r_p : ℝ := min r_p1 r_p2
    let ε_p : ℝ := min (r_b / 4) (1 / 2)
    refine ⟨r_p, ε_p, lt_min hrp10 hrp20, lt_min (by positivity) (by norm_num),
      fun ⟨⟨θ, φ⟩, w⟩ hdist hp_mem s hs0 hs_le => ?_⟩
    have hO1 := hrp1_sub (hdist.trans_le (min_le_left _ _))
    have hO2 := hrp2_sub (hdist.trans_le (min_le_right _ _))
    obtain ⟨θ_p, φ_p, t, hp_seam, ht0, ht1, hq_lb, hdθ, hdφ⟩ := hproj_seam θ φ hp_mem hO1.2.le
    let z_p : Euc4 := torusThickMap θ_p.1 φ_p.1 w.1
    let z_1 : Euc4 := torusThickMap θ.1 φ.1 w.1
    let z_2 : Euc4 := torusThickMap θ.1 φ.1 ((1 + s) • w.1)
    have hz1_zp : ‖z_1 - z_p‖ ≤ 4 * t := by
      have hw0' : |1 + (1 / 4 : ℝ) * w.1 0| ≤ 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
        rw [abs_le]; constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
      have hw1' : |1 + (1 / 4 : ℝ) * w.1 1| ≤ 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
        rw [abs_le]; constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
      have hsq : ‖z_1 - z_p‖ ^ 2 = (1 + (1 / 4 : ℝ) * w.1 0) ^ 2 * ‖θ.1 - θ_p.1‖ ^ 2 +
          (1 + (1 / 4 : ℝ) * w.1 1) ^ 2 * ‖φ.1 - φ_p.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [z_1, z_p, torusThickMap, euc2ProdToEuc4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; ring
      have h0s : (1 + (1 / 4 : ℝ) * w.1 0) ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hw0').1, (abs_le.mp hw0').2]
      have h1s : (1 + (1 / 4 : ℝ) * w.1 1) ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hw1').1, (abs_le.mp hw1').2]
      nlinarith [norm_nonneg (z_1 - z_p), norm_nonneg (θ.1 - θ_p.1), norm_nonneg (φ.1 - φ_p.1)]
    have hz2_z1 : z_2 - z_1 = s • v_tor_at θ φ w.1 := by
      ext i; fin_cases i <;> simp [z_2, z_1, torusThickMap, v_tor_at, euc2ProdToEuc4] <;> ring
    have hz2_z1_n : ‖z_2 - z_1‖ = (1 / 4 : ℝ) * s := by
      rw [hz2_z1, norm_smul, Real.norm_of_nonneg hs0.le]
      have hsq : ‖v_tor_at θ φ w.1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        have hθ1 := EuclideanSpace.norm_sq_eq θ.1
        have hφ1 := EuclideanSpace.norm_sq_eq φ.1
        have hw1 := EuclideanSpace.norm_sq_eq w.1
        rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at hθ1
        rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at hφ1
        rw [norm_eq_one_of_boundaryS1 w, one_pow, Fin.sum_univ_two] at hw1
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [v_tor_at, euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 hw1 ⊢
        nlinarith
      nlinarith [norm_nonneg (v_tor_at θ φ w.1)]
    have hz2_zp_n : ‖z_2 - z_p‖ ≤ 4 * t + s := by
      have : z_2 - z_p = (z_2 - z_1) + (z_1 - z_p) := by abel
      rw [this]; calc ‖(z_2 - z_1) + (z_1 - z_p)‖ ≤ ‖z_2 - z_1‖ + ‖z_1 - z_p‖ := norm_add_le _ _
        _ ≤ 4 * t + s := by linarith
    have ht_sm : t < r_b / 16 := by linarith [hq_lb, hO2.2]
    have hdist_zp : dist z_p zG₀ < r_b := by
      have htri := dist_triangle z_p z_1 zG₀
      rw [dist_eq_norm, norm_sub_rev] at htri
      linarith [hO2.1]
    have hdist_z2 : dist z_2 zG₀ < r_b := by
      have htri := dist_triangle z_2 z_1 zG₀
      rw [dist_eq_norm] at htri
      linarith [hO2.1, hs_le.trans (min_le_left _ _)]
    have hpr_zp := hrb_sub hdist_zp
    have hpr_z2 := hrb_sub hdist_z2
    refine ⟨hpr_z2.1.1, fun hmem_F => ?_⟩
    rcases hmem_F with ⟨z_r, hzr_K, hEq_r⟩
    have hΨ2 : Ψ z_2 = z_r :=
      hrF_inj hpr_z2.1.2.2.1 (Metric.self_subset_thickening hrF0 _ hzr_K) (hpr_z2.1.2.2.2.1.trans hEq_r.symm)
    rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨hur, hvr⟩, rfl⟩
    have hdF2_ge : δ_c ^ 2 ≤ dF z_2 := by
      dsimp only [dF, dF0]; rw [hΨ2]
      change δ_c ^ 2 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).1 - u_c‖ ^ 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hAret_ge u_r hur]
    have hnF2_le : nF z_2 ≤ 1 := by
      dsimp only [nF]; rw [hΨ2]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).2‖ ^ 2 ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [mem_closedBall_zero_iff.mp hvr, norm_nonneg v_r]
    -- Values at `z_p` (on seam!):
    let α_p : BoundaryS1 := seamParam.symm ⟨(θ_p, φ_p), hp_seam⟩
    have hsp_p : seamParam α_p = ⟨(θ_p, φ_p), hp_seam⟩ := seamParam.apply_symm_apply _
    have hgl_p := hglue α_p (boundaryS1ToD2 w); rw [hsp_p] at hgl_p
    have hΨp : Ψ z_p = euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1) :=
      hrF_inj hpr_zp.1.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_c + δ_c • α_p.1, w.1), ⟨hgl_p.1, sphere_subset_closedBall w.2⟩, rfl⟩)
        (hpr_zp.1.2.2.2.1.trans hgl_p.2.symm)
    have hdFp : dF z_p = δ_c ^ 2 := by
      dsimp only [dF, dF0]; rw [hΨp]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1))).1 - u_c‖ ^ 2 = δ_c ^ 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδc0.le,
        norm_eq_one_of_boundaryS1 α_p, mul_one]
    have hnFp : nF z_p = 1 := by
      dsimp only [nF]; rw [hΨp]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1))).2‖ ^ 2 = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w]; norm_num
    have hq_z2 : r2bTorusQ z_2 = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have hvn : ‖(1 + s) • w.1‖ ≤ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
        linarith [hs_le.trans (min_le_right _ _)]
      have hv0 : -4 < ((1 + s) • w.1) 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
      have hv1 : -4 < ((1 + s) • w.1) 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      simp only [z_2, r2bTorusQ, hθ_e, hφ_e]
    have hq_zp : r2bTorusQ z_p = 1 / 16 := by
      have hv0 : -4 < w.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le; linarith [(abs_le.mp this).1]
      have hv1 : -4 < w.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le; linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_p) (φ := φ_p) hv0 hv1
      simp only [z_p, r2bTorusQ, hθ_e, hφ_e]; exact hp_seam
    -- Apply strict derivative bounds to `(z_2, z_p)`:
    have hpd := (abs_le.mp (Real.norm_eq_abs _ ▸ hdF_pair hpr_z2.2.1 hpr_zp.2.2.1)).2
    have hpn := (abs_le.mp (Real.norm_eq_abs _ ▸ hnF_pair hpr_z2.2.2.2.1 hpr_zp.2.2.2.2.1)).1
    have hpq := (abs_le.mp (Real.norm_eq_abs _ ▸ hQ_pair hpr_z2.2.2.2.2.2.1 hpr_zp.2.2.2.2.2.2)).2
    rw [hdFp, hdF_eq_qG, ContinuousLinearMap.smul_apply, smul_eq_mul] at hpd
    rw [hnFp] at hpn
    rw [hq_z2, hq_zp] at hpq
    -- Case split `t ≤ s / (B_sl + 1)` vs `t > s / (B_sl + 1)`!
    by_cases hcase : t ≤ s / (B_sl + 1)
    · have hlin_n : fderiv ℝ nF zG₀ (z_2 - z_p) ≥ (3 / 2 : ℝ) * s - B_sl * t := by
        have hsp : z_2 - z_p = s • v_tor_at θ φ w.1 + (z_1 - z_p) := by rw [← hz2_z1]; abel
        rw [hsp, map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nF zG₀ (z_1 - z_p)| ≤ ‖fderiv ℝ nF zG₀‖ * (4 * t) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nF zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left hz1_zp (norm_nonneg _))
        have h1 := (abs_le.mp hbd).1
        dsimp only [B_sl]; nlinarith [hO1.1]
      have hBt : B_sl * t ≤ s := by
        have := mul_le_mul_of_nonneg_left hcase hBpos.le
        have hfrac : B_sl * (s / (B_sl + 1)) ≤ s := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        exact this.trans hfrac
      have hts : t ≤ s := hcase.trans (div_le_self hs0.le (by linarith))
      nlinarith [hη_20, hpn, hnF2_le, hz2_zp_n]
    · push Not at hcase
      have hts : s < (B_sl + 1) * t := (div_lt_iff₀ (by positivity : 0 < B_sl + 1)).mp hcase
      have ht_pos : 0 < t := lt_trans (by positivity) hcase
      have hdq_lb : (1 / 16 : ℝ) * t - η_err * (4 * t + s) ≤ fderiv ℝ r2bTorusQ zG₀ (z_2 - z_p) := by
        nlinarith [hpq, hq_lb, hz2_zp_n]
      have hdF_ub : dF z_2 - δ_c ^ 2 ≤ -(a_pr / 16) * t + (a_pr + 1) * η_err * (4 * t + s) := by
        nlinarith [hpd, hdq_lb, hz2_zp_n]
      have hsum : 4 * t + s < (4 + B_sl + 1) * t := by linarith
      have hη_mul : (a_pr + 1) * η_err * (4 * t + s) ≤ (a_pr / 128) * t := by
        have h1 : (a_pr + 1) * η_err * (4 * t + s) ≤
            (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) * ((4 + B_sl + 1) * t) := by
          have ha1 : 0 < a_pr + 1 := by positivity
          have hstep1 : (a_pr + 1) * η_err ≤ (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) :=
            mul_le_mul_of_nonneg_left hη_a ha1.le
          exact mul_le_mul hstep1 hsum.le (by linarith) (by positivity)
        have h2 : (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) * ((4 + B_sl + 1) * t) =
            (a_pr / 128) * t := by
          field_simp [show (a_pr + 1 : ℝ) ≠ 0 by positivity, show (4 + B_sl + 1 : ℝ) ≠ 0 by positivity]
        linarith
      nlinarith [hdF_ub, hdF2_ge]
  -- Cover compact `torusPuncturedBdry × BoundaryS1` with finite subcover:
  let S_bdry : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := torusPuncturedBdry ×ˢ Set.univ
  have hSbdry_cpt : IsCompact S_bdry := by
    have hcl : IsClosed torusPuncturedBdry :=
      isClosed_eq
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
        continuous_const
    exact hcl.isCompact.prod isCompact_univ
  have hloc_tot : ∀ p₀ : (BoundaryS1 × BoundaryS1) × BoundaryS1,
      ∃ (r_p ε_p : ℝ), 0 < r_p ∧ 0 < ε_p ∧
        (p₀.1 ∈ torusPuncturedBdry →
          ∀ p : (BoundaryS1 × BoundaryS1) × BoundaryS1, dist p p₀ < r_p → p.1 ∈ torusPunctured2D →
            ∀ s : ℝ, 0 < s → s ≤ ε_p →
              torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1) ∈ V_G ∧
              G (torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1)) ∉ F '' K_ret) := fun p₀ => by
    by_cases h : p₀.1 ∈ torusPuncturedBdry
    · obtain ⟨r_p, ε_p, hrp, hεp, hprop⟩ := hloc_seam p₀ h
      exact ⟨r_p, ε_p, hrp, hεp, fun _ => hprop⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h' => absurd h' h⟩
  choose r_p ε_p hrp0 hεp0 hloc_p using hloc_tot
  obtain ⟨fs, hfs_sub, hfs_cov⟩ := hSbdry_cpt.elim_finite_subcover_image
    (U := fun p₀ => Metric.ball p₀ (r_p p₀)) (fun _ _ => Metric.isOpen_ball)
    (fun p hp => Set.mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (hrp0 p)⟩)
  let U_seam : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := ⋃ p₀ ∈ fs, Metric.ball p₀ (r_p p₀)
  have hUseam_open : IsOpen U_seam := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let ε_near : ℝ := if hne : fs.Nonempty then (fs.image ε_p).min' (hne.image ε_p) else 1
  have hεnear0 : 0 < ε_near := by
    dsimp only [ε_near]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨p₀, _, rfl⟩; exact hεp0 p₀
    · exact zero_lt_one
  -- Piece 2: compact remainder `K_far := (torusPunctured2D ×ˢ univ) \ U_seam` avoids `F '' K_ret` completely!
  let K_far_dom : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := (torusPunctured2D ×ˢ Set.univ) \ U_seam
  have hKfar_cpt : IsCompact K_far_dom := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).diff hUseam_open
  let K_far_img : Set Euc4 := (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1) '' K_far_dom
  have hKfar_img_cpt : IsCompact K_far_img :=
    hKfar_cpt.image (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  have hFKret_cl : IsClosed (F '' K_ret) := (hKret_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hF_dom)).isClosed
  let W_far : Set Euc4 := V_G ∩ G ⁻¹' (F '' K_ret)ᶜ
  have hWfar_open : IsOpen W_far :=
    (hG_cd.continuousOn.mono hrG_sub).isOpen_inter_preimage Metric.isOpen_thickening hFKret_cl.isOpen_compl
  have hKfar_sub : K_far_img ⊆ W_far := by
    rintro _ ⟨⟨⟨θ, φ⟩, w⟩, ⟨⟨hmem, _⟩, hnotU⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hrG0 _ ⟨((θ, φ), boundaryS1ToD2 w), ⟨hmem, trivial⟩, rfl⟩, ?_⟩
    have hnotB : (θ, φ) ∉ torusPuncturedBdry := fun hb => hnotU (hfs_cov ⟨hb, Set.mem_univ w⟩)
    exact hinter θ φ (boundaryS1ToD2 w) hmem hnotB
  obtain ⟨r_far, hrfar0, hrfar_sub⟩ := hKfar_img_cpt.exists_thickening_subset_open hWfar_open hKfar_sub
  let ε₀ : ℝ := min (min ε_near (r_far / 2)) (min (r_G / 2) 1)
  have hε0_pos : 0 < ε₀ := lt_min (lt_min hεnear0 (by positivity)) (lt_min (by positivity) zero_lt_one)
  refine ⟨ε₀, hε0_pos, fun s hs0 hs_le θ φ hmem w => ?_⟩
  -- Norm of `torusThickMap θ φ ((1+s)•w) - torusThickMap θ φ w` is exactly `(1/4) * s`!
  have hstep_norm : ‖torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1‖ = (1 / 4 : ℝ) * s := by
    have hsq : ‖torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1‖ ^ 2 = ((1 / 4 : ℝ) * s) ^ 2 := by
      have hθ1 := EuclideanSpace.norm_sq_eq θ.1
      have hφ1 := EuclideanSpace.norm_sq_eq φ.1
      have hw1 := EuclideanSpace.norm_sq_eq w.1
      rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at hθ1
      rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at hφ1
      rw [norm_eq_one_of_boundaryS1 w, one_pow, Fin.sum_univ_two] at hw1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [torusThickMap, euc2ProdToEuc4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 hw1 ⊢
      nlinarith
    nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1)]
  have hz_VG : torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ V_G := by
    refine Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ.1 φ.1 w.1, ⟨((θ, φ), boundaryS1ToD2 w), ⟨hmem, trivial⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, hstep_norm]
    linarith [hs_le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hnotG : G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
    rintro ⟨z_m, hzm_M, hEq_m⟩
    have hzeq := hrG_inj hz_VG (Metric.self_subset_thickening hrG0 _ hzm_M) hEq_m.symm
    rcases hzm_M with ⟨⟨⟨θ', φ'⟩, v'⟩, _, rfl⟩
    have hvn : ‖(1 + s) • w.1‖ = 1 + s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
    have hv0 : -4 < ((1 + s) • w.1) 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (0 : Fin 2)).trans (hvn ▸ (by linarith [hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))] : 1 + s ≤ 2))
      linarith [(abs_le.mp this).1]
    have hv1 : -4 < ((1 + s) • w.1) 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (1 : Fin 2)).trans (hvn ▸ (by linarith [hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))] : 1 + s ≤ 2))
      linarith [(abs_le.mp this).1]
    have hv0' : -4 < v'.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2); linarith [(abs_le.mp this).1]
    have hv1' : -4 < v'.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2); linarith [(abs_le.mp this).1]
    obtain ⟨_, hv_a, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
    obtain ⟨_, hv_b, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hv0' hv1'
    have hveq : (1 + s) • w.1 = v'.1 := by
      have := congrArg r2bTorusUnpackV hzeq; rwa [hv_a, hv_b] at this
    have := congrArg norm hveq
    rw [hvn] at this; linarith [mem_closedBall_zero_iff.mp v'.2]
  refine ⟨hrG_sub hz_VG, ?_⟩
  rintro (hF | hG)
  · by_cases hinU : ((θ, φ), w) ∈ U_seam
    · rcases Set.mem_iUnion₂.mp hinU with ⟨p₀, hp₀_fs, hball⟩
      have hne : fs.Nonempty := ⟨p₀, hp₀_fs⟩
      have hs_p₀ : s ≤ ε_p p₀ := by
        have h1 : s ≤ ε_near := hs_le.trans ((min_le_left _ _).trans (min_le_left _ _))
        dsimp only [ε_near] at h1; rw [dif_pos hne] at h1
        exact h1.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_p hp₀_fs))
      exact (hloc_p p₀ (hfs_sub hp₀_fs).1 ((θ, φ), w) (Metric.mem_ball.mp hball) hmem s hs0 hs_p₀).2 hF
    · have hth : torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ Metric.thickening r_far K_far_img := by
        refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 w.1, ⟨((θ, φ), w), ⟨⟨hmem, trivial⟩, hinU⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm, hstep_norm]
        linarith [hs_le.trans ((min_le_left _ _).trans (min_le_right _ _))]
      exact (hrfar_sub hth).2 hF
  · exact hnotG

end SeamRadialStrip

/-! ## Section 3: Unconditional Stage-1 Retained-Base & Punctured-Torus Meridian Caps -/

section Stage1FullMeridianCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Unconditional Stage-1 Retained-Base Meridian Cap (`bdyV2_stage1_retainedBase_meridian_cap_uncond`)**:
Given ANY `S' : V0SecondSphereFamilyGen`, `l : Qv.Q.S.κ`, closed `K_avoid`, and open `U_shell` with
`Set.range (S'.sphere l).core ∪ S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell \ K_avoid`, caps
ANY interior retained-base meridian circle `z ↦ (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1+ε)•z))`
while avoiding **ALL of `K_avoid ∪ (S1.T l).stage.toThickened.thickening`**!
NOTE: Only requires `K_avoid` disjoint from `S1.B.swarmRetainedBase S1.ρ l` (NOT `basisA`/`basisB`!),
so it applies DIRECTLY inside Stage-2 push-down (`BdyV2_04`) where `K_avoid` includes all Stage-2 bodies! -/
theorem bdyV2_stage1_retainedBase_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {u₀ : Euc 2} (hu₀_1 : ‖u₀‖ < 1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_mer : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_mer) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_mer ⊆ U_shell := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  -- 1. Build path `α` in the open retained base from `u₀` to `(S'.x_hit l).1`:
  obtain ⟨α, hα0, hα1, hα_open⟩ := s32c_puncturedDisk_path_avoiding_balls
    ((S1.C l).size_pos (S1.δ l)) ((S1.C l).size_in (S1.δ l)) ((S1.C l).size_gap (S1.δ l))
    hu₀_1 (mem_ball_zero_iff.mp (S'.hx_open l)) hu₀_ret (S'.hx_retained l)
  -- 2. Get hit-point meridian cap avoiding `K_avoid ∪ (S1.T l).stage.toThickened.thickening`:
  obtain ⟨ε_hit, hεhit0, hHit_cap⟩ :=
    bdyV2_stage1_hit_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hRet_avoid hRet_shell
  -- 3. Compact collar along `α`: `F '' (Set.range α ×ˢ S¹)` is strictly away from `K_avoid ∪ K_tor` and inside `U_shell`!
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        rw [show {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} =
            ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} by ext u; simp]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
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
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (hMod_cpt.image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  let K_path : Set Euc4 := (fun p : unitInterval × BoundaryS1 => euc2ProdToEuc4 (α p.1, p.2.1)) '' Set.univ
  have hKpath_cpt : IsCompact K_path := isCompact_univ.image
    (euc2ProdToEuc4CLM.continuous.comp ((α.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  let W_ok : Set Euc4 := Metric.thickening r_inj K_ret ∩ F ⁻¹' (U_shell ∩ (K_avoid ∪ K_tor)ᶜ)
  have hWok_open : IsOpen W_ok :=
    (hOK.2.1.continuousOn.mono hr_inj_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter (hK_cl.union hKtor_cl).isOpen_compl)
  have hKpath_sub : K_path ⊆ W_ok := by
    rintro _ ⟨⟨t, w⟩, _, rfl⟩
    have hzK : euc2ProdToEuc4 (α t, w.1) ∈ K_ret :=
      ⟨(α t, w.1), ⟨⟨(hα_open t).1.le, fun j => ((hα_open t).2 j).le⟩, sphere_subset_closedBall w.2⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hr_inj0 K_ret hzK,
      hRet_shell (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩), ?_⟩
    rintro (hK | hKt)
    · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩) hK
    · rcases Set.mem_iUnion.mp hKt with ⟨j, hj⟩
      have hmem_inter : F (euc2ProdToEuc4 (α t, w.1)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hj⟩
      rw [(S1.t l).hbase_inter_torus j] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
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
      have huEq : (p.1 : Euc 2) = α t := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [huEq] at hpj; linarith [(hα_open t).2 j]
  obtain ⟨r_p, hrp0, hrp_sub⟩ := hKpath_cpt.exists_thickening_subset_open hWok_open hKpath_sub
  let ε₀ : ℝ := min ε_hit (r_p / 2)
  refine ⟨ε₀, lt_min hεhit0 (by positivity), fun ε hε0 hε_le => ?_⟩
  obtain ⟨D_hit, hDhit_bdry, hDhit_avoid, hDhit_shell⟩ :=
    hHit_cap ε hε0 (hε_le.trans (min_le_left _ _))
  have hH_ok : ∀ p : unitInterval × BoundaryS1,
      euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1) ∈ W_ok := fun p => by
    refine hrp_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (α p.1, p.2.1), ⟨p, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1) - euc2ProdToEuc4 (α p.1, p.2.1) =
      euc2ProdToEuc4 (0, ε • p.2.1) by ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1)‖ ^ 2 = ε ^ 2 := by
      have hp1 := EuclideanSpace.norm_sq_eq p.2.1
      rw [norm_eq_one_of_boundaryS1 p.2, one_pow, Fin.sum_univ_two] at hp1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hp1 ⊢
      nlinarith
    have hlt : ε < r_p := by linarith [hε_le.trans (min_le_right _ _)]
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1))]
  let H_slide : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     (hOK.2.1.continuousOn.mono hr_inj_sub).comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hH_ok p).1⟩
  let γ₀ : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)),
     (H_slide.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
       change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
  obtain ⟨D_mer, hDmer_bdry, hDmer_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_hit γ₀ H_slide
    (fun z => by change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)); rw [hα0])
    (fun z => by change F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = D_hit (boundaryS1ToD2 z); rw [hα1, hDhit_bdry z])
  refine ⟨D_mer, hDmer_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hbad
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact Set.disjoint_left.mp hDhit_avoid ⟨w', hw'⟩ hbad
    · rw [← hp] at hbad; rw [S1.stage1_thickening_eq l] at hbad
      rcases hbad with hK | hRet | hKt
      · exact (hH_ok p).2.2 (Or.inl hK)
      · rw [hRet_eq] at hRet; rcases hRet with ⟨z_r, hzr_K, hEq⟩
        have hzeq := hr_inj (hH_ok p).1 (Metric.self_subset_thickening hr_inj0 K_ret hzr_K) hEq.symm
        rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨_, hvr⟩, rfl⟩
        have hveq : (1 + ε) • p.2.1 = v_r := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have := congrArg norm hveq
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one] at this
        linarith [mem_closedBall_zero_iff.mp hvr]
      · exact (hH_ok p).2.2 (Or.inr hKt)
  · rintro _ ⟨w, rfl⟩
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact hDhit_shell ⟨w', hw'⟩
    · exact hp ▸ (hH_ok p).2.1

set_option maxHeartbeats 1200000 in
/-- **Unconditional Stage-1 Punctured-Torus Meridian Cap Along Any Safe Path (`bdyV2_stage1_torus_meridian_cap_uncond_of_path`)**:
Given ANY path `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` inside `torusPunctured2D` from `(θ₀, φ₀)` to
the seam `torusPuncturedBdry` whose image `(S1.t l).torusMap j (torusThickMap (γ s).1 (γ s).2 w)` lies in
`U_shell \ K_avoid`, produces `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a continuous meridian cap
`D_tor : C(ClosedD2, M)` with boundary `w ↦ (S1.t l).torusMap j (torusThickMap θ₀ φ₀ ((1+ε)•w))` avoiding
**ALL of `K_avoid ∪ (S1.T l).stage.toThickened.thickening`** inside `U_shell`!
Works BOTH for Stage 1 (arbitrary `(θ₀, φ₀)`) AND for Stage-2 commutator anchors `(s32cOrthoS1, torusBaseE0)` /
`(torusBaseE0, s32cOrthoS1)` where `K_avoid` includes all Stage-2 bodies (which only meet `S1.T l` on `basisA ∪ basisB`)! -/
theorem bdyV2_stage1_torus_meridian_cap_uncond_of_path
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ0 : γ 0 = (θ₀, φ₀)) (hγ1 : γ 1 ∈ torusPuncturedBdry) (hγ_mem : ∀ s, γ s ∈ torusPunctured2D)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hγ_ok : ∀ (s : unitInterval) (w : BoundaryS1),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∉ K_avoid ∧
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let θ_s : BoundaryS1 := (γ 1).1
  let φ_s : BoundaryS1 := (γ 1).2
  let α_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hγ1⟩
  have hsp_s : (S1.t l).seamParam j α_s = ⟨(θ_s, φ_s), hγ1⟩ := ((S1.t l).seamParam j).apply_symm_apply _
  let u_c : Euc 2 := (S1.C l).u j
  let δ_c : ℝ := (S1.δ l).1 j
  have hδc0 : 0 < δ_c := (S1.C l).size_pos (S1.δ l) j
  let e_rad : Euc 2 := α_s.1
  have herad : ‖e_rad‖ = 1 := norm_eq_one_of_boundaryS1 α_s
  let u_s : Euc 2 := u_c + δ_c • e_rad
  -- Basic retained base compact sets:
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hAret_cl : IsClosed A_ret :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        rw [show {u : Euc 2 | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖} =
            ⋂ m : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖} by ext u; simp]
        exact isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle |
      ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hum⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), hum, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hRet_eq : S1.B.swarmRetainedBase S1.ρ l = F '' K_ret := by rw [hKret_eq]; rfl
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  -- Closed union of ALL OTHER Stage-1 tori `j' ≠ j`:
  let K_other : Set M := ⋃ (j' : Fin (S1.C l).g) (_ : j' ≠ j), (S1.t l).torusMap j' '' modelPuncturedTorus4D
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  have hKother_cl : IsClosed K_other := isClosed_iUnion_of_finite fun j' =>
    isClosed_iUnion_of_finite fun _ =>
      (hMod_cpt.image_of_continuousOn (((S1.t l).htor_cd j').continuousOn.mono ((S1.t l).htor_dom j'))).isClosed
  -- Seam gluing helper on `u_c + δ_c • α`:
  have hseam_in_Aret : ∀ α : BoundaryS1, u_c + δ_c • α.1 ∈ A_ret ∧ ‖u_c + δ_c • α.1‖ < 1 ∧
      ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖(u_c + δ_c • α.1) - (S1.C l).u m‖ := fun α => by
    have h1 : ‖u_c + δ_c • α.1‖ < 1 := by
      calc ‖u_c + δ_c • α.1‖ ≤ ‖u_c‖ + ‖δ_c • α.1‖ := norm_add_le _ _
        _ = ‖u_c‖ + δ_c := by rw [norm_smul, Real.norm_of_nonneg hδc0.le, norm_eq_one_of_boundaryS1 α, mul_one]
        _ < 1 := (S1.C l).size_in (S1.δ l) j
    have hdist_j : ‖(u_c + δ_c • α.1) - u_c‖ = δ_c := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδc0.le, norm_eq_one_of_boundaryS1 α, mul_one]
    have hm_gt : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖(u_c + δ_c • α.1) - (S1.C l).u m‖ := fun m hmj => by
      have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - u_c‖ - ‖(u_c + δ_c • α.1) - u_c‖ ≤
          ‖((S1.C l).u m - u_c) - ((u_c + δ_c • α.1) - u_c)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - u_c) - ((u_c + δ_c • α.1) - u_c) = (S1.C l).u m - (u_c + δ_c • α.1) by abel,
        norm_sub_rev ((S1.C l).u m) _, hdist_j] at htri
      linarith
    refine ⟨⟨h1.le, fun m => ?_⟩, h1, hm_gt⟩
    by_cases hmj : m = j
    · subst hmj; exact hdist_j.ge
    · exact (hm_gt m hmj).le
  have hglue_all : ∀ (α : BoundaryS1) (v : ClosedD2),
      u_c + δ_c • α.1 ∈ A_ret ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap ((S1.t l).seamParam j α).1.1.1 ((S1.t l).seamParam j α).1.2.1 v.1) := fun α v => by
    let p_att : attachingRegion := ⟨(⟨α.1, sphere_subset_closedBall α.2⟩, v), α.2⟩
    exact ⟨(hseam_in_Aret α).1, (S1.t l).hseam_glue j p_att⟩
  have hAret_local : ∀ α : BoundaryS1, ∃ r_loc > 0,
      ∀ u : Euc 2, dist u (u_c + δ_c • α.1) < r_loc → δ_c ≤ ‖u - u_c‖ → u ∈ A_ret := fun α => by
    let O : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 ∧ ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖}
    have hO_open : IsOpen O :=
      (isOpen_lt continuous_norm continuous_const).inter
        (by
          rw [show {u : Euc 2 | ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖} =
              ⋂ m : Fin (S1.C l).g, ⋂ (_ : m ≠ j), {u : Euc 2 | (S1.δ l).1 m < ‖u - (S1.C l).u m‖} by ext u; simp]
          exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨r_loc, hrl0, hrl_sub⟩ := Metric.isOpen_iff.mp hO_open _ ⟨(hseam_in_Aret α).2.1, (hseam_in_Aret α).2.2⟩
    refine ⟨r_loc, hrl0, fun u hu hdj => ?_⟩
    have hmem := hrl_sub hu
    refine ⟨hmem.1.le, fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj; exact hdj
    · exact (hmem.2 m hmj).le
  -- Find `t_max > 0` so `u_s + t • e_rad` (`0 < t ≤ t_max`) stays strictly inside open retained base!
  obtain ⟨r_s_loc, hrsl0, hrsl_sub⟩ := hAret_local α_s
  let O_s : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 ∧ ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖}
  have hOs_open : IsOpen O_s :=
    (isOpen_lt continuous_norm continuous_const).inter
      (by
        rw [show {u : Euc 2 | ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖} =
            ⋂ m : Fin (S1.C l).g, ⋂ (_ : m ≠ j), {u : Euc 2 | (S1.δ l).1 m < ‖u - (S1.C l).u m‖} by ext u; simp]
        exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨r_o, hro0, hro_sub⟩ := Metric.isOpen_iff.mp hOs_open u_s ⟨(hseam_in_Aret α_s).2.1, (hseam_in_Aret α_s).2.2⟩
  let t_max : ℝ := r_o / 2
  have htmax0 : 0 < t_max := half_pos hro0
  have hray_in : ∀ t : ℝ, 0 ≤ t → t ≤ t_max →
      u_s + t • e_rad ∈ O_s ∧ u_s + t • e_rad ∈ A_ret ∧ ‖(u_s + t • e_rad) - u_c‖ = δ_c + t := fun t ht0 ht_le => by
    have hdist_u : dist (u_s + t • e_rad) u_s < r_o := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, herad, mul_one]; linarith
    have hOs := hro_sub hdist_u
    have hdc : ‖(u_s + t • e_rad) - u_c‖ = δ_c + t := by
      rw [show (u_s + t • e_rad) - u_c = (δ_c + t) • e_rad by dsimp only [u_s]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), herad, mul_one]
    refine ⟨hOs, ⟨hOs.1.le, fun m => ?_⟩, hdc⟩
    by_cases hmj : m = j
    · subst hmj; rw [hdc]; linarith
    · exact (hOs.2 m hmj).le
  have houtside : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : ClosedD2,
      euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1)) ∉ G '' modelPuncturedTorus4D := fun t ht0 ht_le v => by
    have hu_eq : u_c + (δ_c + t) • e_rad = u_s + t • e_rad := by dsimp only [u_s]; module
    rw [hu_eq]
    have hri := hray_in t ht0.le ht_le
    have hzK : euc2ProdToEuc4 (u_s + t • e_rad, v.1) ∈ K_ret := ⟨(_, v.1), ⟨hri.2.1, v.2⟩, rfl⟩
    refine ⟨hKret_sub hzK, fun hmemG => ?_⟩
    have hmem_inter : F (euc2ProdToEuc4 (u_s + t • e_rad, v.1)) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (G '' modelPuncturedTorus4D) :=
      ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hmemG⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    have hz2 : handleToEuc4 p ∈ K_ret := by
      rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
      by_cases hmj : m = j
      · subst hmj; exact hpj.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri : ‖(S1.C l).u m - u_c‖ - ‖(p.1 : Euc 2) - u_c‖ ≤
            ‖((S1.C l).u m - u_c) - ((p.1 : Euc 2) - u_c)‖ := norm_sub_norm_le _ _
        rw [show ((S1.C l).u m - u_c) - ((p.1 : Euc 2) - u_c) = (S1.C l).u m - (p.1 : Euc 2) by abel,
          norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
        linarith
    have huEq : (p.1 : Euc 2) = u_s + t • e_rad := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [huEq, hri.2.2] at hpj; linarith
  have hinter : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D → (θ, φ) ∉ torusPuncturedBdry →
      G (torusThickMap θ.1 φ.1 v.1) ∉ F '' K_ret := fun θ φ v hmem hnotB hmemF => by
    have hmem_inter : G (torusThickMap θ.1 φ.1 v.1) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (G '' modelPuncturedTorus4D) :=
      ⟨by rw [← hKret_eq]; exact hmemF, ⟨_, ⟨((θ, φ), v), ⟨hmem, trivial⟩, rfl⟩, rfl⟩⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    let α_p : BoundaryS1 := ⟨δ_c⁻¹ • ((p.1 : Euc 2) - u_c), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδc0.le), hpj, inv_mul_cancel₀ hδc0.ne']⟩
    have hup : (p.1 : Euc 2) = u_c + δ_c • α_p.1 := by
      dsimp only [α_p]; rw [smul_smul, mul_inv_cancel₀ hδc0.ne', one_smul, add_sub_cancel]
    have hgl_p := (hglue_all α_p p.2).2
    rw [← hup] at hgl_p
    have hGeq : G (torusThickMap ((S1.t l).seamParam j α_p).1.1.1 ((S1.t l).seamParam j α_p).1.2.1 p.2.1) =
        G (torusThickMap θ.1 φ.1 v.1) := hgl_p.symm.trans hEq
    have hM1 : torusThickMap ((S1.t l).seamParam j α_p).1.1.1 ((S1.t l).seamParam j α_p).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(((S1.t l).seamParam j α_p).1, p.2), ⟨le_of_eq ((S1.t l).seamParam j α_p).2.symm, trivial⟩, rfl⟩
    have hM2 : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D := ⟨((θ, φ), v), ⟨hmem, trivial⟩, rfl⟩
    have hzeq := (S1.t l).htor_inj j hM1 hM2 hGeq
    have hv0a : -4 < p.2.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1]
    have hv1a : -4 < p.2.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1]
    have hv0b : -4 < v.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1]
    have hv1b : -4 < v.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1]
    obtain ⟨_, _, hθa, hφa⟩ := r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j α_p).1.1) (φ := ((S1.t l).seamParam j α_p).1.2) hv0a hv1a
    obtain ⟨_, _, hθb, hφb⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0b hv1b
    have hQeq := congrArg r2bTorusQ hzeq
    simp only [r2bTorusQ, hθa, hφa, hθb, hφb] at hQeq
    exact hnotB (hQeq.symm.trans ((S1.t l).seamParam j α_p).2)
  -- Invoke the 4 building blocks:
  -- (1) Radial strip `[0, t₀]` along `u_s + t • e_rad` avoiding `G '' modelPuncturedTorus4D`:
  obtain ⟨t₀, ε_st, ht00, ht0_le, hεst0, hStrip_G⟩ :=
    bdyV2_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      hδc0 herad (fun α v => ⟨hKret_sub ⟨(_, v.1), ⟨(hglue_all α v).1, v.2⟩, rfl⟩, (hglue_all α v).2⟩)
      htmax0 houtside
  -- (2) Retained-base meridian cap at `u₁ := u_s + t₀ • e_rad` (strictly in open retained base!):
  let u₁ : Euc 2 := u_s + t₀ • e_rad
  have hu₁_ray := hray_in t₀ ht00.le ht0_le
  have hu₁_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u₁ - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; rw [hu₁_ray.2.2]; linarith
    · exact hu₁_ray.1.2 m hmj
  obtain ⟨ε_u1, hεu10, hCap_u1⟩ :=
    bdyV2_stage1_retainedBase_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hRet_avoid hRet_shell hu₁_ray.1.1 hu₁_ret
  -- (3) Seam normal homotopy between `G(torusThickMap θ_s φ_s ((1+ε)•w))` and `F(u_s, (1+ε)•w)` avoiding `K_avoid ∪ K_other ∪ F''K_ret ∪ G''M`:
  have hSeam_ok_ext : ∀ w : BoundaryS1,
      F (euc2ProdToEuc4 (u_s, w.1)) ∉ (K_avoid ∪ K_other) ∧ F (euc2ProdToEuc4 (u_s, w.1)) ∈ U_shell := fun w => by
    have hzK : euc2ProdToEuc4 (u_s, w.1) ∈ K_ret := ⟨(u_s, w.1), ⟨(hseam_in_Aret α_s).1, sphere_subset_closedBall w.2⟩, rfl⟩
    refine ⟨?_, hRet_shell (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩)⟩
    rintro (hK | hKo)
    · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩) hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      have hmem_inter : F (euc2ProdToEuc4 (u_s, w.1)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j' '' modelPuncturedTorus4D) :=
        ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hj'm⟩
      rw [(S1.t l).hbase_inter_torus j'] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
      have hz2 : handleToEuc4 p ∈ K_ret := by
        rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
        by_cases hmj' : m = j'
        · subst hmj'; exact hpj'.ge
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj'
          have htri : ‖(S1.C l).u m - (S1.C l).u j'‖ - ‖(p.1 : Euc 2) - (S1.C l).u j'‖ ≤
              ‖((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j')‖ := norm_sub_norm_le _ _
          rw [show ((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j') = (S1.C l).u m - (p.1 : Euc 2) by abel,
            norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
          linarith
      have huEq : (p.1 : Euc 2) = u_s := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [huEq] at hpj'
      linarith [(hseam_in_Aret α_s).2.2 j' hj'ne]
  obtain ⟨ε_sm, hεsm0, hSeam_H⟩ :=
    bdyV2_seam_normal_homotopy_clear hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAret_cpt hKret_sub hKret_inj
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) hγ1 (hseam_in_Aret α_s).1
      (fun v => by have h := (hglue_all α_s v).2; rw [hsp_s] at h; exact h)
      (hK_cl.union hKother_cl) hU_open hSeam_ok_ext
  -- (4) Global punctured-torus normal collar avoiding `F '' K_ret ∪ G '' modelPuncturedTorus4D`:
  obtain ⟨ε_col, hεcol0, hCol_G⟩ :=
    bdyV2_torus_collar_avoids_base hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAret_cpt hKret_sub hKret_inj
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) hδc0 hglue_all (fun u hu => hu.2 j) hAret_local hinter
  -- (5) Compact clearance on the radial strip `[0, t₀]` (against `K_avoid ∪ K_other` & `V_F`, inside `U_shell`)
  --     AND on the torus path `γ` (against `K_avoid ∪ K_other`, inside `U_shell`):
  let K_strip_0 : Set Euc4 := (fun p : unitInterval × BoundaryS1 =>
    euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1)) '' Set.univ
  have hKstrip_cpt : IsCompact K_strip_0 := isCompact_univ.image
    (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  let W_strip : Set Euc4 := Metric.thickening r_F K_ret ∩ F ⁻¹' (U_shell ∩ (K_avoid ∪ K_other)ᶜ)
  have hWstrip_open : IsOpen W_strip :=
    (hOK.2.1.continuousOn.mono hrF_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)
  have hKstrip_sub : K_strip_0 ⊆ W_strip := by
    rintro _ ⟨⟨s, w⟩, _, rfl⟩
    have hst0 : 0 ≤ (s : ℝ) * t₀ := mul_nonneg s.2.1 ht00.le
    have hst_le : (s : ℝ) * t₀ ≤ t_max := (mul_le_of_le_one_left ht00.le s.2.2).trans ht0_le
    have hri := hray_in ((s : ℝ) * t₀) hst0 hst_le
    have hzK : euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad, w.1) ∈ K_ret :=
      ⟨(_, w.1), ⟨hri.2.1, sphere_subset_closedBall w.2⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hrF0 K_ret hzK,
      hRet_shell (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩), ?_⟩
    rintro (hK | hKo)
    · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩) hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      have hmem_inter : F (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad, w.1)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j' '' modelPuncturedTorus4D) :=
        ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hj'm⟩
      rw [(S1.t l).hbase_inter_torus j'] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
      have hz2 : handleToEuc4 p ∈ K_ret := by
        rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
        by_cases hmj' : m = j'
        · subst hmj'; exact hpj'.ge
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj'
          have htri : ‖(S1.C l).u m - (S1.C l).u j'‖ - ‖(p.1 : Euc 2) - (S1.C l).u j'‖ ≤
              ‖((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j')‖ := norm_sub_norm_le _ _
          rw [show ((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j') = (S1.C l).u m - (p.1 : Euc 2) by abel,
            norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
          linarith
      have huEq : (p.1 : Euc 2) = u_s + ((s : ℝ) * t₀) • e_rad := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [huEq] at hpj'; linarith [hri.1.2 j' hj'ne]
  obtain ⟨r_st, hrst0, hrst_sub⟩ := hKstrip_cpt.exists_thickening_subset_open hWstrip_open hKstrip_sub
  let K_γ_0 : Set Euc4 := (fun p : unitInterval × BoundaryS1 =>
    torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ_0 := isCompact_univ.image
    (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  let W_γ : Set Euc4 := UG ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_other)ᶜ)
  have hWγ_open : IsOpen W_γ :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)
  have hKγ_sub : K_γ_0 ⊆ W_γ := by
    rintro _ ⟨⟨s, w⟩, _, rfl⟩
    refine ⟨(S1.t l).htor_dom j ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩,
      (hγ_ok s w).2, ?_⟩
    rintro (hK | hKo)
    · exact (hγ_ok s w).1 hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_disj hj'ne.symm)
        ⟨_, ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩ hj'm
  obtain ⟨r_γ, hrγ0, hrγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open hWγ_open hKγ_sub
  -- Assemble the final `ε₀ > 0` and glue `H_path` + `H_seam` + `H_strip` + `D_u1`!
  let ε₀ : ℝ := min (min (min ε_st ε_u1) (min ε_sm ε_col)) (min (r_st / 2) (r_γ / 2))
  have hε0_pos : 0 < ε₀ :=
    lt_min (lt_min (lt_min hεst0 hεu10) (lt_min hεsm0 hεcol0)) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε0_pos, fun ε hε0 hε_le => ?_⟩
  have hε_st : ε ≤ ε_st := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_u1 : ε ≤ ε_u1 := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_sm : ε ≤ ε_sm := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_col : ε ≤ ε_col := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_rst : ε ≤ r_st / 2 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rγ : ε ≤ r_γ / 2 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D_u1, hDu1_bdry, hDu1_avoid, hDu1_shell⟩ := hCap_u1 ε hε0 hε_u1
  obtain ⟨H_seam, hHsm0, hHsm1, hHsm_avoid, hHsm_shell⟩ := hSeam_H ε hε0 hε_sm
  have hHst_ok : ∀ p : unitInterval × BoundaryS1,
      euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1) ∈ W_strip := fun p => by
    refine hrst_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1), ⟨p, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1) -
        euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1) = euc2ProdToEuc4 (0, ε • p.2.1) by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1)‖ ^ 2 = ε ^ 2 := by
      have hp1 := EuclideanSpace.norm_sq_eq p.2.1
      rw [norm_eq_one_of_boundaryS1 p.2, one_pow, Fin.sum_univ_two] at hp1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hp1 ⊢
      nlinarith
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1))]
  have hHγ_ok : ∀ p : unitInterval × BoundaryS1,
      torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) ∈ W_γ := fun p => by
    refine hrγ_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1, ⟨p, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) -
        torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1‖ ^ 2 = ((1 / 4 : ℝ) * ε) ^ 2 := by
      have hθ1 := EuclideanSpace.norm_sq_eq (γ p.1).1.1
      have hφ1 := EuclideanSpace.norm_sq_eq (γ p.1).2.1
      have hw1 := EuclideanSpace.norm_sq_eq p.2.1
      rw [norm_eq_one_of_boundaryS1 (γ p.1).1, one_pow, Fin.sum_univ_two] at hθ1
      rw [norm_eq_one_of_boundaryS1 (γ p.1).2, one_pow, Fin.sum_univ_two] at hφ1
      rw [norm_eq_one_of_boundaryS1 p.2, one_pow, Fin.sum_univ_two] at hw1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [torusThickMap, euc2ProdToEuc4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 hw1 ⊢
      nlinarith
    nlinarith [norm_nonneg (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) -
      torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1)]
  let H_strip : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1)),
     (hOK.2.1.continuousOn.mono hrF_sub).comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hHst_ok p).1⟩
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
             ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
       fun p => (hHγ_ok p).1⟩
  obtain ⟨H_12, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H_path H_seam (fun w => by
    rw [hHsm0 w]; rfl)
  obtain ⟨H_all, hHall_0, hHall_1, hHall_sub⟩ := r2b_homotopy_trans H_12 H_strip (fun w => by
    rw [hH12_1 w, hHsm1 w]; change F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) =
      F (euc2ProdToEuc4 (u_s + ((0 : ℝ) * t₀) • e_rad, (1 + ε) • w.1)); simp)
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => G (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1)),
     (H_path.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
       change G (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)) = _; rw [hγ0]⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_u1 γ_in H_all
    (fun w => by rw [hHall_0 w, hH12_0 w]; change G (torusThickMap (γ 0).1.1 (γ 0).2.1 _) = _; rw [hγ0]; rfl)
    (fun w => by
      rw [hHall_1 w, hDu1_bdry w]
      change F (euc2ProdToEuc4 (u_s + ((1 : ℝ) * t₀) • e_rad, (1 + ε) • w.1)) = _
      simp [u₁])
  have hAvoid_piece : ∀ y, (∃ p, H_path p = y) ∨ (∃ p, H_seam p = y) ∨ (∃ p, H_strip p = y) →
      y ∉ (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧ y ∈ U_shell := by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨?_, (hHγ_ok p).2.1⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact (hHγ_ok p).2.2 (Or.inl hK)
      · exact (hCol_G ε hε0 hε_col (γ p.1).1 (γ p.1).2 (hγ_mem p.1) p.2).2 (Or.inl (hRet_eq ▸ hRet))
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          exact (hCol_G ε hε0 hε_col (γ p.1).1 (γ p.1).2 (hγ_mem p.1) p.2).2 (Or.inr hj')
        · exact (hHγ_ok p).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))
    · refine ⟨?_, hHsm_shell ⟨p, rfl⟩⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inl (Or.inl (Or.inl hK)))
      · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inl (Or.inr (hRet_eq ▸ hRet)))
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inr hj')
        · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩
            (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))))
    · refine ⟨?_, (hHst_ok p).2.1⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact (hHst_ok p).2.2 (Or.inl hK)
      · rw [hRet_eq] at hRet; rcases hRet with ⟨z_r, hzr_K, hEq⟩
        have hzeq := hrF_inj (hHst_ok p).1 (Metric.self_subset_thickening hrF0 K_ret hzr_K) hEq.symm
        rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨_, hvr⟩, rfl⟩
        have hveq : (1 + ε) • p.2.1 = v_r := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have := congrArg norm hveq
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one] at this
        linarith [mem_closedBall_zero_iff.mp hvr]
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          exact (hStrip_G ((p.1 : ℝ) * t₀) (mul_nonneg p.1.2.1 ht00.le)
            (mul_le_of_le_one_left ht00.le p.1.2.2) ε hε0 hε_st p.2).2 hj'
        · exact (hHst_ok p).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hbad
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact Set.disjoint_left.mp hDu1_avoid ⟨w', hw'⟩ hbad
    · rcases hHall_sub p with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases hH12_sub q with ⟨q', hq'⟩ | ⟨q', hq'⟩
        · exact (hAvoid_piece _ (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩)).1 hbad
        · exact (hAvoid_piece _ (Or.inr (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩))).1 hbad
      · exact (hAvoid_piece _ (Or.inr (Or.inr ⟨q, hq.trans hp⟩))).1 hbad
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact hDu1_shell ⟨w', hw'⟩
    · rcases hHall_sub p with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases hH12_sub q with ⟨q', hq'⟩ | ⟨q', hq'⟩
        · exact (hAvoid_piece _ (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩)).2
        · exact (hAvoid_piece _ (Or.inr (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩))).2
      · exact (hAvoid_piece _ (Or.inr (Or.inr ⟨q, hq.trans hp⟩))).2

/-- **Unconditional Stage-1 Punctured-Torus Meridian Cap (`bdyV2_stage1_torus_meridian_cap_uncond`)**:
Wrapper for ANY `(θ₀, φ₀) ∈ torusPunctured2D` when `K_avoid` avoids the full Stage-1 thickening `(S1.T l).stage.toThickened.thickening`! -/
theorem bdyV2_stage1_torus_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_avoid)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨-, -, -, γ, -, -, -, -, -, -, -, -, -, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact subset_union_left
  refine bdyV2_stage1_torus_meridian_cap_uncond_of_path Qv hLift S1 S2_r1 S' l j θ₀ φ₀ γ hγ0 hγ1 hγ_mem
    hK_cl hU_open hSph_avoid hSph_shell (hS1_avoid.mono_left hRet_sub) (hRet_sub.trans hS1_shell)
    (fun s w => ?_)
  have hpt_S1 : (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∈
      (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨_, ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩⟩)
  exact ⟨Set.disjoint_left.mp hS1_avoid hpt_S1, hS1_shell hpt_S1⟩

end Stage1FullMeridianCaps

#print axioms bdyV2_local_hit_transverse_reflected
#print axioms bdyV2_r2bTorusQ_fderiv_ne_zero
#print axioms bdyV2_stage1_hit_meridian_cap_uncond
#print axioms bdyV2_seam_radial_strip_avoids_torus
#print axioms bdyV2_seam_normal_homotopy_clear
#print axioms bdyV2_torus_collar_avoids_base
#print axioms bdyV2_stage1_retainedBase_meridian_cap_uncond
#print axioms bdyV2_stage1_torus_meridian_cap_uncond_of_path
#print axioms bdyV2_stage1_torus_meridian_cap_uncond

end Poincare4DModern.Core
