import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3GeneralDual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3GermExtension4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalizationWitness4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local Transverse Product Straightening & Manifold Normal Reparametrization (Stage 4 Swarm)

Provides the interface-independent smooth 4D straightening engine for regular framed spheres:
1. **Manifold-level normal reparametrization (`exists_regular_sphere_normal_reparam_M`)** and
   global diffeomorphism pushforward (`CInfFramedSphere.mapDiffeo_regular`), together with
   compactly-supported chart diffeomorphism lifting (`exists_smoothDiffeo4D_of_chart_supported`).
2. **Compactly-supported horizontal shear (`exists_horizontal_shear_straighten_core`)**:
   straightens a local graph `(φ v, v)` to `(0, v)` inside `ball 0 R` while **preserving the
   second `Euc 2` coordinate identically** (so it creates ZERO new intersections with `{v = 0}`).
3. **Explicit `GL⁺(2, ℝ)` smooth path (`exists_gl2_pos_path_to_id`)**: explicit 2D QR
   factorization connecting `I₂` smoothly to any orientation-preserving linear automorphism of `Euc 2`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Manifold Normal Reparametrization, Diffeo Pushforward, & Chart Lift -/

section ManifoldNormalAndDiffeo

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Orientation-reversing smooth reflection `(v₀, v₁) ↦ (-v₀, v₁)` on `Euc 2`. -/
def swarmNormalReflect2D : SmoothEucDiffeo 2 where
  toEquiv :=
    { toFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
      invFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  contDiff_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  contDiff_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

lemma swarmNormalReflect2D_zero : swarmNormalReflect2D.toEquiv 0 = 0 := by
  ext i; fin_cases i <;> simp [swarmNormalReflect2D]

lemma swarmNormalReflect2D_mapsTo_closedD2 :
    MapsTo swarmNormalReflect2D.toEquiv ClosedD2 ClosedD2 := fun v hv => by
  rw [mem_closedBall_zero_iff] at hv ⊢
  have hsq : ‖swarmNormalReflect2D.toEquiv v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swarmNormalReflect2D, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg v, norm_nonneg (swarmNormalReflect2D.toEquiv v)]

/-- Positive scalar normal-fiber scaling `v ↦ c • v` on `Euc 2`. -/
def swarmNormalScale2D (c : ℝ) (hc : 0 < c) : SmoothEucDiffeo 2 where
  toEquiv :=
    { toFun := fun v => c • v
      invFun := fun v => c⁻¹ • v
      left_inv := fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      right_inv := fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] }
  contDiff_toFun := contDiff_id.const_smul c
  contDiff_invFun := contDiff_id.const_smul c⁻¹

lemma swarmNormalScale2D_zero {c : ℝ} (hc : 0 < c) :
    (swarmNormalScale2D c hc).toEquiv 0 = 0 := smul_zero c

lemma swarmNormalScale2D_mapsTo_closedD2 {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    MapsTo (swarmNormalScale2D c hc).toEquiv ClosedD2 ClosedD2 := fun v hv => by
  rw [mem_closedBall_zero_iff] at hv ⊢
  change ‖c • v‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  nlinarith [norm_nonneg v]

private lemma swarm_bij_fderiv_diff {F : Euc4 → Euc4} {z : Euc4}
    (h : Function.Bijective (fderiv ℝ F z)) : DifferentiableAt ℝ F z := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at h
  have heq := h.1 (a₁ := (0 : Euc4)) (a₂ := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (by simp)
  have hf := congrArg (fun u : Euc4 => u 0) heq
  norm_num at hf

/-- Generalizes `exists_regular_sphere_normal_reparam_v3` from `Euc4` to any smooth 4-manifold `M`:
reparametrizes the normal `D²` fiber of an everywhere-regular `CInfFramedSphere M K` by any
`a : SmoothEucDiffeo 2` mapping `ClosedD2` into `ClosedD2`. -/
theorem exists_regular_sphere_normal_reparam_M
    {K : Set M} (D : CInfFramedSphere M K) (a : SmoothEucDiffeo 2)
    (ha : MapsTo a.toEquiv ClosedD2 ClosedD2)
    (hDreg : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w, v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∃ D' : CInfFramedSphere M K,
      (∀ (w : SphereS2) (v : ClosedD2),
        D'.framing (w, v) = D.framing (w, ⟨a.toEquiv v.1, ha v.2⟩)) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (w, v)) ∘ sphereLocalFramedMap4D D' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) := by
  let A : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 :=
    fun p => (p.1, ⟨a.toEquiv p.2.1, ha p.2.2⟩)
  have hA : Continuous A := continuous_fst.prodMk
    ((a.contDiff_toFun.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hAinj : Injective A := fun p q heq => by
    have h1 : p.1 = q.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.1) heq
      exact this
    have h2 : a.toEquiv p.2.1 = a.toEquiv q.2.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) heq
      exact this
    exact Prod.ext h1 (Subtype.ext (a.toEquiv.injective h2))
  let D' : CInfFramedSphere M K :=
    { framing := ⟨D.framing ∘ A, D.framing.continuous.comp hA⟩
      disjoint_K := disjoint_left.mpr (by
        rintro _ ⟨p, rfl⟩ hp
        exact disjoint_left.mp D.disjoint_K (mem_range_self (A p)) hp)
      locally_injective := fun p => by
        obtain ⟨V, hV, hVinj⟩ := D.locally_injective (A p)
        exact ⟨A ⁻¹' V, hA.continuousAt.preimage_mem_nhds hV,
          fun x hx y hy heq => hAinj (hVinj hx hy heq)⟩
      extMap := fun p => D.extMap (p.1, a.toEquiv p.2)
      contMDiff_extMap := D.contMDiff_extMap.comp
        (contDiff_fst.prodMk (a.contDiff_toFun.comp contDiff_snd)).contMDiff
      extMap_eq := fun w v => D.extMap_eq w ⟨a.toEquiv v.1, ha v.2⟩ }
  refine ⟨D', fun _ _ => rfl, fun w v => ?_⟩
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  let Ψ := a.v3NormalLift
  have hΨz : Ψ.toEquiv z = euc2ProdToEuc4 (sphereLocalCoord4D w, a.toEquiv v.1) := by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, a.toEquiv (euc4ToEuc2Prod z).2) = _
    dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hComp : sphereLocalFramedMap4D D' w = sphereLocalFramedMap4D D w ∘ Ψ.toEquiv := by
    funext x
    change D.extMap (sphereLocalParam4D w (euc4ToEuc2Prod x).1, a.toEquiv (euc4ToEuc2Prod x).2) =
      D.extMap (sphereLocalParam4D w (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hBijL : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.framing (w, ⟨a.toEquiv v.1, ha v.2⟩)) ∘
        sphereLocalFramedMap4D D w) (Ψ.toEquiv z)) := by
    rw [hΨz]; exact hDreg w ⟨a.toEquiv v.1, ha v.2⟩
  have hDiffL := swarm_bij_fderiv_diff hBijL
  rw [hComp]
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (D.framing (w, ⟨a.toEquiv v.1, ha v.2⟩)) ∘ sphereLocalFramedMap4D D w) ∘
      Ψ.toEquiv) z)
  rw [fderiv_comp z hDiffL (Ψ.contDiff_toFun.differentiable (by simp) z)]
  exact hBijL.comp (Ψ.bijective_fderiv z)

/-- Push an everywhere-regular `CInfFramedSphere M K` forward along any global `SmoothDiffeo4D M`. -/
theorem exists_regular_sphere_mapDiffeo_M
    {K : Set M} (D : CInfFramedSphere M K) (Ψ : SmoothDiffeo4D M)
    (hClear : Disjoint (Ψ '' Set.range D.framing) K)
    (hDreg : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w, v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∃ D' : CInfFramedSphere M K,
      (∀ (w : SphereS2) (v : ClosedD2), D'.framing (w, v) = Ψ (D.framing (w, v))) ∧
      (∀ p : Euc 3 × Euc 2, D'.extMap p = Ψ (D.extMap p)) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (w, v)) ∘ sphereLocalFramedMap4D D' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) := by
  let D' : CInfFramedSphere M K :=
    { framing := ⟨Ψ ∘ D.framing, Ψ.continuous.comp D.framing.continuous⟩
      disjoint_K := by
        change Disjoint (Set.range (Ψ ∘ D.framing)) K
        rw [Set.range_comp]; exact hClear
      locally_injective := fun p => by
        obtain ⟨V, hV, hVinj⟩ := D.locally_injective p
        exact ⟨V, hV, fun x hx y hy heq => hVinj hx hy (Ψ.injective heq)⟩
      extMap := Ψ ∘ D.extMap
      contMDiff_extMap := Ψ.contMDiff_fwd.comp D.contMDiff_extMap
      extMap_eq := fun w v => congrArg Ψ (D.extMap_eq w v) }
  refine ⟨D', fun _ _ => rfl, fun _ => rfl, fun w v => ?_⟩
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  let y := D.framing (w, v)
  let e1 := chartAt Euc4 y
  let e2 := chartAt Euc4 (Ψ y)
  have hy_eq : sphereLocalFramedMap4D D w z = y := by
    dsimp only [z, y, sphereLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D, D.extMap_eq]
  let T : Euc4 → Euc4 := e2 ∘ Ψ ∘ e1.symm
  let Tinv : Euc4 → Euc4 := e1 ∘ Ψ.symm ∘ e2.symm
  have hT_cd : ContDiffAt ℝ ∞ T (e1 y) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e1.symm (e1 y) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
        (e1.map_source (mem_chart_source Euc4 y))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ y := Ψ.contMDiff_fwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e2 (Ψ y) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ y))
        (mem_chart_source Euc4 (Ψ y))
    have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ e1.symm) (e1 y) := by
      have : e1.symm (e1 y) = y := e1.left_inv (mem_chart_source Euc4 y)
      exact (this ▸ h2).comp (e1 y) h1
    have h321 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T (e1 y) := by
      have : (Ψ ∘ e1.symm) (e1 y) = Ψ y := congrArg Ψ (e1.left_inv (mem_chart_source Euc4 y))
      exact (this ▸ h3).comp (e1 y) h21
    exact contMDiffAt_iff_contDiffAt.mp h321
  have hTinv_cd : ContDiffAt ℝ ∞ Tinv (e2 (Ψ y)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e2.symm (e2 (Ψ y)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Ψ y))
        (e2.map_source (mem_chart_source Euc4 (Ψ y)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.symm (Ψ y) := Ψ.contMDiff_bwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e1 y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
        (mem_chart_source Euc4 y)
    have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ.symm ∘ e2.symm) (e2 (Ψ y)) := by
      have : e2.symm (e2 (Ψ y)) = Ψ y := e2.left_inv (mem_chart_source Euc4 (Ψ y))
      exact (this ▸ h2).comp (e2 (Ψ y)) h1
    have h321 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Tinv (e2 (Ψ y)) := by
      have : (Ψ.symm ∘ e2.symm) (e2 (Ψ y)) = y := by
        change Ψ.toHomeomorph.symm (e2.symm (e2 (Ψ y))) = y
        rw [e2.left_inv (mem_chart_source Euc4 (Ψ y))]; exact Ψ.toHomeomorph.symm_apply_apply y
      exact (this ▸ h3).comp (e2 (Ψ y)) h21
    exact contMDiffAt_iff_contDiffAt.mp h321
  have hT_ev : (Tinv ∘ T) =ᶠ[𝓝 (e1 y)] id := by
    have hopen : IsOpen (e1.target ∩ e1.symm ⁻¹' (Ψ ⁻¹' e2.source)) :=
      e1.continuousOn_symm.isOpen_inter_preimage e1.open_target (e2.open_source.preimage Ψ.continuous)
    have hmem : e1 y ∈ e1.target ∩ e1.symm ⁻¹' (Ψ ⁻¹' e2.source) := by
      refine ⟨e1.map_source (mem_chart_source Euc4 y), ?_⟩
      change Ψ (e1.symm (e1 y)) ∈ e2.source
      rw [e1.left_inv (mem_chart_source Euc4 y)]; exact mem_chart_source Euc4 (Ψ y)
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change e1 (Ψ.toHomeomorph.symm (e2.symm (e2 (Ψ (e1.symm u))))) = u
    have hu2 : Ψ (e1.symm u) ∈ e2.source := hu.2
    rw [e2.left_inv hu2, Ψ.toHomeomorph.symm_apply_apply, e1.right_inv hu.1]
  have hT_bij : Function.Bijective (fderiv ℝ T (e1 y)) := by
    have hTeq : T (e1 y) = e2 (Ψ y) := by
      change e2 (Ψ (e1.symm (e1 y))) = e2 (Ψ y)
      rw [e1.left_inv (mem_chart_source Euc4 y)]
    have hcomp : (fderiv ℝ Tinv (T (e1 y))).comp (fderiv ℝ T (e1 y)) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp (e1 y) (hTeq.symm ▸ hTinv_cd.differentiableAt (by simp))
        (hT_cd.differentiableAt (by simp)), hT_ev.fderiv_eq, fderiv_id]
    have hinj : Injective (fderiv ℝ T (e1 y)) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hL_bij : Function.Bijective (fderiv ℝ (e1 ∘ sphereLocalFramedMap4D D w) z) := hDreg w v
  have hL_diff := swarm_bij_fderiv_diff hL_bij
  have hEv : (e2 ∘ sphereLocalFramedMap4D D' w) =ᶠ[𝓝 z] (T ∘ (e1 ∘ sphereLocalFramedMap4D D w)) := by
    have hcont_loc : Continuous (sphereLocalFramedMap4D D w) := by
      unfold sphereLocalFramedMap4D
      refine D.contMDiff_extMap.continuous.comp ?_
      refine Continuous.prodMk ?_ (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous)
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus.continuous.comp
          (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
      · exact contDiff_sphereS2HemisphereMinusOriented.continuous.comp
          (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
    have hmem : z ∈ sphereLocalFramedMap4D D w ⁻¹' e1.source := by
      change sphereLocalFramedMap4D D w z ∈ e1.source; rw [hy_eq]; exact mem_chart_source Euc4 y
    filter_upwards [(e1.open_source.preimage hcont_loc).mem_nhds hmem] with u hu
    change e2 (Ψ (sphereLocalFramedMap4D D w u)) =
      e2 (Ψ (e1.symm (e1 (sphereLocalFramedMap4D D w u))))
    rw [e1.left_inv hu]
  change Function.Bijective (fderiv ℝ (e2 ∘ sphereLocalFramedMap4D D' w) z)
  rw [hEv.fderiv_eq,
    fderiv_comp z (by
      change DifferentiableAt ℝ T (e1 (sphereLocalFramedMap4D D w z))
      rw [hy_eq]; exact hT_cd.differentiableAt (by simp)) hL_diff]
  change Function.Bijective ((fderiv ℝ T (e1 (sphereLocalFramedMap4D D w z))).comp
    (fderiv ℝ (e1 ∘ sphereLocalFramedMap4D D w) z))
  rw [hy_eq]
  exact hT_bij.comp hL_bij

/-- Lift any `SmoothEucDiffeo 4` supported inside `ball 0 R` through an arbitrary smooth injective
regular local chart `Φ : U → M` (`closedBall 0 R ⊆ U`) to a global `SmoothDiffeo4D M` equal to `id`
outside `Φ '' ball 0 R`. -/
theorem exists_smoothDiffeo4D_of_chart_supported
    {U : Set Euc4} {Φ : Euc4 → M} {R : ℝ} (_hR : 0 < R)
    (hU_open : IsOpen U) (hBall_U : closedBall (0 : Euc4) R ⊆ U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    (g : SmoothEucDiffeo 4) (hg_id : ∀ z, z ∉ ball (0 : Euc4) R → g.toEquiv z = z) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ z ∈ closedBall (0 : Euc4) R, Ψ (Φ z) = Φ (g.toEquiv z)) ∧
      (∀ x : M, x ∉ Φ '' ball (0 : Euc4) R → Ψ x = x) ∧
      MapsTo Ψ (Φ '' ball (0 : Euc4) R) (Φ '' ball (0 : Euc4) R) := by
  classical
  obtain ⟨W, inv, hW_open, hC_W, hW_U, hW_inj, hΦW_open, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hU_open (isCompact_closedBall (0 : Euc4) R)
      hBall_U hΦ_cd hΦ_bij (hΦ_inj.mono hBall_U)
  have hg_ball : ∀ z, z ∈ ball (0 : Euc4) R ↔ g.toEquiv z ∈ ball (0 : Euc4) R := fun z => by
    constructor
    · intro hz; by_contra hnot
      have h1 := hg_id (g.toEquiv z) hnot
      have h2 := g.toEquiv.injective h1
      exact hnot (h2.symm ▸ hz)
    · intro hgz; by_contra hnot
      rw [hg_id z hnot] at hgz; exact hnot hgz
  have hgs_id : ∀ z, z ∉ ball (0 : Euc4) R → g.toEquiv.symm z = z := fun z hz => by
    have := hg_id z hz
    exact (g.toEquiv.symm_apply_eq.mpr this.symm)
  have hgs_ball : ∀ z, z ∈ ball (0 : Euc4) R ↔ g.toEquiv.symm z ∈ ball (0 : Euc4) R := fun z => by
    conv_lhs => rw [← g.toEquiv.apply_symm_apply z]
    exact (hg_ball (g.toEquiv.symm z)).symm
  let B_img : Set M := Φ '' ball (0 : Euc4) R
  let C_img : Set M := Φ '' closedBall (0 : Euc4) R
  have hB_open : IsOpen B_img :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_open hΦ_cd hΦ_bij isOpen_ball
      (ball_subset_closedBall.trans hBall_U)
  have hC_cpt : IsCompact C_img :=
    (isCompact_closedBall (0 : Euc4) R).image_of_continuousOn (hΦ_cd.continuousOn.mono hBall_U)
  have hB_sub_W : B_img ⊆ Φ '' W := Set.image_mono (ball_subset_closedBall.trans hC_W)
  have hC_sub_W : C_img ⊆ Φ '' W := Set.image_mono hC_W
  have hfwd_def : ∀ x : M, (if x ∈ Φ '' W then Φ (g.toEquiv (inv x)) else x) =
      (if x ∈ B_img then Φ (g.toEquiv (inv x)) else x) := fun x => by
    by_cases hxB : x ∈ B_img
    · rw [ite_eq_left (hB_sub_W hxB), ite_eq_left hxB]
    · rw [ite_eq_right hxB]
      split_ifs with hxW
      · rcases hxW with ⟨z, hzW, rfl⟩
        rw [hleft z hzW]
        have hzB : z ∉ ball (0 : Euc4) R := fun h => hxB ⟨z, h, rfl⟩
        rw [hg_id z hzB]
      · rfl
  let fwd : M → M := fun x => if x ∈ B_img then Φ (g.toEquiv (inv x)) else x
  let bwd : M → M := fun x => if x ∈ B_img then Φ (g.toEquiv.symm (inv x)) else x
  have hfwd_on_W : ∀ z ∈ W, fwd (Φ z) = Φ (g.toEquiv z) := fun z hzW => by
    change (if Φ z ∈ B_img then Φ (g.toEquiv (inv (Φ z))) else Φ z) = Φ (g.toEquiv z)
    by_cases hzB : z ∈ ball (0 : Euc4) R
    · rw [ite_eq_left ⟨z, hzB, rfl⟩, hleft z hzW]
    · have hnot : Φ z ∉ B_img := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hΦ_inj (hW_U hzW) (hBall_U (ball_subset_closedBall hwB)) hwEq.symm) ▸ hwB)
      rw [ite_eq_right hnot, hg_id z hzB]
  have hbwd_on_W : ∀ z ∈ W, bwd (Φ z) = Φ (g.toEquiv.symm z) := fun z hzW => by
    change (if Φ z ∈ B_img then Φ (g.toEquiv.symm (inv (Φ z))) else Φ z) = Φ (g.toEquiv.symm z)
    by_cases hzB : z ∈ ball (0 : Euc4) R
    · rw [ite_eq_left ⟨z, hzB, rfl⟩, hleft z hzW]
    · have hnot : Φ z ∉ B_img := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hΦ_inj (hW_U hzW) (hBall_U (ball_subset_closedBall hwB)) hwEq.symm) ▸ hwB)
      rw [ite_eq_right hnot, hgs_id z hzB]
  have hfwd_maps : MapsTo fwd B_img B_img := by
    rintro _ ⟨z, hzB, rfl⟩
    rw [hfwd_on_W z (hC_W (ball_subset_closedBall hzB))]
    exact ⟨g.toEquiv z, (hg_ball z).mp hzB, rfl⟩
  have hbwd_maps : MapsTo bwd B_img B_img := by
    rintro _ ⟨z, hzB, rfl⟩
    rw [hbwd_on_W z (hC_W (ball_subset_closedBall hzB))]
    exact ⟨g.toEquiv.symm z, (hgs_ball z).mp hzB, rfl⟩
  have hleft_inv : LeftInverse bwd fwd := fun x => by
    by_cases hxB : x ∈ B_img
    · rcases hxB with ⟨z, hzB, rfl⟩
      rw [hfwd_on_W z (hC_W (ball_subset_closedBall hzB)),
        hbwd_on_W (g.toEquiv z) (hC_W (ball_subset_closedBall ((hg_ball z).mp hzB))),
        g.toEquiv.symm_apply_apply]
    · simp only [fwd, bwd, ite_eq_right hxB]
  have hright_inv : RightInverse bwd fwd := fun x => by
    by_cases hxB : x ∈ B_img
    · rcases hxB with ⟨z, hzB, rfl⟩
      rw [hbwd_on_W z (hC_W (ball_subset_closedBall hzB)),
        hfwd_on_W (g.toEquiv.symm z) (hC_W (ball_subset_closedBall ((hgs_ball z).mp hzB))),
        g.toEquiv.apply_symm_apply]
    · simp only [fwd, bwd, ite_eq_right hxB]
  have hfwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hxW : x ∈ Φ '' W
    · have hev : fwd =ᶠ[𝓝 x] fun y => Φ (g.toEquiv (inv y)) := by
        filter_upwards [hΦW_open.mem_nhds hxW] with y hy
        exact (hfwd_def y).symm.trans (ite_eq_left hy)
      have hsm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun y => Φ (g.toEquiv (inv y))) x := by
        rcases hxW with ⟨z, hzW, rfl⟩
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ z) :=
          hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨z, hzW, rfl⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g.toEquiv z :=
          g.contDiff_toFun.contMDiff.contMDiffAt
        have hgzW : g.toEquiv z ∈ U := by
          by_cases hzB : z ∈ ball (0 : Euc4) R
          · exact hBall_U (ball_subset_closedBall ((hg_ball z).mp hzB))
          · rw [hg_id z hzB]; exact hW_U hzW
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (g.toEquiv z) :=
          hΦ_cd.contMDiffAt (hU_open.mem_nhds hgzW)
        have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (g.toEquiv ∘ inv) (Φ z) :=
          (hleft z hzW ▸ h2).comp (Φ z) h1
        exact (by rw [Function.comp_apply, hleft z hzW]; exact h3 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ((g.toEquiv ∘ inv) (Φ z))).comp (Φ z) h21
      exact hsm.congr_of_eventuallyEq hev
    · have hxC : x ∉ C_img := fun h => hxW (hC_sub_W h)
      have hev : fwd =ᶠ[𝓝 x] id := by
        filter_upwards [hC_cpt.isClosed.isOpen_compl.mem_nhds hxC] with y hy
        have hyB : y ∉ B_img := fun hb => hy (Set.image_mono ball_subset_closedBall hb)
        exact ite_eq_right hyB
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hxW : x ∈ Φ '' W
    · have hev : bwd =ᶠ[𝓝 x] fun y => Φ (g.toEquiv.symm (inv y)) := by
        filter_upwards [hΦW_open.mem_nhds hxW] with y hy
        rcases hy with ⟨z, hzW, rfl⟩
        rw [hbwd_on_W z hzW, hleft z hzW]
      have hsm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun y => Φ (g.toEquiv.symm (inv y))) x := by
        rcases hxW with ⟨z, hzW, rfl⟩
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (Φ z) :=
          hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨z, hzW, rfl⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g.toEquiv.symm z :=
          g.contDiff_invFun.contMDiff.contMDiffAt
        have hgzW : g.toEquiv.symm z ∈ U := by
          by_cases hzB : z ∈ ball (0 : Euc4) R
          · exact hBall_U (ball_subset_closedBall ((hgs_ball z).mp hzB))
          · rw [hgs_id z hzB]; exact hW_U hzW
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (g.toEquiv.symm z) :=
          hΦ_cd.contMDiffAt (hU_open.mem_nhds hgzW)
        have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (g.toEquiv.symm ∘ inv) (Φ z) :=
          (hleft z hzW ▸ h2).comp (Φ z) h1
        exact (by rw [Function.comp_apply, hleft z hzW]; exact h3 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ((g.toEquiv.symm ∘ inv) (Φ z))).comp (Φ z) h21
      exact hsm.congr_of_eventuallyEq hev
    · have hxC : x ∉ C_img := fun h => hxW (hC_sub_W h)
      have hev : bwd =ᶠ[𝓝 x] id := by
        filter_upwards [hC_cpt.isClosed.isOpen_compl.mem_nhds hxC] with y hy
        have hyB : y ∉ B_img := fun hb => hy (Set.image_mono ball_subset_closedBall hb)
        exact ite_eq_right hyB
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Ψ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft_inv
          right_inv := hright_inv
          continuous_toFun := hfwd_cd.continuous
          continuous_invFun := hbwd_cd.continuous }
      contMDiff_fwd := hfwd_cd
      contMDiff_bwd := hbwd_cd }
  exact ⟨Ψ, fun z hz => hfwd_on_W z (hC_W hz), fun x hx => ite_eq_right hx, hfwd_maps⟩

end ManifoldNormalAndDiffeo

/-! ## Part 2 — Compactly-Supported Horizontal Shear Diffeomorphism on `Euc4` -/

section HorizontalShear

/-- 2D contraction-mapping diffeomorphism lemma (2D analog of `v3_small_remainder_diffeo`). -/
private theorem swarm_small_remainder_diffeo_2d (w : Euc 2 → Euc 2)
    (hw : ContDiff ℝ ∞ w) (hD : ∀ x, ‖fderiv ℝ w x‖ ≤ 1 / 2) :
    Bijective (fun x => x + w x) ∧ (∀ x, Bijective (fderiv ℝ (fun z => z + w z) x)) := by
  have hLip (x y : Euc 2) : ‖w x - w y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := w) (s := Set.univ) (C := 1 / 2)
      (fun x _ => hw.differentiable (by simp) x) (fun x _ => hD x)
      convex_univ (mem_univ y) (mem_univ x)
  have hInj : Injective (fun x => x + w x) := fun x y heq => by
    have hsub : x - y = w y - w x := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
    have h := hLip y x
    rw [← hsub, norm_sub_rev y x] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
  have hSurj : Surjective (fun y => y + w y) := fun y => by
    let T : Euc 2 → Euc 2 := fun z => y - w z
    have hT : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (y - w x) (y - w z) ≤ (1 / 2 : ℝ) * dist x z
      rw [dist_eq_norm, dist_eq_norm, show (y - w x) - (y - w z) = w z - w x by abel]
      exact (hLip z x).trans (by rw [norm_sub_rev])
    obtain ⟨z, hz, -, -⟩ := hT.exists_fixedPoint 0 (by simp)
    refine ⟨z, ?_⟩
    have he := congrArg (fun u : Euc 2 => u + w z) (show y - w z = z from hz)
    simpa only [sub_add_cancel] using he.symm
  refine ⟨⟨hInj, hSurj⟩, fun x => ?_⟩
  have hDeriv : fderiv ℝ (fun z => z + w z) x = ContinuousLinearMap.id ℝ (Euc 2) + fderiv ℝ w x :=
    ((hasFDerivAt_id x).add (hw.differentiable (by simp) x).hasFDerivAt).fderiv
  have hI : Injective (fderiv ℝ (fun z => z + w z) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hDeriv, add_apply, ContinuousLinearMap.id_apply] at hv
    have hn : ‖v‖ = ‖fderiv ℝ w x v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hv]; rw [norm_neg]
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) v).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg v))
    rw [← hn] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hI, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hI⟩

/-- Smooth 2D radial bump built from `boxBump4D (0 : Euc4) 1`: `= 1` on `closedBall 0 (1/6)` and
`= 0` outside `ball 0 1`. -/
private def swarmBump2D (u : Euc 2) : ℝ :=
  boxBump4D (0 : Euc4) 1 (euc2ProdToEuc4 (u, 0))

private lemma contDiff_swarmBump2D : ContDiff ℝ ∞ swarmBump2D :=
  (contDiff_boxBump4D (0 : Euc4) 1).comp
    (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))

private lemma swarmBump2D_eq_zero_of_not_mem_ball {u : Euc 2} (hu : u ∉ ball (0 : Euc 2) 1) :
    swarmBump2D u = 0 := by
  apply boxBump4D_eq_zero_of_not_mem_ball (by norm_num)
  intro hmem
  rw [mem_ball_zero_iff] at hmem
  apply hu; rw [mem_ball_zero_iff]
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg u, norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2)))]

private lemma swarmBump2D_eq_one_of_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 6) :
    swarmBump2D u = 1 := by
  apply boxBump4D_eq_one_on_core (by norm_num)
  intro i
  have hcoord : ∀ j : Fin 2, |u j| ≤ 1 / 6 := fun j =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u j).trans hu
  fin_cases i
  · simpa [euc2ProdToEuc4] using hcoord 0
  · simpa [euc2ProdToEuc4] using hcoord 1
  · simp [euc2ProdToEuc4]
  · simp [euc2ProdToEuc4]

/-- **Compactly-Supported Horizontal Shear (`exists_horizontal_shear_straighten_core`)**:
Given any smooth local graph function `φ : Euc 2 → Euc 2` defined on `ball 0 r_φ` with `φ 0 = 0`,
and any `R > 0`, constructs a global `SmoothEucDiffeo 4` (`S₁`) supported in `ball 0 R` that:
1. Preserves the second `Euc 2` coordinate identically (`euc4SndCLM (S₁ z) = euc4SndCLM z`), and
2. Straightens `(φ v, v)` to `(0, v)` for all `‖v‖ ≤ r_core`! -/
theorem exists_horizontal_shear_straighten_core
    (φ : Euc 2 → Euc 2) {r_φ R : ℝ} (hrφ : 0 < r_φ) (hR : 0 < R)
    (hφ_cd : ContDiffOn ℝ ∞ φ (ball (0 : Euc 2) r_φ)) (hφ0 : φ 0 = 0) :
    ∃ (S₁ : SmoothEucDiffeo 4) (r_core : ℝ),
      0 < r_core ∧ r_core < min r_φ R ∧
      (∀ z : Euc4, euc4SndCLM (S₁.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, z ∉ ball (0 : Euc4) R → S₁.toEquiv z = z) ∧
      (∀ v : Euc 2, ‖v‖ ≤ r_core →
        S₁.toEquiv (euc2ProdToEuc4 (φ v, v)) = euc2ProdToEuc4 (0, v)) := by
  -- Extend `φ` globally to `φExt` agreeing with `φ` on `closedBall 0 (r_φ / 12)`:
  let ρ0 : ℝ := r_φ / 2
  have hρ0 : 0 < ρ0 := half_pos hrφ
  let φExt : Euc 2 → Euc 2 := fun v =>
    if ‖v‖ < r_φ then swarmBump2D (ρ0⁻¹ • v) • φ v else 0
  have hφExt_cd : ContDiff ℝ ∞ φExt := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < r_φ
    · have hev : φExt =ᶠ[𝓝 v] fun y => swarmBump2D (ρ0⁻¹ • y) • φ y := by
        filter_upwards [(isOpen_ball (x := (0 : Euc 2)) (ε := r_φ)).mem_nhds
          (mem_ball_zero_iff.mpr hv)] with y hy
        exact ite_eq_left (mem_ball_zero_iff.mp hy)
      have h1 : ContDiffAt ℝ ∞ (fun y : Euc 2 => swarmBump2D (ρ0⁻¹ • y)) v :=
        (contDiff_swarmBump2D.comp (contDiff_id.const_smul ρ0⁻¹)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ φ v := hφ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv))
      exact (h1.smul h2).congr_of_eventuallyEq hev
    · have hgt : ρ0 < ‖v‖ := by dsimp only [ρ0]; linarith [not_lt.mp hv]
      have hev : φExt =ᶠ[𝓝 v] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        dsimp only [φExt]
        split_ifs
        · have hnot : ρ0⁻¹ • y ∉ ball (0 : Euc 2) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le),
              inv_mul_eq_div, div_lt_iff₀ hρ0, one_mul]
            exact not_lt.mpr (le_of_lt hy)
          rw [swarmBump2D_eq_zero_of_not_mem_ball hnot, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφExt_eq : ∀ v : Euc 2, ‖v‖ ≤ r_φ / 12 → φExt v = φ v := fun v hv => by
    have hlt : ‖v‖ < r_φ := by linarith
    change (if ‖v‖ < r_φ then swarmBump2D (ρ0⁻¹ • v) • φ v else 0) = φ v
    rw [ite_eq_left hlt]
    have hle : ‖ρ0⁻¹ • v‖ ≤ 1 / 6 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_eq_div,
        div_le_iff₀ hρ0]; dsimp only [ρ0]; linarith
    rw [swarmBump2D_eq_one_of_le hle, one_smul]
  have hφExt0 : φExt 0 = 0 := by rw [hφExt_eq 0 (by simp; linarith), hφ0]
  -- Bound `swarmBump2D` and its derivative globally:
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
    contDiff_swarmBump2D.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
    (contDiff_swarmBump2D.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 1 (max A B)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hβVal (u : Euc 2) : |swarmBump2D u| ≤ C := by
    by_cases hu : u ∈ closedBall (0 : Euc 2) 1
    · rw [← Real.norm_eq_abs]; exact (hA u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [swarmBump2D_eq_zero_of_not_mem_ball (fun h => hu (ball_subset_closedBall h)), abs_zero]
      exact hC.le
  have hβDer (u : Euc 2) : ‖fderiv ℝ swarmBump2D u‖ ≤ C := by
    by_cases hu : u ∈ closedBall (0 : Euc 2) 1
    · exact (hB u hu).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hev : swarmBump2D =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hu) fun y hy =>
          swarmBump2D_eq_zero_of_not_mem_ball (fun h => hy (ball_subset_closedBall h))
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hC.le
  -- Bound `‖φExt v‖ ≤ L * ‖v‖` on `closedBall 0 (R / 4)`:
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Euc 2) (R / 4)).exists_bound_of_continuousOn
    (hφExt_cd.continuous_fderiv (by simp)).continuousOn
  let L : ℝ := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hφExt_lip (v : Euc 2) (hv : v ∈ closedBall (0 : Euc 2) (R / 4)) : ‖φExt v‖ ≤ L * ‖v‖ := by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φExt) (s := closedBall (0 : Euc 2) (R / 4))
      (C := L) (fun x _ => hφExt_cd.differentiable (by simp) x)
      (fun x hx => (hL₀ x hx).trans (le_max_right _ _))
      (convex_closedBall _ _) (mem_closedBall_self (by positivity)) hv
    simpa [hφExt0] using hmv
  -- Choose `d₁ = R / 4` and `d₂` small enough that `C^2 * L * d₂ / d₁ ≤ 1 / 2`:
  let d₁ : ℝ := R / 4
  have hd₁ : 0 < d₁ := by positivity
  let d₂ : ℝ := min (R / 4) (min (r_φ / 12) (d₁ / (4 * C * C * L)))
  have hd₂ : 0 < d₂ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd₂_R : d₂ ≤ R / 4 := min_le_left _ _
  have hd₂_rφ : d₂ ≤ r_φ / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂_small : d₂ ≤ d₁ / (4 * C * C * L) := (min_le_right _ _).trans (min_le_right _ _)
  let β₁ : Euc 2 → ℝ := fun u => swarmBump2D (d₁⁻¹ • u)
  let β₂ : Euc 2 → ℝ := fun v => swarmBump2D (d₂⁻¹ • v)
  have hβ₁_cd : ContDiff ℝ ∞ β₁ := contDiff_swarmBump2D.comp (contDiff_id.const_smul d₁⁻¹)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ := contDiff_swarmBump2D.comp (contDiff_id.const_smul d₂⁻¹)
  have hβ₁_der (u : Euc 2) : ‖fderiv ℝ β₁ u‖ ≤ C * d₁⁻¹ := by
    let S : Euc 2 →L[ℝ] Euc 2 := d₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
    have hD : fderiv ℝ β₁ u = (fderiv ℝ swarmBump2D (S u)).comp S :=
      (((contDiff_swarmBump2D.differentiable (by simp) (S u)).hasFDerivAt).comp u S.hasFDerivAt).fderiv
    rw [hD]
    have hS : ‖S‖ ≤ d₁⁻¹ := by
      change ‖d₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ d₁⁻¹
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le)]
      have hid := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euc 2))
        (inv_nonneg.mpr hd₁.le)
      rwa [mul_one] at hid
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hβDer _) hS (norm_nonneg _) hC.le)
  let w : Euc 2 → Euc 2 → Euc 2 := fun v u => -(β₁ u * β₂ v) • φExt v
  have hw_cd : ContDiff ℝ ∞ (fun z : Euc4 => w (euc4SndCLM z) (euc4FstCLM z)) := by
    unfold w
    exact (((hβ₁_cd.comp euc4FstCLM.contDiff).mul (hβ₂_cd.comp euc4SndCLM.contDiff)).neg).smul
      (hφExt_cd.comp euc4SndCLM.contDiff)
  have hw_v_cd (v : Euc 2) : ContDiff ℝ ∞ (w v) := by
    unfold w
    exact ((hβ₁_cd.mul contDiff_const).neg).smul contDiff_const
  have hw_v_der (v u : Euc 2) : ‖fderiv ℝ (w v) u‖ ≤ 1 / 2 := by
    by_cases hv : ‖v‖ < d₂
    · have hfd : fderiv ℝ (w v) u = (fderiv ℝ (fun x => -(β₁ x * β₂ v)) u).smulRight (φExt v) := by
        have h1 : HasFDerivAt (fun x => -(β₁ x * β₂ v)) (fderiv ℝ (fun x => -(β₁ x * β₂ v)) u) u :=
          (((hβ₁_cd.mul contDiff_const).neg).differentiable (by simp) u).hasFDerivAt
        exact (h1.smul_const (φExt v)).fderiv
      have hfd_s : fderiv ℝ (fun x => -(β₁ x * β₂ v)) u = -(β₂ v • fderiv ℝ β₁ u) := by
        have h1 : HasFDerivAt (fun x => β₁ x * β₂ v) (β₂ v • fderiv ℝ β₁ u) u := by
          simpa [mul_comm] using ((hβ₁_cd.differentiable (by simp) u).hasFDerivAt.const_mul (β₂ v))
        exact h1.neg.fderiv
      rw [hfd, hfd_s, ContinuousLinearMap.norm_smulRight_apply, norm_neg, norm_smul, Real.norm_eq_abs]
      have hφv : ‖φExt v‖ ≤ L * d₂ :=
        (hφExt_lip v (mem_closedBall_zero_iff.mpr (hv.le.trans hd₂_R))).trans
          (mul_le_mul_of_nonneg_left hv.le hL.le)
      have hprod : |β₂ v| * ‖fderiv ℝ β₁ u‖ * ‖φExt v‖ ≤ C * (C * d₁⁻¹) * (L * d₂) :=
        mul_le_mul (mul_le_mul (hβVal _) (hβ₁_der u) (norm_nonneg _) hC.le) hφv
          (norm_nonneg _) (by positivity)
      have hbound : C * (C * d₁⁻¹) * (L * d₂) ≤ 1 / 2 := by
        have h1 : d₂ * (4 * C * C * L) ≤ d₁ := (le_div_iff₀ (by positivity)).mp hd₂_small
        have h2 : C * (C * d₁⁻¹) * (L * d₂) = (d₂ * (C * C * L)) / d₁ := by
          field_simp [hd₁.ne']
        rw [h2, div_le_iff₀ hd₁]; linarith
      exact hprod.trans hbound
    · have hβ2_0 : β₂ v = 0 := by
        apply swarmBump2D_eq_zero_of_not_mem_ball
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le),
          inv_mul_eq_div, div_lt_iff₀ hd₂, one_mul]
        exact hv
      have hw0 : w v = fun _ => (0 : Euc 2) := by funext x; simp [w, hβ2_0]
      rw [hw0, fderiv_const_apply, norm_zero]; norm_num
  -- Define `Sfun : Euc4 → Euc4` and prove bijectivity + bijective `fderiv`:
  let Sfun : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z + w (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  have hSfun_cd : ContDiff ℝ ∞ Sfun :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.add hw_cd).prodMk euc4SndCLM.contDiff)
  have hSfun_snd (z : Euc4) : euc4SndCLM (Sfun z) = euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSfun_bij : Bijective Sfun := by
    constructor
    · intro x y hxy
      have hs : euc4SndCLM x = euc4SndCLM y := by
        simpa [hSfun_snd] using congrArg euc4SndCLM hxy
      have hf : euc4FstCLM x + w (euc4SndCLM x) (euc4FstCLM x) =
          euc4FstCLM y + w (euc4SndCLM y) (euc4FstCLM y) := by
        have := congrArg euc4FstCLM hxy
        simpa [Sfun, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hs] at hf
      have hfu := (swarm_small_remainder_diffeo_2d (w (euc4SndCLM x)) (hw_v_cd _) (hw_v_der _)).1.1 hf
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hfu hs)
    · intro y
      obtain ⟨u, hu⟩ := (swarm_small_remainder_diffeo_2d (w (euc4SndCLM y)) (hw_v_cd _) (hw_v_der _)).1.2
        (euc4FstCLM y)
      refine ⟨euc2ProdToEuc4 (u, euc4SndCLM y), ?_⟩
      dsimp only [Sfun]
      have hu' : u + w (euc4SndCLM y) u = euc4FstCLM y := hu
      change euc2ProdToEuc4 (u + w (euc4SndCLM y) u, euc4SndCLM y) = y
      rw [hu']; exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hSfun_fderiv_bij (z : Euc4) : Bijective (fderiv ℝ Sfun z) := by
    have hinj : Injective (fderiv ℝ Sfun z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      -- Second component of `fderiv Sfun z h` equals `euc4SndCLM h`:
      have hs_eq : euc4SndCLM (fderiv ℝ Sfun z h) = euc4SndCLM h := by
        have hcomp : euc4SndCLM ∘ Sfun = euc4SndCLM := funext hSfun_snd
        have hfd := congrArg (fun f : Euc4 → Euc 2 => fderiv ℝ f z h) hcomp
        rw [fderiv_comp z euc4SndCLM.differentiableAt (hSfun_cd.differentiable (by simp) z),
          ContinuousLinearMap.comp_apply, euc4SndCLM.fderiv, euc4SndCLM.fderiv] at hfd
        exact hfd
      rw [hh, map_zero] at hs_eq
      have h_snd0 : euc4SndCLM h = 0 := hs_eq.symm
      -- Restrict to horizontal slice `u ↦ Sfun (euc2ProdToEuc4 (u, euc4SndCLM z))`:
      let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
      have hh_eq : h = inc (euc4FstCLM h) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
        change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (euc4FstCLM h, 0)
        rw [h_snd0]
      let slice : Euc 2 → Euc 2 := fun u => u + w (euc4SndCLM z) u
      have harg_eq : ∀ u : Euc 2, z + inc (u - euc4FstCLM z) = euc2ProdToEuc4 (u, euc4SndCLM z) := fun u => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) +
          euc2ProdToEuc4CLM (u - euc4FstCLM z, 0) = euc2ProdToEuc4CLM (u, euc4SndCLM z)
        rw [← map_add]; congr 1; apply Prod.ext <;> simp
      have hslice_eq : euc4FstCLM ∘ Sfun ∘ (fun u => z + inc (u - euc4FstCLM z)) = slice := by
        funext u
        change euc4FstCLM (Sfun (z + inc (u - euc4FstCLM z))) = slice u
        rw [harg_eq u]
        simp only [Sfun, slice, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfd_slice : fderiv ℝ slice (euc4FstCLM z) =
          euc4FstCLM.comp ((fderiv ℝ Sfun z).comp inc) := by
        rw [← hslice_eq]
        have haff : HasFDerivAt (fun u : Euc 2 => z + inc (u - euc4FstCLM z)) inc (euc4FstCLM z) := by
          have hsub : HasFDerivAt (fun u : Euc 2 => u - euc4FstCLM z)
              (ContinuousLinearMap.id ℝ (Euc 2)) (euc4FstCLM z) :=
            (hasFDerivAt_id (euc4FstCLM z)).sub_const (euc4FstCLM z)
          simpa using (inc.hasFDerivAt.comp (euc4FstCLM z) hsub).const_add z
        have h0 : z + inc (euc4FstCLM z - euc4FstCLM z) = z := by simp
        have hS0 : HasFDerivAt Sfun (fderiv ℝ Sfun z) (z + inc (euc4FstCLM z - euc4FstCLM z)) := by
          rw [h0]; exact (hSfun_cd.differentiable (by simp) z).hasFDerivAt
        have h1 := hS0.comp (euc4FstCLM z) haff
        exact (euc4FstCLM.hasFDerivAt.comp (euc4FstCLM z) h1).fderiv
      have hzero : fderiv ℝ slice (euc4FstCLM z) (euc4FstCLM h) = 0 := by
        rw [hfd_slice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hh_eq, hh, map_zero]
      have hf0 : euc4FstCLM h = 0 :=
        (swarm_small_remainder_diffeo_2d (w (euc4SndCLM z)) (hw_v_cd _) (hw_v_der _)).2 (euc4FstCLM z) |>.1
          (by rw [hzero, map_zero])
      rw [hh_eq, hf0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eS : Euc4 ≃ Euc4 := Equiv.ofBijective Sfun hSfun_bij
  have heS_inv_cd : ContDiff ℝ ∞ eS.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := eS.symm y
    have hxy : Sfun x = y := eS.apply_symm_apply y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Sfun x)
      (LinearMap.ker_eq_bot.mpr (hSfun_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hSfun_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Sfun (eL : Euc4 →L[ℝ] Euc4) x :=
      (hSfun_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
    let loc := hsf.toOpenPartialHomeomorph Sfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Sfun x) :=
      hSfun_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eS.symm =ᶠ[𝓝 (Sfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eS.injective ((eS.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← hxy]
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  let S₁ : SmoothEucDiffeo 4 := ⟨eS, hSfun_cd, heS_inv_cd⟩
  let r_core : ℝ := min (d₂ / 6) (d₁ / (6 * L))
  have hr_core : 0 < r_core := lt_min (by positivity) (by positivity)
  have hr_core_lt : r_core < min r_φ R := lt_min
    ((min_le_left _ _).trans_lt (by linarith [hd₂_rφ, hrφ]))
    ((min_le_left _ _).trans_lt (by linarith [hd₂_R, hR]))
  refine ⟨S₁, r_core, hr_core, hr_core_lt, hSfun_snd, ?_, ?_⟩
  · intro z hz
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have hzR : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
    have hdisj : d₁ ≤ ‖euc4FstCLM z‖ ∨ d₂ ≤ ‖euc4SndCLM z‖ := by
      by_contra hboth; push Not at hboth
      have h1 : ‖euc4FstCLM z‖ < R / 4 := hboth.1
      have h2 : ‖euc4SndCLM z‖ < R / 4 := hboth.2.trans_le hd₂_R
      nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), norm_nonneg z]
    have hw0 : w (euc4SndCLM z) (euc4FstCLM z) = 0 := by
      dsimp only [w]
      rcases hdisj with h1 | h2
      · have hβ1 : β₁ (euc4FstCLM z) = 0 := by
          apply swarmBump2D_eq_zero_of_not_mem_ball
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le),
            inv_mul_eq_div, div_lt_iff₀ hd₁, one_mul]; exact not_lt.mpr h1
        rw [hβ1, zero_mul, neg_zero, zero_smul]
      · have hβ2 : β₂ (euc4SndCLM z) = 0 := by
          apply swarmBump2D_eq_zero_of_not_mem_ball
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le),
            inv_mul_eq_div, div_lt_iff₀ hd₂, one_mul]; exact not_lt.mpr h2
        rw [hβ2, mul_zero, neg_zero, zero_smul]
    change euc2ProdToEuc4 (euc4FstCLM z + w (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z) = z
    rw [hw0, add_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · intro v hv
    have hv_rφ : ‖v‖ ≤ r_φ / 12 := hv.trans ((min_le_left _ _).trans (by linarith [hd₂_rφ]))
    have hv_d2 : ‖v‖ ≤ d₂ / 6 := hv.trans (min_le_left _ _)
    have hv_R4 : v ∈ closedBall (0 : Euc 2) (R / 4) :=
      mem_closedBall_zero_iff.mpr (hv_d2.trans (by linarith [hd₂_R]))
    have hφ_eq : φExt v = φ v := hφExt_eq v hv_rφ
    have hφ_le : ‖φ v‖ ≤ d₁ / 6 := by
      rw [← hφ_eq]
      have h1 := hφExt_lip v hv_R4
      have h2 : ‖v‖ ≤ d₁ / (6 * L) := hv.trans (min_le_right _ _)
      have h3 : L * ‖v‖ ≤ L * (d₁ / (6 * L)) := mul_le_mul_of_nonneg_left h2 hL.le
      have h4 : L * (d₁ / (6 * L)) = d₁ / 6 := by field_simp [hL.ne']
      linarith
    have hβ1 : β₁ (φ v) = 1 := swarmBump2D_eq_one_of_le (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le), inv_mul_eq_div, div_le_iff₀ hd₁]
      linarith)
    have hβ2 : β₂ v = 1 := swarmBump2D_eq_one_of_le (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le), inv_mul_eq_div, div_le_iff₀ hd₂]
      linarith)
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (φ v, v)) +
      w (euc4SndCLM (euc2ProdToEuc4 (φ v, v))) (euc4FstCLM (euc2ProdToEuc4 (φ v, v))),
      euc4SndCLM (euc2ProdToEuc4 (φ v, v))) = euc2ProdToEuc4 (0, v)
    have hfst : euc4FstCLM (euc2ProdToEuc4 (φ v, v)) = φ v := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (φ v, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (φ v, v)) = v := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (φ v, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd]
    dsimp only [w]
    rw [hβ1, hβ2, hφ_eq, mul_one, neg_smul, one_smul, add_neg_cancel]

end HorizontalShear

/-! ## Part 3 — Explicit Smooth Path in `GL⁺(2, ℝ)` -/

section GL2PosPath

/-- Standard basis vectors of `Euc 2`. -/
def euc2E0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
def euc2E1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]

/-- Elementary 2×2 determinant of a linear map `M : Euc 2 →L[ℝ] Euc 2`. -/
def det2D (M : Euc 2 →L[ℝ] Euc 2) : ℝ :=
  M euc2E0 0 * M euc2E1 1 - M euc2E0 1 * M euc2E1 0

lemma euc2_decomp (v : Euc 2) : v = v 0 • euc2E0 + v 1 • euc2E1 := by
  ext i; fin_cases i <;> simp [euc2E0, euc2E1]

lemma det2D_ne_zero_of_bijective {M : Euc 2 →L[ℝ] Euc 2} (hM : Function.Bijective M) :
    det2D M ≠ 0 := by
  intro hdet
  -- If `det2D M = 0`, construct a nonzero vector in `ker M`:
  by_cases hc0 : M euc2E0 = 0
  · have h0 := hM.1 (by rw [hc0, map_zero] : M euc2E0 = M 0)
    have hval := congrArg (fun u : Euc 2 => u 0) h0
    norm_num [euc2E0] at hval
  · have hker : M (M euc2E1 0 • euc2E0 - M euc2E0 0 • euc2E1) = 0 ∧
        M (M euc2E1 1 • euc2E0 - M euc2E0 1 • euc2E1) = 0 := by
      unfold det2D at hdet
      constructor <;> (ext i; fin_cases i <;> simp [map_sub, map_smul] <;> linarith [hdet])
    have h1 := hM.1 (hker.1.trans (map_zero M).symm)
    have h2 := hM.1 (hker.2.trans (map_zero M).symm)
    have h1_1 : M euc2E0 0 = 0 := by
      have h := congrArg (fun u : Euc 2 => u 1) h1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      have he0 : euc2E0 1 = 0 := rfl
      have he1 : euc2E1 1 = 1 := rfl
      rw [he0, he1] at h; linarith
    have h2_1 : M euc2E0 1 = 0 := by
      have h := congrArg (fun u : Euc 2 => u 1) h2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      have he0 : euc2E0 1 = 0 := rfl
      have he1 : euc2E1 1 = 1 := rfl
      rw [he0, he1] at h; linarith
    exact hc0 (by ext i; fin_cases i <;> simp [h1_1, h2_1])

lemma det2D_comp_reflect (M : Euc 2 →L[ℝ] Euc 2) :
    det2D (M.comp (fderiv ℝ swarmNormalReflect2D.toEquiv 0)) = -det2D M := by
  let R : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v : Euc 2 => WithLp.toLp 2 ![-v 0, v 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have href : fderiv ℝ swarmNormalReflect2D.toEquiv 0 = R := by
    have hEq : (swarmNormalReflect2D.toEquiv : Euc 2 → Euc 2) = R := rfl
    rw [hEq, R.fderiv]
  rw [href]
  have h0 : (M.comp R) euc2E0 = -M euc2E0 := by
    have : R euc2E0 = -euc2E0 := by ext i; fin_cases i <;> simp [R, euc2E0]
    rw [ContinuousLinearMap.comp_apply, this, map_neg]
  have h1 : (M.comp R) euc2E1 = M euc2E1 := by
    have : R euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [R, euc2E1]
    rw [ContinuousLinearMap.comp_apply, this]
  unfold det2D
  rw [h0, h1]
  simp only [PiLp.neg_apply]
  ring

/-- Explicit smooth path in `GL⁺(2, ℝ)` connecting `I₂` (`t = 0`) to any `M : Euc 2 →L[ℝ] Euc 2`
with `0 < det2D M` (`t = 1`), bijective for all `t ∈ [0, 1]`. -/
theorem exists_gl2_pos_path_to_id (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < det2D M) :
    ∃ γ : ℝ → (Euc 2 →L[ℝ] Euc 2),
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2) ∧
      γ 0 = ContinuousLinearMap.id ℝ (Euc 2) ∧
      γ 1 = M ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (γ t)) := by
  let c₀ : Euc 2 := M euc2E0
  let c₁ : Euc 2 := M euc2E1
  have hc₀_ne : c₀ ≠ 0 := fun h => by
    have h0 : c₀ 0 = 0 := congrArg (fun u : Euc 2 => u 0) h
    have h1 : c₀ 1 = 0 := congrArg (fun u : Euc 2 => u 1) h
    unfold det2D at hdet; change c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0 > 0 at hdet
    rw [h0, h1] at hdet; norm_num at hdet
  let r₁ : ℝ := ‖c₀‖
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hc₀_ne
  let u₀ : Euc 2 := r₁⁻¹ • c₀
  have hu₀_sq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h1 : ‖u₀‖ = 1 := by
      dsimp only [u₀, r₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le),
        inv_mul_cancel₀ hr₁.ne']
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hu₀_le : |u₀ 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u₀ 1)]
  let α : ℝ := Real.arccos (u₀ 0)
  let θ : ℝ := if 0 ≤ u₀ 1 then α else -α
  have hcos : Real.cos θ = u₀ 0 := by
    dsimp only [θ, α]; split_ifs
    · exact Real.cos_arccos (abs_le.mp hu₀_le).1 (abs_le.mp hu₀_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hu₀_le).1 (abs_le.mp hu₀_le).2
  have hsin : Real.sin θ = u₀ 1 := by
    have hsin_α : Real.sin α = Real.sqrt (1 - u₀ 0 ^ 2) := Real.sin_arccos (u₀ 0)
    have hsub : 1 - u₀ 0 ^ 2 = u₀ 1 ^ 2 := by linarith
    dsimp only [θ]; split_ifs with hpos
    · rw [hsin_α, hsub, Real.sqrt_sq hpos]
    · rw [Real.sin_neg, hsin_α, hsub, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hpos), neg_neg]
  let b : ℝ := u₀ 0 * c₁ 0 + u₀ 1 * c₁ 1
  let r₂ : ℝ := -u₀ 1 * c₁ 0 + u₀ 0 * c₁ 1
  have hr₂ : 0 < r₂ := by
    have hprod : r₁ * r₂ = det2D M := by
      dsimp only [r₂, u₀, det2D, c₀, c₁]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hr₁.ne']
      ring
    nlinarith
  let mkLin : ℝ → Euc 2 →L[ℝ] Euc 2 := fun t =>
    LinearMap.toContinuousLinearMap
      { toFun := fun v =>
          let a11 := (1 - t) + t * r₁
          let a12 := t * b
          let a22 := (1 - t) + t * r₂
          let x := a11 * v 0 + a12 * v 1
          let y := a22 * v 1
          WithLp.toLp 2 ![Real.cos (t * θ) * x - Real.sin (t * θ) * y,
            Real.sin (t * θ) * x + Real.cos (t * θ) * y]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun s v => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨mkLin, ?_, ?_, ?_, ?_⟩
  · -- `ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => mkLin p.1 p.2)`:
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    have ht : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.1) := contDiff_fst
    have hv0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hv1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hc : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos (p.1 * θ)) :=
      Real.contDiff_cos.comp (ht.mul contDiff_const)
    have hs : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin (p.1 * θ)) :=
      Real.contDiff_sin.comp (ht.mul contDiff_const)
    have hx : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ((1 - p.1) + p.1 * r₁) * p.2 0 + (p.1 * b) * p.2 1) :=
      (((contDiff_const.sub ht).add (ht.mul contDiff_const)).mul hv0).add ((ht.mul contDiff_const).mul hv1)
    have hy : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => ((1 - p.1) + p.1 * r₂) * p.2 1) :=
      ((contDiff_const.sub ht).add (ht.mul contDiff_const)).mul hv1
    fin_cases i
    · exact (hc.mul hx).sub (hs.mul hy)
    · exact (hs.mul hx).add (hc.mul hy)
  · -- `mkLin 0 = id`:
    ext v i; fin_cases i <;> simp [mkLin]
  · -- `mkLin 1 = M`:
    ext v i
    have hv : v = v 0 • euc2E0 + v 1 • euc2E1 := euc2_decomp v
    have hMv : M v = v 0 • c₀ + v 1 • c₁ := by
      conv_lhs => rw [hv]
      simp [map_add, map_smul, c₀, c₁]
    rw [hMv]
    have hc0_0 : r₁ * u₀ 0 = c₀ 0 := by
      dsimp only [u₀]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hr₁.ne']
    have hc0_1 : r₁ * u₀ 1 = c₀ 1 := by
      dsimp only [u₀]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hr₁.ne']
    have hc1_0 : u₀ 0 * b - u₀ 1 * r₂ = c₁ 0 := by
      dsimp only [b, r₂]
      calc u₀ 0 * (u₀ 0 * c₁ 0 + u₀ 1 * c₁ 1) - u₀ 1 * (-u₀ 1 * c₁ 0 + u₀ 0 * c₁ 1)
          = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * c₁ 0 := by ring
        _ = c₁ 0 := by rw [hu₀_sq, one_mul]
    have hc1_1 : u₀ 1 * b + u₀ 0 * r₂ = c₁ 1 := by
      dsimp only [b, r₂]
      calc u₀ 1 * (u₀ 0 * c₁ 0 + u₀ 1 * c₁ 1) + u₀ 0 * (-u₀ 1 * c₁ 0 + u₀ 0 * c₁ 1)
          = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * c₁ 1 := by ring
        _ = c₁ 1 := by rw [hu₀_sq, one_mul]
    fin_cases i
    · simp only [mkLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        sub_self, zero_add, one_mul, hcos, hsin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change u₀ 0 * (r₁ * v 0 + b * v 1) - u₀ 1 * (r₂ * v 1) = v 0 * c₀ 0 + v 1 * c₁ 0
      calc u₀ 0 * (r₁ * v 0 + b * v 1) - u₀ 1 * (r₂ * v 1)
          = v 0 * (r₁ * u₀ 0) + v 1 * (u₀ 0 * b - u₀ 1 * r₂) := by ring
        _ = v 0 * c₀ 0 + v 1 * c₁ 0 := by rw [hc0_0, hc1_0]
    · simp only [mkLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        sub_self, zero_add, one_mul, hcos, hsin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change u₀ 1 * (r₁ * v 0 + b * v 1) + u₀ 0 * (r₂ * v 1) = v 0 * c₀ 1 + v 1 * c₁ 1
      calc u₀ 1 * (r₁ * v 0 + b * v 1) + u₀ 0 * (r₂ * v 1)
          = v 0 * (r₁ * u₀ 1) + v 1 * (u₀ 1 * b + u₀ 0 * r₂) := by ring
        _ = v 0 * c₀ 1 + v 1 * c₁ 1 := by rw [hc0_1, hc1_1]
  · -- `∀ t ∈ Icc 0 1, Bijective (mkLin t)`:
    intro t ht
    have ha1 : 0 < (1 - t) + t * r₁ := by
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h2 : 0 < t * r₁ := mul_pos htp hr₁
        linarith
    have ha2 : 0 < (1 - t) + t * r₂ := by
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h2 : 0 < t * r₂ := mul_pos htp hr₂
        linarith
    have hinj : Injective (mkLin t) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      set x := ((1 - t) + t * r₁) * v 0 + (t * b) * v 1
      set y := ((1 - t) + t * r₂) * v 1
      have h0 : Real.cos (t * θ) * x - Real.sin (t * θ) * y = 0 :=
        congrArg (fun u : Euc 2 => u 0) hv
      have h1 : Real.sin (t * θ) * x + Real.cos (t * θ) * y = 0 :=
        congrArg (fun u : Euc 2 => u 1) hv
      have hcs := Real.cos_sq_add_sin_sq (t * θ)
      have hx : x = 0 := by
        calc x = (Real.cos (t * θ) ^ 2 + Real.sin (t * θ) ^ 2) * x := by rw [hcs, one_mul]
          _ = Real.cos (t * θ) * (Real.cos (t * θ) * x - Real.sin (t * θ) * y) +
              Real.sin (t * θ) * (Real.sin (t * θ) * x + Real.cos (t * θ) * y) := by ring
          _ = 0 := by rw [h0, h1]; ring
      have hy : y = 0 := by
        calc y = (Real.cos (t * θ) ^ 2 + Real.sin (t * θ) ^ 2) * y := by rw [hcs, one_mul]
          _ = -Real.sin (t * θ) * (Real.cos (t * θ) * x - Real.sin (t * θ) * y) +
              Real.cos (t * θ) * (Real.sin (t * θ) * x + Real.cos (t * θ) * y) := by ring
          _ = 0 := by rw [h0, h1]; ring
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hy).resolve_left ha2.ne'
      have hx' : ((1 - t) + t * r₁) * v 0 = 0 := by dsimp only [x] at hx; rw [hv1, mul_zero, add_zero] at hx; exact hx
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hx').resolve_left ha1.ne'
      ext i; fin_cases i <;> simp [hv0, hv1]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end GL2PosPath

#print axioms exists_regular_sphere_normal_reparam_M
#print axioms exists_regular_sphere_mapDiffeo_M
#print axioms exists_smoothDiffeo4D_of_chart_supported
#print axioms exists_horizontal_shear_straighten_core
#print axioms exists_gl2_pos_path_to_id

end Poincare4DModern.Core
