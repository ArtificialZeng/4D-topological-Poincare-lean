import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GlobalIteration4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Casson geometric duals in the reflected hemisphere chart

The reflected-coordinate and global stereographic-coordinate versions of the
geometric dual transversality certificate are related by a locally invertible
change of parameters.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- A geometric dual's nonzero signed intersection in the global
stereographic convention implies transversality in the reflected hemisphere
parametrization at zero. No modification of the disc or sphere is required. -/
theorem Stage3CassonGeometricData.geom_dual_transverse
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (i : ι) (x : ClosedD2) (u : SphereS2)
    (hhit : (A.F i).core x = (A.G i).core u) :
    IsManifoldTransverseAt 4 (discCoreMap4D (A.F i))
      (fun v : Euc 2 => (A.G i).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)) x.1 0 := by
  let α := discCoreMap4D (A.F i)
  let β := sphereLocalCoreMap4D (A.G i) u
  let ψ : Euc 2 → M := fun v => (A.G i).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext j
    fin_cases j <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hψ0 : ψ 0 = (A.G i).core u := by
    dsimp only [ψ]
    rw [hnp, sphereReflectTo_northPole u,
      (A.G i).extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩] <;> rfl
  have hy0 : (⟨sphereReflectTo u (sphereS2HemispherePlus (flipEuc2 false 0)),
      sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u := by
    apply Subtype.ext
    change sphereReflectTo u (sphereS2HemispherePlus 0) = u.1
    rw [hnp, sphereReflectTo_northPole u]
  have hy0_val : sphereReflectTo u (sphereS2HemispherePlus 0) = u.1 := congrArg Subtype.val hy0
  obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u false 0
  let h0 : Euc 2 → Euc 2 := fun v =>
    if 0 ≤ u.1 2 then
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2),
        sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2)]
    else
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2),
        -(sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2))]
  have hh0_x' : h0 0 = sphereLocalCoord4D u := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_x
  have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_cd
  have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_bij
  have hh0_ev' : ∀ᶠ v in 𝓝 0,
      sphereLocalParam4D u (h0 v) = sphereReflectTo u (sphereS2HemispherePlus v) := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_ev
  have hev : ψ =ᶠ[𝓝 0] β ∘ h0 := by
    filter_upwards [hh0_ev'] with v hv
    dsimp only [ψ, β, Function.comp_apply, sphereLocalCoreMap4D]
    rw [hv]
  have hβ_zero : β (h0 0) = ψ 0 := hev.self_of_nhds.symm
  have hβ_eq : β (sphereLocalCoord4D u) = (A.G i).core u := by
    rw [← hh0_x', hβ_zero, hψ0]
  have hα_eq : α x.1 = (A.F i).core x := discCoreMap4D_eq_core (A.F i) x
  have hαβ : α x.1 = β (sphereLocalCoord4D u) := hα_eq.trans (hhit.trans hβ_eq.symm)
  have hβ_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β := by
    have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D u) := by
      unfold sphereLocalParam4D
      by_cases hz : 0 ≤ u.1 2
      · simpa [hz] using contDiff_sphereS2HemispherePlus
      · simp only [hz, ↓reduceIte]
        unfold sphereS2HemisphereMinusOriented
        refine contDiff_sphereS2HemisphereMinus.comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_))
        fin_cases j
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact (A.G i).contMDiff_extMap.comp (hp_cd.prodMk contDiff_const).contMDiff
  let e := chartAt Euc4 (α x.1)
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hβ_src : β (h0 0) ∈ e.source := by
    rw [hh0_x', ← hαβ]
    exact mem_chart_source _ _
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) (h0 0) := by
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (e.open_source.mem_nhds hβ_src)).comp (h0 0) hβ_sm.contMDiffAt)).differentiableAt (by simp)
  have he_ev : e ∘ ψ =ᶠ[𝓝 0] (e ∘ β) ∘ h0 := by
    filter_upwards [hev] with v hv
    exact congrArg e hv
  have hrange : LinearMap.range (fderiv ℝ (e ∘ ψ) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) (sphereLocalCoord4D u)).toLinearMap := by
    rw [he_ev.fderiv_eq, fderiv_comp 0 hβ_diff (hh0_cd'.differentiableAt (by simp)), hh0_x']
    ext v
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(fderiv ℝ h0 0) w, hw⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := hh0_bij'.2 w
      refine ⟨z, ?_⟩
      change (fderiv ℝ (e ∘ β) (sphereLocalCoord4D u)) ((fderiv ℝ h0 0) z) = v
      rw [hz]
      exact hw
  have htr : IsManifoldTransverseAt 4 α β x.1 (sphereLocalCoord4D u) :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hαβ).mp (A.FG_transv i i x u hhit)
  intro _
  change LinearMap.range (fderiv ℝ (e ∘ α) x.1).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ ψ) 0).toLinearMap = ⊤
  rw [hrange]
  exact htr hαβ

#print axioms Stage3CassonGeometricData.geom_dual_transverse

end Poincare4DModern.Core
