import OriginalStationarySourceTarget
import CanonicalSphereNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalStationarySourceChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open ActualNativeStartData ManifoldRelativeImmersion

private theorem tangent_cast_value {x y : CellBoundary 3} (h : x = y)
    (v : TangentSpace 𝓘(ℝ,E2) x) : (show TangentSpace 𝓘(ℝ,E2) y from h ▸ v) = v := by
  cases h
  rfl

/-- The two actual partial derivatives of the normalized sphere variation
are independent at every regular point of the original source curve. -/
theorem sphereVariation_rank (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0)) := by
  let D : (ℝ×ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0)
  have hF := sphereVariation_smooth γ hγ
  let i : ℝ → ℝ×ℝ := fun s => (s,0)
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ i :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hdi : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i t 1 = (1,0) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt i ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)
    rw [hd.fderiv]
    rfl
  have hD1 : D (1,0) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1 := by
    have hc := DFunLike.congr_fun (mfderiv_comp t
      (hF.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))) 1
    have he : sphereVariation γ ∘ i = γ := funext (sphereVariation_zero γ)
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (sphereVariation γ ∘ i) t 1 =
      D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i t 1) at hc
    rw [he,hdi] at hc
    exact hc.symm
  have hD2 : D (0,1) = canonicalNativeNormal γ t := by
    exact (tangent_cast_value (sphereVariation_zero γ t) (D (0,1))).symm
  have hLI : LinearIndependent ℝ ![D (1,0),D (0,1)] := by
    rw [hD1,hD2]
    exact canonicalNativeNormal_independent γ hγ hr
  have hzero (p : ℝ×ℝ) (hp : D p = 0) : p = 0 := by
    have he : p = p.1 • ((1,0) : ℝ×ℝ) + p.2 • ((0,1) : ℝ×ℝ) := by
      ext <;> simp
    have hc : ∑ j : Fin 2, (![p.1,p.2] : Fin 2 → ℝ) j • (![D (1,0),D (0,1)] : Fin 2 → E2) j = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← D.map_smul, ← D.map_smul, ← D.map_add, ← he]
      exact hp
    have hz : (![p.1,p.2] : Fin 2 → ℝ) = 0 :=
      hLI.fintypeLinearCombination_injective (by
        simpa only [Fintype.linearCombination_apply, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero] using hc)
    exact Prod.ext (congrFun hz 0) (congrFun hz 1)
  change Injective D
  intro p q hpq
  exact sub_eq_zero.mp (hzero (p-q) (by rw [map_sub,hpq,sub_self]))

/-- Local invertibility follows from the actual two-dimensional derivative,
not from the separate four-dimensional ambient ribbon. -/
theorem sphereVariation_localDiffeomorph (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (sphereVariation γ) (t,0) := by
  let D : (ℝ×ℝ) →L[ℝ] E2 := mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0)
  have hi : Injective D := sphereVariation_rank γ hγ t hr
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      change Module.finrank ℝ (ℝ×ℝ) = Module.finrank ℝ E2
      simp [E2,Module.finrank_prod])).mp hi
  let L : (ℝ×ℝ) ≃L[ℝ] E2 := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (sphereVariation γ) (sphereVariation_smooth γ hγ).contMDiffOn isOpen_univ (t,0) (mem_univ _)
    L ((sphereVariation_smooth γ hγ).mdifferentiableAt (by simp)).hasMFDerivAt

/-- Compact injectivity selects one actual inverse chart around the full
original source arc, retaining its exact time parameter and both endpoints. -/
theorem exists_original_sphere_arc_chart (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) (CellBoundary 3) ∞,
      (∀ t : ℝ, D (t,0) = γ t) ∧ (∀ t ∈ Icc (0:ℝ) 1, (t,0) ∈ D.source) := by
  let K : Set (ℝ×ℝ) := (fun t : ℝ => (t,0)) '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hne : K.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (sphereVariation γ) K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact sphereVariation_localDiffeomorph γ hγ t (hr t ht)
  have hKi : InjOn (sphereVariation γ) K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨u,hu,rfl⟩ he
    rw [sphereVariation_zero,sphereVariation_zero] at he
    exact congrArg (fun t : ℝ => (t,0)) (hinj ht hu he)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  exact ⟨D,fun t => (congrFun hD (t,0)).trans (sphereVariation_zero γ t),
    fun t ht => hKD ⟨t,ht,rfl⟩⟩

end Poincare4D.ActualOriginalStationarySourceChart
