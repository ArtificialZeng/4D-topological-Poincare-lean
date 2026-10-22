import SphereNormalVariation

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

private theorem total_tangent_cast {x y : CellBoundary 3} (h : x = y)
    (v : TangentSpace 𝓘(ℝ,E2) x) :
    (⟨y,h ▸ v⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3)) = ⟨x,v⟩ := by
  cases h
  rfl

private theorem inclusion_cast {x y : CellBoundary 3} (h : x = y)
    (v : TangentSpace 𝓘(ℝ,E2) x) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) y (h ▸ v) =
      mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) x v := by
  cases h
  rfl

/-- Actual derivative of a smooth sphere-valued variation, transported by
its proved zero-time equality to the SAME original sphere point. -/
def canonicalNativeNormal (γ : ℝ → CellBoundary 3) (t : ℝ) :
    TangentSpace 𝓘(ℝ,E2) (γ t) :=
  (sphereVariation_zero γ t) ▸
    mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) (0,1)

theorem canonicalNativeNormal_continuous (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) :
    Continuous (fun t : ℝ =>
      (⟨γ t,canonicalNativeNormal γ t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) := by
  have hi : Continuous (fun t : ℝ =>
      (⟨(t,0),(0,1)⟩ : TangentBundle 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ))) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ×ℝ)).symm.continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have h := ((sphereVariation_smooth γ hγ).continuous_tangentMap (by simp)).comp hi
  convert h using 1
  funext t
  exact total_tangent_cast (sphereVariation_zero γ t) _

theorem canonicalNativeNormal_inclusion (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
      (γ t) (canonicalNativeNormal γ t) = canonicalAmbientNormal γ t := by
  let H := sphereVariation γ
  let G : ℝ×ℝ → E3 := Subtype.val ∘ H
  let i : ℝ → ℝ×ℝ := fun s => (t,s)
  have hH := sphereVariation_smooth γ hγ
  have hG : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) ∞ G := cellBoundary3_val_smooth.comp hH
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ i :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hdi : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i 0 1 = (0,1) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt i ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_const t 0).prodMk (hasFDerivAt_id 0)
    rw [hd.fderiv]
    rfl
  have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (G ∘ i) 0 1 = canonicalAmbientNormal γ t := by
    rw [mfderiv_eq_fderiv]
    have hh := normalized_line_derivative (γ t).val (canonicalAmbientNormal γ t)
      (γ t).property (radialCross_left _ _)
    change HasDerivAt (G ∘ i) (canonicalAmbientNormal γ t) 0 at hh
    rw [hh.hasFDerivAt.fderiv]
    change (1 : ℝ) • canonicalAmbientNormal γ t = canonicalAmbientNormal γ t
    exact one_smul ℝ _
  have hchain := mfderiv_comp 0 (hG.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have he := DFunLike.congr_fun hchain 1
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (G ∘ i) 0 1 =
    mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) G (t,0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i 0 1) at he
  rw [hd,hdi] at he
  have hval := mfderiv_comp (t,0) (cellBoundary3_val_smooth.mdifferentiableAt (by simp))
    (hH.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hval (0,1)
  change mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) G (t,0) (0,1) =
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (H (t,0))
      (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) H (t,0) (0,1)) at hv
  exact (inclusion_cast (sphereVariation_zero γ t) _).trans (hv.symm.trans he.symm)

/-- No regularity outside the requested interval enters this argument. -/
theorem canonicalNativeNormal_independent (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) {t : ℝ}
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    LinearIndependent ℝ ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1,canonicalNativeNormal γ t] := by
  let D := mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (γ t)
  have hv : ambientVelocity γ t ≠ 0 := by
    intro hz
    have hzero : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1 = 0 :=
      (cell_sphere_inclusion_injective (γ t))
        ((ambient_velocity_chain γ hγ t).trans (hz.trans (map_zero D).symm))
    have hone : (1:ℝ)=0 := hr (hzero.trans (map_zero _).symm)
    norm_num at hone
  apply LinearIndependent.of_comp D.toLinearMap
  have he : D.toLinearMap ∘ ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1,canonicalNativeNormal γ t] =
      ![ambientVelocity γ t,radialCross (γ t).val (ambientVelocity γ t)] := by
    funext j
    fin_cases j
    · exact ambient_velocity_chain γ hγ t
    · exact canonicalNativeNormal_inclusion γ hγ t
  rw [he]
  exact radialCross_independent (γ t).property (ambient_velocity_orthogonal γ hγ t) hv

theorem canonicalSphereArcNormalTarget_holds : canonicalSphereArcNormalTarget := by
  intro γ hγ hr
  exact ⟨canonicalNativeNormal γ,canonicalNativeNormal_continuous γ hγ,
    canonicalNativeNormal_inclusion γ hγ,fun t ht => canonicalNativeNormal_independent γ hγ (hr t ht)⟩

end Poincare4D.CanonicalSphereArcNormal
#print axioms Poincare4D.CanonicalSphereArcNormal.canonicalSphereArcNormalTarget_holds
