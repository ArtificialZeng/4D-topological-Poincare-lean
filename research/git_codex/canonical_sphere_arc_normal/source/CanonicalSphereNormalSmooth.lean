import CanonicalSphereNormal

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

private theorem total_tangent_cast_smooth {x y : CellBoundary 3} (h : x = y)
    (v : TangentSpace 𝓘(ℝ,E2) x) :
    (⟨y,h ▸ v⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3)) = ⟨x,v⟩ := by
  cases h
  rfl

/-- The same canonical normal is globally smooth as an actual native tangent
bundle section; no rank condition away from the arc is needed. -/
theorem canonicalNativeNormal_smooth (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,E2)).tangent ∞ (fun t : ℝ =>
      (⟨γ t,canonicalNativeNormal γ t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) := by
  have hi : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ×ℝ)).tangent ∞ (fun t : ℝ =>
      (⟨(t,0),(0,1)⟩ : TangentBundle 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ))) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℝ×ℝ))).comp
      (((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contMDiff)
  have h := ((sphereVariation_smooth γ hγ).contMDiff_tangentMap (m := ∞) (by simp)).comp hi
  convert h using 1
  funext t
  exact total_tangent_cast_smooth (sphereVariation_zero γ t) _

end Poincare4D.CanonicalSphereArcNormal
#print axioms Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_smooth
