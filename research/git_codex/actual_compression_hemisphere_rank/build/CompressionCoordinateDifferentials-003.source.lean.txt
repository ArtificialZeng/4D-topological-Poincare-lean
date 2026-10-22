import CompressionHemisphereRankTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualCompressionHemisphereRank
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open ActualCompressionHemisphereRankSpec ManifoldRelativeImmersion

/-- Ordinary real coordinate projection on the ambient E3 model. -/
def coordinateProjection (i : Fin 3) : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

@[simp] theorem coordinateProjection_apply (i : Fin 3) (v : E3) :
    coordinateProjection i v=v i := rfl

/-- The literal horizontal complex projection, as a real continuous linear map. -/
def horizontalProjection : E3 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((coordinateProjection 0).prod (coordinateProjection 1))

@[simp] theorem horizontalProjection_apply (v : E3) :
    horizontalProjection v=⟨v 0,v 1⟩ := by
  apply Complex.ext <;> simp [horizontalProjection,Complex.equivRealProdCLM_symm_apply]

/-- The original fixed cap scalar, retained literally. -/
def capProjection : E3 →L[ℝ] ℂ := (2 / Real.sqrt 3 : ℝ) • horizontalProjection

theorem original_sh_eq_projection : CompressionSphere.sh=
    coordinateProjection 2 ∘ (Subtype.val : CellBoundary 3 → E3) := rfl

theorem original_sxy_eq_projection : CompressionSphere.sxy=
    horizontalProjection ∘ (Subtype.val : CellBoundary 3 → E3) := by
  funext p
  simp [CompressionSphere.sxy,CompressionSphere.sx,CompressionSphere.sy]

theorem original_capCoord_eq_projection : CompressionSphere.capCoord=
    capProjection ∘ (Subtype.val : CellBoundary 3 → E3) := by
  funext p
  change (2 / Real.sqrt 3 : ℝ) • CompressionSphere.sxy p=
    (2 / Real.sqrt 3 : ℝ) • horizontalProjection p.val
  rw [original_sxy_eq_projection]
  rfl

/-- Global smoothness in the actual transported canonical sphere atlas. -/
theorem original_sh_smooth : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,ℝ) ∞ CompressionSphere.sh := by
  rw [original_sh_eq_projection]
  exact (coordinateProjection 2).contMDiff.comp cellBoundary3_val_smooth

theorem original_sxy_smooth : ContMDiff 𝓘(ℝ,E2) IPlane ∞ CompressionSphere.sxy := by
  rw [original_sxy_eq_projection]
  exact horizontalProjection.contMDiff.comp cellBoundary3_val_smooth

theorem original_capCoord_smooth : ContMDiff 𝓘(ℝ,E2) IPlane ∞ CompressionSphere.capCoord := by
  rw [original_capCoord_eq_projection]
  exact capProjection.contMDiff.comp cellBoundary3_val_smooth

/-- Exact native chain rule through the TRUE inclusion derivative. -/
theorem projection_native_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E3 →L[ℝ] F) (p : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,F) (L ∘ (Subtype.val : CellBoundary 3 → E3)) p=
      L.comp (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p) := by
  have hc := mfderiv_comp p ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (cellBoundary3_val_smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,L.fderiv] at hc
  change mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,F) (L ∘ (Subtype.val : CellBoundary 3 → E3)) p=
    L.comp (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p) at hc
  exact hc

theorem original_sh_native_derivative (p : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,ℝ) CompressionSphere.sh p=
      (coordinateProjection 2).comp
        (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p) := by
  rw [original_sh_eq_projection]
  exact projection_native_derivative _ p

theorem original_sxy_native_derivative (p : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.sxy p=
      horizontalProjection.comp
        (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p) := by
  rw [original_sxy_eq_projection]
  exact projection_native_derivative _ p

theorem original_capCoord_native_derivative (p : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p=
      capProjection.comp
        (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p) := by
  rw [original_capCoord_eq_projection]
  exact projection_native_derivative _ p

theorem compressionCoordinatesSmoothTarget_holds : compressionCoordinatesSmoothTarget :=
  ⟨original_sh_smooth,original_sxy_smooth,original_capCoord_smooth⟩

end Poincare4D.ActualCompressionHemisphereRank
#print axioms Poincare4D.ActualCompressionHemisphereRank.compressionCoordinatesSmoothTarget_holds
