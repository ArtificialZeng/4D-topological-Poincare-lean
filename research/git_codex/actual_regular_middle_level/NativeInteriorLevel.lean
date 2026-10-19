import ActualBoundaryLocalFields
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas
import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevel
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Literal original native interior, with its inherited open-subspace topology. -/
abbrev ActualInterior (U : Opens P) :=
  intrinsicInterior nativeModel ∞ (by simp) (M := CappedCylinder (U : Set P))

/-- Literal interior portion of the original level. Neither regularity nor
an abstract four-manifold certificate is hidden in its point set. -/
abbrev InteriorLevel (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :=
  {w : CappedCylinder (U : Set P) // g w = c ∧ nativeModel.IsInteriorPoint w}

/-- The original level/interior subtype is exactly the level in the actual
open interior. This map never changes the underlying W point. -/
def interiorLevelHomeomorph (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :
    InteriorLevel U g c ≃ₜ {w : ActualInterior U // g w = c} where
  toFun w := ⟨⟨w.val,w.property.2⟩,w.property.1⟩
  invFun w := ⟨w.val.val,w.property,w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Euclidean recharting is restricted to the actual native open interior. -/
abbrev actualInteriorAtlas (U : Opens P) :=
  interiorChartedSpace nativeModel ∞ (M := ActualInterior U)

/-- Five real coordinates on that genuine open subset; the boundaryless
model here belongs ONLY to the interior atlas, never to the whole capped W. -/
abbrev interiorModel :=
  (𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1))).transContinuousLinearEquiv fiveCoordinates

instance interiorModel_boundaryless : interiorModel.Boundaryless where
  range_eq_univ := by
    rw [interiorModel,ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ,image_univ]
    exact fiveCoordinates.surjective.range_eq

theorem interiorFunction_smooth (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) :
    let _ := actualInteriorAtlas U
    ContMDiff interiorModel 𝓘(ℝ,ℝ) ∞ (fun x : ActualInterior U => g x) := by
  let _ := actualInteriorAtlas U
  have h : ContMDiff 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,ℝ) ∞
      (fun x : ActualInterior U => g x) :=
    hg.comp (contMDiff_intrinsicInterior_val nativeModel ∞ (by simp))
  simpa only [interiorModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using h

/-- The nonzero derivative in the new interior coordinates is proved from
the SAME original native derivative, by open restriction and model transport. -/
theorem interiorFunction_noncritical (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (x : ActualInterior U) (hreg : ¬IsCriticalPointAt nativeModel g x.val) :
    let _ := actualInteriorAtlas U
    mfderiv interiorModel 𝓘(ℝ,ℝ) (fun y : ActualInterior U => g y) x ≠ 0 := by
  have hgold : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun y : ActualInterior U => g y) :=
    hg.comp contMDiff_subtype_val
  let _ := actualInteriorAtlas U
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  change mfderiv interiorModel 𝓘(ℝ,ℝ) (fun y : ActualInterior U => g y) x ≠ 0
  have ho := mfderiv_interiorAtlas nativeModel hgold x
  have hu := mfderiv_openRestriction nativeModel hg x x.property
  have hn : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1))
      (fun y : ActualInterior U => g y) x := by
    intro hz
    exact hreg ((ho.trans hu).symm.trans hz)
  intro hz
  exact hn ((isCriticalPointAt_transContinuousLinearEquiv_iff
    𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) fiveCoordinates
      (fun y : ActualInterior U => g y) x).mp hz)

end Poincare4D.ActualRegularMiddleLevel
