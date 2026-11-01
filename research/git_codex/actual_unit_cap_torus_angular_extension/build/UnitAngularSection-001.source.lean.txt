import UnitTorusAngularTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapTorusAngularExtension
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualOriginalSameCapBoundaryFrame ActualOriginalMarkedTorusLongitude ActualDoublePointNormalForm
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection

lemma angular_sign_nonzero (negative : Bool) : originalTorusAngularSign negative≠0 := by
  cases negative <;> norm_num [originalTorusAngularSign]

lemma angular_sign_square (negative : Bool) :
    originalTorusAngularSign negative*originalTorusAngularSign negative=1 := by
  cases negative <;> norm_num [originalTorusAngularSign]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {negative : Bool}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 (betaPt negative : ℂ) a U} {m : ℤ} {caller : ℝ}

/-- Physical point equality comes from Sec, not a fictional new M. -/
lemma angular_point_eq (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Circle) :
    originalTorusAngularCurve c (betaPt negative) u 0=L.capNew (u : ℂ) := by
  simpa only [originalTorusAngularCurve,Circle.exp_zero,Circle.coe_one,mul_one] using (Sec.boundary_eq u).symm

/-- Reuse the REAL old angular derivative leaf with Sec's true boundary law;
no old annulus/horizontal/normal2disk is asserted for the new cap. -/
lemma new_angular_native_column (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Circle)
    (hs : ((u : ℂ),(betaPt negative : ℂ))∈c.source) :
    tangentTransport (angular_point_eq L Sec u)
      (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c (betaPt negative) u) 0 1)=
        originalTorusAngularSign negative •
          markedColumn L.capNew c (betaPt negative : ℂ) Sec.boundary_eq u 0 := by
  have hcol : (show EuclideanSpace ℝ (Fin 4) from
      markedColumn L.capNew c (betaPt negative : ℂ) Sec.boundary_eq u 0)=
      mfderiv ICoord JFour c ((u : ℂ),(betaPt negative : ℂ)) (0,(1 : ℂ)) := by
    dsimp [markedColumn]
    rw [transport_apply]
    simp
  have hvec : ((0 : ℂ),(originalTorusAngularSign negative : ℂ))=
      originalTorusAngularSign negative • ((0 : ℂ),(1 : ℂ)) := by ext <;> simp
  let D : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ICoord JFour c ((u : ℂ),(betaPt negative : ℂ))
  calc
    _ = D (0,(betaPt negative : ℂ)*Complex.I) :=
      (transport_apply (angular_point_eq L Sec u) _).trans
        (angular_curve_native c (betaPt negative) u hs)
    _ = D (0,(originalTorusAngularSign negative : ℂ)) :=
      congrArg (fun z : ℂ=>D (0,z)) (original_beta_angular_sign negative)
    _ = D (originalTorusAngularSign negative • ((0 : ℂ),(1 : ℂ))) := congrArg D hvec
    _ = originalTorusAngularSign negative • D (0,(1 : ℂ)) := map_smul D _ _
    _ = _ := congrArg (fun v : EuclideanSpace ℝ (Fin 4)=>originalTorusAngularSign negative • v) hcol.symm

lemma new_angular_native_class (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Circle)
    (hs : ((u : ℂ),(betaPt negative : ℂ))∈c.source) :
    (Submodule.Quotient.mk (tangentTransport (angular_point_eq L Sec u)
      (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c (betaPt negative) u) 0 1)) :
        DiskNormalQuotient L.capNew (u : ℂ))=
          originalTorusAngularSign negative • Sec.sigma.value u := by
  rw [new_angular_native_column L Sec u hs,Sec.sigma_value]
  exact map_smul (Submodule.mkQ _) _ _
end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.new_angular_native_class
