import UnitCapBottomAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualOriginalSameCapBoundaryFrame
open ActualDoublePointNormalForm ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma bottom_c_source (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    (bottomSource L u,beta)∈c.source := by
  have hs := (L.P.fit _ (L.P.rectangle_in (bottom_rectangle u))).2
  have h := E.source_coordinates _ hs
  have hp : polarParam theta0 beta (bottomPoint L u)=(bottomSource L u,beta) := by
    change polarParam theta0 beta (centeredScale L.P.epsilon (multiPatch m ((u : ℝ),0)))=_
    rw [multi_bottom,scale_ray]
    simp [polarParam,bottomSource,unitSource]
  exact hp ▸ h

/-- The literal SAME Sec first column is the actual A(e1). The real epsilon
in the prescribed ray derivative is cancelled only by its proven positivity. -/
lemma bottom_column_equals_A (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Arc) :
    markedColumn L.capNew c beta Sec.boundary_eq (bottomTheta L u) 0=
      actualA L u ClosedBoundaryTwistPatch.e1 := by
  have hSec : L.capNew (bottomSource L u)=c (bottomSource L u,beta) :=
    Sec.boundary_eq (bottomTheta L u)
  have hraybase : oldPrescribedRay c theta0 beta L.P.epsilon (u : ℝ) 0=
      L.capNew (bottomSource L u) := by
    simpa only [oldPrescribedRay,bottomSource,mul_zero,Complex.ofReal_zero,add_zero] using hSec.symm
  have hR := actual_old_ray_is_literal_column L.capNew c theta0 beta L.P.epsilon (u : ℝ)
    Sec.boundary_eq (bottomTheta L u) rfl (bottom_c_source L u) hraybase
  obtain ⟨he,hd,_hn⟩ := L.P.prescribed_normal (u : ℝ) u.property
  have hA : (show Native from actualA L u ClosedBoundaryTwistPatch.e1)=
      mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (bottomPoint L u)
        ClosedBoundaryTwistPatch.e1 :=
    (actualA_native L u _).trans (chartJet_actual L _ _ _)
  have hscaled : L.P.epsilon • markedColumn L.capNew c beta Sec.boundary_eq (bottomTheta L u) 0=
      L.P.epsilon • actualA L u ClosedBoundaryTwistPatch.e1 := by
    calc
      _ = tangentTransport hraybase
          (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta L.P.epsilon (u : ℝ)) 0 1) := hR.symm
      _ = tangentTransport he
          (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta L.P.epsilon (u : ℝ)) 0 1) := by
        rw [transport_apply,transport_apply]
      _ = L.P.epsilon • mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart
          (bottomPoint L u) ClosedBoundaryTwistPatch.e1 := hd
      _ = _ := congrArg (fun v : Native=>L.P.epsilon • v) hA.symm
  exact (smul_right_injective Native L.P.positive.ne') hscaled

lemma actualQ_prescribed_reading (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Arc) :
    actualQ L u (Sec.sigma.value (bottomTheta L u))=bottomReading m (u : ℝ) := by
  have hv := bottom_column_equals_A L Sec u
  have hInv : (actualA L u).symm
      (markedColumn L.capNew c beta Sec.boundary_eq (bottomTheta L u) 0)=ClosedBoundaryTwistPatch.e1 :=
    (congrArg (actualA L u).symm hv).trans ((actualA L u).symm_apply_apply _)
  calc
    _ = actualQ L u (Submodule.Quotient.mk
        (markedColumn L.capNew c beta Sec.boundary_eq (bottomTheta L u) 0)) :=
      congrArg (actualQ L u) (Sec.sigma_value (bottomTheta L u))
    _ = multiReading m ((u : ℝ),0) ((actualA L u).symm
        (markedColumn L.capNew c beta Sec.boundary_eq (bottomTheta L u) 0)) := actualQ_mk L u _
    _ = multiReading m ((u : ℝ),0) ClosedBoundaryTwistPatch.e1 := congrArg (multiReading m ((u : ℝ),0)) hInv
    _ = _ := bottom_reading_formula m (u : ℝ)
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_prescribed_reading
