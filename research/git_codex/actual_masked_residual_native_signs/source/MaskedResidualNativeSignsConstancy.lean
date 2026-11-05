import MaskedResidualNativeSignsTarget
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Matrix

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
namespace Poincare4D.ActualMaskedResidualNativeSigns
open ActualNativeChartMixedCoefficient

/-- Genuine continuity of the actual written determinant follows from the
continuous field of opposing Fréchet derivatives in the SAME fixed chart. -/
theorem writtenDet_continuous {A : Type} [TopologicalSpace A]
    (B : A → (ℂ →L[ℝ] (ℂ × ℂ))) (hB : Continuous B) :
    Continuous (fun v : A=>
      (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix (complexSheetMatrix (B v))).det) := by
  have h1 : Continuous (fun v : A=>B v (1:ℂ)) := hB.clm_apply continuous_const
  have hi : Continuous (fun v : A=>B v Complex.I) := hB.clm_apply continuous_const
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [ActualIntersectionSign.jointMatrix,complexSheetMatrix,complexPairCoordinates,
      stdFirstSheetMatrix,Matrix.of_apply,ContinuousLinearMap.inl_apply,
      Fin.isValue,ite_true] <;> fun_prop

/-- The IVT forbids a zero-free continuous real function on a connected
parameter carrier from changing its computed sign. This is used only after
actual chart geometry has supplied continuity and nonsingularity. -/
theorem continuous_nonzero_sign_eq {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    (D : A → ℝ) (hD : Continuous D) (hne : ∀ x,D x≠0) (a b : A) :
    SignType.sign (D a)=SignType.sign (D b) := by
  have hflip (x y : A) (hx : D x<0) (hy : 0<D y) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ x y hD ⟨hx.le,hy.le⟩
    exact hne z hz
  rcases (hne a).lt_or_gt with ha|ha
  · have hb : D b<0 := by
      rcases (hne b).lt_or_gt with hb|hb
      · exact hb
      · exact False.elim (hflip a b ha hb)
    simp only [sign_neg ha,sign_neg hb]
  · have hb : 0<D b := by
      rcases (hne b).lt_or_gt with hb|hb
      · exact False.elim (hflip b a hb ha)
      · exact hb
    simp only [sign_pos ha,sign_pos hb]

/-- The SAME complex parameter ball is convex, including at parameter zero.
No nonemptiness of the old hit-label type is required. -/
theorem ball_nonzero_sign_eq {η : ℝ} (D : ball (0:ℂ) η → ℝ)
    (hD : Continuous D) (hne : ∀ x,D x≠0) (a b : ball (0:ℂ) η) :
    ((SignType.sign (D a) : SignType) : ℤ)=((SignType.sign (D b) : SignType) : ℤ) := by
  let : PreconnectedSpace (ball (0:ℂ) η) :=
    Subtype.preconnectedSpace (convex_ball (0:ℂ) η).isPreconnected
  exact congrArg (fun s : SignType=>(s:ℤ)) (continuous_nonzero_sign_eq D hD hne a b)

end Poincare4D.ActualMaskedResidualNativeSigns
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.writtenDet_continuous
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.ball_nonzero_sign_eq
