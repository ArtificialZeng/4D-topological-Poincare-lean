import UnitCapBottomJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def readingOperator (L : UnitCapIntegerInsertionData E m caller) (q : Plane) (hq : q∈L.V) :
    Native →L[ℝ] ℂ := (multiReading m q).comp (chartJet L q hq).symm.toContinuousLinearMap

/-- Kernel of the TRUE native operator is the TRUE new-cap tangent range.
The physical epsilon is cancelled only using L.P.positive. -/
lemma reading_kernel_source (L : UnitCapIntegerInsertionData E m caller)
    (q : Plane) (hq : q∈L.V) (hv : 0≤q.2) :
    (readingOperator L q hq).ker=
      (show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew (L.sourceChart q)).range := by
  rw [plateau_native_range L q hq (by linarith [L.eta_pos])]
  ext v
  change multiReading m q ((chartJet L q hq).symm v)=0 ↔
    v∈(mfderiv ActualUnitPolarTwistPatch.planeModel JFour (physicalPatch E L.P.epsilon m) q).range
  constructor
  · intro hzero
    have hm : (chartJet L q hq).symm v∈(fderiv ℝ (multiPatch m) q).range := by
      rw [←multiReading_kernel m q hv]
      exact hzero
    obtain ⟨w,hw⟩ := hm
    refine ⟨L.P.epsilon⁻¹ • w,?_⟩
    rw [physical_patch_derivative E L.P.epsilon m q (L.P.fit q (L.V_physical hq)).2]
    change chartJet L q hq (L.P.epsilon • fderiv ℝ (multiPatch m) q (L.P.epsilon⁻¹ • w))=v
    have hScale : fderiv ℝ (multiPatch m) q (L.P.epsilon⁻¹ • w)=
        L.P.epsilon⁻¹ • fderiv ℝ (multiPatch m) q w := map_smul _ _ _
    rw [hScale,smul_smul,mul_inv_cancel₀ L.P.positive.ne',one_smul]
    exact (congrArg (chartJet L q hq) hw).trans ((chartJet L q hq).apply_symm_apply v)
  · rintro ⟨w,rfl⟩
    rw [physical_patch_derivative E L.P.epsilon m q (L.P.fit q (L.V_physical hq)).2]
    change multiReading m q ((chartJet L q hq).symm
      (chartJet L q hq (L.P.epsilon • fderiv ℝ (multiPatch m) q w)))=0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hm : L.P.epsilon • fderiv ℝ (multiPatch m) q w∈(multiReading m q).ker := by
      rw [multiReading_kernel m q hv]
      exact ⟨L.P.epsilon • w,by rw [map_smul];rfl⟩
    exact hm

lemma reading_kernel_bottom (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    (readingOperator L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).ker=
      (show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew (bottomSource L u)).range := by
  have h := reading_kernel_source L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u)) (le_refl 0)
  have hR := congrArg (fun z : ℂ=>(show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew z).range)
    (bottom_source_chart L u)
  exact h.trans hR

/-- Descends the actual operator through the actual new-cap quotient. -/
def bottomQuotient (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    DiskNormalQuotient L.capNew (bottomSource L u) →ₗ[ℝ] ℂ :=
  (mfderiv IPlane JFour L.capNew (bottomSource L u)).range.liftQ
    (readingOperator L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).toLinearMap
    (le_of_eq (reading_kernel_bottom L u).symm)

lemma bottomQuotient_mk (L : UnitCapIntegerInsertionData E m caller) (u : Arc) (v : Native) :
    bottomQuotient L u (Submodule.Quotient.mk v)=
      multiReading m ((u : ℝ),0) ((chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm v) := rfl

lemma bottomQuotient_bijective (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    Bijective (bottomQuotient L u) := by
  constructor
  · apply (bottomQuotient L u).ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro v
    change readingOperator L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u)) v=0 ↔
      (Submodule.Quotient.mk v : DiskNormalQuotient L.capNew (bottomSource L u))=0
    rw [Submodule.Quotient.mk_eq_zero,←reading_kernel_bottom L u]
    rfl
  · intro w
    refine ⟨Submodule.Quotient.mk (chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))
      (multiRightInverse m ((u : ℝ),0) w)),?_⟩
    rw [bottomQuotient_mk,ContinuousLinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (multi_right_inverse m ((u : ℝ),0) (le_refl 0)) w

def actualQ (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    DiskNormalQuotient L.capNew (bottomSource L u) ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective (bottomQuotient L u) (bottomQuotient_bijective L u)

lemma actualQ_mk (L : UnitCapIntegerInsertionData E m caller) (u : Arc)
    (v : TangentSpace JFour (L.capNew (bottomSource L u))) :
    actualQ L u (Submodule.Quotient.mk v)=multiReading m ((u : ℝ),0) ((actualA L u).symm v) := by
  change multiReading m ((u : ℝ),0) ((chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm v)=_
  exact congrArg (multiReading m ((u : ℝ),0)) (actualA_inverse_native L u v).symm

lemma actualQ_symm (L : UnitCapIntegerInsertionData E m caller) (u : Arc) (w : ℂ) :
    (actualQ L u).symm w=Submodule.Quotient.mk (actualA L u (multiRightInverse m ((u : ℝ),0) w)) := by
  apply (actualQ L u).injective
  rw [LinearEquiv.apply_symm_apply,actualQ_mk,ContinuousLinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (multi_right_inverse m ((u : ℝ),0) (le_refl 0)) w).symm
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_symm
