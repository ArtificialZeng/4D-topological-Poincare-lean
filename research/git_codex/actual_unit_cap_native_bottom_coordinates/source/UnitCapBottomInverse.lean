import UnitCapBottomAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualNormalQuotientBundle ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma bottomPoint_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (bottomPoint L) :=
  (scale_smooth L.P.epsilon).continuous.comp
    ((ActualIntegerFrequencyTwistPatch.multi_smooth m).continuous.comp
      (continuous_subtype_val.prodMk continuous_const))

/-- Genuine total tangent-bundle continuity, with ACTUAL physical base
transport from E.chart to the SAME new cap. -/
lemma actualA_joint (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun p : Arc × Four=>
      (⟨L.capNew (bottomSource L p.1),actualA L p.1 p.2⟩ : TangentBundle JFour X)) := by
  let inp : Arc × Four → TangentBundle ActualUnitPolarTwistPatch.sourceModel Four :=
    fun p=>⟨bottomPoint L p.1,p.2⟩
  have hin : Continuous inp := by
    convert! (tangentBundleModelSpaceHomeomorph ActualUnitPolarTwistPatch.sourceModel).symm.continuous.comp
      (((bottomPoint_continuous L).comp continuous_fst).prodMk continuous_snd) using 1
  have hmap : Continuous (fun p : Arc × Four=>
      tangentMap ActualUnitPolarTwistPatch.sourceModel JFour E.chart (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := (L.P.fit _ (L.P.rectangle_in (bottom_rectangle p.1))).2
    have hc := E.chart.contMDiffOn.contMDiffAt (E.chart.open_source.mem_nhds hs)
    exact (hc.continuousAt_tangentMap (by simp)).comp hin.continuousAt
  apply hmap.congr
  intro p
  exact (tangent_bundle_transport (bottomBaseEq L p.1) _).symm

lemma model_inverse_bottom_continuous (_L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun u : Arc=>multiRightInverse m ((u : ℝ),0)) :=
  (multiRightInverse_continuous m).comp_continuous
    (continuous_subtype_val.prodMk continuous_const) bottom_rectangle

/-- Explicit model inverse followed by the REAL actual chart derivative,
then the original native quotient map. No topology is replaced. -/
lemma actualQ_inverse_joint (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (fun p : Arc × ℂ=>
      (⟨bottomDisk L p.1,(actualQ L p.1).symm p.2⟩ : NormalTotal L.capNew disk)) := by
  have hvec : Continuous (fun p : Arc × ℂ=>multiRightInverse m ((p.1 : ℝ),0) p.2) :=
    ((model_inverse_bottom_continuous L).comp continuous_fst).clm_apply continuous_snd
  have htan := (actualA_joint L).comp (continuous_fst.prodMk hvec)
  have hp : Continuous (fun p : Arc × ℂ=>
      (⟨bottomDisk L p.1,actualA L p.1 (multiRightInverse m ((p.1 : ℝ),0) p.2)⟩ : NativePullback L.capNew disk)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun z : disk=>L.capNew z)).continuous_iff.mpr
    exact ((bottomDisk_continuous L).comp continuous_fst).prodMk htan
  have hquot := (nativeQuotient_continuous L.capNew disk).comp hp
  apply hquot.congr
  intro p
  exact congrArg (fun q : DiskNormalQuotient L.capNew (bottomSource L p.1)=>
    (⟨bottomDisk L p.1,q⟩ : NormalTotal L.capNew disk)) (actualQ_symm L p.1 p.2).symm
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_inverse_joint
