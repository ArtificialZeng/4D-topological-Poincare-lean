import SuspensionPartialSliceCore
import SuspensionChoiceIsotopyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionChoiceIsotopy

open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {εS εT : ℝ}

/-- Compare actual retained choices, without selecting a different S or T. -/
def actualChoice (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval) :
    CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P) :=
  (actualPartialSlice S s).symm.trans (actualPartialSlice T s)

theorem actualChoice_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) =>
      actualChoice S T sx.1 sx.2) :=
  (sliceForward_continuous T).comp (continuous_fst.prodMk (sliceBackward_continuous S))

theorem actualChoice_inverse_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) =>
      (actualChoice S T sx.1).symm sx.2) :=
  (sliceForward_continuous S).comp (continuous_fst.prodMk (sliceBackward_continuous T))

theorem actualChoice_zero (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    actualChoice S T 0=S.endpointHomeomorph.symm.trans T.endpointHomeomorph := by
  simp only [actualChoice,actualPartialSlice_zero]

theorem actualChoice_one (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    actualChoice S T 1=Homeomorph.refl (CappedCylinder (U : Set P)) := by
  simp only [actualChoice,actualPartialSlice_one]
  apply Homeomorph.ext
  intro x
  rfl

theorem sliceInverse_zero_iff (S : GeneralComparisonSuspension U H εS)
    (s : unitInterval) (x : CappedCylinder (U : Set P)) :
    H ((actualPartialSlice S s).symm x,(s:ℝ))=0 ↔ H (x,1)=0 := by
  simpa only [Homeomorph.apply_symm_apply] using
    (actualPartialSlice_zero_iff S s ((actualPartialSlice S s).symm x)).symm

theorem actualChoice_zero_iff (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) :
    H (actualChoice S T s x,1)=0 ↔ H (x,1)=0 :=
  (actualPartialSlice_zero_iff T s ((actualPartialSlice S s).symm x)).trans
    (sliceInverse_zero_iff S s x)

theorem actualChoice_ends (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) :
    (actualChoice S T s x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    (actualChoice S T s x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P))) := by
  have hS := S.dynamics.ends (x,1) ((s:ℝ)-1)
  have hT := T.dynamics.ends (sliceBackward S s x,(s:ℝ)) (1-(s:ℝ))
  exact ⟨hT.1.trans hS.1,hT.2.trans hS.2⟩

theorem actualChoice_inverse_ends (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) :
    ((actualChoice S T s).symm x∈range (bottom (U : Set P)) ↔ x∈range (bottom (U : Set P))) ∧
    ((actualChoice S T s).symm x∈range (top (U : Set P)) ↔ x∈range (top (U : Set P))) := by
  have hT := T.dynamics.ends (x,1) ((s:ℝ)-1)
  have hS := S.dynamics.ends (sliceBackward T s x,(s:ℝ)) (1-(s:ℝ))
  exact ⟨hS.1.trans hT.1,hS.2.trans hT.2⟩

theorem actualChoice_off_union (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) (hx : x∉S.active∪T.active) :
    actualChoice S T s x=x ∧ (actualChoice S T s).symm x=x := by
  have hxS : x∉S.active := fun h => hx (Or.inl h)
  have hxT : x∉T.active := fun h => hx (Or.inr h)
  have hSb : sliceBackward S s x=x := S.dynamics.spatial_stationary_outside x hxS 1 ((s:ℝ)-1)
  have hTb : sliceBackward T s x=x := T.dynamics.spatial_stationary_outside x hxT 1 ((s:ℝ)-1)
  change sliceForward T s (sliceBackward S s x)=x ∧ sliceForward S s (sliceBackward T s x)=x
  rw [hSb,hTb]
  exact ⟨T.dynamics.spatial_stationary_outside x hxT (s:ℝ) (1-(s:ℝ)),
    S.dynamics.spatial_stationary_outside x hxS (s:ℝ) (1-(s:ℝ))⟩

/-- Restrict the proved entire ambient homeomorphism, with its actual inverse,
to the literal final zero subtype. -/
def actualZeroChoice (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval) :
    {x : CappedCylinder (U : Set P) | H (x,1)=0} ≃ₜ
      {x : CappedCylinder (U : Set P) | H (x,1)=0} :=
  (actualChoice S T s).subtype (fun x => (actualChoice_zero_iff S T s x).symm)

theorem actualZeroChoice_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)=0} =>
      actualZeroChoice S T sx.1 sx.2) :=
  ((actualChoice_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualZeroChoice_inverse_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)=0} =>
      (actualZeroChoice S T sx.1).symm sx.2) :=
  ((actualChoice_inverse_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualZeroChoice_one (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    actualZeroChoice S T 1=Homeomorph.refl {x : CappedCylinder (U : Set P) | H (x,1)=0} := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change actualChoice S T 1 x.val=x.val
  rw [actualChoice_one]
  rfl

theorem choiceIsotopyProperty_holds (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) : choiceIsotopyProperty S T := by
  refine ⟨actualPartialSlice S,actualPartialSlice T,partialSliceProperty_holds S,
    partialSliceProperty_holds T,actualChoice S T,fun _ => rfl,actualChoice_continuous S T,
    actualChoice_inverse_continuous S T,actualChoice_zero S T,actualChoice_one S T,
    fun _ _ => rfl,fun _ _ => rfl,actualChoice_ends S T,actualChoice_inverse_ends S T,
    S.active_compact.union T.active_compact,actualChoice_off_union S T,actualChoice_zero_iff S T,
    actualZeroChoice S T,actualZeroChoice_continuous S T,actualZeroChoice_inverse_continuous S T,
    fun _ _ => rfl,fun _ _ => rfl,?_,actualZeroChoice_one S T⟩
  intro x
  change actualChoice S T 0 x.val=T.endpointHomeomorph (S.endpointHomeomorph.symm x.val)
  rw [actualChoice_zero]
  rfl

theorem actual_choice_isotopy : choiceIsotopyTarget := by
  intro P _ _ _ _ U H εS εT S T
  exact choiceIsotopyProperty_holds S T

#print axioms actual_choice_isotopy
end Poincare4D.ActualSuspensionChoiceIsotopy
