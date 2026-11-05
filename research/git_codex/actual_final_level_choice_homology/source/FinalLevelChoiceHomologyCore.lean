import FinalLevelChoiceHomologyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFinalLevelChoiceHomology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport NativeJointSuspension
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualJointGlobalRegularFamily ActualSuspensionChoiceIsotopy
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U:Set P)×ℝ→ℝ} {εS εT : ℝ}

/-- The literal final-level family is a genuine restriction of the SAME
ambient actualChoice, without reselecting either suspension. -/
def actualFinalLevelChoice (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ)
    (hone : ∀x,H (x,1)=g x-α) (s : unitInterval) :
    FullLevel U g α≃ₜFullLevel U g α :=
  (actualChoice S T s).subtype (fun x=>by
    simpa only [hone,sub_eq_zero] using (actualChoice_zero_iff S T s x).symm)

/-- Forward joint continuity in the genuine literal-level topology. -/
theorem actualFinalLevelChoice_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) (hone : ∀x,H (x,1)=g x-α) :
    Continuous (fun sx : unitInterval×FullLevel U g α=>
      actualFinalLevelChoice S T g α hone sx.1 sx.2) :=
  ((actualChoice_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Inverse joint continuity is also supplied, not merely pointwise invertibility. -/
theorem actualFinalLevelChoice_inverse_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) (hone : ∀x,H (x,1)=g x-α) :
    Continuous (fun sx : unitInterval×FullLevel U g α=>
      (actualFinalLevelChoice S T g α hone sx.1).symm sx.2) :=
  ((actualChoice_inverse_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualFinalLevelChoice_one (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) (hone : ∀x,H (x,1)=g x-α) :
    actualFinalLevelChoice S T g α hone 1=Homeomorph.refl (FullLevel U g α) := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change actualChoice S T 1 x.val=x.val
  rw [actualChoice_one]
  rfl

/-- Actual forward/inverse level homotopies and all-degree read invariance. -/
theorem finalLevelChoiceHomologyTarget_holds : finalLevelChoiceHomologyTarget := by
  intro P _ _ _ _ U H εS εT S T g α hone
  let Z := FullLevel U g α
  let L := actualFinalLevelChoice S T g α hone
  have hL := actualFinalLevelChoice_continuous S T g α hone
  have hLi := actualFinalLevelChoice_inverse_continuous S T g α hone
  have hOne : L 1=Homeomorph.refl Z := actualFinalLevelChoice_one S T g α hone
  let K : (⟨L 0,(L 0).continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z) :=
    {toContinuousMap := ⟨fun sx=>L sx.1 sx.2,hL⟩
     map_zero_left := fun _=>rfl
     map_one_left := by intro x;change L 1 x=x;rw [hOne];rfl}
  let Ki : (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z) :=
    {toContinuousMap := ⟨fun sx=>(L sx.1).symm sx.2,hLi⟩
     map_zero_left := fun _=>rfl
     map_one_left := by intro x;change (L 1).symm x=x;rw [hOne];rfl}
  have hMap (n : ℕ) : integralSingularHomologyMap n
      (⟨L 0,(L 0).continuous⟩ : C(Z,Z))=LinearMap.id := by
    calc
      _=integralSingularHomologyMap n (ContinuousMap.id Z) :=
        integralSingularHomologyMap_homotopic n ⟨K⟩
      _=LinearMap.id := by rw [integralSingularHomologyMap_id]
  have hMapi (n : ℕ) : integralSingularHomologyMap n
      (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z))=LinearMap.id := by
    calc
      _=integralSingularHomologyMap n (ContinuousMap.id Z) :=
        integralSingularHomologyMap_homotopic n ⟨Ki⟩
      _=LinearMap.id := by rw [integralSingularHomologyMap_id]
  refine ⟨L,(fun _ _=>rfl),(fun _ _=>rfl),hL,hLi,hOne,K,(fun _ _=>rfl),Ki,
    (fun _ _=>rfl),hMap,hMapi,?_⟩
  intro X Y _ _ R f n
  let inv : C(Z,Z) := ⟨(L 0).symm,(L 0).symm.continuous⟩
  calc
    integralSingularHomologyMap n ((R.comp inv).comp f)=
      (integralSingularHomologyMap n (R.comp inv)).comp
        (integralSingularHomologyMap n f) := integralSingularHomologyMap_comp n f (R.comp inv)
    _=((integralSingularHomologyMap n R).comp (integralSingularHomologyMap n inv)).comp
        (integralSingularHomologyMap n f) :=
      congrArg (fun m=>m.comp (integralSingularHomologyMap n f))
        (integralSingularHomologyMap_comp n inv R)
    _=(integralSingularHomologyMap n R).comp (integralSingularHomologyMap n f) := by
      rw [show integralSingularHomologyMap n inv=LinearMap.id from hMapi n,LinearMap.comp_id]
    _=integralSingularHomologyMap n (R.comp f) := (integralSingularHomologyMap_comp n f R).symm

/-- Original fixed normalized family supplies the literal H1 equation internally. -/
theorem normalizedLevelChoiceHomologyTarget_holds : normalizedLevelChoiceHomologyTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A S T
  apply finalLevelChoiceHomologyTarget_holds P U (normalizedFamily A) (A.b/200) (A.b/200) S T g (c+A.b/4)
  intro x
  rw [normalizedFamily_one]
  ring

#print axioms actualFinalLevelChoice
#print axioms actualFinalLevelChoice_continuous
#print axioms actualFinalLevelChoice_inverse_continuous
#print axioms actualFinalLevelChoice_one
#print axioms finalLevelChoiceHomologyTarget_holds
#print axioms normalizedLevelChoiceHomologyTarget_holds
end Poincare4D.ActualFinalLevelChoiceHomology
