import FinalLevelChoiceHomologyCore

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

/-- Both actual final-level homotopies, all degrees and the SAME read/source. -/
theorem actual_final_level_choice_homology : finalLevelChoiceHomologyTarget :=
  finalLevelChoiceHomologyTarget_holds

/-- Original normalized family supplies H1 internally. -/
theorem actual_normalized_level_choice_homology : normalizedLevelChoiceHomologyTarget :=
  normalizedLevelChoiceHomologyTarget_holds

/-- Entire generic property expanded, including BOTH homotopies and SAME maps. -/
theorem actual_final_level_choice_homology_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P)×ℝ→ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) (_hone : ∀x,H (x,1)=g x-α),
      let Z := FullLevel U g α
  ∃L : unitInterval → Z≃ₜZ,
    (∀s x,(L s x).val=actualChoice S T s x.val) ∧
    (∀s x,((L s).symm x).val=(actualChoice S T s).symm x.val) ∧
    Continuous (fun sx : unitInterval×Z=>L sx.1 sx.2) ∧
    Continuous (fun sx : unitInterval×Z=>(L sx.1).symm sx.2) ∧
    L 1=Homeomorph.refl Z ∧
    ∃K : (⟨L 0,(L 0).continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z),
      (∀s x,K (s,x)=L s x) ∧
    ∃Ki : (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z),
      (∀s x,Ki (s,x)=(L s).symm x) ∧
      (∀n : ℕ,integralSingularHomologyMap n (⟨L 0,(L 0).continuous⟩ : C(Z,Z))=LinearMap.id) ∧
      (∀n : ℕ,integralSingularHomologyMap n
        (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z))=LinearMap.id) ∧
      ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (R : C(Z,Y)) (f : C(X,Z)) (n : ℕ),
        integralSingularHomologyMap n
          ((R.comp (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z))).comp f)=
          integralSingularHomologyMap n (R.comp f) :=
  actual_final_level_choice_homology

/-- Entire original normalized property expanded with its literal final level. -/
theorem actual_normalized_level_choice_homology_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)),
      let Z := FullLevel U g (c+A.b/4)
  ∃L : unitInterval → Z≃ₜZ,
    (∀s x,(L s x).val=actualChoice S T s x.val) ∧
    (∀s x,((L s).symm x).val=(actualChoice S T s).symm x.val) ∧
    Continuous (fun sx : unitInterval×Z=>L sx.1 sx.2) ∧
    Continuous (fun sx : unitInterval×Z=>(L sx.1).symm sx.2) ∧
    L 1=Homeomorph.refl Z ∧
    ∃K : (⟨L 0,(L 0).continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z),
      (∀s x,K (s,x)=L s x) ∧
    ∃Ki : (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z)).Homotopy (ContinuousMap.id Z),
      (∀s x,Ki (s,x)=(L s).symm x) ∧
      (∀n : ℕ,integralSingularHomologyMap n (⟨L 0,(L 0).continuous⟩ : C(Z,Z))=LinearMap.id) ∧
      (∀n : ℕ,integralSingularHomologyMap n
        (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z))=LinearMap.id) ∧
      ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (R : C(Z,Y)) (f : C(X,Z)) (n : ℕ),
        integralSingularHomologyMap n
          ((R.comp (⟨(L 0).symm,(L 0).symm.continuous⟩ : C(Z,Z))).comp f)=
          integralSingularHomologyMap n (R.comp f) :=
  actual_normalized_level_choice_homology

#print axioms actual_final_level_choice_homology
#print axioms actual_normalized_level_choice_homology
#print axioms actual_final_level_choice_homology_literal
#print axioms actual_normalized_level_choice_homology_literal
end Poincare4D.ActualFinalLevelChoiceHomology
