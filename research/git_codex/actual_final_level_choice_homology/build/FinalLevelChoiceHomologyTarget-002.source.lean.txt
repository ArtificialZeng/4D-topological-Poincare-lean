import SuspensionChoiceIsotopyMain
import SuspensionFinalRegularityMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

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

/-- Concrete original-space final-level comparison and real homology identity.
The SAME actual read and SAME source map are retained under conjugation. -/
def finalLevelChoiceProperty (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) : Prop :=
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
          integralSingularHomologyMap n (R.comp f)

/-- The literal H1 formula is a real geometric premise, never a wanted
homotopy/homology/degree/normal-orientation success. -/
def finalLevelChoiceHomologyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (H : CappedCylinder (U:Set P)×ℝ→ℝ) (εS εT : ℝ)
    (S : GeneralComparisonSuspension U H εS) (T : GeneralComparisonSuspension U H εT)
    (g : CappedCylinder (U:Set P)→ℝ) (α : ℝ) (_hone : ∀x,H (x,1)=g x-α),
    finalLevelChoiceProperty S T g α

/-- The ORIGINAL fixed normalized family internally supplies its t1 formula. -/
def normalizedLevelChoiceHomologyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)),
    finalLevelChoiceProperty S T g (c+A.b/4)

#print axioms finalLevelChoiceProperty
#print axioms finalLevelChoiceHomologyTarget
#print axioms normalizedLevelChoiceHomologyTarget
end Poincare4D.ActualFinalLevelChoiceHomology
