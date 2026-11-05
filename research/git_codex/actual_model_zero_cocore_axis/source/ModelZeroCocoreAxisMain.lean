import ModelZeroCocoreAxisCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualModelZeroCocoreAxis

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open ActualNativeInteriorPair ActualBoundedEndPair EndRoundingSameCut
open ActualOriginalUpperLevelNormalProduct ActualInitialCocoreAxis ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Public exact frozen generic producer. -/
theorem actual_model_zero_cocore_axis : modelZeroCocoreAxisTarget :=
  modelZeroCocoreAxisTarget_holds

/-- Full literal expansion of both target and geometric property. -/
theorem actual_model_zero_cocore_axis_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ)
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2),
    let x := fun z : CoreSphere => selectedCellParameters F p h₂
      ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)
    let radius := fun s : unitInterval => Real.sqrt
      ((1-(s:ℝ))*(A.qI p).r^2+2*(s:ℝ)*(A.qI p).ε)
    ∃γ : C(unitInterval×CoreSphere,CappedCylinder (U:Set P)),
      (∀s,0<radius s ∧ radius s≤Real.sqrt (2*(A.qI p).ε) ∧
        Real.sqrt (2*(A.qI p).ε)<(A.qI p).R₀ ∧ (A.qI p).R₀<(A.qI p).R₁) ∧
      (∀sz,γ sz=(F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
        (radius sz.1 • ((x sz.2).2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
      (∀sz,normalizedFamily A (γ sz,(sz.1:ℝ))=0) ∧
      (∀z,γ (0,z)=(controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg (selectedPoint A.cut p h₂
          ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)))).val) ∧
      (∀z,γ (1,z)=(F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
        (Real.sqrt (2*(A.qI p).ε) •
          ((x z).2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
      ∀z,g (γ (1,z))=c+A.b/4 := actual_model_zero_cocore_axis

#print axioms actual_model_zero_cocore_axis
#print axioms actual_model_zero_cocore_axis_literal
end Poincare4D.ActualModelZeroCocoreAxis
