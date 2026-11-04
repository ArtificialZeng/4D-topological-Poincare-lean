import InitialCocoreAxisCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualInitialCocoreAxis

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open ActualNativeInteriorPair ActualBoundedEndPair EndRoundingSameCut
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Exact frozen generic producer. -/
theorem actual_initial_cocore_axis : initialCocoreAxisTarget :=
  initialCocoreAxisTarget_holds

/-- Literal expanded consumer: every closed source vector, actual physical
point, original inverse chart and full vector/norm/energy formula are retained. -/
theorem actual_initial_cocore_axis_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ)
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2) (b : ClosedCell 3),
    let x := selectedCellParameters F p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)
    let y := recombine (F.interior.hk p.val) 0
      ((A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))
    let w := (controlledAllStrataPastingHomeomorph A
      (A.cut.unionHomeomorph hg
        (selectedPoint A.cut p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)))).val
    w=(F.interior.D p.val).χ y ∧
      (F.interior.D p.val).χ.symm w=y ∧
      negPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=0 ∧
      posPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=
        (A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) ∧
      morseNorm 5 y=(A.qI p).r*‖b.val‖ ∧
      g w=c+(A.b/8)*‖b.val‖^2 := actual_initial_cocore_axis

#print axioms actual_initial_cocore_axis
#print axioms actual_initial_cocore_axis_literal
end Poincare4D.ActualInitialCocoreAxis
