import LowSpinePi1Target

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Next
open Set Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open ThreeStageMeridian

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : lowSpineComplementPi1Target) :
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    (threeStagePrefix T \ lowSpine T).Nonempty ∧
    ∀ x : ThreeStageLowSpineComplement T, Bijective (FundamentalGroup.map (lowSpineRootInclusion T) x) := hT

/-- Literal nonemptiness checkpoint. -/
theorem exactNonemptyRaw (hT : lowSpineNonemptyTarget) :
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → (threeStagePrefix T \ lowSpine T).Nonempty := hT

/-- Literal surjectivity checkpoint. -/
theorem exactSurjRaw (hT : lowSpineSurjectivityTarget) :
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Surjective (FundamentalGroup.map (lowSpineRootInclusion T) x) := hT

/-- Literal injectivity checkpoint. -/
theorem exactInjRaw (hT : lowSpineInjectivityTarget) :
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Injective (FundamentalGroup.map (lowSpineRootInclusion T) x) := hT

end Poincare4D.ActualLowSpinePi1Next

#print axioms Poincare4D.ActualLowSpinePi1Next.exactRaw
