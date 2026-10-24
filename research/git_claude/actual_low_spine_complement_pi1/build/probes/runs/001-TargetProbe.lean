import ThreeStageMeridianTarget
import CandidateTargets

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Next
open Set Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open ThreeStageMeridian

/-- The root core is literally a member of the depth-0 union in `lowSpine`. -/
theorem rootCore_subset_lowSpine (T : LevelTree) : coreImage T 0 (rootVertex T) ⊆ lowSpine T :=
  fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨rootVertex T, h⟩))

/-- The actual inclusion `T₃ − C₁₋₂ → T₃ − C₁`: the IDENTITY on quotient points. -/
def lowSpineRootInclusion (T : LevelTree) :
    C(ThreeStageLowSpineComplement T, ↥(threeStagePrefix T \ coreImage T 0 (rootVertex T))) :=
  ⟨fun x => ⟨x.val, x.property.1, fun h => x.property.2 (rootCore_subset_lowSpine T h)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem lowSpineRootInclusion_val (T : LevelTree) (x : ThreeStageLowSpineComplement T) :
    (lowSpineRootInclusion T x).val = x.val := rfl

/-- **Checkpoint (supplied, not vacuous).** The complement `T₃ − C₁₋₂` is nonempty. -/
def lowSpineNonemptyTarget : Prop :=
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → (threeStagePrefix T \ lowSpine T).Nonempty

/-- **Checkpoint.** Surjectivity of the actual inclusion on `π₁` at EVERY basepoint. -/
def lowSpineSurjectivityTarget : Prop :=
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Surjective (FundamentalGroup.map (lowSpineRootInclusion T) x)

/-- **Checkpoint.** Injectivity of the actual inclusion on `π₁` at EVERY basepoint. -/
def lowSpineInjectivityTarget : Prop :=
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Injective (FundamentalGroup.map (lowSpineRootInclusion T) x)

/-- **UNPROVED specification (CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1, Freedman 1982 Lemma 4.1).** The literal inclusion
`T₃ − C₁₋₂ → T₃ − C₁` of the unfilled corrected prefix induces a `π₁` isomorphism at every basepoint, and the
complement is nonempty.

NOT claimed: the free-basis description, a reembedded tower, 4.2–5.1, framing, DET. -/
def lowSpineComplementPi1Target : Prop :=
  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    (threeStagePrefix T \ lowSpine T).Nonempty ∧
    ∀ x : ThreeStageLowSpineComplement T, Bijective (FundamentalGroup.map (lowSpineRootInclusion T) x)

end Poincare4D.ActualLowSpinePi1Next

#print axioms Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target
#print axioms Poincare4D.ActualLowSpinePi1Next.lowSpineRootInclusion
