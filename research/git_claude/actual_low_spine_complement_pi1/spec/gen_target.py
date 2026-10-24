"""Generate the FROZEN Target/Raw of CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (integration b98079a37).

Freedman 1982 Lemma 4.1 (printed pp. 387-388). The literal inclusion of the UNFILLED complement `T3 - C1-2` into
`T3 - C1` induces a pi1 isomorphism at EVERY basepoint.

Objects, all EXISTING and none redefined: `Poincare4D.ThreeStageMeridian.threeStagePrefix`, `lowSpine`, `coreImage`
and `ThreeStageLowSpineComplement` (claude fc2b4231c), and `CoreCassonTarget.NoTerminalVertices`.

The only new definition is `lowSpineRootInclusion`, the identity on quotient points. Its well-definedness is proved
in this file from the literal union in `lowSpine`.

The targets are:
- nonemptiness, which must be supplied;
- surjectivity and injectivity checkpoints at EVERY x;
- the main target, in the contract's exact shape.

There is no target-pi1, free-basis, homotopy, dual, framing or complement-equivalence premise."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Next
open Set Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open ThreeStageMeridian
'''
DEFS = '''
/-- The root core is literally a member of the depth-0 union in `lowSpine`. -/
theorem rootCore_subset_lowSpine (T : LevelTree) : coreImage T 0 (rootVertex T) ⊆ lowSpine T :=
  fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨rootVertex T, h⟩))

/-- The actual inclusion `T₃ − C₁₋₂ → T₃ − C₁`: the IDENTITY on quotient points. -/
def lowSpineRootInclusion (T : LevelTree) :
    C(ThreeStageLowSpineComplement T, ↥(threeStagePrefix T \\ coreImage T 0 (rootVertex T))) :=
  ⟨fun x => ⟨x.val, x.property.1, fun h => x.property.2 (rootCore_subset_lowSpine T h)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem lowSpineRootInclusion_val (T : LevelTree) (x : ThreeStageLowSpineComplement T) :
    (lowSpineRootInclusion T x).val = x.val := rfl
'''
NONEMPTY = '''  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → (threeStagePrefix T \\ lowSpine T).Nonempty'''
SURJ = '''  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Surjective (FundamentalGroup.map (lowSpineRootInclusion T) x)'''
INJ = '''  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    ∀ x : ThreeStageLowSpineComplement T, Injective (FundamentalGroup.map (lowSpineRootInclusion T) x)'''
MAIN = '''  ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T →
    (threeStagePrefix T \\ lowSpine T).Nonempty ∧
    ∀ x : ThreeStageLowSpineComplement T, Bijective (FundamentalGroup.map (lowSpineRootInclusion T) x)'''
target = ('import ThreeStageMeridianTarget\nimport CandidateTargets\n\n' + HDR + DEFS + '''
/-- **Checkpoint (supplied, not vacuous).** The complement `T₃ − C₁₋₂` is nonempty. -/
def lowSpineNonemptyTarget : Prop :=
''' + NONEMPTY + '''

/-- **Checkpoint.** Surjectivity of the actual inclusion on `π₁` at EVERY basepoint. -/
def lowSpineSurjectivityTarget : Prop :=
''' + SURJ + '''

/-- **Checkpoint.** Injectivity of the actual inclusion on `π₁` at EVERY basepoint. -/
def lowSpineInjectivityTarget : Prop :=
''' + INJ + '''

/-- **UNPROVED specification (CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1, Freedman 1982 Lemma 4.1).** The literal inclusion
`T₃ − C₁₋₂ → T₃ − C₁` of the unfilled corrected prefix induces a `π₁` isomorphism at every basepoint, and the
complement is nonempty.

NOT claimed: the free-basis description, a reembedded tower, 4.2–5.1, framing, DET. -/
def lowSpineComplementPi1Target : Prop :=
''' + MAIN + '''

end Poincare4D.ActualLowSpinePi1Next

#print axioms Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target
#print axioms Poincare4D.ActualLowSpinePi1Next.lowSpineRootInclusion
''')
raw = ('import LowSpinePi1Target\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : lowSpineComplementPi1Target) :
''' + MAIN + ''' := hT

/-- Literal nonemptiness checkpoint. -/
theorem exactNonemptyRaw (hT : lowSpineNonemptyTarget) :
''' + NONEMPTY + ''' := hT

/-- Literal surjectivity checkpoint. -/
theorem exactSurjRaw (hT : lowSpineSurjectivityTarget) :
''' + SURJ + ''' := hT

/-- Literal injectivity checkpoint. -/
theorem exactInjRaw (hT : lowSpineInjectivityTarget) :
''' + INJ + ''' := hT

end Poincare4D.ActualLowSpinePi1Next

#print axioms Poincare4D.ActualLowSpinePi1Next.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'LowSpinePi1Target.lean'), 'w').write(target)
    open(os.path.join(out, 'LowSpinePi1Raw.lean'), 'w').write(raw)
    print('ok')
