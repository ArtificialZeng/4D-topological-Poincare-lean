"""Generate source/GateLowSpinePi1.lean from my accepted Stage-block-isotopy gate (7dd3b6a1a, Gate-001); revision 2 for milestone 2.

It KEEPS:
- the all-owned Kernel/std3/safety audit, private and generated counts included;
- the transitive closure (no unsafe constant) with REQUIRED direct-supplier names;
- `@exactNonemptyRaw` and `@exactRaw` (the latter only through the CONDITIONAL producer);
- the nodeBlock-only collaring clause.

It ADDS an honesty clause: no owned theorem has type exactly `lowSpineComplementPi1Target`,
`lowSpineSurjectivityTarget` or `lowSpineInjectivityTarget` (the main target and both checkpoints are NOT claimed). It
prints that `lowSpineNonemptyTarget_holds` is the fully supplied checkpoint.

Efficiency clause: no import whitelist, no transitive supplier census; direct pins only (`spec/pins.py`)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '7dd3b6a1a:research/git_claude/actual_stage_block_isotopy/'
                             'source/GateStageBlockIsotopy.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`StageBlockIsotopyTarget, `StageBlockIsotopyRaw,
    `StageBlockIsotopy, `GateStageBlockIsotopy]''', '''#[`LowSpinePi1Target, `LowSpinePi1Raw,
    `LowSpineCollar, `PathPushoff, `BlockFlatPieces, `CollarSurjectivity, `LowSpinePi1, `GateLowSpinePi1]''')
audit = audit.replace('`GateStageBlockIsotopy\n', '`GateLowSpinePi1\n')
assert 'GateStageBlockIsotopy' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds\n',
            '  let root := `Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone\n')
audit = one(audit, '`Poincare4D.ActualStageBlockIsotopyNext.stageBlockIsotopyTarget',
            '`Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualPositiveRayOpenProof.isOpenEmbedding_positiveRay',
    'Poincare4D.ActualPositiveRayOpenProof.range_positiveRay',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away',
    'Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_one',
    'Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff',
    'Poincare4D.CoreFramedTubeBridge.explicitAttachMap_mem_boundary',
    'Poincare4D.ThreeStageMeridian.explicitAttach_ne_outerMark',
    'Poincare4D.ThreeStageMeridian.root_ne_depth2',
    'Poincare4D.ThreeStageMeridian.root_child_coincidence',
    'Poincare4D.ThreeStageMeridian.root_point_not_core',
    'Poincare4D.ThreeStageMeridian.child_point_not_mem_lowSpine',
    'Poincare4D.ThreeStageMeridian.local_not_core',
    'Poincare4D.ThreeStageMeridian.isClosedEmbedding_spineEval',
    'Poincare4D.ThreeStageMeridian.attachCylinder_zero',
    'Poincare4D.ThreeStageMeridian.meridianPoint_mem',
    'Poincare4D.FinitePeripheralHomotopy.outerMark_not_mem_core',
    'Poincare4D.FiniteCorrectedOuterMark.markingTwist_norm',
    'Poincare4D.FiniteOrientationTransitions.exists_chartMap',
    'Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteOrientationTransitions.finiteSeamMap_low',
    'Poincare4D.FiniteOrientationTransitions.finiteSeamMap_high',
    'Poincare4D.FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap',
    'Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff',
    'Poincare4D.ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube',
    'Poincare4D.ActualStageRetainedBoundary.corrected_mem_boundary',
    'DifferentialGeometry.Topology.square_boundary_homotopic',
    'DifferentialGeometry.Topology.VanKampen.standardConcat_quotient_eq',
    'lebesgue_number_lemma_of_metric',
    'Path.concat_succ',
    'ContinuousOn.union_of_isClosed',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
  -- honesty: the main target and both checkpoints are NOT claimed by any owned theorem
  let unclaimed : Array Name := #[`Poincare4D.ActualLowSpinePi1Next.lowSpineComplementPi1Target,
    `Poincare4D.ActualLowSpinePi1Next.lowSpineInjectivityTarget]
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateLowSpinePi1
    if owned.contains moduleName then
      if let .thmInfo _ := ci then
        for u in unclaimed do
          if ci.type == mkConst u then throwError "Owned theorem {n} claims the unproved {u}"
  liftIO <| IO.println s!"NOT_CLAIMED\\tlowSpineComplementPi1Target, lowSpineInjectivityTarget"
  match env.find? `Poincare4D.ActualLowSpinePi1Proof.lowSpineNonemptyTarget_holds with
  | some ci =>
    unless ci.type == mkConst `Poincare4D.ActualLowSpinePi1Next.lowSpineNonemptyTarget do
      throwError "lowSpineNonemptyTarget_holds has the wrong type"
    liftIO <| IO.println s!"SUPPLIED\\tlowSpineNonemptyTarget (exact frozen type)"
  | none => throwError "Missing lowSpineNonemptyTarget_holds"
  match env.find? `Poincare4D.ActualLowSpinePi1Proof.lowSpineSurjectivityTarget_holds with
  | some ci =>
    unless ci.type == mkConst `Poincare4D.ActualLowSpinePi1Next.lowSpineSurjectivityTarget do
      throwError "lowSpineSurjectivityTarget_holds has the wrong type"
    liftIO <| IO.println s!"SUPPLIED\\tlowSpineSurjectivityTarget (exact frozen type, every basepoint)"
  | none => throwError "Missing lowSpineSurjectivityTarget_holds"
''' + audit[j:]
gate = '''import LowSpinePi1
import LowSpinePi1Raw
import Lean

/-! Strict all-owned gate for CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 2: nonemptiness and surjectivity
supplied; injectivity reduced).

It audits ALL declarations of the owned modules, private and generated ones included:
- the frozen `LowSpinePi1Target` and `LowSpinePi1Raw`;
- the reduction `LowSpineCollar`;
- the generic pushoff `PathPushoff`;
- the block flat pieces `BlockFlatPieces`;
- the collar-free assembly `CollarSurjectivity`;
- the milestone `LowSpinePi1`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an owned theorem whose type is the main target or the injectivity checkpoint.

The REAL producers are compiled against the FROZEN `exactNonemptyRaw` and `exactSurjRaw`; `exactRaw` is used only
through the CONDITIONAL assembly.

The closure USES:
- my `positiveRay` homeomorphism (`f83202f09`) and root's `positiveRay_injective`/`_away`/`blockRay_one`;
- the original seam law `adjacent_block_equal_iff`;
- the CP1/CP1b supplier lemmas (claude `160623043` lineage);
- `outerMark_not_mem_core`/`markingTwist_norm`;
- DG `square_boundary_homotopic`;
- Mathlib `ContinuousOn.union_of_isClosed`.

Collaring-type names (if any) occur only via canonical `nodeBlock`.

The closure also USES the canonical block charts, the open attaching tube, the CP1 seam lemmas, DG uniform subdivision
and Mathlib's Lebesgue number lemma.

Efficiency clause: no import whitelist and no transitive supplier census. NOT claimed: the main target, the
injectivity checkpoint, `CollarInjObligation`, 4.2–5.1, DET. -/

#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone
#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineNonemptyTarget_holds
#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineSurjectivityTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Gate
open Poincare4D.ActualLowSpinePi1Next
open Poincare4D.ActualLowSpinePi1Proof (lowSpineNonemptyTarget_holds lowSpineSurjectivityTarget_holds
  lowSpineMilestone main_of_injObligation)

example : lowSpineNonemptyTarget := lowSpineNonemptyTarget_holds

/-- The gate's own named restatement of the supplied checkpoint (so the owned-module audit covers this gate). -/
theorem gate_lowSpineNonempty : lowSpineNonemptyTarget := lowSpineNonemptyTarget_holds

/-- The gate's own named restatement of the supplied surjectivity checkpoint. -/
theorem gate_lowSpineSurjectivity : lowSpineSurjectivityTarget := lowSpineSurjectivityTarget_holds

/-- The REAL nonemptiness producer through the FROZEN literal raw consumer. -/
example := @exactNonemptyRaw lowSpineNonemptyTarget_holds

/-- The REAL surjectivity producer through the FROZEN literal raw consumer. -/
example := @exactSurjRaw lowSpineSurjectivityTarget_holds

/-- The FROZEN main raw consumer, applied only to the CONDITIONAL assembly. -/
example := fun hi => @exactRaw (main_of_injObligation hi)

end Poincare4D.ActualLowSpinePi1Gate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateLowSpinePi1.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
