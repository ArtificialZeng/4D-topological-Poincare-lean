# Fresh generic cap against the actual immersed original disk

Task CX-RESUME-IMMERSED-OPPOSING-CAP-PREPARATION; integration contract 687d43ec6.
Author: Codex proof engineer, codex-3 / agent/codex-3.
Logical target freeze: 4a6d3b5c8. Its declaration name and source bytes are
unchanged; the module filename was changed to avoid an actual dependency collision.

## Exact producer and original data

Import `ImmersedOpposingCapMain`.
Namespace `Poincare4D.ActualImmersedOpposingCapPreparation`.

- `immersedOpposingCapPreparationTarget_holds`: the full frozen target.
- `immersedOpposingCapPreparation_raw`: the entire expanded raw consumer.
- `betaPt_eq_neg_crossing`: the original cap angle equals the negative second
  retained crossing angle as an equality of Circle parameters.
- `immersedGenericCapAvoidanceTarget_holds`: the fresh actual cap and collar
  avoidance before its new opposing-intersection preparation.

The inputs are original T,hT,w and a globally smooth g:complex->ieSet on the
SAME OriginalExpandedDisk, immersed on that disk and with native interior
values, together with exact OriginalSingleTorusIncidence retaining both
original angular parameters and the actual originalHitInDisk. There is no
successful cap, avoidance collar, finite hit list, finite smooth-cover or
self-transversality assumption for g.

The result retains every output field of OriginalCollaredCapTarget, now with
all opposing points restricted to this same disk and evaluated by g. In
particular it constructs d0, a generic cap d and ONE preparedCap, preserving
the literal original incoming circle generator and a genuine annular collar;
RelativeReplacement from both d and d0; immersion, interior values,
self-transversality, no triples, finite self-pairs, actual involution and finite
double images; collar injectivity; full collar and closed outer annulus
avoidance; and finite preparedCap-source hits on the WHOLE closed unit disk.

## Real proof path

1. `actualIncomingGenericCapTarget_holds` produces the original marked incoming
   generic cap with its existing protected collar.
2. `exists_transition_annulus_avoiding_opposing` is applied afresh to g restricted
   to compact OriginalExpandedDisk and its original single-torus incidence.
   Its open positive half-plane is separated from the retained negative cap
   angle. Shrinking epsilon preserves the existing cap and its exact collar.
3. The finite compact smooth-image family is internally the singleton e()=g,
   K()=OriginalExpandedDisk. Its cover is proved directly by the subtype witness;
   it is not an assumption and no old C3 image cover is used.
4. `collaredFiniteHitsTarget_holds` prepares that SAME new cap against g and
   supplies finite whole-disk hits, a smaller preserved collar and outer-annulus
   avoidance. Existing self-pair finiteness completes the old cap output fields.
5. The all-owned gate explicitly rejects dependence on the two old cap/avoidance
   theorem producers for truncC3Map. They are not transferred to this new g.

The given rank/interior properties of g are retained as contextual hypotheses;
this generic cap preparation itself only needs g's global smoothness and exact
incidence. In particular no extra self-transversality of g was introduced.

## Compilation diagnosis and reproducibility

The initial basename `ImmersedCapTarget` collided with Claude's existing module
in native_torus_generator_immersed_cap. It was an indirect dependency of the
new target, so importing the newly emitted same-name object caused an import
cycle and bounded RSS exits. This was an author naming error, not a mathematical
obstruction. The final unique prefix is `ImmersedOpposingCap*`. The old conflicting
object was locally quarantined, not overwritten upstream; all failed attempts
and source snapshots remain. `environment/MODULE_COLLISION.json` records the
exact conflict and original artifact hash. No compiler budget was raised.

The final target source bytes were compared with the frozen target. Final
source-bound receipts and exact owned/std3/safety/supplier checks are recorded in
VALIDATION.json. No unchanged dependency or whole library was rebuilt.
This is author verification, not an independent mathematical review.

## Honest remaining obligations and checkpoint stop

Root's actual whole-original-disk immersion can now supply g and the preserved
incidence (the angle equality above converts its literal negative crossing
angle). This file does not itself instantiate that root producer. Existing old
SAME-sphere ledgers for truncC3Map remain separate: the new g requires its own
cap/sphere/ledger assembly. Finite cap-source hits do not by themselves identify
all opposing branches or provide geometric cancellation. Distinct source cap
points can still have the same image. Whitney disks, prescribed framing, DET,
Casson standardness, handle cancellation and the original Freedman theorem are
not concluded. No attaching-collar preservation for the changed opposing disk
is asserted.

The user's latest instruction is to finish this last frozen task, checkpoint
and stop. After the proof/handoff commits this author starts no successor and
launches no further worker. Future work requires a fresh explicit resumption.
