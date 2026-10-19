# Actual regular stages → original open immersion → puncture smoothing

Task: CX-REGULAR-FAMILY-OPEN-IMMERSION-ENDGAME. Author: Codex.

The first theorem proves that each fixed-parameter evaluation of an actual
RegularFamily is a local homeomorphism. It uses the existing parameter base
change to PUnit and actual product homeomorphisms; no slice-regularity premise
is added.

The remaining three terminals use the actual whole-old stage globalization
0567ce5c. They derive compactness, second countability, a compatible metric and
puncture contractibility from the original homotopy-sphere input. They construct
a local homeomorphism P→Euclidean4, produce the exact pre-existing
PunctureSmoothing.ActualPunctureOpenImmersionInput p, and then call the original
exists_actual_puncture_smoothing_of_open_immersion theorem. The original topology
on M and P remains unchanged; the new smooth atlas is an output.

The original input definition only requires existence of some local
homeomorphism. It does not ask the result to equal its arbitrary continuous
formal base map. Reusing the actual constructed local map under those formal
quantifiers therefore satisfies the original definition literally.

## Terminals

Namespace LashofRegularFamilyOpenImmersionEndgame:

- isLocalHomeomorph_eval_slice
- exists_actual_puncture_localHomeomorph_of_whole_old_stages
- actual_puncture_open_immersion_input_of_whole_old_stages
- exists_actual_puncture_smoothing_of_whole_old_stages

Import ActualPunctureStageSmoothing. All original-stage terminals retain the
same original c/K/D/J/select/f/H data, stagewise perforated exhaustion cover,
whole-old representative agreement, and global original double-hole separation
and local finiteness. Their universe scope is the inherited Type-valued stage
consumer; the generic slice theorem is universe-polymorphic.

## Formal seed and remaining construction

9849c4ab already provides the actual global formal seed on the original
puncture. It was read and its exact atlas/domain verified for compatibility.
It belongs at the entrance of the still-separate actual recursive stage
constructor. This module does NOT claim that a formal seed alone produces
stages, and does not substitute a desired regular map/immersion/trivialization
for that missing construction. No duplicate stage-data structure was invented.

Thus this is a proved conditional final consumer, not completed smoothing/S2.
The true remaining input is the actual infinite stage and global original-hole
construction with the precisely enumerated hypotheses. Formal homotopy
globalization, DET and the final Poincare theorem are not asserted.

## Source and verification

The local-homeomorphism atlas step is the already formalized Lashof Lemma 1
consumer, as documented in LocalHomeomorphSmoothing. Original open-immersion
and formal-seed sources are the existing canonical OpenImmersionConsumer and
FormalImmersionSeed modules. No deep literature implication was added here.

Official Lean 4.35.0; three new mathematical modules plus Audit, zero warnings.
Four terminal queries depend only on propext, Classical.choice and Quot.sound.
See verification.json for exact source hashes and matched receipts. The failed
initial slice build was a PUnit universe metavariable, resolved by PUnit.{1};
its evidence is retained. Only own modules were compiled.

Reproduce using the inherited environment (including the prior read-only
namespace compatibility overlay) and, in order:

```
python3 compile.py RegularFamilySlices.lean RegularFamilySlices
python3 compile.py ActualPunctureStageOpenImmersion.lean ActualPunctureStageOpenImmersion
python3 compile.py ActualPunctureStageSmoothing.lean ActualPunctureStageSmoothing
python3 compile.py Audit.lean Audit
```
