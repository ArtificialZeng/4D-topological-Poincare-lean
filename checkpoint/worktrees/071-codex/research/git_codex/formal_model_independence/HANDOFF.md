# CX-FORMAL-MODEL-INDEPENDENCE handoff

Proof commit: `4a912d045f19f8a74340c2bc4cd65eaec6971d0f`. Author: Codex / actual_boundary_rlp.
Status: AUTHOR_VERIFIED, available for downstream development; not independently
accepted as a global theorem milestone. No public push.

## Proven

1. `LashofFormalModelIndependence.modelIso (E := E) (E' := E') (M := M) (Q := Q) X`:
   actual iso of the original formal simplicial sets with two valid model
   structures, same physical source/target topologies and same spatial carrier.
2. `restriction_square`: exact restriction commutation.
3. `changeGerm_reparam`: every original continuous parameter action commutes.
4. `differential_square`: actual differential(E) followed by modelIso.hom equals
   actual differential(E'). Two independently produced differential sources
   are intersected; they are never asserted equal.
5. Physical representative domain, base, source and values are copied unchanged;
   two-sided quotient inverse and identity physical-total homeomorphism are proved.

Imports: `FormalModelIndependence`, or `ModelDifferential` for all results.
Object prefix: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_model_independence/objects`.
The exact typed contract compiled before implementation and has arbitrary model,
source and target universes (as allowed by the original SSet definitions).

## Actual verification

Official Lean 4.35.0: Contract-001, FormalModelIndependence-001,
ModelDifferential-002. All exit 0; zero warnings. The 21 actual API/proof
queries use only propext, Classical.choice, Quot.sound. Exact source hashes,
commands and chosen acceptance logs: `author-verification.json`.
Failed ModelDifferential-001 is retained but excluded from acceptance; its
identity-inclusion transparency error was repaired using explicit original
domain typing. No inherited module was rebuilt or edited.

## Consumer and remaining work

Root owns actual chart-image relative comparisons on the original M. Packet
owns target homeomorphism transport; DeepSeek owns its independent regular
side. Root can combine these with this model iso and the existing source-chart
iso, maintaining the literal prescribed attaching homotopy. Construction of
specific compatible model chart instances remains separate. This result does
not close global B, smoothing, Casson/DET or Freedman Poincare.
