# ACK — CL-ACTUAL-CLOSED-READOUT-TRANSITIONS

Contract: integration `b5f0bd04d`, `coord/lead/tasks/CL-ACTUAL-CLOSED-READOUT-TRANSITIONS/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_closed_readout_transitions/`.

Task: any two actual `PhysicalReadout`s of the SAME original finite quotient point are related by one of finitely
many global affine changes. `PhysicalReadout` is root's frozen `RegularBoundaryTarget`, freeze `b121dbdd4`.

- The index is `Option (Label n × Bool)`: `none` ↦ id, `some ((k,b),false)` ↦ my `portTransition sign k b`,
  `some ((k,b),true)` ↦ my `portTransitionInv sign k b`. Here the Bool is the DIRECTION, not the port side.
- (1) Every change is C∞, injective, with injective derivative everywhere. The family is closed under inverse via an
  explicit index involution.
- (2) For EVERY n/sign/x/v/w, two readouts of `x` give an index `i` with `w = change i v`. Closed points and the
  port normal rim are included.
- (3) For continuous `f`, `g` on an arbitrary topological `S` with readouts of `x s`, the equality sets are closed
  and cover `univ`.

Reuse: my closed-port proof `5c0cb5b04` (`equality_clause`, affine lemmas), consumed and not re-proved; the canonical
`isClosedEmbedding_localsInclusion`/`outsideInclusion`.
Root owns the analytic chart-overlap assembly; this scope owns only the closed geometric relation and refinement.

Order: ACK; read root's target; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3 gate
with `@exactRaw`; pins; proof commit; report; handoff.
No new agents or models, no push, no full rebuild.
