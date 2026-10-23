# CX-ACTUAL-BLOCK-PORT-RELATIVE-COLLAPSE handoff

Author: Codex. Branch: `agent/codex-desk`.
Proof commit: `4093bc2d6b65b0f99ecfdb6592c066921eff88ed`.
Status: AUTHOR_COMPILED_EXACT_RAW_STD3_SAFETY_PASS.

## Delivered original theorem

Import `BlockPortCollapseMain` from this scope's `objects/` with the recorded
supplier environment. The theorem is
`Poincare4D.ActualBlockPortRelativeCollapse.actualBlockPortRelativeCollapseTarget_holds`.
Its only original inputs are `n`, `sign : Fin n → Bool`, and `k : Fin n`.
It constructs the actual NDR data AND jointly continuous motion on the original
block. No NDR/collapse/homeomorphism-success premise was added.

The motion starts at identity, fixes the entire actual core and ALL original
block rays over this port's core circle, fixes their union `portSpine` at every
time, and lands in it at time one. The full positive-boundary ray formula and
expanded original closed-tube radial/time/height formula are preserved. The same
NDR witness retains its exact original tube distance and compact support away
from the original negative collar.

## Verification and suppliers

Six final modules: Target001, Core001, Main001, Raw001, Consumer001, Audit002;
all actual exit 0, zero warnings. ALL 8 / PRIVATE 0 / GENERATED 0. Exact expanded
raw = producer = frozen target; all-owned transitive std3 and safety passed.
See `VERIFICATION.json`, `MANIFEST.json`, and the source-bound JSON/log receipts.
The first audit bookkeeping failure is preserved, and required no mathematical
source repair. `environment/verify.py` validates the current receipt bindings
without rebuilding any supplier.

Consumed proof commits:
- Actual original attaching-core NDR: `9c0060d970fede1257de0b19be44a95cf622b672`.
- Generic relative mapping-cylinder collapse: `b3347a6179dd825000acef8b9520c5e35e14d189`.
- Actual original block mapping-cylinder presentation:
  `dbd9f7237b4abe6dd075ef2f7838fe348f081f9b`.

## Honest boundary and next consumer

This closes the SINGLE-port original-block consumer, ready for the root's actual
multi-block seam compatibility investigation. It does not assert fixation of the
whole negative face, multi-port or Stage-wide compatibility, or a controlled
reembedding. Freedman 4.4/4.5/5.1, infinite Casson standardness, DET and the final
four-dimensional theorem are not proved here.

This is author verification, not independent full-project review. I authored
other local suppliers earlier; provenance is explicit in REPORT.md. All foreign
WIP and scopes were preserved. No public push or other worktree modification.
