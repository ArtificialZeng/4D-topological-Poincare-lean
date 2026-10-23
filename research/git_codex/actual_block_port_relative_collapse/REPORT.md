# Actual original block: single-port relative collapse

Task: CX-ACTUAL-BLOCK-PORT-RELATIVE-COLLAPSE. Author: Codex.
Scope: `research/git_codex/actual_block_port_relative_collapse/`.

## Exact result

`Poincare4D.ActualBlockPortRelativeCollapse.actualBlockPortRelativeCollapseTarget_holds`
has only the finite kink count `n`, original sign assignment `sign`, and one port
`k : Fin n` as its inputs. It constructs both the actual attaching-core NDR datum
and a jointly continuous motion on the SAME `FiniteKinkPlumbing.Space sign`.
There is no final NDR, homeomorphism, collapse, or spine-success premise.

The fixed set `portSpine sign k` is defined from existing original objects:
the image of `FiniteKinkCore.coreDisk sign`, union all original `blockRay sign`
points over the center circle of `originalPositiveTube sign k`. The motion starts
at the identity, fixes this whole set at every time, and ends inside that set.
It retains the exact formula on EVERY original positive-boundary ray. On the
whole original closed tube, the expanded formula uses the actual radial NDR
motion with `motionTime` and `cylinderHeight`; no alternate parameterization is
chosen. The constructed datum also retains its exact distance and compact
support avoiding the entire original negative collar.

## Construction and consumed suppliers

1. `BlockPortCollapseCore.exists_port_motion` applies
   `RelativeMappingCylinderCollapse.relativeMappingCylinderTarget_holds` to the
   actual `blockProjection sign`. It conjugates the resulting continuous map by
   `(blockPresentation sign).realization`. The helper's explicit NDR input is an
   intermediate lemma, not a final original assumption.
2. The original core and product formulas are literal `realization_core` and
   `realization_ray`. The core-fixed and all-center-ray-fixed clauses therefore
   concern the original quotient points, including the cylinder bottom seam.
3. `BlockPortCollapseMain` obtains the NDR datum from
   `ActualAttachingCoreNDR.actualAttachingCoreNDRTarget_holds`, retaining that same
   witness and all its source-tube formulas and support. It then calls the helper.
4. `BlockPortCollapseRaw` spells out the entire frozen target. The separate
   consumer applies the actual producer. The audit checks definitional identity
   between the expanded consumer, producer, and frozen target, in addition to
   transitive standard-axiom closure and owned safety checks.

Actual supplier modules are consumed from their compiled objects. No supplier
was rebuilt or edited. Source/receipt pins are recorded in `VERIFICATION.json`.
The actual block presentation is proof `dbd9f7237b4abe6dd075ef2f7838fe348f081f9b`.
The attaching-core NDR is now sealed at `9c0060d970fede1257de0b19be44a95cf622b672`
(handoff `29bfadac53ba3e3846657505c1f0b483a9840689`). Its Main bytes are unchanged
from the author-compiled supplier used above. The root generic collapse is now sealed at
`b3347a6179dd825000acef8b9520c5e35e14d189` (handoff
`f16af94b62a82932696628290ce5f682a830cc0b`); its compiled supplier bytes are unchanged.

## Scope and remaining obligations

This is one port's relative strong deformation retract on one original block.
It is not asserted to fix the whole negative attaching face. Avoidance of the
negative collar by the NDR support does not itself establish multi-block
full-seam compatibility of the conjugated motion. Multi-port and finite-stage
compatible motions, connecting-cylinder geometry, and the reembedding/control
requirements of Freedman 4.4 / 4.5 / 5.1 remain separate obligations.
No infinite Casson standardness, embedded Whitney disk, DET, actual handle
cancellation, or complete four-dimensional topological Poincare proof is claimed.

This is author verification. I previously authored a local plumbing supplier and
the compact fixed-parameter continuity lemma used in the generic collapse; this
report is not an independent audit of those dependencies or of the whole project.

## Actual validation

Official Lean 4.35.0: Target001, Core001, Main001, Raw001, Consumer001,
and Audit002 all exited 0 with zero warnings. ALL 8 owned declarations;
PRIVATE 0; GENERATED 0. The allowed transitive axiom set is exactly restricted
to `propext`, `Classical.choice`, and `Quot.sound`. Owned axioms, unsafe/partial
code and `implementedBy` declarations are rejected. Literal expanded-consumer,
producer and frozen-target definitional identity passed.

Audit001's preserved failure was a bookkeeping requirement that the audit's
command-only module contain a mathematical declaration. The corrected Audit002
allows its own declaration count to be zero; all eight owned mathematical
declarations remain individually checked. No mathematical source was changed
for that correction.

Reproduce this packet in supplier order with
`python3 environment/build.py MODULE` for the six modules above. Then run
`python3 environment/verify.py` to check the exact receipts, current owned source
bytes, frozen statements, compiled object bytes, logs, and the three direct
supplier source/receipt pins. This receipt check performs no Lean rebuild.
