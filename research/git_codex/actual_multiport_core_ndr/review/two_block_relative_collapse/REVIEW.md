# Bounded semantic review: actual original two-block relative collapse

Status: **PASS_WITH_SCOPE** — bounded source semantics and final receipt checks.
Reviewed proof: `fa6522460bbba306944757b27105d076ea3f328d`.
Author handoff: `4c8491b39f006f25ccd12992fc37adbbec0e0f0e`.
All recorded source and final-receipt bytes match the sealed proof tree.
This is not acceptance of the entire project.

Reviewer: Codex / relative_three_stage_next. I authored upstream block mapping-
cylinder / connecting-spine / single-port NDR suppliers and the new multiport NDR.
I did not author the reviewed root two-phase assembly or its child-negative-face
producer. This is a separate-author assembly review with upstream participation,
not a fully independent audit of the whole transitive mathematics.

## Exact object and target

`TwoBlockCollapseTarget.lean:15–29` uses `AdjunctionSpace` of the actual child
`FiniteCorrectedOuterMark.correctedMark` and the actual parent
`explicitAttachMap sign (fun _ => m) k`. The seam is **all** of
`FiniteKinkPorts.OuterTorus m` (literal sphere × closed normal disk), not just its
center circle, torus boundary or a smaller open tube. The corrected child marking
retains its complete normal twist. The parent map is the already proved literal
old tube composed with the full torus-coordinate homeomorphism.

`pairSpine` is the parent `portSpine` image union the actual child's `coreDisk`
image inside this same two-block adjunction. The target asks a genuine
`StrongDeformationRetract` of this subset; the underlying library definition has
continuous retraction and HomotopyRel from identity to its inclusion-composite.
Final input is only n, m, sign, childSign and a real parent port k. There is no
input NDR, given retract, seam compatibility, replacement block or homeomorphism.
A parent with n=0 has no k; n=1 and arbitrary child m are genuine instances.

## Interface checks

| Interface | Source check | Result |
|---|---|---|
| Actual whole seam | Target15–17; ExplicitCorrectedAttachment19–31; FiniteCorrectedOuterMark61–65 | Same full original two-block quotient, preserved parameters |
| First phase quotient descent | First25–35 | Child retract fixes every i(a), then original adjunction coherence proves relation compatibility for every original seam point |
| Joint continuity | First46–57 | Uses the actual quotient map's product-lift theorem and continuous representative maps; no global inverse or arbitrary quotient-continuity shortcut |
| First image and fixed set | First70–94 | Endpoint lies in child core union entire parent; that entire intermediate subset is fixed |
| Closed cover for second phase | Second32–45,60–65 | Compact A, Hausdorff blocks and both actual embeddings give closed embeddings; closed child core and whole parent image form the actual intermediate cover |
| Second phase overlap | Second50–59 | Exact adjunction cross-equality yields an original a with i(a) in child core; actual hattach places f(a) in parent fixed spine |
| Final fixed set / endpoint | Second75–93 | Fixed child core and parent spine; every endpoint is in their union |
| Concatenation | Assembly24–52 | H1 and H2 have the exact common middle map; both are HomotopyRel to finalCore, so trans is an SDR, not just an unbased homotopy equivalence |
| Original suppliers | Main19–35 | Actual child negative-face retract, actual parent-port retract, actual correctedMark-core attachment criterion are called internally |
| Same final subset | Main36–38 | Only commutes the two terms of the same union; does not substitute a convenient spine or standard space |

The first phase is relative to the **entire** child negative face. The second
phase is defined only on the actual first-phase image; requiring compatibility
there just on the intersection of child core with the whole parent is sufficient.
It is not pretending that an independently chosen parent collapse agrees with
an independently chosen child collapse on the whole old seam at all times.
The original seam points outside child core remain represented by the parent
component after phase one and move by the parent's actual motion in phase two.

`OriginalParentCoreAttachment.lean:17–38` discharges the key geometric premise:
original correctedMark lies in actual child core iff its normal parameter is zero;
the same original torus coordinates then place its parent image at time one of
the exact same parent port ray. It does not assume the desired overlap condition.
The child target/main likewise produces edge NDR internally and fixes the entire
actual negative face (all z,w), not merely its edge.

## Validation observed and limits

Read-only: no Lean compilation or supplier rebuild, no mathematical source edit.
The six scoped latest receipts observed were Target001, First001, Second004,
Assembly001, OriginalParentPortRetract002, Main002; all exit0/zero warnings and
current-source hashes matched. Main002 printed only the standard three axioms.
The later complete author gate is now checked: 9 final modules, each current
source/snapshot/log/object binding matches, exit0/zero warnings. ALL31/private0/
generated4. The audit enforces literal consumer = frozen target and checks all
owned declarations plus transitive standard axioms. The recorded source and receipt
bytes were checked against the sealed proof tree above; no rebuild was performed.

One administrative issue was reported to root: environment.json had copied
scope/task metadata naming the previous single-port package. Its executable
builder/receipt paths were the actual two-block package. Root corrected the
current metadata and preserved previous environment snapshots. I checked that
resolution; this is not a mathematical defect or reason to recompile untouched
suppliers.

`TwoBlockCollapseConsumer.lean:21–37` correctly records the SAME quotient
point under the homotopy for every original `(z,w)`. Its proof is congruence of
the original quotient relation. It is not a separate proof that every seam point
is stationary, nor an ambient lifted isotopy. The substantive seam descent is
First25–35 and the substantive second overlap proof is Second50–59. The
one-kink resident at Consumer40–42 is nonvacuous.

## What this does not prove

No claim of whole Stage SDR, compatibility of arbitrary many simultaneous
children, a full relative boundary collar/manifold identification, complement π₁
control, Freedman 4.4/4.5/5.1, infinite Casson standardness or controlled shrinking,
framed embedded Whitney disks/DET, actual handle cancellation, same-W product or
original Poincaré. The target itself is an actual two-block adjunction; transport
into a selected Stage and all required boundary/control properties remain separate
consumers unless explicitly proved elsewhere.
