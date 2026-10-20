# CL-ACTUAL-BOUNDARY-PSI — construct the actual boundary identification

Owner: external Claude, existing worktree `/Users/zeng/Lean4D-worktrees/claude`,
branch `agent/claude`. This is a substantive proof task, not review.
Continue immediately from proof `c55108cc5` and handoff `461738c6f`
(`coord/handoffs/CLAUDE-FILLED-CUT-BALL-BOUNDARY-20261020.md`). Receipt 45:
actual official435 compilation, zero warnings, 94 owned declarations with
standard axioms only. Do not repeat the boundary classification or its audit.

New exclusive mathematical source:
`research/git_claude/shrinking/ActualBoundaryPsi.lean` (absent at dispatch).
Import `ActualFilledCutBallBoundary`; use your current
`actual-signed-coface-build/` environment, compiler and owned object bank.
Evidence/ACK/formal handoff may be added in the existing corresponding
build/coord directories. Do not edit frozen earlier mathematical sources
without a concrete small API need and an explicit recorded delta.

## Exact actual source and corrected fixed target

The source is **the fixed original**
`Poincare4D.ActualFilledCutBallBoundary.actualBoundary s`, namely the
preimage of `{‖u‖=2 ∨ ‖v‖=tubeRadius}` under the existing actual
`SingleKinkCancellation.cancellation` on the actual `RestrictedFilled`.
It is not a new boundary or a replacement handle. Keep original radius,
`filledToSingle`, `outerIn`, `childPoint`, original closed coface parameters,
and whole fixed parent attaching torus.

The target coface is the **corrected zero-framed** function already defined
in `ActualSignedCoface.lean`:

```lean
fun a => cofaceParam 1
  (signedTubeParam₀ (xor s true)
    (parameterGauge reverseLongitude reverseNormal a))
```

This packet explicitly authorizes that corrected target. The old historical
`SignedFramedWhiteheadCheckpoint` / `signedTubeParam` contract stays intact
as history; do not silently replace its definition or claim it was proved.
`signedTubeParam₀` already contains the source twist
`(a.1.toCircle : ℂ)^2 * (a.2 : ℂ)` before `tubeChart`. Do not twist again,
use the raw wrong-framing target, allow an arbitrary torus reparameterization,
or hide an additional longitude-dependent gauge.

The actual longitude/normal reversal bits must be **computed by the actual
construction**, documented for each sign and returned by the theorem.
They are not a framing certificate supplied by a caller, unexplained
`Classical.choose`, or an assumption that the final target matches. A concrete
Bool definition/table and proved resulting equations are preferable. Author
implementation and choice of direct/inverse construction remain independent.

The `xor s true` convention is the precise target being attempted here,
following your derived sign calculation. That calculation was marked
“needs confirmation by the explicit construction”; this packet does not
promote it into a proved premise. If an explicit original seam calculation
contradicts this convention, preserve that exact calculation and report the
obstruction before changing the statement.

## Exact main Lean type

In a new namespace (for example `Poincare4D.ActualBoundaryPsi`), with the
following already-existing namespaces opened:

```lean
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

theorem exists_actual_boundary_psi :
    ∀ s : Bool, ∃ (reverseLongitude reverseNormal : Bool)
      (ψ : actualBoundary s ≃ₜ BoundarySphere 1),
      (∀ a : FiniteKinkPorts.OuterTorus 1,
        ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      (∀ a : Parameters,
        (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
          cofaceParam 1
            (signedTubeParam₀ (xor s true)
              (parameterGauge reverseLongitude reverseNormal a)))
```

The subtype inhabitants in those two equations are exactly the original
`FiniteSingleCancellation.filledToSingle (sgn s)
 (ArbitraryFinite.outerIn (sgn s) a)` and
`FiniteSingleCancellation.filledToSingle (sgn s)
 (childPoint (sgn s) 0 (cofaceParam 0 a))` respectively. The named membership
lemmas in receipt 45 prove their membership; no new hP/hC/ψ input is allowed.
Source-level exact consumer then is:

```lean
theorem corrected_signed_framed_checkpoint :
    CorrectedSignedFramedCheckpoint true
```

Use `framedFaceStatement_of_filledBoundary` to derive this only **after** the
actual ψ and both whole-parameter equations have been proved. Repackaging
that existing implication with ψ as an input is not this task's completion.

## Nonempty actual data and already-completed geometry

No new gate project is required. Both signs already have actual residents:
`cell_corner_mem`, `lowerPoint_foot_end_mem`, and
`filledToSingle_outerIn_mem`/`filledToSingle_coface_mem`; the complementary
`cell_center_not_mem` and `lowerPoint_center_not_mem` exclude a vacuous
boundary predicate. Receipt 45's `filledBoundary_eq_union` covers **every**
actual boundary point by the explicit lower piece and the entire child
coface (including seam and corner). The exact lower-piece criterion is
`lower_mem_actualBoundary_iff`; the child criterion is
`cell_mem_actualBoundary_iff`.

Reuse, without reproving:

* roof/outer torus: `ActualCofaceCutBall.ballFold_actualCorrected` and the
  complete roof source from receipt 41;
* both full feet and fold: `ActualCofaceCutBall.ballCocore_eq`, `feet_fold`,
  `ballFold_feet_explicit`, receipt 42;
* the entire actual generator tube: `ActualCutGeneratorBallTube.ballTube_explicit`,
  `ballFold_explicitTubePoint`, `isClosedEmbedding_explicitTubePoint`,
  both endpoints and original phase `3/4+t`, receipt 43 / proof `c0b93cde3`;
* fixed boundary / finitePair link / full explicit cover, final
  `ActualFilledCutBallBoundary.lean`, proof `c55108cc5`;
* `signedTubeParam₀`, `parameterGauge`, `FramedFaceStatement` and its existing
  exact boundary consumer, `ActualSignedCoface.lean`.

## Bounded checkpoint sequence

**CP1 — actual explicit map on genuine pieces.** Define continuous map(s)
with explicit coordinate formulas on the original lower boundary pieces and
the whole child coface, or construct an explicit inverse
`BoundarySphere 1 → actualBoundary s`. Prove the whole parent-outer and
whole coface parameter formulas on their actual pieces, with computed gauge
bits. A complete nontrivial piece plus its true seam/endpoint equations is a
valid compiled checkpoint. Do not report another boundary reclassification,
local-sign wrapper or target-Prop definition as geometric progress.

**CP2 — actual gluing and bijection.** Prove agreement at both folded feet,
the attaching seam and the complete coface corner; glue on the actual cover
from `filledBoundary_eq_union`. Prove continuity and both inverse laws or a
true global bijection. If using an explicit inverse, compact-to-T2 can
produce its homeomorphism after the actual bijection is proved. Do not
identify two quotient representatives without the existing fold/gluing law.
The homeomorphism must preserve the **entire** fixed parent torus pointwise
in the stated parameter equation, not merely its core or its set.

**CP3 — real framed consumer.** Produce `exists_actual_boundary_psi` and
`corrected_signed_framed_checkpoint` by the existing bridge. Preserve all
source/target closed parameters and the computed orientation table. Do not
derive a global linking/intersection theorem from local determinant signs;
if such a separate input is genuinely required, isolate its exact original
source and output, and attack a bounded actual geometric part rather than
assuming it or returning to unrelated local-sign calculations.

After each substantive author-compiled checkpoint, commit your scoped work
and exact-SHA handoff, then continue the already authorized next checkpoint;
there is no ordinary review/acceptance wait. If a checkpoint is too large,
freeze the actual proved piece and state the first missing seam or inverse
equation. No claim that the final ψ is automatic from the boundary being S³:
the whole relative framed link identification is precisely the hard part.

## Small reading, validation and retained boundaries

Read only your handoff, the two actual source files and the exact dependency
APIs just named; expand an import only for a concrete compiler/geometry need.
No whole-project census, prototype redesign, overlapping worker, account /
model / payment / limit changes, or public push. Keep existing authorized
model/settings and project-local Lean/Bash/Git permissions. Preserve all WIP.

Use `actual-signed-coface-build/compile.sh` with official Lean4.35 and own
objects. Run the all-owned standard-three-axiom audit on the new actual
module and terminal `#print axioms`; preserve exact source hashes and failed
attempts, then proof commit + SHA-linked handoff. No sorry/admit/sorryAx/new
math axiom, desired ψ/framed-face input, silent gauge change or weakened
closed-face target.

Source anchor: Freedman 1982 printed pp.393–395 (Thm5.1 signed tree and
preferred zero-framing; footnote 8 and `Xₙ=∂Wₙ∩∂H`), plus the existing actual
cut-ball/marked-pair geometry. This one-child actual framed comparison still
does not prove simultaneous multi-child/depth coherence, Thm5.1 geometric
control, full Casson standardness, design/α-ABH, Whitney/DET, proper product
or original Poincaré. No completion-percentage update is part of this packet.
