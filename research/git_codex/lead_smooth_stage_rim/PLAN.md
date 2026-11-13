# LEAD-CX-SMOOTH-RIM: precise contracts

Authority: Claude. This scope supplies only S3–S5 and their rounding consumer.
No frozen sources or environment files were changed. Original Poincare theorem incomplete.

Final status: S3–S5 and the exact frozen `singleSeamRoundingTarget` are proved.
All final official receipts exit 0; `SSRimAudit-002` passes the throwing closure
and stored-type gates. See REPORT.md and HANDOFF.md.

## S3: chart contract (proved)

Let `C : SeamCollar B s`, `r = (tau, theta) : Real × Real` and define
`rimSrc C tau theta = seamModel s.delta C.epsilon ∩ phaseWindow tau ∩
 {q | s.delta - C.epsilon < norm q.2 ∧
       q.2 * (Circle.exp (-theta) : Complex) ∈ Complex.slitPlane}`.
(The Lean spelling of epsilon is `C.ε`.)
Set `rho = norm q.2 - s.delta`, `sigma = q.1.im`,
`u = -(rho + I*sigma) * exp(-I*pi/4)`, `w = SSLeafPow.pow23 u`.
The constructed `rimChart C tau theta : OpenPartialHomeomorph (Stage T m) H4`
has source `C.Γ '' rimSrc C tau theta` and value
`![w.re, q.1.re, w.im, argNear theta q.2]` at `C.Γ q`.
Its target is the subset of H4 where, on writing
`u = SSLeafPow.pow32 (h.val 0 + I*h.val 2)` and
`v = -u * exp(I*pi/4)`, one has
`|v.im| < C.ε`, `-C.ε < v.re`, `v.re < C.ε`,
`|h.val 1 - tau| < 1/4`, and `|h.val 3 - theta| < pi`.
Inverse: `C.Γ (h.val 1 + I*v.im,
 (s.delta + v.re) * exp(I*h.val 3))`.
Prove target openness, both inverses, and continuity including the rim.

## S4: compatibility contracts (proved)

`Compat (rimChart C tau theta) (rimChart C tau2 theta2)`.
`Compat (SSLeafCrossing.crossingPatch C tau).half (rimChart C tau2 theta)`.
Integer phase and angle shifts must be locally constant on overlaps.

## S5: base contracts (proved)

For `chart = SSLeafFields.seamCharts C (fun r => rimChart C r.1 r.2)`, prove
`Compat (chart i) (C.parentChart tau)`,
`Compat (chart i) (C.childChart tau theta)`, and
`Compat (chart i) (canonChart T m (s.d+1) s.hd s.w none)`.
The last contract includes the positive-depth axis and needs a local smooth inverse
of `childCoord`; a punctured polar inverse alone does not cover the axis.

## Rounding

Discharge exactly the eleven chart arguments of
`SSLeafFields.roundedSeam_of_charts`, then prove the frozen
`singleSeamRoundingTarget` only if all arguments have been proved.
Independent safe/std3 and explicit unknown-constant-throwing closure audit follows.

## Verification accounting

Probe first; at most 15 failed probes and 3 failed official builds per module.
Only `python3 environment/build.py MODULE` produces official receipts.
