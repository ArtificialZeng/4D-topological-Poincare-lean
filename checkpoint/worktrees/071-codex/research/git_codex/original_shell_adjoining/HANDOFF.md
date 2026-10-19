# CX-ORIGINAL-SHELL-ADJOINING

Status: AUTHOR_COMPILED; bounded assembly semantic review requested separately.

Proof commit: `0de6d621227fc8bc697c92de7fc81f5258e840e8`.
Producer commit: `07a365bd1e3a5ddf808de92e6f05e6fc1f701d2e`.

## Actual consumer

`LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining`
in `OriginalShellAdjoining.lean` adjoins the closed shell of one actual
charted derived top cell to a closed original manifold carrier A.
It consumes original fOld, original formal phi over K containing A and the
whole charted cell, the entire original interval hOld, its two germ endpoint
equations, the genuine manifold-complex/top-face hypotheses, and the exact
geometric A/whole-cell intersection. It calls the proved whole-cell-input
shell theorem internally. It does not assume a desired shell comparison,
output germ, isotopy or representative equality on an unproved overlap.

The output retains the actual round chart, original radius, entire original
outer trace, doubled-hole interior containment, closed image shell and exact
intersection. The final IntervalRepresentativeComparison preserves original
fOld and all of hOld on actual common open neighborhoods.

## Verification

Official Lean 4.35.0 compiled the three mathematical modules and Audit with
zero errors and zero warnings. All four public declarations and two private
chart-restriction helpers use only propext, Classical.choice, Quot.sound.
`verification.json` binds current source SHA-256 to exact successful scoped
receipts and raw output; unsuccessful development receipts remain preserved.
No old dependency rebuild or full-library audit was performed.

Environment inherits the actual DS consumer bank. The historical module-name
collision is avoided by importing ActualShellComparison without the legacy
ActualTopcellShell/Contract. The original DS proof sources remain unchanged.

## Attribution and remaining work

DeepSeek DS025 supplied actual shell geometry, DS026 its full ambient isotopy,
and DS027 the actual formal source action. Codex packet assembly restores the
strict whole-cell formal-input shell contract. This commit adds the actual
original-manifold transport and closed-overlap adjoining consumer.

Remaining next consumer: finite induction over remaining top faces, collecting
the actual chosen round charts and adjoining their actual closed shells,
then consuming DS056 same-hole normalization and DS057 exact perforated
coverage. Distinct top-cell separation must use its actual library theorem,
not an assumption about ordinary simplices. No complete finite punctured
extension, locally finite exhaustion, S2, DET or final Poincare theorem is
claimed by this commit.
