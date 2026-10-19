# Actual perforated compact extension

Task CX-ACTUAL-PERFORATED-COMPACT-EXTENSION. Exclusive Codex scope.
This is finite end-to-end assembly, not a new local geometry producer.

## Original input

The source manifold M keeps its original topology and E4 chart structure.
The input is its actual partial chart chi; closed original D; original formal
coverage K; compact buffer B inside the actual chart source; compact C inside
open U inside B; D and chi(B) inside K; and the original fOld, phi, hOld with
their actual zero/one endpoint germ equations. hOld uses the whole original
unit interval. No comparison, shell, selected triangulation or covering
certificate is an input to the final theorem.

## Actual constructed data

`BufferedShellData` is OUTPUT data: the actual selected R/S/L, finite order,
low-index cut, chosen top charts and their exact unit-cell/outer-trace
identifications. Its carrier is exactly the original A_m union ALL actual
closed shells at radius 1/4. Its closedness and containment in K are proved.
The chosen c_s are never replaced when constructing the next structure.

`OriginalHoleFamily` is OUTPUT data for precisely
`d_s(x) = chi(c_s((1/4) • x))`. It records the radius-two source, the exact same
unit/quarter and double/half closed balls, doubled-hole interior containment,
compactness, pairwise separation and local finiteness of the finite family.

`ExactPerforatedGeometry` records the actual shell-carrier equality with the
full selected carrier minus the original OPEN holes, original D containment,
closed-hole disjointness, and coverage of chi(C) minus the SAME CLOSED holes.
The distinction keeps the inner boundary in the shell and matches the later
push-off consumer. The extended carrier is closed; it is not asserted compact
when the original D is noncompact.

The final theorem returns those produced data and actual regular/formal
representatives preserving fOld and all of hOld on actual common spatial
and physical section neighborhoods. It does not silently substitute A_m for
D. WholeOldRepresentativeAgreement is converted back to original restriction
germ equations to compose the two real finite stages, then recovered as
actual uniform representative agreement.

## Provenance and outstanding work

* `03fae6f5`: actual original-D buffered selection and low-index extension.
* `e969d6ed`: all selected actual closed shells with preserved whole path.
* `0de6d621` / `07a365bd`: original manifold adjoining / actual local shell.
* DeepSeek DS025–027: reused shell geometry, full ambient isotopy and actual
  formal source action. These are not counted as new Codex local geometry.
* DeepSeek DS053–055: original trace, low cut and buffered selection.
* DeepSeek DS056 `28c35827`: SAME original normalized hole family.
* DeepSeek DS057 `8cdc30b3` / `916a50f1`: original low-prefix trace and
  closed-hole exclusion. Its other four conclusions are now completed by Codex in
  `original_perforated_carrier_completion`, reusing the DS draft and original
  definitions; the final consumer imports its actual compiled theorem.

The finite result does not ensure distinct batches' holes avoid each other,
construct a locally finite exhaustion, perform global push-off, prove the
full smoothing result, DET or the final Poincare theorem. Those are distinct
remaining consumers. Successful local Lean compilation is not an assertion
that those remaining conclusions have been proved.

## Completed validation

Four mathematical modules plus Audit compiled under official Lean 4.35.0
with zero warnings. Ten declaration queries use only propext, Classical.choice
and Quot.sound. verification.json binds each current source to the actual
successful command, hash and raw output. The producer
original_perforated_carrier additionally requires Finite R.faces compared
with the original DS TypeSmoke; the actual selected finiteR supplies this
instance internally, so the final original input has no additional premise.
