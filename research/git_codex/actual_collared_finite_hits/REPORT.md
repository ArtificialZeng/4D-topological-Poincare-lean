# Whole closed-disk finite hits with an actual protected collar

Task CX-RESUME-COLLARED-FINITE-HITS, integration eee365384. Author: Codex proof engineer; branch agent/codex-3; exclusive scope actual_collared_finite_hits. Frozen target c5d38e718 was officially compiled before the proof. Dependency proof: compact-open preparation 018ade847.

## Exact result

Import `CollaredHitsMain`. Namespace `Poincare4D.ActualCollaredFiniteHits` supplies `collaredFiniteHitsTarget_holds` and literal full-type `collaredFiniteHits_raw`.

Inputs are the original globally smooth d into the native four-manifold, its rank/interior/self-transverse/triple-free conditions on the unit closed disk, a continuous opposing F with compact source, actual avoidance of F throughout an epsilon-collar, and a finite family of smooth plane maps with compact subsets whose images cover range F. There is no supplied finite hit set, successful perturbation parameter, preselected core/support/band, boundary-clean-against-the-whole-disk condition, or avoidance condition on auxiliary sphere extensions.

The output is one positive a < epsilon and a < 1, and the SAME beta with all original smooth/rank/interior/self-transverse/triple-free conditions. It has actual `RelativeReplacement d beta (ball 0 (1-a/2))`, equality to d throughout the whole a/2-collar, avoidance of F on the closed annular band 1-a <= norm z <= 1, and finite hits against range F on the ENTIRE unit closed disk.

## Actual construction and source correspondence

The proof explicitly chooses a = min(epsilon/4, 1/4), C = closedBall 0 (1-a), U = ball 0 (1-a/2), B = {z | 1-a <= norm z and norm z <= 1}, and O = (range F)'s complement. It proves C subset S and C subset U with strict margin. Compactness of Y and continuity of F make its actual range compact and closed; thus O is open. B is a compact closed subset of the unit disk, and the original collar avoidance implies MapsTo d B O.

The real `compactCrossDiskOpenControlTarget_holds` is applied with A empty, so boundary cleanliness is proved trivially on that explicitly empty set rather than imposed on d. The supplied beta has finite C-hits against each actual compact plane-image piece, together with beta(B) subset O. Every actual F-hit in the unit disk belongs to C, since otherwise it is in B and contradicts that open-control conclusion. The finite actual image cover then places the complete hit set inside a finite union of finite C-hit sets.

Literal collar equality is extracted from the actual compact-support germ contained in `RelativeReplacement`: the whole a/2-collar lies outside U. The original relative homotopy remains in the result unchanged. No property of an auxiliary sphere's collar is used, and no unsupported core-subset-of-support radius inference is made.

This is the bounded cap general-position producer for the Freedman Lemma 4.2 stage identified in the task. It leaves the original-C3 finite-piece cover and original-data cap construction to their separate owners.

## Verification and status

Official Lean 4.35 source-bound receipts, source snapshots and logs are under build/. The first Core attempt failed only because a local let-bound S was not unfolded in a compactness-subset proof; the failure is retained. The successful Core has the same frozen target. Target001/Core002/Main001/Audit001 all exit 0 with zero warnings. The gate checks all eight owned declarations (zero private, three generated), std3 only, and a terminal closure of 51,724 constants with no unsafe declaration. Eight real suppliers and the exact frozen type pass; five pre-existing core implementation annotations are reported. Hashes and source-bound receipts are in VERIFICATION.json.

The all-owned gate checks generated/private declarations, the standard three axioms, no owned axiom/unsafe/partial/implementedBy override, the transitive terminal closure, the real compact-open preparation/Sard suppliers, compact opposing-image closedness and the original relative germ equality. Main contains the literal original input/output consumer, and the supplied theorem type is checked against the frozen target.

This is author-compiled and source-reviewed, not independent semantic milestone acceptance. The genericity of the starting actual cap and its original collar avoidance remain explicit inputs to be discharged by root. The finite smooth compact-piece cover of the WHOLE actual opposing C3 also remains explicit. This result alone is not a full C3, Whitney disk, DET, Casson standardness or Poincare proof.
