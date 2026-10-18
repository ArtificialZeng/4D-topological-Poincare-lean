# Independent review: actual radial side and co-core membership

Reviewer: `supported_avoidance`. Author: `root`. Independent new-source scope: the whole frozen `CutSeamRadialSide.lean` source and all six public declarations. Canonical dependencies are read/checker inputs, not counted as new independently authored declarations. No author source, canonical/reference source or configuration was edited.

Frozen SHA256: `04fd42dcd6ac09fba7c9a2f9e870ab142ce43530301329c568a48cb6a1ef1103`.

## Full-source semantic findings

The complete new source and the actual radial-coordinate, hemisphere-box and literal gamma implementations were read. No mathematical defect or repair requirement was found.

1. `longLength_sub_one` substitutes the proved literal norm decomposition into the existing radial long-length function. The local rational algebra lemma is proved from the nonzero denominator. The resulting identity is genuinely `L-1=-C*Re z`, with `C=(1-R)*sqrt(1+slope(z)^2)/(sqrt(1+slope(z)^2)-R)`.
2. For `R=1/4`, every factor defining `C` is proved strictly positive using the canonical radial-norm and denominator bounds. Consequently `one_le_longLength_iff` and `one_lt_longLength_iff` have the correct directions: `L>=1` iff `Re z<=0`, and `L>1` iff `Re z<0`. They do not assign the desired side by definition.
3. `chart_mem_cocore_iff` consumes the already proved exact *complete* original co-core chart preimage `[-3,3] × closedDisk r`. Its explicit absolute-height bound supplies precisely the first factor, including its endpoints. The actual normal vector has norm `r/L` for every real phase, since `L>R>0` and the circle exponential has norm one. Clearing only positive factors turns `r/L<=r` into `L>=1`; it then uses the proved real-side equivalence. Both Bool foot labels and both plumbing signs are retained by the actual chart statement. No central-phase or zero-transverse restriction appears.
4. For the original literal gamma formula and `s∈[0,1]`, the hump is nonnegative and `sin(u/2)<=1`. These show the remaining real-part factor is strictly positive for every real `u`. Therefore `(1-2s)*factor<=0` is equivalent to `s>=1/2`, with the exact equality time included. The source does not infer the inequality merely from an isolated zero-set equality.
5. The final theorem combines the two exact equivalences. Its actual radial-source membership and height-domain bounds remain explicit inputs. It identifies which side of this varying-radius chart lies in the selected closed co-core, without asserting any additional tube parameter domain or omitted-point exclusion.

This result is about **closed current-foot membership**. In particular, even the strict `L>1` identity is not silently promoted to an ambient-interior theorem. Whole joining-union membership, exclusion of the opposite foot or far tube portions, a local half-space model, global collar/bicollar, ambient standardness and framing are not conclusions.

## Independent fresh gate

Author FINAL PASS and the exact frozen proof hash were checked before running the peer gate. The peer checker builds a new whole-source object with official Lean 4.35.0, places the peer object directory first in `LEAN_PATH`, then queries all six public declarations from that new object. It does not use the author's object directory. The actual recursive import-header source closure and package/configuration/freeze/checker hashes are checked before and after; hidden package directories are excluded. The entire comment-free source is scanned for prohibited proof escapes, and warnings or unresolved imports fail the gate.

The machine record is `evidence/verification.json`. Full logs, commands/environment, declaration list, fresh-object hashes and before/after tracked hashes accompany it. This is an independent review of the root-authored new source only.

Final independent result: **PASS**. The fresh whole source has zero diagnostic bytes and no warnings; all six public queries use only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. All 5,045 actual import-header source hashes and all 5,083 tracked hashes are unchanged; the frozen SHA matches. Forbidden proof escapes and unresolved imports are zero. No source/configuration changes or mathematical repair suggestions.
