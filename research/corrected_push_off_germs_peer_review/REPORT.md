# Independent review: actual corrected push-off germs

**FINAL PASS. No mathematical or implementation defect was found within the stated scope.**

Reviewer: `supported_avoidance`, independent of the three proof sources authored by `cell_stretching`. No author proof, canonical source, or frozen dependency was modified. The review includes every private/public proof in all three files, not just theorem signatures. `NormalSectionConstruction` is this reviewer's earlier work; here it is only a frozen, freshly rebuilt dependency, and is not counted as independently reviewed new source. Its separate peer review is under `research/normal_section_construction_peer_review`.

## Exact frozen batch

| Source | Public declarations | SHA256 |
|---|---:|---|
| `ActualNormalFieldDerivative.lean` | 12 | `e33c9db2882a3a1b82fd29b6bb76321ce69b3dc721c76ae7b70e09a11803ed2d` |
| `CorrectedOutsideGerms.lean` | 16 | `8c110051423e97f645e52d41f20eb9caf7ee44497f8485d7d994647435494141` |
| `CorrectedCrossingGerms.lean` | 9 | `90bdfe439ab3a52382603898eae8f99d4ebfc90225627122f9b006556ed5ca0e` |

These are the actual files in `research/corrected_push_off_germs`, matching its final `source-freeze.json` and author PASS. The copied frozen input is preserved as `evidence/freeze-input.json`.

## Semantic checks

1. `actualNormal` is the constructed cutoff field `w * planeTwist (!negative) (field z)`, not the polynomial substituted globally. Its local polynomial equality is obtained from the previously proved actual radius-1/8 germ. `HasFDerivAt.congr_of_eventuallyEq` transfers the genuine polynomial derivative to that actual function at each of the two actual zero points. `actualGraph` pairs the actual base coordinate and this normal function. The outside ordered frame is literally the coprod of that graph derivative first and the original horizontal-core derivative second; the determinant is the previously calculated real determinant after the point definitions are identified.

2. The entire radius-1/8 ball around either zero is used. The proof bounds the true polynomial norm strictly below 1 and consequently the graph normal strictly below `normalRadius`, including when `w` lies on the boundary of the closed parameter disk. It also proves base norm below 3 and strict distance from both holes. Thus `outsideGraphPoint` genuinely lies in the existing full outside open-chart source; this is not a supplied position or chart-range assumption.

3. `zeroSourceChart` is an actual open embedding into the original closed source disk, obtained by restricting the identity embedding to the explicit open ball. On that whole neighborhood, `correctedPush_outsideChart` is proved by the actual variable push-off formula on the outer piece. `core_outsideChart` proves the corresponding original-core formula. `outsideRangeHomeomorph` comes from the already proved actual open embedding of the outside chart, and `correctedPush_outside_inverse` genuinely reads back the actual graph point by injectivity and the whole-neighborhood equality.

4. The crossing statements use literal section constancy on the whole closed hole, derived from the constructed section. This implies equality with the existing constant-normal push-off on the entire actual source chart, not just at the source center. `correctedPush_localChart` therefore transports the actual affine-sheet expression. The opposite original-core source parameter is the genuine displaced coordinate `planeTwist negative w`, with branch `!b`, as in the canonical whole-source `core_sourceChart` theorem. Both signs and both branches are retained.

5. The crossing ordered frame is exactly the canonical frame from those proved local expressions: corrected push-off first, opposite original core second. Its determinant and bijectivity are inherited from the actual affine derivative computation. For nonzero `w`, the frozen `CorrectedPlumbingPushOff` dependency identifies the two outside zero images and two crossing images as four distinct points; the present local formulas apply to those same points, without inventing a new four-point set.

No desired chart formula, derivative, norm bound, point classification, or nondegeneracy is supplied as an input field. There are no added hypotheses pretending to establish the final geometric conclusion.

## Fresh kernel / axiom / hash verification

`verify.py` in this independent directory was adapted for a separate peer location and extended to lock all installed package configurations and raw dependency manifests/checkers. It ran with official Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

The gate freshly compiled, in order, `NormalPolynomialDerivative`, `NormalGraphCoreFrame`, `NormalSectionConstruction`, `ZeroPositions`, `SectionZeros`, `VariablePlumbingPushOff`, `CorrectedPlumbingPushOff`, and then all three reviewed sources. All generated research objects reside only in this peer directory's `evidence/objects`, which precedes the canonical official environment in `LEAN_PATH`. No object generated by the three-source author gate was used.

All ten full-source runs returned exit 0 with empty diagnostics. The final independent query file checked all **37** named public declarations, including the attributed theorem and leading-whitespace-tolerant parsing. Its output contains only `propext`, `Classical.choice`, and `Quot.sound`; there are no forbidden proof tokens or unresolved imports. The actual recursively parsed source-header closure contains **4794** files. All **47** additional source/configuration/provenance records were also unchanged, giving **4841** tracked hashes in total. The manifest and all frozen source hashes match before and after.

Reproduce from the workspace root:

```sh
python3 research/corrected_push_off_germs_peer_review/verify.py
```

The canonical result is `evidence/verification.json`. Full commands, fresh object path, environment, declaration list, full-source logs, axiom log, frozen input, and before/after header/config hashes are stored beside it.

## Scope

The verified result is an actual local-coordinate germ and ordered derivative-frame calculation at the already classified four geometric intersections. Outside-frame nondegeneracy requires the stated nonzero normal parameter; the affine crossing frames are nondegenerate independently. This does not assert a global smooth structure, a globally consistent orientation, perturbation invariance of intersection numbers, a global relative-intersection invariant, a preferred longitude, zero framing, or Casson-handle standardness. No final signed four-point sum is claimed by this batch.
