# Independent peer review: actual parent and standard full-foot quotient

**Result: PASS.** Reviewer: `cell_stretching`, independent of this batch's author. All three final frozen sources were read completely, including the private relation-compatibility proof. No author, reference, canonical source, or configuration was edited. No mathematical repair was required.

## Reproducible official check

Run from the project root:

```text
python3 research/standard_fold_comparison_peer_review/verify.py
```

The actual independent run was exec session `90587`, completed with exit code 0. Official Lean: `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `arm64-apple-darwin24.6.0`. Only the normal canonical lake environment and this review's newly compiled objects were used. No author objects or raw dependency overlays were on `LEAN_PATH`.

| Frozen author source | Public declarations | SHA-256 |
|---|---:|---|
| `research/standard_fold_comparison/StandardFoldModel.lean` | 22 | `b962ed56b437da403c010775c56ab400ec8eca3a8b100b2a01e6c11e7dee1d03` |
| `research/standard_fold_comparison/StandardFoldComparison.lean` | 19 | `f5d0fa01eb37d9ec46a008d53347f19115fe8087473dee434ef35ff482a28703` |
| `research/standard_fold_comparison/ActualStandardFold.lean` | 9 | `911d50c4c2d6e5c5c23f1af2fb95a779e66f2565d4039a1b8fbab528cb99fde8` |

All three full sources compiled to independent `objects/*.olean` with exit 0, zero diagnostic bytes, and zero warnings. All 50 public declarations, including abbreviations, were separately queried in `evidence/AxiomAudit.lean`. Their transitive axioms are exactly the allowed set `Classical.choice`, `Quot.sound`, and `propext`. The private compatibility proof is compiled and lies in the queried declarations' dependencies.

Recursive actual import-header resolution found 5,785 source files and no unresolved import. Those files, lake/toolchain configuration, frozen manifest, author and peer checkers, and the semantic-read record total 5,823 distinct tracked files. Before/after hashes all match; all three freeze hashes match. The three new sources have zero forbidden tokens after comments are removed.

Machine-readable final result: [evidence/verification.json](evidence/verification.json). Other evidence includes exact commands, environment, complete declaration list, diagnostic logs, fresh object hashes, and both complete hash manifests. The independent semantic-read record is [read-source-hashes.json](read-source-hashes.json).

## Mathematical contract review

### 1. The standard model is an explicit quotient, not a standardness hypothesis

`StandardFoldModel.lean:26–58` constructs two entire standard feet and the entire joining tube inside the standard closed four-ball. They are obtained from the fixed maps of the long cylinder `[0,3] × closedBall(0,δ)` through its actual three-ball homeomorphism and `lowerHemisphere 2`. Specifically, the feet are `(s,w)` and `(3−s,w)` and the joining tube is `(1+t,w)`.

The only generating relation identifies the two feet at the **same complete parameter** `q : I × closedBall(0,δ)`. `Space` is the actual `Quot` of that relation, with its quotient topology. No handlebody, dotted-complement, framing, or desired quotient equivalence is supplied as a field or premise.

The endpoint proof uses the complete disk parameter and the genuine feet relation. `continuous_modelCircleFamily` (`95–99`) proves joint continuity in the transverse disk and circle through the actual product quotient; it is stronger than merely constructing a separate continuous loop for each disk point. The positively oriented circle parameter is the cut time itself.

### 2. Full actual fold fibers prove the homeomorphism

The intermediate generic comparison legitimately takes a sphere homeomorphism `H` and its pointwise whole-dumbbell-ball marking. `sphereHomeomorph_feet` and `ballExtension_feet` preserve both full feet through the **same** homeomorphism `CocoreStandardAttachment.normalized`; neither foot gets an independent disk reparameterization. The tube formulas likewise retain every `t : I` and every complex normal point, including the closed disk edge.

The Alexander extension is a genuine closed-four-ball homeomorphism. The standard quotient map is constructed by `Quot.lift`; its private relation proof maps a common standard foot parameter back to the same actual cocore parameter. This is an actual descent proof.

Injectivity (`StandardFoldComparison.lean:97–123`) applies the complete canonical `CutParentBall.ballFold_eq_iff`, checking the diagonal and both orders of the cross-foot fiber. Each cross case uses the common normalization parameter and `Quot.sound`. Thus it controls all quotient representatives, rather than merely showing that the expected foot identifications occur. The comparison map is also a genuine quotient map, from the quotient projection and the composite actual fold with the Alexander inverse. Quotient-map plus injectivity gives the homeomorphism without assuming that the new quotient is already Hausdorff or has a desired standard topology.

### 3. The full circle formula is calibrated

`homeomorph_tube` (`162–168`) is the exact identity at the original phase `3/4+t`. `homeomorph_periodicTube` (`173–188`) uses actual surjectivity of `I → loopCircle` and the positive additive circle law to obtain

```text
homeomorph(originalTube(θ,w)) = modelCircleTube(θ−3/4,w).
```

There is no reversal, complex conjugation, or undetermined winding sign in this formula. All normal parameters remain literally `w`, including the seam endpoints and the boundary of the closed disk.

### 4. The actual consumer removes the generic ambient premise

`ActualStandardFold.lean` instantiates both `H` and the whole-ball formula using the already proved canonical `DumbbellAmbientStraightening.ambientHomeomorph` and `ambientHomeomorph_ball`. Its `actualHomeomorph` has only the original sign argument. No ambient homeomorphism or desired marking equality is an extra input to the actual terminal.

The actual closed-four-ball extension, complete cocore formula, complete tube formula, and full periodic-circle formula are therefore derived for the original parent. Both sign values are covered uniformly; no positivity or sign case is silently omitted.

## Scope

This batch proves an actual homeomorphism from the original one-kink parent to the independently specified standard **full-foot identification quotient**, preserving the common full-foot parameter and every original tube parameter. It closes that explicit quotient comparison.

It does not identify this quotient with an independently fixed dotted-slice-complement Kirby model, prove a preferred parent zero framing, or compare the original complete outer attaching torus with a standard Whitehead pair. In particular, nullity of a constant-normal parallel in a background `S³` complement cannot be transferred to the parent complement without the relevant actual pair comparison. These stronger claims do not occur among this batch's terminals.
