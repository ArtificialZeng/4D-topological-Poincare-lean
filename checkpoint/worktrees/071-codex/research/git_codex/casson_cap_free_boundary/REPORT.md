# CX110 actual cap free boundary and meridian filling

**AUTHOR VERIFIED; independent semantic/kernel review pending.** This package proves the combined actual target. It does not certify a Whitehead model or the full Casson design.

## Exact actual result

Namespace `Poincare4D.CassonCapFreeBoundary`.

```lean
exists_actual_cap_meridian_filling {n : ℕ}
  (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
  ∃ Δ : C(UnitDisk, OpenFreeFace n),
    ∀ θ : sphere (0 : ℂ) 1,
      freeFaceInclusion n (Δ ⟨θ, sphere_subset_closedBall θ.property⟩) =
        capCoCore sign k q ⟨θ, sphere_subset_closedBall θ.property⟩
```

`UnitDisk = closedBall (0:ℂ) 1`. The target is the literal `ball (0:ℂ) (FiniteKinkPorts.outerRadius n) × sphere (0:ℂ) GlobalSelfPlumbing.normalRadius`, with its original topology. `capCoCore sign k q w` is exactly the old `ArbitraryTree.cap sign k q` evaluated at source base **zero** and source normal **normalRadius • w**. Thus the complete boundary equality is on the original cap, not a new embedding or homotopic replacement. Inputs are only the original finite sign data, a child index and its base-radius index. There is no filling, zero winding, isotopy, desired pair comparison or Whitehead premise.

`exists_single_kink_meridian_filling negative` supplies the nonempty n=1,k=0,q=0 specialization for each of the two actual signs. `cap_free_boundary_iff` gives the exact bidirectional normal-boundary criterion for ALL original cap points. `capFreeFace`, `capFreeFace_value` and `isClosedEmbedding_capFreeFace` give the entire actual closed free-face embedding in the original open free face.

## Genuine proof, not a winding certificate

See PROOF_NOTES.md for a source-by-source audit map. The actual original finite core disk is disjoint from the same cap co-core by the complete parent/cap trace theorem and positive source base radius. Compact separation allows a small normal contraction of that parent disk while preserving its entire retained longitude. Its actual difference map with the cap disk is nonzero on the whole bidisk. Three explicit boundary homotopies replace this difference by a cone product. Each boundary face is checked separately; the homotopies are allowed to have interior zeros.

The norm-preserving cone has exactly one zero. Actual native product coordinates identify it with two successive existing product-degree fields. A positive radial parameter gives the precise normalized boundary comparison. Hence the original circle degree is zero. The native winding-number **isomorphism** then gives a circle nullhomotopy; a native nullhomotopy-to-disk-extension theorem constructs its disk. The actual first coordinate is retained and both positive radii are restored. The terminal theorem really consumes this construction and substitutes the SAME actual cap.

The proof does not infer nullhomotopy from a signed intersection sum or confuse the retained longitude with the cap's normal circle. Neither disk is assumed embedded at the degree step. Intrinsic boundary preservation is proved before use, since the old marked-pair homeomorphism was never assumed to preserve internal normal radii.

## Actual official validation

* Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
* Formal session 6882 completed exit 0: **14 whole sources freshly compiled into an initially empty target-object prefix, all source logs empty**. This is six new mathematical sources (1184 lines) and eight **verbatim, unmodified external reference sources** missing from the old native cache. The external proofs are reused mathematics, not attributed as new original project results.
* Native defining-module census checked **all 321 declarations**: 142 in the six own sources, 179 in the eight reference sources. This includes every private and generated declaration. Every target is kernel safe, with no own axiom/unsafe/partial/implemented-by declaration; all transitive axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.
* The primary diagnostic reader includes `import Lean`, giving 7614 actual headers. A second minimal-import reader used the **same exact 14 fresh objects**, checked the same 321 declaration records again, and has **6893 headers = 14 fresh + 6879 old mathematical dependencies**. Every old mathematical source/main-object pair matches the existing accepted860 bank exactly. No unconfirmed mathematical dependency remains in that minimal closure.
* The other **721** primary-reader headers are official Lean/Std inspection helpers only (435 Lean, 286 Std). Their exact current source/main snapshots were monitored, not falsely claimed to have historical acceptance or to have been freshly rebuilt. They disappear entirely in the minimal mathematical reader. This extra reader is not counted as another fresh source build.
* **53,750** source/cache/compiler/control hashes stayed fixed before/after the primary gate. No author/development target fallback occurred. No old library source or old full-library declaration census was rebuilt or reaudited.

| Own source | All compiled | Ordinary public | Source SHA256 |
|---|---:|---:|---|
| CapFreeBoundary | 41 | 14 | `1a52a495ba6c7639179c6bfb8c970b7d744693b5dc142e75195aea1d7b9bbed5` |
| ConeProductCoordinates | 33 | 11 | `9baa4ca4dcb7b886a997ac7f143efb2e307d61ecfc92d6c16d23e62a6d5dd8b7` |
| BidiskDifference | 30 | 14 | `8b195281e5d071ff631e3a97c0af23a4bb2993a3aa451fdadc5eea6b84365423` |
| ProductBoundaryDegree | 24 | 2 | `2c2e1654e7e3f7b5f34575f9c554f3de703975d48cea7029b87c90866dde6e41` |
| BidiskMeridianFilling | 11 | 1 | `9a0b9f45be2d3f8b131db0e37f723c99dbfb590c6db84807c784019409bc3134` |
| ActualCapMeridianFilling | 3 | 2 | `b39af3d5a0b3a096ce6b852839aaabb9c9bc37d5ed4b1cd1a561390e9d922056` |

Primary result: `evidence/verification.json`; same-object minimal mathematical check: `evidence/math-only-audit-verification.json`; combined receipt: `verification.json`. Exact source order and all eight original reference hashes are in SOURCE_FREEZE.json. Old source/main bindings, actual loaders, logs and all-owned records are explicit under evidence/.

## Provenance and retained failures

All existing source/caches and all other worktrees were read-only. The first reference-build attempt correctly failed on a partial namespace overlay and was preserved. The first formal gate attempt failed **before any target compilation** because the audit source resolver lacked Lake's actual `src/lean/lake` source path; it is retained at `development/formal-attempt-1-source-resolver/`. Only the scoped audit resolver was fixed. Mathematical source bytes stayed frozen. Earlier Lean elaboration failures and interrupted profiling attempts remain in development/. No failed attempt is presented as a PASS.

## Consumer and boundaries

Freedman printed pp.394–395 introduces actual boundary solid tori/slices; Addendum A p.423 and D p.424 use inessential defining inclusions. The proved SAME-cap meridian filling is a concrete geometric input for that edge-inessentiality direction on the existing corrected tower. A whole free-face inclusion nullhomotopy can subsequently consume this generator filling; that separate whole-inclusion consumer is not asserted here as an already named theorem.

This result does **not** independently recognize the Whitehead pattern, certify the necessary relative smooth geometry or preferred framing, produce a Cantor-indexed design or threading disks, prove controlled reembedding/Thm5.1, `ShrinksInside`, Casson standardness, DET, or the original Poincaré theorem. Historical raw/chosen-tube comparison is not silently assumed or forced. No opposite-Claude review, root acceptance, Git commit or canonical promotion is claimed by this author report.
