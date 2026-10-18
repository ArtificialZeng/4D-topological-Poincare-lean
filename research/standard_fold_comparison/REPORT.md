# Standard full-foot quotient comparison — author FINAL PASS

The official Lean 4.35.0 author fresh gate is PASS: 3 complete new sources compile with empty diagnostics; all 50 public declarations use only `propext`, `Classical.choice`, and `Quot.sound`; forbidden and unresolved counts are zero. The 5785 actual recursive import-header sources and all other tracked configuration/record files give 5822 unchanged before/after hashes. All frozen source SHA256 values match. No author object is represented as independent peer evidence.

Reproduction: `python3 research/standard_fold_comparison/verify.py`. The checker deletes its previous `objects/` directory before rebuilding. Evidence is in `evidence/verification.json`, both complete header/hash manifests, all three whole-source logs, and `all-public-axioms.log`. No compiler remains live for this author batch.

Frozen source order:

1. `StandardFoldModel.lean`, 22 public declarations, SHA256 `b962ed56b437da403c010775c56ab400ec8eca3a8b100b2a01e6c11e7dee1d03`.
2. `StandardFoldComparison.lean`, 19 public declarations, SHA256 `f5d0fa01eb37d9ec46a008d53347f19115fe8087473dee434ef35ff482a28703`.
3. `ActualStandardFold.lean`, 9 public declarations, SHA256 `911d50c4c2d6e5c5c23f1af2fb95a779e66f2565d4039a1b8fbab528cb99fde8`.

## Actual mathematical endpoint

The target `Space hδ` is defined independently from the standard closed four-ball, `lowerHemisphere 2`, the explicit long-cylinder-to-ball homeomorphism Lδ, and the fixed two full-foot maps F_false(s,w)=(s,w), F_true(s,w)=(3−s,w). It is the true topological quotient identifying the two feet at the same entire parameter q. No desired homeomorphism, standardness, matching, framing, or attaching-pair field is part of its definition.

The generic construction uses a genuine H of the original ambient S3 with a whole-ball pointwise marking, then constructs the genuine Alexander extension Hbar. Its comparison representative is `ballFold ∘ Hbar.symm`. Every generating foot relation respects this map. Conversely, every equality of its values is exhausted by `ballFold_eq_iff`; the two nontrivial cases identify exactly the same original co-core parameter and hence the same normalized q. This proves quotient-map plus injectivity and therefore a homeomorphism, without assuming separation or recognition of the target quotient.

The actual terminal `actualHomeomorph negative` consumes the already proved canonical ambient H and its complete pointwise formula, so its statement has no remaining H or marking hypothesis. The four essential whole-parameter equalities are:

- Hbar(ballCocore_b p)=standardFoot_b(N p), both b and all p.
- Hbar(ballTube(t,w))=standardTube(t,w), all closed t,w.
- actualHomeomorph(ballFold x)=projection(Hbar x), all x in the entire four-ball.
- actualHomeomorph(actualTube(θ,w))=modelCircleTube(θ−3/4,w), all original circle angles θ and the whole closed complex normal disk.

The last identity is proved from the actual cut angle 3/4+t and an independently continuous period-one model tube; it does not silently change circle direction, forget disk edges, or introduce a fiber twist.

## Remaining geometric obligations

This batch does not identify this independent quotient with a prescribed dotted-slice complement or identify the original outer attaching torus with an independent Whitehead attaching pair. The marked full-tube comparison to such a dotted model and the ambient zero-framing reference remain separate. In particular, no nullhomotopy in the actual parent's generator complement or full Kirby standardness is asserted.

Canonical/reference/configuration sources and all earlier frozen proof sources were untouched. Independent review is separately assigned to `cell_stretching` and must be recorded in its own peer directory.
