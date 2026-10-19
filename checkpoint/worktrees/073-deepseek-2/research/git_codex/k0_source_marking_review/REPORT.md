# K0 fixed-source marking: kernel-checked specification restriction

The exact proposed K0 contract has an extra source-marking restriction. A fresh Lean proof shows that it forces **every nontrivial source pair to be one of the prescribed real-axis model pairs at the fixed scale**. It also forces every nontrivial fiber to contain only two points. These are necessary consequences of the literal candidate; this report does not assert a formal counterexample to `K0Statement`.

## Exact versions and review role

Read-only Git snapshots are saved under `snapshots/`. The selected commit is `0fc9f7a47a6dcb82fa2e4a9aec38deeae07b418b`, blob `130bde80785a8a2d756b3626af62d31f374b5aaf`, source SHA `e079a7c590f8f832ebc93d072b5f26a776ef74cf4cbeaf6487cdfe9dbf3c043d`. The superseded `eb24fd835902252139c24d7d0c44e7b9700f1c1a` snapshot is retained. Their complete K0 sections are byte-identical, SHA `b862772c75b99608661b85a89094dec756600bc2b8e3c35289dcb1e934775921`. The entire diff only changes `stepTo` to `Nat.rec` and its comment. Thus this K0 analysis applies to both; the superseded candidate's author build is not treated as acceptance.

I did not author `TowerConsumer`. I authored the new necessary-condition proofs in this package. This is an internal Codex specification review plus fresh candidate compilation, not an opposite-Agent acceptance or a review of the H6 mathematical target. All 170 candidate lines were read and compiled; the semantic result here concerns K0.

## Exact input and the decisive model API

Candidate `KinkyImmersion`, snapshot lines 136–146, has smoothness, immersion on the closed disk, boundary injectivity, finitely many ordered self-intersection pairs, interior double preimages, and pairwise derivative-coprod surjectivity. It has no explicit condition saying a target value has at most two distinct source preimages. The finite ordered-pair set and the word “double” in a comment do not themselves express that condition. Pairwise complementarity of two-dimensional tangent planes is compatible with three pairwise complementary planes in four dimensions; e.g. the two coordinate complex lines and the diagonal in ℂ². I have not constructed an actual triple-point `KinkyImmersion` in this package.

Candidate lines 149–154 fix `scaleToSource n x = outerRadius n • x`. Lines 160–164 require an injective closed ambient neighbourhood map H and literal equality

```lean
∀ x : Metric.closedBall (0 : ℂ) 1,
  H (FiniteKinkCore.coreDisk σ (scaleToSource n x)) = φ.f x
```

There is no source-disk reparameterization in this equality. In canonical `FiniteKinkCoreFibers.lean`, `core_eq_iff` (lines 116–135) classifies *all* fibers: equal source points or one pair `sourceCenter (k,s)`, `sourceCenter (k,!s)`. `core_eq_doublePoint_iff` (156–172) and `preimage_doublePoint` (184–188) show these are the entire two-point fibers. In `FiniteKinkPorts.lean` lines 13–14 each center is the complex coercion of the real number `4*k + (if s then -1 else 1)`. The selected legacy canonical sources and their Codex-worktree copies were SHA-compared, recorded in `evidence/canonical-identity.json`.

## What was formally proved

All declarations below are in `K0SourceMarkingReview` in the 161-line source:

- `canonical_pair_of_fixed_source_marking`: for any target Y and any injective H satisfying the exact candidate marking equation, every distinct equal-value pair is an actual canonical opposite-label pair after `scaleToSource`.
- `rescaled_pair_of_fixed_source_marking`: its physical sources are `outerRadius n` inverse times the corresponding actual centers. This is stronger than merely lying on the real axis: the entire finite configuration is prescribed by n.
- `double_pair_im_zero_of_fixed_source_marking`: both imaginary parts vanish.
- `fiber_at_most_two_of_fixed_source_marking`: a third source with the same value equals one of the pair.
- `K0Statement_doublePoints_on_real_axis` and `K0Statement_no_third_source`: specialize these consequences to the **literal imported candidate** `Poincare4D.Consumers.K0Statement`, using its `IsClosedEmbedding.injective`. No replacement contract or desired conclusion was supplied.

The proofs only use the actual fixed marking equality and injectivity. They do not exploit the interior-of-range output, so that extra output cannot remove this restriction.

## Checked algebraic example versus unproved full counterexample

`offAxisPolynomial z = (z², z*(z²-(i/2)²)) : ℂ×ℂ`. `offAxisPlus` and `offAxisMinus` are the actual closed-unit-disk points ±i/2. Lean proves they are distinct and have the same polynomial value. `offAxisPolynomial_no_fixed_source_marking` proves that **for every n, signs and injective H**, the exact fixed-source marking equality for this polynomial is impossible.

This is a complete algebraic obstruction to the marking equation for that map. It is not a complete `KinkyImmersion` witness: this package does not prove the native manifold `IsImmersionAt`, smoothness/transversality fields, or package the target as the specified Euclidean4 manifold. Consequently it does **not** contain a theorem `¬ K0Statement`. The general necessary conditions are the primary deliverable; no unverified analytic witness is being counted as a formal refutation.

## Proposed specification repair for Claude/root to decide

The normal-neighbourhood theorem should permit an actual source-disk reparameterization rather than imposing canonical source centers on the original immersion. A possible shape is to quantify `ρ : UnitDisk ≃ₜ UnitDisk` and replace the marking equation by

```lean
∀ x : UnitDisk,
  H (FiniteKinkCore.coreDisk σ (scaleToSource n (ρ x))) = φ.f x
```

If the intended attaching convention requires it, require ρ to fix the boundary pointwise and supply the corresponding existence proof. This is a proposed interface change, not a new theorem proved here. A reparameterization preserves fiber cardinalities; therefore a separate genuine simple-double/no-triple hypothesis is also needed if that is the intended input class, or an explicit prior regular-position operation changing the immersion must be part of the producer. Pairwise `transverse` is not itself the full multi-point condition.

The local primary text read in `freedman1982.txt` (808–866, 1538–1579) defines self-plumbing along disjoint source subdisks and classifies kinky-handle pairs by sign counts. It does not prescribe the positions of the original immersion's double preimages by this fixed rescaling. This review does not re-question Freedman's theorem; it checks the proposed Lean parameter marking against the literal model API. The corrected/raw attaching convention and model-tower convergence remain separate root/Claude decisions.

## Mechanical evidence and dependency boundary

`evidence/verification.json` SHA `2d2aa8989cbce6368b4c014588a318e04c33da3c641e51cc2fb3f51587b05fa9` records official Lean 4.35.0, empty own objects, **fresh2 / all76**: candidate snapshot 56 declarations (45 public), new source 20 (14 public), including private/generated/internal declarations by native module ownership. In particular the generated `Poincare4D.Consumers.scaleToSource.eq_1` is attributed to the new source by Lean and was not dropped by a name-prefix filter. All declarations are safe, nonpartial, have no custom axiom or `implementedBy`, and use only `propext`, `Classical.choice`, `Quot.sound`. Both whole-source logs are empty.

The actual loader contains **7667 modules = 2 fresh + 7665 reused** official/canonical/reference/package modules. The 7665 selected old source/main-object pairs and controls total **15346 SHA locks**, unchanged before/after. The old library was not rebuilt or newly re-audited, and old sidecar artifacts were not exhaustively rehashed. No Claude author target object is on the search path. Native snapshot output happens to equal the author target SHA; the recorded commands and actual loader establish that it was freshly produced in this package.

One initial source-elaboration failure (untyped finite binder and unused-instance warnings) is retained in `development/`. A mechanical preflight failed because official Lake sources live under `src/lean/lake`; it occurred before target compilation and is retained in `development/mechanical-attempt1/`. The final exact source mapping corrects that packaging path only; no mathematics changed for the formal attempt.

No old/candidate mathematical source, cache, Git state, or Claude tree was modified. No K0/H6/full Casson/Poincaré result is claimed proved or accepted by this review.
