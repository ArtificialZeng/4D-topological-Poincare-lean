# Punctured radial-stem family — AUTHOR VERIFIED

`PuncturedRadialStemFamily.exists_controlled_corridors` now actually constructs a countable family of controlled open corridors from the ORIGINAL radial configuration q:ℕ→P, where P=E4\{0} has its actual subtype topology and metric. The only geometric inputs are finitely many centers above each positive norm threshold, and pairwise positive-radial separation of distinct original points.

For the literal stems S_n={t·q_n | 0<t≤2} in P, the complete source proves each S_n closed IN P, the stems pairwise disjoint, and the family locally finite IN P. It then applies the unchanged accepted DS003 producer to obtain open O_n containing the whole S_n, with closure(O_n)⊆{x:P | norm(x)<3 norm(q_n)}, pairwise disjoint closures, and locally finite O. No stem-closedness, stem-local-finiteness or desired-corridor certificate is assumed by the final theorem.

## Actual proof and nonvacuity

Closedness comes from the compact image of [0,2] under t↦t·q_n: its preimage in P omits exactly the zero endpoint. Disjointness follows by dividing a common-point equation by its positive first scalar. At x:P, the open neighborhood norm(y)>norm(x)/2 can meet S_n only when norm(q_n)>norm(x)/4; the original finite-threshold condition gives a finite index set. The proof never asserts local finiteness at the deleted zero in the ambient E4.

The actual bounding set W_n={norm(x)<3 norm(q_n)} is open and contains S_n because norm(q_n)>0. Mathlib's explicit metric paracompactness instance makes the DS003 call applicable. Thus all its closedness, disjointness and local-finiteness arguments are discharged by the new source.

The compiled `infinite_calibration` uses a_n=1/(n+1), q_n=a_n e0+a_n² e1. Its source proves nonzeroness, norm(q_n)≤2/(n+1), finite positive-threshold sets, and positive-radial separation by the first two coordinate equations. It then calls the SAME public producer and retains EVERY q_n in its own O_n, along with whole-stem inclusion, all disjoint closures, original norm bounds and local finiteness. This is a genuinely infinite nonempty-family instance, not an empty family or a finite index fixture. No uniform small-radius hypothesis is part of the current theorem; such a supplied bound later combines directly with its explicit 3 norm(q_n) conclusion.

## Exact source and formal gate

Complete target: `sources/PuncturedRadialStemFamily.lean`, 172 lines, SHA `a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9`.

`formal_01` freshly compiles the whole source using official Lean 4.35.0, with the target output initially absent. Both source and native reader have zero diagnostics. Object SHA: `220f4ecf315b215669c74f7943498aea79cb1148c09711dd948645bcf224a7a5`.

All 21 stored owned declarations pass strict safe/nonpartial/no-implemented_by/no-owned-axiom checks and transitive axioms restricted to propext, Classical.choice and Quot.sound. Independently enumerated module-indexed names give exactly the same set. Counts are 10 public and 11 internal declarations, including 7 private declarations; generated equation/proof declarations are included. The reader prints the actual closedness, disjointness, local-finiteness, corridor and infinite-calibration signatures.

The actual loader contains 4,861 modules: 1 fresh target plus 4,860 inherited exact source/main pairs from the frozen centered bank. All 29,155 selected old native-family files and 34,046 controlled hashes/physical bindings are fixed before and after. The actual closure has EMPTY intersection with the rebuilt277 batch. No new reference build, live cache discovery prefix, development object or target fallback is eligible. The available 6,376-module bank is not confused with the actual loader count.

## DS003 credit and immutable evidence

The import is named `DS003CorridorsReview`; `DisjointCorridors` is its theorem namespace. The selected source SHA is `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`, identical to the original independently accepted DS003 source. The selected renamed-module object SHA is `144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13`. That renamed whole source was already freshly compiled and all four owned declarations audited in the frozen DS006 peer gate; the centered bank binds the exact resulting pair. `DS003_PROVENANCE.json` separately locks the original accepted-source evidence and the renamed-module fresh evidence. It does not pretend the original module's object has the renamed module's hash. The entire corridor-construction argument remains credited to the DeepSeek DS003 author; this scope does not count those four declarations as new work.

Four development snapshots are preserved. Attempt 1 found the missing metric-paracompactness import. Attempt 2 compiled the main producer. Attempt 3 found inaccurate norm helper names in the calibration. Attempt 4 compiled the complete source with zero diagnostics. No linter was disabled. The first formal gate passed; no repeated unchanged-source formal rebuild followed it.

## Scope boundary

This is an AUTHOR result pending independent review and root integration. It supplies actual stems and corridors, not their regular tube charts. The frozen single-stem source was neither imported nor modified. Root's separate radial selection is not duplicated: the new fixture is a concrete witness, not a general selection theorem from open sets. Controlled ambient radialization restoring arbitrary original centers, full chart-family assembly, the fixed inner-ball properness/local-finiteness transport into the original manifold puncture, prescribed whole-hole compatibility, S2 and the original Poincare theorem remain separate. No Git operation or write outside the assigned new scope occurred.
