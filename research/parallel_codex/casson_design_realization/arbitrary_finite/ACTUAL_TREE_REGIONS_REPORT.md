# Actual arbitrary-tree cap regions

AUTHOR FINAL PASS, 2026-10-18. Source order: `ActualFiniteCaps.lean` then `ActualTreeRegions.lean`; both are now frozen. No old proof, canonical source or reference/cache object was edited.

## Actual construction

The first source defines, for arbitrary `sign : Fin n → Bool`, generator `k : Fin n`, and child count `q : ℕ`, the continuous map

```
CompactHandle q --baseRescale--> CompactHandle 0
  --zeroParentCoordinates.symm--> literal zero-kink child
  --actual childrenInclusion at k--> Filled sign
  --finitePair sign--> CompactHandle n.
```

It proves that this actual composite is a closed embedding, that different generator caps are disjoint for any two child counts, and that the original parent block plus all actual caps covers the full compact handle. `cap_trace` identifies every original `OuterTorus q` parameter with the exact parent `explicitAttachMap`, including the entire complex closed normal disk. `block_mem_cap_iff` proves the complete intersection is precisely that solid torus. `block_outer` and `outer_not_mem_cap` retain the whole corrected root marking and exclude it from every child cap.

The second source takes the **existing arbitrary `LevelTree`**, with its actual `children` incidence equivalence, arbitrary widths, arbitrary node kink counts and arbitrary signs. `nodeEmbedding` is recursively the previous actual embedding composed with the above edge cap; the root is identity after the proved uniqueness of the original root vertex. Every node handle is embedded closedly. `region` is literally its entire range. Same-level disjointness is proved from disjoint parents or, for siblings, the actual disjoint zero-child caps. All five fields of the existing `CassonDecompositionEnds.Regions` are then proved in `actualRegions`; no field is an input.

`node_trace` retains the full attaching parameter at every actual edge. `node_overlap` characterizes the entire parent-block/child-cap intersection. `region_layer_cover` proves each region is its actual signed parent block together with **all** next-node regions, reindexed by the original child equivalence. Every region is connected, hence each whole branch intersection is connected by the accepted component theorem. Finally the complete original root torus misses the limit set and survives injectively in the actual native decomposition quotient.

## Exact scope and missing inputs

This is an arbitrary finite-branching geometric producer for the explicit/corrected filling model, replacing the previous width-one instance. The ambient root compact handle is obtained using the proved finite marked pair; no original plumbing parent or recursive filled quotient is defined to be a ball. The region maps are actual whole cap inclusions transported by that theorem. Zero kink counts and terminal vertices are allowed; no existence of an infinite branch is silently assumed. When a branch exists, its **entire** intersection is used; no singleton or shrinking-diameter statement occurs.

The construction retains whole compact node handles, original closed normal rims and exact corrected trace parameters. It does not delete physical boundary or identify the whole raw limit with a Casson handle. No old weakly selected tube comparison is asserted. The intrinsic geometric zero-framing/ramified Whitehead and slice certification required by Freedman's design description, actual mitosis/reembedding/engulfing, a shrinkable dual decomposition, and the final Casson standardness comparison remain unproved. These two sources produce the concrete nested-region input; they do not prove Theorem 5.1, a final-ball quotient, DET or four-dimensional recognition.

## Reproducible author verification

Official Lean 4.35.0; session 56836 completed exit 0. Fresh **two complete sources**, both with zero diagnostic bytes. A compiled defining-module census and native `collectAxioms` cover **40 declarations**, including generated/private declarations, of which **29 are public**: first source 13/11, second 27/18. All axiom dependencies are contained in `propext`, `Classical.choice`, `Quot.sound`.

`actual-tree-author-evidence/verification.json` records **6882 actual loaded modules** and **17 scoped hashes** unchanged before/after. New target objects come only from this gate's initially empty objects directory; development objects are excluded. The other caches are accepted prior read-only objects: the current independently accepted finite pair and arbitrary-child replacement, and the independently accepted decomposition/component/control batch. The merged dependency overlay resolves previously separate complete namespaces; `actual-loader.json` records each selected and resolved path. It is a symlink index of old objects, not a rebuild of old sources. This gate makes no claim to freshly recompile or independently review the entire old cache closure.

Final SHA256:

* `ActualFiniteCaps.lean`: `40c254ed9599ca47357fe1666e73b5ff6eebbd2ef42dc1b09e8cc0e703fe29aa`
* `ActualTreeRegions.lean`: `e463348d50d08d01a4b01763cc9f0a18af2d62f40df7b1e7b757a79b60be0405`

Freeze: `actual-tree-source-freeze.json`. Evidence runner, environment, direct prerequisite provenance, complete logs, actual loader inventory, public/all-compiled census and before/after hashes are in `actual-tree-author-evidence/`. Independent review of these two new sources is still to be supplied by another author.
