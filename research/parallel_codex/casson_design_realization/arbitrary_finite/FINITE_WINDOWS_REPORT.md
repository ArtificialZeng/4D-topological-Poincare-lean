# Literal finite corrected windows

AUTHOR FINAL PASS, 2026-10-18. `FiniteCorrectedWindows.lean` is frozen (272 lines), namespace `Poincare4D.CassonDesignRealization.ArbitraryTree.Windows`.

## The actual object and proof

The only final geometric input is the existing arbitrary `LevelTree T`. Height zero is the actual `Filled (T.sign d v)`: one original signed parent with literal zero-kink caps. Height h+1 is the native `AdjunctionSpace` of the sigma of actual height-h child windows and the original signed parent, along the child's corrected outer maps and the original parent's `explicitAttachMap`. Counts and signs come from the actual `T.children` equivalence. Only the final level is capped by zero-kink children.

The internal `Piece` record contains just a carrier, its topology, and the original parent inclusion. No homeomorphism, embedding or standardness certificate is a field. The quotient and topology are defined before the theorem-producing recursion. The auxiliary `Collapse` subtype packages an **output** and its proved parent formula; it is not an input to `piece`, `Window`, or the final `coordinates` construction.

`collapse` is proved by recursion. The first actual native adjunction homeomorphism replaces each already proved child window by its corresponding Filled child, preserving the parent's entire point set and exact full traces. Then the independently accepted arbitrary-child replacement gives the same parent's zero-child filling. `coordinates` composes this output with the proved finite marked pair.

Actual terminal signature:

```lean
coordinates (T : LevelTree) (height d : ℕ) (v : Vertex T d) :
  Window T height d v ≃ₜ CompactHandle (T.kinkCount d v)
```

`coordinates_parent` holds at every original parent point. `coordinates_outer` retains the entire original `OuterTorus (T.kinkCount d v)` with exactly the original longitude and complex closed normal parameter. `coordinates_child` holds on every point of every entire child window and identifies its image with the previously proved actual `cap` map, not an arbitrary ball inclusion.

`Occurrence` is indexed by both the containing window and the original global node `(e,w)`, and is generated only by root or actual child descent. `occurrenceIn` is the literal composition of native quotient inclusions; `occurrencePlacement` is the corresponding composition of the actual cap maps. `coordinates_occurrence` proves the exact formula for every point of every earlier original block. Both placement and occurrence inclusion are closed embeddings. No compatibility statement is an assumption.

`Occurrence.extend` increases only the terminal depth while retaining the same original earlier block. `same_prefix_coordinates` proves the two exact coordinate values agree. Finally `expansion` is constructed from the two proved coordinate homeomorphisms; `expansion_occurrence` fixes every earlier block point under its actual corresponding inclusion, and `expansion_outer` fixes every complete original corrected outer parameter.

## Scope

The result is a literal finite capped-window theorem for arbitrary branching/counts/signs, including zero counts. No window is defined as `CompactHandle`; that homeomorphism is proved. All physical boundary and closed normal rims remain in the actual objects. `expansion` is a relative **capped-window homeomorphism**, not the original unfilled-tower inclusion. This batch does not construct an infinite final-topology comparison, trim a Casson boundary, certify Whitehead/slice geometry or zero framing, prove shrinking, or prove Casson standardness.

## Author verification and provenance

Official Lean 4.35.0, session24702 DONE0. Fresh entire source from an empty final objects directory: zero diagnostic bytes. Defining-module census and native all-constant axiom traversal checked **91 compiled declarations**, **67 public** including generated structure/inductive API; every dependency is contained in `propext`, `Classical.choice`, `Quot.sound`. The public count therefore includes generated projections/recursors, not 67 manually written theorems.

**6874 actual loader paths** were recorded. The new target selects only the final fresh object; no normal/development target fallback is possible. Nine scoped source/freeze/control/direct-prerequisite hashes were unchanged. The accepted actual cap source/object and the accepted finite-pair/child-replacement/native cache closure were reused read-only, not rebuilt. A merged old dependency overlay is a symlink index, not a new library proof. This gate does not claim a full old cache audit.

An initial runner stopped before any Lean invocation because the reused environment omitted optional `source_search_paths` metadata. That attempt is retained in `finite-window-author-evidence-initial-metadata/`; only the runner's optional metadata lookup was changed. The final run used a new empty objects directory, with unchanged Lean source and dependency paths.

Source SHA256: `d5033dc8c2d5b58514232b02620dee2921bb32ec294daf3553dd38c11a33589e`. Freeze: `FiniteCorrectedWindows-source-freeze.json`. Full final evidence is in `finite-window-author-evidence/`, including all-declaration inventory, actual paths, logs, direct reused source/object hashes and before/after snapshots. Independent review of this new source is pending.
