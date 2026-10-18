# Actual signed one-kink replacement and defining sequence

FINAL AUTHOR PASS, official Lean 4.35.0. Two complete frozen sources, 44 public declarations and all 70 compiled defining-module constants pass. No prior proof source, canonical file, reference source or cache was edited. Independent review of these two new sources is not claimed.

## Actual result

`ActualCapReplacement.lean` uses the **proved**, sign-only `exists_actual_finite_marked_pair` on the same `FiniteSingleCancellation.Filled` quotient. Its chosen `fillingCoordinates` is not a geometric-standardness input. The source is the actual explicit-tube/corrected-child adjunction. It derives:

- a closed embedded copy `cap b` of the entire standard compact handle, obtained from the actual zero-kink child;
- a closed embedded `block b` of the actual finite one-kink plumbing parent, for either sign;
- the complete original corrected-root marking equation `block_outer`;
- `cap_trace` for **every** original trace point, including every closed normal-disk parameter and its rim;
- the entire cover `range block ∪ range cap = univ` and exact overlap membership `block_mem_cap_iff`;
- the genuine `shellHomeomorph` from the parent minus its **entire generator solid torus** onto the entire cap complement;
- `outerPoint_not_mem_cap`, preserving every point of the retained root solid torus.

`ActualLinearDefiningSequence.lean` uses these actual maps to define a genuine `LevelTree` with one successor at every vertex and an arbitrary prescribed sign at every depth. The cap iterates, rather than assumed regions, produce `actualRegions sign`. Compactness, nonemptiness, nesting and connectedness are proved. Same-level disjointness is vacuous in this explicitly unramified instance; no arbitrary-branching claim is made.

The residual is the **whole** intersection of these actual nested caps. It is nonempty and connected. `actual_quotient_fibers` proves literally

```lean
q x = q y ↔ x = y ∨ (x ∈ residual sign ∧ y ∈ residual sign)
```

No singleton conclusion about the residual in the original handle is asserted. The quotient is the native `Quotient` from the accepted nonshrinking decomposition result, hence compact Hausdorff. `entire_residual_fiber` identifies the full inverse image of its unique branch end. Every original outer-torus point lies outside the residual, and the complete root marking remains injective in the quotient.

`finite_layer_cover`, `finite_layer_trace` and `finite_layer_overlap` identify each finite region with its actual signed parent block plus the next actual child cap, retaining the complete gluing trace. These are concrete finite replacement data; the quotient is not merely a model whose topological properties were supplied by fields.

## General consumer and remaining obligations

`CONSUMER_CONTRACT.md` states the actual existing arbitrary-tree target and separates the two substantive geometric inputs. The current raw `InfiniteBranchingPlumbingTower.Limit` keeps physical boundary and uses earlier raw/chosen-tube attachments. It cannot be silently substituted for a Casson handle: one must remove nonattaching physical boundary, retain the **open** root-normal disk, and prove the full framing/model comparison.

The new instance discharges the one-kink finite-block part of a defining-sequence producer. It does not prove arbitrary-finite marked cancellation, a raw/corrected infinite-tower comparison, a Whitehead-link or unknotted-slice certification, coherent dyadic six-stage design embeddings, mitosis/engulfing, the threading-disk construction, or the two holes⁺/gaps⁺ shrinking constructions. The S–B quotient need not be a compact four-ball and is not advertised as one. There is no theorem here proving Freedman 5.1, arbitrary Casson standardness, DET or the original Poincare statement.

## Actual fresh verification

Session 41997 completed with exit 0. Starting from an empty final object directory, the checker freshly compiled both complete new sources; each log has zero diagnostic bytes. It then enumerated constants by **defining module**, including generated/private/internal constants, and checked every one's transitive axioms. All 70 constants use only `propext`, `Quot.sound` and `Classical.choice`. Compiled public census: 24 + 20 = 44.

All 6,867 actual loaded headers, including implicit Init, match the recursively resolved real source closure and load from the single new overlay. All 74,661 source, selected object/loader-sidecar, package configuration, executable and gate/provenance hashes remain fixed; overlay symlink targets are unchanged. The two new target objects have no author/development fallback.

Other objects are reused read-only with exact source/object provenance from the accepted finite-marked-pair independent review (`evidence-independent-fresh4-r3`) and the root's accepted decomposition independent review (`evidence-20261017T170539`). This gate rebuilds **only the new two sources**, not all 6,867 dependencies. See `evidence/cache-reuse.json`, `actual-loader-paths.json`, both hash maps, the native public census, `compiled-declarations.json`, and all three per-run logs.

Frozen source SHA-256:

- `ActualCapReplacement.lean`: `92b589ab8878f2de07e16fa1de2002b3746d4f6586c33ee6bf03e26af7340418`.
- `ActualLinearDefiningSequence.lean`: `b2c6e341b7b21a6f793819d4244318072f9af571442b4c7a137a48b44035f3ce`.

Sources and gate inputs remain frozen. No live compilation remains.
