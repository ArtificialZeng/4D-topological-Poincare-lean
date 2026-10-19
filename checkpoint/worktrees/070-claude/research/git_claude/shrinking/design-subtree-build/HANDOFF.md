# CL-003-DESIGNSUBTREE — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `72d35ecd`. Proof commit `b19cbca5`.
Model ID visible in this session: `claude-opus-5-5` (Claude Opus 5.5); reasoning effort visible: `max`.

## Source and commands

- Source: `research/git_claude/shrinking/DesignSubtree.lean` (180 lines), sha256
  `a0b831d8bc51a6409a3f9ba710d74bd2635f7f1c3c8906c2c5efaf2f9805e5da`. It imports only `DesignDefining`.
  `DesignTree`, `DesignDefining` and `DesignQuotient` are unchanged.
- Author compile: `leancheck.sh <abs path>` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`), exit 0, zero errors, zero warnings, first run (`compile-run-01.txt`).
- Independent audit: `axcheck-source.lean.txt` imports the compiled object, restates the packet's exact terminal as
  an `example` and proves it by `D.sub_stage e he k a i`. It also prints the axioms of all 8 terminals. Result:
  exit 0, no `sorryAx`; every terminal uses exactly `propext`, `Classical.choice`, `Quot.sound`
  (`axcheck-run-01.txt`).

## Construction

- `D.anc k i b : D.N k` is the ancestor at depth `k` of `b : D.N (k + i)`: `anc k 0 b = b` and
  `anc k (i+1) b = anc k i (D.parent (k+i) b).1.1`.
- `D.sub k a : DesignTree` has the following fields:
  - `N i = {b : D.N (k + i) // D.anc k i b = a}`, so the descendants of `a` only, with `Fintype` by subtype;
  - `uniq` with root `⟨a, rfl⟩`;
  - `r i b = D.r (k+i) b.1` and `sgn i b = D.sgn (k+i) b.1`;
  - `parent i b`, the original parent with its descendant proof;
  - `parent_inj` from `D.parent_inj`.
  No premise is added; descendant sets may be empty.
- The subtree's charts are its own recursive `χ`; no compatibility is assumed as a field or a hypothesis.

## Terminals

- `sub_stage (D) (e) (he) (k) (a) (i) : (D.sub k a).stage ((D.χ k a).trans e) i = D.stage e (k + i) ∩ D.torus e k a`,
  the packet's exact statement, proved as a whole-set identity.
- `sub_χ_apply`: `D.χ k a ((D.sub k a).χ i b p) = D.χ (k + i) b.1 p` for every `p : Ambient`, not only on the solid
  torus, by induction on `i` through `χ_succ_apply`.
- `sub_torus`: `(D.sub k a).torus ((D.χ k a).trans e) i b = D.torus e (k + i) b.1`.
- `torus_subset_anc`: `D.torus e (k + i) b ⊆ D.torus e k (D.anc k i b)`.
- `sub_root_source : solidTorus 2 ⊆ ((D.χ k a).trans e).source`, the input of existing subtree shrinking.
- `shrinksInside_rel_sub : ShrinksInside (fun i => D.stage e (k + i) ∩ D.torus e k a) (((D.χ k a).trans e) ''
  (relPlane ∩ solidTorus 2))`: `shrinksInside_rel_stage` applied to `D.sub k a` and rewritten by `sub_stage`.
- Cases:
  - `sub_stage_zero`: depth zero of the subtree is `D.torus e k a`;
  - `sub_stage_root`: for `k = 0` the subtree stages are `D.stage e i`;
  - `sub_stage_empty`: `D.r k a = 0` gives an empty first stage.
  Also `stage_zero_eq_torus` and `stage_subset_stage_zero'`.

## Not claimed

The threading-disk family, the per-disk Lemma 8.1 that combines subtrees with disjoint-support gluing (next
proposal), the rest of §8 Step 2, Theorem 8.1, arbitrary Casson-handle standardness, DET, the main theorem.

## Next, per the packet

The per-disk Lemma 8.1. That is, `ShrinksInside (fun i => D.stage e (k + i)) (disk of a)`, combining
`shrinksInside_rel_sub` for `a` with shrinking of the other depth-`k` subtrees on disjoint supports. It waits for root's
registration.
