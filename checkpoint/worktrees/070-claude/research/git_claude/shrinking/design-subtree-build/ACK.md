# ACK — CL-003-DESIGNSUBTREE

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID visible in this session:
`claude-opus-5-5` (Claude Opus 5.5); reasoning effort visible in the session configuration: `max`.

Packet `coord/dispatch/claude-design-subtree/BRIEF.md` (integration `4af782f4`) received and accepted. It covers only
item 1 of `8973c9a0`. The preceding handoffs are saved: `21e37f80` and `f0b770dc`.

Plan, new file `research/git_claude/shrinking/DesignSubtree.lean` only. `DesignTree`, `DesignDefining` and
`DesignQuotient` stay unchanged.

1. `D.anc k i b : D.N k`, the ancestor at depth `k` of `b : D.N (k + i)`, by recursion through `D.parent`.
2. `D.sub k a : DesignTree` has `N i = {b : D.N (k + i) // D.anc k i b = a}`, the original finite index sets as
   subtypes. It inherits `r`, `sgn` and `parent` from `D`, has root `⟨a, rfl⟩`, and its injectivity comes from
   `D.parent_inj`. No positivity or infinite-branch premise; empty descendant sets are allowed.
3. Chart compatibility from the recursive definitions: `D.χ k a ((D.sub k a).χ i b p) = D.χ (k + i) b.1 p` for every
   point `p`, by induction on `i`. Hence `(D.sub k a).torus ((D.χ k a).trans e) i b = D.torus e (k + i) b.1`.
4. `sub_stage`, the packet's whole-set identity, from the nesting of tori along `anc` and the disjointness of the
   depth-`k` tori.
5. The root-chart source inclusion, plus Lemma 8.1 for the subtree transported to the original stages.
   Explicit root (`k = 0`) and empty-branch (`D.r k a = 0`) cases.
