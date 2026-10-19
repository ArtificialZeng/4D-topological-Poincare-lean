# Bounded Palomar source-reuse check — 2026-10-19

## The supplied entry is a different Poincaré theorem

[PALOMAR-2026-10-09-000001 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000001&version=1)
is **Ginibre Poincaré formalization**, a probability / functional-analysis
inequality and equality classification for symmetric observables of n complex
particles. It is not a Poincaré conjecture formalization in dimension 3, 4, or
higher; n counts particles. Its statement has variances, weak gradients and
integrals, not an arbitrary topological four-manifold or a sphere homeomorphism.

Pinned repository:
[djalilchafai/ginibre-poincare@fb58b4fd765f19a65c46cb82fb647fb0d94e28ca](https://github.com/djalilchafai/ginibre-poincare/tree/fb58b4fd765f19a65c46cb82fb647fb0d94e28ca).
Lean `v4.35.0-rc2`; Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`,
rather than this project's official 4.35.0 / Mathlib 56a005855e pin.

The selected theorem is `PalomarGinibre.theoremOneOne`:
[Solution.lean:37–83](https://github.com/djalilchafai/ginibre-poincare/blob/fb58b4fd765f19a65c46cb82fb647fb0d94e28ca/Solution.lean#L37).
Both the pinned Challenge and Solution were actually fetched; their SHA-256
values match the immutable registry record exactly. Challenge:156–171 has an
intentional statement-only `sorry`; the separate Solution supplies the proof.
That challenge convention must not be mistaken for a sorry in the accepted
solution. The fetched public mechanical report also matches its registry hash:
`status=pass`, `stage=complete`, `errors=[]`, selected terminal axioms exactly
propext / Classical.choice / Quot.sound, and reported Lean / nanoda / con-ron
acceptance. The report's build log includes ordinary linter warnings.

This is credible evidence for the **selected probability theorem**, not a new
local build or an audit of every theorem in the repository. No direct producer
for this project's Freedman critical nodes was identified, so no library was
cloned, rebuilt, ported or imported.

## What the documented registry queries returned

The registry's own [llms.txt](https://palomar-registry.org/llms.txt) documents
`https://data.palomar-registry.org/api/v1/results` and immutable versioned entry
paths. These were used exactly; no guessed API paths or credentials were used.
The initial browser-text tool could not open the human pages. Ordinary public
HTTP requests obtained the pages, documented API, exact records and small
pinned source files successfully. Failed requests and successful receipts are
both preserved. Each successful query below had `next=null`.

| Query | Returned entries | Bounded interpretation |
|---|---:|---|
| poincare | 6 | Ginibre inequality; Bonnet–Myers; Lichnerowicz–Obata; almost-Schur; contracted Bianchi; Levi–Civita/curvature. The latter five share a repository named `lean-poincare-formalization-plan`; the registered results are the listed Riemannian statements, not a topological Poincaré theorem. |
| Freedman | 2 | Hypergraph matchings / triangle packing; their abstracts explicitly mention probabilistic Freedman concentration inequalities. |
| Casson | 0 | No matching current registry entry returned. |
| h-cobordism | 0 | No matching current registry entry returned. |
| Whitehead | 1 | Two-dimensional CW chains and acyclic regular covers; see below. |
| Bing | 0 | No matching current registry entry returned. |

These are six bounded text searches in one registry snapshot, **not** an
exhaustive web search or proof that no relevant formalization exists elsewhere.
API global totals are not counts of query matches. All exact returned records
and query URLs are retained locally.

## One adjacent infrastructure candidate: two-complexes

[PALOMAR-2026-10-09-000008 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000008&version=1):
[laurentbartholdi/whitehead@e0683c947a3120af725ac7a29fc95a059798b64e](https://github.com/laurentbartholdi/whitehead/tree/e0683c947a3120af725ac7a29fc95a059798b64e).
Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.
The registry allows only the standard three axioms for `Whitehead.TheoremA`.

The actual [Challenge:21–87](https://github.com/laurentbartholdi/whitehead/blob/e0683c947a3120af725ac7a29fc95a059798b64e/Challenge.lean#L21)
uses genuine connected Hausdorff CW complexes with no cells above dimension 2,
continuous maps killing π₂, singular homology acyclicity and topological regular
covering maps. It characterizes arbitrarily long finite chains by existence of
a connected acyclic regular cover, plus the finite acyclic clause.
The actual [Solution:16–23](https://github.com/laurentbartholdi/whitehead/blob/e0683c947a3120af725ac7a29fc95a059798b64e/Solution.lean#L16)
combines `hasAcyclicRegularCover_of_chains`, `hasChain_of_acyclicRegularCover` and
`hasFiniteChain_of_acyclic`. Both fetched source hashes match the registry.
The statement-only challenge has its separate sorry placeholder, as above.
No local build or transitive imported-source inspection was performed here.

Potential future reuse: CW / π₂-killing / regular-cover infrastructure if an
exact such consumer arises. It does **not** presently supply embedded four-
dimensional Whitehead continua, signed/framed attaching tori, Casson handles,
design shrinking, DET, smoothing or the actual W product. No claim that the
Whitehead asphericity problem itself is resolved is made by the selected theorem.
The difference is mathematical data and conclusion, not merely namespace.

## Evidence scope

All writes are confined to this new source-reuse directory. No mathematical
source, existing worker worktree, environment, account or permission was changed.
No large clone, build, model invocation or public push was performed. The raw
positive-cone proof remains frozen separately at c4e2d93a, with its follow-up
ray-radius draft preserved for continuation after this bounded lookup.
