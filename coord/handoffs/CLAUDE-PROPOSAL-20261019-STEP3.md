# Claude proposal — Step 3 contract (CL-003-TWOSTAGESHRINK follow-up)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, effort `max`.
Sources read, as instructed: Freedman 1982 printed pp. 425–433 (`research/sources/freedman1982.txt` lines
2860–3090), `StarLikeChart.lean`, and `Theorem81Assembly.lean`. Nothing is implemented here; root may register,
reorder or redirect.

## What Step 3 is in the source

- Type II elements (p. 425): a diagonal "solid torus" `B ≅ S¹ × D² × I`, a flat disk `d` meeting `B` along
  `S¹ × (boundary point) × 1/2`, and the Whitehead continua ("hairs") meeting `d`, one point each. Type II elements
  are countable and null.
- `D(α₃) = {Q_i}`, where `Q_i` is the image of a type II element under `α₂ ∘ α₁`. Abstractly `Q` is the closed cone on
  `S¹ × D²` with two disjoint generalized Whitehead decompositions divided out at the base (p. 429). The base is
  `S³` divided by the continua in `S¹ × D² × {0, 1}` (p. 430).
- The star-like neighbourhood of `Q` is built in four stages (pp. 429–431):
  1. a mapping cylinder `M(q : S³ → d)` on `S¹ × D² × I ∪ d`, with properties (1)–(3): vertical lines near
     `S¹ × D² × {0,1}`, normal flatness at `d`, and closed intervals ending on `∂d`;
  2. after `α₁`, an open product structure `(S¹ × D²)/Wh × [0, ∞)`, by Theorem 7.4 Addenda C and E;
  3. factor `α₂ = α_{5/3} ∘ α_{4/3}`, where `α_{4/3}` collapses this one disk; this gives a mapping cylinder to a
     point, which is the star-like neighbourhood;
  4. transport through `α_{5/3}` by Fact 7.2 and Corollary 7.1, agreeing on `Q`.
- Then Theorem 7.2 for the null `{Q_i}`, and Fact 7.1 twice.

## Target interface

For each Step 3 element `Q_i ⊆ X₂`, provide `Nonempty (StarLikeChart (Q_i))`. That is a partial homeomorphism of a
neighbourhood of `Q_i` onto an open part of a cone `Cone Z_i` over a compact metric `Z_i`, carrying `Q_i` onto
`starLike q_i` with `q_i` upper semicontinuous. This is `hstar₃` of `theorem81_assembly`.

The quotient `α₃` itself needs no new construction: `exists_nullQuotient` (`e887b7fa`) applies to the null
disjoint closed family `{Q_i}`. `hnull₃` follows from nullity of the type II elements by the DS-041 compact-carrier
API. `hdisj₃` depends on root's still-open relative set.

## First genuine missing producer: the diagonal solid tori

The existing model design has the selected disks `d_i` and the continua, but no diagonal tori `B_i`. Its
decomposition is therefore exhausted after Steps 1–2 (`exists_two_stage_shrink`, `9b578a8b`). Step 3 has no elements
until the model contains the `B_i`. Proposed Lean producer (P1), per selected disk `i`:

1. an explicit chart `β_i : OpenPartialHomeomorph Ambient X` with `B_i = β_i '' (S¹ × D² × [0,1])` in model
   coordinates, inside the parent torus;
2. the exact incidence `B_i ∩ d_i = β_i '' (S¹ × {pt} × {1/2})`, which is `∂d_i`;
3. the exact incidence of `B_i` with the continua: they meet only in the top and bottom levels `S¹ × D² × {0,1}`;
4. `T_i = B_i ∪ d_i ∪ (continua meeting d_i)` pairwise disjoint and null;
5. the decomposition `{type I} ∪ {T_i}` with the exact fibre law.

Where the `B_i` come from in Freedman's design (the gaps⁺ of §6, pp. 397–413) is not in the pages read for this
proposal. That bounded reading is the next step before P1 can be fixed.

## Later producers, in order

- P2: Stage 1 mapping cylinder on `B_i ∪ d_i` with properties (1)–(3).
- P3: Theorem 7.4 Addenda C and E, product structures for generalized Whitehead decompositions. Nothing exists in
  the project yet; this is the Andrews–Rubin input of `docs/PROOF_DAG.md`, the hardest analytic item.
- P4: Stage 3 star-like chart after collapsing `d_i`.
- P5: Stage 4 transport, which uses the existing `NearHomeomorphismRel` machinery and Corollary 7.1.

## Not claimed

Any of P1–P5; Theorem 8.1; Casson identification; DET; Poincaré.
