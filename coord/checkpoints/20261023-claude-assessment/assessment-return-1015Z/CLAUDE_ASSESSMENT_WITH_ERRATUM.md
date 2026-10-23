# Claude-Q bounded assessment after whole3 (request: integration `f2c0bc5b0` / `d19632654`)

**What was read.** Read-only, from one context, with no new agent and no rebuild:
- `docs/CHECKPOINT_DECISION_20261023.md` and `coord/checkpoints/20261023-claude-assessment/REVIEW_NEXT.md`;
- the head of `UPDATE_LATEST.json`;
- the `cp3Target` signature (`reference_23_pair_model/source/ReferencePairModelTarget.lean:73`);
- my own T1 (`15af2953e`) and whole3 (`e46436ec3`) Targets, proof bodies and receipts, which I wrote. Root verified the
  whole3 receipts.

**Evidence labels.**
- **[body]**: I read the proof body.
- **[type]**: I read the frozen type only.
- **[receipt]**: a build receipt.
- **[narr]**: the checkpoint or author narrative only. I did NOT re-read 97ec805e, 50123c16 or 1e39823c.

## 1. Which inputs were actually removed

| result | what it removes | what stays explicit |
|---|---|---|
| T1 `15af2953e` [body][receipt] | The handle lane no longer needs N5 for the ORIGINAL smooth `Ts`. The 2/3-pair data — whole-cell incidence, `Q`, closed gluing with `Dtwo` — now hold for ANY admissible level homeomorphism `ψ`. This removes an interface mismatch: no DET output could ever supply N5 on `Ts` (assessment `ff5b22852` §2.2). | `ψ` itself, its moved singleton, and its realization in `W` |
| whole3 `e46436ec3` [body][receipt] | The second of the three pieces of `Z` (`ff5b22852` §2.3) is done: the whole original 3-cell `≃ₜ StandardHandle 3 2`. Its attaching square agrees with `Q` at every moved point; there is a base square through `C₃`/`L`/`H₂`/`B₃`/`Φ`; and, given `Ψ`, the closed union of the 2-cell and 3-cell onto `H2 ∪ H3` in the actual `W`. | the given isotopy `Ψ` of `ψ`, and the moved singleton |
| 97ec805e, 50123c16 (Casson) [narr] | Per the checkpoint: a connecting spine per Stage edge, and a fibered collapse per Block. | per the checkpoint: the whole-Stage compatible collapse, then 4.4 |
| 1e39823c (family A) [narr] | Per the checkpoint: a FamilyPosition consumer for a given admissible α. | per the checkpoint: protected `Q`, common native clearing, embedded Whitney/DET |

**None of these removes an input of `poincare_of_actual_bare_proper_product`.** Its `product` input — the SAME
`CappedCylinder U` over every `U` and `c` — is still explicit [type, via the checkpoint's fixed copy]. T1 and whole3
reduce inputs of the planned C node (2/3 cancellation), not of the final consumer. They are NOT cancellation: every
handle-lane statement is conditional on `ψ`, the moved singleton and, in whole3's moved-`W` branch, `Ψ`. Those are
D/Whitney outputs that nobody has produced yet.

**Not a re-wrapping.** T1 replaced an unsatisfiable-in-practice premise (N5 on `Ts`) by the form the planned D output
has. whole3 added a genuinely new object, the whole 3-cell chart, plus its compatibility. Neither adds a success
premise; `Ψ` is a declared Whitney-output interface. The risk to watch is the opposite: the handle lane now waits on D.
Further conditional layers around `ψ`/`Ψ` would be packaging, unless they close a piece of `Z`.

## 2. Handle lane after whole3: what is missing for actual cancellation

`cp3Target` [type] supplies `h : slab Base ∪ H2 ∪ H3 ≃ₜ slab Base`. It is base-preserving, fixes `t = -1`, and is
the identity where `φstd = 0`, i.e. off the box `‖a‖, ‖c‖ < 2`. So the transfer needs only a COMPACT region `Z ⊆ W`
with `Ψ_Z : Z ≃ₜ BOX ∪ H2 ∪ H3`, where `BOX = slab ∩ {‖a‖ ≤ 2, ‖c‖ ≤ 2}`. The missing pieces:

1. **LB-1, the lower attaching configuration** (executable now, size S/M; §3).
2. **LB-2, the lower block** (size L). This is the genuine 4D/5D topology of C: a compact `Zlow ⊆ C₂.lowerSet` with
   `Zlow ≃ₜ BOX`, extending LB-1's chart. It is a regular-neighbourhood chart of (2-handle attaching tube ∪ the
   3-handle half `D² × D²`) times a collar. The 2-handle part has the smooth `C₂` chart. The 3-handle half is the
   pull-down of the `ψ`-moved `Ts` tube, so it is topological but has an explicit product structure. LB-2 should
   build `Zlow` from these two product structures and NOT appeal to a topological regular-neighbourhood uniqueness
   theorem, which is not in the library.
3. **The `cp3` transfer** (size M): `Z = Zlow ∪ G`-region with `Ψ_Z`, the frontier conditions, extension by the
   identity, and the identification of the resulting `W'`. Here the given `Ψ`, through whole3's `Φψ`, places
   everything in the actual `W`.
4. **Upstream and explicit throughout**: `ψ` with its moved singleton, and `Ψ` (D/Whitney). After that come the proper
   infinite assembly and the product (Q node).

## 3. The first executable original-geometry contract (proposed; I start it in my own scope)

**CL-ACTUAL-PAIR-LOWER-ATTACHING-CONFIGURATION (LB-1).** It is a successor of the frozen whole3 target, on the SAME
telescope and SAME premises:
- the meeting;
- the admissible `ψ`, including the moved singleton.

**It needs no `Ψ`.** It uses only T1's moved face `a₃` and its whole-cell incidence. For every admissible `ψ`, it
adds:
- (i) For every incoming point `q₃` of the whole 3-cell whose model value `φ3 (Ec₃ (Dthree.sourceEquiv q₃))` lies in
  `slab Base`, the moved face point `H₂⁻¹ (a₃ (param q₃))` IS a `C₂` lower copy of a literal point
  `y(q₃) ∈ C₂.scales.cut.lowerSet ⊆ W`.
  - On `H2 ∩ slab` this goes through the 2-cell's own attaching face and adjunction coherence.
  - Off `H2` it holds because the lower and cell copies cover the adjunction.
- (ii) The literal LOWER CONFIGURATION `Lconf = C₂.attaching (face₂) ∪ y(Λ')`, where
  `Λ' = {q₃ ∈ face₃ | model value ∈ slab}`, is a compact subset of the ORIGINAL lower set. A homeomorphism
  `Lconf ≃ₜ (H2 ∪ H3) ∩ slab Base` equals `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv` on the 2-handle attaching region and
  `φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv` on `Λ'`. It is a closed gluing by `exists_union_homeomorph`, whose fibre relation
  is T1's incidence.
- (iii) The model ranges are exact: `H2 ∩ slab` and `H3 ∩ slab`. The two literal pieces meet exactly over
  `H2 ∩ H3 ∩ slab`.

It is NOT called the lower block, cancellation or product. The moved singleton and `ψ` stay premises, and `Ψ` is not
used. Its consumer is LB-2, whose `Zlow` must contain `Lconf` and restrict to this chart.

## 4. Continue / narrow / pause

- **Continue the handle lane NARROWLY: LB-1, then LB-2, then the `cp3` transfer.** These each close a named input of
  the C node. Do not add further `ψ`/`Ψ`-conditional repackagings.
- **What would change this.**
  - If LB-2 turns out to need a topological regular-neighbourhood or transversality theorem in dimension 4 that the
    explicit product structures cannot replace, pause the handle lane at LB-1 and escalate. That would be library
    infrastructure, not an open mathematical question.
  - Conversely, if D produced an actual `ψ` with its isotopy `Ψ`, the `cp3` transfer would become the handle-lane
    bottleneck.
- **Casson and family A.** I make no independent judgement beyond the checkpoint's own next items, since I did not
  re-read those bodies [narr].
- **Percentages.** I agree that percentages without a denominator should stay withdrawn. Progress is the list of
  closed consumer inputs above.

**No recompilation was done for this assessment.**

## Erratum (after commit `930510eb0`, before any LB-1 freeze)

§3's LB-1 as written is false in general. `Index F c₂` contains EVERY interior and end critical point at value `c₂`
(`AllStrataCutFamily.lean:22`), and `AdjacentGap` forbids critical values only in the open gap `Ioo c₂ c₃`. T1's
whole-cell incidence concerns only `p₂`'s cell. So a slab-side moved attaching point can lie on ANOTHER cell attached
at `c₂`, i.e. the moved sphere runs over another 2-level handle without meeting `p₂`'s belt sphere. Then it is not a
`C₂` lower copy.

LB-1 therefore carries ONE further explicit premise on the ORIGINAL data, to be supplied by normalization (N node) and
not by outputs: `p₂` is the only cell attached at `c₂`, i.e. `∀ i : Index F c₂, i = .inl p₂`. Cells at lower values
lie inside `C₂`'s lower set and do not affect LB-1. With this premise, LB-1 follows from whole3's exported data. A
version that avoids only the handles actually crossed by the moved sphere would need a geometric "remote avoidance"
output from D/Q. It is not proposed here.
