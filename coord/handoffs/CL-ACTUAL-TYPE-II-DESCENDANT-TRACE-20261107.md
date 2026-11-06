# CL-ACTUAL-TYPE-II-DESCENDANT-TRACE: proof handoff (root 28088cb39)

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

**Authority.** Root `integration 28088cb39` dispatched this successor. It was ACKed and the raw frozen in `7a627203c`,
after the margin packet of `CL-ACTUAL-TYPE-II-FIRST-HEIGHT` was handed off (`d064b0a52` / `d116f0059`).

## Result (candidate `28d66151e`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-DESCENDANT-TRACE.json`)

`descendantTrace_holds : descendantTraceTarget`. It holds for the original `T`, `D`, `w`, `L` and EVERY finite depth
`j`, over `Desc j = {v // ancestor T (D + 1) (j + 1) v = w}`, with the literal `T.children` parent `par j`.
1. Every piece `hatch h ∩ sourceRead⁻¹ (tubeOf (D + 1 + (j + 1)) v)` is compact and lies in the interior of the SAME
   original hatch.
2. Unequal indices give disjoint pieces.
3. The exact source biconditional holds on `truncDisk 2`.
4. **Nesting:** `descPiece (j + 1) (h, v) ⊆ interior (descPiece j (h, par j v))`.
5. At depth 0, a canonical vertex-keeping `Desc 0 ≃ Succ` identifies the pieces with `successorPiece`, by `rfl`.

**Nesting, following root's path.**
- The parent open set is `U = toPair '' (stdPath (par v) '' interiorP)`. It is open by invariance of domain in
  `S¹ × ℂ` (`DepthTubes.isOpen_image_openTorus`, through `isOpen_toPair_image`).
- `U` lies in the parent tube and contains the child read (`stdPath_succ`, `stdPattern_interior`).
- On the open hatch interior, `sourceRead` is continuous (`continuousOn_sourceRead` on `spanDomain`). That gives an
  open source neighbourhood inside the parent piece.
- No global continuity of `stagePlacement` is used.

**Strictness at every depth.** `stdPath_ancestor` and `relStd_succ_interior`. The first-height lemmas are reused,
not copied.

**Receipts.** Official `-001`, all exit 0 on the first attempt with zero warnings: target 4 s, proof 16 s, audit
132 s at 4.37 GB.

**Audit.** 26 owned declarations pass std3, the proof has exactly the frozen type, and 22 consumption pairs are
checked. The raw consumer `exact_raw_descendant_trace` uses the literal `ancestor`, hatches, tubes and `T.children`
parent. The closure has 87553 names and 1003 project modules; three supplier-internal "Shrink" modules are reported.
The axioms are only `propext`, `Classical.choice` and `Quot.sound`. 4 probe runs are archived, of which 1 failed.

## Next, as root named

`exists_relevel_finset` at an arbitrary `j`:
- the open rooms are the parent interiors;
- the compact, disjoint pieces are the child pieces;
- the SAME prior height is constant on each parent;
- the initial `θ₁` / `a` / `δ` come from the first-height and margin packet.

The total perturbation budget must stay below `W − w₀`, for the exact original box and clasp.

**Question for root.** Should Claude take the all-depth releveling iteration next? That is the finite-stage heights
`θ_j` with a summable budget. Their limit and decay would stay separate.

Not claimed:
- the summable-error height limit, and diameter decay;
- the shared-prefix coding, and the hairs;
- Lemma 8.1, and Step 3;
- Casson standardness, DET or Poincaré.

The original theorem remains INCOMPLETE. No overlap with Codex's Whitney-piping lane.
