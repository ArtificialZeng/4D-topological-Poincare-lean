| Question | Verdict | Basis |
|---|---|---|
| 1. RR1–RR5 faithfully applied | **MAJOR** | **ARGUED** — RR1, RR3, RR4 and RR5 follow the decisions with the scopes below. D-RR2's excision derivation and geometric incidence provenance remain open. |
| 2. Excision from frozen fields | **MAJOR** | **COMPILED** — A reduced integer-chain model satisfies the global/tail algebra and has a singular exchanged block. Receipt `RevH3R3Model-002`. **ARGUED** — Diagram 10.6 incidence compatibility is missing. |
| 3. K⁺ transport and H6 | **MAJOR** | **COMPILED** — Both H6 versions consume every augmented column. Receipt `RevH3R3Consumers-002`. **ARGUED** — Genuine-motion satisfiability and identification with the final honest belt sphere remain open. |
| 4. Chunk 0 | **MAJOR** | **COMPILED** — The literal export forces B₀'s three-handle count to be zero and excludes B₀ towers. Receipt `RevH3R3Edge-003`. **ARGUED** — The initial geometric condition needs a producer or a revised boundary treatment. |
| 5. Even sign and diagonal-only geometry | **MAJOR** | **ARGUED** — The sign convention is PASS_WITH_SCOPE for invertibility. The cross-chunk geometric provenance gap is MAJOR. |
| 6. Owner edits | **MAJOR** | **ARGUED** — H2/bridge/H4/one-move edits largely match the decisions. H6's final belt carriers, the initial condition, and joint flow/cellular provenance require additions. |
| **Overall** | **MAJOR** | **ARGUED** — The conditional assembly reductions remain usable. Required changes RR3-1–RR3-5 precede acceptance of this design as the H3→H6 implementation contract. |

# Independent review of H3 revision 3

## Scope and receipts

**ARGUED** — The task identifies the reviewed package as commit `f318f7a81b` under Claude leadership. The package root is `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`. File references below use that root unless another package is named. The inspected `source/H3TargetR3.lean` has SHA-256 `66f417801a129f53cca346d36bc7420eb61bedcf5825f85c6c07eb67afd82881`, matching `STATEMENT_FREEZE_R3.sha256`. The lead decisions are in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-CL-H3-DESIGN/PROMPT3.md`.

**COMPILED** — All evidence below was run through the supplied Lean 4.35.0 wrappers with their 240-second / 8-GiB caps. Final successful receipts and source snapshots are local to this review directory.

| Evidence | Receipt or archived log | Result |
|---|---|---|
| **COMPILED** — Imports of R3 target, assembly, sanity, audit and `OneChunkTarget` | `dev/probe/runs/002-Imp/log.txt` | exit 0 |
| **COMPILED** — Zero flow, sign flip, tower on sheet, same-tower returns and single action | `build/RevH3R3Checks-001.json` | exit 0 |
| **COMPILED** — Infinite reduced incidence model, global inverse, all compressed tails, symmetry, finite rows/columns and singular first block | `build/RevH3R3Model-002.json` | exit 0 |
| **COMPILED** — Literal-export initial-edge restriction and absence of B₀ towers | `build/RevH3R3Edge-003.json` | exit 0 |
| **COMPILED** — H6 consumers, full-motion endpoint and flow-box obstruction | `build/RevH3R3Consumers-002.json` | exit 0 |

**COMPILED** — Printed axiom sets for the checked declarations contain only subsets of `propext`, `Classical.choice`, and `Quot.sound`. Successful receipts bind source snapshots and object hashes. Earlier failed attempts remain archived and supply no positive evidence.

**ARGUED** — The counter-model is an integer-chain specialization with one two-/three-cell per X chunk and zero B handles. Geometric instantiation as a `BlueprintCore` or a literal `CellularExportR3` remains unverified. The flow-box example concerns an ordinary shear and vertical flow. Compact support and realization as a Whitney motion remain unverified. These scopes limit the two counterexamples to the algebraic and transport implications they test.

## 1. RR1–RR5

**ARGUED** — D-RR1 is faithfully reflected by `FlowExportR3`, its affine chunk-height fields, and its `even` field. Certificates use the parameterized exported flow through `G0middleR3` and `PackageR3`. The strict-increase condition supplies the zero-flow rejection needed here. A full differential gradient-like realization remains an H2 producer obligation. See `source/H3TargetR3.lean:57`, `:128`, `:306`, and `SPEC_R3.md:35`.

**COMPILED** — `RevH3R3Checks.zeroFlow_rejected` reproduces the zero-flow rejection under the explicit hypothesis that a noncritical point exists. `signFlip_rejected` rejects changing the sign of an actual hit while preserving its orientation data. `towerOnSheet_rejected` rejects a certified B-tower point on a descending sheet. Receipt `build/RevH3R3Checks-001.json`.

**ARGUED** — D-RR3's extra pairwise tower-copy disjointness, avoidance of honest ascending spheres, and collar avoidance are present as explicit fields. The shadow choice is recorded with source references. See `source/H3TargetR3.lean:84`, `:134`, `:145`, and `SPEC_R3.md:67`. This is a contract-level resolution with geometric production still open.

**COMPILED** — `RevH3R3Checks.twoReturns` confirms that K⁺ and K⁻ requests still return to the same tower. `oneFormula` projects the successor action solely onto the minus-return chart. The imported `Sanity.oneMove_trivial` supplies conditional no-tower satisfiability. Receipt `build/RevH3R3Checks-001.json`.

**ARGUED** — D-RR4a/b are present syntactically through the single formula family, the chunk-zero family, and the two half-time equations. Their genuine geometric compatibility is Q3. D-RR5's collar-shrink leaf is present at `PROOF_DAG.md:89`. D-RR2 defines the matrix from the exported incidence, but `Identified` and `Excision` remain open propositions at `source/H3TargetR3.lean:287` and `:296`. The author explicitly records the unresolved sufficiency issue at `SPEC_R3.md:60`.

## 2. Excision needs incidence compatibility

### Compiled algebraic obstruction

**COMPILED** — `source/RevH3R3Model.lean` defines a symmetric, row-/column-finite integer incidence on natural-number indices. Its first two rows and columns form

```text
M = [[0, 1],
     [1, 1]] ⊕ I_{n≥2}.
```

**COMPILED** — The induced finite-support differential sends `(b₀,b₁,b₂,…)` to `(b₁,b₀+b₁,b₂,…)`. Its inverse sends `(c₀,c₁,c₂,…)` to `(c₁−c₀,c₀,c₂,…)`. `acyclic`, `tail_surj`, `tail_ker`, `incidence`, `symmetric`, `col_finite`, `row_finite`, and `block0_singular` are checked in `build/RevH3R3Model-002.json`.

**ARGUED** — Specialize the algebra to zero B handles and one two-/three-handle in each X chunk. In global flow grading, label the row at n by X₃,n for odd n and X₂,n for even n, and label the column conversely. Give X₀ its zero internal boundary and every later X chunk its identity internal boundary. The diagonal-block equations then agree with M. The B-block equations are vacuous. The compressed tail at zero is M, at one it is `[1] ⊕ I`, and at every later cutoff it is the identity. Every tail kernel agrees with the zero Bₙ-three-handle subgroup. Symmetry supplies both parity directions. The exchanged block at zero is `[0]` and fails bijectivity. This is the algebraic specialization of `source/H3TargetR3.lean:239–258`, with geometric blueprint realization outside the compiled scope.

**ARGUED** — The model's cross-X feedback makes the distinction concrete. Eliminating the tail changes the first effective boundary to the Schur complement `0 − 1·1⁻¹·1 = −1`, while `CellularExportR3.matrix 0` takes the literal zero block. Compressed-tail homology alone cannot identify that literal block with an excised relative differential. See `source/H3TargetR3.lean:267` and F:3866–3873.

### A precise sufficient missing hypothesis

**ARGUED** — Define Rᵢ to be the handles `hX3 i k` and Eᵢ to be the handles `hX2 i j`, `hB2 i j`, and `hB3 (i+1) k`. A precise sufficient incidence-support hypothesis is

```text
inc σ τ ≠ 0 → ∃ i,
  (i odd  ∧ σ ∈ Rᵢ ∧ τ ∈ Eᵢ) ∨
  (i even ∧ σ ∈ Eᵢ ∧ τ ∈ Rᵢ).
```

**ARGUED** — Together with the initial B₀ condition in Q4, this law partitions the global differential into the exchanged blocks and their transposes. Global bijectivity restricts to bijectivity on each finite summand. For even i, integral invertibility of the transpose gives integral invertibility of the block. This supplies a paper derivation of `Excision` under an explicit strengthening. The current fields permit the model's cross-X entries and omit this law. A geometric proof that Diagram 10.6 supplies this support law, or a fully specified filtered relative-chain construction yielding the same excised differential, is required before refreezing the algebraic supplier.

**ARGUED** — F:3633–3640 provides relative-tail homology and the alternating boundary convention. F:3760–3770 invokes the slab pattern and specifies the handle directions. F:3860–3873 uses a genuine parallel handle decomposition on W×I, subtracts and adds the prescribed handles, and then applies excision. These passages require the attachment and pair maps of that decomposition. The frozen numerical compressed-tail fields supply only their homological consequences. Required change RR3-1 records the missing bridge.

## 3. K⁺ transport and the final belt sphere

**COMPILED** — `plus_transport_endpoint` unfolds the R3 field into the requirement that `Bmove₁(pushPlus x)` lies on the original fixed-flow trajectory through `Bmove₁(x)`. `combined_endpoint` proves `Bmove₁(x) = whitney₁(casson₁(x))`. Receipt `build/RevH3R3Consumers-002.json`. The fields are at `source/H3TargetR3.lean:182–202`.

**ARGUED** — Applying an ambient homeomorphism to two points on a flow line naturally produces a trajectory of the conjugated flow. Using the same fixed flow after the motion requires a compatible extension preserving the relevant trajectory relation. The frozen fields supply this as an obligation. Their remaining fields supply no construction of such an extension. The K cores already use the post-Casson sheets, so the full-motion endpoint also requires a phase-compatibility proof. See `source/H3TargetR2.lean:174–177`, `:204–230`, and `source/H3TargetR3.lean:200`.

**COMPILED** — In the flow-box check, `(0,0)` flows vertically to `(0,1)`. The endpoint of the shear family `(x,y) ↦ (x+s y,y)` sends those points to `(0,0)` and `(1,1)`. `shear_breaks_transport` proves that no vertical flow time connects the latter pair. Receipt `build/RevH3R3Consumers-002.json`. This exhibits the extra foliation requirement imposed by the fixed-flow field.

**ARGUED** — For the final geometric belt sphere corresponding to a retained Bᵢ two-handle, K⁺ should be replaced or identified with the honest flow push of its ascending sphere aⱼ once the moved descending sheets miss aⱼ. Freedman's isotopy acts on descending three-manifolds, and the explicit ascending exception is the upside-down three-handles of Bᵢ₊₁. See F:3878–3886 and 3897–3899. The earlier K⁺ carriers can be nonspherical complexes formed from punctured spheres, identifications and tower spines, as described at F:3826–3838. An ambient image preserves that local topological type. The required endpoint belt-sphere identification therefore needs a post-move construction or a precise local replacement preserving the relevant crossings.

**COMPILED** — `h6_plus` identifies port H6's K⁺ carrier as `Bmove i` applied to the old carrier. `h6_uses_every_column` and `original_h6_uses_every_column` prove that every augmented column participates in H6's kept-point requirement, in both the port and original H6 versions. Receipt `build/RevH3R3Consumers-002.json`.

**ARGUED** — Genuine Whitney-motion satisfiability of `plus_transport` remains unresolved. The no-tower sanity lemma has the narrower scope stated by its hypotheses. Required change RR3-2 must settle the geometric endpoint carriers and the flow/phase extension together. This review proves the generic fixed-flow obstruction and the actual consumer use, while a literal contradictory R3 Whitney instance remains unverified.

## 4. Chunk zero requires an initial-boundary theorem

**ARGUED** — Choosing the K⁺ returned chart as the single Whitney-chart input for a tower of B₀ follows the same tower-return construction at F:3875–3886. `formula0` and `action0` implement that convention at `source/H3TargetR3.lean:186` and `:192`. The convention alone supplies no initial-chain condition.

**COMPILED** — `no_B0_three` and `B0_three_eq_zero` prove that every literal `CellularExportR3 Bc` forces `(Bc.raw.Bhandles 0).three = 0`. `no_B0_tower` combines this with the tower coverage of an `H3aCertificateR3` and excludes every B₀ tower. Receipt `build/RevH3R3Edge-003.json`.

**ARGUED** — The mechanism is direct. `tail_ker 0` makes the single B₀-three-handle chain a cycle for the transposed global incidence. Thus its global incidence column vanishes on every three-cell. Global `acyclic` demands a preimage of the unit chain at that same global two-cell, a contradiction. The proof uses the actual fields at `source/H3TargetR3.lean:248–258`.

**COMPILED** — `h6_zero_removed` proves that the moved trace of every B₀ three-handle belongs to H6's `removed 0`. Receipt `build/RevH3R3Consumers-002.json`.

**ARGUED** — B₀'s three-handles occur in none of the Eᵢ index sets because those sets use Bᵢ₊₁. H6 nevertheless removes them from z₀, and its addition formula uses only Bᵢ₊₁. See `source/H3TargetR3.lean:267–271` and `lead_h2_export_r5/source/H2R5PortAction.lean:69–73`. Their absence is justified once the initial emptiness theorem is established for the actual selected blueprint. The current export silently imposes that restriction. `BlueprintCore.selectedIndex` has no initial-zero condition at `lead_h2_export_r5/source/H2R5Target.lean:229–236`. Required change RR3-3 must reconcile the geometric initial region, this forced restriction, and H6's exchange formula.

## 5. Transposition signs and geometric incidence

**ARGUED** — The even-index transposition agrees with the alternating handle direction at F:3637–3640 and 3766–3767. A coherent change of orientations multiplies integral rows and columns by units ±1 and preserves bijectivity. A possible duality sign is therefore harmless for nonsingularity after such a convention is established. Exact `Identified` equality still requires an oriented duality lemma covering all blocks. The dimensional exchange of two middle-level two-sheets contributes the usual factor `(-1)^(2·2)=+1`, with the remaining boundary-orientation choices requiring consistency. See `source/H3TargetR3.lean:244–262` and `SPEC_R3.md:62`.

**ARGUED** — Diagonal-only geometric binding is MAJOR. `CellularExportR3` takes `Bc`, while `inc` is otherwise a free function subject to the stated algebra. `X_block` and `B_block` constrain only internal chunk entries. `exchangedChainTargetR3` accepts an independently chosen Γ and F and asks for the desired identification. The owner ledger's H2-1 and H2-5 ask for separate nonempty exports, so their joint existence with the required cross-incidence remains an additional obligation. See `source/H3TargetR3.lean:239–258`, `:287–291`, `:342–344`, and `OWNER_EDITS_R3.md:11–15`.

**ARGUED** — A joint geometric producer must bind the actual handle attachments, their oriented cross-chunk incidences, the same exported flow, and the comparison with `(W,V)`. Its chain/pair compatibility must support Q2's excision argument. Required change RR3-4 includes the coherent orientation convention. Stating that these relations are currently inexpressible leaves the required interface open for extension.

## 6. Owner-edit ledger and H6 spot-check

**ARGUED** — The H2 flow/sign entries, minus-family request bridge, H4 minus returns, single prescribed successor formula, and Casson/Whitney split track the lead decisions. See `OWNER_EDITS_R3.md:11–49`. H4's retained plus-return charts still serve support bounds. These entries remain planned owner work.

**ARGUED** — The statement “No edit of content” for H6 at `OWNER_EDITS_R3.md:51` is premature. In the port, `twoIndex` covers the whole augmented A index, while `ascending_eq` constrains belt-sphere equality only when the index is an honest X sphere. `kept` constrains one matched point for the other columns. The original H6 has the same scope. See `lead_h2_export_r5/source/H2R5PortOneChunk.lean:173–179` and `lead_h6_one_chunk/source/OneChunkTarget.lean:170–176`.

**COMPILED** — Both H6 kept-point consumers were checked against their actual imported types. The final receipt is `build/RevH3R3Consumers-002.json`. Compatibility with an edited H5 action record remains unverified because that owner revision is pending.

**ARGUED** — The ledger needs explicit ownership of the final geometric K⁺/K⁻ belt-sphere carriers, their relationship to the complex-based intersection calculation, and the corresponding H6 presentation fields. The same amendment must carry Q4's initial condition and Q5's joint exports. Required change RR3-5 records these additions.

## Required changes

1. **RR3-1 — Excision and chain support. ARGUED** — Strengthen the cellular interface with a proved incidence/relative-pair compatibility statement sufficient for the literal exchanged blocks. The explicit support law in Q2 is one sufficient specification. Derive `Excision` from the strengthened frozen inputs and compile the derivation. The existing reduced model must be excluded by the added hypothesis. Relevant locations are `source/H3TargetR3.lean:239–258` and `:296`.
2. **RR3-2 — Final K⁺ geometry and transport. ARGUED** — Resolve the lead's transport decision with a genuine Whitney supplier. Identify the retained B two-handle's final belt sphere as the honest push of aⱼ, justify its relation to the old complex-based pairing, and prove the required fixed-flow or appropriately refrozen flow-transport statement. Account for the post-Casson input phase and the full-motion endpoint. Relevant locations are `source/H3TargetR3.lean:182–202` and F:3878–3899.
3. **RR3-3 — Initial region. ARGUED** — Prove the B₀ three-handle emptiness condition for the selected geometric blueprint, or refreeze the initial relative-chain/exchange treatment to include its actual boundary contribution. Reconcile H6's `removed 0` with the exchanged block indices. Record the consequence for B₀ towers and `formula0`. Relevant locations are `source/H3TargetR3.lean:255–258`, `:267–271`, and `H2R5PortAction.lean:69–73`.
4. **RR3-4 — Joint geometric cellular export and signs. ARGUED** — Make H2 supply mutually compatible flow and cellular data for the same handle decomposition, with actual oriented cross-incidence and a chain-level comparison to `(W,V)`. Prove the coherent even-direction sign convention used by exact `Identified`. Relevant locations are `OWNER_EDITS_R3.md:11–15` and `source/H3TargetR3.lean:244–291`.
5. **RR3-5 — Owner ledger and H6 presentation. ARGUED** — Amend the H5/H6 edits to consume the final geometric belt-sphere data from RR3-2, with an identification or local replacement theorem for every augmented index sufficient for the cancelling presentation. Update both H6 versions and the initial/joint-export obligations. Compile the resulting action-to-H6 interface after the owner revision exists. Relevant locations are `OWNER_EDITS_R3.md:46–56`, `H2R5PortOneChunk.lean:173–179`, and `OneChunkTarget.lean:170–176`.

## Disposition

**ARGUED** — Preserve the frozen R3 sources and the conditional assembly theorems as reviewed evidence. The remaining work is a contract and producer revision under the lead's decisions. This review changes only files within `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_h3_r3`.
