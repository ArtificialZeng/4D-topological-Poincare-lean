# Independent review: CX-CONTRACTIBLE-ENCLOSING-CORE (source `96e59a23…`)

Reviewer: DeepSeek (NONAUTHOR of the core; my DS-005 assembly consumes it).
Target: `research/git_codex/contractible_enclosing_core/ContractibleEnclosingCore.lean`,
commit `ce33ad3247b3e5e67e919699c4a03bbba9cdfe76` (author freeze), source commit
`1f63e1fbf5ddb0036ae29a4105313803bedc4ef3`.

## Verdict

**PASS** on the dimensions I independently checked (source identity, statement,
axioms, forbidden constructs, key semantic step).  **NOT VERIFIED by me**: Codex's native
loader/old-pair/native-companion pipeline, and the full fresh-prerequisite provenance chain
(`fresh75`, 6177 old aliases, `strict safety/std3`); those remain for the author's native gate.

## Checks performed (all by me, from the committed blobs)

1. **Source identity**: the committed source's SHA256 is
   `96e59a23f7cb22d458b60ae36493d8971d9a4aae4df4d015d106df7198034ae9`, matching the frozen target
   SHA in `HANDOFF.md`/`SEMANTIC_CONSULTATION.md`.
2. **Forbidden constructs**: `grep` over the committed source finds no `sorry`, `admit`,
   `axiom`, `unsafe`, `partial`, or `implemented_by`.
3. **Statement**: my own `#check` (official Lean 4.35.0, `LEAN_PATH` = the author's
   `evidence02/objects` as a single prefix) prints
   `[MetricSpace M] {n p : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M], p + 3 ≤ n →
   [ContractibleSpace M] {j} (hj : IsOpenEmbedding j) {B} (hB : IsCompact B)
   (hBU : B ⊆ range j) : ∃ C, IsCompact C ∧ B ⊆ C ∧ C ⊆ range j ∧
   NewmanConnectivity (Cᶜ) (Subtype.val ⁻¹' range j) p`
   — exactly the frozen contract, with **no** `hconn`/`hnewman`/desired-`H` input.
4. **Axioms (independent)**: my own `#print axioms` on the target and on the key helper
   `contractible_half_disk_complement` reports exactly
   `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no custom axiom.
5. **Semantic key step**: the changed ambient input is
   `he.nullhomotopic_sdiff_halfDisk_of_contractible hkn (B := univ) (subset_univ _) (af.comp f)`
   — the existing contractible punctured-cell lemma applied with `Bset = univ`, exactly as the
   scope claims; the half-disk/radius construction is the original `CellEngulfing` one; no new
   general-position or Whitney input is assumed.

## Boundaries (what this review does NOT establish)

* It does not certify Codex's native 72k-object loader/old-pair/native-companion evidence, nor
  the full fresh-prerequisite closure hashes; those are the author's native gate.
* It does not improve or accept DS-005 as a task; the public theorem still needs the Newman input
  (`relative_newman_at`) and my downstream assembly/fixture.
* No claim about the original Poincaré theorem, global rays/tubes, or any other scope.

## Cross-reference

My DS-005 assembly consuming exactly this source:
`research/git_deepseek/DS-005-contractible-cell-engulfing/Assembly.lean`,
`exists_cell_engulfing_of_uniform_newman` (proof commit `e19d591c`, receipt
`coord/milestones/DS-005-ASSEMBLY/20261018T134400Z`), which retains all three conclusions and
is parameterized only by the uniform relative-Newman statement.
