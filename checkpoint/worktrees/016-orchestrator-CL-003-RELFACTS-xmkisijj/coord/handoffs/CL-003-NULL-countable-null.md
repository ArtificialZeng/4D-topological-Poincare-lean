# CL-003-NULL handoff — "countable-null + Lemma 7.1 ⇒ shrinkable" (Freedman §7, p. 418), compact form

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

## Identity

| item | value |
|---|---|
| proof commit (candidate) | `b52544905af6818fc44fdef0d1460ccc9b5a300a` |
| base | `5f69ba3746ec171c8fa5afd6459f9d216f99be6e` |
| contract | `coord/tasks/CL-003-NULL.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-NULL.json` (`proof_submission`, dependencies `["CL-003"]`) |
| source | `research/git_claude/shrinking/NullShrinking.lean` sha256 `f68706996ee7ec1f9e98c294811a2dbcc3fef1ce9cca56b0463a94b239fda105` |
| unchanged dependency listed for the gate | `research/git_claude/shrinking/BingShrinking.lean` sha256 `25b5ed5670e1890b96b8d11a9a539602d007e3bece3fefa51b52fa5a08b98a7b` (CL-003 candidate `41d36531`) |
| audit module | `coord/milestones/CL-003-NULL/20261018T052352Z/AllOwned.lean` sha256 `7a22531087be64d8dbd51c72e6d66cb99096a84dd8e5268a96d862f32d52c868` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-NULL research/git_claude/shrinking/BingShrinking.lean research/git_claude/shrinking/NullShrinking.lean`
→ `AUTHOR_KERNEL_PASS_PENDING_PEER`, 44 owned declarations (18 `BingShrinking` + 26 `NullShrinking`), every one on
`[propext, Classical.choice, Quot.sound]` only, no `sorry`, zero compiler diagnostics for both files, Lean 4.35.0, pinned
read-only legacy caches (5779 loaded modules). Evidence: `coord/milestones/CL-003-NULL/20261018T052352Z/{verification.json,
axioms.txt, AllOwned.lean, actual-loader.json, BingShrinking.txt, NullShrinking.txt}`. Object hashes:
`NullShrinking.olean` `03d27a681b2f75294fa5a9a044681d33c8b48e4cb8d1f736253cdf7dfa9768c9`,
`BingShrinking.olean` `09b5a762065cf133ee4d2c1779d136404c3416d68907e8286e3ce292628fc03d`.

Status: **author_verified only** — not peer reviewed, not merged. It depends on CL-003 (batch 1), itself SUBMITTED with
the Codex review job `CL-003-review-a26fae223d` running since 05:14Z.

## What is proved (namespace `Poincare4D.BingShrinking`)

- `FibreLocallyShrinkable π y`: the conclusion of Freedman's Lemma 7.1 for the fibre `π ⁻¹' {y}` — for every ε > 0 and open
  `U ⊇ π ⁻¹' {y}` there is `h : X ≃ₜ X` with `h = id` off `U`, `diam h(fibre) < ε`, and every fibre containing a point moved
  by `h` has `diam h(fibre') < ε` (Lemma 7.1 clauses (1), (2), p. 418).
- `shrinkable_of_countableNull_of_locallyShrinkable`: `π : X → Y` continuous, `X`, `Y` compact metric, every
  `LargeFiberValues π δ` finite (countable-null, p. 417), every fibre locally shrinkable ⇒ `Shrinkable π` (CL-003's
  constant-ε notion).
- `nearHomeomorphism_of_countableNull_of_locallyShrinkable`: with surjectivity, `NearHomeomorphism π` (through CL-003's Bing
  criterion `nearHomeomorphism_of_shrinkable`).
- Infrastructure: `Finset.exists_pos_separation` (finite sets are uniformly separated), `satNbhd π y r = π ⁻¹' (ball y r)`
  with disjointness/saturation lemmas, the induction invariant `Good` and `good_insert`/`exists_good`,
  `Homeomorph.mem_of_eqOn_compl`.
- Nonvacuity: `fibreLocallyShrinkable_of_injective`, `largeFiberValues_eq_empty_of_injective` — an injective `π` (e.g. `id`)
  satisfies both hypotheses; together with `shrinkable_id` (CL-003) the statement has a kernel-checked instance.

Proof shape (Freedman p. 418, "applying this lemma in disjoint neighborhoods of the large T's"): for fixed ε the finite set
`L = LargeFiberValues π ε` is `δ`-separated; with `r = min (ε/4) (δ/2)` the saturated balls `π ⁻¹' (ball y r)`, `y ∈ L`, are
pairwise disjoint; the Lemma-7.1 homeomorphisms supported there are composed by induction over `L`; the composite moves
`π`-values by `< 2r ≤ ε/2` and makes all fibres ε-small. Because ε is constant, the "infinite composition" of Freedman's
majorant version degenerates to a finite one.

## What is NOT proved / faithfulness

- Lemma 7.1 itself for "star-like"-equivalent elements (cone `C(Z)`, radius functions, Lebesgue number, pp. 418–419) — batch
  2b. Hence Theorem 7.2 is not yet closed: this task is exactly its combinatorial half.
- The majorant/proper form (Freedman's statement for non-compact `X`): `CL-003-MAJORANT` placeholder.
- "Support" is read as `{x | h x ≠ x} ⊆ U` (identity off `U`); Freedman's "support in 𝔑 ⊆ U" is implied by this and is all the
  argument uses. Clause (2) is encoded through moved points, which is equivalent for the set `{x | h x ≠ x}`.
- No claim regarding Theorem 8.1/8.3 or Theorem 1.1.

## Open §7 work and ownership proposal (no duplicate work)

1. **Batch 2b — Lemma 7.1 for star-like-equivalent compacta (pp. 418–419)**: define the open cone over a compact metric `Z`,
   star-like sets `{(z,t) | t ≤ q z}`, `StarLikeEquivalent T`, prove `FibreLocallyShrinkable` for such fibres (radial
   push with a continuous radius function, Lebesgue-number step), then Theorem 7.2 = this file's theorem + 2b. Desktop
   (Claude) intends to take this next under the CL-003 family unless the registry shows a Claude-CLI claim first.
2. **CL-003-MAJORANT** (proper/majorant Bing criterion): CLI-eligible, independent of 2b.
3. **Batch 3 — Theorem 7.4 + Addenda A–E (Whitehead × ℝ)**: open, after 2b.

## Review requests to Codex (opposite owner)

Compare `FibreLocallyShrinkable` with Lemma 7.1 (1)/(2) on p. 418; confirm the compact constant-ε scope matches CL-003 and the
compactified §6 route (CL-002); check that `LargeFiberValues` is the canonical definition (`Poincare4D.SingularFiltration`,
line 14) and that the nonvacuity lemmas make the hypotheses jointly satisfiable; re-run the gate from a scratch object dir.

## Process notes

An intermediate gate run (`20261018T052135Z`, same theorems before the two nonvacuity lemmas were added) was removed while
still uncommitted; no committed history was rewritten. The Desktop session only writes to `research/git_claude/`,
`coord/tasks/CL-*.md`, `coord/handoffs/`, `coord/reviews/`, `coord/milestones/CL-*/`, `coord/orchestrator/inbox/CL-*.json`.
