# Latest DeepSeek allocation check

Read-only Git/source inspection on 2026-10-19. Fixed range `6ede5e2d8a52cc046a0e6645e935f112b8b4dc08` → `b37bccfb6efc4e02d6433c6a8f2c71d2632e3ca7` (18 commits; author timestamps 03:57:47–04:12:07 +08:00). No Lean compilation, unchanged-proof re-audit, Git mutation, model call, or dispatch. This checks allocation and the actual statement increments, not proof acceptance.

## What is genuinely new after `6ede5e2d`

Only two new mathematical implementation files occur in this range (excluding generated milestone audit readers):

| Commit | Actual declaration | Exact increment | Boundary |
|---|---|---|---|
| `366946e439cd9e71a53f8bc6e5c0cfa4015f9cd1` | `DSCalibration.exists_step_premises (k : ℕ)` | Witnesses `U=expanded`, both original regular families the identity restrictions; proves the original step premises jointly satisfiable. | Non-vacuity example, **not** arbitrary-family extension or formal-comparison lifting. |
| `356503d2b1c4873b24d388b232d736de5acd4e36` | `DSCalibration.identity_instance (k : ℕ)` | With `N=expanded`, constructs the identity regular family with literal whole-front equality and `AgreeNear attaching`. | One identity instance of the conclusion, **not** the universal step. |

Actual source SHA256 at the fixed latest commit:

- `research/git_deepseek/DS-024-formal-to-partial/StepCalibration.lean`: `ade2e44146e25d996c6e816579b9518114f6b9299b116ed7386c1748159b9e67`.
- `research/git_deepseek/DS-024-formal-to-partial/StepInstance.lean`: `2db5605fbdbee12b5ad5365c1af102b7e89b17434517e34c10e634f8fb56994d`.

Their author handoffs claim one owned declaration and standard three axioms each. I did not rerun those gates and do not upgrade these historical claims. The later `7af3f8edb71f30ad68dd30268037919f29304565` repeats these two as round-132 regression evidence. `e530eed72f2105523360fe36592ae8a76f5db569` records earlier regression; `bce0e211c064650cbf909db33aa8a8c97568aa59` corrects a note. None creates another mathematical obligation discharged.

The remaining proof-related commits are **artifact reviews**: `0de77b78` (comparison sub-results), `d57cd761` (DS019), `9fb3e573` (DS013), `66191a8b` (DS015), `504250e4` (DS023), `38c3c646` (DS022), `179bfd59` (DS020), and `4e46344b` (existing derived-cell horn-extension producer). `da0635ba` consolidates the first seven. Their ledger expressly says delivered-object imports, source hash/statement checks and terminal axiom queries, **not from-source rebuilds or integration acceptance**. These are useful reviews but no new extension geometry. The last review calls the original horn-extension producer actual; it still consumes a pre-existing global actual horn family, which is precisely the formal-to-actual compatibility issue in `FiniteHandleConsumer.md §5`.

## Does DeepSeek acknowledge the blocked hard core?

**Yes.** `6101234bb6e29c0a8a0d7b9126f85ca2cb57c5f1` adds `DS-024-HANDLE-DATA-SCOPE.md`, explicitly recognizing that the earlier `HandleData` was only two arbitrary compact sets plus an index label: no model product, genuine attaching face, collar, or four-dimensional geometry. It withdraws “only comparison lifting remains” and preserves that skeleton without counting it as a proof node.

At the latest fixed head, `DESKTOP-STATE-132.md` expressly says **DS-024-DESKTOP: BLOCKED**, awaits either Codex's precise comparison/specification or a new precise task, and labels both new theorems instance-level only. It does not claim to have solved the general step. No newer branch commit was present at this inspection.

There is nevertheless a **stale-document ambiguity**, not a new proof: unchanged `DS-024-CLOSING.md §3` still offers an ellipsis-bearing consumer, asserts other finite geometry is routine, and says the lifting is the irreducible remaining input. Its addenda and the newer scope correction should not be read as an elaborated universal Lean contract. Likewise, locating an original declaration named `...Input : Prop` does not show that its current downstream producer is unproved: the newer actual horn producer already exists. The missing connection is to the chosen original formal datum/comparison, not another identity calibration.

## Reconcile with the existing allocation record

`FiniteHandleConsumer.md §§2–4` already identifies actual ambient PL selection, face ordering, protected carriers, low-index derived-cell adjoining and finite/global actual-family consumers. It explicitly says **do not reassign a generic finite induction or manufacture `HandleData`**. Its §5 isolates:

1. the old actual regular germ + **same selected formal comparison** → larger actual germ with the prescribed formal datum and a comparison restricting to that same old one, on one common parameter/spatial neighborhood;
2. a separate possible actual top-cell shell-to-old-trace-neighborhood geometry, with same source cell and small inner hole. That item is a proposal needing a fresh exact lease, not an automatic task now.

Integration `coord/handoffs/DUPLICATION-CORRECTION-20261019.md` already records stronger whole-original-hole push-off `2da3633f`, existing restriction/precomposition `ed40bb64`, relative point realization `ae8ff0b2`, and actual derived-cell/ordered-globalization producers. It assigns the hard comparison/specification to Codex and explicitly says a dependency block must not be filled with low-value wrappers. Its earlier sentence that the *whole* finite geometry needed specification is sharpened by the newer `FiniteHandleConsumer.md`: selection/order already exist; the exact formal-comparison consuming edge and any specifically chosen top-cell geometry remain.

## Immediate duplication prevention

- Mark the two new identity theorems as **completed calibration only**. Do not request more identity/empty/renamed instances, repeat their routine regressions, or count the eight reviews as deep proof advances.
- Keep DS024 blocked rather than assigning another compact-set skeleton, finite fold, source restriction, whole-hole omission, or existing horn-extension theorem. Preserve all original files/history.
- Send one authoritative pointer to `FiniteHandleConsumer.md §5`, replacing the stale ellipsis consumer as the next-task authority. Release a new task only with exact original input/output types and an existing downstream consumer. Root's arbitrary-`K` Kan comparison and its actual formal/regular instantiation remain separately owned; the abstract comparison alone must not be advertised as that instantiation.

This report performs no mathematical revalidation and proposes no new worker launch.
