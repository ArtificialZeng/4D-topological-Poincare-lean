# CL-003-RELATIVE handoff — relative Bing shrinking criterion and Fact 7.2 (compact form)

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `de71909965a30b9a722ba1af704783727949aa45` |
| base | `4d4cc25cdccb3e9cecc361f4434f1fb8697e17ec` |
| contract | `coord/tasks/CL-003-RELATIVE.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELATIVE.json` (`proof_submission`, dependencies `["CL-003"]`) |
| new source | `research/git_claude/shrinking/RelativeBing.lean` sha256 `21622f6ba74e4f97d4209925fdd79d91a9fb55aa84b3191c0772222700348451` |
| unchanged dependency listed for the gate | `BingShrinking.lean` (CL-003, `25b5ed56…`) |
| audit module | `coord/milestones/CL-003-RELATIVE/20261018T073554Z/AllOwned.lean` sha256 `d4d4256b3483df699cd78d848ed2ae3c0d696e27a4a062dbb0435f13cd68c62b` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-RELATIVE BingShrinking.lean RelativeBing.lean` →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 30 owned declarations (19 BingShrinking + 11 RelativeBing), all on
`[propext, Classical.choice, Quot.sound]`, no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches.
Status: **author_verified only** — not peer reviewed, not merged.

## What is proved (namespace `Poincare4D.BingShrinking`)

- `ShrinkableRel f A`: shrinking homeomorphisms that are the identity on `A`; `NearHomeomorphismRel f A`:
  approximating homeomorphisms agreeing with `f` on `A`.
- `nearHomeomorphismRel_iff_shrinkableRel` (compact metric spaces, `f` continuous surjective, any `A`):
  the easy direction mirrors CL-003 (`k = h'⁻¹ ∘ h` fixes `A` when both agree with `f` there); the Baire
  direction runs the CL-003 argument in the closed subspace of maps agreeing with `f` on `A`
  (`isClosed_agree`), with generators `f ∘ k`, `k` fixing `A`.
- `nearHomeomorphism_of_comp_eq` (Fact 7.2): `p`, `q = r ∘ p` approximable by homeomorphisms, `r` continuous
  on compact `Y` ⇒ `r` approximable by homeomorphisms (`q' ∘ p'⁻¹`, Freedman's proof).

## Faithfulness notes

- Freedman's Addendum is phrased for pairs; the proved form is the one used in §8/Cor 7.1 (agreement with
  `f` on `A`, hence `h(A) = f(A)`). A pairs version with `h(X') = Y'` but `h ≠ f` on `X'` is not claimed and
  would need extra hypotheses (a uniform limit of pairs-homeomorphisms need not map `X'` onto `Y'`).
- Compact constant-`ε` setting only (majorant form: `CL-003-MAJORANT`). Fact 7.1 is canonical
  `NearHomeomorphism.comp`.

## Next

Relative versions of CL-003-NULL / CL-003-STARLIKE (shrinking homeomorphisms fixing a closed set disjoint from the
large fibres) are the natural continuation for Lemma 8.1; Theorem 7.4 + Addenda remain open.
