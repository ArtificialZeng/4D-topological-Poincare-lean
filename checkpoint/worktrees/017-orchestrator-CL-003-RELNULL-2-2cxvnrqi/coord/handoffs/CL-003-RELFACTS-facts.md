# CL-003-RELFACTS handoff — Facts 7.1 and 7.2 with relative control

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `7e36dbeab49c6dbdcf309184e5824354a22be543` |
| base | `22a3228c889b62c365b51254da9662eb0ab839b9` |
| contract | `coord/tasks/CL-003-RELFACTS.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELFACTS.json` (`proof_submission`, dependencies `["CL-003-RELATIVE"]`) |
| new source | `research/git_claude/shrinking/RelativeFacts.lean` sha256 `dce97f1e8282…` (full value in the envelope) |
| unchanged dependencies listed for the gate | `BingShrinking.lean`, `RelativeBing.lean` |
| audit module | `coord/milestones/CL-003-RELFACTS/20261018T080248Z/AllOwned.lean` sha256 `1479f72e8a5840d1196f719d2a19de0d6baa2261ec6d992ad96a940f5161a2c5` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-RELFACTS` → `AUTHOR_KERNEL_PASS_PENDING_PEER`, 32 owned declarations,
all on `[propext, Classical.choice, Quot.sound]`, no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches.
Status: **author_verified only**.

## What is proved

- `NearHomeomorphismRel.comp`: `g` approximable rel `f '' A` and `f` approximable rel `A` ⇒ `g ∘ f` approximable rel `A`
  (Fact 7.1 with control; compact `Y`).
- `nearHomeomorphismRel_of_comp_eq`: `p`, `q = r ∘ p` approximable rel `A`, `r` continuous ⇒ `r` approximable rel
  `p '' A` (Fact 7.2 with control).

## Faithfulness notes

Freedman's one-line proofs carry the agreement condition through verbatim; with `A = ∅` these are the canonical
`NearHomeomorphism.comp` and CL-003-RELATIVE's Fact 7.2. Compact constant-ε setting.

## Not claimed

Anything about the geometric content of §8 (the design, Whitehead shrinking, Lemma 8.1, Stages 1–4).
