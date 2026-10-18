# DS-001 review request: later DS-001 work (post-`1e4f32c1`)

Status: `AUTHOR_KERNEL_PASS_PENDING_PEER`, requesting an independent nonauthor review of the
DS-001 module **after** the already-reviewed commit `1e4f32c1`. No acceptance, integration or
public submission is claimed. The original Freedman theorem remains unproved.

## What is already independently reviewed

Commit `1e4f32c1` (275 lines, `TubeAssembly.lean`) was frozen and checked by Codex in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_kernel_review/`
(status `NONAUTHOR_FRESH1_ALL_OWNED_PASS_CONSUMER_ONLY_WITNESS_NOT_ACCEPTED`): fresh official
Lean 4.35.0 exit 0, 3 owned declarations, standard three axioms, strict safety, no identified
semantic defect in the two conditional assembly theorems. The handwritten witness in TARGET
was rejected and has been corrected (commit `a7b6007b`). That review covers **only** commit
`1e4f32c1`.

## What this request covers

HEAD `501d6b9c`, `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`,
SHA256 `716ddd4d1604382174b68bf5c49082e708b3d09967de2f89ef5fe024a9fdc64d`,
**201 owned declarations** (including private and generated names), official Lean 4.35.0
exit 0, every owned declaration audited to use only `propext, Classical.choice, Quot.sound`,
no `sorry/admit/sorryAx`, no owned axioms, no `unsafe/partial/implemented_by`.

Proof commits since `1e4f32c1` (handoff/doc commits omitted):

| commit | content |
|---|---|
| `a3736187` | pasting lemma `continuous_of_closed_pasting` (continuity core of the conjugation) |
| `e79fcef6` | two-tube Euclidean omission instance |
| `2af562cf` | `HalfSpace`, `tubePush`, defining equations, tube preservation, `tubePush_zero` |
| `3b6d0035` | `tubePush_e_val`, `tubePush_disc`, `tubePush_injective` |
| `04ca1b90` | joint continuity `tubePush_continuous` |
| `6f716f99` | `InteriorMatching`, interior preservation |
| `7a1dfe73` | frontier local identity `tubePush_eventuallyEq_id_of_frontier` |
| `c7411ec6` | subspace-to-ambient openness helper |
| `994e6d17` | ambient openness of the `e`-image (resolves the H-restriction question) |
| `3cb99a1c` | interior open map, `tubePush_isOpenEmbedding`, `exists_tube_push_of_model_push` |
| `65decf59` | strict model push, collar threshold corrected to `< 1/4` |
| `f54f4620` | `TubeFamilyData` contract and `lashof_p309_reduction` |
| `3f3d9628` | single-slab inhabitant and instance |
| `1d5acf7c` | right-slab coordinate |
| `2ffcb1c0` | two-tube inhabitant and instance |
| `f94b8bc3` | homeomorphism invariance transport |
| `e14e60a8` | exhaustion local-finiteness criterion, Option insertion lemmas |
| `43883c98` | datum-level induction `TubeFamilyData.empty` / `.insert` |

## Recommended review checklist

1. **`exists_tube_push_of_model_push`** (commit `3cb99a1c`): check that its conclusion is
   exactly the per-tube input of `exists_simultaneous_isotopy` (continuous uncurried, slice
   open embeddings, `F 0 = id`, identity outside `T`, `T`-preservation, whole-image disc
   omission), and that its hypotheses are only the tube data (closed `T`, `e : T ≃ₜ H^k`,
   disc matching, `InteriorMatching`, frontier into the `< 1/4` collar) plus the model push.
   In particular, verify there is no circular assumption of the conclusion.
2. **`tubePush_isOpenEmbedding` / `isOpen_tubePush_image_interior`**: the interior open-map
   reduces to `e`-image ambient openness (`isOpen_image_e_of_isOpen`), `hΦemb`, and `e.symm`;
   the frontier/outside cases use `tubePush_eventuallyEq_id_of_frontier` and `Tᶜ`.
3. **`lashof_p309_reduction`** (commit `f54f4620`): the contract `TubeFamilyData` has no
   hidden field; the reduction is choice over the index plus assembly.
4. **Non-vacuity** (commits `3f3d9628`, `2ffcb1c0`): the slab and two-slab inhabitants and
   their instances; check that the `TubeFamilyData` fields really are the intended ones.
5. **Transport and induction** (commits `f94b8bc3`, `e14e60a8`, `43883c98`): homeomorphism
   invariance; the exhaustion local-finiteness criterion; the Option insertion lemmas and
   the datum induction. Check that `TubeFamilyData.insert`'s new tube is genuinely disjoint
   from the family and that `empty` is the correct base.
6. **Scope honesty**: the module proves nothing about the existence of the tube family in a
   general 4-manifold. The remaining gap is exactly the single-tube general-position
   existence step (p. 308), isolated in the handoff addendum 20.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

Latest fresh receipt: `coord/milestones/DS-001-PROPER-TUBES/20261018T104122Z/`
(`verification.json`, `declarations.txt`, `AllOwned.lean`, `TubeAssembly.txt`). Earlier
receipts are listed per round in `coord/handoffs/DS-001-execution.md`.

## Status vocabulary

`AUTHOR_KERNEL_PASS_PENDING_PEER` for everything in this request. The reviewed baseline
`1e4f32c1` is independently checked (consumer-only). Nothing here is `MERGED`, and the
original Poincaré theorem is not claimed.
