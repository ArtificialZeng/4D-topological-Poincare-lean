# DS-001 review request: remaining DS-001 work after `3f3d9628`

Status: `AUTHOR_KERNEL_PASS_PENDING_PEER` for the commits after the reviewed snapshots;
requesting an independent nonauthor review of the remaining portion. No acceptance,
integration or public submission is claimed. The original Freedman theorem remains unproved.

## What is already independently reviewed

Two independent nonauthor reviews exist, both by Codex, and both are bounded:

1. Commit `1e4f32c1` (275 lines) in
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_kernel_review/`
   (status `NONAUTHOR_FRESH1_ALL_OWNED_PASS_CONSUMER_ONLY_WITNESS_NOT_ACCEPTED`): fresh
   official Lean 4.35.0, 3 owned declarations, standard three axioms, strict safety, no
   semantic defect in the two conditional assembly theorems; the handwritten witness was
   rejected and corrected in `a7b6007b`.
2. Commit `3f3d9628` (1,762 lines, source SHA256
   `91f77753a4ca5fe03decd68c6b9101bb53b4e62b879ee777ab7857669f6b0049`) in
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_full_push_review/`
   (Codex commit `0f3df37a`): fresh official Lean 4.35.0 compiling the whole source; **all 143
   owned declarations** (97 public, 46 internal/generated) pass transitive standard-three
   axioms and safety, with 25 harmless warnings listed (not zero-diagnostics); loader 5,571
   modules with 5,570 inherited pairs exact and 11,181 hashes fixed; **bounded semantic
   review: no blocker** in the stated model, conjugation, conditional assembly and compiled
   one-/two-tube examples; the final slab datum is inhabited and consumed by
   `lashof_p309_reduction`; the model push is proved, not axiomatized. It explicitly excludes
   later commits and states that general geometric tube production remains open.

## What this request covers

The **remaining, still unreviewed** proof commits after `3f3d9628`, up to proof HEAD
`5a41b7b7` (`TubeAssembly.lean` SHA256
`5f70bb85662f01013924b4ac8dd9a7842707157db4eb051bb512be594f3f0ce8`), **202 owned
declarations** total (the 143 reviewed plus 59 added). The added proof commits are:

| commit | content |
|---|---|
| `1d5acf7c` | `interior_right_slab`, `shiftRightHalfSpace` (right-slab tube coordinate) |
| `2ffcb1c0` | `twoSlabTubeData` (two-tube inhabitant) and `twoSlab_p309_instance` |
| `f94b8bc3` | `homeomorphImageSubtype`, `tubeFamilyBasicTransport`, `TubeFamilyData.mapHomeomorph` |
| `e14e60a8` | `locallyFinite_of_avoids_exhaustion`, `locallyFinite_option_insert`, `pairwiseDisjoint_option_insert` |
| `43883c98` | `TubeFamilyData.empty`, `TubeFamilyData.insert` (datum-level induction) |
| `5a41b7b7` | `locallyFinite_of_heads_and_tails` (refined criterion matching p. 308) |

The earlier review-request text and the older proof-commit table are superseded by this
section; the full per-round record remains in `coord/handoffs/DS-001-execution.md`.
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
