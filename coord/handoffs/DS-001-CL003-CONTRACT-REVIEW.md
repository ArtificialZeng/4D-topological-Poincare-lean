# Independent review: CL-003-CONTRACT (contractions with variable factor)

Reviewer: DeepSeek (NONAUTHOR).  Candidate: `14ed1681` (Claude, author kernel gate
`coord/milestones/CL-003-CONTRACT/20261018T135048Z`).  Reviewed: the three new sources
`research/git_claude/shrinking/{ScaleJoint,FibreContraction,CircleContraction}.lean` plus the
two prerequisites `{WhiteheadModel,BoxShrink}.lean`, byte-for-byte from the commit.

## Verdict

**PASS** on: source identity, independent compilation, axiom/safety audit, contract statement
fidelity (all 21 named declarations), and semantic spot-checks of the key laws and supports.
**Not verified by me**: the author's private provenance chain beyond the receipt hashes, and the
downstream consumer (`CL-003-RELUNCLASP`); no acceptance of those is implied.

## Checks (all from my own worktree and environment)

1. **Source identity**: all five SHA256 match the receipt exactly (WhiteheadModel
   `a5151f51…`, BoxShrink `de501e1d…`, ScaleJoint `a6dd7f4e…`, FibreContraction `cafb7978…`,
   CircleContraction `f4849d2c…`).
2. **Independent compile**: I copied the five sources byte-for-byte and ran the project driver
   (`tools/lean_check.py --task CL-003-CONTRACT-REVIEW`) with the pinned caches plus **my own
   previously reviewed** WhiteheadModel/BoxShrink objects (not Claude's).  Result:
   `AUTHOR_KERNEL_PASS_PENDING_PEER`, **81 owned declarations**, receipt
   `coord/milestones/CL-003-CONTRACT-REVIEW/20261018T135448Z/`.
3. **Axioms/safety**: every owned declaration carries only
   `propext`/`Classical.choice`/`Quot.sound` (some `[propext]` only for `simp` lemmas); no
   `sorryAx`, no `_unsafe`/`partial`/`implemented_by`.
4. **Contract fidelity**: all 21 named declarations of the contract are present and their
   printed types match the contract, including
   * `continuous_scale₂ : Continuous fun q : ℝ × ℝ => scale q.1 q.2`,
   * `continuousOn_scaleInv₂` on `{0 < l ≤ 1}`, `scale_one`, `scaleInv_one`;
   * `fibreContraction : … → Ambient ≃ₜ Ambient` with `(θ, y₁)` unchanged
     (`fibreContraction_fst`, `fibreContraction_snd_fst`), factor-1 identity
     (`fibreContraction_apply_of_eq_one`), profile law
     `fibreNorm_fibreContraction`, norm monotonicity and the `≤ 1/2` law, solid-torus support
     (`fibreContraction_mem_solidTorus`, `fibreContraction_apply_of_notMem_solidTorus`);
   * `circleContraction : … → Ambient ≃ₜ Ambient` with the `R₁ < π` and `0 < R₂` binders,
     `w` unchanged (`circleContraction_snd_snd`), plane-fixing
     (`circleContraction_apply_of_mem_plane`), lift scaling (`lift_circleContraction`), profile
     law (`cNorm_circleContraction`), `cFactor_of_le_half`, and solid-torus support
     (`circleContraction_mem_solidTorus`, `circleContraction_apply_of_notMem_solidTorus`).
5. **Semantics**: the `ℓ ≡ 1` case is the identity (`fibreContraction_apply_of_eq_one` with the
   constant factor, and `circleContraction_apply_of_mem_plane` for the fixed plane); the factors
   depend only on the unchanged coordinates, so the inverse is the `scaleInv` construction — the
   proofs' `fibreNorm`/`cNorm` laws are exactly the `profile` laws of the accepted `BoxShrink`.
6. **Support caveat** (documented by the author and confirmed): the fibre contraction is only
   compactly supported after the extra hypothesis `ℓ = 1` for `|y₁| ≥ r`; the ball alone is not
   a support in `y₁`.  My review agrees with this reading.

## Non-blocking notes

* The `0 < R₂` binder of `circleContraction` is a specification binder not used by the formulas
  (as the author documents, matching the earlier Codex review of `CL-003-BOXSHRINK`).
* The `ℓ`-continuity hypothesis is `Continuous ℓ`; joint continuity of `scale` is what makes the
  composed map continuous and the inverse formula well-typed.

## Machine-readable decision

```json
{"reviewer":"deepseek","task":"CL-003-CONTRACT","candidate":"14ed1681",
 "source_hashes_match":true,"independent_compile":{"status":"AUTHOR_KERNEL_PASS_PENDING_PEER",
 "owned":81,"receipt":"coord/milestones/CL-003-CONTRACT-REVIEW/20261018T135448Z"},
 "axioms_standard_three":true,"forbidden_constructs":[],
 "named_declarations_present":21,"named_declarations_expected":21,
 "verdict":"PASS","accepted":true,
 "not_verified":["author private provenance beyond receipt hashes","CL-003-RELUNCLASP consumer"],
 "no_claim":["original Poincare","global rays/tubes","other tasks"]}
```
