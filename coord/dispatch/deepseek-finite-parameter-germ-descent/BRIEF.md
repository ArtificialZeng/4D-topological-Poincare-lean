# DS052 — finite closed parameter cover: germs to one actual regular family

Prepared for root dispatch; this file is not an ACK, proof, or mathematical acceptance.

| Field | Contract |
|---|---|
| Task | DS-052-FINITE-PARAMETER-GERM-DESCENT |
| Author | Existing DeepSeek Desktop, `agent/deepseek`; root alone dispatches |
| Write scope | `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-052-finite-parameter-germ-descent/` |
| Module | `FiniteParameterGermDescent.lean` |
| Namespace | `DS052FiniteParameterGermDescent` |
| Status | PREPARED; targets unproved; all three statement types checked |
| Proof / handoff SHA | None yet; author records actual two commits |
| Verification | Official Lean 4.35.0 type smoke exit 0, zero errors/warnings; this is not target proof verification |
| Next step | Prove the actual common-domain producer below; commit it, then finish its two stated consumers without a review wait |

## Exact missing obligation

There are finitely many closed parameter pieces `S i` covering the original `P`.
Each piece already has a true `RegularFamily`, but on its own open spatial
neighborhood of the same `X`. On parameter overlaps, only the ORIGINAL
`LashofRegularGerms.germ` classes agree. Construct ONE open spatial `U`
containing `X`, restrict the ORIGINAL representatives to `U`, and produce an
actual `RegularFamily P U Q` whose values are exactly theirs on every piece.

Do not assume the desired literal overlap equalities. They must follow from
the given germ equalities by intersecting finitely many actual witnesses.
Do not replace total local-homeomorphism regularity by slice regularity.

`AgreeNear` already quantifies over EVERY parameter on one spatial neighborhood.
No compactness of `P` is needed here, and compactness must not be substituted
for a missing uniform germ hypothesis. The finite witness intersection yields
the common spatial domain even for empty index sets/empty `P`.

## Freeze these three public interfaces

Use the exact types in `TypeSmoke.lean`: its three `#check` propositions are
the normative complete signatures. They elaborate successfully with the
existing module identities. The two auxiliary overlap maps are:

```lean
def overlapLeft (S T : Set P) : C(↥(S ∩ T), S)
def overlapRight (S T : Set P) : C(↥(S ∩ T), T)
```

They send the same physical parameter to the appropriate subtype. Their
literal implementations and continuity proofs are provided in the smoke file.
Use namespace `DS052FiniteParameterGermDescent`, not the smoke namespace.

1. `exists_common_representative_of_closed_cover` — primary producer:

```lean
theorem exists_common_representative_of_closed_cover
    {P M Q ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [Finite ι] {X : Set M}
    (S : ι → Set P)
    (hclosed : ∀ i, IsClosed (S i))
    (hcover : ∀ p, ∃ i, p ∈ S i)
    (r : ∀ i, LashofRegularGerms.Representative (S i) M Q X)
    (hcompat : ∀ i j,
      LashofRegularGerms.germ ((r i).reparam (overlapLeft (S i) (S j))) =
      LashofRegularGerms.germ ((r j).reparam (overlapRight (S i) (S j)))) :
    ∃ (U : TopologicalSpace.Opens M) (_hXU : X ⊆ U)
      (hUi : ∀ i, U ≤ (r i).domain)
      (F : LashofHandleContract.RegularFamily P U Q),
      ∀ i (p : S i) (x : U),
        F.eval (p.val, x) =
          (r i).family.eval (p, ⟨x.val, hUi i x.property⟩)
```

2. `exists_representative_of_closed_germ_cover` — input only the original
`g : ∀ i, Germ (S i) M Q X` and their overlap reparameterization equalities;
return `R : Representative P M Q X` with
`∀ i, reparam (germ R) (parameterInclusion (S i)) = g i`.
Choose representatives and consume item 1. Do not introduce a new germ quotient.

3. `exists_common_representative_preserving_parameter_trace` — additionally
given a parameter subset `B`, its ORIGINAL `rB : Representative B M Q X`,
and germ equalities between `r i` and `rB` on `S i ∩ B`, return the SAME `U`
and `F` as in item 1 together with `hUB : U ≤ rB.domain` and the exact formula
`∀ p : B, ∀ x : U, F.eval (p.val,x) = rB.family.eval (p,⟨x.val,hUB x.property⟩)`.
The actual consumer uses a closed boundary `B`, but this equality step does
not require `IsClosed B`; the signature deliberately does not add it.
It preserves the whole given parameter trace, not just its endpoints or germ.

## Existing producers to reuse — bounded reading allowlist

`C = /Users/zeng/Lean4D-worktrees/codex` below; exact source hashes, full Git
SHAs, and resolved imported object paths are in `source-manifest.json`.

| Absolute source under C | API / last source commit |
|---|---|
| `research/git_codex/regular_family_germs/RegularFamilyGerms.lean` | Original `Representative`, `Germ`, `germ_eq_iff`, `exists_representative`, `exists_common_neighborhood_of_eq`, reparameterization; `c1ab3f6f00f3fa82f174b4bdbed0712cbfba4362` |
| `research/git_codex/regular_family_germs/FiniteGermAgreement.lean` | `parameterInclusion`; uniform equality of TWO ALREADY GLOBAL representatives; same commit |
| `research/git_codex/finite_parameter_family_pasting/FiniteParameterFamilyPasting.lean` | `LashofFiniteParameterPasting.exists_paste_finite` produces total regularity from SAME-source actual families and literal overlap equality; `2b92fb8d1dc76267e6f50d43e71b53bcba3579a5` |
| `research/git_codex/regular_disk_boundary/RegularBoundaryGermRepresentatives.lean` | Existing private `restrictFamily` and finite common-witness pattern; do not redo its boundary theorems; `e52efb049d0be8b3de5619da4fa1ed18a7e74817` |

Suggested proof structure: extract a `W i j` from each `hcompat i j`; intersect
all `(r i).domain` and all `W i j`; restrict each actual family through the
open-subtype inclusion; prove literal overlap equality from those witnesses;
call `exists_paste_finite` with spatial source `U`. For item 3 also intersect
the finitely many `r i`/`rB` witnesses and `rB.domain`. These are construction
suggestions, not extra hypotheses.

## Non-duplication and consumer boundary

The bounded search inspected the five source files in the manifest, the related
regular/germ-simplicial/horn/boundary task directories, formal horn assembly,
and the named Lashof comparison consumers. It did not scan the whole project.

Already proved, DO NOT REIMPLEMENT:

- `exists_paste_finite`, `exists_paste_on_union`: genuine finite closed-parameter
  pasting, but assume one common spatial source and literal overlaps.
- `agreeNear_of_finite_parameter_cover`: equality of existing global reps,
  not existence from independently supplied piece germs.
- `LashofHornGermRepresentatives.exists_representative_horn_of_double_faces`
  (`0201efaedb3dbbe76962ad304fe8d2b2d29ac471`).
- `LashofRegularDiskBoundary.exists_boundary_comparison_representatives`:
  already handles all standard boundary faces and the prescribed bottom.

The consumer is the regular-representative side of finite actual parameter
assembly after the original low-index strict simplicial comparisons, as
specified in `C/research/git_codex/comparison_lifting/SourceContract.md` §3
and `FiniteHandleConsumer.md` §5. Unlike the special horn/boundary routines,
this bridge accepts the actual finite closed cells/prism pieces when those
physical parameter subsets and their overlap maps have been supplied.

This task DOES NOT supply a geometric realization theorem for arbitrary
`K : SSet`, a finite prism triangulation or its parameter chart maps, formal
`BundleMapRepresentative` descent, the new `D ∪ H` spatial comparison, or
an unconditional global Lashof B/S2 theorem. In particular, item 3 alone
does not realize the prescribed FORMAL attaching homotopy `h₂`. Those remain
separate consumers/obligations; do not claim that DS052 closes them.

Source correspondence: Lashof, Aarhus 1970, printed p292 defines the uniform
neighborhood equivalence of regular families; pp294–296 supply its simplicial
context. The p306 comparison is interpreted with that SAME germ relation,
including the whole parameter, by the above `SourceContract.md` §§1–3. The
general finite closed-cover descent here is a derivation from that definition
and the already proved pasting theorem, not a separately attributed quotation.
Local PDF: `/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`.

## Build and deliver

No change to the toolchain, Mathlib, another worker, or inherited objects is
needed. `environment.json` inherits the already working official4.35 DS051
bank and prepends ONLY your DS052 object directory. All three target statement
types imported successfully from that exact bank; see `type-smoke-receipt.json`.
The smoke file contains no target theorem proof and no `sorry`/`axiom`.

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-finite-parameter-germ-descent/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-052-finite-parameter-germ-descent/FiniteParameterGermDescent.lean \
  FiniteParameterGermDescent
```

The helper refuses sources outside your scope and writes only your objects
and evidence. Append native `#print axioms` for all three public terminals
and any substantive helper; only standard `propext`, `Classical.choice`,
`Quot.sound` are accepted. Record actual successful compiler receipt and proof
SHA. No repeated unchanged whole-library audit is requested.

Commit the primary producer once complete, then continue items 2–3 in the same
registered scope. Final proof commit and separate handoff must give the exact
interfaces, compiler/axiom results, remaining consumer boundary, and proof SHA.
Stop at these three terminals; no independent route expansion, duplicate
horn/boundary library, status-only churn, public push, or claim of original
Poincare completion. Root manages dispatch/acceptance, not the author.
