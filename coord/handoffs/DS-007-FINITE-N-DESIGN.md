# DS-007 finite-n design (prepared, NOT attempted before review)

Status: design only.  The contract (`cddcc8c4`) says "only after this passes attempt finite n";
this note prepares the induction so the post-review implementation is immediate.  No Lean source
and no claim accompanies it.  The old identity-satisfied iterations remain historical and are not
the basis.

## Why the DS-007 mechanism iterates (and the old one did not)

DS-007's two-step works because of three ingredients the old `Twostep`/`Stages` lacked:

1. **The interior conclusion** (`(r.ambientExtend H).F '' {0 < q.1}`, not the closed tube), which
   is where the *increasing* protected set lives;
2. **The increasing protected set** `C₁ = C ∪ A₁`, formed *after* the first genuine engulfing;
3. **The one-step conclusion applies to arbitrary ORIGINAL `j`** — later steps can engulf targets
   that were never related to `C` or to an earlier collar.

## The finite-n statement (proposed)

For the same `r, e`, compact `C ⊆ r.F '' {0 < q.1}`, pairs `(j_k, K_k)` for `k < n` (open
embeddings, finite complexes, faces card ≤ 2):

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C, H x = x) ∧
  (⋃ k < n, j_k '' K_k.space) ⊆ (r.ambientExtend H).F '' {q | 0 < q.1} ∧
  IsCompact (closure {x : M | H x ≠ x})
```

## Induction

Define `C_k := C ∪ ⋃_{i<k} A_i` with `A_i := j_i '' K_i.space`, and the chart
`r_k := r.ambientExtendList` of the first `k` homeomorphisms (the `ambientExtendList` order
convention: `[H_{k-1}, …, H_0]`).

* **Base** `n = 0`: `H = refl`; the union is empty; support empty.
* **Step** `n → n+1`: apply the one-step (`exists_one_step_growth`) on the chart `r_n` with the
  compact protected set `C_n` (its interior containments: `C` via the fixing of all earlier steps,
  each `A_i` via its own step's interior conclusion) and the ORIGINAL pair `(j_n, K_n)`, obtaining
  `H_n` fixing `C_n` and engulfing `A_n` into `r_{n+1}`'s interior, with compact support.
  * `C_{n+1} = C_n ∪ A_n` is compact (finite union) and lies in `r_{n+1}`'s interior:
    `C_n` is fixed by `H_n` and was in `r_n`'s interior; `A_n` is `H_n`'s output.
  * The composite `H := H_n.trans … H_1`?  Order: the final chart is `r_{n+1}`; the homeomorphism
    is the composition of the steps in order (`H_1` first).  Earlier targets `A_i` (`i < n`) lie
    in `C_n`, hence are fixed by `H_n` and by all later steps (each later step fixes its own `C_k
    ⊇ C_n`); they stay in the final interior because their own step's conclusion holds in `r_{i+1}`
    and later steps fix them (they are inside the respective `C`'s).
  * Support: the same union argument as the two-step, iterated (compact union of the supports;
    later preimages via properness).
* **Fixing `C`**: `C ⊆ C_n` for all `n`, and the last step fixes `C_{n-1} ⊇ C`.

## Key sub-obligations to discharge

1. `C_n` compact: `IsCompact` is closed under finite unions (`IsCompact.union`), and each `A_i` is
   compact (`isCompact_complex_space` + open-embedding image) — already used in DS-007.
2. The interior containments: each `A_i` is in `r_{i+1}`'s interior by its own step; later steps
   fix it (it lies in `C_j` for `j > i`), and fixing preserves the interior containment after the
   chart's `F = H ∘ r.F` rewriting (the same direct-inclusion argument as the two-step's second
   branch).
3. The `ambientExtendList` bookkeeping (order convention, `F` composition) — the old `Stages`
   already shows the syntactic form; the new proof uses it only for bookkeeping, never for the
   identity-satisfied statement.
4. The support union requires `IsCompact` of the closure of each moved set and properness of each
   earlier homeomorphism (already used).

## Non-vacuity

Iterate the concrete-edge instance: targets `edgeComplexAt` at `e.symm (-(2k+1), 0)` and
`e.symm (-(2k+2), 0)` for `k < n`, all distinct; `C = ∅`; the final `H` is non-identity as soon as
one target point is outside the old tube (e.g. `r.F (-1,0)`), with the same injectivity argument.

## Risk

Low: the induction reuses the compiled DS-007 one-step and the two-step's support/containment
arguments; the bookkeeping (list order, `F` composition) is the only new work.  Estimated:
1–2 rounds of compilation once the gate opens.
