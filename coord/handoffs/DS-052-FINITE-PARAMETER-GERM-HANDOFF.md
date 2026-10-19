# DS-052 COMPLETE — finite closed parameter cover: germs to one actual regular family

**Scope**: `research/git_deepseek/DS-052-finite-parameter-germ-descent/FiniteParameterGermDescent.lean`,
namespace `DS052FiniteParameterGermDescent`, with the packet's `environment.json`/`compile.py` and own
objects.  Imports `RegularFamilyGerms`, `FiniteGermAgreement`, `FiniteParameterFamilyPasting`; the
three public interfaces are exactly the normative `TypeSmoke.lean` signatures.

## Actual compiler result

```
python3 …/DS-052-finite-parameter-germ-descent/compile.py …/FiniteParameterGermDescent.lean FiniteParameterGermDescent
→ exit_code 0, source SHA256 d61b06acb378eeff731b370d1bc44310ece00a98b94709b076c9111cd81ff845
```

## Delivered

```lean
def overlapLeft  (S T : Set P) : C(↥(S ∩ T), S)
def overlapRight (S T : Set P) : C(↥(S ∩ T), T)
private def restrictFamily (hVU : V ≤ U) (f : RegularFamily P U Q) : RegularFamily P V Q

theorem exists_common_representative_of_closed_cover   -- primary producer
theorem exists_representative_of_closed_germ_cover     -- quotient consumer
theorem exists_common_representative_preserving_parameter_trace  -- whole parameter trace
```

All three have exactly the contracted types: finitely many closed `S i` covering `P`; from the actual
piece representatives and their original germ-overlap equalities one gets a single open spatial `U`
with `X ⊆ U` and `U ≤ (r i).domain` for every `i`, one `F : RegularFamily P U Q`, and the literal
equality `F.eval (p.val, x) = (r i).family.eval (p, ⟨x.val, hUi i x.property⟩)` on every piece.  The
second returns `R : Representative P M Q X` with `reparam (germ R) (parameterInclusion (S i)) = g i`.
The third returns the **same** `U`/`F` plus `hUB : U ≤ rB.domain` and the literal whole-trace formula
`F.eval (p.val, x) = rB.family.eval (p, ⟨x.val, hUB x.property⟩)` for all `p : B`.

## Axiom audit (`#print axioms`, same run)

All three terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms, no assumed overlap equality, no assumed regularity.

## Proof method (the suggested structure, carried out)

* From each `hcompat i j` the original germ equality is read through `germ_eq_iff` /
  `exists_common_neighborhood_of_eq`, producing an actual common open witness `W i j` with
  `X ⊆ W i j`, `W i j ≤ (r i).domain`, `W i j ≤ (r j).domain` and the uniform parameterwise equality.
  No literal overlap equality is assumed anywhere.
* `U` is the finite intersection of all `(r i).domain` and all `W i j` (plus `rB.domain` and the
  `r i`–`rB` witnesses in the trace version); finiteness of `ι` and of `ι × ι` gives openness
  (`isOpen_iInter_of_finite`), and `X ⊆ U` from the `contains` fields and the witnesses.  This also
  works for empty index sets and empty `P`.
* Each piece family is restricted to `U` by `restrictFamily` (open-embedding composition of the
  **total** parameter-preserving local homeomorphism — total regularity is preserved, not replaced by
  slice regularity).
* The literal overlaps needed by pasting follow from the `W i j` equalities; pasting is the existing
  `LashofFiniteParameterPasting.exists_paste_finite`, not re-proved.
* The trace formula is obtained by covering `p.val` with some `S i` (`hcover`), applying the pasted
  formula and the `r i`–`rB` witness.

## Boundaries

No new germ quotient; no geometric realization for arbitrary `K : SSet`, no prism triangulation or
parameter chart maps; no horn/boundary special routines; `exists_paste_finite`,
`agreeNear_of_finite_parameter_cover` and the boundary comparison theorems were reused, not
reimplemented.  No compactness of `P` was introduced and no compactness substituted for a uniform
germ hypothesis.  This does not prove S2, smoothing, DET or the original four-dimensional topological
Poincaré theorem.

## Attribution

`RegularFamily`, `AgreeNear`, `Representative`, `germ`, `exists_common_neighborhood_of_eq`,
`parameterInclusion`, `exists_paste_finite`: the cited pinned Codex modules, imported unchanged.  This
task is the finite-cover descent only.
