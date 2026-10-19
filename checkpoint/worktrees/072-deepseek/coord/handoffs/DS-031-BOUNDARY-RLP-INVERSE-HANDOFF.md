# DS-031 handoff — boundary lifting to a simplicial homotopy inverse (partial)

**Source**: `research/git_deepseek/DS-031-boundary-rlp-inverse/BoundaryRLPInverse.lean`
**Receipt**: `DS-031-RLPMONO` (1 declaration, `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms)
**Environment**: `coord/handoffs/DS-031-environment.json`
**Compile attempts used**: 4 of the permitted 8.

## Proved

```lean
theorem rlp_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f
```

— the bridge from the boundary lifting hypothesis to the monomorphism right-lifting-property,
via the pinned `SSet.rlp_monomorphisms`.  This is the hypothesis-transport step the downstream
construction needs (it lets every monomorphism be lifted against `f`, without a Quillen model
category).

## Exact obstruction reached

The next step (the section `r : Y ⟶ X` with `r ≫ f = 𝟙 Y`) is built by lifting the **initial
inclusion** `⊥_ SSet ⟶ Y` against `f` with the square

* top: `⊥_ SSet ⟶ X` (the unique map from the initial object),
* bottom: `𝟙 Y`,
* `w : (⊥ ⟶ X) ≫ f = (⊥ ⟶ Y) ≫ 𝟙 Y` (both sides the unique initial map, closed by
  `initial.hom_ext`).

The available API is `(MorphismProperty.monomorphisms SSet.{u}).rlp f`, which unfolds to
`∀ ⦃X Y : SSet⦄ (g : X ⟶ Y) (_ : IsMono g), HasLiftingProperty g f`.  The obstruction is the
**application form**: writing

```lean
haveI : HasLiftingProperty (⊥_ SSet.{u} ⟶ Y) f :=
  hf' (⊥_ SSet.{u} ⟶ Y) (MorphismProperty.monomorphisms.infer_property _)
```

fails with `Application type mismatch: the argument (⊥_ SSet ⟶ Y) has type Type u of sort
Type (u+1) but is expected to have type …` — i.e. the implicit `X Y` of the `rlp` body are not
being determined by the explicit `g`, so the binder order produced by the `rw [SSet.rlp_monomorphisms]`
specialisation is not the one the term elaborates against.  The fix shape is to state the helper
with explicit binders, e.g.

```lean
theorem lift_of_mono (f : X ⟶ Y) (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f)
    {A B : SSet.{u}} (i : A ⟶ B) [IsMono i] : HasLiftingProperty i f :=
  hf i inferInstance
```

so the implicit `X Y` are pinned by `{A B}` before the explicit `i`.  After that the section is
`sq.hasLift`'s lift with `l ≫ f = 𝟙 Y` from `CommSq.HasLift`.

The remaining second half (the homotopy `Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X))`) is the lift of
the **endpoint union** `X ⊔ X ⟶ X ⊗ Δ[1]` with top `[f ≫ r, 𝟙 X]` and bottom `fst X Δ[1] ≫ f`,
where `SSet.ι₀_fst`/`ι₁_fst` (pinned `Monoidal.lean`) give the commutativity both ways; the
endpoint-union monomorphism and the `CommSq` are to be supplied, and the resulting diagonal is the
`Homotopy.h`.  This half was not reached within the compile budget.

## Assumptions (exact)

No `KanComplex`, no full `ModelCategory`, no supplied inverse, no desired homotopy premise.  The
`I.rlp f` hypothesis remains an explicit geometric obligation of the downstream disk restriction;
nothing here claims it has been proved for that map.

## Limits

Reusable helper, **not** S2 and not Freedman.  No acceptance claimed.  The consumer (actual regular
disk → point boundary lifting) is Codex's geometry.
