# DS-082: original four-dimensional boundary-cell adjunction identification

State now: **READY after actual DS081 author build and commit `d30747b0a6ddd843ef820221bf7f6e24a464273e`**. The initial prospective packet was BLOCKED; that dependency is now genuinely supplied. Ordinary independent review is not a reason to delay. Parent continuous goal: DS-CONTINUOUS-FREEDMAN. Root registers and dispatches; no claim of final theorem acceptance.

Owner: external DeepSeek CLI, next after DS081. Suggested exclusive scope:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-082-original-boundary-adjunction/`.
Root has now dispatched this scope; environment.json and compile.py only are preseeded, with no mathematical source written by root. Do not modify DS080, DS081, or Codex mathematics.

## The genuinely new consumer

Identify the ORIGINAL zero-inward-time bottom/top cell faces as their own four-dimensional adjunction spaces and prove these are homeomorphic to the literal boundary traces in the ORIGINAL full three-stratum adjunction. Then compose with DS081 to produce the actual original boundary-function upper sublevels, using ONE common A. This is a quotient-space identification and four-dimensional attaching-map producer, not another statement of membership classification.

Do NOT reprove the following, already proved in `1e353c1193fd5add1da9bf68fe1524775b6c29f0`, file C/research/git_codex/all_strata_common_cut_attachment/AllStrataEndTrace.lean:

- `CutFamily.interior_cell_avoids_ends`
- `CutFamily.bottom_cell_mem_bottom_iff`, `top_cell_mem_top_iff` (original cell q.2=0)
- `CutFamily.bottom_cell_not_top`, `top_cell_not_bottom`
- `CutFamily.unionHomeomorph_bottom_trace`, `unionHomeomorph_top_trace`

These already apply to original `T.cellMap`, not just an auxiliary model. Also preserve existing DS081 actual boundary restrictions instead of rebuilding them.

## Exact existing definitions and dependencies

Let `A : JointRoundings F c ρ`, `T := A.cut`, on original W=`CappedCylinder (U : Set P)`.

`HCCommonEndCutContract.BottomCell F c p` is definitionally
`StandardHandle (F.bottom.k p.val) (4-F.bottom.k p.val) × unitInterval`.
Top is the corresponding product for F.top. File C/research/git_codex/actual_hc_next_contract/CommonEndCutContract.lean:24. `AllStrataCommonCut.cellSpace F c (.inr (.inl p))` is that BottomCell; top uses `.inr (.inr p)`. Thus `(q,0)` is an actual element of the original whole half-cell. Interior `cellSpace` is a dimension-five StandardHandle and must not contribute to either boundary.

`T.cellMap i q := oldMap F c i (T.reparam i q)`. `T.reparam` retains the ORIGINAL CutData `T.d i`, its R/E/s/δ; neither radii nor negative/positive parameter maps may be replaced. Read C/research/git_codex/all_strata_common_cut_attachment/AllStrataCells.lean only as necessary. `cellMap_embedding`, `cellMap_mem_old`, `cellMap_lower_iff`, and `T.allCellMap_injective` are already proved.

DS080 original all-cell producer is commit `2b16db2245ba56f4d2bca2c5878050608ee7bd46`. DS081 actual build and formal commit are now `d30747b0a6ddd843ef820221bf7f6e24a464273e`. Its final producer is `Poincare4D.ActualAllStrataPairPasting.exists_originalAdjunction_end_restrictions`. Import `OriginalAdjunctionEndRestrictions` using the supplied environment; do not rebuild it. The mathematical object `originalBottomTrace A` below means DS081's literal lower-copy OR whole-cell-copy predicate; if spelling differs, adapt spelling only.

## CP1: original bottom four-dimensional quotient

Define actual source spaces, with the original topology, not a new record assuming a homeomorphism:

```lean
abbrev BottomBoundaryCells :=
  (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) ×
    StandardHandle (F.bottom.k p.val) (4-F.bottom.k p.val)

-- Exact original finite cell zero-time inclusion:
def bottomBoundaryCellInclusion (q : BottomBoundaryCells (F:=F) (c:=c)) : T.cells :=
  ⟨.inr (.inl q.1), (q.2,0)⟩

def bottomBoundaryCellMap (q : BottomBoundaryCells (F:=F) (c:=c)) : P :=
  (T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)).val.1

abbrev bottomBoundaryLower := {x : P | f₀ x ≤ c-T.δ}

-- The negative-disk attaching face, inherited directly from original onFace:
abbrev bottomBoundaryFace :=
  {q : BottomBoundaryCells (F:=F) (c:=c) //
    onFace F c (.inr (.inl q.1)) (q.2,0)}
```

This face is definitionally `‖(q.2.1 : EuclideanSpace ℝ (Fin (F.bottom.k q.1.val)))‖=1`. Prefer original onFace to avoid invented casts. Prove from the actual zero-time formula and original hbottom:

```lean
bottom (U : Set P) (bottomBoundaryCellMap (T:=T) q) =
  T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)

f₀ (bottomBoundaryCellMap (T:=T) q) ≤ c-T.δ ↔
  onFace F c (.inr (.inl q.1)) (q.2,0)
```

The first follows from original `bottom_cell_mem_bottom_iff` at `(q.2,0)` plus the literal original bottom definition (or from F.bottom.zero directly). The second is `T.cellMap_lower_iff` transported by hbottom; no new regularity/cut assumption. Define `bottomBoundaryAttaching : bottomBoundaryFace → bottomBoundaryLower` by this proved result; inclusion is Subtype.val. Then define `bottomBoundaryAdjunction := AdjunctionSpace inclusion attaching`, with literal lower/cell copies.

Prove a genuine homeomorphism

```lean
bottomBoundaryAdjunction (T:=T) ≃ₜ
  {z : T.adjunction // originalBottomTrace A z}
```

and exact underlying values:

- lower x maps to `T.lowerCopy ⟨bottom U x.val, by rw [hbottom]; exact x.property⟩`;
- cell ⟨p,q⟩ maps to `T.cellCopy ⟨.inr (.inl p),(q,0)⟩`.

Provide the actual inverse/continuity/homeomorphism, not just a surjection or a declared pair of functions. Empty bottom-critical stratum must work.

### Concrete reusable construction (avoid Sigma-search stall)

The already compiled DS079 Codex foundation `fb8717fe7` is at
`I/coord/dispatch/deepseek-end-adjunction/starter/{EndAdjunctionStarter,EndAdjunctionUnion}.lean` with objects beside it. Reuse its exact compact/continuity/adjunction pattern, not its end-only interiorBaseline (the bottom source here is original f₀).

- Give the bottom index a Fintype using existing finite F.bottom critical set; the exact successful pattern is `let := F.bottom.finite.fintype; exact Fintype.ofFinite _`. Or derive it as the actual summand subtype of `indexFintype F c`; no need to invent a `CompactSpaceSigma` theorem name.
- In a local context with that finite instance, **`infer_instance` supplies CompactSpace on the finite dependent Sigma**, as in EndAdjunctionStarter.endCells_compact. Every StandardHandle is compact.
- `continuous_sigma` reduces the zero-time inclusion to `q ↦ (q,0)` and the original `T.cellMap_embedding _`. To show injectivity of the spatial map, apply original bottom to an equality, use the proved zero-time value formula, then `T.allCellMap_injective`; dependent Sigma equality follows from the actual inclusion. No repeated chart-separation proof is needed.
- `adjunctionHomeomorphUnionImage` and its `_lower` lemma produce the bottom quotient-to-actual-union homeomorphism. Domain union is `(bottomBoundaryLower ∪ range bottomBoundaryCellMap : Set P)`. Closedness of lower follows from existing actual f₀ continuity: derive it from original hbottom and hg.continuous/continuous_bottom if needed, without adding it to the final producer.
- The genuine bottom embedding identifies this union with the part of `T.lowerSet ∪ range T.allCellMap` on original bottom. Surjectivity of the cell part is EXACT already-proved `unionHomeomorph_bottom_trace`: a bottom boundary point has only original bottom zero-time cell representatives. DS081 already supplies endpoint-range identification APIs if useful. Restrict original `T.unionHomeomorph` to obtain the displayed trace space and compose.

Do not spend a round searching for finite dependent-Sigma compactness or reprove all five cell classification theorems.

## CP2: original top quotient

Mirror CP1 with `p : TopAt (f₁:=f₁) (u:=u) (v:=v) c`, StandardHandle with F.top.k, `(q,0)` in original TopCell, target spatial space **U**, lower `{x : U | f₁ x≤c-T.δ}`. The raw W first coordinate lies in P; obtain its genuine U membership from original top-range/zero-time formula (do not choose an arbitrary point of U). The original top zero-time map itself is U-valued via `closedHandle (F.top.D p.val)`, so using that literal original chart expression is legitimate after proving equality to the original T.cellMap. It must work when U is empty.

Construct `topBoundaryAdjunction ≃ₜ {z:T.adjunction // originalTopTrace A z}` with exact original top lower/cell copy values. Reuse top classification/injectivity and same finite Sigma pattern.

## CP3: actual boundary-handle crossing, SAME selected A

Invoke the successful DS081 producer ONCE under its unchanged F/hends/c/hc/η/hη/hg/hsub/hbottom/htop and existing manifold/T2 assumptions. Internally obtain the SAME ρ/A/Φ and both eB/eT. Compose CP1/CP2 actual quotient-to-trace maps with DS081 eB/eT, returning simultaneously:

```lean
∃ ρ, 0<ρ ∧ ρ≤η ∧ ∃ A : JointRoundings F c ρ,
  ∃ EB : bottomBoundaryAdjunction (T:=A.cut) ≃ₜ
    {x : P // f₀ x≤c+A.b/4},
  ∃ ET : topBoundaryAdjunction (T:=A.cut) ≃ₜ
    {x : U // f₁ x≤c+A.b/4},
  -- precise actual point formulas through SAME Φ for both lower and cell copies
  ...
```

Write out exact properties in Lean using the actual CP1/CP2 map formulas and DS081 forward value formulas. Do not assume desired quotient identifications, Φ, its trace properties, or desired EB/ET in the final producer. Do not independently select A twice. This is a genuine relative finite Morse boundary-cell attachment consumer. It does not prove lower-cut pointwise fixing, arbitrary critical-value iteration, Whitney moves, 2/3 cancellation, HC, DET, smoothing, or final Poincare.

## Delivery and budget

Write actual Lean after bounded reading; no broad scans/predecessor recompiles/new model calls. Preserve all authors' sources. Use the established official435 environment, adding DS081 and fb8717fe7 starter objects if imported. Root prepares/registers actual environment before dispatch. Compile saved own sources and all-owned Audit; require zero warnings, no sorry/admit/custom axioms, transitive allowed propext/Classical.choice/Quot.sound only, including private/generated owned declarations.

Create/update READY_FOR_COMMIT.json at FIRST substantive compiled checkpoint, no later than step24 of a 40-step worker budget. Reserve final8 for saved main+Audit+READY **before REPORT**. Use trackable `.txt` compiler logs (global `.log` is ignored). Truthful exact source hashes, successful saved-source receipt/log hashes, allowed-only file manifest, actual dependency SHAs, honest incomplete CPs; do not fabricate READY before a compiled result. Root performs Git commits. No staging, commits, Engine writes, or other-scope writes by author.
