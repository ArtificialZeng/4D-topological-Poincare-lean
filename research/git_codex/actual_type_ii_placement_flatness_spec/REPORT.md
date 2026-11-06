# Same original type-II placement, ambient room and flatness

Read-only task `CX-ACTUAL-TYPE-II-PLACEMENT-FLATNESS-SPEC-20261107` from integration `ac8806625`. No Lean compilation or author-scope changes. Stage placement candidate `7912c1fedaa2df48cf4d54ed545c34cc69fb1b7a`, handoff `0c75800a0fded0d217bb3426254fca9920ff1b9d`, is source-integrated at `a2252085f5daf186880d84ff6a34e3db0bd19c94`; the scoped author receipt is integration `b2b6e2469`. It supplies the pointwise and image laws at the original radius, exact height and exact same child. It establishes injectivity on the closed prototype region. The separate ambient-room proof is needed for openness and flatness.

## Existing live exact successor

Claude committed real ACK `d477e36bb55fdb03cadb785741b711d3dbc2b4f0` of the root note `97683da35` and froze `TypeIIOpenRoomTarget.lean` in its separate scope. The official `TypeIIOpenRoomTarget-001.json` records exit zero and an empty log for the declaration-only build. Source and source snapshot both have SHA-256 `3c048dfd592616f7132e35532837f5a6a42514219c821dfc87e038087770c2f3`; the object has SHA-256 `d79833ad22effeea5f7257ca2c6102b7808ad2dc6ff13d3a8d04be195ff52555`. At the initial read there was no submitted proof or matching running Lean PID, so this is actual ACK and frozen raw only.

Its two frozen contracts are the required finite successor. In their existing namespaces and with `P = stagePlacement T D w`, they say:

```lean
∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)),
  ∃ E : OpenPartialHomeomorph Ambient Ambient,
    {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
    (∀ W L : ℝ, boxLift W L '' spanDomain ⊆ E.source) ∧
    (∀ L w₀ : ℝ, spanBox 2 L w₀ ⊆ E.source) ∧
    (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
    (∀ x ∈ E.source, (E x).2.1 = x.2.1)

∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {W : ℝ}, 0 < W → ∀ L : ℝ,
  Poincare4D.BingShrinking.IsFlatTwoCell
    (stagePlacement T D w '' (boxLift W L '' truncDisk 2))
```

These use the literal original `P` and retain the whole capsule source and complete box. No second task or new success premise is needed. In particular, proving only a chart on the image of the open disk interior would leave the actual marked boundary without the required ambient flatness.

## Proof inputs and executable dependency order

1. Set `v := (T.children D w).1`, `k := (T.children D w).2`, `sign := T.sign D v`, `m := sign k ^^ true`. Obtain `e` at the original **parent** `(D,v)` from `ActualDesignOpenCharts.openStageChart_holds T D v`, and obtain global `Ψ` for the original child from `ActualDesignOpenCharts.childOpenChart_holds sign k`. These are original S4d `aaca52ddf` / integration `54bb5b34a`. `ActualDesignOpenCharts.conjH m` is exactly the original `mirrorIf m` on `toPair b`, by cases on `m`, using `ActualDesignLevelTube.mirrorP`. It preserves the normal norm. Use

   ```lean
   let eSp := ((conjH m).trans Ψ).toOpenPartialHomeomorph.trans e
   let E := Whitehead.levelProd eSp (Homeomorph.refl ℝ)
   ```

   The forward order is mirror, child, parent; its inverse reverses that order. This produces actual continuous forward and inverse maps on open source and target, `InjOn` on the source and open image for every open subset of the source. It also fixes the height by definition. Parent `e` at `(D+1,w)` would give the original stage chart itself and is the wrong spatial map for this prototype placement.
2. For every `‖x.2.2‖ ≤ 2`, form the literal `b : Parameters` from `(x.1,x.2.2)`. The child extension sends `conjH m (toPair b)` to `toPair (childChart sign k (mirrorIf m b))`. `ActualDesignDatum.childChart_interior` gives its physical normal norm `<2`, hence this point is in `e.source`. This proves membership in the **composite** source by `OpenPartialHomeomorph.trans_source` and `Whitehead.levelProd_source`, including points at the prototype norm-two boundary. The `toPair` equations, `levelProd_apply` and `ActualTypeIIStagePlacement.stagePlacement_of_le` then prove the forward equality to the SAME `P`; no continuity of the piecewise function outside its literal region is used. Derive `E.symm (P x) = x` from that equality and `E.left_inv` on the original prototype region when the inverse is needed.
3. The actual whole capsule, including the collar removed in `truncDisk 2`, has the stronger bound `‖(boxLift W L p).2.2‖ ≤ 1/4` for every `p ∈ spanDomain`, by `boxLift_proj`, the original `spanDomain` bound `|p.2| ≤ 1`, and `Whitehead.norm_spanMap_snd_le`. `truncDisk_subset_spanDomain` then covers the entire closed disk and its boundary. There is also a strict whole-box physical bound. Read a point of `spanBox 2 L w₀` through `spanClosedTube`/`tubeSet` as `tubeChart (u,z)` with `‖z‖ ≤ 2`, then apply `Whitehead.norm_tubeChart_le_seventeen_sixtyfourths` from `WhiteheadRotationPair.lean` for `‖x.2.2‖ ≤ 17/64 < 2`; the weaker `norm_tubeChart_le` already suffices once step 2 proves the closed-region inclusion. The radius-two marking is a **parameter** bound on `z`, not a requirement that the physical normal coordinate of the capsule or box reach norm two. No original parameter, source angle, height, or closed box is shortened.
4. Use the existing `Whitehead.isFlatTwoCell_boxLift (R := 2)` with `0 < W` to get prototype flatness. Apply `BingShrinking.IsFlatTwoCell.image_of_openOn` with `U := E.source` and `f := E`. The inputs are `E.open_source`, step 3, `E.continuousOn`, `E.injOn` and `E.isOpen_image_of_subset_source`. Transfer the image by equality of `E` and `P` on the whole disk. The right proof imports are `DesignOpenCharts`, `WhiteheadStages`, `WhiteheadSpanningDiskFlat` and `WhiteheadPlacedFlat`; `FlatCellStar` only declares the flat-cell property. In the current author environment all these objects have a concrete first resolution. This report makes no independent recompilation claim for the inherited objects.

## Exact original intersection consumer after the room

For the same `T,D,w,W,L,w₀` and `0 < w₀ < W`, consume `stagePlacement_holds` at `7912c1fed`/`a2252085f` and the open-room result on the original sets:

```lean
let d := stagePlacement T D w '' (boxLift W L '' truncDisk 2)
let B := stageBox T D w L w₀
-- same J/Fdisk as stagePlacement_holds
IsFlatTwoCell d ∧
  d ∩ B = range (fun u : Real.Angle =>
    (((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) : Ambient))
```

Use that same `E` on the whole source union to retain the ambient homeomorphism. `stagePlacement_holds` already supplies the intersection, the pointwise boundary identity from `innerCircleMap 2 u`, and the entire box formula, so this conjunction is an application and needs no separate wrapper task. The old mark inverse comes from the same-child `Fdisk (J.symm a) = old a` or directly from the retained `Fdisk = old ∘ J`; it stays pointwise after the height identity. The argument preserves the original `S¹ × {pt} × {midpoint}` read.

For the later **actual selected height** `θ`, the same room contains `heightLift θ '' spanDomain` by the unchanged spatial bound. The existing `isFlatTwoCell_heightLift_truncDisk (R := 2)` can consume continuity and the literal clasp separation `∀ r ∈ Icc (-(1/8) : ℝ) (1/8), θ (r,0) ≠ θ (r+2*π,0)`. The actual source condition still needed for box intersection at the selected gap is, on `p ∈ truncDisk 2`,

```lean
(spanMap p ∈ spanClosedTube 2 ∧ θ p ∈ Icc (L-w₀) (L+w₀)) ↔ p ∈ truncEdge 2
```

Together with `∀ p ∈ truncEdge 2, θ p = L`, this gives the same original pointwise attachment. The exact proof of this source condition for the signed/ramified original child must use the actual gap and height geometry. The unramified `WhiteheadUpperDiagonal.TaggedOutput` refers to `rotStage` and its own model gap rather than the same signed child. The current `boxLift` proof does not supply that identification. Only after it, the original θ constraints and complete avoidance, can the result be consumed as the actual original flat disk in the relative disk collapse and the later type-II mapping cylinder. `Theorem81Assembly.theorem81_assembly` still needs the actual nontrivial fibers to be identified before applying its `hflat₂`; Step 3 `hstar₃` has its own original mapping-cylinder and quotient compatibility. No claim is made here about hairs, those quotient identifications, Casson standardness or the original theorem.
