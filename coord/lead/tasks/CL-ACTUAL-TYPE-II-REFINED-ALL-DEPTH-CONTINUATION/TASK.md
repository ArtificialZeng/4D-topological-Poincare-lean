# Exact authorized successor — fixed-first refined all-depth scalar continuation

Sole author: existing Claude proof engineer, same host/session. Root has accepted and source-integrated predecessor c92270d30162af1f616ea7303424342d6b69b5ae as 72b562d4c01d89939dacce86c28472d797490c22, independent SOURCE+EVIDENCE PASS, no independent rebuild; release21d696a4d. This is the actual Git dispatch, not ACK. Proceed now to freeze exact raw/full literal in fresh scope, under existing finite240s/8GiB/8M and ordered providers. Do not compile any dependent proof before root raw review approval. Retain all original T/D/w/e/base/initial-height fields and actual first branch disks; no separate theta2 choice, no future-success hypotheses. Every attempt and historical checkpoint stays intact. Author Git/compilation confined to this scope, no other model, restart, push or account/API change. Mathematical draft below is now the exact intended bounded contract; identify a concrete ambiguity rather than silently weaken it.

Task `CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION`, exclusive fresh existing-Claude scope `research/git_claude/actual_type_ii_refined_all_depth_continuation`. Root owns dispatch and raw approval; author returns actual raw Git ACK and official receipts first.

The actual predecessor is Claude proof `c92270d30162af1f616ea7303424342d6b69b5ae`, handoff `f5d00d486dd4267b7c80a3e487344085c93a16b1`, integrated source `72b562d4c01d89939dacce86c28472d797490c22` and release `21d696a4d0f07e3aab52ef680137c5dfe359c092`. Read `actual_type_ii_refined_depth_one_relevel/REPORT.md`, `source/TypeIIRefinedDepthOneRelevelTarget.lean:82–152`, `TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean:55–156`, and its actual `refinedRelevel_holds` at `TypeIIRefinedDepthOneRelevelCore.lean:31–98`. The new proof must call this exact original theorem once and retain all old inputs and all outputs. It must begin with the same returned `θ₂`, `b₂`, `ε₂`, and also preserve the full same historical `W,κ,θ₁,a,δ,J,Fdisk,E,ε₀` and the already produced initial perturbation radius.

## Why the actual predecessor is enough for this recursion

The accepted `θ₂` is continuous and exactly `b₂ q` on the **closed** `refinedK L q` (`Target:141–152`, `Core:64–98`). Its existing `refinedU L q` is an open room where **θ₁** was constant and where the first refined perturbation was supported. The `exists_relevel_finset` output asserts θ₂ constancy on `K` and fixes its complement-of-thickenings region. It has no plateau around the entire closed `K` and supplies no new ambient flatness (`shrinking/WhiteheadRotatedRelevel.lean:233–252`). The next construction uses a different and genuine open room `interior K_parent`: each actual refined child lies strictly inside this room, so θ₂ already equals its parent height on the whole room. Thus an arbitrary-stage scalar step needs only constancy on the actual closed parent pieces. A new plateau or flat disk theorem is unnecessary. A proof that θ₂ is constant on the old `refinedU` would be unjustified.

## Exact finite-depth family and original routing

Use a stage index `n : ℕ` starting at the accepted refined depth one. The original coarse depth is `j = n+1`. Fix the original `T : LevelTree`, `D : ℕ`, `w : Vertex T (D+1)`, and `L := gapCentre e`; no new level, design vertex, sheet, or component disk is chosen. Use `Desc`, `par`, `descPiece`, and `liftVertex` from their existing exact definitions. Define:

```lean
noncomputable def firstAncestor (T : LevelTree) (D : ℕ) (w : Vertex T (D+1)) :
    (j : ℕ) → Desc T D w j → Desc T D w 0
  | 0, u => u
  | j+1, u => firstAncestor T D w j (par T D w j u)

def RefinedAt (T : LevelTree) (D : ℕ) (w : Vertex T (D+1)) (n : ℕ) : Type :=
  {q : (Bool × Desc T D w (n+1)) × Bool //
    q.2 = false ∨ eligible (firstAncestor T D w (n+1) q.1.2)}

noncomputable def parentAt (T : LevelTree) (D : ℕ) (w : Vertex T (D+1)) (n : ℕ)
    (q : RefinedAt T D w (n+1)) : RefinedAt T D w n :=
  ⟨((q.1.1.1, par T D w (n+1) q.1.1.2), q.1.2), q.2⟩

noncomputable def pieceAt (T : LevelTree) (D : ℕ) (w : Vertex T (D+1)) (L : ℝ)
    (n : ℕ) (q : RefinedAt T D w n) : Set (ℝ × ℝ) :=
  if eligible (firstAncestor T D w (n+1) q.1.1.2) then
    descPiece T D w L (n+1) q.1.1 ∩
      firstDisk q.1.1.1 (firstAncestor T D w (n+1) q.1.1.2) q.1.2
  else descPiece T D w L (n+1) q.1.1
```

Use classical decidability for `pieceAt` just as the accepted target uses it. The proof field of `parentAt` is the same one reduced through the defining successor equation of `firstAncestor`; if needed state the intended proposition with `change` or `simpa only [firstAncestor]`. The initial `RefinedAt T D w 0` and `pieceAt ... 0` are definitionally the exact old `Refined T D w` and `refinedK L`, since `firstAncestor ... 1 u = par ... 0 u`. Check these identifications before Core. Keep the same two eligible tag values and same unsplit fallback. Eligibility is the existing `phaseBudget` of the selected **first** port or `T.kinkCount (D+1) w ≤ 9`. This does not apply a new eligibility test or add a new component tag at each later port.

Prove the exact routing, with no caller hypothesis, for all original `j`:

```lean
∀ (j : ℕ) (u : Desc T D w j),
  ancestor T (D+1+1) j (liftVertex u) = (firstAncestor T D w j u).val
```

The genuine cast bridge is the immediate-parent equality. `DepthTubes.lean:108–109` defines `ancestor` by descending original children, `TypeIIDescendantTraceTarget.lean:48–58` defines original `Desc/par/descPiece`, and `TypeIIComponentDescendantTarget.lean:54–56` gives `liftVertex`. For `j+1`, prove

```lean
(T.children (D+1+1+j) (liftVertex u)).1 = liftVertex (par T D w j u)
```

by a generic equality-elimination leaf for any `h : n = n'` and `u : Vertex T (n+1)`:

```lean
(T.children n' (Fin.cast (congrArg T.width (congrArg Nat.succ h)) u)).1 =
  Fin.cast (congrArg T.width h) (T.children n u).1
```

`subst n'` gives `rfl`. Instantiate `h = Nat.add_right_comm (D+1) j 1` and use proof irrelevance for the cast proof at the successor. Then `ancestor` recursion and the `j` induction hypothesis on `par ... j u` give the exact result. The old `routing_zero`/`routing_one` are known literals at `TypeIIRefinedDepthOneRelevelGeometry.lean:29–33`; they alone do not supply arbitrary routing.

For every `n`, prove compactness, disjointness, and full coverage with the **actual** pieces:

```lean
(∀ n (q : RefinedAt T D w n), IsCompact (pieceAt T D w L n q)) ∧
(∀ n (q q' : RefinedAt T D w n), q ≠ q' →
  Disjoint (pieceAt T D w L n q) (pieceAt T D w L n q')) ∧
(∀ n (i : Bool × Desc T D w (n+1)), descPiece T D w L (n+1) i =
  ⋃ q : RefinedAt T D w n, ⋃ (_ : q.1.1 = i), pieceAt T D w L n q) ∧
(∀ n (q : RefinedAt T D w (n+1)), pieceAt T D w L (n+1) q ⊆
  interior (pieceAt T D w L n (parentAt T D w n q)))
```

The accepted fixed-first source is `dd6d2668b820c1bd9173cf128b844c0c5939a4e0`, with ramified parent source `d1f1e2be4deba647308bb97b84470e73c2277416` and coarse relevel source `9fc979de50b78ca95688e8ea15491d51d3583da2`. For eligible ports call actual `componentDescendant_holds` for `h` and `v₀=firstAncestor ...` at `L`. Its fixed-first branch formulas, compactness/disjointness/union (`actual_type_ii_ramified_component_descendants/source/TypeIIComponentDescendantTarget.lean:90–100`, proof Core:87–115) and strict nesting (`Target:101–104`, proof Core:117–144) supply these exact pieces on the proved routes. At the successor both sides use precisely the same first ancestor and same branch tag. Same-depth cross-coarse disjointness and unsplit compactness/strict nesting use `isCompact_descPiece`, `disjoint_descPiece`, `desc_nested` in `TypeIIDescendantTrace.lean:140,146,196`. A false tag always exists, and a true tag for the same coarse label exists exactly when eligible. Eligible pieces may be empty, and an entire label type may be empty. `Fintype (Desc ... j)` is available in `actual_type_ii_descendant_relevel_step/source/TypeIIRelevelStep.lean:33`; inherit finiteness through the product subtype.

## Exact original consumer tail

Freeze `originalRefinedAllDepthContinuationTarget` and independent full literal. Copy all existing `originalRefinedDepthOneRelevelTarget` hypotheses and outputs verbatim, then append the above actual geometry and the following tail **inside** the existing `∃ (θ₂) (b₂) (ε₂ r)` after `∀ x, |θ₂ x - θ₁ x| ≤ ε₀`. `L` is still `gapCentre e`. Below abbreviate `R n := RefinedAt T D w n`, `K n := pieceAt T D w L n`, `P n := parentAt T D w n`. The already accepted radius `r` remains a field of the original perturbation and is separate from `rseq`.

```lean
∃ (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → R n → ℝ) (η rseq : ℕ → ℝ),
  Θ 0 = θ₂ ∧ b 0 = b₂ ∧ η 0 = ε₂ ∧
  (∀ n, Continuous (Θ n) ∧ Function.Injective (b n) ∧
    (∀ q : R n, b n q ∈ cantorExitLevels) ∧
    (∀ q : R n, ∀ x ∈ K n q, Θ n x = b n q) ∧
    0 < η n ∧
    (∀ q q' : R n, q ≠ q' → 8 * η n ≤ |b n q - b n q'|) ∧
    (∀ (q : R n) (y : ℝ), |y - b n q| < 4 * η n →
      ∀ v : List Bool, v.length < e.length + n + 4 → y ∉ closedGap v)) ∧
  (∀ n, 0 < rseq n ∧ η (n+1) ≤ η n / 2 ∧
    (∀ q : R (n+1), |b (n+1) q - b n (P n q)| < η n) ∧
    (∀ q : R (n+1), (K (n+1) q).Nonempty →
      thickening (rseq n) (K (n+1) q) ⊆ interior (K n (P n q))) ∧
    (∀ x, (∀ q : R n, x ∉ interior (K n q)) → Θ (n+1) x = Θ n x) ∧
    (∀ x, (∀ q : R (n+1), (K (n+1) q).Nonempty →
      x ∉ thickening (rseq n) (K (n+1) q)) → Θ (n+1) x = Θ n x) ∧
    (∀ x, |Θ (n+1) x - Θ n x| ≤ η n)) ∧
  (∀ n m, η (n+m) ≤ η n * (1/2 : ℝ)^m) ∧
  (∀ n m x, |Θ (n+m) x - Θ n x| ≤ 2 * η n - 2 * η (n+m)) ∧
  (∀ n x, (∀ q : R 0, x ∉ interior (K 0 q)) → Θ n x = θ₂ x) ∧
  (∀ n x, |Θ n x - θ₁ x| ≤ 2 * ε₀)
```

The fully expanded literal should spell out the new index, source piece, parent, finite-stage invariant and transition, including the original phase budget and exact signed affine first disk as already expanded in `TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean:113–156`. `firstAncestor` may be spelled as an explicit dependent `Nat.rec` (only the already accepted `par`, original descendant and other original primitives can remain named). Keep the entire predecessor literal including all six old `StageInv` fields. The new stage gap cutoff is `e.length+n+4`, which at `n=0` is precisely the accepted `e.length+4`.

## Source-derived proof order

1. Build and prove actual all-depth geometry above. A small reusable refined step theorem may take current scalar state and its exact invariant as inputs. The final original theorem supplies the initial invariant from the exact returned θ₂ and selects all steps itself. It may not take successful sequence, geometry, or future exit data as inputs.
2. At any current stage, set the next rooms to `U q := interior (K n (P n q))`. They are open and contain every `K (n+1) q` by actual geometry. Constancy on them follows by `interior_subset` from current-stage equality on the whole closed parent. No smoothness or ambient flatness is needed. Keep the real `K` and `U` even if a branch is empty.
3. Use `CantorExit.exists_exitLevels_near` at each current parent `b n p` with radius `η n` and forbidden set `∅`. Code the whole next refined label by `Fintype.equivFin`. Same parent implies distinct chosen values for distinct full codes. Different parents stay distinct by separation `8*η n` and the two strict `<η n` moves. The accepted predecessor proof uses exactly this pattern (`TypeIIRefinedDepthOneRelevelCore.lean:39–63`). For `s := Finset.univ.filter (fun q => (K (n+1) q).Nonempty)`, apply accepted `exists_relevel_finset` at the actual closed pieces/open parent interiors and bound `M=η n`. This yields continuity, exact next heights, support, and pointwise bound. Use `exists_sep` and `common_margin ... (e.length + (n+1) + 4)` and set `η' := min (η n/2) (min (σ/8) (ρ/4))`. Empty stages and empty pieces work unchanged. They receive vacuous or genuine labels/exits as appropriate and create no perturbation support.
4. Select one complete next tuple including its actual radius, and build the dependent sequence with `Nat.rec` starting from the exact accepted θ₂/b₂/ε₂. Follow `actual_type_ii_descendant_relevel_limit/source/TypeIIRelevelLimitSequence.lean:43–79` for the accepted pattern, but do **not** call the old coarse `relevelLimit_holds` as a supplier for this refined sequence. Ensure `rseq n` is taken from the same single choice that produces `Θ (n+1), b (n+1), η (n+1)`.
5. Geometric scalar budgets follow from `η(n+1)≤η n/2`. For the finite telescoping inequality, each increment is bounded by `η j ≤ 2*η j - 2*η(j+1)`. Induct on `m` using absolute-value triangle and telescope. Strict nesting yields every later refined interior inside an initial refined interior by composing `P`; the per-step fixed-outside-parent law then gives equality with θ₂ off the original refined interiors. At `n=0` the inherited `|θ₂−θ₁|≤ε₀` and `2*ε₂≤ε₀` give the final uniform budget via the finite telescoping bound and triangle.

This is one substantive bounded packet, not one depth-two copy. `Θ 1` is the actual θ₃ with support in original depth-one refined interiors. It supplies arbitrary finite recursive stages and genuine scalar Cauchy bounds from the same θ₂. The established dyadic scalar control would permit a later scalar uniform-limit/gap and refined address-separation consumer (`TypeIIRelevelLimitAnalysis.lean:78–119` and `TypeIISpatialExitTarget.lean:136–152` are prior coarse patterns), but do not include a limit here. Strict inclusion and a fixed first-component tag do not yield decreasing physical diameter, survival of every component, singleton fibers, new per-port splitting at every deeper port, an ambient isotopy or shrinkability. Those remain genuinely separate geometric goals. No new ambient flatness, disk embedding, hairs, mapping cylinder, Casson standardness, DET or Poincaré claim.

Use existing bounded 240s / 8 GiB / 8M official driver and parent provider ordering/explicit overlay, preserve all attempts. Freeze raw/full literal and await root's exact approval before any proof compile. Scope meaningful files may split into all-depth geometry and actual continuation/same-base consumer, with exact source/object/log/env/std3/safety/actual dependency closure and full literal gate. No duplicate author or external queue revival.
