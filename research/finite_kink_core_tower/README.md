# Actual finite single-kink core towers

`formal435/Poincare4D/FiniteKinkCoreTower.lean` constructs all finite stages of the actual single-kink core tower. Its input is the shared actual `ActualKinkLoop.CoreData`; applying every construction to `ActualKinkLoop.model` gives the polynomial-core instance.

The recursive construction is:

```text
stage 0 = the actual singular disk image K,
stage (n+1) = AdjunctionSpace childBoundary (terminal_n ∘ boundaryLoop),
terminal_0 = id_K,
terminal_(n+1) = the actual new quotient child map.
```

`RawStage` stores only a carrier, its topology, compactness, the Hausdorff property, the actual terminal continuous map, and its closed-embedding proof. It has no retraction, homotopy type, nullity, stage-filling, or future shrinking field. The successor package proves the required topological properties using the actual adjunction of the embedded child boundary and the embedded terminal marked loop. `stage` is an actual Nat recursion on these packages.

## Relative gluing is proved, then used recursively

The generic step starts with actual maps `j : K → X`, `r : X → K`, and an actual homotopy from `id_X` to `j ∘ r`, fixing `j(K)`, with `r(jx)=x`. This hypothesis is supplied by the previous stage's proved retraction when building the tower; it is not included in its raw definition.

Two actual quotient maps connect the successor `Y` with the already constructed two-core adjunction `d.Next`:

- `collapse : Y → d.Next` sends the new child identically to the reference child, and the old parent through `r` into the reference old core;
- `expand : d.Next → Y` sends the child to the actual new child and the old reference core through `j` into the parent.

Both are continuous quotient lifts. Their gluing equations use the actual attaching relation and the actual identity `r(jx)=x`. The parent homotopy descends through the adjunction, fixing the entire child, and goes from `id_Y` to `expand ∘ collapse`. Joint continuity is proved by the product quotient theorem and the actual product-sum distribution homeomorphism.

The previously proved actual child-fixed homotopy of `d.Next` is then composed with `collapse` and `expand`. Its starting map is `expand ∘ collapse`; its ending map is the new child inclusion composed with the actual retraction `retraction_Next ∘ collapse`. Concatenating these actual homotopies gives `exists_next_retraction`, including pointwise fixation of the entire child at all times. This is a proved relative gluing lemma, not a gluing oracle or an abstract homotopy-type assertion.

## Every actual finite stage

`stage_retraction d n` proves by Nat induction that each constructed stage retracts onto its actual terminal core and has an actual homotopy from its identity to the terminal inclusion composed with that retraction, fixing the terminal core throughout. The zero stage uses the identity and its constant homotopy; the successor uses the proved relative gluing construction.

The resulting public objects include:

- `terminalRetraction d n` and `terminalHomotopy d n`, with the exact retraction and terminal-fixed formulas;
- `strongDeformationRetractTerminal d n`, in the reference's actual `StrongDeformationRetract (range terminal)` interface;
- `homotopyEquivTerminal d n` and `homotopyEquivCircle d n`, actual equivalences whose inverse map is the terminal core inclusion composed with the marked circle map.

No theorem assumes that all finite stages have a circle homotopy type; the equivalences are constructed from the actual recursive adjunctions.

## Every actual successor kills the whole old stage

`successorInclusion d n` is the actual lower quotient map from stage `n` to stage `n+1`. `lower_nullhomotopic` restricts the descended parent homotopy to this old copy, obtaining a homotopy to `expand ∘ oldInclusion_Next ∘ r`. The reference two-core old inclusion is already nullhomotopic by the actual child disk filling and marked-circle generation theorem. Composition therefore proves nullhomotopy of the entire old parent inclusion.

Applying this to the actual stage retraction proves `successorInclusion_nullhomotopic d n` for every natural `n`. `successor_kills_all_classes d n x g` then gives the exact identity

```lean
FundamentalGroup.map (successorInclusion d n) x g = 1
```

for every basepoint and every old-stage fundamental-group element. The construction thus extends genuinely to every finite depth and does not stop at the two-core case.

## Scope and verification

These are compact Hausdorff singular two-dimensional core adjunction spaces. This module supplies no four-dimensional regular neighborhoods, framings, open interiors, or open-embedding stage system. In particular, these stages cannot be passed directly to the open-embedding `SeqSystem` connectivity theorem. A four-dimensional tower or a different infinite core-colimit theorem still requires its own actual construction and hypotheses. Casson-handle standardness and the four-dimensional Poincare benchmark remain unproved by this module.

Lean 4.35.0-rc3 built the full frozen module with 3411 jobs, no warnings and no errors. The axiom audit checks all 28 public declarations plus the raw-stage constructor and six primitive projections: 35 checks in total, all using only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or extra axiom occurs. The source hash is `d6940a7cbd8b7256038e2a63bb6e979767147c0025f4d4b4acca76c648bb35ec`.

Commands, logs, checked declarations, and hashes are recorded in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log`. The new source and its three immediate project dependencies remained unchanged during verification. No earlier module, reference source, or aggregate was edited.
