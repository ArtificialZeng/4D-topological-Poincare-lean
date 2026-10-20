# Actual same-Q closed collar data at every physical frontier point

Task `CX-ACTUAL-FRONTIER-CLOSED-COLLAR-DATA`. The output is actual LOCAL compact closed one-sided collar data for Connelly's finite assembly. This packet does not assert a global collar, an ambient isotopy, a handle exchange, a product cobordism, or the original theorem.

## Exact original data and literal spaces

Input is an original `FiniteStageGeometry R low mid deep hmd` value D and **ANY already selected** `Q : FinitePhysicalRetainedFamily (stageFamily D)`. No canonical replacement Q is selected. Define

```
actualTail D Q = Aplus R mid
  (fun i => (Q.family.Sb i).calibrated)
  (fun j => (Q.family.St j).calibrated)
X = actualTail D Q                  -- the actual closed subset subtype
B = frontier (actualTail D Q)       -- the actual ambient frontier subtype
boundaryInclusion D Q : C(B, X)    -- the literal inclusion
bottomMark D Q = Subtype.val ⁻¹' range (bottom (U : Set P))
topMark D Q    = Subtype.val ⁻¹' range (top    (U : Set P)).
```

This is Q.family's NEW enlarged tail, not D.Aplus, and no whole-set equality with the old tail is used. `actualTail_closed` is proved directly by Q.family.isClosed. The inclusion's continuity, actual range identity and closed embeddedness are proved internally; no desired map e or embedding assumption is added:

```
boundaryInclusion_isClosedEmbedding D Q
boundaryInclusion_range D Q :
  range (boundaryInclusion D Q) = Subtype.val ⁻¹' frontier (actualTail D Q).
```

## Main actual theorem

`exists_actual_closed_physical_collar_patch D Q x O hO hxO` accepts an arbitrary actual frontier point x and **ANY ambient open neighborhood O of x**. It supplies ONE value

```
d : ClosedCollarPatch (actualTail D Q) (actualTail_closed D Q) O x.
```

That actual record contains, with its existing proven fields:

- `d.carrier : Set B`, compact;
- `d.inner : Set B`, open, containing the same x, and contained in the same carrier;
- `d.collar : C(d.carrier × Set.Icc 0 1, X)`, a closed embedding;
- `d.zero`: at time zero it equals the literal boundary inclusion of its base;
- `d.controlled`: **every** point of the full closed product maps into O in the literal W;
- `d.open_image`: the image of `{(b,t) | b ∈ d.inner ∧ t < 1}` is genuinely open in X;
- `d.center_image`: that open image contains the literal included x.

The theorem additionally proves on this SAME d:

```
∀ z, d.collar z ∈ range (boundaryInclusion D Q) ↔ (z.2 : ℝ) = 0
∀ z, d.collar z ∈ bottomMark D Q ↔
       boundaryInclusion D Q z.1.val ∈ bottomMark D Q
∀ z, d.collar z ∈ topMark D Q ↔
       boundaryInclusion D Q z.1.val ∈ topMark D Q.
```

The physical laws hold simultaneously on the **entire closed product**, including its base-patch boundary and times zero and one. They are setwise laws, not claims to fix every physical point. No different collar is chosen for the two physical subsets.

## Actual construction and the common witness

The existing complete atlas supplies all three real frontier branches for the same Q. In the interior, the model is `ℝ × (Fin 4 → ℝ)` and both physical subsets are absent throughout its source. At the bottom and top, the existing model is `((ℝ × (Fin 3 → ℝ)) × Set.Ici 0)`. The actual homeomorphism `Homeomorph.prodAssoc` changes this source to `ℝ × ((Fin 3 → ℝ) × Set.Ici 0)` using the existing `changeSource` construction. It preserves the actual chart target and all full-source formulas. The independent halfline coordinate is the physical marker; the opposite physical end is absent throughout the source.

The local compactness of the halfline is **proved internally** from `isClosed_Ici.locallyCompactSpace`; no false boundaryless model or new local compactness assumption is used.

`exists_marked_closed_patch_at_frontier` first derives the actual inverse chart's zero normal coordinate from the proven frontier-slice theorem. It then calls the existing `exists_controlledBand` **once**, inside the supplied O, and constructs the existing `ofControlledBand` record once. Every marker is evaluated on that same band and collar by `oneSidedCollar_physical_iff`. Transport of the resulting entire existential back to the literal original x retains the common witness. The two-marker helper uses a Bool-indexed marker family to enforce this common-witness property in the proof itself.

The final actual theorem specializes that helper to the literal bottom and top physical subsets. The compact carrier, full closed source safety, exact frontier intersection and true open image are supplied by the previously compiled one-sided construction; they are not replaced with assumptions or inferred merely from compact embeddedness.

## Exact dependencies and validation scope

Root-specified proof dependencies:

- `20b900259`: local frontier zero-slice API;
- `4c63a8f69`: controlled local relative product patch;
- `5f42f977b42612cd9e06ba2177576725d009dc99`: closed compact one-sided collar and actual open image;
- `80ee53e3470294eb099e88d9fde520fbcb764a5f`: complete same-Q actual physical frontier pair atlas.

`MarkedClosedCollarPatch.lean` and `ActualFrontierClosedCollarData.lean` are the only new mathematical modules. Existing source and objects are reused without re-auditing or rebuilding the entire preceding library. The final receipts are `MarkedClosedCollarPatch-003` and `ActualFrontierClosedCollarData-003`, both official Lean4.35.0 exit0 with empty logs. The one all-owned transitive axiom/safety audit and exact source hashes are recorded in REPORT.json and READY_FOR_COMMIT.json. Earlier compiler failures and the intermediate style warning are preserved but not used as final acceptance evidence.

The primary mathematical consumer is Connelly1971, printed180–181, finite closed local collars. This supplies its ACTUAL per-frontier-point geometry for the root's forthcoming global assembly. Finite peak functions, depth lowering, MappingCylinder local H, global push induction, terminal extraction, compact/cofinal support bands and actual handle traces remain their existing authors' separate tasks; none is duplicated or asserted here.

No Git, Engine, UI, historical source, or other scope was modified by this author. The user-facing original theorem remains incomplete.
