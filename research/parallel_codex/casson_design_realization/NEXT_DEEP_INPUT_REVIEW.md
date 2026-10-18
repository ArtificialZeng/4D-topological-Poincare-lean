# Next actual input: arbitrary-finite marked cancellation

Read-only review, 2026-10-18. No Lean source or frozen evidence was changed for this report. The recommended next theorem is a concrete finite geometric producer, not a new definition of a Casson handle or a certificate containing its desired standardness.

## Decision and exact next signature

Prove the following for the **existing** arbitrary-kink explicit/corrected filling:

```lean
-- Proposed theorem, not currently proved or claimed elaborated here.
theorem exists_arbitrary_finite_corrected_marked_pair
    {n : ℕ} (sign : Fin n → Bool) :
    ∃ H : Poincare4D.CassonGeneralConsumer.ZeroFilled sign ≃ₜ
        (Metric.closedBall (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius n) ×
          Metric.closedBall (0 : ℂ) Poincare4D.GlobalSelfPlumbing.normalRadius),
      ∀ p : Poincare4D.FiniteKinkPorts.OuterTorus n,
        H (Poincare4D.CassonGeneralConsumer.filledOuterInclusion sign p) =
          (⟨p.1, Metric.sphere_subset_closedBall p.1.property⟩, p.2)
```

`ZeroFilled sign` is literally `CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)`. It is not defined to be a ball. Its attaching tubes are the actual `ExplicitFiniteGeneratorTubes`, and `filledOuterInclusion` is the actual parent inclusion after `FiniteCorrectedOuterMark.correctedMark`. The conclusion must preserve every original longitude and every normal parameter, including the entire normal rim. It must not take a homeomorphism, framing certificate, or desired relative pair as an input.

This is the arbitrary-finite version of the already accepted `CassonFiniteStandardPair.exists_actual_finite_marked_pair`, whose parameter is **exactly `Fin 1 → Bool`**, not `Fin n → Bool`. At n=1 the proposed target is precisely its `OriginalCompactHandle`, with base radius8 and normal radius1/8. At n=0 the known zero-plumbing product is the genuine base case. The first new geometric test is n=2 with all four sign choices; proving another width-one iteration would not address it.

## Why this is an actual §5 input

Freedman §5, printed pp.393–395 (`freedman1982.txt`, lines1552–1672), allows an arbitrary finitely branching signed tree with no terminal path. At a vertex, the number of outgoing edges is the kink number of that **single parent handle**. The finite zero-framing calibration in p.394 footnote8 concerns filling all standard generators of that same parent and retaining its attaching solid torus as the standard pair. It is not merely a statement about finitely many disconnected one-kink parents.

The actual code already has the corresponding finite family: `FiniteKinkPorts` places the pair belonging to k at real centres `4*k ± 1`, and `FiniteKinkPlumbing.Space sign` is one outside disk bundle with n genuine signed self-plumbings. `CoreFramedTubeBridge.CorrectedNext` fills each actual generator tube with an actual zero-kink child. The proposed theorem therefore targets the geometric object required by that finite calibration, with prescribed full marking.

Once proved, its existing immediate consumers are substantive:

1. Generalize the already written `CassonMarkedFamily.childReplacement` from Fin1 children to children with arbitrary finite kink counts. The positive base-radius change to the literal zero-kink child leaves the normal coordinate unchanged. The parent tube comparison is the same full circle-coordinate/normal-coordinate equality currently proved in `explicitAttachMap_rescale` for the Fin1 case.
2. Feed these real maps to the existing `CassonGeneralConsumer.replacementOfRelativeMarking`. This fixes the whole host and commutes on each complete trace. It then cancels bottom layers of an actual finite ramified corrected tower, rather than changing its parent into an assumed standard object.
3. Repeat the actual-cap construction with one cap per actual generator. `isClosedEmbedding_childrenInclusion` for the sigma family and its injectivity give genuine nonvacuous pairwise disjointness; compactness, nesting, connectedness, complete traces and layer covers can be derived for the existing arbitrary `LevelTree`. In contrast, current `ActualLinearDefiningSequence.actualRegions` has width1 and proves same-level disjointness by `Subsingleton.elim`.

That produces the arbitrary-branching **target-side** finite regions and finite relative replacement maps needed by the accepted nonshrinking quotient machinery. It removes a specific current geometric hypothesis, rather than adding another model in which the regions are fields.

## What the existing family replacement does not prove

I read the current `FinitePairTrace`, `FiniteFamilyReplacement`, `CappedChildrenReplacement`, and `MarkedCappedChildren` bodies as well as the two actual-cap sources. Their apparently general index parameters must not be mistaken for this missing theorem:

- `finiteFamilyReplacement` permits an arbitrary family index, but each member is a filled **Fin1** block.
- `markedCappedChildrenReplacement` has an arbitrary n-kink parent and simultaneously replaces its filled Fin1 children. Its target is **`ZeroFilled parentSign`**, not a bidisk. The arbitrary-n parent is still there.
- `exists_two_level_one_kink_marked_pair` closes that target only after specializing the parent to Fin1 and invoking the one-kink theorem.
- The generic `replacementOfRelativeMarking` accepts arbitrary kink counts only because actual block homeomorphisms and the whole trace/host equations are explicit inputs. It does not construct those missing maps.

Consequently there is no formal induction from the current one-kink result to arbitrary n merely by applying the existing child replacement repeatedly. Such an argument always leaves the n-kink parent as its terminal target.

## The first real induction obligation

To reuse the one-kink pair rather than redo a global standardization, one needs an actual **relative splitting/recombination of this n-kink quotient into its single-kink pieces**, fixing the original retained outer attaching region. A plausible concrete approach cuts the common outside disk between the explicit port pairs and transports the actual generator tubes through those cuts, then applies the one-kink marked maps to the resulting pieces and glues along their complete cut faces.

The centre separation estimate alone does not prove this splitting: the actual whole generator tubes are transported through `CommonSpace`/`actualMap`, and disjoint tube images do not by themselves give a boundary-connected-sum identification of the whole parent filling. All of the cut-face maps, overlaps, collar charts and outer-mark reconstruction must be proved on the existing quotient. Nor may a homeomorphism of attaching *sets* replace the prescribed pointwise normal/longitude equation. This relative splitting is the first missing geometric proof obligation in a genuine n-induction, not a missing generic adjunction lemma. No such splitting is assumed by the proposed endpoint above.

## Exact link to the accepted end consumers, and limits of this input

`CassonDecompositionEnds.Regions` takes literal finite compact nonempty nested disjoint regions. `ComponentFibers` identifies their whole branch intersections with connected components when the finite regions are connected. Their original intersections can be nondegenerate. `QuotientEnds` obtains the actual quotient end topology without selecting continuous point representatives.

`ControlledQuotientExtension.extensionHomeomorph` still needs a geometrically shrinking compact **source** scheme and an actual homeomorphism of the two full limit complements preserving every finite region. It derives continuity into the target quotient. The theorem does not construct those finite geometric maps or make the original target regions shrink. The proposed arbitrary-n pair is a direct finite building block for coherent target shell/complement comparisons, not a substitute for them.

In particular, even after this next theorem:

- The raw `InfiniteBranchingPlumbingTower.Limit` uses earlier raw/chosen attachments. Its full marked diagram is not automatically the later explicit/corrected one. All child tori, radius changes and twists require an actual compatible diagram comparison. Its nonattaching physical boundary must still be removed and the open root-normal disk retained before calling it the Casson-handle pair.
- Neither the current unary cap residual nor a new general cap family has yet been certified as the **standard ramified Whitehead defining sequence and standard unknotted slice handles** described on pp.394–395. A C0 marked ball pair does not alone establish the required relative smooth slice/link identification. Defining “Whitehead” to mean the newly chosen images would conceal this obligation.
- Theorem5.1 additionally needs actual relative mitosis inside the old six-stage tower, preserved first four spines, and boundary-fixed ambient engulfing of the upper components into small disjoint balls. These are not consequences of filling a finite parent. Printed pp.396–397 use exactly this geometry to construct the shrinking source and complement comparison.
- The design of pp.399–403 requires coherent six-stage labels on a dyadic tree, actual relative embeddings supplied by5.1, agreement through `6(n+1)` stages for common prefixes, and controlled frontier intersections. An arbitrary `LevelTree` or a unary defining sequence is not this labelled design.
- Section6, pp.405–409, forms holes-plus and gaps-plus using real threading disks. Its four disk conditions include disjointness, avoiding later boxes, at most one point per Whitehead component, and at most one disk per component. The original holes/gaps have noncellular circle-type point inverses. Thus the target quotient alone is not α's domain/result and does not prove α shrinkable; the original continua must not be assumed singleton.

There is therefore an exact finite-stage connection to the published construction, but no claimed completed implication from this one new producer to Theorem5.1, α/β approximation, Casson standardness or DET.

## Historical note and review boundary

`FREEDMAN_5_1.md` correctly records the deep reembedding and engulfing obligations. Its older statements that the one-kink marked pair and its standard-slice coordinate candidate were still uncompiled are historical, superseded by the accepted `ActualFiniteMarkedPair` and actual-cap evidence. They must not be reused as descriptions of the current one-kink status. Conversely their success does not remove that report's general branching, reembedding, framing-diagram and design obligations.

Sources read for this decision: local Freedman §5–6 (lines1535–2375, printed pp.393–413), `CONSUMER_CONTRACT.md`, `REPORT.md`, both actual-cap Lean sources, the four end-decomposition interfaces including the full controlled-extension theorem, the actual Fin1 marked-pair statement/proof, and the current finite-family/marked-child consumers. This report supplies one next concrete theorem signature; it contains no newly proved Lean theorem or new axiom.
