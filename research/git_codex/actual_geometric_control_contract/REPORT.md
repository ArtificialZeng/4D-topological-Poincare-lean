# Geometric-control contract and genuine first-four protection

**CP0: typechecked OPEN model-comparison and compactification targets. CP1: proved original cap-block prefix protection.** Official435 and the unique assembled gate passed ALL43/std3/safety. This does not prove Mitosis or Freedman Thm5.1 and does not change the overall 49% estimate.

## Paper target and existing objects

Source: local `research/sources/freedman1982.txt`, requested lines1536–1718, plus preceding Theorem4.5. Printed p.392 was also checked against the original PDF to resolve the OCR indices.

- **p.392, Mitosis Thm4.5:** inside an arbitrary T6 produce T13, with first-three core agreement and the stated complement π1 isomorphism. The text explains 13=6+6+1 and the replication/π1-killing role.
- **p.393, Thm5.1:** for arbitrary `(T6, ∂−T6)`, produce an S–B handle K embedded as a pair, with the entire attaching region identical, frontier meeting the ambient boundary only there, smoothness except the nonmanifold points of Fr+K, and **first-four** core agreement.
- **pp.394–395:** the signed tree is realized by standard-generator, zero-framed attachments. Footnote8 specifies the marked standard filling criterion. The Wn are unknotted, unlinked standard slice families; the paper KQ collapses their component decomposition. A generic branch quotient does not by itself establish that geometric realization.
- **pp.396–397:** the proof uses actual Mitosis followed by engulfing of a 1-complex spine to place later six-stage components in mutually disjoint small closed four-balls. Tail inclusions require π0 isomorphism/π1 zero and diameters tending to zero. These geometric producers are still missing.

The directly inspected original definitions distinguish three objects:

| Existing object | Actual meaning and limit |
|---|---|
| `Poincare4D.FiniteBranchingPlumbingTower.Stage T 5` in `stable435/formal/Poincare4D/BranchingTower.lean` | Original **unfilled raw** six-layer topological adjunction: Stage0 is already the first root kinky block. Compactness, Hausdorffness and closed inclusions are proved. These inspected interfaces do not identify every arbitrary smooth zero-framed paper T6. |
| `ArbitraryTree.RootHandle T`, `cap`, `nodeEmbedding`, `actualRegions` in `ActualTreeRegions.lean` | Original compact bidisk with actual cap images. The parent is filled by zero-kink caps through the original finitePair. Its ambient D4 cannot be inverted into an identification of arbitrary unfilled T6. |
| `Windows.Window` and `InfiniteCorrected.BlockUnion` | The finite window has terminal caps and proved coordinates to a compact handle. The infinite block union uses corrected original seams and has its established complement comparison. Neither claim supplies the missing raw/smooth/zero-framed geometric recognition. |

Only related direct stage/core interfaces were read; no repository-wide proof audit or rebuild was performed.

## CP0: exact open comparison, not an assumed certificate

The first local raw/corrected marked comparison question is defined, without sorry/axiom, as:

```lean
RawCorrectedFullTraceQuestion
  (s : Fin n → Bool) (m : Fin n → ℕ) (t : ∀ k, Fin (m k) → Bool) : Prop
```

It asks for OUTPUTS `P : Space s ≃ₜ Space s`, `C k : Space (t k) ≃ₜ Space (t k)` and `a k : OuterTorus (m k) ≃ₜ OuterTorus (m k)`, with the three complete equations:

```lean
P (FiniteKinkPlumbing.outerMark s z) =
  FiniteCorrectedOuterMark.correctedMark s z
C k (FiniteKinkPlumbing.outerMark (t k) z) =
  FiniteCorrectedOuterMark.correctedMark (t k) (a k z)
P (FiniteKinkActualChildren.attachMap s m k z) =
  CoreFramedTubeBridge.explicitAttachMap s m k (a k z)
```

All whole solid-torus trace parameters, including the normal disk and rim, remain explicit. This is an **unproved existence question to attack or diagnose**, not a claim that it is automatically true. The component/trace changes are outputs, never input certificates used to claim geometric control. Even a topological solution must still address smoothness, the preferred framing and geometric recognition; arbitrary explicit trace changes cannot silently be counted as zero-framing.

Exact original paths: raw parent attachment is in `stable435/formal/Poincare4D/FiniteKinkChildrenAttachment.lean`; original raw child mark and adjunction are in `FiniteKinkMarkedAttachment.lean`. Corrected definitions are in `stable435/formal/Poincare4D/Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.lean`.

The latter's existing `reparamHomeomorph` does **not** prove this question. It compares corrected-child/explicit-parent adjunction with raw-child/**inverseTwistedExplicit-parent** adjunction, preserving whole pieces. It does not compare the old raw generator attachment with that parent leg or supply the required parent-outer twist. This precise mismatch is the next actual local geometry target before identifying the models.

`MarkedSBCandidateTarget T` is also typechecked as an OPEN output structure: it must produce a nonterminal index tree Q, an embedding of the existing `(actualRegions Q).Space` into the actual raw `Stage T 5`, a full attaching formula via the explicit base-radius trace rescale, and equality of the actual quotient first-four core **sets** with the raw first-four core set. `MarkedSBCandidateExists T` merely names its unproved nonemptiness. There is no theorem asserting it for arbitrary T or certifying finite-leaf cases.

This deliberately weaker topological candidate does **not** encode or establish arbitrary smooth T6 recognition, identification with the paper's KQ, the ambient boundary/frontier clause, smoothness, pointwise core identification, Mitosis, π1-negligibility, small-ball engulfing or diameter decay. It must not be called a complete formalization or proof of Thm5.1. The structure's desired embedding is an **output goal**, not a producer premise.

## CP1: actual consumer of the original subtree producer

`extendSubtree_shallower_block` proves, for every original finite tree address and every relative whole-node h:

```lean
∀ e, e < d → ∀ w p,
  extendSubtree T d v h hh (nodeBlock T e w p) = nodeBlock T e w p
```

It fixes **every point of every entire original block** at every strictly shallower depth, including unrelated branches. The immediate ancestor block is fixed by original `extendCap_block`; the other same-level parent blocks follow original same-level region disjointness; earlier blocks follow induction up the actual parent chain. The two incomparable-block statements specialize the existing actual whole-subtree laws to the entire original block. `extendSubtree_shallower_coreDisk` explicitly retains every earlier original `FiniteKinkCore.coreDisk` point.

`FixesBlockPrefix T N G` uses block levels `<N`. Therefore:

- `extendSubtree_firstFour`: **d≥4** protects exactly levels **0,1,2,3**. The root at depth0 is the first block layer.
- `extendSubtree_firstFive`: **d≥5** protects levels **0,1,2,3,4**, hence also the first four.

This establishes the genuine original cap-model prefix-marking obligation useful for later Thm5.1 work. It does not identify those filled-model blocks with every paper T6 or turn prefix protection into Mitosis/diameter control.

## Verification and freeze boundary

Official Lean4.35.0 final `GeometricControlContract-004` and `ActualBlockPrefixProtection-002` passed with empty logs. Earlier local elaboration fixes and logs are preserved. The sole assembled `Audit-001` passed **33 contract-owned + 10 proof-owned = ALL43** with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) and rejection of owned axiom/unsafe/partial/implementedBy. It prints 19 terminal types, both complete goal definitions and nine explicit axiom inventories. Typechecking an open goal is not a proof of its nonemptiness.

Separate internal read-only source semantics review: CP1 PASS; CP0 honest open targets, with all omitted Thm5.1 clauses and reparametrization limits identified. No concrete defect was found in the proved prefix laws. The review compiled, edited and committed nothing; this is not a human expert or integration L2 certificate.

Frozen subtree dependency: **6ee39dae02cfc345be24d344db6969d6ce1a8bcc**. Original inspected stage/core/attachment interfaces: **611ef5cffea2c42b666ac9d690cf3b0d47e70126**. Four unique direct imports and their first existing objects are recorded in `direct-imports.json`; no dependency rebuild or recursive hash census occurred. Old mathematics and Claude/DS/native sources remain unchanged; root owns Git.

**Stop here:** CP0 provides the exact raw/corrected full-trace question; CP1 closes the real earlier-block protection consumer. The next producer should address that marked geometry/recognition gap, with a proof or a concrete obstruction. No further generic extension API is added. Mitosis, Thm5.1, six-stage control, shrinking, CH and DET remain MISSING.
