# Casson FR dispatch specification — bounded, source-level findings

Status: **SPECIFICATION BLOCKED for an infinite Kirby-zero certificate; one exact bounded ORIGINAL-model calibration target is identified below.**

This report is a narrow static read, not a new proof, architecture change or completion estimate. No Lean source, task queue, other author's files or Git metadata is changed. No compiler/model is run. Existing source proofs are identified as such; compilation or independent acceptance is not reasserted here.

## 1. Exact source roots and scope

- C = `/Users/zeng/Lean4D-worktrees/claude/`.
- P = `/Users/zeng/Lean4D-worktrees/claude/stable435/formal/Poincare4D/`.
- Read C `research/git_claude/casson_lane_plan/PLAN.md`, especially FR, and C `research/core_casson_target/CandidateTargets.lean` / `MODEL_AUDIT.md`.
- Followed only their named/imported tower, marking, tube, corrected-attachment and finite-marked-pair files, plus the exact CassonPairReduction target and DET plan CH interface. No whole-project content search or research re-audit was performed. The brief filename lookup within P located the now-nested finite cancellation files.

PLAN's shorthand `FiniteMarkedPair.lean` is really
P `Freedman/Casson/FiniteCancellation/FiniteMarkedPair.lean`, not a file at the top of P.

## 2. What literally carries the infinite child attachments

All names below have prefix `Poincare4D.`.

| Literal declaration | Actual file | Meaning relevant to FR |
|---|---|---|
| `FiniteBranchingPlumbingTower.LevelTree` | P `BranchingData.lean:12` | Widths, finite kink counts, signs and child incidence only. No normal framing/trivialization/comparison datum. |
| `FiniteBranchingPlumbingTower.childCount`, `.childSign` | P `BranchingData.lean:38–39` | Extract the next actual block's count/sign from the same tree. |
| `FiniteBranchingPlumbingTower.frontierPort` / `.attachingFamily` | P `BranchingData.lean:54`, `:85` | Parent map uses **`FiniteKinkGeneratorTubes.tube`**, with `FiniteOuterCoordinates.torusCoordinates` normal-radius rescaling. |
| `FiniteKinkMarkedAttachment.childMark` | P `FiniteKinkMarkedAttachment.lean:18` | Exactly `fun a => ⟨a.1, FiniteKinkPlumbing.outerMark (sign a.1) a.2⟩`. It uses the RAW child mark. |
| `FiniteKinkMarkedAttachment.Space` | P `FiniteKinkMarkedAttachment.lean:45` | Ordinary `AdjunctionSpace (childMark sign) (parentMark f)`. |
| `FiniteBranchingPlumbingTower.presentation` / `.Stage` / `.attachingMap` | P `BranchingTower.lean:15`, `:24`, `:26` | Recurses by that ordinary RAW-child adjunction at every level. No corrected attachment is substituted. |
| `FiniteBranchingPlumbingTower.attaching_coherence` | P `BranchingTower.lean:79` | Full raw `outerMark` gluing equation, not a corrected child-mark equation. |
| `InfiniteBranchingPlumbingTower.system` / `.Limit` | P `InfiniteBranchingTower.lean:71`, `:81` | Sequential limit of those same stages after removing the next trace. |
| `InfiniteBranchingPlumbingTower.Boundary.rootMark` | P `InfiniteBranchingBoundary.lean:95` | Actual full root outer marking, via the actual whole-stage inclusion. |
| `CoreCassonTarget.retainedSet` / `.CandidateCassonSpace` | C `research/core_casson_target/CandidateTargets.lean:55`, `:59` | Deletes other physical boundary but retains the open root attaching region in that RAW limit. Deleting boundary does not redefine the already performed child attachments. |

There is a genuine infinite manifold/quotient construction here. Its combinatorial universality, boundary atlas, source topology and embeddings do not by themselves certify the desired normal framing.

## 3. What framing/comparison data really exist

### 3.1 Actual twist and zero-count data: YES; identification with infinite Kirby-zero data: not supplied

P `FiniteCorrectedOuterMark.lean:21`, `:32`, `:61` defines:

```text
correction sign = -2 * sum_k (if sign k then -1 else 1)
markingTwist sign = outerTwist n (correction sign)
correctedMark sign = outerMark sign ∘ markingTwist sign
```

Its `correction_eq_actual_normalIndex`, `markingTwist_normal`, `markingTwist_normal_parameter`, `normalCircle_winding_positive` and full `correctedMark_product_formula` are concrete normal-index / entire solid-torus parameter statements. P `FiniteCorrectedIndex.lean` computes the actual normal-field determinant sum. P `FiniteFrameTransport.lean` transports ordered derivative-frame determinants across chart overlaps.

These are not a definition or proof that a child attaching tube is Kirby-zero relative to its parent's actual framed handle. The source docstrings explicitly disclaim that identification. `range_correctedMark` (`FiniteCorrectedOuterMark.lean:81`) gives equality of SETS, not equality of full normal parameters.

### 3.2 Exact raw-versus-corrected gluing diagnostic: YES, with a twist

C `research/core_casson_target/CandidateTargets.lean:115` proves
`CoreCassonTarget.raw_attachment_on_corrected_mark`:

```text
rawChildInclusion (correctedMark childSign a)
  = rawParentInclusion (rawAttachMap (markingTwist childSign a)).
```

The positive twist is present on the entire solid torus, not just its central circle. `FiniteKinkActualChildren.isClosedEmbedding_parentInclusion`, `.isClosedEmbedding_attachMap` make the composed parent leg injective. Consequently one cannot simply delete this twist in a proposed full-parameter equality. This is a source-level obstruction to that particular equality, not a proof that the underlying setwise candidate Casson pair is false. Root SET equality also does not dispose of internal child twists.

### 3.3 Old chosen tube versus literal periodic tube: not the same contract

P `BoundaryPeriodicTube.lean:54–79` selects a tube from an existential whose exposed conclusion records embedding, central circle and open interior embedding. It does not expose a full normal parameter formula. P `BoundaryProtectedTube.lean` restricts that chosen tube. P `FiniteGeneratorTubes.lean` transports and restricts it again. These are the maps actually used by `BranchingData`.

P `ExplicitFiniteGeneratorTubes.lean:93`, `:154` instead retains the entire actual periodic Re/Im transverse-coordinate formula. `.coreCircle_eq_original` (`:164`) identifies centers only, and its source explicitly says it does NOT identify the full old chosen map. Exposed center/embedding data alone are compatible with integer normal twists; they are not a full framed comparison. No full old/explicit tube comparison is supplied on the audited dependency path.

### 3.4 Explicit corrected finite attachment: EXISTS, but is a different adjunction

P `Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.lean` defines:

- `CoreFramedTubeBridge.explicitAttachMap` (`:19`): parent leg uses `ExplicitFiniteGeneratorTubes.tube`.
- `.correctedChildMark` (`:66`): child leg uses `FiniteCorrectedOuterMark.correctedMark`.
- `.CorrectedNext` (`:91`): their actual adjunction space.
- `.corrected_coherence` (`:147`): entire corrected-child gluing equation.
- `.inverseTwistedAttachMap` (`:84`): explicit parent leg composed with the INVERSE child twist.
- `.reparamHomeomorph` (`:216`): `CorrectedNext` is homeomorphic to the raw-child adjunction whose parent leg is `inverseTwistedAttachMap`. Both underlying parent/child pieces are fixed by this reparameterization.

That last theorem does NOT identify `CorrectedNext` with `FiniteKinkActualChildren.Next`: the latter uses the OLD parent tube WITHOUT the inverse twist. It explicitly disclaims that old/new framed comparison.

## 4. The finite success is real, but its domain must not be confused

The actually read arbitrary-finite theorem is

`Poincare4D.CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair`

at P `Freedman/Casson/FiniteCancellation/FiniteMarkedPair.lean:321`:

```text
∀ sign : Fin n → Bool,
  ∃ H : ArbitraryFinite.Filled sign ≃ₜ ArbitraryFinite.CompactHandle n,
    ∀ p, H (ArbitraryFinite.outerIn sign p) = (p.base, p.normal).
```

P `.../FiniteMarkedPairBase.lean:15`, `:21`, `:25` defines that `Filled` as
`CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)` and its outer marking by the corrected parent inclusion. The one-kink `CassonFiniteStandardPair.exists_actual_finite_marked_pair` is similarly consumed by `.exists_marked_pair_one`.

By contrast C `CandidateTargets.lean:94` defines `CoreCassonTarget.FilledParent` as
`FiniteKinkActualChildren.Next sign (fun _ => 0) (fun _ => Fin.elim0)`, using the old raw parent tubes. Thus the existing finite theorem is not definitionally a proof of `CoreCassonTarget.CandidateFiniteCancellation`, even for n=1. For zero-kink CHILDREN the child correction is zero, so this first finite mismatch isolates old-versus-explicit parent tube framing; it does not yet test nonzero-kink child twists.

## 5. ONE bounded raw dispatch target that is already expressible

A first calibration test on the ORIGINAL model, with only one raw sign input, is the n=1 specialization of the existing `CandidateFiniteCancellation`. Its full proposed Lean statement is:

```lean
-- Proposed specification ONLY; NOT compiled or proved by this report.
theorem raw_one_kink_filling_marked (sign : Fin 1 → Bool) :
    ∃ h : Poincare4D.CoreCassonTarget.FilledParent sign ≃ₜ
        Poincare4D.CoreCassonTarget.StandardCompactHandle 1,
      ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus 1,
        h (Poincare4D.FiniteKinkActualChildren.parentInclusion sign
            (fun _ => 0) (fun _ => Fin.elim0)
            (Poincare4D.FiniteCorrectedOuterMark.correctedMark sign a)) =
          (⟨a.1.val, Metric.sphere_subset_closedBall a.1.property⟩, a.2)
```

No successful framing, homeomorphism, isotopy, cancellation or comparison certificate is an INPUT. The output tests the entire original normal disk, not just the core circle. It is a necessary geometric calibration for interpreting the existing raw model by Freedman's finite filling criterion (footnote 8, as cited in the supplied MODEL_AUDIT), not a sufficient infinite Casson standardness theorem. Existing explicit-corrected finite standardization may be reused only after an actual old-to-explicit framed comparison is proved. Do not pass its result at the mismatched type, and do not schedule a duplicate proof of the already closed explicit-corrected theorem.

Truth/provability of this ORIGINAL chosen-tube statement is not settled by this static report. The exposed old-tube choice contract is insufficient to infer its required integer framing. If the proposed proof needs that missing information, report this as a concrete model/comparison obligation rather than adding it as a successful input or redefining the target space.

### Precise infinite definition/comparison gap

Even closing the preceding finite test would not complete FR. On the inspected import path there is no infinite corrected-stage/limit construction using `.CorrectedNext` or `.inverseTwistedAttachMap`, no coherent relative stage comparison from the RAW `BranchingTower.presentation` to such a construction, and no geometric parent-relative normal-framing realization that classifies the RAW chosen tube and child markings together as Kirby zero. `LevelTree` stores none of those data.

A specification claiming a raw infinite `IsKirbyZeroFramed` theorem therefore currently lacks its geometric predicate/reference comparison, not merely a proof body. Naming an opaque predicate or declaring it equal to `True`, or replacing its producer by a framing-success premise, would not solve the gap. Equally, demanding `childMark = correctedChildMark` with the parent map unchanged conflicts with the existing twisted gluing diagnostic in general. No architecture retarget is authorized by this report.

## 6. Actual downstream consumers and dispatch decision

The existing candidate terminal remains
`Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard`
(C `CandidateTargets.lean:88`), whose pair is on the RAW retained limit.

The actual compiled Casson reduction already points to this SAME candidate pair:
`Poincare4D.CassonPairReduction.cassonPairReduction`, C
`research/git_claude/casson_pair_reduction/source/CassonPairReduction.lean:348`, has
`CassonPairReductionTargets.cassonPairReductionTarget` with value
`∀ T, CompactifiedBetaData T → CoreCassonTarget.CandidatePairStandard T`
(`CassonPairReductionTarget.lean:95`). This is the concrete consumer any Beta/design producer must serve; it does not insert or certify the missing framing/model comparison.

DET plan node CH consumes the candidate terminal as a DOCUMENTED interface. Its `ActualZeroFramedCassonTowerRealizations` and collar/framing matching are explicitly separate obligations; the plan calls them type sketches. No real producer or compiled consumer for that sketch was found in this narrow read, and this report does not promote a plan name to an existing theorem.

**Dispatch decision:** FR is an actual soundness prerequisite. It is reasonable to give Claude the bounded original one-kink calibration/comparison problem above, with the explicit-corrected finite result as reuse, or to ask for a concrete geometric definition/comparison proposal. It is not yet sound to tell Claude simply to prove that the existing infinite raw marks “equal the corrected zero marks,” or to give it a large raw-candidate DES/EDW producer while silently treating the finite corrected-space result as the missing identification. B-JH / genuinely independent point-set leaves can proceed separately without pretending to discharge FR. No progress weights or existing architecture were changed here.
