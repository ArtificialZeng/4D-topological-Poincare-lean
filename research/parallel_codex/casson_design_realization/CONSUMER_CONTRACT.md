# General consumer first: what this concrete instance can and cannot discharge

Date: 2026-10-18. Frozen predecessors are read-only. This document is a contract analysis, not a proof of the displayed general obligations.

## The actual existing target and the marking issue

The existing precise general proposition is `CoreCassonTarget.candidate_cassonHandle_standard` in `research/core_casson_target/CandidateTargets.lean`:

```lean
∀ T : FiniteBranchingPlumbingTower.LevelTree,
  (∀ n v, 0 < T.kinkCount n v) →
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    h '' range (attachingMap T) = range (standardAttachingMap T)
```

Here `CandidateCassonSpace T` is the actual raw direct limit with all physical boundary deleted except the original root circle × **open** normal disk. It is not the entire raw direct limit, its interior, or a model defined to be a standard handle. Identification of this candidate with Freedman's geometric Casson handle remains an obligation. `BranchingData.attachingFamily` uses the earlier chosen tubes and raw child outer marks. The accepted finite marked result instead concerns `CoreFramedTubeBridge.CorrectedNext`, the later literal periodic tubes, and corrected child marks. No theorem transporting this whole multi-level diagram, all full tori and framings, is currently available.

## Geometric input A: finite marked realization, not infinite recognition

The exact finite cancellation obligation needed before recursively realizing a general tree is the following (all symbols are existing actual objects):

```lean
∀ {n : ℕ} (sign : Fin n → Bool),
  ∃ H : CoreFramedTubeBridge.CorrectedNext sign
      (fun _ => 0) (fun _ => Fin.elim0) ≃ₜ
      (closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n) ×
        closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius),
    ∀ p : FiniteKinkPorts.OuterTorus n,
      H (CoreFramedTubeBridge.parentInclusion sign
          (fun _ => 0) (fun _ => Fin.elim0)
          (FiniteCorrectedOuterMark.correctedMark sign p)) =
        (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2)
```

This is a finite *actual filling* statement, not a homeomorphism to the final infinite handle inserted in a structure. `exists_actual_finite_marked_pair` proves precisely its `n = 1` case for either sign. It does not prove the displayed arbitrary-finite case or the raw/corrected diagram comparison.

Once those were proved, the finite realization would still have to supply actual compact subhandle maps `Wₙᵥ → H`, parent nesting, disjointness, exact layer covers and exact complete trace equations for the given `LevelTree`. The existing `Regions` result then supplies the *native decomposition quotient* and its entire component fibers; it does not manufacture those maps. `ControlledQuotientExtension` additionally consumes an already constructed complement homeomorphism preserving every finite region. None of these conditions is inferred solely from the tree labels.

**Discharged here:** `ActualCapReplacement` constructs the actual embedded zero-kink child and actual signed parent in the fixed `OriginalCompactHandle`, proves their full quotient cover, exact whole trace equation, and a genuine homeomorphism from the parent minus its entire generator tube onto the cap complement. `ActualLinearDefiningSequence` iterates these actual maps for a genuine one-successor `LevelTree`, deriving all region axioms, connectedness, exact finite-layer overlap and full-trace identities. Thus there are no input fields for region compactness/nesting/connectedness or for a desired complement comparison. This is a nonempty arbitrary-sign *unramified finite-block instance* of input A. It is not certification of the general Casson model or of a Whitehead link.

## Geometric input B: design and two actual shrinking constructions

Freedman printed pp. 394–403 constructs nested unknotted slice handles, then a coherent dyadic **six-stage** design. Its finite labels must agree for common prefixes, preserve the entire negative marking, and have the prescribed frontier intersections. The finite relative comparisons and the mitosis/engulfing control which produce those labels are not in the current library.

A correct next interface for that step must expose literal finite maps, rather than a conclusion field `designEmbeds`:

- for each finite dyadic word, the actual finite union of six-stage blocks and its actual embedding;
- equality of the embeddings on every earlier shared block (not only agreement of ends);
- full negative-mark equations and the stated frontier intersections;
- component diameter bounds in the **embedded design**, with the common-prefix control of printed p. 400.

Given those, the accepted end-extension theorem supplies the last compactification step. It cannot replace the finite geometry.

Even that does **not** prove Theorem 1.1. The original standard-handle regions can have nondegenerate Whitehead component intersections. Their quotient is the S–B compactification `K`; its positive frontier need not be a manifold. Therefore asking this particular compact quotient to be a four-ball is not the correct general recognition input. Printed pp. 405–409 instead form the *holes⁺* and *gaps⁺* decompositions after adding actual threading disks. Sections 8 and 9 give two separate shrinking constructions. A valid top-level reduction must consume the actual two quotient maps with their actual fibers, the common design comparison, and actual relative shrinking sequences—not a field asserting the final homeomorphism, not merely singleton quotient end labels, and not shrinking of the original Whitehead continua.

The exact common target quotient and its holes⁺/gaps⁺ maps are not yet defined on the current raw tower. Consequently there is presently **no faithful two-input Lean reduction from the accepted end machinery alone to `candidate_cassonHandle_standard`**. Inventing one with `∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T` inside the geometric data would be circular. This report deliberately does not introduce such a structure or claim that a general reduction has been proved.

## Proof scope of the new instance

The residual is the literal intersection of the nested actual child images. It is nonempty and connected; it is never asserted to be a singleton. The native quotient collapses its entire intersection and leaves every point outside it singleton. All original root-solid-torus points miss the residual and remain injectively marked in the quotient. This establishes a concrete decomposition producer at the finite-cancellation stage. It establishes neither a metrically shrinking design nor either of the two final decomposition-shrinking inputs.

Primary local source: `research/sources/freedman1982.txt`, printed pp. 393–403 and 405–409 (Theorem 5.1, the defining sequences and design, and the holes⁺/gaps⁺ reduction). No new historical theorem is used as a Lean axiom.
