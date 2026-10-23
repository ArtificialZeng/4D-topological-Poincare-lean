# CX-FINITE-ATTACHMENT-RELATIVE-RETRACT

Owner: Codex relative_three_stage_next. Exclusive scope: this directory.
Root explicit assignment: generalize the actual two-block two-phase strong deformation retract to finite simultaneous adjunction families; do not claim original Stage geometry supplied.

Existing type: DifferentialGeometry.Topology.AdjunctionSpace on the topological coproducts Σ j, A j and Σ j, B j, using exactly the component attaching maps. This is the library simultaneous-attachment representation; no new quotient relation or incompatible carrier.

Exact target lives in source/FiniteAttachmentTarget.lean; expanded raw in source/FiniteAttachmentRawType.lean. Inputs: finite index (including empty); compact A j; Hausdorff B j and X; continuous injective i j and f j; pairwise disjoint parent attaching ranges; closed K j; each child SDR of K j ∪ range (i j); parent SDR of P; only core-seam overlap i j a∈K j→f j a∈P. Conclusion: same actual quotient SDR onto parent P image ∪ all child K j images.

Math source: quotient descent and closed-cover pasting as already proved in AdjunctionRelativeAssembly.exists_adjunction_relative_retract (fa6522460bbba306944757b27105d076ea3f328d), plus the standard topological coproduct construction. This does not attribute a new Freedman theorem to the generic lemma. Real consumer is the finite Stage bottom-up induction.

New work: construct joint continuous componentwise child SDR on Σ B, prove aggregate injection/closedness and exact final subset identity, apply the existing genuine two-phase theorem. No theorem with matching finite-family SDR was found in relevant DG Homotopy and attachment APIs. Disjoint parent attaching images are sufficient for aggregate embedding; they are not claimed necessary for every conceivable quotient retract.

Completion: frozen target, real Core/Main, literal raw, empty and nonempty residents, complete owned declaration std3/safety gate, source-bound official Lean 4.35 receipts, proof and handoff commit. No supplier rebuild, foreign math edits, agents, public push, or hidden success hypothesis. Shared index requires root grant.
