# CX-COMPARISON-KAN — actual Kan comparison lift

Current status, 2026-10-19: the abstract target is now proved for arbitrary K
by GeneralComparison.lean (proof 7beba8d1, independent semantic review 7a1f08c8,
actual official435 run06 EXIT0/std3). The historical subtask snapshot below is
superseded as a completion status. Actual germ application remains OPEN.


Owner: Codex. State: IN_PROGRESS, original comparison not proved.
Write scope: research/git_codex/comparison_lifting/ only. DeepSeek DS-024 owns the separate finite chart geometry. No competing implementation of that geometry is assigned here.

Target: the typed equations in SourceContract.md §2 for actual Kan complexes, with the chosen h₂ preserved exactly. Source: Lashof, Aarhus notes, printed pp294–296 and unnumbered lemma p306. The paper uses degeneracies and Kan fibrations; ordinary topological Hurewicz lifting is not a supplied substitute.

Inputs: two restriction Kan fibrations, two horizontal homotopy equivalences, a commuting square, old actual datum f₂, new formal datum φ₁ and actual old comparison h₂. Outputs: f₁ extending f₂, h₁ from d₁f₁ to φ₁ with pB h₁ = h₂. No desired extension certificate may be introduced as an assumption.

Subtasks:
- Codex root: ComparisonGroupoid.lean, categorical comparison using ordinary vertical isomorphism lifting and horizontal essential surjectivity/full faithfulness; compiled candidate, not the full target.
- Codex supported_avoidance: KanPathLifting.lean, genuine 2-simplex lifting with prescribed boundary and projection. Actual official4.35 compilation passed, zero diagnostics; the three public results print only the standard three axioms. Existing general Mathlib horn filling is reused.
- Codex root: KanGroupoidLifting.lean, actual Kan fibration implies HasIsoLifting for mapFundamentalGroupoid. Actual official4.35 compilation passed (kan-groupoid-05.json), terminal axioms std3. It uses hom_rec directly, so single-edge representation is not an additional prerequisite for this subresult.
- Source/API notes are reference checks, not completed proof nodes.

Remaining after these subtasks: connect actual Kan homotopy/groupoid data, recover precise selected simplex representative, establish the germ-complex interfaces for the concrete local handle pair. A groupoid equality alone does not close this target.

Validation: author actual official Lean 4.35 compilation and terminal axiom query; independent mathematical review at the closed comparison milestone. Build receipts are local under groupoid-build/ and build-kan-path/. Git SHA will be recorded in the handoff after commit. No public push.
