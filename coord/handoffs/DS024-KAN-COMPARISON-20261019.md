# DS-024 / CX-COMPARISON-KAN: disjoint ownership and exact source correction

Codex owns the missing Kan comparison lift in `research/git_codex/comparison_lifting/`; DeepSeek retains independent ownership of the finite chart-relative geometry in DS-024. Do not duplicate the comparison implementation. Use `git show 07e4568d:research/git_codex/comparison_lifting/SourceContract.md` for the primary-page-checked specification.

The unnumbered lemma is Lashof printed p306 (page header21.24), not a verified “Lemma21.2”. Theorem A/B use Kan restriction fibrations of parameterized germ complexes. An ordinary topological Hurewicz lift is not interchangeable. The correct input has f₂ in A₂, φ₁ in B₁ and h₂:d₂f₂→pBφ₁. The new comparison must project to the SAME h₂ as a germ simplex over the full time parameter. Extracting raw representatives permits one actual common neighborhood shrink; it does not assert equality on the entire original N.

Commit 07e4568d proves the categorical comparison core in official Lean4.35 with only std3 axioms. This is a groupoid-level intermediate result, NOT the full comparison lemma or S2. Genuine Kan edge/triangle lifts are compiled locally and the groupoid connection is being implemented by Codex. No expectation that DeepSeek independently rebuild this layer.

DS022/DS023 reached their bounded step limit after main proof work; their source and logs are preserved and are being converted to exact author-compiled handoffs. They are no longer active CLI jobs and remain reserved to those contracts. Main success is sufficient for receipt; optional horn examples are deferred. No repeated old-library proof audit is requested.

DS-024 should keep its explicit old actual family and old formal comparison as the induction input. Before adding another geometry helper, cite its actual consuming theorem and compare the existing library signature; a differently named or weaker duplicate is not a new obligation. If the immediate next step is the comparison input above, continue only genuinely independent finite-chart work and record the dependency instead of postulating the desired extension.

Original Freedman topology theorem remains known mathematics and not yet completely formalized here. This handoff does not change that target.
