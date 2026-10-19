# DS-044 ACK (CONDITIONAL PROTECTED CONSUMER ONLY)

Task: `coord/dispatch/deepseek-null-quotient-fibers/` (integration `2c79019e`), registered sole
Desktop reservation DS-044-DESKTOP.  Claimed by DeepSeek Desktop, `agent/deepseek`.

Obligation: in `research/git_deepseek/DS-044-protected-null-quotient/ProtectedNullQuotient.lean`,
under the explicit hypotheses `hq : ∀ x y, q x = q y ↔ nullRel E x y` and `hB : ∀ i, Disjoint (E i) B`,
prove the five contract targets: the protected fibre is the singleton `{x}`, `q ⁻¹' (q '' B) = B`,
`InjOn q B`, every nontrivial fibre is disjoint from `B`, and — given `Continuous q` and `IsCompact B`
— the **original** `q` restricted to `B` is a homeomorphism `B ≃ₜ q '' B` with the displayed pointwise
equality.

Explicitly not done here: no new quotient, metric, setoid, large-fibre or flatness proof (Claude owns
those, including `exists_nullQuotient` at `e887b7fa`); no choice of `B`, no geometric construction of
the actual attaching boundary, no Theorem 8.1 claim.  `B = ∅` is handled honestly by the same proofs
and not specialised.  The superseded general fibre brief is not executed.

Scope: only the DS-044 directory (source, environment, compile script, build/objects) plus ACK and
handoff.  Claude/Codex files untouched; no status-only rounds; no extra workers; no account changes.

Deliverable: official-4.35 compile exit 0, `#print axioms` for all five terminals accepting only
propext/Classical.choice/Quot.sound, scoped commit and handoff with full SHA.
