# First deliverable complete; smoothing remains open in Lean

Updated 2026-10-18 (Asia/Shanghai). Work stops after this construction and conditional consumer. No agents or additional model contexts were spawned.

## Concrete proved output

`TangentMicrobundle.lean` constructs, from an existing topological atlas over an additive topological group E:

```lean
tangentMicrobundle : Microbundle E M (M × M)
```

The section is `x ↦ (x,x)` and projection is first projection on the existing product topology. Every chart e yields a genuine open partial homeomorphism with forward map `(x,y) ↦ (x,e y − e x)`, inverse `(x,v) ↦ (x,e.symm (v + e x))`, source `e.source × e.source`, and target `{(x,v) | x ∈ e.source ∧ v + e x ∈ e.target}`. Openness, both continuity proofs, both inverse laws, projection preservation, and the zero equation on the entire local diagonal are proved.

`MicrobundleGerms.lean` implements section-neighbourhood germ equivalences, their identity/inverse/composition, a separate trivial microbundle, and the self-charted model trivialization. The Euclidean4 specialization is `euclidean4_tangent_isTrivial`. General tangent triviality is not inferred from the notation `M × M`.

`ActualPunctureTangent.lean` constructs:

```lean
actualPunctureTangent p :
  Microbundle Euclidean4 ({p}ᶜ : Set M)
    (({p}ᶜ : Set M) × ({p}ᶜ : Set M))
```

It uses the exact induced open-submanifold atlas constructor already used in `ActualProperCobordism`. Its section/projection formulas, restriction formula for its charts, and equality with the representative from any other atlas on the SAME topology are proved. No smoothness of the original atlas is assumed.

## Exact conditional smoothing input/output

For `P = ({p}ᶜ : Set M)` and `τP = actualPunctureTangent p`, the compiled theorem `exists_actual_puncture_smoothing_of_microbundle_inputs h p` has two explicit residual theorem arguments:

1. `MetrizableSpace P → ContractibleSpace P → τP.IsTrivial`.
2. `ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P → MetrizableSpace P → τP.IsTrivial →` the following conclusion.

Its conclusion is the literal existing consumer input:

```lean
∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
  letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
  IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M)
```

Contractibility and second countability are reused by their exact existing theorem names. `actualPuncture_noncompact` reuses the already proved actual proper equivalence and its proper map from Euclidean4. Connectedness and metrizability are supplied by library results.

`ActualSmoothingConsumer.lean` compiles a literal call to `Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product`, with these two residual arguments and the unchanged original bare-product argument. This is only a conditional reduction.

Still unproved here: contractible-base germ trivialization; the formal trivial-vector-bundle/reduction bridge; unstable classifying-space lifting; and noncompact rank-four smoothing. No homotopy invariance or reduction theorem is silently supplied. No unconditional puncture smoothing or original Poincare endpoint has been proved.

## Primary sources

Freedman (1982), printed p.366, Corollary 1.2 and references [32],[33] were checked. The 1969 stable PL classification statement is not used in rank four. The complete 1977 primary book was read at Annex C pp.313–315, especially Theorem 4.4 and its explicit m=4 paragraph; Essay V §1.4.1 and §1.6(A) supply the PL/DIFF formulation distinction. The p.366 and p.315 images were visually checked. See `SOURCE_CONTRACT.md` for exact scope, primary URLs, and the residual contract. Full PDF/TXT and page-evidence hashes are in `evidence/manifest.json`.

## Actual compilation and audits

Official executable: `toolchains/lean-4.35.0-darwin_aarch64/bin/lean`, reporting Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Pinned Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.

All seven complete new files compile successfully with no warnings/errors in their final logs:

- `TangentMicrobundle.lean`
- `MicrobundleGerms.lean`
- `ActualPunctureTangent.lean`
- `SmoothingDependency.lean`
- `ActualSmoothingConsumer.lean`
- `AxiomAudit.lean`
- `DependencyAxiomAudit.lean`

All 24 research dependencies of the exact original consumer were rebuilt from unchanged local source snapshots. All originals still matched their snapshots at final verification. `LEAN_PATH` includes only this directory's research objects and read-only pinned package/canonical objects.

The audits allow only `propext`, `Classical.choice`, and `Quot.sound`:

- All 96 declarations in the new namespace pass, including generated declarations.
- All 223 declarations in the 24 rebuilt research modules pass, including private/generated declarations selected by defining module.
- The actual tangent constructor, Euclidean verification, conditional smoothing producer, and literal endpoint consumer were also checked individually with `#print axioms`.

Actual source, object, import-object, executable, primary-source and log hashes are saved in `evidence/manifest.json`. Per-module build commands and hashes are in `evidence/*.json` and `evidence/dependency-build.json`. Full compilation logs and per-declaration axiom tables are in `evidence/`. `verify.py` checks saved builds and hashes without rebuilding external caches. `LIBRARY_INVENTORY.md` records the narrow API inventory.

Scope note: an audit file was briefly created at the project root by a path typo, then immediately moved here. No file from that mistake remains outside this directory. Root coordination, synced sources, other active sources, stable435 and toolchains were not otherwise modified.
