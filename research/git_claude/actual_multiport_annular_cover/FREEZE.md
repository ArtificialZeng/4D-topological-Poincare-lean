# Freeze — CL-ACTUAL-MULTIPORT-ANNULAR-COVER

Built by `environment/build.py`: Target-002 and Raw-001, exit 0, zero warnings, std3 axioms.
- Target-001 failed (receipt kept): `loopCircle` was out of scope. Fixed by adding `open DifferentialGeometry.Topology`
  to the header, a namespace-only change.
- Hashes are in `TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

**Literal sets** in the actual `ActualReembeddingContract.PositiveBoundary sign`, with
`e_k = widePositiveChart sign k (W k) (hscope k)` and `r_k = ExplicitFiniteGeneratorTubes.radius sign k`:
- `inner k = originalPositiveTube sign k '' {‖p.2‖ < r_k}`;
- `wideOpen k = e_k '' {‖p.2‖ < R k}`;
- `annulus k = e_k '' {r_k ≤ ‖p.2‖ ≤ R k}`;
- `rim k = e_k '' {‖p.2‖ = R k}`;
- `exterior = (⋃ wideOpen)ᶜ`, `cut = (⋃ inner)ᶜ`.

**`annularCoverTarget`** = `multiportAnnularCoverTarget ∧ admissibleRadiiTarget`, i.e. clauses 1–4 and clause 5 of
the contract, stated together.

**Clause 4**:
```
(∀ θ u, ‖(r_k + (R k − r_k)·u) • θ‖ < W k) ∧
∃ Ψ : loopCircle × (sphere 1 × I) ≃ₜ annulus k,
  ∀ z θ u (h : … ∈ ball 0 (W k)), (Ψ (z,(θ,u)) : B) = e_k (z, ⟨(r_k + (R k − r_k)·u) • θ, h⟩)
```
The membership `h` is universally quantified to avoid an embedded proof term. The first conjunct proves it for every
`θ`, `u`, so the formula clause is not vacuous; by proof irrelevance this is the contract's exact formula.

Inputs are only `sign`, `W`, `R`, `r_k < R k < W k` and `hscope`; no chart, embedding, disjointness or homeomorphism
input. The raw consumer is `exactRaw`. The environment is root's COMMITTED 37-entry MC path; root's working copy
additionally lists my retiming objects, which are not used here.
