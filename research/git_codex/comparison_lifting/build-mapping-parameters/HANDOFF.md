# Mapping parameters: actual author compile PASS

`MappingParameters.lean` is frozen. It imports only the existing SSet homotopy and closed functor-category APIs. The arbitrary original parameter object `K` is retained. No Kan hypothesis, quotient-level homotopy, representative premise, or filler premise is introduced.

Public namespace `LashofMappingParameters`:
- `vertexEquiv (K X : SSet) : (K ⟶ X) ≃ ((ihom K).obj X) _⦋0⦌`.
- `vertexEquiv_comp` is exact postcomposition naturality.
- `homotopyEdge H` and `edgeHomotopy e` convert actual specified homotopies and actual edges; both simp inverse lemmas and `homotopyEdgeEquiv f g` are proved.
- `homotopyEdge_map_edge_eq_iff H₁ H₂ q` equates equality of underlying projected 1-simplices with `H₁.h ≫ q = H₂.h`. It allows different endpoint expressions, so the consumer can perform its own proof-irrelevant endpoint transports without weakening the prescribed homotopy.

Official Lean 4.35 whole-source `main-08` completed with exit 0 and an empty diagnostic log. `public-audit` completed with exit 0; all eight public constants have only the standard three axioms or fewer. Exact commands, environment, source bytes and hashes are in the adjacent records. The five missing closed-category references were already compiled by the other worker; this task reused its read-only union and rebuilt no reference modules.

Use `python3 /Users/zeng/Lean4D-worktrees/codex/research/git_codex/comparison_lifting/build-mapping-parameters/compile.py MappingParameters <new-log-tag>` only for a future deliberate rebuild. The ready object prefix is this directory's `objects`; preserve the recorded official-core-first `LEAN_PATH` and closed-category union from `environment.json`.

This is an authored parameter-representation helper, not an independent cache audit or a claim of the full comparison theorem, mapping-space homotopy equivalence, Lashof B, or S2. Earlier failed local endpoint elaborations remain in `main-01` through `main-06`; the first endpoint conversion success was `main-07`, followed by the final complete source in `main-08`. No Git operation or shared-cache edit was performed.
