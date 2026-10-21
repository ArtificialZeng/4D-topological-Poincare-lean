# DS166 closed-shell frontier: author compiled

Mathematical author DeepSeek flash/max, under the DS166 contract. This packet
supplies only the generic closed-shell frontier input requested by the actual
same-`W` finite-shell consumer. It does not construct the shell-boundary atlas,
does not instantiate the original physical tails, and does not claim the
original theorem or a shell manifold.

## Module and exact scope

- Module: `ClosedShellFrontier`
- Namespace: `Poincare4D.ClosedShellFrontier`
- Source: `source/ClosedShellFrontier.lean`
- Import: `Mathlib.Topology.Closure` only (no analysis, manifold, separation,
  finite-dimensionality, or geometric imports)
- Variables: `{X : Type*} [TopologicalSpace X] {A B : Set X}`
- Shell: literally `A \ interior B`, not a desired-frontier image or any
  quotient, cut, Morse, Whitney/DET, or product construction.

The four terminal targets are stated and proved with exactly the requested
hypotheses and conclusion order:

```lean
theorem shell_closed (hA : IsClosed A) :
    IsClosed (A \ interior B)

theorem interior_shell (hB : closure (interior B) = B) :
    interior (A \ interior B) = interior A \ B

theorem frontier_shell (hA : IsClosed A) (hB : closure (interior B) = B)
    (hBA : B ⊆ interior A) :
    frontier (A \ interior B) = frontier A ∪ frontier B

theorem disjoint_shell_boundaries (hA : IsClosed A)
    (hB : closure (interior B) = B) (hBA : B ⊆ interior A) :
    Disjoint (frontier A) (frontier B)
```

## Proof content

1. `shell_closed`: rewrite `A \ interior B` as
   `A ∩ (interior B)ᶜ` and intersect the closed `A` with the closed complement
   of the open `interior B`.
2. `interior_shell`: use `interior_inter` and `interior_compl` to obtain
   `interior A ∩ (closure (interior B))ᶜ`, then the actual regular-closed
   hypothesis `hB`; the result is definitionally `interior A \ B`.
3. `frontier_shell`: `B` is closed because `B = closure (interior B)`.  The
   shell is closed by `shell_closed`, so its frontier is the shell minus its
   computed interior.  Rewriting `interior_shell`, `hA.frontier_eq` and the
   closed-`B` frontier identity reduces the claim to set extensionality.
   Both directions are proved explicitly; the nesting `hBA` and
   `interior_subset` are used exactly where a point of `B` must lie in
   `interior A`, and where a point of `interior B` must lie in `B`.
4. `disjoint_shell_boundaries`: a frontier point of `B` lies in `B`, hence in
   `interior A` by `hBA`, while a frontier point of `A` is outside
   `interior A`.  `Set.disjoint_left` closes the contradiction.

No regular-closed hypothesis on `A` is needed.  There is no nonempty,
separation, compactness, or finite-dimensional hypothesis.

## Build and audit history

The first actual source was written before compilation and then compiled with
the existing `environment/build.py`.

- `build/ClosedShellFrontier-001.json` and `.log`: exit code 0.  The module
  compiled, but the log contains one deprecation warning: `Set.mem_diff` was
  renamed to `Set.mem_sdiff`.  This successful predecessor is preserved.
- `build/ClosedShellFrontier-002.json` and `.log`: final main compile, exit
  code 0, empty log (SHA256 of the empty log is
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).
- `build/Audit-001.json` and `.log`: the single final audit, exit code 0.

The audit scans every constant owned by the generated `ClosedShellFrontier`
module.  It finds six declarations: the four terminal targets plus two
compiler-generated internal `_simp` helpers from the `simp only` membership
step.  All six are non-private, non-axiom, non-unsafe, non-partial, and have no
`implementedBy` body.  Their complete axiom sets are subsets of
`{propext, Classical.choice, Quot.sound}`.  The four terminal `#check` types
and `#print axioms` results are in `build/Audit-001.log`.

No `sorry`, `admit`, new axiom declaration, unsafe declaration, partial
declaration, or `implementedBy` body occurs in the owned source.  No dependency
was rebuilt.  No file outside
`research/git_deepseek/DS-166-closed-shell-frontier/` was modified.

## Consumer boundary

The actual consumer `research/git_codex/actual_proper_next_stage` supplies the
original same-`W` geometry: the literal finite shell between
`physicalTail F(n+1)` and `physicalTail F(n+2)`, the closedness of `A`, the regular-closed
hypothesis for the actual `B`, and the nesting `B ⊆ interior A`.  It will
instantiate these generic theorems and build the full shell-boundary atlas
from the existing actual tail atlas.  This generic packet proves none of that
instantiation, none of the original end theorem, and no true shell manifold.

Root owns Git/Engine.  This author packet makes no Git commit.
