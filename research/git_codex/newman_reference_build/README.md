# Newman reference build — actual theorem available

Use the single, complete private namespace prefix in `build-01/environment.json`:

```text
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/newman_reference_build/build-01/objects
```

```lean
import DifferentialGeometry.Topology.Engulfing.NewmanTheorem
open DifferentialGeometry.Topology.Engulfing
-- Actual existing theorem, no hnewman input:
#check @relative_newman_at
-- relative_newman_at (M : Type*) [MetricSpace M] (n p q : ℕ) :
--   relativeNewmanAt M n p q
-- In the DS005 complement, use relative_newman_at (Cᶜ : Set M) 4 1 2.
```

`NewmanReferenceCheck.lean` actually compiles the arbitrary metric-space and literal complement-subtype specializations at4/1/2. Its two declarations are software/API checks, not new mathematics or a Poincare result. The reference proof is original external mathematics, reused verbatim. No wanted Newman assertion is supplied as an input.

Full references/source-object map: `build-01/fresh-source-object-pairs.json`; all actual loader/source-main bindings: `build-01/actual-source-object-pairs.json`; compiler families: `build-01/fresh-object-families.json`; complete source order and SHA: `build-01/source-order.json` / `source-freeze.json`. Preserve the whole prefix and old targets of its links, including private/server companions; copying only a lone .olean is insufficient.

`REPORT.md`, `verification.json` and `FINAL_FREEZE.json` record the actual limits and receipts. No original repository/source/cache, DeepSeek worktree or Git state was changed. No download, package update, import rewrite or proof edit was needed.
