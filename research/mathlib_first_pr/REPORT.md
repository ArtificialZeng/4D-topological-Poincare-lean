# First Mathlib contribution: compact injective families

## Code and mathematical scope

Branch: `codex/compact-injective-family`, created from the requested `origin/master` commit `4c71e7e7e5f99e938e520c4242aaf2522a594953` after confirming an empty worktree diff. The only proposed source change is 57 lines in `Mathlib/Analysis/Normed/Module/FiniteDimension.lean`, adjacent to the existing injectivity/anti-Lipschitz API. No new imports, special options, derivative assumptions, standalone library files, or application-specific namespaces are introduced.

Two public theorems are added:

* `IsCompact.exists_pos_le_norm_apply`: a continuous family of injective continuous linear maps, with finite-dimensional source, has a uniform positive lower norm bound on any compact parameter set.
* `IsCompact.exists_pos_forall_injective_of_norm_sub_lt`: one positive operator-norm tolerance preserves injectivity of every member of that family. The perturbing family need not be continuous.

The field is any complete nontrivially normed field. The target is an arbitrary normed vector space: neither completeness nor finite dimension is required there. Parameter sets need not be nonempty, and the source may have dimension zero. The proof uses the existing single-map `LinearMap.exists_antilipschitzWith` and compact induction; it does not incorrectly assume that the unit sphere over a general complete field is compact. Union steps take the minimum of two valid positive bounds. Local perturbations are controlled by the operator norm and the triangle inequality.

## Reuse and distinct purpose

The existing `LinearMap.exists_antilipschitzWith` proves the single-map estimate, and `ContinuousLinearMap.isOpen_injective` proves pointwise openness. Both are preserved and reused/referenced. The additions supply a uniform constant across a compact parameter family; they do not claim a new mathematical discovery. A separate agent scanned the open-PR metadata and relevant diffs; that scan is not part of this author's code-validation scope.

## Validation records

Final results and commands are in `verification.json` once the current-base checks finish. `Smoke.lean` checks a nonconstant family of real scalar maps over the nonempty interval `[1,2]`, arbitrary (not necessarily continuous) perturbations, the empty parameter set, the zero-dimensional source, and the general-field statement without target completeness/dimension hypotheses. It also prints the axioms of both additions. The standard Mathlib linters and official text-style script are run on the complete modified source/module. `git diff --check` is recorded separately.

The first direct full-source compile succeeded with the preexisting cache, but that cache was built at the earlier commit `fbc1661a…`; it is explicitly NOT accepted as final validation for the requested newer base. A target-only Lake build began rebuilding its dependency closure and was stopped rather than rebuilding thousands of sources. The official cache endpoint then stalled; its attempt is retained in `cache.log`. The documented official Azure fallback, using the same computed current-source hashes, is recorded in `cache-azure*.log/json`. Only after that matching dependency cache is restored are final current-base build/linters/instances accepted. No full-Mathlib rebuild is claimed.

## Submission boundary

This agent has not committed, pushed, opened a PR, or sent GitHub/Zulip comments. Root handles submission. The repository's contribution guide requires disclosure of AI assistance, appropriate labeling for substantial generated code, and a human contributor who understands and can defend the proof and integration decisions. It also prohibits LLM-written GitHub/Zulip comments. The human review guide and publication status are root-owned records, not proposed Mathlib source files.

Reference instructions read: `.github/CONTRIBUTING.md`, `.github/PULL_REQUEST_TEMPLATE.md`, the repository's standard linter options, and the official [contribution guide](https://leanprover-community.github.io/contribute/index.html) and [style guide](https://leanprover-community.github.io/contribute/style.html).

## Final acceptance

Current-base verification is complete. `verification.json` reports `pass: true`, bound to source SHA `55e29387fe086cfb699af2f1210fab50edf613760aacbb6e28015b78207867fb`. The official Azure fallback restored the current-source-hash dependency cache; the one uncached module is precisely the locally modified target. The subsequent requested module Lake build succeeded (target compiled in 2.0 seconds, dependency jobs reused cache), and the complete source passed the standard Mathlib linter set with zero diagnostics. All five smoke checks and both axiom queries passed, using only the standard three axioms. `git diff --check` passes; the 57 added lines have no tabs/trailing whitespace and all fit the 100-character style limit. No extra imports or options were added.

The optional standalone text-style runner did NOT finish successfully: after its two missing small dependencies were built, direct `lean --run` hit an interpreter/Lake meta-phase `IR body is unreachable` limitation. That diagnostic is retained in `style-complete.log`; it is not called a successful official text-style run. The source's actual standard lint pass and the direct whitespace/line checks are successful. No larger native script build was undertaken merely to remove this optional environment limitation.

Root independently freshly compiled the current 4.36 file and queried both additions; another agent reviewed the entire new proof and implicit assumptions without a mathematical blocker. Those independent reports are separate from this author's checks. Root now owns commit/push/PR actions; this agent made none.
