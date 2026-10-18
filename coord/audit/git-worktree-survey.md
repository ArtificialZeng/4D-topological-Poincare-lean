# Read-only Git and worktree survey

Recorded: 2026-10-18T02:59:11.281515+00:00

Survey root: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182`.

The survey found **45 nested repositories and no additional registered worktrees**. The survey root itself is not a Git repository. Neither `formal435` nor `stable435/formal` is a Git repository. No repository was initialized, committed, reset, or reconfigured, and no proof/library source was changed by this survey. The previously prepared SeamGoodPosition fresh1 gate was never started.

## Method and scope

1. Checked the root with `git rev-parse` and inspected the existing ignore files. Used a hidden-file inventory for ignore/config and potentially sensitive filenames without printing any file contents that could contain credentials.
2. Completed a filesystem walk of 114,763 directories, pruning each `.git` directory. The walk did not follow 232 directory symlinks. It found 45 `.git` directories and **zero `.git` files**. Thus no linked-worktree checkout marker was found within the walked physical directory tree. This does not inventory repositories reachable only by following those directory symlinks.
3. Read `git worktree list --porcelain` for every one of the 45 discovered repositories, with `GIT_OPTIONAL_LOCKS=0` for the batch inspection. All 45 commands succeeded. Each repository registered only its own current checkout: 45 registered paths, zero additional or external paths, and no Claude worktree in those registrations. A later redundant `find` walk was stopped once this completed inventory was available; it is not the basis of the counts.
4. Inspected the principal repository HEAD/branch/status and the existing ignore rules. No build, cache fetch, proof compilation, or repository mutation was requested or performed.

## Four non-package repositories

| Path relative to survey root | Actual HEAD / branch | Tracked status observed |
|---|---|---|
| `differential-geometry` | `fd2f07fba4c6c102ba626c59153ad98da8f0d442`, `main` | Clean |
| `stable435/differential-geometry` | Same `fd2f07fba4c6c102ba626c59153ad98da8f0d442`, detached | 20 tracked modifications: 17 Lean compatibility changes plus `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` |
| `research/mathlib_upstream` | `1cfa7b710d2409e141c9c808746af6cbb2381870`, `codex/compact-injective-family` | Clean |
| `research/frenzymath_audit/PoincareConjecture` | `62db01af9388dc1d9b56b66d6674f4c09b2318a2`, `main` | Clean |

“Clean” here is the observed tracked status; the initial status inspection used `-uno` and does not claim absence of untracked files. The remaining 41 repositories are package checkouts below `.lake/packages`, including `stable435/formal/.lake/packages/.mathlib-shared-incomplete`. None supplies a Git history for the main canonical/research proof tree.

## Claude and sensitive-file limits

Neither the survey root's `.claude` directory nor `/Users/zeng/.claude/worktrees` existed at inspection. `/Users/zeng/.claude/projects` contained the project-specific session/metadata directory; its chat contents were not read. Combined with the 45 actual worktree registrations, no existing additional Claude worktree was identified for these repositories. This does not prove that an unrelated repository or unregistered copy cannot exist elsewhere.

A bounded filename-only scan outside cache/export/toolchain/synced-source directories found no `.env`, credential/token JSON, SSH private-key, `.pem`, `.p12`, `.pfx`, or `.key` filename match. This was **not a content-level secret audit** and does not establish that the project contains no sensitive information.

## Ignore rules and baseline implications

There was no root `.gitignore`. `formal435/.gitignore` excludes `.lake/` and `*.olean`, `*.ilean`, `*.trace`. The two differential-geometry ignore files use a source/license/config whitelist and ignore `.lake/` and `.DS_Store`. These nested rules do not constitute a safe root-level staging policy.

A main-proof baseline should therefore be an explicit allowlist snapshot of the accepted actual source/configuration and selected small evidence, with dependency pins and the stable reference repository's exact compatibility diff retained. Using the reference repository's original HEAD alone would omit the 20 tracked modifications. Accidentally staging that nested repository as a Git link would likewise record only its HEAD, not those modifications.

Toolchains, `.lake` builds, compiler object prefixes, exported checkpoints, temporary files, session transcripts and synced `sources/` should remain outside the new tracked proof snapshot. Large evidence can remain local with a SHA index, as the main coordinator is arranging. No deletion or movement of these materials is implied.

Two genuine proof worktrees require independent writable source/configuration and output paths. Existing verified dependencies may be shared read-only. Existing environments contain many absolute source, working-directory and `LEAN_PATH` references; those must be checked when moving so that a worktree gate does not silently compile the original checkout's source or share writable target outputs.

This report records the survey and baseline constraints only. It does not create a repository/worktree or authorize a new mathematical or canonical modification.
