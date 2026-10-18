> SUPERSEDED 2026-10-19: after author ACK `806a6a9d` and actual stage producer `d0fbb996`, do not begin or continue the optional original-loop parametrization. Preserve any WIP. Its listed shrinking consumer was discharged by proved containment. Continue with `coord/dispatch/claude-whitehead-defining/BRIEF.md`; old packet remains historical, not a failed theorem.

# Claude bounded input package: original level-loop parametrization

Approved by root on 2026-10-19 (+08). Status: **ROOT_APPROVED_AWAITING_AUTHOR_GIT_ACK**. This is the actual narrow task package; root has authorized its scope and terminal. No delivery, receipt, claim or author start is asserted: the existing Desktop may have newer WIP. No worker was started and no Claude file was modified by this preparation. Do not scan the whole project or create another parallel owner for the current tube-chart work.

## Pinned starting point and status

Worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`.
During this read-only preparation, the former WIP was committed:
`692c14caa9e8e9e04bf4f7667cba551eb6c847ac` (04:49:01 +08).
Its parent work includes `8afb188a19aac5145a73e44422e5f24b8aa35a47`.

| File relative to worktree | SHA-256 | Evidence/status |
|---|---|---|
| `research/git_claude/shrinking/TubeCharts.lean` | `3f74077b089a5a7cf47b20bfbd9560f0cce8a025f3ac3df8151c216afd9e9e2c` | 683 lines. This was the observed WIP hash and is now the committed source hash. New BUILD-RECORDS entry says author exit 0, zero warnings/errors, stated targets std3. Not independently rerun here. |
| `research/git_claude/shrinking/LevelLoop.lean` | `dd2f122a55caf4dcba873375cdba4ad223ef918366a2c6ff129e0e74ae5ea8ed` | Actual original finite-piece `levelLoop`, from LEVELUNCLASP `8b768b455e2bb1d18b7a079d0c72845db7ae67ed`. |
| `research/git_claude/shrinking/LocalLevelRelUnclasp.lean` | `188413001144d6085327dc46903ea64126b63a69614e06fa7b549240fbf77699` | Author-compiled disk-fixing model move and conditional stage consumer. |
| `research/git_claude/docs/BUILD-RECORDS.md` | `5dd7cbee343928fb054428de010681d20efec92667d146f6803250f0cb1298df` | Current entry includes TubeCharts; earlier 33-line snapshot was superseded during this read. |

If these change before dispatch, preserve WIP and obtain a fresh exact author handoff; do not overwrite, revert or silently pretend this snapshot describes later content.

## What exists, and what does not

`TubeCharts.lean:101–298` gives `GraphTubeData.chart` with explicit inverse. Its core is a graph over a local angle interval; `lam ≠ 0`, positive scaling and angle-cut bounds are actual data. `R` is not required positive there, so generic graph-chart existence alone does not establish a nonempty tube instance.

`TubeCharts.lean:333–679` gives `PolarData.chart` (current name, replacing the earlier WIP name CornerData), explicit inverse via argument on a slit plane, positive radius and nondegeneracy bounds. Both `right_inv''` proofs are present. These are completed local-chart source constructions; their new successful compile is an author record, not this brief's execution.

There is no complete original-loop tube map, cyclic gluing proof, global injectivity/image proof or nonempty self-similar stage produced by these generic charts. BUILD-RECORDS explicitly leaves six pieces, four wall junctions, gluing, image/plane conditions and the 4D stage chart open.

**Literal-geometry issue:** `LevelLoop.lean:33–53` uses straight bars, straight connectors and sharp corners. A `PolarData` zero section is a circular/elliptical arc, not automatically that original polygonal set. A rounded replacement may be useful only after a proved explicit transport/containment theorem. It cannot silently replace `levelLoop` or inherit its hook and plane estimates.

The actual later consumer is `shrinksInside_rel_of_localLevelStages` at `LocalLevelRelUnclasp.lean:725`: it needs real 4D partial homeomorphisms whose source contains `solidTorus 2`, disjoint supported stage images, fixed-set/plane incidence, whole next-component containment in charted `relLocalTube`, and small charted `Dz` at deep stages. A 3D tube chart is only a prerequisite to producing these data, not a proof of all these hypotheses or Theorem 8.1.

## Approved single terminal target

Use a new `research/git_claude/shrinking/LevelLoopParam.lean`, importing the existing `LevelLoop`. Prove one concrete original-loop theorem, with no supplied parametrization, chart, injectivity, gluing or desired-neighborhood premise:

```lean
namespace Poincare4D.BingShrinking.Whitehead

theorem exists_levelLoop_param :
    ∃ γ : ContinuousMap Real.Angle (Real.Angle × ℂ),
      Function.Injective γ ∧ Set.range γ = levelLoop := by
  -- actual construction and proof

end Poincare4D.BingShrinking.Whitehead
```

This exact proposition was successfully elaborated using the pinned existing objects (spec-smoke exit 0, 2.15 seconds); no proof was supplied or claimed. It is now the approved target, not an assumed theorem. The implementation must give the actual piecewise cyclic map. Auxiliary definitions/proofs in this one new file are permitted; no axiom/sorry, assumed loop certificate or replacement curve.

A concrete 12-piece traversal, starting at `(1/8, lq)`, fixes the intended connections:
1. hook-A bar from `lq` to `-lq`;
2. hook-A leg at `-lq`, angle `1/8 → -3/8`;
3. left strand at `-lq`, angle `-3/8 → -π`;
4. right strand at `-lq`, angle `π → 3/8` (the angle seam identifies `-π` and `π`);
5. connector `lConn (-liq) (-lq)` in reverse;
6. hook-B leg at `-liq`, angle `3/8 → -1/8`;
7. hook-B bar from `-liq` to `liq`;
8. hook-B leg at `liq`, angle `-1/8 → 3/8`;
9. connector `lConn liq lq` forward;
10. right strand at `lq`, angle `3/8 → π`;
11. left strand at `lq`, angle `-π → -3/8`;
12. hook-A leg at `lq`, angle `-3/8 → 1/8`.

Prove endpoint agreement, that different interiors have no accidental collisions, and that the resulting circle map has exactly the original union as range. In particular include both ±π seams, both connectors and both bars. A circle homeomorphism to the subtype `levelLoop` may then be obtained from compactness/Hausdorffness, but the requested terminal is the single displayed theorem.

Why this target: it resolves the missing whole original core and connection pattern before making an unjustified promise about generic polar charts gluing to it. Its consumer is the subsequent explicit tubular-chart construction. It does not itself supply positive tube width, normal-frame compatibility, straightened threading disks, Cantor iteration or the actual CH design. If the author has already implemented the exact terminal in newer WIP, report and reuse it instead of duplicating it.

## Minimal read allowance and write scope

Initially read only these four pinned files:
- `research/git_claude/shrinking/LevelLoop.lean` (definitions/finite pieces and estimates);
- `research/git_claude/shrinking/TubeCharts.lean` (local graph/polar APIs, no reimplementation);
- `research/git_claude/shrinking/LocalLevelRelUnclasp.lean` (compactness and terminal consumer, not its whole proof again);
- `research/git_claude/docs/BUILD-RECORDS.md` (current claims/boundaries).

On a concrete compiler/API need only, read the named direct dependencies `LevelMoves.lean`, `LocalLevelUnclasp.lean`, `CircleContraction.lean` at the definition being used, or a specific pinned Mathlib module containing the needed circle/quotient/pasting API. Their imports need not all be reopened. Build metadata may be read from the existing LEVELUNCLASP verification receipt below. No whole-repository search, new roadmap, DET/Casson inventory, unrelated task review or global status audit.

Approved author write scope only:
- `research/git_claude/shrinking/LevelLoopParam.lean`;
- `research/git_claude/shrinking/level-loop-param-build/` for logs, the new object and a short receipt.

Do not edit the four pinned inputs, other authors' files, project instructions, task state or existing build banks. Root handles task registration and Git publication under the current handoff policy. The existing Desktop author remains sole owner unless root explicitly transfers the task.

## Compile and stop

The packet's `environment.json` contains the **complete concrete LEAN_PATH**, official executable, source/output paths and fixed LevelLoop source hash. It reconstructs the actual default environment from Claude's `tools/lean_check.py` and `coord/LOCAL_ENVIRONMENT.json`, prepending the existing LEVELUNCLASP objects from:
`/Users/zeng/Lean4D-worktrees/claude/coord/milestones/CL-003-LEVELUNCLASP/20261018T185939Z/verification.json`.
That receipt records official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), driver SHA `cc8c14515e165088b42bb4096a8c4ae681f2bfe6dc0c155396aa1b469afa68ef`, and the exact existing target object prefix. Its historical start commit is `3feeddb85bd01e7c27c0905436523bbcf70ddd60`; the approved task source snapshot remains **692c14ca**, not that earlier build start.

The path includes the existing author LevelLoop dependencies, official standard library, canonical formal objects, DG objects and the sorted package caches used by that driver. These remain read-only. The old receipt explicitly does not supply a new full dependency hash lock; this package does not invent one or launch another library audit.

`SpecSmoke.lean` imports only the existing `LevelLoop` and checks the requested proposition. `spec-smoke.json` and `spec-smoke.log` record the actual successful run with that complete environment. It compiled only the small proposition-check source into this packet; it did **not** prove `exists_levelLoop_param`, run the author's next source, rebuild old modules, or modify the Claude worktree. No private union was needed.

After writing the approved source, the exact reusable single-source compile command is:

```sh
python3 /Users/zeng/Lean4D-worktrees/codex/coord/dispatch/claude-level-tube/compile-author.py
```

This packet-local helper has no model, Git or state operations. It verifies the original `LevelLoop.lean` hash, compiles only the fixed `LevelLoopParam.lean` with official Lean and the concrete saved environment, and retains numbered logs/receipts plus the new object only in the approved `level-loop-param-build/` directory. There is no placeholder environment variable and no library search. The helper was prepared but not run against an author proof, since this packet does not claim that proof exists.

Include `#print axioms Poincare4D.BingShrinking.Whitehead.exists_levelLoop_param` in the new source. Record the actual exit status, complete command/environment, source SHA, log path and any remaining assumptions. Only standard `propext`, `Classical.choice`, `Quot.sound` are allowed. A failed elaboration's apparent `sorryAx` output is a failure, not acceptance.

Stop after that terminal compiles, or after a bounded attempt yields a concrete first obstruction with exact line/error and retained WIP. Do not expand to full tube gluing/design/DET, launch another model, change the curve, or add an assumed parametrization to force success. Routine author compilation is sufficient for the next development dependency; milestone review belongs to root. The only Lean execution in this preparation was the explicitly labelled proposition-elaboration smoke; no new mathematical proof is claimed. Await the author's Git ACK, including any scope collision/newer-WIP notice, before treating the task as received or claimed.
