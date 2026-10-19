# DS-045 — actual middle-third Cantor gap intervals

Status: READY candidate for root registration and delivery. Owner: DeepSeek.
This packet is a proof task, not an already proved result.

## Purpose and scope

Produce the literal middle-third intervals indexed by finite Boolean words.
They will supply the radial interval index for Claude's new product/radial
Freedman design. The intended source consumer is Freedman (1982), printed
p.402 diagonal boxes and p.406 diagonal indexing, under root's source-level
construction. This packet proves only the ordinary real Cantor-set interval
facts. The actual three-dimensional diagonal tori, their placement in the
Freedman design and spanning/threading disks are separate, unproved inputs.
Do not define `B_i`, replace those tori by an arbitrary gap slab, or count this
task as closing the type-II geometric construction.

Exclusive author scope:

`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-045-cantor-gap-intervals/`

Branch: `agent/deepseek`. Main module: `CantorGapIntervals.lean`.
Namespace: `DS045CantorGapIntervals`.
Allowed associated handoff: `coord/handoffs/DS-045-CANTOR-GAP-INTERVALS-HANDOFF.md`.
No edits to Claude sources, historical Mathlib, any other DS task or another
worktree. No new unrelated task or broad project census.

## Exact data and theorem contract

Use the existing global `cantorSet` from
`Mathlib.Topology.Instances.CantorSet`, not a replacement definition.
The first Boolean in a word is the outermost ternary digit: `false` gives 0,
`true` gives 2. In particular the empty word indexes `(1/3,2/3)`.

```lean
noncomputable def wordMap : List Bool → ℝ → ℝ
  | [], x => x
  | b :: w, x => ((if b then (2 : ℝ) else 0) + wordMap w x) / 3

noncomputable def leftEndpoint (w : List Bool) : ℝ := wordMap w (1 / 3)
noncomputable def rightEndpoint (w : List Bool) : ℝ := wordMap w (2 / 3)
noncomputable def openGap (w : List Bool) : Set ℝ :=
  Set.Ioo (leftEndpoint w) (rightEndpoint w)
noncomputable def closedGap (w : List Bool) : Set ℝ :=
  Set.Icc (leftEndpoint w) (rightEndpoint w)

-- Group 1: exact strict width, for every word.
theorem leftEndpoint_lt_rightEndpoint (w : List Bool) :
    leftEndpoint w < rightEndpoint w
theorem gap_width (w : List Bool) :
    rightEndpoint w - leftEndpoint w = (1 / 3 : ℝ) ^ (w.length + 1)

-- Group 2: the original Cantor endpoints, not just unit-interval membership.
theorem leftEndpoint_mem_cantorSet (w : List Bool) :
    leftEndpoint w ∈ cantorSet
theorem rightEndpoint_mem_cantorSet (w : List Bool) :
    rightEndpoint w ∈ cantorSet

-- Group 3: all words, including different depths and prefix-related words.
theorem closedGap_pairwise_disjoint :
    Pairwise fun w v : List Bool => Disjoint (closedGap w) (closedGap v)

-- Group 4: actual complement exhaustion.
theorem iUnion_openGap :
    (⋃ w : List Bool, openGap w) = Set.Icc (0 : ℝ) 1 \ cantorSet

-- Group 5: all finite words, not merely decay along one infinite branch.
theorem finite_large_closedGap (ε : ℝ) (hε : 0 < ε) :
    {w : List Bool | ε ≤ Metric.diam (closedGap w)}.Finite
```

These are specification signatures, not a file to import with missing bodies.
Prove helper lemmas inside the same scope as necessary. Basic useful helpers
include the interval images under `wordMap`, closedGap compactness, its diameter
equal to the width, and finite words of bounded length. Do not turn the goals
into wrappers around new unproved assumptions.

Submit an actual compiled proof commit for Groups 1–3, then immediately
continue Groups 4–5 under this same exclusive task without waiting for a peer
review. If a needed helper changes this convenient split, preserve already
completed proofs and report the exact residual signature. Closed gap endpoints
lie in the Cantor set: only `openGap` is disjoint from it.

## Small read list and existing APIs

No Claude imports are required. The official Mathlib source root is recorded
in `environment.json`, at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Read only the two following files and APIs directly needed by a compiler error:

* `Mathlib/Topology/Instances/CantorSet.lean`: `preCantorSet`/`preCantorSet_succ`,
  `cantorSet_eq_union_halves`, `preCantorSet_antitone`,
  `cantorSet_subset_unitInterval`, `isClosed_cantorSet`,
  `isCompact_cantorSet`, `ofDigits_zero_two_sequence_mem_cantorSet`.
* `Mathlib/Analysis/Real/OfDigits.lean`:
  `Real.ofDigits_eq_sum_add_ofDigits`, `Real.abs_ofDigits_sub_ofDigits_le`,
  `Real.ofDigits_const_last_eq_one'`.

A narrow prior inspection found no finite-word gaps/endpoints, all-depth closed
gap disjointness or complement decomposition there. `CantorScheme.VanishingDiam`
is only branchwise decay; it is not the Group 5 finite-superlevel theorem.

## Ready build environment

Use official Lean 4.35.0. No `lake update`, dependency fetch, shared cache writes
or full-library rebuild is needed. Two missing unchanged Mathlib modules were
built in this packet's isolated overlay; `dependency-build.json` records the
source hashes and successful compiler commands. Its remaining entries are
read-only links to the existing official cache. Author object output and logs
are confined to the DS045 scope. `Smoke.lean` checks the actual imports, exact
data definitions and all target proposition types without proving the targets.

Suggested imports:

```lean
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic
```

Compile from any directory:

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-cantor-gap-intervals/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-045-cantor-gap-intervals/CantorGapIntervals.lean \
  CantorGapIntervals
```

For public terminal declarations, include a separate in-scope audit module
importing `CantorGapIntervals` with `#print axioms` and compile with the same
script. No `sorry`, `admit`, `sorryAx` or custom unproved mathematical axioms;
only standard `propext`, `Classical.choice`, `Quot.sound` when needed.

## Evidence and handoff

Record exact proof commit SHA, actual compile command and exit code, axiom
output and every residual input. A second handoff commit should name the first
proof SHA. Root will attach the task record and mathematical review status;
author compilation permits the next scoped group immediately, not a claim
that Freedman's original theorem is complete. Keep progress tied to discharged
targets rather than status-only commits. Do not push publicly.
