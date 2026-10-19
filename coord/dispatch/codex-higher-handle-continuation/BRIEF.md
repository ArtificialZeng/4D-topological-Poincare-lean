# Original higher-handle continuation — disjoint Codex tasks

All development remains in `agent/codex`, `/Users/zeng/Lean4D-worktrees/codex`.
Authors compile with official Lean 4.35 and record standard-three axiom queries.
No original definitions may be replaced; no unproved comparison, lifting or
Quillen model-category assumption may be introduced.

## Author candidates received

**CX-ORIGINAL-HANDLE-MODEL-COMPARISON** (boundary_consumer_packet):
scope `research/git_codex/original_handle_model_transport/`.
Actual compact-convex differential comparison generalized to original finite-
dimensional normed model with finrank four, plus original index2/3 core
instances. Actual topology, module, formal object and differential are checked
definitionally unchanged. Proof `19e2e2447caf5afe78f40aaa08460ef8cd0e9317`,
handoff `1260990b`; two modules/five public declarations, zero warnings/std3.

**CX-STEREOGRAPHIC-HEMISPHERE** (actual_boundary_rlp):
scope `research/git_codex/higher_handle_descent/`.
The actual angular-radial ambient chart carries the original hemisphere to a
compact convex thin carrier in the SAME original space. Four literal ±half
actual differential comparisons are proved with two inverse homotopies.
Leaf proof `cb86ea48442f9139851550a05c2321213d6bc69a`; assembled half proof
`cc675eff3a61017a4eebc3082ddd98bfe102a9d8`, handoff
`4348ac426932a36221ac7d84b715f3dc9646aa41`. Five new geometry/comparison
modules plus type smoke, 58 queries, zero warnings/std3. This is not yet the
whole higher attaching comparison.

## Current task CX-HIGHER-HALF-RESTRICTION-FIBRATION

Owner: actual_boundary_rlp. Exclusive NEW scope:
`research/git_codex/higher_half_restriction_fibration/`.
For the ORIGINAL `twoEquator ⊆ twoNegative/twoPositive` and
`threeEquator ⊆ threeNegative/threePositive` from the frozen `Targets.lean`,
prove that the actual `LashofRegularGermSSet.restriction` is a fibration,
with Q equal to the corresponding original Space. Write and compile exact
contracts before proving them. Literature consumer: Lashof relative handle
comparison and its hemisphere induction. Existing full-handle fibrations
do not themselves assert these thin-carrier restrictions. A justified route
may use cofinal normal thickening inside the actual germ neighborhoods and
lower-index handle lifting, keeping all parameter and whole-boundary data.
No equation identifying a thin disk with a full ambient disk is permitted.

## Current task CX-KAN-PULLBACK-COMPARISON

Owner: boundary_consumer_packet. Exclusive NEW scope:
`research/git_codex/kan_pullback_comparison/`.
Exact compiled contract is `PullbackComparisonContract.lean` in that scope:
six Kan simplicial sets in two spans A→C←B and A'→C'←B'; the same-side
A→C and A'→C' maps are fibrations; the three commuting vertical maps each
have two-sided actual simplicial inverse homotopies. Produce two-sided
inverse homotopies for the induced ORIGINAL `pullback.map`. No fibration
assumption on B→C or B'→C' is added. This is standard homotopy pullback
invariance specialized to Kan complexes, used by Lashof's handle descent;
the implementation reuses explicit existing GeneralComparison/Kan lifting,
not a nonexistent pinned-Mathlib Quillen ModelCategory instance.

Keep these tasks independent. Frozen `closed_overlap_germ_gluing/` already
provides the strict pullback and differential compatibility. Geometry and
abstract homotopy descent are separate missing inputs. Submit proof/evidence,
then handoff with exact SHA. Author candidates are immediately usable;
assembled semantic review remains pending, and original theorem incomplete.

## Update: the generic descent theorem is now proved

CX-KAN-PULLBACK-COMPARISON is author-complete: proof
`f5c4cd909a4261f6d9ba12d3b05eac288da1804b`, handoff `7ca75168`.
Five modules, fourteen public axiom queries, official4.35 exit0/zero warnings/
standard-three. The original compiled `ComparisonGoal` is discharged with
no model-category or desired-equivalence input. Consume it immediately.

## CX-ORIGINAL-HIGHER-EQUATOR-COMPARISON

Owner boundary_consumer_packet; exclusive new
`research/git_codex/original_higher_equator_comparison/`.
First prove actual differential with two inverse homotopies on literal
`LashofHigherHandleTargets.twoEquator`, original Space and formal model
unchanged. It is the two disjoint original compact convex free disks at the
two pole points. Reuse original normed compact-convex comparison and disjoint
gluing. For `threeEquator`, first expose precise original second-coordinate
half pieces and their overlap; report any further genuine restriction input
before assembly. Neither a surrogate full handle nor an assumed equivalence
is permitted. DS049 owns the six original half/equator closedness facts,
union/intersection and concrete original attaching pullback wiring; don't
duplicate that packet. Official4.35 proof/axiom receipts and two-step handoff.

## CX-NORMED-BALL-AMBIENT-TRANSPORT

Owner claude_next_geometry (Codex); exclusive new
`research/git_codex/normed_ball_ambient_transport/`.
Given actual finite-dimensional real normed E,F and `e : E ≃L[ℝ] F`, produce
an actual whole-space `H : E ≃ₜ F` taking the original closed unit ball exactly
to the original closed unit ball. Required concrete uses are
EuclideanSpace(Fin(d+1)) to ordinary max-norm ℝ×EuclideanSpace(Fin d), d=1,2.
Reuse `Mathlib.Analysis.Convex.GaugeRescale` and the existing whole-space
convex-body normalization theorem; do not reprove radial normalization or
pretend the product norm is Hilbert. The consumer is the existing cofinal
normal-thickening proof. No changes to its germ or lifting source are allowed.

## Author outcomes 2026-10-19 18:25 +08

Original half restriction fibrations are complete: `206a3504e990c2d75c4cd904f64a874870b814c5`, handoff `a231ca5a`, six modules/35 standard-three queries. Original three-sub-equator to second-coordinate half restriction fibrations are complete: `90fe730650941cd8c8fdec9b9e5b9ab3186424ea`, handoff `4b6422fe`, two modules/17 queries. Both official4.35/zero warnings, original subsets and maps, no new lifting premise.

Original twoEquator actual differential comparison: `b3f85bfa281d9ef248bfdab90b994bf3bf2abb90`, handoff `152dbfde`. Generic Kan comparison has a separate semantic PASS report in `coord/handoffs/CX-KAN-PULLBACK-COMPARISON-SEMANTIC-MILESTONE.md`; source integration remains distinct.

Boundary consumer now owns original whole index2/3 assembly in its existing `original_higher_equator_comparison/` scope, including `HyperplaneHemisphereChart.lean`. Do not duplicate it. DS049 `51a613e7` provides first-coordinate cover geometry; its union/inter named-corner substitution is handled by the consumer. DS050 second-coordinate closed-cover geometry is separately reserved for DeepSeek; no charts, category transport or comparisons there. The full Freedman theorem remains incomplete.
