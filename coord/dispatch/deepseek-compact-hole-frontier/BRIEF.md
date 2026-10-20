# DS113 — genuine component/frontier input for Freedman end improvement 1

Owner DeepSeek, existing worktree /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4. Exclusive NEW research/git_deepseek/DS-113-compact-hole-frontier/. DS112 completed at b3c544612cc3f486a8629e6e433423866903cbcd and is immediately usable; do not re-prove its results.

Real consumer: root is constructing the filled compact hull of a compact set by absorbing all relatively compact complementary components. This is the topology needed for the FIRST end improvement in Freedman1982 p440–441 (delete compact components), before handle exchanges. It is a different genuine missing result, not another pi1 wrapper. The generic result does not itself identify closed Morse tails with open complements; that actual regular-collar bridge remains explicit future work. Root owns the compact-hull/finite-component covering proof separately. You supply exactly these frontier lemmas.

## Exact Lean statements

Imports Mathlib.Topology.Connected.LocallyConnected, Mathlib.Topology.Connected.Clopen (and only a necessary standard topology import if compiler requires it). One mathmodule CompactHoleFrontier.lean, namespace Poincare4D.CompactHoleFrontier. Context {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X].

1. For U:Set X open, x∈U:
```
theorem frontier_connectedComponentIn_subset_compl
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ
```
2. With [ConnectedSpace X], K closed and NONEMPTY, x∈Kᶜ:
```
theorem component_frontier_meets_closed
    {K : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    {x : X} (hx : x ∈ Kᶜ) :
    (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty
```
3. With same context plus L closed, K⊆interior L, the SAME component C=connectedComponentIn Kᶜ x which is NOT contained in L actually crosses frontier L:
```
theorem component_meets_outer_frontier
    {K L : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    (hL : IsClosed L) (hKL : K ⊆ interior L)
    {x : X} (hx : x ∈ Kᶜ)
    (hnot : ¬ connectedComponentIn Kᶜ x ⊆ L) :
    (connectedComponentIn Kᶜ x ∩ frontier L).Nonempty
```
No compactness, relative-compactness, supplied frontier witness, desired disjointness or group certificate is an input. K.Nonempty is necessary here and explicit; root handles K=empty separately in the hull theorem. Do not replace C by closure C in conclusion3: an actual point in C∩frontier L is required.

## Bounded proof guide and EXACT reference paths

Mathlib source root: /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/packages/mathlib/Mathlib/ . No file-location search is needed.
- Topology/Connected/LocallyConnected.lean lines65–83: hU.connectedComponentIn gives IsOpen(C); LC ConnectedComponents is discrete (line160).
- Topology/Connected/Basic.lean lines508–512: connectedComponentIn_eq_image hx rewrites C as subtype-value image of connectedComponent(⟨x,hx⟩:U); that component is CLOSED in U (`isClosed_connectedComponent`). It follows closure_X C ∩ U = C because U is open (can use the subtype relative-closed/image API). Alternatively for y∈closure C∩U, its open component neighborhood meets C, so component equality forces y∈C.
- Topology/Connected/Clopen.lean lines181–187: nonempty_frontier_iff in PreconnectedSpace says frontier C nonempty iff C nonempty and C≠univ. C is nonempty from mem_connectedComponentIn hx; C≠univ since K nonempty and C⊆Kᶜ. Combine with lemma1 to get2.
- For3, choose z∈frontier C∩K. z∈closure C and z∈interior L, so the OPEN interior L intersects C (mem_closure_iff_nhds). Thus C∩interior L is nonempty. hnot supplies a point of C∩Lᶜ. If C avoided frontier L, closedness of L gives C⊆interior L ∪ Lᶜ. Apply isPreconnected_connectedComponentIn to the two OPEN disjoint sets interior L and Lᶜ to contradict both nonempty intersections. This yields an actual crossing point. No need to invent a path or assume locally path connected.

FIRST TOOL MUST CREATE own directory/environment/math draft and immediately compile; do not repeat DS112's 25 signature/location searches. Use existing DS112 build.py as template; own objects prefix followed by DS112 environment's LEAN_PATH. Read that JSON via Python, never print its huge LEAN_PATH. Use same official4.35 lean. The whole task is pure existing Mathlib topology: no dependency rebuild or project-wide read. Actual compiler diagnostics justify at most two narrow API lookups; if blocked after two real attempts, save exact errors for root, not another inventory.

Single mathmodule plus all-owned Audit template from DS112. Compile actual source and first all-owned standard3/safety audit, including generated/private declarations. Final6steps small REPORT and EXACT shared READY_FOR_COMMIT format: source_files dictionary FULL repository-relative path→SHA256; files list FULL repository-relative STRINGpaths; build full actual successful PRIMARY mathematical receipt with argv/cwd/finished_at/log_path/log_sha256/source hashes; next_step nonempty. Include every own Lean file in both. Keep primary math stdout free of descriptive forbidden-axiom words; actual Audit checks still mandatory. Own local .gitignore may ignore objects and unignore build/*.json/log but leave it outside guardedmanifest. Preserve all failed receipts. No Git/index/state/other-worker source, no account/model/payment/API/security changes. Host commits after you finish. No Poincare/DET/end-improvement completion claim beyond exact statements above.
