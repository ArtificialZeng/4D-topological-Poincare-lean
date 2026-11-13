# M0 reading record

Scope is LEAD-CX-BLOCK-SPINE, 2026-11-12. Claude leads. The authority JSON and current CLAUDE.md and leader handoff were read. All external files are read-only. No agents, Git mutations, configuration changes, or installations are used.

## Frozen contract and source

`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/source/PlacementGeometry.lean`, lines 18–55, defines the literal block, negative and positive faces, actual core, and all seven frozen `BlockSpine` fields. The source statement is Freedman 1982, printed p.379, extracted text lines 945–956 in `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

The older target, NEXT_TASK, SOURCE_MAP, and six consistency results were read in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reembedding_contract`. They retain the actual closure domain and full negative cylinder. The independent review `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_collar/REVIEW.md`, lines 143 and 176, calls for an actual block supplier and warns that the SDR alone does not supply the required homeomorphism.

## Definitions and coordinates

The paths in the following list are relative to `/Users/zeng/Lean4D-worktrees/codex-4/stable435/formal/Poincare4D`.

- `FiniteKinkPorts.lean`, lines 11–16 and 55–59. Labels are `Fin n × Bool`. Port centers are the complex real numbers `4*k + (if b then -1 else 1)`. `outerRadius n = 4*(n+1)`. The outside base is the closed disk of that radius with the open radius-1/4 port disks removed. `Outside n` is its product with the closed normal disk of radius 1/8. `OuterTorus n` is the outer base circle times that full normal disk.
- `GlobalSelfPlumbing.lean`, lines 24–27 and 115–133. `Plane = ℂ`, `portRadius = 1/4`, `normalRadius = 1/8`. Each `LocalPatch sign` is `KinkyPlumbing.ClosedPlumbing sign`. Its two outer solid tori have base radius 1/4 and full normal radius 1/8.
- `KinkyPlumbing.lean`, lines 363–365 and 377–407. `closedTube r R = {p | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ r}`. `closedCrossSet r R` is the union of this tube and the exchanged tube. `ClosedPlumbing` is the adjunction of two tubes along the closed bidisk of radius r, using the signed swap. `closedPlumbingHomeomorph` identifies this quotient with the bounded cross set. Thus the actual chart is the cross `{‖w‖ ≤ r} ∪ {‖z‖ ≤ r}` intersected with `{‖z‖ ≤ R, ‖w‖ ≤ R}`. Here R=2r exactly.
- `KinkyPlumbing.lean`, signedSwap and planeTwist near the beginning, and `GlobalSelfPlumbing.lean`, lines 143–164. The sign acts by exchanging coordinates with the real-linear plane twist in both coordinates. Local ports are leftOuter for false and rightOuter for true.
- `FiniteKinkPorts.lean`, lines 101–109. `outsidePort ⟨(k,b),(z,w)⟩ = (center(k,b)+z,w)`. It is an injective closed embedding, lines 118–137.
- `FiniteKinkQuotient.lean`, lines 14–18 and 42–48. `LocalPatches s = Σ k, LocalPatch(s k)`. `localPorts s` retains k and applies the corresponding signed left/right local port. `Space s = AdjunctionSpace (localPorts s) outsidePort`. The relation identifies each local port point with the same outside port point, symmetrically, followed by quotient equivalence closure. `port_coherence`, lines 88–92, gives precisely this equality. The quotient is compact and Hausdorff, lines 44–53. Both piece inclusions are closed embeddings, lines 64–79.
- `FiniteKinkCore.lean`, lines 17–21, 52–62, and 141–156. `SourceDisk n` is the closed radius-outerRadius disk. Its closed pieces are the outside base and each closed port disk. `coreDisk s` pastes `outsideCore`, the outside normal-zero section, and `holeCore`, the signed local coordinate axis at `x-center(k,b)`. The pasting agrees at actual ports, lines 80–100. The core outer circle is exactly the raw marked center circle, lines 158–167.
- `FiniteKinkCoreRange.lean`, lines 18–20 and 37–69. The range of coreDisk is exactly the outside zero section union all local axes. `strongDeformationRetractActualCore` rewrites this equality and uses the genuine finite quotient SDR.
- `FiniteKinkBoundaryDefs.lean`, lines 16–28. `localBoundary s` pulls back the complement of `localGood`; `outsideGood` requires both base norm strictly below outerRadius and normal norm strictly below normalRadius. `outsideBoundary` is its complement. `boundarySet s` is the union of the actual images of localBoundary and outsideBoundary, via `MarkedAdjunctionBoundary.quotientSet`. Lines 32–38 characterize the local retained boundary by both coordinate norms at least r. In the bounded cross this is the union `‖w‖=r, r≤‖z‖≤R` and `‖z‖=r, r≤‖w‖≤R`. Their intersection is the concave corner torus `‖z‖=‖w‖=r`. The outer port faces are glued to the outside piece, with only their normal rim retained as physical boundary. Lines 48–60 characterize outsideBoundary by base norm = outerRadius or normal norm = r. Lines 87–116 give exact membership on piece inclusions and closedness.
- `FiniteCorrectedOuterMark.lean`, lines 21–22, 32–34, 65–66 and 85–93. `correction s = -2 * Σ k, (if s k then -1 else 1)`. `markingTwist s` is the homeomorphism rotating the normal disk over each outer base point by this integer winding. `correctedMark s = outerMark s ∘ markingTwist s`. Its whole range equals the raw mark range. It fixes the marked normal-zero center circle, lines 79–83. It is a closed embedding, lines 68–69.
- `FiniteCorrectedOuterMark.lean`, lines 95–105. `torusBoundary n = {p | ‖p.2‖=normalRadius}`. Its corrected image equals its raw image. The convex outer corner is the outer base circle times the normal circle. The entire negative face is the solid torus, including the normal disk interior.

## Actual SDR near a kink

`LocalPlumbingRetraction.lean`, lines 22, 38, 67 and 112–113, defines

```
coefficient C a b = min 1 (max 0 (C*(a-b)/a))
scaled C (z,w) = coefficient C ‖z‖ ‖w‖ • z
retractionAmbient C (z,w) = (scaled C (z,w), scaled C (w,z))
homotopyAmbient C (t,p) = lineMap p (retractionAmbient C p) t
```

At the actual radii, `C=R/(R-r)=2`. The map fixes both axes. On a retained boundary arm `(‖z‖=a, ‖w‖=r)` with r≤a≤R, its endpoint is `(2*(a-r)/a • z,0)`. The concave corner torus goes to zero, and the outer port has its base unchanged. On the exchanged arm the formula is exchanged, with signed-swap equivariance proved at lines 187–207. The straight-line homotopy stays in the cross by tube convexity, lines 122–126. It is generally different from a cylinder parametrization on arbitrary interior points, so a proof must use the boundary restriction and independently prove the boundary-cylinder map is bijective.

`GlobalPlumbingRetraction.lean`, lines 52–64, transports that homotopy through the signed local homeomorphism. `FiniteKinkRetraction.lean`, lines 25–38, 52–78, and 96–108, pastes it with outside normal contraction `(z,w)↦(z,(1-t)w)` and descends through all actual ports. `FiniteKinkCoreRange.lean`, lines 63–69, identifies its retract target with the actual disk range.

## M0 validation

The required first probe `python3 dev/probe/run.py dev/probe/Imp.lean` passed, exit 0, archived as `dev/probe/runs/002-Imp`. It verifies simultaneous imports of PlacementGeometry, ReembeddingCoreConsistency and FiniteKinkRetraction. M0 itself has no new Lean declarations. Source-bound official compilation starts with M1.
