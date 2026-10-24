# CL-RESUME-JUNCTION-LOCAL-INVERSE

Owner Claude-Q, same existing session/model. Prior task71c98891c/handoffb047607a7 complete; no overlapping process. Exclusive NEW scope claude-q/research/git_claude/actual_junction_local_inverse. Codex2 owns angular IFT/compact cover, root whole C3 assembly; do not duplicate either.

Consumer target freeze957e7cdf6 supplied by Codex2. Prove exact junctionLocalInverseTarget via importing existing Target; no weakening, chart/readout success inputs or original-map replacement. Carefully check its actual phase normalization against original atlas; if false report counter-computation rather than force it. The source is original endpoint/fullarc geometry already worked on, not an unproved new topological principle. Root fullC3ImageCover_of_junction already compiles; this leaf feeds its only remaining junction-neighborhood input.

Preserve model/account/security settings. Actual official435 compiler, std3/owned/closure safety and original raw type; commit then handoff. No public push. User-authorized independent proof, not review-only.

# Precise successor: original LOCAL junction inverse readout

This is one leaf for the full original junction compact image cover. Owner to be assigned by root; write only the new exclusive scope assigned by root. Do not edit this supplier or rebuild it. Do not implement angular IFT/compact cover or outside-half cover, which have other owners. No new models, no public push, no sorry/admit/custom axioms. Report partial honestly if unfinished.

## Compiled frozen consumer and required producer

Import `JunctionLocalInverseTarget` from the existing supplier objects directory below. Prove exactly:

```lean
theorem junctionLocalInverseTarget_holds :
    Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget := by
  -- actual original-map proof
```

The producer may live in your own namespace. Its type must be exactly this existing target; no successful chart-membership, phase, inverse, containment, smoothness, or cover premise may be added. No `NoTerminalVertices` hypothesis is needed. The following is the complete compiled definition and actual inverse (not a schematic signature):

```lean
import JunctionTrackTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The actual native chart inverse of the literal original track value.
Only the eventual proved target-membership region is consumed. -/
def junctionReadout (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : I)
    (τ : ℝ) (ht : (t : ℝ) ≤ t₁) : ℂ × ℂ :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  (lChartDiffeo (ieFamily T (T.children 1 w).1) (junctionIndex T w j)).symm
    (truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)),ht⟩))

/-- Exact local-half inverse leaf, with arbitrarily small chart-coordinate
control for the later finite angular cover. No successful chart/readout premise. -/
def junctionLocalInverseTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (j : Bool) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < 1/8 ∧
      ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-jTau j| ≤ δ →
        0 ≤ jSide j*(τ-jTau j) → ∀ ht : (t : ℝ) ≤ t₁,
          let q := junctionReadout T w j t τ ht
          ∃ hq : q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j),
            fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨q,hq⟩ =
              truncC3Map T w (Sum.inr ⟨(t,
                (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)),ht⟩) ∧
            q.1.im ≤ 0 ∧ (jPolarC (jNeg T w) j q).2 = (Real.pi/2 : ℂ) ∧
            dist q (endpointCoord j 0) < ε

theorem junctionLocalInverseExactRaw (h : junctionLocalInverseTarget) : junctionLocalInverseTarget := h
end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseExactRaw

```

The bound epsilon is arbitrary and positive. This lets the geometric consumer choose its finite angular cover radius first. The zero-time and endpoint cases are included. `jTau false = 0`, `jTau true = 1/2`; `jSide false = 1`, `jSide true = -1`. The local half is `0 <= jSide j * (tau-jTau j)`. Circle coercion and `circleCoordinate.symm` are the literal original source, never a radial-source surrogate. The inverse is the actual `lChartDiffeo.symm` of the literal `truncC3Map` value, with its existing `lChartedSpace` instance. The existential `hq` and `fMap` equality must be proved.

## Immutable supplier receipts and imports

Supplier root: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_junction_track_piece_cover`.
Prepend its `objects` directory to your inherited official435 `LEAN_PATH` (do not rebuild it). `JunctionLocalInverseTarget-001` succeeds, source/snapshot SHA256 `a7d3979588ddc8161e27ccbd407e0d4f297a53a2c29785533e22e767ea61bcbc`; receipt `build/JunctionLocalInverseTarget-001.json`; immutable source `build/JunctionLocalInverseTarget-001.source.lean.txt`. This module only freezes the target, not its producer.

The endpoint producer is already committed in proof `386b301c4`, handoff `267db22cd`. Import `JunctionEndpointReadout` (or `JunctionEndpointCover`). Exact names in namespace `Poincare4D.ActualJunctionTrackPieceCover`:
- `endpointCoord`, `junctionIndex` from `JunctionTrackTarget`.
- `endpoint_mem T w j t (ht : 0 <= t) (hsmall : t < 8 * jEta T w j)` from `JunctionEndpointCoords`.
- `endpoint_readout T w j (t : I) (ht : (t : Real) <= t₁) (hm : endpointCoord j t ∈ fSrc T parent (junctionIndex T w j))` equals the literal original endpoint `truncC3Map`. Successful receipt `JunctionEndpointReadout-005`; both signs, both endpoints, t=0 included.
- `junctionEndpointPieceCoverTarget_holds` from `JunctionEndpointCover`, receipt 003. This is only the endpoint subtarget, not the full neighborhood.

Original source atlas: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/Junction{Chart,ChartOpen,Compat,Disk,Formula}.lean`, namespace `Poincare4D.ThreeStageSmoothAtlas`. Existing source has `jChart_parent`, `jChart_eq_parent_interior`, `jChart_seam_value`, `isOpenEmbedding_jChart`, `jDiskInv_jDisk`, `jDisk_injOn`, `cdisk_injective`; inspect the exact signatures before use. Incoming atlas is `.../actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean`, namespace `ThreeStageSmoothAtlas.Incoming` with `fSrc/fMap/fVal/ieFamily/ieSet`.

Original FULL closed local arc supplier: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_full_local_arc_track_formula`, proof `9ca5a5378`. Import `FullLocalArc` and prepend its existing `objects`. Namespace `Poincare4D.ActualFullLocalArcFormula`; exact producer `fullLocalArcTarget_holds : fullLocalArcTarget`, also `fullLocalArcFormulaTarget_holds`. It gives original `thirdCoreTrack` in actual `localInclusion`, exact closed realization for every `tau ∈ Icc 0 (1/2)` and all t:I, with `arcLongitudinal`, `arcCoordinates` and left/middle/right sign formulas. Negative `radialSource` small window does NOT cover the full local arc.

Outside-half supplier is complete separately: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_junction_outside_cover`, proof `71c98891c`, handoff `b047607a7`; `Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds`. Its source may be read for parent/cdisk calculations, but this leaf must prove the local half.

## Expected mathematical route, not additional assumptions

Use continuity of the actual original track at `(t,tau)=(0,jTau j)`, endpoint readout at t=0, and open target of the actual junction chart to put a small rectangle in its image and make its actual inverse uniformly epsilon-small. Establish q.im <= 0 via the actual quotient parent/interior and seam alternatives (include t=0). Use the full original local arc's left/right endpoint formulas after choosing delta sufficiently small, actual parent cdisk injection/realization and the true `jDisk` inverse to prove its polar second coordinate is exactly pi/2. This last coordinate is the junction polar coordinate, so account for the right-port sign/normal-angle transforms explicitly. Do not assume original `jParent` or regularized `jLocal` already equals the track.

## Delivery gate

Official435 bounded source-bound compile. Freeze exact target first (import the existing target rather than copying a weaker one). Deliver the real producer, raw target theorem, #print axioms/std3 and producer-closure safety gate including owned generated declarations, source hashes, successful source snapshots/receipts/logs and proof/handoff commits. No whole theorem or immersion claim.
