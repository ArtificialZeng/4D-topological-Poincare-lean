# CX-RESUME-FIXED-CURVE-CAP-AVOIDANCE

Owner: Codex4, /Users/zeng/Lean4D-worktrees/codex-4, agent/codex-4.
Exclusive scope: research/git_codex/actual_fixed_curve_cap_avoidance/.
Status: READY; root explicitly dispatches after the compactness review handoff.

## Real consumer and boundary
The original C3 has piecewise chart/seam/crease strata. SAME prepared cap finite intersections alone do not supply native transverse ORIGINAL opposing branches. Before source-supported separate cap perturbations, caps must be made disjoint from actual lower-dimensional bad image strata while preserving the retained collar and existing genericity. This task supplies the reusable finite fixed-curve avoidance step. It does NOT supply actual C3 bad-stratum coverage or regularity, nor a full Whitney disk, dual or DET. Do not add an unproved successful replacement as an assumption.

## Exact raw target to freeze and compile first
Use existing native4 model `ManifoldRelativeImmersion.IPlane` and `JFour`, existing `NativeSelfTransverse`, `selfTriples`, `RelativeReplacement`; no new weakened definitions. Add the normal namespace opens/types needed but preserve this content:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (κ : Type) [Fintype κ] (c : κ → ℝ → X) (K : κ → Set ℝ)
  (d : ℂ → X),
  (∀ i, ContMDiff 𝓘(ℝ, ℝ) JFour ∞ (c i)) →
  (∀ i, IsCompact (K i)) → ContMDiff IPlane JFour ∞ d →
  ∀ (S U A B : Set ℂ) (O : Set X),
  IsCompact S → IsOpen U → IsCompact A → A ⊆ S →
  (∀ z ∈ S, Function.Injective (mfderiv IPlane JFour d z)) →
  (∀ z ∈ S, JFour.IsInteriorPoint (d z)) →
  NativeSelfTransverse d S → selfTriples d S = ∅ →
  (∀ x ∈ A, ∀ y ∈ S, d x = d y → x = y) →
  (∀ i, ∀ z ∈ S \ U, ∀ t ∈ K i, d z ≠ c i t) →
  IsCompact B → IsOpen O → Set.MapsTo d B O →
  ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
    (∀ z ∈ S, Function.Injective (mfderiv IPlane JFour β z)) ∧
    (∀ z ∈ S, JFour.IsInteriorPoint (β z)) ∧
    NativeSelfTransverse β S ∧ selfTriples β S = ∅ ∧
    (∀ x ∈ A, ∀ y ∈ S, β x = β y → x = y) ∧
    RelativeReplacement d β U ∧
    (∀ i, Disjoint (β '' S) (c i '' K i)) ∧ Set.MapsTo β B O
```

## Proven suppliers and design freedom
Inspect and reuse, do not reimplement:
- codex-desk actual_protected_curve_avoidance / actual_finite_protected_curve_avoidance: actual finite cover, local bump masters, dimension 3<4 no-coincidence Sard. Those curves are d∘source curves and are NOT directly the arbitrary fixed c here.
- codex-desk actual_fixed_sheet_protected_preparation / actual_movable_finite_sheets / actual_compact_cross_disk_preparation: finite fixed-sheet parameter master and retaining genericity, compact residual separation.
- codex-3 actual_cross_preparation_open_control (proof018ade847): arbitrary compact B in open O is retained in the SAME parameter choice, not a later unsupported perturbation.
Math source: relative smooth general position / parametric Sard, as implemented in these existing native-manifold producer proofs. Identify actual source theorem consumed in REPORT. Original ultimate consumer is Freedman third-core cap preparation; this task makes no claim to discharge that consumer without actual bad-stratum geometry.

Check absence of a pre-existing exact fixed-curve producer in the narrow imported sources. If exists, consume it; otherwise freeze Target001 and prove via genuine compact coincidence cover plus Sard (2+1<4), preserving ALL fixed-side and open-control data. Check empty sets and protected boundary. No full-repo reread/hashing. You independently choose proof decomposition. On a real false target or incompatible precondition report the exact obstruction immediately; do not silently strengthen target.

## Validation / handoff
Official pinned Lean4.35 environment, bounded builds, immutable source/log/receipt. Compile raw target, producer/raw consumer, all owned+private+generated std3/safety and real-supplier closure once at module completion. Commit exact exclusive scope and HANDOFF with proof SHA and residual original bad-stratum input. Root handles integration. No external models, no writes other worktrees, no push. Historical queues stay held.
