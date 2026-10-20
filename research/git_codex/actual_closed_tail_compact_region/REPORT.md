# CX-ACTUAL-CLOSED-TAIL-COMPACT-REGION — author compiled

For the SAME original realization R and stage n, the complement of the literal retained noncompact-closed-tail-component region has compact closure in the SAME actual W. Its closure is contained in the already proved compact filled hull of the SAME original sublevel K. The retained region is genuinely nonempty. All final results construct the required actual instant push internally; D is not an extra final input.

## Exact region and principal outputs

Namespace `Poincare4D.ActualClosedTailCompactRegion`. Let `W=CappedCylinder (U:Set P)`, `g=R.function`, `a=R.inputs.level n`, `b=R.inputs.buffer n`, `K=R.exhaustion n`. The local definition is exactly:

```lean
def retainedSet (R : OriginalRealization U) (n : ℕ) : Set W :=
  {x | R.inputs.level n≤R.function x ∧
    ¬IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x)}
```

Principal actual original-data theorems:

```lean
retained_compl_subset_filledHull R n :
  (retainedSet R n)ᶜ ⊆ filledHull (R.exhaustion n)

closure_retained_compl_subset_filledHull R n :
  closure ((retainedSet R n)ᶜ) ⊆ filledHull (R.exhaustion n)

isCompact_closure_retained_compl R n :
  IsCompact (closure ((retainedSet R n)ᶜ))

retainedSet_nonempty R n : (retainedSet R n).Nonempty
```

Common true parameters are `{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`, `{U : Opens P}`, and the SAME `R : OriginalRealization U`, `n : ℕ`. Existing actual capped-cylinder charted/manifold instances are used; there is no new boundaryless W instance. Exact elaborated headers are printed in `build/Audit-001.log`.

## Actual trajectory and substantive compact bound

`instantPush_mem_open_component` takes a true `InstantTailPush U g a b`, an actual point x with a<g(x), and any s in unitInterval, and proves

```lean
(D.deformation (s,⟨x,hx.le⟩)).val ∈
  connectedComponentIn {z | a<g z} x
```

This is the WHOLE actual trajectory, including s=0. It follows from the exact D.height formula: s≥0 and min(0,g(x)-b)≤0 give g(D(s,x))≥g(x)>a. The actual trajectory is continuous and starts at x by D.zero. Its entire range is preconnected and lies in the strict tail, so it belongs to the actual strict-tail component at x. No desired trajectory or component-agreement premise is used. The native corollary `original_push_mem_complement_component` rewrites only the existing exact original strict-tail/K-complement equality, retaining the original K, D, g and W. In particular it gives actual H1x in the SAME K-complement component of x.

For x outside retainedSet there are two real cases. If g(x)≤a, the original R.exhaustion_eq n places x in K, hence in filledHull K. If a<g(x), the literal not-retained predicate forces compactness of its actual CLOSED-tail component. `original_regular_tail_push R n` internally supplies D on SAME g,a,b, with every smooth/proper/three-stratum regular-band premise already discharged by R. The frozen closed-tail compactness iff then gives H1x∈filledHull K. The whole strict-tail trajectory proves H1x belongs to x's actual K-complement component, so `filledHull_constant_on_component` transports that real membership back to x. This is the missing connection between the closed-component compactness result at the pushed endpoint and the original point, not an assumed desired bound.

The original hull is compact by the actual15 native producer, hence closed in actual Hausdorff W. Taking closure of the proved complement inclusion therefore stays in that SAME hull. Closed-subset compactness yields compactness of the complement's CLOSURE. If retainedSet were empty, its complement closure would be all W, contradicting `original_noncompact_univ R`. No desired nonempty retained component or new compactness certificate is a final input.

## Provenance and actual verification

Dependencies are the frozen original closed-tail bridge (parent commit abbreviation `97b16b516`), actual instant push (`9a4fbf76`), and actual original filled-hull/noncompact-W suppliers (`259258ff9`). Exact source/object hashes and first-resolved bank objects are in `source-manifest.json`. Commit abbreviations are parent-supplied and were not expanded by a Git lookup. This module does NOT import or depend on the concurrently authored generic retained helper.

The environment inherits the root closedbridge environment exactly in its path bank, prepending only own objects. No frozen source or unchanged dependency was rebuilt.

- FIRST own mathematical compile: `build/ActualClosedTailCompactRegion-001.json` / `.log`, official Lean 4.35.0, exit 0, EMPTY log.
- FIRST all-owned audit: `build/Audit-001.json` / `.log`, official Lean 4.35.0, exit 0, ALL7 module-owned declarations, including the literal definition. Transitive dependencies only propext, Classical.choice, Quot.sound. No owned axiom, unsafe, partial or implementedBy declaration. Principal terminal #print axioms outputs separately report standard three.
- Receipts record real process start/completion UTC, exact command/cwd, source before/after SHA256, environment/log/object hashes and elapsed time. Current source/environment/log/object bytes were matched to both successful receipts before freezing.

Status: author-compiled and all-owned audited, frozen for parent development use. Independent semantic milestone review is separate. No Git/index/Engine/shared-state or old-source edits were performed.

## Scope retained

The accurate conclusion is compactness of the deleted complement's CLOSURE, not compactness of that complement itself. This does not prove retainedSet closed, a smooth/regular frontier, collars, a homeomorphism of closed and open tails, or a controlled Morse presentation of the new region. Root will identify this literal predicate with the independent retained-component helper and assemble the original R compact-component deletion. No π0 injectivity, handle exchanges, actual relative2/3 cancellation, Whitney/DET or proper product follows from this module. No SC(W)⇒SC(level) inference occurs. The original topological theorem remains incomplete.
