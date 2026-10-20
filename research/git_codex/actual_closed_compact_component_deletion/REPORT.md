# CX-ACTUAL-CLOSED-COMPACT-COMPONENT-DELETION — author compiled

For every SAME original realization R and stage n, its literal retained region is closed and nonempty, has relatively compact complement, retains exactly the old noncompact closed-tail components, and every retained component meets BOTH actual physical ends. Its ambient frontier lies in the original level, and retention pulls back to a clopen subset of that original level fiber. All hypotheses of the geometric instant push and generic retention topology are internally supplied from R; no D or desired clopen/component certificate is a final input.

## Literal same-R region and exact terminal

Namespace `Poincare4D.ActualClosedCompactComponentDeletion`. This module reuses the existing definition without changing or rescaling R:

```lean
S := ActualClosedTailCompactRegion.retainedSet R n
  = {x | R.inputs.level n≤R.function x ∧
      ¬IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x)}
```

The terminal is `original_closed_compact_component_deletion R n`. For `W=CappedCylinder (U:Set P)`, `g=R.function`, `a=R.inputs.level n`, it returns the complete package:

```lean
IsClosed S ∧ S.Nonempty ∧ IsCompact (closure Sᶜ) ∧
(frontier S ⊆ {x | g x=a}) ∧
IsClopen ((Subtype.val : {x : W // g x=a} → W) ⁻¹' S) ∧
∀x∈S,
  connectedComponentIn S x = connectedComponentIn {z | a≤g z} x ∧
  ¬IsCompact (connectedComponentIn S x) ∧
  (∃p : P, bottom (U:Set P) p∈connectedComponentIn S x) ∧
  (∃q : U, top (U:Set P) q∈connectedComponentIn S x)
```

Only the true native base assumptions `{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`, `{U : Opens P}`, `R : OriginalRealization U`, and `n : ℕ` occur. The checked full telescope is printed in `build/Audit-001.log`. The level fiber map is the literal original subtype inclusion into W, not an abstract identification or chosen replacement level.

Individual genuine consumers are `original_retention_topology`, `retained_component_eq`, `retained_component_noncompact`, and `retained_component_meets_both_ends`.

## Mathematical assembly

`original_retention_topology` installs the already proved actual `LocallyConnectedSpace W` from native capped-cylinder topology. It never assumes local connectedness of the CLOSED tail A. It sets A={g≥a}, B={g>a}; continuity of the SAME R.data.smooth proves A closed and B open, while the genuine inequalities give B⊆A.

The SAME `original_regular_tail_push R n` is called internally once in this topology producer. It returns D on [R.inputs.level n,R.inputs.buffer n] with all original three-stratum regular-band, smoothness, compact-sublevel and physical-end premises already discharged. Existing G/DS116 retention results are then applied to the actual D.deformation, D.zero and D.positive, not to a desired map/clopen certificate.

The resulting generic retained set is definitionally the frozen actual retainedSet R n. G gives actual ambient closedness and frontier⊆A\B. From a≤g(x) and not(a<g(x)), antisymmetry gives the exact frontier level g(x)=a. No strict-sublevel density or stronger frontier equality is used. For the level preimage, the actual continuous map `{x // g(x)=a}→A`, x↦⟨x.val,x.property.ge⟩, pulls retention back to a clopen set. The internal proof constructs this map and its continuity; a desired clopen locus is not an input.

The retained-region component equals the SAME old closed-tail component by G's actual saturation theorem. The literal retained predicate supplies its noncompactness. The prior original closed-tail both-end theorem supplies actual bottom p and top q in that old component; rewriting the PROVED component equality puts both witnesses in the actual surviving component itself.

The nonempty and compact-region fields reuse the frozen actual compact-region producer: whole open-tail push trajectories stay in the original strict-tail component; compactness of a closed component yields its H1 endpoint in SAME stage filledHull; component-constant hull membership returns it to the original point. Its complement closure is therefore contained in an actual compact hull, and actual W noncompactness gives nonempty retention. No desired compactness/nonemptiness field is assumed by the final package.

## Provenance and changed-only verification

Frozen dependencies reused unchanged:

- G `retained_closed_components/RetainedClosedComponents.lean`, parent supplied full commit `6bf06bcf6e57cfea185d0d7005aaa5576903ca25`.
- DS116 `DS-116-instant-push-clopen-locus/InstantPushClopenLocus.lean`, existing author-compiled object; exact source/object SHA256 pinned in source-manifest.json.
- Actual compact-region producer, parent commit abbreviation `3834efcc9`; closed-tail bridge `97b16b516`; instant push `9a4fbf76`; actual native compact/end control `259258ff9`. No abbreviated commit was expanded by guessing or Git.

The environment inherits the frozen actual compact-region bank and prepends only own/G/DS116 objects. Current original-R bank precedence is retained; the selected OriginalCountableMorseDecomposition object is the actual original-R scope. Exact selected object paths and source/object hashes are recorded in `source-manifest.json`. No frozen source, strict-sublevel density/collar producer, or unchanged reference dependency was rebuilt or edited.

- Successful actual math: `build/ActualClosedCompactComponentDeletion-002.json` / `.log`, official Lean 4.35.0, exit0, EMPTY log.
- FIRST all-owned gate: `build/Audit-001.json` / `.log`, official Lean 4.35.0, exit0, ALL5 module-owned declarations. Transitive axioms only propext, Classical.choice, Quot.sound; no owned axiom, unsafe, partial or implementedBy declaration. Both principal terminal #print axioms commands separately report standard three.
- Current source before/after, environment, log and object hashes match both final receipts. Real process start/completion UTC, exact argv/cwd and elapsed times are recorded. The initial let-set inequality elaboration diagnostic is preserved, not counted as a successful proof.

Status: author-compiled and all-owned audited, frozen for parent use. Independent semantic milestone review remains separate. No Git/index/Engine/shared-state operations or old-source edits were performed.

## Scope boundaries

This is the exact literal closed-tail compact-component deletion SUBSET and its proven topology, component and compact-region properties on original W. It does not assert a new smooth manifold/charted structure on that subset, collar or regular frontier realization, a whole compatible reindexed exhaustion, pi0 injectivity, handle exchanges or a full smooth collared deletion. The deleted complement itself is not claimed compact; its closure is compact. Frontier containment is not equality with the entire original level fiber.

Root's separate strict-sublevel density and subsequent collar/product or further handle constructions are untouched. No SC(W)⇒SC(level) inference, Whitney/DET, cancellation or same-W proper product follows from this package. The original theorem remains incomplete.
