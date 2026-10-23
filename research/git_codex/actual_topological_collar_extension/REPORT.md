# Actual topological collar isotopy extension

Task CX-ACTUAL-TOPOLOGICAL-COLLAR-EXTENSION, Codex root.
Author compiled; independent assembly review recorded separately. Original theorem incomplete.

## Two actual proved targets

Namespace `Poincare4D.ActualTopologicalCollarExtension`:

1. `topologicalCollarExtensionTarget_holds` constructs an actual ambient homeomorphism family from a given topological level isotopy in a genuine open product collar. Generic input spaces only have topology (and T2 on the ambient W); there are no manifold/smoothness premises on the collar or isotopy. It gives joint continuity for BOTH forward and inverse families, H 0 = identity, the WHOLE original collar formula and inverse formula, plateau action, a single compact support equal to the literal F([sm,sp] × K), height preservation and pointwise protection of every disjoint set.
2. `actualFlowCollarExtensionTarget_holds` consumes the actual existing `flowCollar B` on the SAME original `CappedCylinder U`. It retains all the generic laws and proves the original height g is preserved everywhere (forward and inverse), both actual physical ends are fixed, central-level action is precisely Ψ, and the formula uses exactly the SAME B.dynamics.flow.

## Construction and reuse

The scalar cutoff is Claude's existing proved `collarCutoff`; no cutoff/smooth bump theorem was rewritten. The new product homeomorphism is literally `(h,x) ↦ (h, Ψ(t*χ(h)) x)`, with the inverse using Ψ(t*χ(h))⁻¹. Conjugate this family through the given homeomorphic collar, then use the existing `OpenSubsetHomeomorph.exists_identityExtension` across the open collar seam. Its closed ambient carrier is proved compact as the image of a compact height interval times K, and closed using T2 W. No properness of the entire collar is assumed.

On the original W, the same B's height and end-membership laws transfer the exact product formulas and support avoidance. There is no replacement of W, B, g, K or the supplied level isotopy.

## Explicit remaining inputs and limits

* Ψ is GIVEN as a family on ℝ with joint forward and inverse continuity and Ψ 0 = identity. This theorem does NOT infer isotopy from an arbitrary compactly supported homeomorphism ψ.
* Ψ has ONE uniform compact carrier K. The actual consumer explicitly requires K to avoid both original physical ends.
* In the actual consumer, the existing ambient g/B and flow collar remain smooth; the supplied Ψ need NOT be smooth. In the generic theorem even the collar only needs to be a homeomorphism.
* No actual Whitney isotopy is produced. Previous weak continuous disk replacements are not upgraded to ambient isotopy by this result.
* No moved-singleton N5, embedded Whitney disk, DET, Casson standardness, 2/3 cancellation or final product has been proved here.
* Claude's moved-tube/Q task remains separately owned. This is the exact supplier for its conjugated radial isotopies and later genuine Whitney band realization; it does not discharge that entire task.

## Verification

Official local Lean 4.35.0, reused dependency objects (no supplier rebuild).
Six final modules: TopologicalCollarTarget003 / Core002 / ActualFlowCollarTarget001 / Core002 / Raw001 / Audit001, all exit 0 with zero warnings.
Full target/raw types are definitionally equal; raw statements are copied in full, not stronger variants. ALL16 / PRIVATE0 / GENERATED6 transitive axiom queries only propext, Classical.choice and Quot.sound. All owned declarations are also checked against new axioms/unsafe/partial/implementedBy; both main declarations have explicit #print axioms.
VERIFICATION.json ties current source bytes, captured source, logs and objects. FROZEN_TARGETS.json binds the two frozen targets; SOURCE_PINS.json binds existing actual source/object suppliers.
Failed imports and the first actual-core style warning remain in build history. They are not final PASS receipts. The environment now derives first from the already compiled Claude T1/L0 environment to avoid incomplete namespace overlays; the canonical path and unqualified duplicate of OpenSubsetIdentityExtension are not imported together.

No public push, WIP cleanup, account changes or new model were performed for this proof.
