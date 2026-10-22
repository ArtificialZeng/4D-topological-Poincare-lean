# Canonical continuous normal quotient coordinates

Author packet for CX-INTERNAL-NORMAL-QUOTIENT-CONTINUOUS-COORDINATES, task integration pin 808bcf8ce3d90784cb9ad441d8665621a409d58e. The previously sealed complementary-plane scope and the root transition scope were read only. No Git, account/model changes, foreign writes, or dependency rebuilds were performed.

The frozen raw input is a real normed vector space V, A : Complex →L[Real] V, an actual E : (Complex × Complex) ≃L[Real] V, and the actual horizontal-column equality E(u,0)=A(u). No continuity certificate for a desired coordinate map, global frame, abstract transition certificate, or extra finite-dimensional instance is assumed.

The actual fibre is the existing quotient type `V ⧸ A.range` with its canonical Mathlib quotient topology. No alternative fibre topology or TopologicalSpace instance is defined.

## Exact compiled API

Prepend this scope's `objects` directory to the inherited environment, and import `NormalQuotientCoordinates`. Names are under `Poincare4D.ActualNormalQuotientCoordinates`.

- `canonicalNormalQuotientEquiv A E hE : (V ⧸ A.range) ≃L[Real] Complex` is the actual continuous linear equivalence.
- Its underlying linear equivalence is definitionally root `ActualNormalTransition.trueNormalQuotientEquiv A E hE`; the `_toLinearEquiv` theorem records this equality.
- `_mk` proves Q([v]) = snd(E.symm v).
- `_symm_apply` proves Q.symm(w) = [E(0,w)].
- `quotientProjection_continuous A` and `quotientProjection_isOpenMap A` prove the canonical quotient projection is continuous and open.
- `canonicalNormalQuotientEquiv_transition A E F hE hF` proves the exact CLE equality QE.symm.trans QF = root `normalChangeEquiv A E F hE hF`.
- `canonicalNormalQuotientEquiv_change` proves the actual coordinate diagram on every quotient class.
- `normalChangeEquiv_symm` and `normalChangeEquiv_cocycle` are direct continuous-linear versions of the root inverse and cocycle, reusing its actual algebra.
- `rawTarget_holds` and `transitionTarget_holds` discharge both frozen targets.
- `NormalQuotientCoordinatesConsumer` contains expanded raw-coordinate and transition consumers, literal forward/inverse transition formulas, and an actual continuous-linear cocycle consumer.

## Continuity proof

Forward continuity is derived using `A.range.isQuotientMap_mkQL.continuous_iff`: the composite with the canonical quotient projection is the already-continuous actual map v ↦ snd(E.symm v). Inverse continuity is the composition of the continuous normal column w ↦ E(0,w) and the canonical `A.range.mkQL` projection. Openness comes from `A.range.isOpenQuotientMap_mkQL.isOpenMap`, using the normed additive continuity of V.

Thus the construction promotes the existing root algebra, rather than replacing its quotient or redoing its normal transition arguments. Source and object hashes for the reused root supplier and canonical quotient API are pinned in SOURCE_PINS.json and checked by evidence/check_receipts.py.

## Scope and evidence

This packet provides canonical topological coordinates on individual literal normal quotient fibres and their exact actual coordinate transitions. It does not construct a total normal bundle atlas, global frame, parameter-continuous complement selection, Whitney framing, DET, or the original Freedman theorem. Native tangent fibres are not silently identified globally.

All accepted sources compile with the official Lean 4.35 compiler through source-bound bounded wrappers. Every failed attempt is preserved with its exact source snapshot and actual exit code. The final audit covers all owned declarations, including private/generated names, permits only propext/Classical.choice/Quot.sound, and rejects owned axioms, unsafe/partial declarations, and implementedBy replacements. Accepted receipts, source/object hashes, audit counts, and the declared host file set are recorded in VERIFICATION.json and HOST_MANIFEST.json.
