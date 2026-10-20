# Literal original closed-tube critical complements

Status: AUTHOR_COMPILED_ALL_OWNED_AUDITED. Three new mathematical modules identify the frozen actual117 open unions with independently defined complements of the literal original CLOSED attaching/belt tube subimages. They produce the actual critical surgery-complement homeomorphism, its four branch evaluations, both forward/inverse physical-end set laws, and the explicit original M/h/p selected-realization consumer. Independent semantic acceptance and Git integration remain root tasks. The original topological Poincare theorem is incomplete.

## Literal original objects and correct cutoffs

Namespace: `Poincare4D.ActualLiteralCriticalTubeComplements`. Fix the SAME original index-two Dq, h=`handleHeight Dq`, r=`handleRadius Dq`, sigma=rho/2, ell=c-h and upper=c+h/2=c+r^2/2. The original product neighborhoods are the existing maps

```text
attachingTubeMap Dq : {v : R^3 | norm v < r} x S1 -> AttachingLevel Dq
beltTubeMap Dq      : {u : R^2 | norm u < r} x S2 -> BeltLevel Dq.
```

`closedAttachingTubeImage Dq s` is exactly `attachingTubeMap Dq '' {w | norm w.1.val <= s}`. `closedBeltTubeImage Dq s` is the analogous literal image of the existing `beltTubeMap`. Neither is defined as an image under the desired surgery map.

The required outgoing radius is the proved value

```text
beta = outgoingTubeRadius Dq rho = sqrt((rho/2)^2+h/2).
beta^2 = (rho/2)^2+h/2,  0 < beta < r.
```

The last strict bound is derived from 0<rho<r and h=r^2. Thus both closed subdisks, at sigma and beta respectively, are genuinely contained in the original open tube domains; no different tube map or radius-truncated chart is substituted.

The original tube target sets list inverse-chart membership, total norm <L=`chartComplementRadius Dq`, and normal norm <r. The explicit original maps already satisfy these bounds for EVERY point of their domains. `closedAttachingTubeImage_eq` and `closedBeltTubeImage_eq` preserve all these restrictions and use the original explicit tube inverses to prove their exact image descriptions, for arbitrary s. There is no desired image-equality premise.

## Exact whole-level identification

`attachingTubeMap_norm_sq` proves total norm squared =2h+2 norm(v)^2. `beltTubeMap_norm_sq` proves total norm squared =h+2 norm(u)^2. At the selected cutoffs both images therefore satisfy total norm squared <=2h+rho^2/2, hence lie inside the SAME original closed rb chart ball, where rb^2=2h+rho^2. The two `_subset_barrier` theorems prove this actual ambient containment.

The independently specified literal whole-level complements are

```text
incomingTubeComplement Dq rho =
  (closedAttachingTubeImage Dq (rho/2))^complement
  as a subset of the ENTIRE original AttachingLevel Dq;

outgoingTubeComplement Dq rho =
  (closedBeltTubeImage Dq (outgoingTubeRadius Dq rho))^complement
  as a subset of the ENTIRE original BeltLevel Dq.
```

`incomingUnion_eq_tubeComplement` and `outgoingUnion_eq_tubeComplement` prove EXACT equality with the frozen actual117 unions. For the exterior part, literal tube-image membership contradicts the proved containment in the same closed rb ball. For the local part, membership contradicts the strict source or transformed target cutoff. Conversely, a nonexterior point belongs to the original closed rb ball, so it has the actual chart target membership and total norm <=rb<outer<L. If it fails the strict normal cutoff, the original `attachingTubeInverse` or `beltTubeInverse` constructs an actual preimage inside the relevant closed normal subdisk, contradicting literal tube-image avoidance. Every point of either whole level is covered by this dichotomy.

Both selected tube image sets are genuinely `IsClosed`, by these exact identifications and the already proved openness of the genuine unions. Their complements consequently carry the actual inherited open-subspace topology of the literal endpoint levels. No point outside the chart is dropped from either complement, and no equality of differently truncated images is assumed.

## Actual map, inverse and original ends

`incomingLiteralToUnion` and `outgoingLiteralToUnion` use only the proved set equalities. Their underlying original level points are unchanged by reflexivity. The main object is

```lean
literalTubeComplementHomeomorph D0 J q hq hRho hRhoRadius Phi :
  incomingTubeComplement (indexTwoChart (J.interior.D q) hq) ≃ₜ
    outgoingTubeComplement (indexTwoChart (J.interior.D q) hq).
```

It transports the already constructed genuine `jointSurgeryUnionHomeomorph` across those actual point-preserving identifications. Its inverse, both inverse identities and both continuity proofs are therefore the actual ones proved in actual117. This step is enabled by the new exact whole-level image-identification proofs; it does not replace that missing geometry with a gluing hypothesis.

Four `_apply_exterior`, `_symm_apply_exterior`, `_apply_local` and `_symm_apply_local` theorems give the exact original ambient formulas. With T=upper-ell, the exterior branches are the SAME actual Phi at +T and -T; the local branches are `actualMorseComplementHomeomorph Dq (rho/2)` and its actual inverse. The previously proved all-overlap agreement is retained. There is no shifted energy, new atlas, regular band through the critical point or field-matching assertion below rb.

`literalTubeComplementHomeomorph_ends` and `_symm_ends` preserve membership in BOTH original physical-end SETS by iff. They do not assert pointwise fixation of either end.

## Original M/h/p producer

`exists_original_selected_literal_tube_complement_homeomorph` takes only the original topological charted T2 M, h:M homotopy equivalent to Sphere4, and p in M. It reconstructs R0, obtains the true boundary-separated Rsep, exposes Rsep as an output, and explicitly sets R=`refinedOriginalRealization Rsep`. It preserves the original stage frames/collars and smooth buffer transports.

At every index-two stage and valid clearance radius it produces true endpoint regularities, the actual field F, complete flow Phi and literal closed-tube-complement Homeomorph H, together with all four branch formulas and both forward/inverse original physical-end iff laws. Endpoint regularity, desired maps, tube-image equalities and gluing/agreement certificates are not inputs. The selected field and endpoint producers consume `Rsep.data` and `Rsep.inputs.family n`; the literal complement consumer uses their SAME single selected refinement `R.data`, `R.inputs.family n`. No opaque realization representation or second refinement is inferred.

## Actual validation and provenance

Pinned official Lean 4.35.0 reports commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release. Final successful receipts are `ClosedTubeImages-003`, `LiteralTubeComplementHomeomorph-001`, `OriginalSelectedLiteralComplement-001` and `Audit-001`, all exit0 with stable sources. All three final mathematical logs are EMPTY. Exact argv, cwd, UTC time, source/environment hashes, elapsed times and log hashes are in those receipts and bound by `READY_FOR_COMMIT.json`.

The all-owned audit checks 42 declarations, including every generated/internal declaration: 28+13+1 across the three mathematical modules. Every transitive axiom is in `{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe/partial declarations and implementedBy are rejected. Both headline declarations use exactly the standard three axioms.

Actual commands executed in this scope are

```text
python3 compile.py ClosedTubeImages
python3 compile.py LiteralTubeComplementHomeomorph
python3 compile.py OriginalSelectedLiteralComplement
python3 compile.py Audit
```

Earlier failed parser/arithmetic receipts are retained and do not support acceptance. Existing official object banks were inherited, with this scope's own objects prepended. No unchanged library was rebuilt. Frozen actual117 is root-recorded proof `8b67ea93c`, with final logs retained in `b7e5a32c04210771389c28df54bc03d3ee86a1f9`; its local source/manifest hashes are recorded by the new manifest. Existing original tube sources and their explicit inverse/map theorems are read-only dependencies.

Only this new exclusive scope was written. No prior frozen file, synced source, reference library, Git/index, global environment/state, other worker, UI/session or root normal-frame lane was modified.

## Remaining boundary

This closes the specific whole-level literal CLOSED-tube complement identification and actual complement homeomorphism. Canonical smoothness of the entire glued literal complement, extension over tube boundary products/full handle attachment, corner rounding, handle cancellation, Whitney/Casson/DET, a proper product and the original Poincare theorem remain outside this result. No such conclusion is claimed.
