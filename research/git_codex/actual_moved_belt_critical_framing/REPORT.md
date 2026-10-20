# Actual SAME moved-belt critical framing

Status: AUTHOR_COMPILED_ALL_OWNED_STANDARD3. Three new mathematical modules actually compiled with official Lean4.35, then the all-owned Audit passed on their unchanged final source. The audit covers **26 declarations** including generated/private declarations: 12 + 13 + 1. Independent semantic review and scope commit belong to root. The original Poincare theorem remains incomplete.

## Actual producer and exact result

Namespace: `Poincare4D.ActualMovedBeltCriticalFraming`.

`exists_actual_moved_belt_critical_framing` keeps the actual original-data telescope of the earlier whole-belt crossing: original `D₀`, original index-two `D₂` and its source belt energy, actual original `J,q,hkq`, the true incoming height in the SAME prior regular band, its actual `B`, true singleton critical-slab hypothesis `hOnly`, whole-window physical-end noncriticality `hB,hT`, and positive movement tolerance. It has NO final input for `a′`, rho, desired clearance, field, flow, endpoint regularity, complement map, or target frame.

It internally calls `exists_actual_next_belt_barrier D₂ h₂ Dq hQ B hε` to choose the SAME actual `a′` and an independent positive rho below the original q radius. It uses the actual whole moved-belt avoidance of the SAME closed chart-ball barrier. It then invokes `exists_joint_protected_critical_flow` to produce the actual smooth field and complete flow.

It fixes the literal endpoints

```text
Dq = indexTwoChart (J.interior.D q) hkq
ell = g(q)-handleHeight Dq
upper = g(q)+handleHeight Dq/2
T = upper-ell
```

The known `handleHeight=(handleRadius)^2` identifies this upper with the original outgoing belt energy; no shifted energy, chart, or replaced function is used.

All three upper endpoint regularity predicates are OUTPUTS. Native upper regularity follows from the true singleton premise: a critical point at upper belongs to the actual closed critical slab, hence equals q, contradicting positive handle height. Bottom/top regularity follows from the original physical-window hypotheses and the proved original restriction identities. The lower endpoint uses exactly the actual prior-band predicates.

## The fixed outgoing sphere and true normal quotient frame

The proposition `CanonicalMovedBeltFraming` exposes the exact mathematical object. It fixes the lower canonical full-level atlas to `bandLevelChartedSpace R hg ell hQ`, the upper to `actualFullLevelSmoothChartedSpace U g D₀.smooth upper upI upB upT`, and sets

```lean
let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
  (bandInteriorRegular R ell hQ)
  (bandBottomRegular R ell hQ)
  (bandTopRegular R ell hQ) upI upB upT
```

These are the actual open complements `levelComplementOpen Dq hρ hρr ell` and `... upper`, inherited from their actual whole levels. The source atlas is definitionally the canonical endpoint atlas used by E: smoothness proofs `hg`/`D₀.smooth` and proofs of each actual regularity predicate agree by proof irrelevance. There is no alternate/pullback atlas or arbitrary carrier identification.

The result contains actual source membership

```lean
hsource : ∀u, movedBeltAtNext D₂ h₂ Dq hQ B a′ u ∈
  levelComplementOpen Dq hρ hρr ell
```

and defines, not merely existentially replaces, the outgoing sphere

```lean
let e : CellBoundary 3 → FullLevel U g upper :=
  fun u => (E ⟨movedBeltAtNext D₂ h₂ Dq hQ B a′ u, hsource u⟩).val
```

It proves all of:

```lean
ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e
IsClosedEmbedding e
Nonempty (ContinuousNormalFrame e)
∀u, (e u).val =
  Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a′ u).val T
```

The `ContinuousNormalFrame` is the existing real structure in the WHOLE upper full level: injectivity of the actual sphere derivative; two continuous tangent-bundle sections; a basis of the literal quotient of the actual target tangent space by the actual sphere derivative range; and equality of each basis class to the actual representative vector. It is not a basis in a substitute carrier or an assumed disk framing.

`CanonicalMovedBeltFraming` is a named proposition to keep these dependent canonical-atlas/source-membership fields readable. Unfolding it gives precisely the displayed E, sphere, smoothness, closed embedding, real frame, and actual Phi law. The main and original theorems PRODUCE this proposition and its actual existential witnesses; it is never a final input.

## Actual source frame, smoothness and injectivity

`movedBeltAtNext_smooth`, `movedBeltAtNext_closedEmbedding`, and `movedBeltAtNext_frame` all concern the SAME existing `ActualCommonLevelNext.movedBeltAtNext`. No parallel-slice replacement is made to obtain a frame.

The source sphere is the original `bandBeltSphere D₂ h₂ B ell hQ`, followed by the SAME actual `actualBandAmbientBeltDiffeomorph D₂ h₂ B ell hQ a′ 1`. The genuine source frame is constructed exactly by

```lean
transportContinuousNormalFrame
  (actualBandAmbientBeltDiffeomorph D₂ h₂ B ell hQ a′ 1)
  (bandBeltSphere D₂ h₂ B ell hQ)
  (bandBeltSphere_smooth D₂ h₂ B ell hQ)
  (bandBeltFrame D₂ h₂ B ell hQ)
```

Actual source smoothness follows composition of those same smooth maps. Actual source closed embedding is the composition of `bandBeltSphere_closedEmbedding` and the SAME ambient diffeomorphism's real closed embedding.

`framed_sphere_image_between_opens` smooth-factors the source sphere through its true open domain, derives target injectivity from source injectivity plus actual E injectivity and actual subtype inclusion, and uses compact S2 plus target T2 for the WHOLE-target closed embedding. It invokes root's compiled `transportFrameBetweenOpens` on the actual source frame, not a caller-supplied desired target frame. The source and target basepoints needed by that open-inclusion API are actual values at a constructed point of S2 and its E image. Root's transport uses actual partial inverse/inclusion derivatives and genuine tangent-bundle continuity; no unjustified model-carrier cast was added here.

`canonicalMovedBeltFraming_of_avoidance` is the intermediate local consumer. It accepts actual canonical endpoint data and actual avoidance only to transport the source frame. The main producer supplies all those data internally, so this intermediate's true hypotheses do not reappear as hidden main premises.

## Strong original M/h/p consumer

`exists_original_moved_belt_critical_framing` takes only original `M`, its topological T2 Euclidean4 charted structure, `h : M ≃ₕ Sphere4`, and `p:M` as initial mathematical inputs. It invokes the already-compiled `exists_original_selected_critical_complement_diffeomorph` ONCE and exposes its SAME named boundary-separated `Rsep`, critical-value injectivity and physical critical-value separation. It explicitly sets `Rgood := refinedOriginalRealization Rsep`, retaining its actual stage frames/collars and smooth buffer transports.

For EVERY selected index-two q in that actual Rgood, every valid original D₂/prior-band configuration ending at its literal incoming ell, and every positive tolerance, it internally chooses `a′` and rho via actual whole-belt clearance. For that SAME q/rho it consumes the retained original per-stage canonical producer for actual upper RegularAt, F and Phi, then constructs the fixed canonical outgoing sphere and genuine frame as above.

The strong original theorem does not take hOnly, physical windows, endpoint regularity, field, flow, clearance, map or target frame as extra input. Those suppliers already belong to the explicit selected realization. It does not re-refine Rgood, identify an opaque realization with a convenient one, or transfer an old chart to another function. The original canonical E returned by the prerequisite is not used as an arbitrary desired-map premise: the new image proposition fixes `canonicalComplementDiffeomorph` itself from the actual supplied F/Phi/up and the exact prior-band lower atlas.

The retained prior-band/D₂ configuration is universally quantified AFTER the realization is produced. This theorem does not fabricate such a regular band if the original configuration has none, prove an ordering/adjacency statement for arbitrary critical handles, or assert a band through q. Only the prior transport to ell is used; crossing q uses the genuine protected critical flow/complement diffeomorphism.

## Validation and source binding

No unchanged reference object/source was rebuilt. Only these own modules and own Audit compiled:

| Module | Final receipt | Exit | Source stable | Source SHA256 |
| --- | --- | --- | --- | --- |
| `MovedBeltSourceFrame` | `build/MovedBeltSourceFrame-001.json` | 0 | true | `1eff93f07e3e93581eadd90e9ad3ea1002a9652ca481ff1c4c72c4d5195588e2` |
| `ActualMovedBeltCriticalFraming` | `build/ActualMovedBeltCriticalFraming-002.json` | 0 | true | `f42040a26918c845a3201cdda47ce32c91a57de4c3c761852814e48dc9b0909d` |
| `OriginalMovedBeltCriticalFraming` | `build/OriginalMovedBeltCriticalFraming-001.json` | 0 | true | `a2562aa314f026a94533ab296fcf79e50e22a5e155b95634efdcae059d7894ec` |
| `Audit` | `build/Audit-001.json` | 0 | true | see source manifest |

The main module's successful log has one unused-section-variable warning on the upper-native-regularity helper. It has no proof hole or failed check; no zero-warning claim is made. Earlier failed elaboration receipts are retained as development evidence, not counted as success.

Audit enumerates owning module IDs, including generated/private and imported-namespace generated declarations, rejects owned axioms/unsafe/partial/implementedBy, and checks every transitive axiom against standard3. It reports 12+13+1=26. Exact headline signatures and closures are printed in its log.

Root open-frame transport commit: `89b14aa095df4d5b3c1f277132b69959faee7148`. Original selected canonical producer: `e2225da72c370f4e23dc57af8d4fa1f51a583d47`. Canonical smooth complements: `eef31876c8204c39204d396caccd78f85bd39253`. Original actual inverse: `5c25a7650665dcf9d8843dd4e5e979a74ca405d4`. SAME original local complement: `90dd70f66a796989c05ac6e8ce291b9befe79d04`. The exact inherited environment and current direct dependency source hashes are bound in verification/READY; existing object-bank priority is retained with only this own bank prefixed.

The original minimal compile receipts record exact argv, source-before/source-after hashes, source stability, elapsed duration, exit code and log. Freeze metadata additionally binds their actual receipt/log/object hashes, actual absolute cwd and current environment hash. The minimal receipts did not record a wall-clock process completion time; metadata labels their filesystem-observed receipt-write UTC timestamp honestly and separately from the observed freeze time, without inventing a process timestamp.

## Exact remaining mathematical boundary

This closes the actual moved-belt normal quotient frame supplier across one original critical complement crossing, in a true inherited canonical upper full level. It does not construct a full thick tubular neighborhood of the crossed sphere, prove whole-handle attaching compatibility, supply a global sequence of all critical crossings/handle ordering, or identify the separate open-union gluing with literal closed-tube-image complements.

It does not extend this sphere's normal data over a Whitney disk, produce a framed Whitney disk, Whitney move, Casson/DET, cancellation, a proper product, or the original Poincare conclusion. The original theorem remains incomplete.
