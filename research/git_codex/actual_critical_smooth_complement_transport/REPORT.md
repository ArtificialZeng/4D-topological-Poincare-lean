# Canonical smooth original critical level-complement transport

Status: AUTHOR_COMPILED_ALL_OWNED_AUDITED. Candidate ready for root's actual selected-window consumer and host commit. Independent milestone semantic acceptance remains separate.

## Exact API

Namespace `Poincare4D.ActualCriticalSmoothComplementTransport`.

`levelComplementOpen Dq hρ hρr d : Opens (FullLevel U g d)` is precisely the open subset of the original FULL physical level g=d whose points lie outside the SAME closed chart ball of radius rb=`barrierRadius Dq rho`. The proof of openness uses the actual ball's closedness and the original level inclusion. Its charted structure is the inherited Opens structure.

`canonicalComplementDiffeomorph hρ hρr Phi D0 loI loB loT upI upB upT` is a genuine C∞ `Diffeomorph` from this open complement at ell=c-h to the corresponding open complement at upper=c+h/2, with h=handleHeight Dq. Its two full-level atlases are EXACTLY

    actualFullLevelSmoothChartedSpace U g D0.smooth ell loI loB loT
    actualFullLevelSmoothChartedSpace U g D0.smooth upper upI upB upT.

No alternative atlas is supplied, and no desired smooth equivalence is an input. `canonicalOpenComplement_isManifold` proves the ordinary inherited Opens manifold structure from the actual canonical full-level manifold theorem.

The six explicit endpoint regularity inputs are, independently at ell and upper:
- native noncriticality at every interior point of the literal FULL level;
- noncriticality of the literal original bottom restriction at every point at that level;
- noncriticality of the literal original top restriction at every point at that level.

They are genuine scalar/native regularity hypotheses, with no chart/transport certificate embedded in them. There is NO assumption that a regular band extends through the critical point or through the intermediate values. A later original selected RegularSphereChart consumer must discharge these true endpoint-only conditions.

## Construction and exact formulas

The existing actual original complement Homeomorph at positive/negative time T=upper-ell is reused unchanged from inverse proof `5c25a7650665dcf9d8843dd4e5e979a74ca405d4` (28-owned inverse milestone). `ambientComplementHomeomorph` merely reassociates the two literal subtype conditions between its original ambient-level-complement type and the open subset of FullLevel. It changes no point, excluded ball, level or topology.

`canonicalComplementHomeomorph` transports that existing actual map to the canonical open-level types. The forward and inverse smoothness proofs do not reverse a smooth-inclusion claim. They apply the genuine `actualFullLevel_contMDiff_iff` factor criterion at the corresponding canonical target full level, then the ordinary smooth-factor criterion for the target Opens subtype. The ambient composites are the original smooth native complete flow Phi at +T and -T, composed with the actual canonical level inclusion and source Opens inclusion. Thus both directions are truly smooth in the inherited original atlases.

The diffeomorphism uses the existing equivalence, with these two proved smoothness fields. Its original inverse laws are not reproved by a new desired inverse assumption.

Exact evaluation lemmas:

    canonicalComplementDiffeomorph_apply_val
      (E x).val.val = Phi.flow x.val.val (upper-ell)

    canonicalComplementDiffeomorph_symm_apply_val
      (E.symm y).val.val = Phi.flow y.val.val (-(upper-ell)).

`canonicalComplementDiffeomorph_ends` and `_symm_ends` preserve BOTH literal original physical-end SETS by iff, using Phi's actual end-set laws. They do not assert pointwise end fixation.

## Retained original inputs

Original smooth Hausdorff P, original capped W, original function g and OriginalMorseData D0, SAME original Dq, 0<rho<handleRadius Dq, and the actual constructed radial/exterior F and its true complete flow Phi are retained. F/Phi are outputs of the preceding actual suppliers. Neither a desired diffeomorphism, alternate atlas, smooth-factor certificate nor whole-cross-critical regular-band certificate is retained as a new input.

Selected critical-window/native/end conditions sufficient to PRODUCE F/Phi and the endpoint regularity facts are root's separate supplier lane. This module does not silently replace them with an unconditional global attachment statement.

## Actual validation and provenance

Source `CanonicalOpenComplements.lean` SHA256 a20c00eb4b60355bb0f5ee6584448fb06b42e2d4190756513529e79271db5c6f.
Source `CanonicalComplementDiffeomorph.lean` SHA256 a2f6cba268d4ff4a7553ebe8b9e5ce98fd174074141a2dd81074dacf898dddb9.

Official Lean4.35.0: CanonicalOpenComplements-002 and CanonicalComplementDiffeomorph-002 exit0 with EMPTY logs. Audit-001 exit0 examines all35 declarations owned by the two modules (22+13), including generated/internal declarations. It rejects owned axioms, unsafe/partial declarations, implementedBy escape and any transitive axiom outside propext/Classical.choice/Quot.sound. The headline Diffeomorph depends precisely on the standard three axioms.

The environment copies the existing inverse scope's environment and prepends a fresh exclusive objects bank; inherited path/hash are recorded. Existing actual regular full-level atlas, manifold, ambient factor and native-flow libraries were imported unchanged. The previously proved regular-band smooth transport was inspected for its canonical factor pattern but is NOT applied across the critical window. No unchanged reference library was rebuilt. Exact commands, stable source hashes, timestamps, cwd/log paths and log hashes appear in build receipts and READY_FOR_COMMIT.json.

## Scope boundaries

These are OPEN complements of the closed rb ball, so the rb sphere itself is not part of either source/target. The separate boundary-track seam theorem and later open-overlap compatibility remain distinct gluing inputs. A boundary equality alone does not prove smooth agreement on an open overlap.

This does not establish full critical attachment, a global local-gluing theorem, Whitney circles/disks/moves, framing, cancellation, DET, a proper product or original Poincare. No conclusion about the unsolved smooth four-dimensional Poincare problem is made.

Only this new exclusive scope was written. No Git/index, prior-source, external-author worktree, UI/session or account operations were performed.
