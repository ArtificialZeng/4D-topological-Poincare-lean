# SAME original signed pair: next exact fixed-cap bridge

Status: **three new target propositions actually compiled, still unproved**. One genuinely useful exact whole-face model lemma and its signed/whole-source consumer are actually proved and compiler-checked here. This is not a complete actual-to-model equivalence or geometric cancellation.

## Literal existing data and first missing geometry

Claude-Q has completed `ActualSignedBeltDiskProof.{signedBeltDiskTarget_holds,actualSignedBeltDiskTarget_holds,signedBeltRawTarget_holds}` at `fc76dc6b77025e40012c8302d6dc23bf7aaec407`, report `5e4dd8317`. On the SAME original ξ/R/Γ, sign is measured by det(normalBlock Γ 0), and Kb carries the ENTIRE original B₀(e₃w) disk to ξ⁻¹(ell·signedParameter negative w). Eb extends Kb over the entire ORIGINAL index-two handle source; its attaching region is preserved only as a SET.

The new geometry is not another signed round-disk normalization. Neither the actual ξ cap nor the original R cap has yet been carried pointwise to the fixed MODEL caps. From immutable reference `ReferencePairModel` (`5d11ed861a4af4be724190b3c880aaf8773a8df7`) the actual caps are exactly:

- `cylinderCap w = cylBall(0,w)`, embedded in the unit 2-sphere;
- `coneCap N = coneBall(N,1−‖N‖)`, embedded in the unit 2-sphere.

The cone formula contains ‖N‖. Its parameterization is only asserted continuous/homeomorphic, never smooth at N=0. `φ2_apply` and `φ3_apply` apply to the complete reference handles. The reference model is `StandardPairModel` (`0611f9a70260e802abdea44343b5c30b846cd5cf`); no theorem there transfers the actual W pair to that model.

## Frozen targets and their nonvacuous original inputs

`source/OriginalReferenceCapsTarget.lean`:

1. `originalChartReferenceCapsTarget`: given the SAME actual ξ and R (R's domain remains an actual open subset D of the original sphere), positive ell/e₂ and full closed disks in their actual targets, internally produce global sphere homeomorphisms Kcap₂/Kcap₃ carrying ξ⁻¹(ell w) and (R⁻¹(e₂N)).val pointwise, in BOTH directions, to those fixed caps. Also produce whole handle-source homeomorphisms Ecap₂/Ecap₃ with all forward/inverse boundary formulas, original first/second coordinates, centers and setwise attaching-region preservation. No successful sphere extension, reference-pair equivalence, desired matching, or cancellation is an input.
2. `actualSignedReferenceCapsTarget`: full literal original native input telescope copied from the proved actualSignedBeltDiskTarget (same X/tubes/R/ξ/Γ/germLaws/correctionLaws/overlapLaws). Produce the genuine old signed-belt package and the new cap/whole-source maps, and derive the entire R target-disk containment internally. Original e₃ is unchanged. ell is an OUTPUT, so it may be chosen small using the actual coordinate germs while the full old e₃ disk is retained through Kb. No determinant positivity is added.

`source/OriginalReferenceRawTarget.lean`:

3. `ActualSignedReferencePairRaw.signedReferencePairRawTarget`: the literal original-W signedBeltRawTarget remains verbatim except for added cap/whole-source outputs INSIDE THE SAME negative/ell/Kb/Eb branch. It keeps all original C₂/C₃/H₂/L/Θ₂/Θ₃, cuts/radii/B₃, old Fh/Eh/Hc and both complete original handle equations. N5 is still the same explicit upstream implication. No model-equivalence, remote support, or cancellation premise is appended. No new ambient W map is claimed from the source homeomorphisms.

Targets were actually frozen in Target004 and RawTarget001 before any alleged cap producer exists. The three `_holds` constants do not exist. Their typechecking/gate is not their proof.

## Actual new proved leaf, not just a proposed equation

`ReferenceWholeFace.reference_whole_face` (actual module `ReferenceWholeFace`, namespace `Poincare4D.ActualSignedReferencePairNextSpec`) proves for EVERY closed unit N,w and EVERY original sphere y,m:

`φ2(N,incl y) = φ3(incl m,w) ↔ y=cylinderCap w ∧ m=coneCap N`.

The proof reads the real cylinder/cone inverse coordinates. The cone bound ‖normal‖+height≤1 together with the original cylinder s≥0 forces s=0; then the positive common normal factor cancels. Thus it covers the complete closed normal rims as well as centers. It does not merely compare sets or the central intersection.

`ReferenceCapConsumer.signed_whole_reference_incidence` is also actually proved. Given the new cap/whole-source outputs as explicitly INTERMEDIATE data, it reads BOTH entire handle maps and the measured reflection and derives the exact reference incidence:

`φ2(Ecap₂(N,incl y)) = φ3(Ecap₃(incl m,signedClosedParameter negative w))`

iff `y=ξ⁻¹(ell·signedParameter negative w)` and `m=(R⁻¹(e₂N)).val`.

This is the precise interface with the existing signed raw actual incidence, after N'=κ₂N and z=κ₃w. The old Θ₂ incidence is evaluated at Kb⁻¹(y), exactly as the existing producer states. Compose the old Eb with the new Ecap₂ explicitly; do not silently replace the original source marking. Reflection remains an explicit map of the full three-handle normal disk.

## Smallest genuine remaining proof DAG

A. **Actual chart-cap to fixed cap extension** (NEW, unproved): construct the actual sphere homeomorphisms rather than assume them. A viable constructive route uses initial radial contraction of the ENTIRE original chart disk (track stays in its original target), then an actual small-coordinate germ comparison at its center and an explicitly constructed compactly supported isotopy in finite sphere-coordinate charts. Choose the auxiliary/output ell small AFTER the required real compact-time bounds. A second explicit topological radial cap map gives the cone cap, including its nonsmooth apex parameter. The existing compact-isotopy theorem only extends an ALREADY constructed smooth local isotopy; it does not prove arbitrary chart-cap extension by itself. If the local germ-isotopy primitive is missing, that is the real first sublemma to implement, not a new success assumption.

B. **Original R target containment**: genuine germ/correction zero-fiber identity H⁻¹(N,0)=(N,0), and overlapLaws (or the same correction target bound) imply the full e₂ disk lies in R.target. Existing HandleReparam's adapter proves that zero-fiber identity locally inside its proof; port/extract that exact argument in the new author scope, no new favorable chart premise.

C. **Whole source extension**: reuse `ActualMarkedAttachingHandleReparam.exists_cone_extension` and the same product-swap construction already used in SignedBelt. Boundary inverse laws and setwise attaching-region preservation must be proved. This is not another sign-normalization task and not another ambient W isotopy.

D. **Original raw application**: call the already proved signedBeltRawTarget ONCE, insert A–C inside its same selected witnesses, preserve all original Θ laws/N5 and apply the actually proved whole-face consumer.

E. **Still separate and NOT discharged by this target**: lower-boundary/vertical-side compatibility of the actual regular region with the fixed reference slab, both original attaching maps and other-cell data, extension of the source reparametrizations over that base, remote-cell protection, the actual N5 Whitney/DET singleton producer, and the marked relative adjunction. Only after those true commuting squares are proved can the MODEL cp3Target product be transferred to W. A global source sphere map generally moves attaching data and cannot be treated as pointwise-fixed attaching support.

## Evidence and reading boundary

Official435 target/core/consumer receipts, all source snapshots/failures, exact source/object pins, and an all-owned std3/safety gate are retained. No supplier rebuild, foreign edit, new model/session, Git/index operation or published theorem claim occurred while preparing this packet. Early target attempts had only a namespace-open mistake and two proof-tactic simplifications; the successful target bytes are frozen. An early helper coercion error is retained and is not accepted. The final gate passed ALL32 over four mathematical modules plus a zero-declaration audit module: 17 internal/generated, 0 private, 0 accepted warnings. Nine actual build attempts preserve five successes and four failed elaborations. This gate checks the true reference-face proofs and the safety of target definitions; it explicitly confirms the three new raw cap-transfer producers remain absent. See VERIFICATION.json.
