# Exact parameter derivative of the original actual joint rounding

Author: Codex subagent `/root/progress_deepseek` (not external DeepSeek).

This package proves exact parameter formulas for the **existing** `ActualThreeStratumJointPatch.correction`, `jointFunction A`, and `ActualJointGlobalRegularFamily.normalizedFamily A`. It does not replace any of these functions or alter existing source files.

## Reuse check and mathematical source

The bounded pre-implementation search found the exact existing `ActualInteriorMorseCorrection.interiorCorrection_eq` in DS074. That theorem already expresses the original interior correction as `(1-s)` times the original rounded-function defect, and is consumed directly.

The existing `EndLocalRounding.endFamily` definition is literally affine between its two original endpoint expressions. There was no existing actual bottom/top zero-extension scaling theorem or actual finite joint-patch parameter derivative in the searched consumer/source modules. The new proof first establishes affinity of that literal model, then transports it through the unchanged physical bottom and top coordinates. The top's cap-base subtype test and both correction core-membership tests depend only on the spatial point, so their original zero branches are handled explicitly. Existing `bottomCorrection_one` and `topCorrection_one` then give scaling without redoing the closed-handle geometry.

These are polynomial identities and ordinary one-variable differentiation of the published actual parameter families. The proof uses their saved Lean definitions, not a separate abstract affine-family premise.

## Proved declarations

`EndCorrectionAffine.lean` proves:

- `endFamily_affine` for all n/k and every real s;
- `bottomEndFamily_affine`, `topEndFamily_affine` on the actual physical original end families;
- `bottomCorrection_affine`, `topCorrection_affine` for the literal original zero extensions;
- `bottomCorrection_scale`, `topCorrection_scale`, using existing parameter-one vanishing.

`JointParameterAffine.lean` proves:

- `correction_scale A i x s`: `correction A i (x,s) = (1-s)*correction A i (x,0)` for every original index i. Its proof separately handles the actual interior/bottom/top constructors.
- `jointFunction_affine_baseline A x s`: `jointFunction A (x,s) = (1-s)*jointFunction A (x,0)+s*g x`. It factors the literal finite sum over `Index F c`, retaining the original indexing instance.
- `normalizedFamily_affine A x s`: `H(x,s) = (1-s)*H(x,0)+s*H(x,1)` for the original H.
- `normalizedFamily_affine_slope A x s`: `H(x,s) = H(x,0)+s*(g x-jointFunction A (x,0)-A.b/2)`.
- `normalizedFamily_hasDerivAt_parameter A x s`: the actual `HasDerivAt (fun t ↦ H(x,t)) (g x-jointFunction A (x,0)-A.b/2) s`.
- `normalizedFamily_off_allKernels A x hx s`: outside the **original** finite kernel union, `H(x,s)=g x-c+(A.b/4)*(1-2*s)`.
- `normalizedFamily_parameter_slope_off_allKernels`: the same original derivative coefficient is exactly `-A.b/2` off that union.

Every assertion is valid for **all real s**. No s∈[0,1], extra geometric certificate, manifold smoothing, T2, native smoothness of g, disjointness, flow, or hypothetical field input is needed for the new algebraic/fixed-x derivative assertions. The pre-existing actual F/A structures and charted-space data remain unchanged.

## Actual consumers and limits

The exact affine/slope and off-original-kernels baseline formulas are for the actual joint suspension's temporal coefficient and the subsequent relative/deep fixed-set transport argument. The independent `native_joint_suspension` package constructs the generic actual native suspension and its temporal derivative from joint H smoothness; this package neither repeats that construction nor assumes it.

No full-W flow, endpoint sublevel homeomorphism, whole-upper attachment, handle cancellation, h-cobordism product, Whitney disk, DET, smoothing or original Poincaré conclusion is asserted here.

## Validation

Both final saved mathematical sources are compiled with official Lean 4.35.0, exit 0 and zero warnings. The one-variable derivative's local transparency option resolves Lean 4.35's definitional equality of existing real module instances; it adds no axiom or mathematical premise. Failed compiler attempts, including an avoided recursive simp rule and this exact typeclass mismatch, remain in build/.

`Audit.lean` checks every declaration owned by the two mathematical modules, including private/generated declarations; rejects unsafe, partial, implementedBy and owned axioms; and permits only propext, Classical.choice, Quot.sound transitively. It also prints the precise actual correction/affinity/derivative types and explicit principal `#print axioms` results. Final hashes, declaration count and successful receipts are recorded in verification.json. Existing mathematical sources, peer scopes, architecture and completion percentages were not edited.
