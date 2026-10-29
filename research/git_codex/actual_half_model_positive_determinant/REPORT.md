# Actual positive determinant of the half-model coordinate change

Namespace `Poincare4D.ActualHalfModelPositiveDeterminant`; import
`HalfModelPositiveMain`. Exact producer
`halfModelCoordinatePositiveTarget_holds : ActualLocalFamilyNativeOrientation.halfModelCoordinatePositiveTarget`.
Root raw360752c3dc209f766b9ded50829755a67b4d23c1 was frozen BEFORE these bodies;
its entire source remains unchanged and is bound by Git/source hashes.

## Exact typed point and actual four-dimensional maps

Inputs are arbitrary tau:Ambient→Ambient, y:E4, y0>0,
DifferentiableAt tau at the ACTUAL ambientEquiv.symm(logMap y), and positivity
of tau's actual fderiv determinant at that SAME point. Output is positivity of
fderiv at y of the literal expMap(ambientEquiv(tau(ambientEquiv.symm(logMap z)))).
No global smoothness of tau, open source, coherent orientation, physical seam
or framing-success premise is added.

axisScale c is the actual continuous linear conjugate, via existing
euclideanProduct:E4 equivL real×E3, of prodMap(c•idReal,idE3). LinearMap.det_conj
and det_prodMap prove determinant EXACTLY c. This is the genuine 4D derivative
operator, not a 2D seam determinant or an independent synthetic Jacobian.

Actual HasFDerivAt expMap is axisScale(exp(x0)); actual HasFDerivAt logMap at
y0>0 is axisScale((y0)^-1). Proofs use the real scalar derivatives and unchanged
remaining coordinates, then compose through the SAME existing euclideanProduct.
Their determinants are positive from exp_pos and inv_pos respectively.

ambientConjugate D is ambientEquiv composed D composed ambientEquiv.symm.
Its determinant is EXACTLY det D by det_conj, without assuming ambientEquiv has
positive determinant. The physical conjugate derivative is proved at the exact
typed point by HasFDerivAt.comp. The actual exp/physical/log chain derivative
is then composed; det_comp and positivity of its three factors give the EXACT
frozen target. The two ambient-equivalence signs cancel by conjugation.

## Official verification and boundary

Final clean receipts: HalfAxisScaleCore-002, HalfExpLogJacobianCore-001,
HalfModelPositiveMain-002, AuditHalfModelPositive-001; all exit0/zero warnings.
Audit:16 owned /0 private /4 generated;35,053 actual closure constants;std3;
24 actual required suppliers;1 literal root raw. Every owned/generated
statement is checked; no owned axiom/unsafe/partial/implementedBy and no missing
or unsafe constant in the full actual producer closure. Failed first axis
namespace and main composed-function rewrite attempts remain preserved.

The validated435 root environment is captured unchanged, with only this scope's
unique objects prefix. Root paths/aliases/precedence are preserved. Parent may
append its proof supplier while active; the captured parent snapshot remains
fixed and its observed current-match state is disclosed. Official source-bound
snapshots/log/object/config/archive/wrapper receipts and live8GiB/240s/8M watchdog.

VERIFICATION.json rehashes four own receipts, exact frozen root source, two
actual existing source/receipt/object/log bindings (root raw and BlockAtlas),
and five explicit canonical model/Mathlib source-object bindings. First provider
objects are byte-identical symlinks/copies of the canonical installed435 build;
no provider replacement or namespace alias is introduced. Run environment/verify.py.

Independent semantic review remains pending. This is ONLY the conditional
analytic supplier. Root owns LocalFamily/native tangent orientation; another
author owns physical incoming child/junction seam signs. No full original
orientation, boundary framing, global theorem or route completion is asserted.
Only this exclusive new scope was edited/committed.
