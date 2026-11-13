# LEAD-CX-HNF-COORDS

Authority: Claude leads; this scope only; no dispatch, network, Git mutation or dependency rebuild.
Frozen consumer: HNFStatements.hnf_coordinatesTarget (read-only supplier scope).

## Construction selected after numerical diagnostics

The suggested forward formula omits the factor 1/sqrt(1+norm(z)^2).
For s=norm(x)/sqrt(1+norm(z)^2), use
x' = (q_a(s)/norm(x)) • x, extended smoothly at x=0.
Equivalently normalize x by sqrt(1+norm(z)^2), then apply q radially.
Choose beta=b/(41*(1+b)); beta>0, beta*40<b, beta*40<40.

Avoid an integral profile by constructing its inverse explicitly:
r_a(t)=t + C_a*expNegInvGlue(t-1), C_a=41/expNegInvGlue(a)>0.
r_a=id on t<=1; derivative >=1; globally increasing and onto.
Moreover r_a(1+a)=1+a+41>40. Its smooth inverse q_a thus fixes t<=1,
has positive derivative, preserves the threshold 1, and q_a(s)<1+a for s<=40.
Only this finite-radius bound is needed by the frozen target.
The radial inverse is explicit, with r_a in place of q_a and with the
normalization and beta scaling undone.

Numerical diagnostics: dev/num/HNFCCheck.py and HNFCCheck.json; these are not proofs.
Planned modules: HNFCProfile, HNFCMap, HNFCInverse, HNFCMain; each <=300 lines.
Every module is probed before official compilation; at most three official attempts.
A throwing HNFCAudit must inspect all owned declarations, including generated names.
No target theorem or completion is claimed until it has actually been compiled and audited.
