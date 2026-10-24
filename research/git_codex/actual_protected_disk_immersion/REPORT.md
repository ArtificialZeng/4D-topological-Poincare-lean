# Protected closed-disk immersion with one controlled homotopy

Task: CX-RESUME-PROTECTED-DISK-IMMERSION. Owner: Codex proof engineer.
Worktree/branch: codex-3 / agent/codex-3.
Frozen target: 9c65bbd04. Contract: integration 3c3858bc3.

## Proved exact result

Import `ProtectedDiskMain`, namespace
`Poincare4D.ActualProtectedDiskImmersion`.

- `protectedDiskImmersionTarget_holds` proves the exact frozen target.
- `protectedDiskImmersion_raw` repeats its full literal type as a consumer.

The inputs are a continuous plane map delta into the native smooth 4-manifold
interior, an original disk K=closedBall(0,R), a smooth immersed neighborhood V
of its unique E-incidence point p, smoothness outside closedBall(0,2R), and E
closed with the exact original-disk preimage condition. No successful support,
replacement, homotopy, or avoidance witness is an input.

The output is ONE globally smooth map d, immersed on K, and ONE continuous
homotopy H from delta to d. Every H(t,-) fixes a protected closed ball about p
and has E-preimage exactly {p} on K. Endpoint germs agree off compact C in
ball(0,3R), and every H(t,-) agrees with delta outside that large open ball.
All values of d remain native interior points. The starting map need not be
smooth globally and H is not asserted to be a regular homotopy.

## Actual construction

From V open at p choose epsilon>0 with ball(p,epsilon) subset V, and set
r=epsilon/4. Then closedBall(p,2r) is contained in V. Set:

- S = closedBall(0,3R), K = closedBall(0,R).
- N = closedBall(0,2R) minus ball(p,2r).
- U = ball(0,3R) minus closedBall(p,r).
- B = K minus ball(p,r), O = complement E.

N is compact, U open, and K subset S, N subset U subset S. Delta is smooth
outside N by the given exterior smoothness or the protected V germ. K minus U
lies in the protected ball, where its derivative is injective. B is compact and
maps into O because p is its only possible E-hit and p does not belong to B.

The proof then actually calls
`ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopyTarget_holds`
with the one-element constraint family B -> O. On the protected ball H is fixed;
outside that ball every point of K lies in B and H avoids E. These two cases
prove the exact all-time incidence iff for the SAME H. Interior values outside S
follow from all-time exterior equality and the endpoint equation, so interior
is asserted on the entire plane, not only S.

## Validation and scope

Official Lean 4.35.0 final receipts: Target001, Core002, Main001, Audit001, each
exit 0 and zero warnings. Core001's failed attempt (one unavailable open-set
method name) is preserved; the final source uses open-set intersection.
The owned/private/generated audit covers 7 declarations (private 0, generated 3).
Every owned declaration uses only propext, Classical.choice, Quot.sound; none is
an axiom, unsafe, partial, or implemented_by. The producer dependency closure is
50,067 constants, with no unsafe declaration; 5 upstream implementation
annotations are recorded. Six actual supplier-use checks pass, including the
controlled completion and its smoothing, rank repair, and open-control engines.
No dependency or whole library was rebuilt. Target byte identity remains frozen.

This is an author-compiled consumer, not an independent mathematical review.
It does not yet instantiate the original tree/C3 disk. Root's literal disk
extension, Codex4's protected original germ, and Claude's actual closed torus
incidence are the intended providers. Exact attaching-boundary/collar
preservation is not asserted: the disk boundary can move in this homotopy.
Whitney disks, DET, Casson standardness, handle cancellation, and the original
Freedman conclusion remain separate obligations. Extra copies of E outside K
are not ruled out.
