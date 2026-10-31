# SAME-G literal inverse normal disk control

Task: CX-SAME-G-INVERSE-NORMAL-DISK-CONTROL. Exclusive author scope:
`actual_same_g_inverse_normal_disk_control`. Previous completed packets and
historical checkpoints were left unchanged. Parent hosts all Git commits.

## Frozen exact target

`InverseNormalDiskTarget.lean` was officially compiled once by root and frozen
at `0ff54644e95ebb56129a3e08ceeec3acb44261bc`. The author neither changed nor
rebuilt this raw target. The inherited Lean environment bytes, explicit aliases,
8M heartbeats and per-invocation 240-second/8-GiB guards were retained.

The only new inputs are the SAME actual original `Dov : SameGMarkedOverlap`
and an arbitrary caller radius rho>0. No hfree identity is needed. The actual
operator is literally `circleNormalBlock Dov theta`, for the original unit
Circle parameter, and its inverse is literally its continuous-linear-map
`inverse`. No successful norm bound, inverse family, isotopy, or framing
trivialization is an input.

## Mathematical content

`actual_inverse_continuous` combines the existing actual
`circle_normal_continuous` and `circle_normal_invertible` with the already
proved native continuous-linear-map inverse-continuity supplier.
`actual_inverse_joint` then proves joint continuity in (theta,w), including
w=0, by ordinary continuous evaluation. This is the linear inverse, not the
radialized inverse from a disk-rounding homeomorphism.

The literal two-sided inverse identities are proved by the existing actual
invertibility equivalence and `ContinuousLinearMap.inverse_equiv`:

```
A(theta) (A(theta).inverse w) = w
A(theta).inverse (A(theta) w) = w.
```

Compactness of the original Circle and continuity of the actual inverse
operator family produce a compact image in the operator-norm space. Its
boundedness supplies an actual uniform M>0 such that
`norm(A(theta).inverse) <= M` for every theta. The output input radius is the
positive number rho/M. For every original theta and every w in the ENTIRE
closed input disk, the operator norm estimate gives

```
norm(A(theta).inverse w)
  <= norm(A(theta).inverse) * norm(w)
  <= M * norm(w)
  <= M * (rho/M)
  = rho.
```

Thus the complete closed input disks map into the caller's closed rho disk
uniformly. The actual operator and its anisotropy are retained at every point.

## Exact producer and real consumer

The final producer is
`Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds`
in `InverseNormalDiskMain.lean`, with exactly the frozen raw target type.
`InverseNormalDiskCore` contains six real suppliers: actual operator inverse
continuity, joint continuity, both inverse identities, the derived uniform
norm bound and the entire closed-disk control.

The designated next consumer is root's protected marked whole-cut. Taking
rho=B.sigma permits a true common smaller old whole-cut radius. The intended
full outer formula is

```
H_1 (G.H(theta,w)) = Gamma(theta,A(theta).inverse w).
```

The current packet supplies exactly its inverse-radius control and inverse
identities. The formula is inverse-linear and anisotropic. It is not
`Gamma(theta,w)`, not `radialRound(A.inverse)`, and not a zero-framing claim.
The whole-cut consumer itself is outside this exclusive scope.

## Evidence and limits

Final author status: COMPLETE. Target001 (root), Core001, Main001 and
Audit001 all exit zero with zero warnings. The owned gate reports
ALL31/private0/generated4/closure30830/std3, twelve actual suppliers and one
exact raw supplied. The source-bound verifier passed. Raw was never rebuilt.

`build/` contains official Lean 4.35 source-bound receipts.
`AuditInverseNormalDisk` checks every owned declaration, including generated
ones, against only propext/Classical.choice/Quot.sound and rejects unsafe,
partial, implementedBy and new axiom declarations. Its actual proof closure
must contain twelve named real suppliers and supply the exact frozen raw type.
`environment/verify_receipts.py` verifies source/snapshot/log/object/environment/
wrapper hashes, pins the exact effective imported source-bound providers and
checks the frozen raw Git blob. `VERIFICATION.json` records the final numbers.

The copied environment's legacy task-label metadata is not the new assignment;
the exact task and raw freeze are recorded here and in VERIFICATION.json.
Environment bytes were deliberately preserved so the unchanged root raw
receipt remains valid. No wholesale library rebuild or provider replacement
was performed.

This bounded inverse-control task and its final gate are complete; its
scoped progress is 0% to 100%. This percentage is not an estimate for the full
Poincare project. No transition-inverse identification was re-proved. This
packet does not prove specified framing zero, marked relative standard-block
recognition, embedded Whitney/DET, infinite Casson standardness/controlled
shrinking, actual handle cancellation or the original theorem. Independent
semantic review is separate from these author compilation and owned-gate
checks.
