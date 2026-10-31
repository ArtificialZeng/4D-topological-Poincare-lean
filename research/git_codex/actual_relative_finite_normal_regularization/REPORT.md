# Actual relative finite normal-field regularization — author compiled

Task CX-RELATIVE-FINITE-NORMAL-REGULARIZATION-20261101. The exact primitive raw, frozen at `cfd3753a6222e506506b92b1eb053a20f88ed1dd`, is proved without changing it.

Import `RelativeNormalMain`. Producer:

`Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget_holds`

The real output is a small complex parameter v for the **literal** perturbation

`fieldPerturbation h0 beta v z = h0 z - beta z • v`.

Inputs remain primitive: real-smooth h0 and beta, global 0≤beta≤1, compact K, actual nonvanishing of h0 wherever beta=0 in K, and epsilon>0. No regularity, finite-zero, derivative-success, orientation, Euler or framing result is supplied as input.

## What is proved

- A real parameter v with norm(v)<epsilon.
- Actual h_v is real-smooth on the entire complex plane.
- Every beta-zero point, including outside K, retains h_v=h0 pointwise.
- At every z, dist(h_v(z),h0(z))≤norm(v)<epsilon.
- Every actual zero of h_v in K has nonzero determinant of its actual real derivative.
- The actual zero set `{z | z∈K ∧ h0(z)-beta(z)•v=0}` is finite.
- Empty K and empty zero sets need no separate nonempty assumption.

## Actual proof

`RelativeNormalSard` defines O={beta≠0} and F=beta⁻¹•h0. It proves F smooth **on O**, not globally across zeros of beta. The existing official `DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph`, applied with the identity complex partial diffeomorphism, supplies an actual small regular value v on O.

At an actual K zero of h_v, primitive beta-zero nonvanishing forces beta(z)≠0, and F(z)=v. The actual local identity h_v=beta•(F-v) is differentiated. Since F(z)-v=0, the derivative-of-beta term vanishes, giving

`D h_v(z) = beta(z) • D F(z)`.

Sard supplies surjectivity of actual DF at the actual preimage. Nonzero scalar multiplication preserves it. Same-dimension real linear algebra promotes the actual derivative to an equivalence; its determinant is therefore nonzero. The map is not replaced by an unrelated chosen linear isomorphism.

`RelativeNormalFinite` proves the fiber is compact, as a closed fiber in compact K. At every zero, the actual derivative equivalence feeds the genuine smooth inverse function theorem. The resulting open source contains the actual zero and has actual map=h_v; its injectivity isolates that zero from every other point of the entire compact fiber. The fiber is thus discrete and compact, hence finite. Finiteness is not inferred from pointwise nonzero determinants alone while omitting compactness, nor assumed as an input.

Uniform distance is the actual norm of `-beta(z)•v` with 0≤beta≤1. Protection follows by literal beta=0 substitution.

## Actual verification

Six final modules all author-compiled with official Lean4.35, zero final warnings:

- RelativeNormalTarget-001
- RelativeNormalSard-004
- RelativeNormalFinite-001
- RelativeNormalMain-001
- RelativeNormalConsumer-001
- AuditRelativeNormal-001

Audit: **ALL21/private0/generated2/closure48078/std3/19 actual suppliers/1 exact raw**, including the literal expanded primitive consumer. Every owned declaration, including generated/private classes, is checked for only propext/Classical.choice/Quot.sound, no new axiom, unsafe, partial or implementedBy; actual producer/consumer dependency closure is traversed, with all required actual suppliers present. There are zero private declarations. This is a scoped gate, not independent mathematical review or a new whole-library audit.

`environment/verify_receipts.py` actually passed. It binds current source, source-after, successful snapshots, logs, objects, archived environment and wrapper, checks exact frozen raw bytes, final no-warning status and first module resolution. The official DG open-domain Sard supplier has an existing successful source/snapshot/log/object receipt from the current shared provider, now explicitly pinned; no library was rebuilt. Two official prebuilt Mathlib providers are source/object pinned without claiming fresh build receipts for them. Own environment adds only the new own object prefix to the verified current Gamma environment; existing aliases/providers are retained.

Every failure is preserved: RegularizationAPI-001 is an exploratory unknown-name check (no mathematical declarations), and Sard001–003 are ordinary namespace/local proof-variable and pointwise Pi-smul elaboration repairs. The final Sard004 uses an explicit function-extensional equality before rewriting the derivative, without changing the raw. Failed compiler recovery sorryAx output is failure evidence only, never accepted. No guard was hit. No repeated unchanged killed invocation or guard removal occurred. Finite safeguards remain 240 seconds / 8 GiB / 8 million heartbeats.

## Exact remaining boundary

This closes the genuine relative Sard/finite-regular-zero leaf. It does **not** construct the original protected whole-disk h0 and beta from the actual prescribed boundary/feet; caller gluing and mask-zero nonvanishing remain explicit primitive inputs. It does not prove original h existence, Euler/linking zero, prescribed Whitney identity, zero framing, embedded Whitney/DET, Casson or the full Poincare theorem. No zero certificate or favorable frame was selected.

Root handles host/source integration. No commit, spawn, foreign-scope edit, provider/account/security change or new paid API occurred. All previous diagnostic/checkpoint/review scopes are unchanged. Writer is finished and releases this proof scope after this handoff.
