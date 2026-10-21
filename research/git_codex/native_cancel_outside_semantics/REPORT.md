# Independent semantic review: same actual S outside both model balls

Verdict: **PASS — SAME ACTUAL CANONICAL S NONZERO OUTSIDE BOTH BALLS ON THE ORIGINAL CLOSED STRIP**. No concrete semantic defect was found. The new proof establishes exactly the fixed `NativeCancelOutsideTargets.nativeCancelOutsideTarget`.

This accepts the complementary outside-balls nonzero result for the same actual canonical field. It does not claim that a combination theorem for the entire field has been proved in this candidate, and does not establish escape, a product, cancellation, Whitney/DET or the original Freedman four-dimensional topological Poincare theorem. Those remain **OPEN / NOT_COMPLETE** for this review. Human expert review: **NOT_REVIEWED**.

## Exact bounded scope

The reviewer did not author this candidate. I read the entire new `native_cancel_outside_nonzero/source/NativeCancelOutside.lean` (384 lines), its fixed target, `build/RECEIPT-NCO.md`, the actual gate source and log, and selected successful receipt JSON. I compared the actual reference proof `CancelField.lean:1961–2003`. The prior [p-ball semantic review](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_pball_nonzero_semantics/REPORT.md) and [canonical field infrastructure review](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_field_semantics/REPORT.md) are reused; the established p-ball CP1 supplier was not re-proved or re-audited.

Parent-supplied provenance is proof commit `d0a517047` and handoff `b7ff4fec8`. No Git-to-blob verification is claimed. No Lean process, old-bank rebuild, whole-tree mathematical review, library/object hash census, Git/state operation or UI operation was performed. Only this review's REPORT and RESULT files were written.

The target is byte-identical to the fixed root file `codex/research/git_codex/native_cancel_outside_spec/source/NativeCancelOutsideTarget.lean`. Its actual hypothesis is `g x ∈ Icc a b`, the **original closed D-height strip**, together with exclusion from the two original chart images of `norm^2<3*epsilon`. C is the previously produced canonical full-constants record. Its k is the `let`-defined literal `canonicalFieldParameters` on that same C, D, F and original quantitative hypotheses, not a caller-chosen successful field. There is no orbit, capture, coefficient, support or desired nonzero certificate in the target.

## Original support and same actual S

The proof (269–288) actually calls DS185's quantitative support supplier and the existing actual chart-push producer with the same k parameters. The DS185 target/proof's relevant fields say that each actual p/q support coordinate has squared norm **strictly below 3*epsilon**. The q field has one extra preliminary radius bound, and the new proof correctly selects its second conjunct for the strict ball inclusion.

Therefore exclusion from both original balls gives exclusion from the original push-carrier union. The actual push theorem's outside-union result yields `k.baseField x = D.V x`. Consequently the **same** assembled field is `D.V x + k.middle.localizedMiddle x` at x. No new field is defined, and no assumption that the pushes vanish is inserted.

The original critical points p and q belong to their respective balls as the chart images of zero; positive epsilon verifies that zero's squared norm is below 3*epsilon. Thus the two ball exclusions internally prove `x ∉ {p,q}` (289–297).

## Oriented-tube coefficient argument

In the actual middle oriented tube (299–339), regular-band avoidance of the actual closed small balls, together with original `hxab`, permits `D.unit`: `dfV(g,D.V)=-1`. The actual transverse supplier gives `dfV(g,Z)=0` on that same tube and original c2/nu/regular domain.

The proof applies the actual height differential `dfL` **pointwise** to a hypothetical S=0. Its linearity at x legitimately pulls out the scalar coefficients; it is not differentiating a coefficient-dependent field and omitting coefficient derivatives. The equation is `-1 + 2*beta*psi = 0`, so `beta*psi=1/2`.

Both beta and psi are therefore nonzero. The already-proved nested-cut and nested-plateau facts give betaPrime=psiPrime=1. Positive lambda is derived by `C.middleParameters_lam_pos` from the same canonical data. Substituting into the actual vector equation cancels V with -V and forces actual Z=0. The actual transverse zero-set theorem gives actual zeta=0; the literal beta cutoff is then 1, and psi=1/2.

If the height lay between lo2 and hi1, the actual plateau would equal 1. Thus psi=1/2 forces the stated fade alternative `g x < lo2` or `hi1 < g x`. This is derived from the hypothetical zero, not supplied as a successful fade-region assumption.

The canonical lo/hi equations identify the middle oriented tube and regular domain with the **same C.cone.data** oriented tube (340–349). The already-reviewed p-ball CP1 theorem `pb_pi_of_zeta_zero` is imported and called with the actual sign-forward fact. It supplies the actual `F.pi c2 x = chi_q u0`. That theorem works at arbitrary tube points; the new consumer does not incorrectly require x to be inside the excluded p-ball. The same selected-arm/sheet identity and same C entry are retained.

## Actual orbit and two fade captures

`outside_orbit` (76–83) derives the actual orbit through `chi_p y0` from the actual projection identity and the same `B.entry`, using original F.add. It does not assume desired orbit capture.

For the low fade end, `outside_p_capture` (89–107) starts at the actual annulus endpoint `chi_p(rhoB*axis)`. The existing actual `axis_eq_flow_entry` identifies that point with the same entry orbit. The total time from this endpoint to x is `g p+rhoB^2/2-g x`, nonnegative under its explicit height premise. The actual index-zero forward-flow ray gives `x=chi_p(l*(rhoB*axis))` with `0<l<=1`. Domain validity uses the actual `rhoB<rm_p` datum. In the terminal call, the canonical identity `rhoB^2=2*gamma+eta/2` identifies the fade bound lo2 with that endpoint height, and the original scale inequalities prove `rhoB^2<3*epsilon`. Thus x is in the actual p-ball, contradicting its exclusion (351–368).

For the high fade end, the new `outside_arm_to_u0` (111–193) follows the already-audited two-arm transport route: construct both actual q arms at level `g q-epsilon`; flow backward for `nu-epsilon`; use actual regular-level transport and negative-time zero-positive-part confinement; use actual flow/chart injectivity and the q-index-1 two-point sphere classification. One of the resulting endpoints is the selected u0. No arm-capture certificate is assumed.

`outside_q_capture` (197–219) then writes x as actual flow from that epsilon arm at total time `g q-epsilon-g x`. It uses backward confinement **only when this time is nonpositive**, under `g q-epsilon<g x`. The resulting actual coordinate z satisfies `norm(z)^2<=2*epsilon`, and is therefore in the strict 3*epsilon q-ball. There is no unsupported forward-time q-axis confinement.

The final high-fade call (369–376) derives `g q-epsilon<g x` from `hi1<g x` and the original canonical `nu+eta/4<epsilon`. It derives the required level interval's strip inclusion and avoidance from original DS184, rather than supplying them as new conditions. The actual q-ball capture contradicts the target's q-ball exclusion.

## Off the tube and closed-strip boundary

Outside the actual oriented tube, the actual indicator-defined localized middle is zero. Together with the already-derived baseField equality, S=V (377–382). The original `D.neg x hxab hxc` applies on the **closed strip**, including its height endpoints, since exclusion from both balls already proves x is not p or q. A hypothetical V=0 makes its height differential zero, contradicting strict negativity. There is no desired-S-nonzero premise and no switch from the target's closed strip to a smaller open strip.

These arguments cover all original closed-strip points outside both actual model balls. The source uses the original native corner model through the existing five-coordinate adapter, original charts and original F throughout; no Boundaryless or replacement-flow premise appears. There is no circular dependency: actual S/coefficient/support suppliers and the previously established p-ball projection helper precede this proof, and the new capture conclusions are established internally before the terminal nonzero theorem uses them.

## Reused actual kernel evidence

The selected `NativeCancelOutsideTarget-001`, `NativeCancelOutside-004`, and `GateNCO-001` receipts all have actual exit0 official Lean 4.35.0 results. Main004's log is empty. Current source hashes match their own successful recorded source identities, and all three sources are byte-identical to their saved successful snapshots:

- fixed target `cb766fbc35b926280dec8204b4d5b94d49e93fa9eb614f88f2fa88073ca2b830`;
- new proof `a83be4b7c2c69afefd98a627d526a7e9d18b32ddca8a97fa1876ab5dd7ce20d1`;
- gate `2e364ac3fe7a7f454050807fca09d3a29d7a07e95fd7d70601cd04647b6f157c`.

The actual successful gate audits all **11** proof-module and **13** fixed-target declarations, including private/generated declarations: **24** total. It rejects owned axioms, unsafe, partial, implementedBy and transitive axioms outside `propext`, `Classical.choice`, `Quot.sound`. Its exact-target example retains the explicit original T2 binder; the log prints the actual terminal theorem type and standard-three axiom list. No new kernel run or broad source/object census was performed for this review.

**PASS is limited to actual S outside both balls on the original closed strip. Escape, product, cancellation, Whitney/DET and original theorem completion are not established by this candidate.**
