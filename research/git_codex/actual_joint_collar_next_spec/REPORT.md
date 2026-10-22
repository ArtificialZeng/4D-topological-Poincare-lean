# Same-original overlap-corner compression: bounded next consumer

This is a static next-task specification, not a proof of either frozen target. Only this new specification scope was written. LQ's single-tube/collar work was read, not recompiled or re-reviewed. No model/session/worker started. The actual author target c16ceec84, proof 09568a43c, report 972de03da are pinned in SOURCE_PINS.json; the author reports GateCol-001 ALL242, std3, zero warnings.

## Decision

The next genuine bounded geometry producer is **one compatible compression of the actual intersection corner**, simultaneously tangent to both selected core spheres, in the SAME N4d.3 chart. It is not a wrapper around composing two existing diffeomorphisms. Freeze source/JointCornerTarget.lean (326 lines) before proof. Proposed author scope: LQ research/git_claude/actual_overlap_corner_compression/.

The target retains ONE chosen C2/C3/H2/L/B3/Theta2/Theta3/Ts package from the original raw N4d.3 theorem, the actual native level structure, and ONE R/xi/Psi/c/Gamma/J/H package. No desired D, support, radius, matching map, commuting hypothesis or other-cell disjointness is an input. Local transverse meeting remains the original explicit input. N5 remains a visibly separate implication and is not needed for this local producer.

## Why two independent old-coordinate prescriptions are wrong

In the already normalized local crossing model, the belt core is N=0 and the corrected attaching core is Y=0. A belt normal contraction maps (N,0) to (lambda2 N,0), whereas an attaching normal contraction fixing its own whole zero core pointwise must leave the SAME (N,0) unchanged. For nonzero small N and lambda2<1 these prescriptions disagree. Analogously on (0,Y). Disjoint supports cannot be inserted as a premise: genuine crossing requires an overlapping neighborhood. Ordered composition is a diffeomorphism, but alone it gives no simultaneous unchanged normal-only readings, no preservation of both old parameterizations, and no old-annulus comparison.

The compatible local operation is (N,Y) -> (l N,l Y). BOTH cores are kept as sets; their points move, except the intersection. The parameter movement is part of the output. This does not assert old full tubes are globally resized.

## Exact frozen outputs

Poincare4D.ActualJointCollarNextSpec.cornerCompressionTarget extends the original generic normalCorrectionTarget existential witnesses. cornerCompressionRawTarget is the literal original raw target with a new conjunct INSIDE the same J/P/V/H witness scope, not another independently chosen existential.

Output lam,eps,d>0 with lam<1,d<rho; a genuine native family D of diffeomorphisms, jointly smooth with jointly smooth inverse, D0=id; one compact S subset V; identity off S for every real time; fixed actual meeting Ts(0,m0). Both COMPLETE cores beta=normalSlice T2 0 and alpha=Psi1 Ts(0,-) are preserved as sets at every real time. No pointwise whole-core assertion.

Write l(t)=1-(1-lam)*Real.smoothTransition(t). On the actual closed eps-ball in c.target:

    D_t(c^-1 w)=c^-1(l(t) w),
    D_t^-1(c^-1(l(t) w))=c^-1 w.

The target includes all chart/room memberships and 0<l(t)<=1. For ALL small ORIGINAL n,z (norms <= d), let

    N=Gamma(n,z).1,
    n'=(H^-1(l N,l z)).1,
    B0=normalBlock Gamma 0.

It produces all true source/target memberships, bounds and the ORIGINAL parameter equalities

    D_t J1 Psi1 Ts(z,m(n)) = T2(l N,xi^-1(B0(l z)))
                            = J1 Psi1 Ts(l z,m(n')),

with both literal inverse equations. H^-1 retains its original normal parameter, so n' cannot be silently replaced by l*n. B0 may have either determinant sign; linearity permits B0(lz)=l*B0z without a framing assumption.

The expanded raw target additionally gives this as an equality and inverse equality between the actual original Theta3 incoming point carried through H2 L^-1 and the actual Theta2 outgoing cell point, for every small nonzero normal parameter, with genuine lower-set/level/closed-radius proofs. These are full parameter equations on the PRODUCED small product. They are not equations for all old kappa2/kappa3 parameters, and the target does not call that gap closed.

## Concrete constructive proof, with actual APIs

1. From germLaws and correctionLaws choose a positive chart ball whose closure lies in c.target and c^-1 of it lies in V, and small enough that its horizontal axis lies in the actual R core chart. The already proved exclusion of remote alpha inside V is essential (CorrectionTarget.lean:101–107), not an extra singleton hypothesis.
2. Use a finite-dimensional ContDiffBump in the ACTUAL normed space E2×E2 (no invented inner product on the product sup norm), supported in that chart ball and equal to one on a smaller ball. Let g0(w)=b(w)*w. It is C-infinity and compactly supported, hence LipschitzWith L by ContDiff.lipschitzWith_of_hasCompactSupport (already used in Correction.lean:58–59). Choose a>0 with a<1 and a*L<1, e.g. a=1/(2*(1+L)); lam=1-a.
3. Apply the existing DG exists_diffeomorphs_of_small_lipschitz_displacement to g=-a*g0 with time weight smoothTransition. Result Dmodel_t(w)=(1-a*smoothTransition(t)*b(w))*w, positive scalar at every point. This provides joint smooth inverse. The earlier exists_small_cutoff_smul cannot be applied blindly: it requires derivative zero at the origin; -a*id has nonzero derivative. The direct compact-support Lipschitz argument avoids that false premise.
4. Positive scalar form preserves both coordinate axes forward AND backward. Use the existing PartialDiffeomorph.exists_isotopy_extension_of_isCompact on the actual c restricted to V; compact support stays inside it. Outside support fixed, and the remote-core exclusion plus exact c chart description prove WHOLE-core setwise preservation. Existing Correction.lean performs the analogous actual native extension; reuse it, do not reimplement extension infrastructure.
5. Derive eps,d by continuity at (0,0), Gamma(0,0)=0, B0 linear, and the existing closed eta product inside H.target. Choose d so both w=(Gamma(n,z).1,B0z) and every contracted w are in the exact scalar region. H.symm(lN,lz) is in the old rho product. Use actual correctionLaws endpoint and H inverse laws for both parameter readouts.
6. In the raw proof obtain N3/N4d.3 once, append the generic producer, and substitute the existing original Theta2/Theta3 equations. Do not call independent raw existentials and identify their choices.
7. Reuse the completed collarIsotopyExtensionTarget_holds on this D/S and the SAME B3 flowCollar. This transfers the corner operation to the original W, preserving g and physical ends. Author should export the underlying-W direct/inverse Theta readout at the middle level; no new collar/flow proof. The frozen raw level target is the nontrivial geometry contract, and this last corollary is a small literal consumer.

## Precise remaining DAG

| Interface | Status | Missing producer / caution |
|---|---|---|
| Single original tube radius transport | Author proved | Separate constructions only |
| Actual regular W collar extension | Author proved | Compact supported level isotopy -> same-W operation |
| ONE compatible actual overlap-corner compression | This frozen task, OPEN | Construct D, support, radii, both axes and real full marked parameter formulas |
| Whole old-radius annular comparison | MISSING | Attach this local product compression to the entire selected tube/handle annuli with all original attaching/free-face data. Local contraction and ordinary composition do not prove it |
| Other original cells | MISSING | Prove support avoidance for the actual protected carrier, or construct an explicitly relative comparison tracking their full maps. N3 keeps whole cut families; it does not assume the pair are the only cells |
| N5 global singleton | MISSING | Whitney/DET geometric producer. No global singleton follows from local transversality |
| Marked 2/3 cancellation and proper W product | MISSING | Still requires the genuine global marked reference-pair comparison, cancellation, iteration/end control |

For other-cell protection this task exports only the valid conditional fixed-set consequence Disjoint Z S -> D fixes Z (already implied by support). No other-cell geometric separation is a hypothesis of the main target, and no credit is assigned for producing it. In the W collar, points outside its closed height support are automatically fixed, but that does NOT imply every full image of another original cell under H2 or L lies outside. Those actual images can contain transported regular-level traces. Preserve this distinction.

## Evidence and acceptance

The final Target receipt and source freeze are listed in TARGET_FREEZE.json. Compiling a Prop definition checks its type, not truth. The target definitions' printed axioms are std3 because they mention existing choice-based geometric definitions. There is no theorem proof here. Author must prove both raw targets, the same-W collar consumer, all-owned std3/private-generated/safety gates, then report honest remaining annular/N5/N6 gaps. No whole-bank rebuild or repeated old-module audit.

Build history: Target-001 also exited 0, with 8 unused-binder warnings. These were fixed by prefixing genuinely unused binder names; Target-002 exits 0 with zero warnings. The first attempt was NOT a failed compilation. Both original snapshots/logs/receipts are retained.
