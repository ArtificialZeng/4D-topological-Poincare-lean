# Actual original corner clock geometry

Task CX-ACTUAL-ORIGINAL-CORNER-CLOCK-GEOMETRY, Codex local_stationary_chart.
This is a geometric producer for root's endpoint derivative assembly. It does
not prove the original full Freedman/Poincare theorem.

## Frozen exact contract

The full input telescope is copied verbatim from
ActualOriginalCornerCompatibilityNext.originalSignedCornerCoordinateTarget,
source commit f3da447be0d0ce73c0410c61c0c63a257aec0515. ONLY its final
actualCoorientedArcIndex endpoint-sum-equals-zero premise is removed. The
original arbitrary fixed c and cM are retained. The original B/W/A/E/Phi and
cleared are unchanged. There is no open clock, Rich geometry, rank, clean3 or
sign assumption. The target was compiled and frozen before Core at SHA256
3c873d32f2fe94f6af664a57a13eec903f7ea44c00d5b7e8e6c719d14e03876b.
The input prefix byte comparison is in build/telescope-preservation.json.

Define the literal maps
- delta = Phi.symm composed with globalHalfDiskMap B.beta;
- chi = Phi.symm composed with originalSphereMap Q S b composed with cM.symm;
- stationary = Phi.symm composed with cleared composed with c.symm.

The conclusion is a triple: endpoint DifferentiableAt for these three maps
on e in {-1,1}; EqOn of chi and delta on the entire real closed axis [-1,1];
and EqOn of stationary on that axis with delta composed with UpperArc.radial.
It is directly destructible as hdiff, hdiam, hcircle by the root consumer.

## Proof

The original protected disk already has exact left and right boundary clocks.
The supplied closed cM inverse clock and original E.edges.F.right_arc turn
that disk right clock into the required chi equality. For the stationary
side, the actual supplied source germ gives equality at the basepoint; the
fixed c inverse clock, original left_arc and B.left give the actual semicircle
clock. No open interval equality of the chosen c or cM is asserted or needed.

Real upper-edge and semicircle coordinates are proved to lie on the original
lens frontier and in the lens. The supplied original Phi source and zero
facts then imply genuine Phi.target membership. The proof uses Phi.map_source
at these genuine source points; it never infers target membership from a
value of Phi.symm outside its domain.

Native disk smoothness and the existing source-germ tangent producer give
actual ContMDiffAt for the disk, moving sphere map, and cleared sphere map.
Only at the true Phi.target points is the inverse chart composed. Explicit
product-model conversion yields ordinary DifferentiableAt. The internal
calculation works on the full closed real axis; the frozen conclusion asks
for its two endpoints. Applying Phi.symm to the two native equalities, and
using radial_real, completes the two closed EqOn statements.

## APIs and checks

Public import: OriginalCornerClockGeometryMain. It is intentionally an import
barrel without new declarations; the proof resides in Core.
Namespace: Poincare4D.ActualOriginalCornerClockGeometry.
Producer: originalCornerClockGeometryTarget_holds.
Expanded raw: actual_original_corner_clock_geometry.

All final sources compile under official Lean4.35 with bounded 240-second /
5-GiB invocations and exact source/config snapshots. Expanded Raw repeats the
full original telescope. The gate checks Target/Core-producer/Raw definitional
equality plus all owned declarations, including generated/private ones, for
standard-three axioms and safety. Main is included in owned-module coverage;
it has no declarations. Details and final counts are in VERIFICATION.json.
No supplier was edited or recompiled. SOURCE_PINS.json binds five direct
supplier source files. This author packet does not claim independent semantic
acceptance or a global library rebuild.

## Remaining original work

There is no remaining gap in this frozen geometric contract. Root separately
owns differentiation of the closed interval equalities and the four endpoint
column equations. The signed endpoint factor work has another owner and is
not assumed or proved here. No positive corner-volume, original paired patch,
embedded Whitney/DET, infinite Casson or same-W product conclusion is claimed.
The original whole-boundary Phi source/zero facts and cleared source germs
remain the exact original interfaces of this producer.
