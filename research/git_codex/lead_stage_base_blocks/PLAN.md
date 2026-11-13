# LEAD-CX-STAGE-BASE-A14

Claude leads. This directory owns only SBase-prefixed modules and local evidence.
The original Poincare theorem and stageBaseTarget remain INCOMPLETE.

## Exact-statement design

Freeze named Prop definitions before proof modules. Separate the closed-disk child
geometry from its angular sheet charts. The child domain is
0 <= Im x < epsilon, norm(zeta) <= delta; positive depth is used for the
open embedding, and phase windows have width 1/2. Sheet domains also impose
positive depth, slit-plane membership, and the same phase window. In particular
the normal sheet norm(zeta)=delta is included, and no unbounded-depth claim is made.

A1 is a raw finite-block chart problem, preceding the A5 Stage carrier transport.
Specify inverse charts on explicit relatively open subsets of H4. Their formulas
are (1) outside normal polar coordinates, (2) the collarRadius1/2 coordinates
(D,sigma,alpha1,alpha2), (3) root outer polar coordinates, (4) the convex rim
quadrant-square inverse, and (5) the port overlap of local and outside pieces.
All charts must read the literal boundarySet and be compatible with blockFamily;
the family must be pairwise compatible and cover the literal block boundary.
Closed-tube and non-root outer-face excision is by restriction during A5. This
stronger raw-block coverage is not itself a StageBase or a proof of stageBaseTarget.

A4 supplies child/child_interior/seam formulas and the child-side part of emb.
The sheet clause is exactly childChart_source/childChart_apply in the raw block.
Compatibility with an A1 chart family is a distinct obligation: compatibility with
canonChart on the interior alone does not imply childChart_base. No arbitrary
StageBase is presumed to have a compatible boundary structure.

## Order and evidence

1. SBaseStatements: elaborate in a probe, officially compile, freeze SHA256.
2. SBaseChild: closed-disk membership, literal outside-chart membership at strict
normal radius, corrected seam trace, then restricted embedding and sheet charts.
3. SBaseBlockCharts*: outside, plumbing/corner, root face/rim, port and assembly.
4. SBaseAudit: exact types, all-owned safety, full throwing constant-closure walk.
Update REPORT.md and HANDOFF.md after each official module. Three failed official
builds or fifteen failed probes stop the corresponding module. Lookup failures
are tracked separately and are not proof evidence.

## Supplier checks

The available coverage file is named FiniteBoundaryRegularCover.lean but exports
Poincare4D.ActualFiniteBoundaryRegularCover.every_original_boundary_point, not
Poincare4D.FiniteBoundaryRegularCover.every_original_boundary_point. It proves
coverage by topological charts and closed ports, not smooth compatibility.
The raw child_base_mem theorem allows arbitrary phases and nonnegative depth
below 1/16; the outside-arc proof does not cover the closed normal sheet.

## Final checkpoint

Five official modules exit 0. Statements frozen; A4 child topology and closed
normal-disk geometry proved; A1 plumbing model lemmas proved. Full A4/A1 remain
OPEN at boundary chart construction and smooth compatibility. SBaseAudit
passes all-owned/throwing-closure checks (99 constants, closure 39523, std3).
Status BLOCKED / partial under the non-interactive policy; see HANDOFF.md.
