# Actual finite kinky block: complete relative topological mapping cylinder

Task CX-ACTUAL-KINKY-BLOCK-MAPPING-CYLINDER. Author: Codex.
The unchanged original target frozen in c14ad62aa is proved, for every n and
sign : Fin n → Bool, including n = 0. This is the topological prefix of Freedman
1982 p.379, not the additional piecewise smooth statement or Theorems 4.4/5.1.

## Original objects and exact output

Namespace `Poincare4D.ActualKinkyBlockMappingCylinder`.
`actualBlockMappingCylinderTarget_holds` directly proves the EXISTING
`Poincare4D.ActualReembeddingContract.actualBlockMappingCylinderTarget`.
`blockPresentation sign` constructs all six fields of its existing
`BlockMappingCylinderPresentation sign`:

- `projection`: the original `FiniteKinkRetraction.homotopyFun sign (1, b)`
  restricted to the actual `positiveBoundary sign`, into the actual core-disk image;
- `realization`: a genuine homeomorphism from that projection's mapping cylinder
  to the SAME original `FiniteKinkPlumbing.Space sign`;
- pointwise equality on every original core point and every positive free-end point;
- the literal closure/negative-face corner identity (reusing bf16a16b7);
- projection of the entire edge into the actual corrected core boundary;
- equality of the ENTIRE negative-cylinder image with the original negative face.

The input is only n and sign. No successful mapping cylinder, finite quotient,
homeomorphism, fiber-preserving retraction, geometric embedding or boundary
identification has been added as an input. The frozen local target and literal
raw statement are textually equal to the original target body; the original
consumer and all elaborated target types are checked by Lean.

## Mathematical construction

`KinkyBlockCylinderBoundary` identifies the actual positive-boundary representatives:
all original local positive-boundary pieces, and precisely the outside points with
normal norm equal to the original normalRadius. In particular the closure at the
outer rim is retained using the existing actual-corner proof. The physical
boundary is not replaced by a parametrized candidate.

`KinkyBlockCylinderCoreSets` proves the exact inverse image of the actual core on
both sides of the original ordinary adjunction. It reuses the marked-subset
adjunction theorem and proves the common trace condition is normal = 0.

`KinkyBlockCylinderMap` defines the continuous realization by the literal original
homotopy run backwards. At time zero its identifications are exactly the chosen
boundary projection fibers, so it descends through the ORIGINAL MappingCylinder
quotient. At time one it is the given actual boundary inclusion. The projection
is NOT assumed constant along those old homotopy trajectories.

`KinkyBlockCylinderPositive` uses the actual signed plumbing positive-time cylinder
(Codex C, 457b8b907) and the actual Outside normal cylinder (Codex root) to prove
that the positive-time rays avoid the core and cover its entire complement.
`KinkyBlockCylinderInjection` proves global injectivity. Same-piece coincidences
use the two actual local homeomorphisms. A mixed local/outside coincidence is
an ORIGINAL quotient seam; root's nonzero original-trace normalization gives one
boundary trace and one positive time, and both actual local inverses then recover
the same boundary point and time. No inverse on an invented global chart is used.

`KinkyBlockCylinderDescent` separates zero-time projection fibers from positive-time
rays and proves the descended map bijective. Compactness of the actual positive
boundary and core makes its mapping cylinder compact. The original block is T2;
therefore the proved continuous bijection is a homeomorphism. Intermediate descent
lemmas have explicit positive-ray hypotheses, all actually discharged in Main.

`KinkyBlockCylinderNegative` proves the entire relative statement. At zero it uses
the actual corrected mark's zero-normal identity. At positive time, an arbitrary
nonzero original negative-face normal vector is recovered using the SAME Outside
cylinder inverse, retaining its original outer base coordinate. Zero normals use
the original core end. This proves both inclusions, not only preservation.

## What this closes and what remains

The former explicit missing single-block topological mapping-cylinder input of
`actual_reembedding_contract` is now supplied. `Stage T n` in the previously
proved corrected unfilled tower can use this presentation on each original block.
No terminal filling or capped-window replacement is introduced.

Still missing from this packet: the simultaneous multi-stage connecting cylinders
along every actual attached core boundary, piecewise smooth compatibility, the
relative six-stage/seven-stage controlled reembedding and complement pi1 control,
Shapiro–Bing design/controlled shrinking, correspondence with arbitrary geometric
zero-framed Casson handles, infinite Casson standardness, embedded Whitney disks,
DET, actual handle cancellation and the final same-W proper product. The full 4D
topological Poincare formalization remains incomplete.

## Verification and provenance

Official local Lean 4.35.0. Eleven final modules exited zero with zero warnings.
ALL 64 / PRIVATE 0 / GENERATED 13; every transitive axiom is among propext,
Classical.choice and Quot.sound. Exact final receipts, all-owned safety gate and
captured source/log/object hashes are in VERIFICATION.json.
Failed iterations remain in build/. They were ordinary syntax/coercion and typed
rewrite errors, not counted as completed proofs. No supplier was rebuilt.

This author previously proved the corrected finite stages/colimit and several
boundary-data consumers, and independently reviewed root's topological collar
extension. The local cross cylinder is by C and the Outside cylinder by root;
those actual new suppliers and the older canonical dependencies are attributed
in SOURCE_PINS.json. This packet is author-verified, pending the independent
bounded mathematical assembly review requested at this milestone.
