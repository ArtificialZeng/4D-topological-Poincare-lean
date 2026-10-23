# Native BoundaryData from the actual glued bands

Owner: Codex `relative_three_stage_next`. Task CX-NATIVE-BOUNDARY-DATA-ASSEMBLY. This is the generic actual-ambient constructor requested by root, not the full original signed-data instantiation.

## Exact result

`Poincare4D.ActualNativeBoundaryDataAssembly.nativeBoundaryDataAssemblyTarget_holds` constructs the existing `CoreReembedding.FiniteWhitneyCancellation.BoundaryData S g` in arbitrary topological ambient **M**, with T2 source X. The input is the actual continuous F on the genuine open union Um ∪ Us, its literal zero formula F(z,0)=d(z), its complete stationary-model membership iff, the original disk's clean strict interior, the actual open source chart b, and the complete moving-plane formula on a real open interval Jb containing [-1,1].

The conclusion retains `D.disk z = d z.val` for every point of the actual Base, `D.patch y = b.symm (Complex.mk (y 0) (y 2))`, and range D.patch contained in the original b.source. It then **actually applies** the existing D.exists_move: compact source support, the original map before time 0, fixed outside support, constant after time 1, and the exact final stationary preimage formula.

No BoundaryData, successful source Patch, completed Whitney move, ambient global inverse, globally closed pulled-back sheet, global differentiability, or successful collar is added as an input. The ambient is not replaced by FourSpace. FourSpace appears only as the existing source model of the glued band.

## Construction and supplier reuse

1. `WhitneyBoundaryConsumer.exists_halfDisk_collar_domain` supplies a genuine uniform collar width and open B on the disk source. It covers the full boundaryRegion of the enlarged Base, not only the compact original half-circle.
2. `WhitneyBoundaryConsumer.exists_moving_source_patch` supplies a second positive width, the actual open Patch embedding and its complete chart/inverse formula. The true open Jb, rather than merely the closed interval, is needed to accommodate the enlarged patch.
3. The minimum width satisfies both suppliers. F restricted to B × the small normal ball gives the collar; the full stationary iff becomes exactly the existing BoundaryData.stationary field. Outside B, the helper supplies norm<1 and positive imaginary part, so the original clean interior applies.
4. The two imaginary-coordinate zeros of the actual Patch convert the complete moving-plane formula into the literal `BoundaryData.moving` identity. The source embedding is constructed, not postulated.
5. The existing weak continuous source-supported operation is applied to this actual D.

The old proof template is `research/whitney_boundary_consumer/ActualHalfDiskBoundaryData.lean`, `exists_boundaryData_and_move_of_clean_halfDisk_filling`. Its specialized FourSpace/global smoothness and closedness inputs are not copied into this native theorem. Only its proved assembly argument and already general source-domain suppliers are reused.

## Nonvacuity

`standard_native_boundary_data_resident` constructs actual BoundaryData with source ℂ, ambient ℂ×ℂ, identity chart, full open domains, disk z ↦ (z,0), moving plane z ↦ (Re z,Im z), and the unit stationary cylinder `stationaryModel`. Every contract premise is supplied explicitly; no successful BoundaryData or move is assumed. The first resident build failed because expanding the reflexive chart inside simp looped; the successful Resident002 uses the direct definitional equality. Both logs are preserved.

## Mathematical scope

The old consumer cites Freedman (1982), pp.382–383; see the local `whitney_boundary_realization/ENTRY_AND_GAPS.md`, lines corresponding to the singular/immersed disk local move. This step is a **continuous map modification with compact source support**. It does not assert that intermediate maps remain immersed/embedded, that the operation is induced by an ambient isotopy, that a framed embedded Whitney disk exists, or that DET and geometric 2/3-handle cancellation are proved. Those distinctions are preserved in the exact type.

Root still supplies the original same-witness native instantiation: actual g, same cleared halfDiskMap, actual glued F and reflected moving source chart b with its entire matching plane formula. The reflected source match author constructs that formula on a real neighborhood; it is not hidden in this generic constructor. The full Poincare theorem, infinite Casson standardness, framed embedded Whitney disks, DET and same-W product remain unproved here.

## Verification

Official Lean 4.35.0 only. Target001, Core001, Raw001 and Resident002 compile with zero warnings; the all-owned audit validates frozen/raw/main type equality and checks every owned declaration (including generated/private) against only propext, Classical.choice, Quot.sound, with no new axioms, unsafe, partial or implementedBy replacement. Final Audit002 reports ALL 15 / PRIVATE 0 / GENERATED 8; exact source/log/object hashes are recorded in VERIFICATION.json. The initial audit build used an incorrect copied namespace identifier; Audit002 fixes only that identifier, and both receipts are preserved. No supplier was rebuilt and no foreign mathematical file was modified. Independent mathematical acceptance of root's original-data assembly is separate from this author verification.
