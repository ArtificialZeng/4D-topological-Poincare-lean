# Arbitrary smooth zero-fixed family uniform room

Status: author verified generic theorem, exact frozen raw; independent major
semantic review and parent actual K specialization remain with the coordinator.
The original Freedman4D theorem is not proved by this result.

## Exact result

Namespace: `Poincare4D.ActualUniformZeroFamilyRoom`.

`uniformZeroFamilyRoomTarget_holds : uniformZeroFamilyRoomTarget` takes an
arbitrary `Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ`, jointly C∞ on
`univ ×ˢ (O ×ˢ ball 0 rho)`, with `O` open, `rho > 0`, exact trace
`Psi (t,(z,0)) = (z,0)` for every real `t` and `z ∈ O`, and the actual
slice `fderiv` invertible at every such zero. For any compact `S ⊆ O` and
open `V` containing its zero section, it constructs one open `J ⊇ [0,1]`,
one open `B` with `S ⊆ B ⊆ O`, and one radius `0 < r < rho`.
On the whole product `J ×ˢ (B ×ˢ ball 0 r)`, joint smoothness holds;
each actual time slice has invertible derivative at every point, is a local
homeomorphism, and is an open embedding of the entire source product into `V`.
The augmented map `(t,p) ↦ (t,Psi(t,p))` is injective on that whole product.
No successful embedding, uniform room, or original theorem is an input.

Raw frozen before producers in commit `ceeae7597`.
Raw source SHA256:
`8c0aa091e17f7c5e2b1efa3236340338d6fc90d89999c595f1d299027d4c5ff4`.

## Actual proof

The exact all-real-time zero trace gives zero time derivative on the zero
section. The joint derivative there is the actual slice derivative composed
with second projection. Thus the augmented derivative is the actual continuous
linear equivalence `id.prodCongr e`, where `e` witnesses invertibility of the
slice derivative. The smooth inverse function theorem supplies local
injectivity around every point of the compact time/zero-section core.

The existing `compact_injection_room` separates the compact core in one open
augmented-injectivity room. Intersect this with the open locus of actual slice
derivative invertibility and the preimage of caller-open `V`. Two applications
of `generalized_tube_lemma` and one metric ball yield the single common product.
The local smooth inverse theorem and augmented injectivity give the required
open embeddings for every time in the resulting open `J`.

The inherited special interpolation result is imported for its reusable generic
local-homeomorphism helper only. The proof closure audit explicitly excludes
`uniformNativeLinearizationTarget_holds`, `nativeInterpolation`, and
`nativeSliceDerivative`; it verifies the actual compact/IFT suppliers.

## Compilation and gates

The inherited parent environment is
`actual_original_full_foot_product_isotopy/environment/environment.json`, with
only this unique scope's `objects/` prefixed and its source-bound watchdog build
wrapper copied. Official Lean 4.35.0, autoImplicit=false, bounded RSS/time.

Final source-bound successful receipts:

- `build/ZeroFamilyRoomTarget-001.json`
- `build/ZeroFamilyJetCore-002.json`
- `build/ZeroFamilyRoomCore-001.json`
- `build/AuditZeroFamilyRoom-002.json`

The gate checks all 43 owned declarations, including generated declarations:
only `propext`, `Classical.choice`, and `Quot.sound`; no owned axiom, unsafe,
partial, or implementedBy declaration. It also checks the actual transitive
proof closure for unsafe declarations, exact literal frozen producer type,
13 required mathematical suppliers, and the three special-family exclusions.
Final closure: 28,726 declarations; private 0; generated 4.
All four final source-bound builds have no errors or warnings. The first failed
jet elaboration attempt and its receipt are preserved; it is not a final proof.
`VERIFICATION.json` independently rehashes final sources, snapshots, objects,
logs, wrapper, and archived environments against those receipts.

## Parent consumer and remaining scope

The original consumer is the SAME literal
`Poincare4D.ActualFootProductIsotopy.kIsotopy K.K center` frozen in
`FootIsotopyTarget` by the parent. The coordinator explicitly retains the actual
specialization after producing its real joint-smooth, exact-zero, and actual
zero-slice-invertibility fields. This scope does not substitute an assumed
embedding for those fields and does not claim that parent specialization is
already compiled. Import `ZeroFamilyRoomCore` and apply
`uniformZeroFamilyRoomTarget_holds` to those actual fields, with this scope's
`objects/` available before the inherited parent LEAN_PATH. The original
consumer closure will then include this generic theorem and its actual
compact/IFT suppliers in the parent audit.

No other mathematical scope or shared integration state was edited.
