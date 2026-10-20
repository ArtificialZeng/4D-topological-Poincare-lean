# DS-156 actual protected collar supports

DeepSeek mathematical author (deepseek-flash/max). Task
DS-156-ACTUAL-PROTECTED-COLLAR-SUPPORTS owns only this DS-156 directory.
The root supplied the geometric input and the route; no root or DS-155 source
was edited, recompiled, re-called or counter-reset.

## Inputs preserved

* New geometric input: Codex root
  `a300b52edc327dc482ce6c59eba00be10e52129c`,
  `ActualStrictPhysicalTails`, namespace
  `Poincare4D.ActualStrictPhysicalTails`. It proves on the SAME original
  selected family `F` that every deeper actual physical tail lies in the
  interior of the previous one, and that
  `E n = closure ((physicalTail F n)ᶜ)` is an exact compact exhaustion at
  every original index. Its frontier/deep separation is retained.
* Previous producer: DS-155
  `da727b18a8394c35c6bf27ee4569b01b8eeaf96b`,
  `LocalFiniteCollarSupports` (generic band package). Preserved unchanged.
* Root original-45 imported API `CofinalPhysicalHalfhandles`: the ordinary
  functions `physicalTail`, `physicalTail_closed`,
  `physicalTail_compact_complement`, `physicalTail_escapes_compact`, etc.
  were used; `F.physicalTail` was not introduced. The only new geometric
  input consumed is `physicalTail_next_subset_interior` from the strict
  actual tail module.

## Actual construction

For an already selected `F : CofinalFamily R`, the actual protected band at
the original index `n` is the generic DS-155 band of the SAME actual tails:

`actualBand F n = LocalFiniteCollarSupports.band (physicalTail F) n
                = interior (physicalTail F n) \ physicalTail F (n + 2)`.

Local compactness of the literal capped cylinder is supplied internally in
the definition and in every specialization by

`letI : LocallyCompactSpace (CappedCylinder (U : Set P)) :=
  ActualImprovedCompactEndComponents.actual_locallyCompactSpace`.

Thus the terminal theorem has no new `LocallyCompactSpace` hypothesis on `R`,
`U`, `P` or the capped cylinder. No additional thinning `f`, replacement
family, independent exhaustion, arbitrary support, locally finite family,
extra `Q`, or circular certificate is chosen.

Generic DS-155 is applied with exactly the actual inputs:

* `physicalTail_closed F`,
* `physicalTail_next_subset_interior F`,
* `physicalTail_compact_complement F`,
* `physicalTail_escapes_compact F`.

## Results (13 owned declarations)

Definition and exact formula:

* `actualBand`
* `actualBand_eq` (definitional: `interior (physicalTail F n) \ physicalTail F (n + 2)`)

Actual support package on the original indices:

* `actualBand_isOpen`
* `actualBand_subset_outer`
* `actualBand_avoids_deep`
* `physicalFrontier_next_subset_actualBand`
* `actualBand_compact_closure`
* `distant_actualBands_disjoint`
* `even_actualBands_pairwise_disjoint`
* `odd_actualBands_pairwise_disjoint`
* `locallyFinite_actualBand_closures`
* `locallyFinite_actualBands`

Only-original-`R` terminal:

* `exists_original_protected_collar_supports (R : OriginalRealization U)`:
  one `F : CofinalFamily R` and the SAME
  `E = exactCompactExhaustion F` with
  `∀ n, E n = closure ((physicalTail F n)ᶜ)`, the strict interior nesting,
  and for every original `n`
  `IsCompact (frontier (physicalTail F (n+1)))`,
  `IsOpen (actualBand F n)`,
  `frontier (physicalTail F (n+1)) ⊆ actualBand F n`,
  `IsCompact (closure (actualBand F n))`,
  `actualBand F n ⊆ physicalTail F n`,
  `Disjoint (actualBand F n) (physicalTail F (n+2))`,
  together with local finiteness of the closed bands, gap-two disjointness of
  the actual bands, and the root-supplied controls
  `OneStepKernelControl F (bottom (U : Set P)) n`,
  `OneStepKernelControl F (top (U : Set P)) n` and
  `CompactProperCollapseControl F n`.

Frontiers are covered from level `n + 1` (the paper's levels `n > 0`); no
level-0 frontier is claimed. The final theorem chooses no independent desired
support, arbitrary exhaustion, local-finite certificate, thinning `f` or
extra hypothesis.

## Scope

This producer asserts actual open compactly controlled support bands into
which the root's independently compiled full-frontier local collar maps will
land (Freedman 1982, protected staged modifications, pp. 440--441). It does
not assert shell manifold structure, a collar homeomorphism, relative
exchange, rounding, levelwise `pi0` injectivity, Whitney/Whitney-DET, a global
proper product, or the original Poincare completion. The root owns actual
collar/push gluing. Formal semantic acceptance is a separate milestone.

## Build and audit evidence

* Official Lean 4.35.0 (`lean-4.35.0-darwin_aarch64`), `autoImplicit=false`,
  `maxHeartbeats=8000000`.
* Primary `ActualProtectedCollarSupports-004`: exit 0, empty log
  (`e3b0c442...b855`), source sha256
  `081fd9cde57e92cc5fd2279b1470885a20fdff0f13c4163b6a65d6c9e1bd0218`.
  This is the final real source build; the earlier import-only scaffold and
  warning build are not claimed.
* Unique final audit `Audit-002`: exit 0, all-owned check
  `MODULE ActualProtectedCollarSupports 13`, `COUNT 13`,
  `STD3 #[propext, Classical.choice, Quot.sound]`, 13 critical
  `#print axioms` (all `[propext, Classical.choice, Quot.sound]`) plus the
  exact final `#print`. No owned axiom declaration, `sorry`/`admit`,
  `unsafe`, `partial`, or `implementedBy`; no dependency source was rebuilt.
* Source hashes are recorded in `READY_FOR_COMMIT.json`; no object or cache
  files are part of the handoff list.

Status: AUTHOR_COMPILED. Git handling, integration and independent semantic
review remain with the root. The original Poincare theorem remains incomplete.
