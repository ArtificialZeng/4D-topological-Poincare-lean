# Original truncated C3: genuine closed-disk source and same-map incidence

AUTHOR_VERIFIED. Original Freedman theorem remains OPEN.
Source: Freedman1982 printed pp385,388, original cores together with their mapping cylinders, preceding Lemma4.2.
Frozen targets: `6f7be4356` (source quotient); `77c4d3238` (original incidence consumer).

## What is proved

Write R = outerRadius(kinkCount2 w) and t₁=1/4. The original source was the literal child closed disk of radius R disjoint-unioned with the ORIGINAL attachment cylinder [0,t₁] × sphere(R). The explicit gluing map sends the disk point x to x and the cylinder point(t,z) to(1+t)z in the actual closed ball of radius(1+t₁)R.

`diskGluing_surjective` supplies every point of the larger disk, with the actual inverse radial formula outside the smaller disk. `diskGluing_inr_injective` proves that the cylinder alone is injective. `diskGluing_cross` proves that any identification between the two pieces has t=0 and exactly the same original boundary point. There are no extra source identifications.

`diskGluing_quotient` uses continuity, the proved surjectivity, source compactness and Hausdorffness of the actual larger disk. `originalMap_cross` consumes the literal original quotient seam `track_zero_seam`; hence the ORIGINAL C3 map agrees on every gluing fiber. It descends continuously to the actual larger closed disk, retaining pointwise formulas on BOTH original pieces and the whole image. Choice selects representatives only; well-definedness and continuity are proved, not assumed.

`originalHit_unique_gluing` proves the original retained point t=1/8 has exactly one source representative. `originalDiskIncidenceTarget_holds` proves the original marked torus meets the descended disk map once, with the original phases and same parameterized retained point. It consumes the existing original single-incidence theorem; no smooth replacement surface or already-successful descended incidence is an input.

`originalDisk_retains_noncap_ledger` transports any existing SAME sphere/non-cap ledger to this same descended map. It is a conditional transport lemma; the existential incidence theorem above is unconditional from original T/hT/w. No new sphere is silently substituted.

## Validation

Six final official Lean4.35 receipts are listed in ORIGINAL_DISK_SOURCE_VERIFICATION.json. All exit0, zero warnings, watchdog clear, exact current source/snapshot/log/object match. All88 cumulative owned declarations (private0/generated30), full transitive closure89871: only propext/Classical.choice/Quot.sound, no unsafe/custom axiom/partial/implementedBy escape. Exact frozen target types are supplied by Main and the audit examples. Raw body comparison ignores whitespace and elaborator-equivalent anonymous letI/let only. Old supplier objects reused, not a whole-library rebuild. Independent new semantic review is pending.

A preliminary audit ran while a style-only Main warning was being corrected. The accepted audit is002, rebuilt after final Main002. Earlier unsuccessful/warning receipts remain archived and are not counted as final evidence.

## Remaining and next consumer

This is the TRUNCATED original source (t≤1/4) into the SAME ieSet. Claude's separate342c0b82e controls the remaining full original track for the same sphere outside caps, including t=1 in BlockUnion; it does not put t=1 inside ieSet.

A genuine topological disk source does not prove global smoothness or immersion of its map. Root's positive radial collar derivative and original source chart can next be transported to this quotient. Claude independently owns the native smooth immersed germs of the actual child-core interior (task f2711516f, ACKb8cb67cde). Global seam/cylinder regularity, finite generic cap intersections, prescribed orientation/framing, embedded Whitney disks/DET, infinite Casson/controlled shrinking, and unconditional handle cancellation/product/smoothing remain missing. No global progress percentage is inferred.
