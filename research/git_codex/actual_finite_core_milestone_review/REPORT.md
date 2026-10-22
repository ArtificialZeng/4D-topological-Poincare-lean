# Finite core identification — scoped milestone review

**PASS for the exact new finite-core statement.** No substantive defect was found in the two closed-piece formulas, their range consequence, or the construction retaining the same actual cut/comparison. Reviewed author: `e4ade12c66de799e20738967f9f28ca18425d996`; formal handoff: `67406d229`. The previously reviewed finite marked subtree is reused from `ff16fc9bced600edf9fc8e43a723a3e9fd2614cf`; its full dependencies were not reviewed again.

## Exact formulas and range

Write `J = realizedMap R C.equiv`. The frozen `CoreIdentification` has exactly these conclusions:

- On the whole closed outside piece, `J (coreDisk sign z) = d ((h.symm z).val)`.
- On the whole closed hole labelled `(κ i, side)`, `J (coreDisk sign z) = d (center (i,side) + χ.symm (holeCoordinate (κ i,side) z).val)`.
- On the entire standard source disk, `range (J ∘ coreDisk sign) = d '' S`.

`FiniteCoreLocal` constructs the finite Sigma homeomorphism from the actual local signed-comparison producers. Its axis equation uses BOTH full branch equations, their actual tube-coordinate map, and χ(0)=0. It is not inferred from agreement only at the ports. `realized_zero` uses the zero-normal equation of the SAME R and its actual realization equation, so this is the original d on S.

`FiniteCorePieces.core_outside` uses the actual B inverse and the pointwise B/h agreement to identify the source point with h.symm. `core_hole` instead pulls the literal hole coordinate back through χ, proves its membership in the original closed a-ball using the exact image equality hA, and applies the full local axis equation. Both proofs use the SAME C and R. They include the rims; no punctured hole or trimmed outside is substituted.

`FiniteCoreRange` proves both inclusions. In the forward direction, the actual finite closed-piece cover gives either the h.symm point of S or a χ-inverse point lying in the original source room, hence in S by `source_interior_radius`. In the reverse direction, an original outside point is reached through h and B. Any other source point lies strictly in an actual original a-room; its χ-image produces a standard hole point. `standardHolePoint` explicitly checks membership in the whole standard outer disk using the actual center/radius bounds, and its hole-coordinate inverse is proved. Empty representatives require no nonempty hypothesis: the outside case covers the disk and the purported hole alternative cannot supply an index.

The named existing `Poincare4D.FiniteKinkCore` source was checked only at this interface: coreDisk is the genuine continuous map pasted from outsideCore and holeCore over the finite closed cover, with the two actual restriction equations. It is not a redefined arbitrary map whose range was stipulated.

## Same comparison and raw scope

`FiniteCoreMain` takes the given actual R, obtains the actual local Ci producers, constructs L explicitly from them, obtains O/T from the existing outside producer, proves the same full port square, then defines **one C** using `comparisonOfComponents`. This C is used for both formulas and the range equality. Its output remains the full `WholeFiniteCutComparison`, retaining both component squares, the closed realization embedding, actual local/outside realization equations and every original source-frontier parameter.

This is an existential construction of a comparison carrying the core equations. It does **not** prove them for an arbitrary previously selected port-compatible C, nor identify the new C pointwise with the existential C of the earlier canonical marked theorem. That is faithful to the new frozen target. The old marked theorem remains accepted in its original scope.

The raw target still explicitly requires the actual native X typeclasses, d/S/P/G, the representative enumeration κ, CutRadius, r>0 and r/2<a; a genuine `h : S ≃ₜ SourceDisk n`; an outside base homeomorphism B agreeing with h; χ fixing zero, mapping the two specified closed balls correctly and commuting with conjugation; the χ rim law and full closed-room law for h; the literal signedSwap transition equations; and a given RealizedCut R for the same G/a/r. These are visible upstream inputs, not freshly produced in this packet. No whole-cut equivalence, desired core formula, range certificate or successful global core reparameterization is supplied as a hypothesis. In particular, the theorem does not infer that generic compact S is a disk; h explicitly supplies that property. This packet is not a new unconditional A/D producer.

## Important non-conclusion

The local constructor uses χ in both factors, whereas h's room law uses the fixed reflected scaling `portRadius/a`. The raw assumptions constrain their agreement on the rim, not throughout the room. Therefore this proof correctly does **not** claim `J(coreDisk z)=d(h.symm z)` globally. For the earlier two-radius χ producer, the inner scaling can differ from h's scaling; the core coordinate inside holes must remain χ.symm. No globally pasted h_core homeomorphism is constructed here. The setwise range result does not silently supply either stronger parameterization.

The result identifies the actual immersed disk image with the realized **finite signed core**. It does not make coreDisk injective, identify prescribed Whitney framing, prove zero framing obstruction, identify an infinite Casson handle, prove DET, or carry out cancellation/Poincare.

## Selected verification evidence

The frozen target hash is `22486b7a7916aba384e97d5e468df8d75adf2c11a84346326c04f10a60ed9cf6`; the pre-proof freeze records 13:25:58 UTC. `FiniteCoreAudit-001` actually exited 0 at 13:32:20 UTC and reports ALL22 across six mathematical modules, eight internal/generated and zero private declarations. Both main and expanded-consumer types are definitionally checked against the exact target. The audit examines the non-exporting environment, permits only propext/Classical.choice/Quot.sound transitively, rejects owned axioms/unsafe/partial/implementedBy, and rejects declarations introduced by the audit itself. All seven accepted module/gate receipts have zero warnings; three failed attempts remain preserved.

This review checked the seven new source/object/receipt/log/snapshot bindings against the immutable author commit, plus the four named direct source/object pins and their first resolution. Exact hashes and paths are in REVIEW.json. The reused FiniteKinkCore entry supplies source/object pins; this review does not invent an original build receipt for that entry or re-certify its entire historical dependency bank. No Lean compilation, whole-bank hashing, dependency rebuild, model launch or mathematical/foreign file edit occurred.

Acceptance is limited to this new semantic delta and the exact visible hypotheses. **Original human Freedman semantic certification remains NOT_REVIEWED.** The full theorem remains incomplete.
