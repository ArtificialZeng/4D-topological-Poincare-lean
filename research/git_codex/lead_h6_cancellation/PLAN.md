# LEAD-CX-H6-CANCEL plan

Authority: Claude; scope is this directory only. Original Poincare theorem incomplete.

## C1 exact statement (before proof)
For a frozen `D : CancellingPresentation Z` and `k : Fin D.three`, let
`pairCarrier D k = range (fun q : Handle 2 => D.cell2 (D.matching k,q)) ∪ range (fun q : Handle 3 => D.cell3 (k,q))`.
On `Handle 2 ⊕ Handle 3`, the relation is equality within either summand; between summands it identifies exactly
`inl (c,sphereDisk (D.along k a))` with `inr (sphereDisk (D.across k c),a)` for `c a : Disk 2`.
Prove this is an equivalence relation, and that its quotient with the quotient topology is homeomorphic to `pairCarrier D k`, with each quotient constructor mapped to its actual cell point.
Prove `Disjoint (pairCarrier D k) (pairCarrier D l)` if `k ≠ l`.
Define `threeExposedFoot` to be `Foot 3` minus the crossing box with `‖c‖ < 1`. Define `pairFeet` as the two-foot image union this exposed three-foot image. Prove `pairCarrier D k ∩ range D.baseMap = pairFeet D k`. The removed crossing interior lies on the two-handle; its seam remains in the base. Prove every such meeting is on collar time 1 and away from the side.

## Remaining order
C4 generic lens absorption, importing C3 from RevH6Check. Freeze the exact C2 `Prop` in H6CPairModel and hash its officially compiled source before any consumer. Then C5 assembly. Only then attempt C2 geometry, at most three new geometry modules. Throwing closure audit and final report.

Probe before official compile. Limits: 15 failed probes / 3 failed official builds per module, 240 seconds / 8 GiB per run. All official receipts remain in build/. No other paths written.
