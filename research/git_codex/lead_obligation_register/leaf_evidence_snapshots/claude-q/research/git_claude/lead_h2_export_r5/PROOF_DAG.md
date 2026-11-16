# PROOF DAG — `H2TargetR5 R`

LEAD-CL-H2-EXPORT-R5. **The original theorem is INCOMPLETE. Every leaf below is OPEN.** This is a plan, not evidence. Sizes are estimates
of Lean lines: S under 150, M 150–500, L 500–1500, XL over 1500. "Weaker prover" means a worker model can attempt the leaf from a frozen
statement without design decisions. Freedman line numbers `F:n` as in SPEC.md.

> **Revision 2.1.** The root is now `H2TargetR21 R` (same shape, names with `R21`). Leaf A2 is DECIDED (carved slabs in one fixed
> collar, lead decision R4). A new leaf F1 is added for `middleLevelRegularTarget`, which is outside the root and feeds H3. See the
> section "Revision 2.1" at the end. The tree and table below are otherwise unchanged.

## Root

```
H2TargetR5 R  :=  ∀ O : H1Output R, ∃ B : BlueprintR5 O, classToTailTarget5 B ∧ chunkMorseProvenanceTarget B
```

`BlueprintR5 O` needs, for every i: the legacy `Blueprint` record (chunks, π₁ conditions, tail basis, seven-fold data), and
`PresentationExportR5` for `B_i` and `X_i` (R5.1 triad, smooth realization, collar/slab equivalence, literal marks and incidence).

```
H2TargetR5
├─ A. chunk geometry (per pair of improved frontiers)
│   ├─ A1 cornered chunk                     ← H1Output.neat
│   ├─ A2 slabs as internal collars          ← A1                      [DESIGN-OPEN]
│   ├─ A3 chamfer and rounding: core + push  ← A1, A2
│   └─ A4 smooth realization of the core     ← A3
├─ B. handle structure (per chunk)
│   ├─ B1 π₁ of Y, Y⁺, Q⁺ (van Kampen)       ← H1 invariants 3, 5; A2
│   ├─ B2 relative Morse function, indices 2 and 3 only   ← A3, B1
│   ├─ B3 Morse function to R5.1 triad        ← B2
│   │    ├─ B3a one handle on a sided triad
│   │    └─ B3b induction and regular cuts
│   └─ B4 ChunkMorse                           ← B2, B3
├─ C. algebra of B
│   ├─ C1 H₃(W_n, ∂⁻W_n) free, basis carried by Y   ← H1 invariant 4
│   ├─ C2 kernel basis by handle slides; B          ← B3, C1
│   └─ C3 classToTailTarget5                        ← A2, C1, C2
├─ D. X
│   ├─ D1 Q⁺ and sliding underneath; X = Z \ B      ← A, B, C2
│   └─ D2 π₁ of X and its faces                     ← B1, D1
├─ E. bookkeeping
│   ├─ E1 selected tails, index_eq, ChunkTailProvenance   ← H1Output.provenance
│   ├─ E2 Spec 5 seven-fold data and remaining slabs      ← A2            [DESIGN-OPEN]
│   └─ E3 assembly of Blueprint, exports, BlueprintR5     ← everything
└─ shared with H1: one handle keeps a NeatFrontier (review of H1, R2)
```

## Leaves

| Leaf | Statement (informal) | Source | Size | Weaker prover | Remarks |
|---|---|---|---|---|---|
| A1 | For improved tails `T_m ⊇ T_n` with neat frontiers, `T_m \ int T_n` is a compact smooth 5-manifold with corners; the corners are `Fr ∩ ∂W`. | F:3568–3570 | M | yes | Regular level sets of two `NeatFrontier` functions. Reuses the proof of H1 `neatPieceTarget`. |
| A2 | A slab glued on `V` or `V'` is realized inside the fixed `W U` by a collar reparametrization; `Y⁺`, `Q⁺`, `Z` are subsets of `W U`. | F:3586–3592, 3652–3653 | L | no | DESIGN-OPEN: Diagram 10.7 is missing. Decide first whether slabs are carved or `W U` is reparametrized. `inTailTarget5` and `slabFacesTarget5` depend on this choice. |
| A3 | From a cornered chunk and a choice of `∂⁻`, `∂⁺`: a core with smooth faces, a product side, `face_normal_form`, the three collars, and the isotopy `push` to the opened legacy triad. | review triad R5, S1 | L | partly | A3a: local chamfer and rounding model in a quadrant (pure calculus, M, weaker prover yes). A3b: globalization along collars of the corner loci (L, no). |
| A4 | The core is a smooth codimension-zero embedding: `SmoothRealizationR5`. | F:3557 | M | yes, after A3 | Restriction of the identity of `W U` to a submanifold with corners. Needs the capped charts of `W U`. |
| B1 | π₁(Y) = 0; the three maps into `Y⁺` are zero; isomorphisms for `Y⁺` and `Q⁺`. | F:3639–3662, 3688–3690 | M each (3) | yes | Needs a Seifert–van Kampen statement for unions along trees of components (F:3659–3661). |
| B2 | `(Y⁺, ∂⁻Y⁺)` and `(Q⁺, ∂⁻Q⁺)` have a relative Morse function with critical points of index 2 and 3 only, constant on the faces, a product coordinate on the side. | F:3663, 3712 | XL | no | Classical handle trading (0-, 1-, 4-, 5-handles removed using B1). No Whitney trick is needed in these indices, but it is a large body of Morse theory with a side. Largest leaf. |
| B3a | Attaching one 2- or 3-handle to a sided R5.1 triad away from the side gives an R5.1 triad. | review triad R5, F2, rec. 5 | L | no | The handle instance still owed on R5.1. Corner smoothness only off `Corner k`. |
| B3b | A Morse function as in B2 gives `OneTriad51` with `regular.height` equal to it. | — | L | partly | Induction over critical levels with B3a; `Regular`, `Horizontal`, `SideCollars`. |
| B4 | `ChunkMorse` for the triad of B3. | — | S | yes | Immediate if B3b keeps the height. |
| C1 | `H₃(W_n, ∂⁻W_n; ℤ)` is free of finite rank and a basis is carried by some `Y = W_n \ W_{n+k}`. | F:3633–3636 | L | no | "Only nonzero relative module, so projective, so free": needs the relative chain complex of a handle structure and improvement 4. |
| C2 | Three-handles can be slid so that a subfamily generates the kernel; `B` = all 2-handles with that subfamily; its incidence is zero. | F:3663–3682 | M algebra + L geometry | algebra yes, geometry no | Algebra: a basis of the kernel of a map of free ℤ-modules extends to a basis change by elementary operations. Geometry: a handle slide realizes an elementary operation on the triad. |
| C3 | `classToTailTarget5`: choose `(T, D)`, prove the inclusion bijective on `H₃`, identify classes. | F:3620–3621 | M + M | first half yes | Bijectivity is a collar deformation; `integralRelativeHomologyMap_bijective_of_absolute_and_subspace` and `_comp` exist. The class identification uses `Classes.square`. |
| D1 | Handle structure on `Q⁺`, slide the 3-handles of `Y⁺ \ B` underneath, reorder levels: a 2- and 3-handle structure on `X = Z \ B`. | F:3683–3718 | XL | no | Reuses B2, B3. The "upside down, trivially attached" argument (F:3716–3718). |
| D2 | π₁ isomorphisms for `X` and its faces. | F:3622, 3715–3718 | M | yes | After D1. |
| E1 | `selectedIndex`, `index_eq`, and `ChunkTailProvenance` with `low_unbounded`. | F:3597–3599 | S | yes | Pure bookkeeping on indices of `O.ends.selected` and `O.provenance`. |
| E2 | Spec 5: the seven-fold inclusions and the slabs `S¹…S⁶`. | F:3623–3632, 3720–3745 | L | no | DESIGN-OPEN: needs the vertex labels of Diagram 10.6. Legacy fields `deathSource`, `deathTarget`, `seven`. |
| E3 | Assemble the legacy `Blueprint`, the `Relative23` records, the exports and `BlueprintR5`. | — | M | yes | Typed plumbing once the pieces exist. `imageTriad` and `CollarSlabEquivalence.ofEnd` (COMPILED) are the patterns. |

## Order and risk

1. Decide A2 (slab convention) before anything else. It fixes the legacy chunks and whether the two at-risk Props can be kept.
2. A1, A3a, B4, E1 and the algebra half of C2 can start now from the frozen statements.
3. B2 and D1 are the mathematical bulk. B3a is the next triad-supplier task and unblocks B3b.
4. C1 depends on a handle chain complex that no package has yet.

Total estimate: about 9 000–14 000 lines, of which roughly 3 000 are suitable for weaker provers.

## What would falsify the frozen target

- If the honest legacy chunks cannot be chosen with disjoint faces (D2 of SPEC.md), `CollarSlabEquivalence` must be weakened to allow the
  side to collapse.
- If the relative Morse function of B2 cannot be taken equal to the triad's `regular.height`, `ChunkMorse` must refer to a second function.
- If the core cannot be made smooth at the opened junction inside `W U`, `SmoothRealizationR5` must be restricted to the complement of the
  edges `side ∩ (lower ∪ upper)`.

## Revision 2.1

| Leaf | Statement (informal) | Source | Size | Weaker prover | Remarks |
|---|---|---|---|---|---|
| A2 (decided) | Fix one collar `BoundaryCollar U` of width two from H1 data. Realize every slab of Diagram 10.6 as a `CarvedSlab`; realize "stuck on" by carving and pushing the neighbour off along the collar. Slabs of Diagrams 10.7, 10.8 go into the cores. Output: `slabConventionR21`. | F:3586–3592; review Q4 | L | partly | A2a: the collar exists (collar neighbourhood theorem for `∂W U`, M, weaker prover yes if the capped charts give it). A2b: the push-off map, identity outside the collar (M, yes; the sanity `slab_pushedCore_incidence` is the model). A2c: the slabs of Diagram 10.6 themselves still need the vertex labels (with E2). |
| A2d | `inTailTarget5R21`: `low i ≤ tailIndex i ≤ high i`. | review Q3 scope 1 | S | yes | Bookkeeping with E1, once A2 fixes how far the away-from-infinity slab reaches. |
| A2e | `slabFacesTargetR21`. | Spec 0, 1 | M | no | Needs Diagram 10.6 incidence. |
| R2 | `middle_eq` at time one. | review R2 | S | yes | Part of E3: take `Q.middle := equivalence.middleLevel`. Legacy `Relative23.smooth` must then be given on that set. |
| F1 | `middleLevelRegularTarget`: regular level is a smooth four-piece; transport is an isotopy of embeddings of the middle face; marks transverse there; incidence = signed count. | F:3680–3682; review R5 | L | no | Outside the root; needed by H3. Belongs with B3 (the triad supplier): F1a level sets and transport (M, with B3b), F1b transversality by general position in the level (M), F1c incidence equals intersection number (L; needs the cellular boundary formula for handle chain complexes, shared with C1). The orientation convention for the signs must be fixed first. |

Updated order: A2a, A2b can start now. F1 should be frozen together with B3a, since both are R5.1 supplier work.
Updated estimate: add about 800–1 500 lines for F1; A2 is unchanged in size but no longer blocked on a decision.
