# PROOF_DAG — row 4 (Freedman Theorems 4.1–4.4), to leaves

Names are in `Poincare4D.Row4Design` (`source/R4DStatements.lean`, frozen, `STATEMENT_FREEZE.sha256`) unless prefixed.
Sizes are ARGUED estimates of substantive Lean lines: S ≤ 300, M ≤ 1500, L more. "Codex" = a worker given the frozen
statement and the route below; "DeepSeek" = Mathlib-level only. Nothing marked OPEN has a proof anywhere.

## 1. Done in this scope (COMPILED, official receipts in `build/`, audited by `R4DAudit-001`)

| Node | Theorem (`R4DAssembly`) | Type | Lines |
|---|---|---|---|
| A9b | `sum_single_paired_none`, `sum_single_paired_some`, `pairing_of_whitneyPaired`, `Row3WhitneyDual.toOutput` | Freedman's paired form ⇒ `R2.Row3AlgebraicDualOutput` (group-ring Kronecker pairing) | 70 |
| π₁ | `map_comp_apply`, `map_comp_bijective` | functoriality of `FundamentalGroup.map` on elements | 15 |
| pin | `spines_ext`, `pinned_spines`, `lowNonterminal`, `RestrictedTower.pin` | `BlockPin G → G.spines = SpinesR3Assembly.finiteSpines T m` | 30 |
| comp | `compInternal`, `compInternal_agreement`, `compInternal_nullity`, `castTorus_trans`, `castTorus_symm` | `U ⊂ T ⊂ Q` is an `InternalTower`; agreement and nullity compose | 50 |
| strong | `theorem41Target_of_strong … theorem44Target_of_strong`, `cleanCollarTarget_of_strong`, `embeddedShadowTarget_of_strong` | strong ⇒ frozen revision-2 target | 30 |
| B4 | `lemma31_of_parts` | B4a ∧ B4b ⇒ B4 | 5 |
| B6 | `negligible_of_three`, `theorem41Strong_of`, `theorem41Target_of` | `a9Target → lemma31Target → towerNeighbourhoodTarget → R2.theorem41Target`; uses the PROVED `R2.r2_lowSpinePi1Target_holds` | 40 |
| B7 | `theorem42Strong_of`, `theorem42Target_of` | `theorem41Strong → subTowerTarget → graftTarget → graftPi1Target → R2.theorem42Target` | 20 |
| B8 | `cleanCollarTarget_of`, `cleanCollarStrong_of`, `collarChain_zero`, `collarChainTarget_of` | `R2.embeddedShadowTarget → collarCorrectionTarget → R2.cleanCollarTarget`; chain by induction | 50 |
| B11 | `theorem43Strong_of`, `theorem43Target_of` | `restrictTowerTarget → collarChainTarget → triangularStageTarget → addendumFiveTarget → R2.theorem43Target`; nullity DERIVED | 20 |
| B12 | `theorem44Strong_of`, `theorem44Target_of` | `theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget → R2.theorem44Target` | 15 |
| all | `row4_of_leaves` | the 14 leaves below ⇒ all six frozen revision-2 row-4 targets | 15 |

Only B6 and A9b carry mathematics (three composed `π₁` isomorphisms; the involution sum). B7, B11, B12 are logic over
the frozen leaves plus one derived clause. This is a reduction of the row, not progress on its geometry.

## 2. The DAG

```
row 3 r2 (PROVED: L4.1a, L4.1b)            row 3 r2 (OPEN: Row3Geometry)
        │                                         │
        │                         A9 a9Target ────┤ (A9.1–A9.4)
        │                              │ A9b ✔
        │        B4a lemma31Moves ─┐   │
        │        B4b geomDualNegl ─┴─ B4 ✔(assembly)      B5 towerNeighbourhood
        └──────────────┬───────────────┴──────────────────────┘
                       B6 ✔ theorem41Strong ⇒ R2.theorem41Target
                       │
   B7a subTower ── B7b graft ── B7c graftPi1
                       │
                       B7 ✔ theorem42Strong ⇒ R2.theorem42Target
                       │ (route of B8s re-runs B7 with supports)
   B8s embeddedShadowStrong ── B8c collarCorrection
                       │
                       ✔ cleanCollarStrong ⇒ R2.cleanCollarTarget, R2.embeddedShadowTarget
                       │
   B8 collarChainStep ─┴─ ✔ collarChainTarget          B8a restrictTower
                       │                                   │
                       B9 triangularStage ── B10 addendumFive
                       │
                       B11 ✔ theorem43Strong ⇒ R2.theorem43Target
                       │
   B7a, B7b ───────────┴── B10′ addendumSeven
                       │
                       B12 ✔ theorem44Strong ⇒ R2.theorem44Target      → row 5
   terminalRow4Reduction (separate, OPEN, route DESIGN-OPEN)
```

## 3. Leaves (all OPEN)

| Leaf | Frozen statement | Route (Freedman) | Suppliers to read first | Size | Who |
|---|---|---|---|---|---|
| A9.1 | `R2.torusTransverseOnceTarget` (rev 2) | proper plane parametrization of core ∪ cylinder; transverse single point with `τ₂` | `R3v2GeometryTopology`, `R3v2GeometryCharts`, `ThreeStageMeridian.coreCircle_face` | M–L | Codex, after the lead decides how `ArbitraryFinite.finitePair` gets a derivative (row-3 r2 blocker). Not DeepSeek |
| A9.2–4 | `a9Target` | compatible charts; normal crossings of the standard kinky core; smooth the two seams of `TorusCompression.sphere`; pairs `(z,0),(z,1)`, labels differ by the dual generator, null by `Row3Output.dualCap`; then `Row3WhitneyDual` | `TorusCompression.sphere`, `Row3Output`, A9b | L | Codex in three tasks (charts / crossings / surgery). The last needs a transversality (general position) lemma for a disk against a surface: NOT in the library; DESIGN-OPEN below this line |
| B4a | `lemma31MovesTarget` | induction on the number of pairs; Whitney disk from the null Whitney circle; Casson moves clear `int Δ ∩ f`; Whitney move of `x` across `Δ`; then diagonalize the duals (SPEC finding 3) | `ConnectedWhitneyMove.*`, `ActualNormalCassonMove.*` (model), rev-1 node B2 (chart onto the model) | L | NOT READY. Missing below it: (i) immersed general-position disks from null homotopies, (ii) the chart B2, (iii) the Whitney move of an immersed sphere across a singular disk. Each is a design task |
| B4b | `geometricDualNegligibleTarget` | surjectivity: loops miss a 2-complex; injectivity: a null homotopy meets the cores in points, each removed by tubing into the dual | `GeometricDualMeridian.loop_nullhomotopic`, `tubeMeridian_last_kills`; rev-1 A8 (`CylinderSphere ≃ₜ Sphere`) | L | NOT READY: needs transversality of maps of disks to immersed surfaces |
| B5 | `towerNeighbourhoodTarget` | SPEC §1.3, B5.1–B5.5 | `KinkyPlumbing.closedRealization`, `ThreeStageSmoothAtlas.blockMap`, `PlacementSuppliersR3.correctedCalibration`, `SmoothStage.block_charts` | L | NOT READY: B5.2 (tubular neighbourhood of an immersed disk with normal crossings = kinky handle, smoothly) has no library precedent. Largest risk of the row |
| B7a | `subTowerTarget` | sub-tree above a root port; its stage is the union of the blocks above the port | `nodeBlock`, `stageSet`, `LevelTree.children`, `SpinesR3Assembly.finiteSpines` | M (tree combinatorics S–M, homeomorphism M, `SmoothStage` of the sub-tower M) | Codex: tree and topological part are plan-ready. The `SmoothStage` part depends on how `SmoothStage` is produced at all (no inhabitant known) |
| B7b | `graftTarget` | thin the root block, glue the reembedded sub-towers | B7a, row-1 prefix-quotient comparison | M–L | Codex after B7a |
| B7c | `graftPi1Target` | F:1329–1337: conclusion 3 from Lemma 4.1; `α₂ = [α₁,γ⁻¹α₁γ]` | `TorusCommutator` scope, `R2.CommonWordSystem` | L | NOT READY: the word system `{X} ∪ {Y}` is not realized (review, OPEN) |
| B8a | `restrictTowerTarget` | sub-stage with rounded corners | `stageMap`, `SmoothStage` | M | Codex once a `SmoothStage` producer exists |
| B8s | `embeddedShadowStrong` | F:1354–1367; re-run B7 keeping `MovedCores.support` | `BlockSpine.cylinder`, `collapse` | L | NOT READY (needs B4a's output shape inside B7) |
| B8c | `collarCorrectionTarget` | F:1369–1378: collar versions of A9 and B4, sequentially, then finding 3 | A9b, B4a/B4b patterns | L | NOT READY (same missing layer as B4a/B4b) |
| B8 step | `collarChainStepTarget` | one more Theorem 4.2 inside `T^{w+1}`, shadows at the next level | B8s, B8c, `compInternal` | L | NOT READY |
| B9 | `triangularStageTarget` | F:1379–1471 | — | L | NOT READY; B9.3 (framing, relative Euler class) has no library object: DESIGN-OPEN |
| B10 | `addendumFiveTarget` | F:1453–1456, F:1195–1202 | — | L | NOT READY: the inductive step of Theorem 3.2 is not formalized |
| B10′ | `addendumSevenTarget` | F:1472–1482 | `secondMeridianFilling`, `complementStageMap` | L | NOT READY (same) |
| T | `terminalRow4Reduction` | SPEC §1.8 | `zeroInternal*` | DESIGN-OPEN | nobody yet |

Ready for a weaker prover today: the tree and topological half of **B7a** (Codex), and nothing else below row 4's
line. DeepSeek-level (Mathlib only) tasks that would help several leaves: (d1) a homotopy equivalence induces a
bijection of `FundamentalGroup.map` at every base point; (d2) `PathConnectedSpace` transfers along a homotopy
equivalence; (d3) rev-1 A8 `CylinderSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## 4. Order that removes risk fastest (ARGUED)

1. **B5.2** as a design task (is a plumbed tubular neighbourhood of an immersed disk a `Block` with `block_charts`?). If the
   answer needs a change of `SmoothStage`, every statement here that mentions `Reembedding` is affected.
2. A general-position layer (disk vs. immersed surface, loop vs. 2-complex): shared by A9.4, B4a, B4b, B8c, B9, B10.
   Without it none of them can start. This is the layer revision 1 asked for; `R34IntersectionDefs` supplies the
   DEFINITIONS (transverse points, signs, labels), no existence theorem.
3. B7a (independent, mostly combinatorial), then B7b.
4. Only then B4a.

## 5. Known weak points of the frozen statements (ARGUED; a prover who hits one must report, not patch)

- `SubTower.spine_eq`, `SubTower.root_eq`: I believe them for the accepted carrier (the root connecting cylinder meets
  the first-level block only in the attaching circle, which lies in the first-level core); not checked.
- `CollarChain.port`: persistence of the original fifth-stage ports through the chain is my reading of F:1363–1365.
- `collarChainStepTarget` takes an ARBITRARY chain. Freedman's step uses how the previous towers were built (supports
  of Casson moves). If the chain record is too weak for the step, add fields to `CollarChain` (new freeze), do not
  strengthen the step.
- `triangularStageTarget` is given a chain with `collarCount Q + 1` collars (indices `0..w`); Freedman uses `w` collars
  and a region he calls `C_{w+1}` (F:1437). One collar too many is harmless for the statement; noted.
- `TriangularStage` may be too weak for `addendumFiveTarget`'s negligibility in `T₅⁰` (SPEC §1.6).
- Non-vacuity: no inhabitant of `GeometricTower Q m` with `BlockPin` is known in the library (revision-2 report), so
  every `∀ G` statement here, proved or not, is so far untested on an example. `R4DSanity` tests only the algebra,
  `rootPortOf`, `compInternal` and the rejection of the identity as a negligible reembedding.
