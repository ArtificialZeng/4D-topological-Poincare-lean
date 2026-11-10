# Proof DAG after the H10B statement freeze

2026-11-11. Status: REVIEW READY, not a proof of Theorem8.1. Arrows below denote proposed proof consumption, not existing implication theorems. Estimates are engineering ranges of new Lean source, not completion percentages or promises. Module splitting must retain the 240s/8GiB caps.

## 1. Existing endpoints and this packet

The actual proved compact endpoint is `Poincare4D.IdealDesign.idealAssembly_holds : idealAssemblyTarget` (`ideal_step_three/source/IdealAssembly.lean:71`). It is conditional on the star-like hole-image input. Step1, Step2, core support, separated disk-family construction, and the flat/star-like shrinking tools are existing suppliers. The complete `idealStepThreeTarget` remains an explicit premise in the reduction; this packet makes no status claim beyond the lead's (E′)/(C′) acceptance.

Phase1's c1 (`idealAmbientRelationTarget`) and c2 (`idealAmbientLocalizationTarget`) remain UNPROVED premises. Their source bytes were read, their prepared objects imported, and their review scope was not read. They must be proved/accepted independently. c1 identifies the relation and exterior; c2 supplies global Ambient majorant approximation conditional on Step3.

This packet proves only:

- `chart_injective`, `continuous_chart`, `isOpenMap_chart`, `chart_range` and explicit polar inverse laws;
- nonempty chart domain/image and central cell;
- central-cell disjointness from tube images, the attaching collar and closed protected collar;
- the cover by annulus, central cell and large base collar;
- `typeIII_exact_element`: taking the full equivalence closure does not enlarge the central cell.

The three source modules frozen for definition/statement review are `IdealHandleModel`, `IdealHandleDecomposition`, `IdealHandleTargets`. The two sanity modules contain proofs only of elementary geometry/relation checks. The audit enumerates every declaration in all five modules through `env.header.moduleData[i]!.constNames`, including generated/private ones, and checks safety and transitive standard-three axioms.

## 2. Ideal model dependency graph

```mermaid
flowchart TD
  Core[Proved conditional compact assembly] --> C2[c2: Ambient localization OPEN]
  S3[Step3 explicit premise] --> C2
  C1[c1: Ambient relation OPEN] --> QT[Handle quotient topology OPEN]
  Sat[Annular saturation OPEN] --> QT
  Geo[Proved chart and central relation sanity] --> QT
  C2 --> R[Majorant restriction to annulus OPEN]
  Sat --> R
  Man[Ambient manifold packaging OPEN] --> R
  MSP[Relative manifold majorant restriction OPEN] --> R
  QT --> T[Transport annular approximation OPEN]
  R --> T
  Tr[Majorant transport calculus OPEN] --> T
  T --> G[Annulus plus untouched collar OPEN]
  QT --> G
  Glue[Buffered collar gluing OPEN] --> G
  G --> Comp[Complete across central fibre OPEN]
  Flat[Explicit product cell flatness OPEN] --> Comp
  Cell[Single flat-cell completion principle OPEN] --> Comp
  Comp --> Rec[Ideal Theorem81 OPEN]
  QT --> Rec
  Rec --> Actual[Actual heightwise marked comparison STILL MISSING]
  Actual --> Common[Actual alpha/beta common quotient STILL MISSING]
  Common --> Consumer[RelativeOpenStandard for supplied actual placement]
```

The reduction target is a proposition encoding the first portion of this proposed graph. It is NOT itself proved. Some premises overlap by design: quotient-topology geometry can use annular saturation and existing explicit definitions even though it is packaged as one independently reviewed target taking c1. c2, the named new facts and Step3 are all still explicit inputs to `idealTheorem81ReductionTarget`.

## 3. New obligations and realistic sizes

| Frozen named statement | Intended proof and exact reusable inputs | Estimate / risk |
|---|---|---|
| `annularSaturationTarget` | Wh points have one Cantor height, recovered from arbitrarily short padded cells; holes have heights in closed gaps inside (0,1); disk heights lie within less than one gap width of their gap. Combine `height_near_gap`, gap endpoint inequalities, spatial core support and `Relation.EqvGen` induction. | 250–550 lines, 2–3 modules. Finite-stage padded cells alone are insufficient. |
| `typeIIIFlatTarget` | Identify ℂ² with ℝ⁴; use the radial homeomorphism between a round 4-ball and the product of radius-3 and radius-1 disks, extending to an open neighborhood inside H. Existing `IsFlatFourCell.nonempty_starLikeChart` then applies. | 150–350 lines, 1–2 modules. Must prove a full open Euclidean chart, not just abstract contractibility. |
| `ambientManifoldTarget` | Circle's local angular charts, `angleH`, products and second countability. | 80–200 lines, 1 module. No manifold claim about a quotient is an assumption. |
| `handleQuotientTopologyTarget` | Establish restricted relation under J; use saturation and quotient uniqueness for the annular diagram. Construct metrizable proper completion by the explicit compact central cell and identity collar. Prove relation closedness/upper semicontinuity at the inner seam and local compactness; `typeIII_exact_element` already gives the central class algebra. c1 supplies the singleton exterior; compact quotient existence and closed-relation tools are reusable. | 650–1400 lines, 4–7 modules. Metrizability/properness at the seam are substantive; no homeomorphism H→full quotient may be assumed. |
| `majorantOpenRestrictionTarget` | Manifold MSP with the relative corollary: proper global ABH restricted to an open saturated set is ABH; the fixed closed set has singleton fibres. Source is boundaryless; Y is homeomorphic to it by the supplied global approximation. | At least 1000–3000 lines if the general MSP route is chosen; possibly a substantially larger dependency on homeomorphism-group deformation. No complete supplier located in the bounded shrinking-source search. Treat this as a deep tool, not one-line localization. |
| `majorantTransportTarget` | Continuous positive minorants control source reparametrization and target-homeomorphism error. Use metric paracompactness/locally compact error selection. | 150–400 lines, 1–3 modules. An arbitrary homeomorphism need not be uniformly continuous. |
| `annularCollarGluingTarget` | On the explicit punctured handle the annular image and singleton base collar are open and cover; use buffered relative adjustment so approximants agree in a smaller collar before pasting. The target asks only for this geometry. | 350–850 lines, 2–5 modules. Cannot simply paste unrelated approximants on an overlap. |
| `singleFlatCellCompletionTarget` | Choose punctured approximants with error tending to zero at the removed target point; extend by sending the full cell to that point. Check continuity/properness, then approximate the map with one flat-cell fibre relative to the protected set. `nearHomeomorphismRel_of_single_flatFourCell` exists only in compact constant-error form, so local compact-neighborhood reduction is required. | 450–950 lines, 3–5 modules. Control both the removed-cell end and ordinary noncompact escape. |
| `idealTheorem81ReductionTarget` | Unpack admissibility, choose a c2 Ambient quotient, apply the named facts, transfer coordinate/quotient diagrams, glue, complete, and use quotient uniqueness for the canonical clause. | 180–400 lines, 1–3 modules after all suppliers exist. No construction of the actual Casson model is included. |

These ranges do not include proving c1/c2, Step3 (M), or a general Edwards–Kirby library. The direct MSP route follows Freedman pp.420–421 and invokes the deformation theorem there. Footnote14 explicitly allows careful application-specific replacements. After review, the lead can replace a general MSP proof by a narrower direct annular shrinking argument, provided the exact ideal consumer is met and any target revision is independently reviewed. This document neither mandates a new torus-trick lane nor assumes one for free.

The relative set for the first restriction is `coreUᶜ`, closed by `isOpen_coreU`; c1 makes its fibres singleton. Use c2 with extra relative set empty. Under J, `protectedCollar` has spatial norm ≥7/2 and hence lies in that fixed exterior. The punctured handle is handled through the collar-specific gluing statement; it is not passed to a theorem for boundaryless manifolds.

## 4. The separate actual-design branch comparison

The adapter's `treeDesign T` is the repeated-one-tree special case. General `IsPathDesign` allows branch variation. Freedman's S(Q) supplies an ordered six-stage package at each binary word, with sibling endpoint reembeddings and common-prefix coherence. A future comparison must preserve these indices and height/end topology, Wh classes, disks/holes, central-cell completion, deleted outer boundary and the actual attaching/collar framing. The existing actual root family and the ideal I2 adapter give only the corresponding one-tree 3D root/end statements.

Expected work: at least 1500–4000 lines in multiple independently reviewed pieces AFTER geometric S(Q), actual disks and the relevant quotient maps are formalized. The missing actual geometric producers may dominate this estimate; no credible finite estimate for them follows from a count of adapter lemmas. No claim of a ready four-dimensional transfer theorem is made.

The eventual target consumer is `RelativeOpenStandard P` of the new threading contract, including its whole prescribed collar equation. α recognition and β recognition must refer to the same actual common quotient and markings. The elementary `chosenHandleOfRelative` transport then uses the supplied recognition; it does not prove it. The source specification records all relevant paths and line references.

## 5. Review order and stop

First verify the coordinate/end convention and collar buffer; next verify that the relation really models all intended ideal classes at both radial ends; then verify the new topological premises and the actual-consumer scope. In particular review the central quotient topology, relative MSP hypotheses, and completion principle mathematically, not from elaboration success. No proof of any target in `IdealHandleTargets` has been started in this phase.
