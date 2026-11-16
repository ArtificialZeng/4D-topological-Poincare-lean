# Current correction — continuation 4, 2026-11-16

GPLDisk-001 proves the exact frozen diskTransversalityTarget. Together with
the accepted earlier modules, all five frozen GPL targets now have proofs.
The proof treats the transition region by localized Sard for the cutoff-
normalized difference map; no C¹ stability margin or new hypothesis is used.
Compact support is disjoint F and fixes an open neighbourhood of F in both
directions at every time. Finite ALL-incidence sets follow from the accepted
inverse-function/compactness lemma. See PLAN4.md and the current REPORT/DAG.
The original native row-4 geometry and original theorem remain INCOMPLETE.
All older status paragraphs below are historical; no frozen Lean file changed.

---

# Current correction — continuation 3, 2026-11-16

The historical specification below is retained as design provenance.
Equal-dimension Sard IS in Mathlib.MeasureTheory.Function.Jacobian; the lead
identified it and GPLRegular is now accepted by AcceptGPLRegular. The claim
below that no such theorem was available is superseded.
GPLSupported-001 proves the exact frozen supportedAvoidanceTarget and based-
relative loopAvoidanceTarget, with no GP-b import or environment change.
Native inverse-function/implicit-function machinery supplies joint smoothness
and explicit norm(v)<1/(L+1); ψ is one near the compact piece and compactly
supported inside the chosen chart ball. See current PROOF_DAG.md and REPORT.md.
The fully relative disk target and native multi-chart consumer applications
remain OPEN. No frozen Lean statement was changed.

---

# GPL specification — LEAD-CX-GP-DESIGN

2026-11-14. Claude leads. This scope changes no row-4 statement. The original
theorem is INCOMPLETE. PROVED below means local author compilation, not acceptance.
F:n denotes OCR lines in the supplied Freedman 1982 text. Consumer names refer to
`lead_row4_design/source/R4DStatements.lean` and its SPEC §§1.1–1.7.

## Common mathematical contract

Work in the smooth regular interior of the given four-dimensional stage or its
specified containing manifold, with the SAME oriented charts as the consumer's
`IntersectionAmbient`. Boundary means the actual attaching boundary/collar, not
the boundary of a convenient replacement disk. Compact disks have smooth
extensions across their boundaries. Smooth immersed sheets have injective real
derivative on the specified parameter subsets. A topological continuous null
homotopy is NOT such a sheet; relative smooth approximation and relative
immersion production are separate requirements.

The two dimension counts have different consequences:

* A differentiable arc versus a differentiable two-dimensional piece has bad
  translations of Hausdorff dimension at most 3 in dimension 4. A countable union
  has the SAME bound. Thus arbitrarily small good translations exist (GP-a).
* Two immersed disks have parameter product dimension 4. The image estimate is
  only `dimH ≤ 4`; it gives neither a dense complement nor regular values.
  Transverse intersections require regular values of the DIFFERENCE map. They
  are allowed, and generally cannot be removed. A Sard/regular-value theorem,
  with a relative perturbation argument, is a NEW dependency here.

A single ambient isotopy moves ONLY the chosen map; the obstacles stay fixed.
Moving both together preserves their intersections. Such an isotopy preserves
rank and all self-coincidences of the chosen map, so it cannot turn an arbitrary
smooth map/null homotopy into an immersion or eliminate triple self-points.

## Exact requirements by consumer (ARGUED specifications, not new proofs)

| Leaf | Required input/output of the GP step | Relative boundary and support | What GP does not supply |
|---|---|---|---|
| A9.4 `a9Target` | On the two surgery caps and seams, first produce smooth immersed disk patches; put them transverse to each extended core, avoid the finite double-point values of the old cores, and obtain a finite ledger of ALL sheet-pair incidences. Dimensions 2+2=4 (transverse points), 2+0<4 (avoid singular values), 1+2<4 (seam arcs). Use the existing `R2.TransverseAt`, then `FiniteIntersections`, for those SAME surfaces/charts. | Fix an open neighbourhood of the surgery attaching circles and distinguished original transverse point; support in finitely many compact balls in `T₃−C₁₋₂`, away from stage boundary. Already transverse collar data is required where fixed. | Smoothing the seams; two parallel caps with paired `(z,0),(z,1)` intersections, opposite signs and the specific dual-generator label difference. Independent generic perturbations do NOT give those pairings. |
| B4a `lemma31MovesTarget` | A null Whitney circle with a prescribed normal boundary collar needs a smooth immersed filling disk, with finite normal self-crossings, transverse to the finitely many core/dual sheets, missing their double-point values. Dimensions 2+2=4; the subsequent clearing arcs use 1+2<4. | Fix the entire prescribed Whitney boundary collar, including its corner/normal data. Compact support in the actual exterior `T₃−nbd(C₁₋₂)`; preserve the off-compact equality of proper cores. | Relative smoothing/immersion of a continuous filling; Whitney framing; model neighbourhood chart; singular Whitney/Casson moves; diagonal geometric duals. |
| B4b `geometricDualNegligibleTarget` | Surjectivity: a based loop and paths can be homotoped into the complement of the SAME compact finite smooth 2-complex (edges/vertices included via lower-dimensional parametrizations). Dimensions 1+2<4. Injectivity: an existing disk null homotopy relative its boundary becomes a smooth immersed disk transverse to every core sheet, misses double-point values, with a finite incidence ledger, dimensions 2+2=4. | Fix an open neighbourhood of the base point for loops; fix a collar of the disk boundary, already in the complement. Compact support in the exterior. | Smooth approximation of arbitrary continuous loops/disks; subdivision into chart pieces; kernel normal generation by meridians; tubing into duals; path connectedness for arbitrary inputs. |
| B8c `collarCorrectionTarget` | The collar versions of A9.4/B4a/B4b, sequentially for each annulus, transverse disk/surface intersections and arcs missing the already installed 2-complex. All sheet pairs use one common ambient chart at each incidence. | Fix neighbourhoods of BOTH annulus end circles/port collars and the earlier protected pieces. Each compact support is disjoint from those protected pieces. | The annulus and torus input geometry, controlled smoothing, preservation of old dual incidences, and the diagonalization in row-4 SPEC finding 3. |
| B9 `triangularStageTarget` | F:1379–1440: after gluing the collar annuli and fifth-stage cores, smooth immersed disk approximations and the Norman-tubing arcs must be in general position. Disk sheets transverse (2+2=4), tubing arcs avoid all other sheets (1+2<4), finite double-point values avoided. Repeat for triangular null-homotopy disks. | Fix neighbourhoods of the attaching circles on the actual `∂T₄`, all persistent collars and lower `C₁₋₃`. Supports compact in `T₅−T₄` or in the specified last collar. | The gluing, Norman operation, word cancellations, relative Euler class, parity or zero framing. These remain open even given GP. |
| B10 `addendumFiveTarget` (also B10′) | F:1195–1202,1453–1456: the inductive Theorem 3.2/Addendum construction needs its relative disk-versus-spine and loop-versus-spine steps inside the specified `V−C₁` (B10′: `T₆−nbd(C₁₋₂)`). Same dimensions and finite-incidence requirement as B4. | Keep the existing upper-tower attaching data, the lower agreed stages and exterior boundary on neighbourhoods. Compact supports in the stated exterior. | Theorem 3.2 induction and transfer of negligibility to the original stage. No independent GP assertion closes this leaf. |

## Reuse and new work

Read suppliers' REPORT/HANDOFF before source. GP-a is
`ActualArcAnnulusBadDifferenceProof.family` (author proof `110cc9b61`): arbitrary
sets, `DifferentiableOn`, countable indices, one small vector, endpoints included.
The new `GPL.translationAvoidanceTarget` packages this as avoidance of the UNION
of all parameter pieces, with the uniform `dimH ≤ 3` bound.

`ActualSupportedCutoffIsotopy.compactIsotopyAvoidanceTarget_holds`
(`eb97d202e`) supplies the shell-separation argument, a smooth cutoff, genuinely
jointly smooth forward/inverse families, terminal stationarity and compact
support. Inputs are FINITE compact differentiable parameter pieces and
localization of all old intersections in `ball c r`, where `0<r<R`.
`GPL.supportedAvoidanceTarget` records the resulting actual isotopy with uniform
forward AND inverse displacement less than ε at every real time, plus a fixed
open neighbourhood of any protected set disjoint from `closedBall c R`.
`GPL.loopAvoidanceTarget` specializes to `Icc 0 1`, equal endpoints, and base point
outside that closed ball. It is a based homotopy in the ambient space; intermediate
loops may meet the obstacle. Only the terminal loop must avoid it.

The quotient chart extension (`cd351e59a`), chart isotopy (`ba6b9c38b`) and
`ActualFiniteChartAvoidingIsotopy.finiteChartAvoidanceTarget_holds` (`9fa54d4a3`)
already transport this operation onto the SAME finite kinky-handle quotient,
fixing its WHOLE physical boundary. This is one chosen chart, with finitely many
pieces, not an induction over a finite cover. A finite cover requires compact
subdivision, overlap bookkeeping, and preservation of previously gained
avoidance by quantitative margins; final maps must be reexpressed in later
charts before reapplying GP-a. Those producers are NOT inputs silently supplied
by the word "compact". Native chart-piece producers were explicitly MISSING in
the supported-avoiding-isotopy review. No chart globalization is proved here.

## Freeze and boundedness decision

`GPLStatements` freezes explicit coordinate statements in `E=ℂ×ℂ`:
translation avoidance; supported finite-family avoidance; based loop avoidance;
and an OPEN relative disk-transversality target. A disk is literally
`closedBall (0:ℂ) 1` with a globally smooth extension. The disk target assumes
immersions and finite normal crossings of the obstacle, never an arbitrary
continuous null homotopy. Its determinant is exactly the coprod of the real
sheet derivatives used by `R34IntersectionDefs`; producing actual
`R2.ImmersedSurface`/`FiniteIntersections` records on native stages remains an
explicit bridge. Fixed-set data includes a neighbourhood on which all existing
incidences are already transverse. This avoids the false relative statement
that fixes a nontransverse boundary intersection.

Estimated NEW proof sizes: union avoidance 40–80 lines; support/relative
extraction 80–160; based loop 40–80; coordinate-to-native chart bridge 150–350
given actual chart/subdivision data. These bounded proofs fit the 800-line cap.
For relative Sard and arbitrary continuous-to-immersed-disk production there is
NO defensible ≤400-line proof plan with the available suppliers. Finite-cover
globalization is likewise not yet bounded by 400. The disk statement is frozen
as an explicitly OPEN requirement for the lead, not certified as a bounded leaf.
This is a design obstruction to the full requested layer, not a replacement of
any frozen row-4 target by a weaker assertion.

## Execution status and supplier blocker

The first combined statement probe (003) could not import CutoffIsotopyMain:
its transitive import DifferentialGeometry.Topology.Diffeomorph.Perturbation
resolves to a missing olean in a read-only supplier overlay. No environment
change, copied dependency object, installation or rebuild was attempted.
The official freeze therefore imports only available GP-a and R34.
The full supported and based-relative statements remain OPEN definitions.

The added freeLoopAvoidanceTarget is an explicitly weaker, separately named
analytic result: countably many differentiable obstacle pieces, one translation,
jointly continuous homotopy on [0,1]², closed endpoints at all times and uniform
ε displacement. Its base point moves, and it has no compact ambient support.
It does not replace the supported/based-relative target or any frozen consumer.
GPLAvoidance-001 exit 0 proves this and translationAvoidanceTarget.
The support extraction estimates above remain conditional planning estimates.
