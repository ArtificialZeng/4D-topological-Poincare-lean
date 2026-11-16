# GPL proof DAG — continuation 4, 2026-11-16

Claude leads. All FIVE frozen GPL targets are now author-proved at their exact
closed types. Original theorem INCOMPLETE; no complete native row-4 leaf closed.
GPLRegular and GPLSupported remain unchanged as accepted by the lead.

```text
accepted GP-a / GPLAvoidance → translationAvoidanceTarget_holds
                          └→ freeLoopAvoidanceTarget_holds
accepted GPLSupported → supportedAvoidanceTarget_holds
                     └→ loopAvoidanceTarget_holds

Mathlib compact/open separation + smooth Urysohn
    └─ GPLBump.exists_relative_cutoff [COMPILED]
         ψ=1 on compact bad image, 0≤ψ≤1, compact support disjoint F

Mathlib equal-dimension Sard (Jacobian) restricted to differentiability locus
    └─ GPLDiskRegular.exists_small_regular_on [COMPILED]
         Q(z,w) = β(z)⁻¹ • (g(w)−f(z)), Ω={β≠0}
         └─ cutoff_difference_derivative at an incidence [COMPILED]
              D(g−f_v) = β • DQ
Fermat at a zero of nonnegative β → movedSheet_derivative_at_zero [COMPILED]
    └─ exists_small_cutoff_transverse [COMPILED]
         one arbitrarily small v; handles ALL cutoff transitions

relative cutoff + accepted native_supported_isotopy
    └─ SmallIsotopy H (tsupport ψ) ε + Disjoint (tsupport ψ) F + FixesNear H F
cutoff transversality + sheetTransverse_iff_difference_det
    └─ accepted finite_regular_fiber on compact disk×disk
         └─ GPLDisk.diskTransversalityTarget_holds [COMPILED, EXACT FROZEN TYPE]
              └─ GPLAudit3: all five exact frozen targets [see receipt]
```

## Route and scope

PLAN4.md records why the quantitative C¹-stability module GPLStable is not
needed. Localized Sard treats every nonzero cutoff value directly; Fermat
treats zeros. There is no assumed positive minimum, determinant modulus or
C¹-perturbation bound. This replaces the proposed transition-region estimate
without changing the target. The sole smallness threshold needed for the
ambient family is the accepted norm(v)<1/(L+1), together with norm(v)<ε.
No new definition of transverse incidence or immersion replaces R34.

## Original consumers: which local obstacle is removed

| Leaf | Proved GPL input now available | What remains for the native leaf |
|---|---|---|
| A9.4 a9Target | Relative disk/surface finite transversality, fixing a neighbourhood of the protected surgery circles; supported arc avoidance | Smooth actual cap/seam maps and common chart inputs; paired cap incidences with opposite signs and prescribed group labels. Coordinate finite incidence must be packaged in native R34 records. |
| B4a lemma31MovesTarget | Relative immersed-disk perturbation can preserve a prepared Whitney boundary collar and be transverse to the obstacle; supported clearing arcs | Produce the immersed Whitney filling with prescribed normal/framing data; actual move-model charts, Casson/Whitney moves, and diagonal duals. |
| B4b geometricDualNegligibleTarget | Based-relative local loop avoidance for surjectivity, and relative disk general position with finite incidence for the kernel argument | Smooth/immerse the original continuous null homotopy relative its boundary, produce native chart pieces, globalize, generate the kernel by meridians, and tube into geometric duals. No global π₁ theorem is proved here. |
| B8c collarCorrectionTarget | Same relative disk and loop/arc statements, now with all prepared protected sets allowed in a chart | Native collar maps and support localization; compatibility with BOTH end circles, prior annuli and duals; sequential geometric construction and diagonalization. |
| B9 triangularStageTarget | Relative disk general position, finite sheet-pair incidence, and supported Norman-arc avoidance | Gluing and smoothing actual disks, chart/normal data, Norman operations, word cancellations, framing/Euler classes and neighbourhood assembly. |
| B10/B10′ addendum targets | Reusable relative disk/loop/arc chart statements in the chosen exterior | Native Theorem 3.2/Addendum induction, chart pieces, finite-cover control and transfer of negligibility to the original carrier. |

The shared coordinate existence obstacle is removed. General multi-chart
consumer application, continuous-to-immersed disk production and the original
row-4 geometry remain explicit obligations. No new dispatch or priority change.

## Bounded successor suitable for a weaker prover

REPORT.md gives an exact self-contained statement constructing
R34.FiniteIntersections from a finite set of actual incidence pairs and
pointwise R34.TransverseAt data, with enumeration hints (estimated 40–70 lines).
It is an available bounded bridge, not a new assumption or a proof claim.
All new source sizes and official receipts are in VERIFICATION3.json.

Historical DAGs are preserved as PROOF_DAG.initial.md and
PROOF_DAG.continuation3.md. Their earlier OPEN disk status is superseded here.
