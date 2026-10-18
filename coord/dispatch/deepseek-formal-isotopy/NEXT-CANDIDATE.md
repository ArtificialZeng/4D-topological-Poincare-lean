# DS027 candidate: actual formal pullback by the supported source isotopy

Root review / declaration smoke pending; this file does not dispatch a worker or claim a proved theorem. The scope is one new formal-datum consumer of DS026, not another isotopy, differential, simplicial-set, or comparison theorem.

## Exact first target

Use the existing namespace `LashofFormalSpatialGerms` and its literal types. Let `E` be the microbundle model with `[TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]`; let `P,M,Q` have their original topologies and `[ChartedSpace E M] [ChartedSpace E Q]`. Put `I := unitInterval`. No compactness, metrizability, or injectivity assumption on P is needed.

Inputs:

```lean
(X C K : Set M)
(F : FormalRepresentative (E := E) P M Q X)
(hCU : C ⊆ F.domain) (hKC : K ⊆ C)
(Ht : I → M ≃ₜ M)
(hcont : Continuous (fun z : I × M => Ht z.1 z.2))
(h0 : Ht 0 = Homeomorph.refl M)
(hC : ∀ t, Ht t '' C = C)
(hfix : ∀ t x, x ∉ K → Ht t x = x)
```

These are geometric inputs to a reusable consumer, not a supplied formal lift or realization. The DS026 terminal below discharges the isotopy inputs from the original cell data. `IsCompact K` and inverse joint continuity are available from DS026 but not necessary for this first construction.

**First prove the actual domain statement** `∀ t x, x ∈ F.domain → Ht t x ∈ F.domain`. If x∈C use hC and hCU; otherwise x∉K and hfix applies. Thus the common spatial domain is exactly **W=F.domain**. Do not assume domain invariance as a new terminal premise and do not implement an unnecessary compact-parameter tube lemma.

For U=F.domain, construct continuous maps with the following literal underlying values:

```lean
J : C((P × I) × U, P × U)
J ((p,t),x) = (p, ⟨Ht t x, domain_invariance t x x.property⟩)
L : C(FamilyTotal (E := E) (P × I) M U,
      FamilyTotal (E := E) P M U)
L (((p,t),x),(x,y)) = ((p,Ht t x),(Ht t x,Ht t y))
```

The displayed pair notation abbreviates the actual `PullbackTotal` subtype and its proof; it is a specification, not checked Lean syntax. In particular y is an arbitrary physical point of M, not a point assumed to lie in U. Both physical tangent coordinates move. Prove the section and projection formulas for L.

Construct a real

```lean
G : FormalRepresentative (E := E) (P × I) M Q X
```

with `G.domain=U`, `G.contains=F.contains`, `G.base=F.base.comp J`, and exactly
`G.map.source = L ⁻¹' F.map.source`, `G.map.toFun = F.map.toFun ∘ L`.
All `BundleMapRepresentative` fields must be proved. In particular, on one fixed new base ((p,t),x), F's `fibre_injective` followed by `(Ht t).injective` proves fibre injectivity. There is no desired BMR, regular family g, realization, compactness of P, or global evaluation injectivity premise.

## Required endpoint and relative conclusions

Let `atZero : C(P,P × I)` send p↦(p,0), and `forgetTime : C(P × I,P)` send (p,t)↦p; use existing `FormalRepresentative.reparam` for these parameter maps.

1. At time zero the base, source, and values of `G.reparam atZero` are the original F's, under the canonical same-U identifications. Supply explicit source equality and pointwise value equality, hence `UniformlyAgree (G.reparam atZero) F` and equality of their existing `germ`s. Do not settle for a statement only on the zero section.
2. Additional relative input: `A ⊆ X`, `O : Opens M`, `A ⊆ O`, and `∀ t x, x∈O → Ht t x=x`. Prove

```lean
UniformlyAgree
  (restrictRepresentative hAX G)
  ((restrictRepresentative hAX F).reparam forgetTime)
```

and its germ equality. Use the single spatial open U∩O and one open source in its `FamilyTotal (P×I) M (U∩O)`. Require its physical second coordinate y∈O and membership in the two pulled-back actual sources. This contains the whole section and makes L the ordinary time-forgetting map there. Fixing just x or just A does not justify equality for the physical y coordinate.

This relative family equality is uniform over all (p,t), not a list of unrelated timewise germs. Existing `restrictRepresentative` only changes the distinguished set; it does not itself shrink the spatial domain. Use `totalInclusion` when building the U∩O agreement witness.

## Actual DS026 consumer, without new geometric premises

Read-only source: `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-026-top-cell-isotopy/TopCellIsotopy.lean`, theorem `DS026.topCellShellIsotopy`; root reports completed source commit `3992e49f` and ACK `b8c6c561`. Its exact output includes same-cell preservation, common compact support inside the cell interior, and one common open trace neighborhood fixed for every time. The adjacent `STATUS.md` is older WIP status and must not override the actual terminal source / current handoff.

For the original DS026 E/R/s/V/ρ inputs unchanged, set `C=(derivedNeighborhoodCell R s).space`, `A=EdwardsKirbyDerivedHandlePair.lowerTrace R s`. Add only the original formal datum `F : FormalRepresentative (E := E) P E Q C` (with `[ChartedSpace E Q]`). Its `contains` supplies C⊆F.domain. Select the actual DS026 c,Ht,K,O; use K⊆interior C⊆C. Apply the construction above and prove the relative conclusion with the actual A⊆C. Retain the same c/Ht endpoint shell inclusion `Ht 1 '' (C \ c '' closedBall 0 ρ) ⊆ V`; do not replace them with a supplied formal homotopy. If this assembly needs a separate short source, it must merely instantiate the proved first construction and the existing DS026 theorem.

Consumer: `research/git_codex/comparison_lifting/FiniteHandleConsumer.md §5`, the chosen formal datum in the top-cell source-isotopy step. This result supplies its actual formal deformation relative to the original whole attaching trace. It does not itself give the final regular realization or the chosen-comparison lifting theorem.

## Exact reuse and nonduplication boundary

Read only these direct APIs initially (under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_spatial_germs/`):

- `FormalSpatialGerms.lean`: `FamilyBundle`, `FamilyTotal`, `FormalRepresentative`, `UniformlyAgree`, `totalInclusion`, `restrictRepresentative`, `germ_eq_iff`.
- `RebaseRepresentative.lean`: `LashofFormalRebase.rebasePoint` and `rebaseRepresentative`; reuse its field-proof pattern. It retains the physical fibre point and therefore cannot implement L above on its own.
- `FormalReparam.lean`: parameter reparametrization and source/value formulas, for endpoint and constant-time comparisons.
- `RegularDifferential.lean`: `ambientDifferential`, `ambientDifferential_second_mem`, `ambientDifferential_apply`; existing `regularDifferential_reparam` concerns parameter changes only. Its actual simplicial differential was integrated by root at `b185fdd8` (metadata `155b733d`). Do not redo d or SSet laws.

These inspected APIs do not provide the physical-pair ambient-isotopy pullback. No broad repository census is required. If a direct equivalent is found in their explicit dependencies, reuse it and report that before implementing a duplicate.

No g is needed for the first target. In particular an old g defined only on V cannot be evaluated at every intermediate Ht image. Any later endpoint differential compatibility must use its genuine internal source and only the endpoint shell inclusion; it is a separate consumer, not an extra hypothesis or promised conclusion here.

Do not automatically claim an operation on arbitrary `FormalGerm X`: moving points can leave an agreement neighborhood of X. The first deliverable is this actual representative construction with its endpoint/trace germ statements. A quotient action near the invariant cell C would require its own well-definedness argument; it is not needed for this bounded task.

Root supplies the final approved write scope and coherent existing object environment. Author delivery should compile only the new complete source with official Lean 4.35, query the actual terminal axioms, retain the command/log, and commit the source and short handoff. No library rebuild, renewed all-owned audit, new framework, or automatic worker launch is authorized by this candidate.
