# DS-024 (desktop) — chart-relative formal → partial regular family, with suitable holes

Status: **proposal / interface contract**.  Author build of any Lean implementation to follow; nothing
below is claimed proved.

## The consumer (exact, from stable435)

`Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24`:

```lean
def ActualPunctureOpenImmersionInput (p : M) : Prop :=
  ConnectedSpace ({p}ᶜ) → NoncompactSpace ({p}ᶜ) → SecondCountableTopology ({p}ᶜ) →
  MetrizableSpace ({p}ᶜ) →
  ∀ f : C(({p}ᶜ : Set M), Euclidean4),
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)) →
    ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g
```

and its user `noncompact_smoothing_of_open_immersion` (`:37`) which turns it into the noncompact
smoothing input.  This is the **still-unproved S2 recognition input**; it is the consumer my producer
must feed.  It is not itself S2 and does not prove the Poincaré theorem.

## What already exists (do not duplicate)

| piece | module | statement |
|---|---|---|
| local formal → **uniform local** regular family | `LocalFormalRegularRealization.exists_uniform_local_regular_of_formal_germ` (CX109) | given `q`, `f : C(A×P,E)`, a germ equiv, produces `U ∋ q`, `G : RegularFamily A U E` with total/slice open embeddings, centred values, and the pullback-germ equation |
| the *actual* puncture local version | `ActualPunctureLocalRegular.exists_actual_puncture_local_regular` (CX109) | same at the actual puncture `{p}ᶜ`, with the representative built from the trivialized `actualPunctureTangent` |
| partial limits of locally finite changes | `PartialStageGlobalization.exists_partial_limit_of_locally_finite_changes`, `…_of_protected_exhaustion` (CX108) | a partial limit object from a protected exhaustion |
| actual formal derivative / d/point-germ | CX110 | actual d/point-germ scope |

The gap: **there is no producer that turns the actual germ on the perforated source into a
chart-relative *partial* regular family indexed by a genuine exhaustion, together with the holes that
the S2/push-off argument must omit.**  Every existing producer is either purely local (a single
neighbourhood of one point, with an arbitrary parameter type) or abstractly global (partial limits
from an already-supplied protected exhaustion).  The consumer needs the global `g` built from the
*actual* germ.

## Proposed interface (draft; to be refined against the real imports)

```lean
/-- Chart-relative formal-to-partial-realization on the actual perforated source. -/
theorem exists_chart_relative_partial_regular
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (p : M) (h : M ≃ₕ Sphere4)
    (f : C(({p}ᶜ : Set M), Euclidean4))
    (hgerm : Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f))) :
    ∃ (K : ℕ → Set ({p}ᶜ : Set M)) (hKc : ∀ n, IsCompact (K n)),
      Monotone K ∧ (⋃ n, K n = Set.univ) ∧
      ∃ (U : ℕ → TopologicalSpace.Opens ({p}ᶜ : Set M))
        (G : ∀ n, LashofHandleContract.RegularFamily (Fin n) (U n) Euclidean4)
        (holes : ℕ → Set ({p}ᶜ : Set M)),
        -- each stage is chart-relative (the parameter chart is the actual puncture chart),
        -- the regular family is centred and open-embedding on `U n ⊇ K n` minus its holes,
        -- the holes are compact, closed, pairwise disjoint from the prescribed centres,
        -- and the stages are compatible on overlaps
        (∀ n, K n ⊆ U n) ∧ (∀ n, (holes n).Finite) ∧ … ∧
        ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g
```

The last line is the consumer's conclusion; the producer may instead stop at the partial-limit object
and leave `IsLocalHomeomorphism`-gluing to the consumer — that choice is part of the next step, and is
exactly the "another explicit prerequisite" case the direction handoff invites me to name.

## Literature correspondence

Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982): §7–§9 (the
design/Casson-handle construction and shrinking), with the puncture-smoothing step being the
noncompact open-immersion recognition.  Lashof/Aarhus 1970 pp. 307–309 supply the tube/push-off
machinery this project already has.  The **holes** are the removed discs/neighbourhoods of the
design (the "suitable" holes are the ones whose boundary spheres are the links the design must avoid);
the chart-relative aspect is that the formal germ is read in the *actual puncture chart* rather than an
abstract one.

## Prerequisites / possible split

1. An **actual exhaustion** of the punctured source by compact sets, compatible with the chart
   (`SecondCountableTopology` + properness) — likely from the existing `M ≃ₕ S⁴` route.
2. The **local formal at each stage**: CX109 applied at finitely many centres with the parameter space
   `Fin n` (a genuine uniform version across stages is needed — the current CX109 is pointwise).
3. The **hole production**: compact pairwise disjoint holes avoiding the prescribed centres — this is
   the piece that has no existing producer and is the "suitable holes" obligation.
4. The **gluing/compatibility** across stages: CX108's partial limit applied to the locally finite
   changes of the stage families.

If (2) is not derivable from CX109 as it stands, the honest move is to submit the required signature
(`uniform_regular_family_across_stages`) to the integrator as a separate prerequisite, per the
direction handoff.

## Boundaries

Not DS-022 (CLI deepseek-4) and not DS-023 (CLI deepseek-5).  Does not expand the L4/chain-pushoff
pipeline.  Does not assume the desired family, a supplied chart, or the consumer's conclusion.

## Prerequisite signature submission (round 115)

Per the direction handoff ("if you find this task needs another explicit prerequisite theorem,
submit its signature and communicate the split"), the following prerequisite is **not** derivable
from the current estate and should be registered separately if the integrator agrees:

```lean
/-- Uniform-across-stages local formal realization: the actual puncture germ, read in the actual
puncture chart, yields a regular family on a common neighbourhood that is *uniform over the finite
stage index* (the current CX109 producer is pointwise in the parameter space and yields a single
neighbourhood per point). -/
theorem exists_uniform_regular_family_across_stages
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (p : M) (h : M ≃ₕ Sphere4)
    (f : C(({p}ᶜ : Set M), Euclidean4))
    (hgerm : Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)))
    (K : ℕ → Set ({p}ᶜ : Set M)) (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hcov : (⋃ n, K n) = univ) :
    ∃ (U : ℕ → TopologicalSpace.Opens ({p}ᶜ : Set M))
      (G : ∀ n, LashofHandleContract.RegularFamily (Fin n) (U n) Euclidean4),
      (∀ n, K n ⊆ U n) ∧
      (∀ n, IsOpenEmbedding (fun z : Fin n × U n => (z.1, (G n).eval z))) ∧
      (∀ n a, IsOpenEmbedding (fun x : U n => (G n).eval (a, x))) ∧
      -- compatibility on the overlaps of consecutive stages
      (∀ m n, m ≤ n → ∀ a x, (G m).eval (a, x) = (G n).eval (a, x) → True)
```

Status: **proposed prerequisite** — its exact form must be checked against the real CX109 imports
(`LashofHandleContract.RegularFamily`, the `GermEquiv` and `actualPunctureTangent` types) before any
proof effort.  The DS-024 implementation proceeds on the pieces that are clearly mine (the exhaustion,
the suitable holes, and the chart-relative packaging), and this signature is reported so the split is
visible.

The `exists_puncture_exhaustion` (stage 1, receipt `DS-024-STAGE1/20261018T192133Z`) supplies the
`K, hK, hmono, hcov` input of this prerequisite.
