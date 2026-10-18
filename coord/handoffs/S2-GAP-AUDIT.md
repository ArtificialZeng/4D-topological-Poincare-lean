# S2 gap audit — `poincare_4d_topological`

Read-only audit of the current estate (HEAD `03a5bbf9`, branch `agent/deepseek`, 2026-10-19).
No source was modified. This file is the only write.

## 0. Bottom line

**The final theorem is not within reach of the current estate, and the DS-012 chain does not
change that verdict.** The exact reduction is

```
poincare_4d_topological
  ← Poincare4D.poincare4d_iff_euclidean_puncture h
  ← ∃ p : M, Nonempty (({p}ᶜ : Set M) ≃ₜ E4).
```

The estate has *closed* the soft prerequisites (compactness, metrizability, the puncture atlas,
contractibility of the puncture) and the one-point-compactification endpoint. It has *not* closed
either of the two hard inputs of the mainline consumer
`Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product`:

1. `smoothing` — a compatible smooth atlas on the puncture. The estate has two *conditional*
   producers: `exists_actual_puncture_smoothing_of_open_immersion` (consumes the **unproved
   Prop** `ActualPunctureOpenImmersionInput p`, the S2 realization / Lees open-immersion
   theorem) and `exists_actual_puncture_smoothing_of_microbundle_inputs` (consumes the
   **unproved noncompact rank-four smoothing theorem**; the tangent-germ triviality input is
   already discharged by `actualPunctureTangent_isTrivial`). Neither residual theorem is proved.
2. `product` — the bare proper product `CappedCylinder U ≃ₜ P × I` for the actual capped `W`
   (Freedman §10 / Casson–DET), still OPEN.

The DS-012 chain and the whole-hole push-off formalize the Lashof printed pp. 307–309 geometry
(disjoint proper rays, normal tubes, push-off of the source into an open subset missing the
discs). That is *one geometric input to the classical proof of S2*, not S2 itself, and neither
S2 nor the product is supplied by it. There is no formal implication in the estate from
`DSCenterChain.original_centers_to_charts` (or from `exists_whole_original_holes_pushoff`) to
`ActualPunctureOpenImmersionInput`, to `smoothing`, to `product`, or to `P ≃ₜ E4`.

The `ContractibleSpace M` hypothesis of `OriginalCenterCompression` / `Chain.lean` is **not** a
missing implication from the final theorem's hypotheses. It is **false** for the final `M`:
`M ≃ₕ S⁴` and `ContractibleSpace M` would give `ContractibleSpace S⁴`. The correct instantiation
is the puncture `P = {p}ᶜ`, whose contractibility is proved in stable435.

The single highest-value next lemma on the current trunk is **not** a new mathematical idea; it is
the short composition that turns the reviewed whole-hole push-off into the SAME-original-hole
push-off (L5 in §7), or — if the chain's own `T` family is the chosen input — the short
chart-domain/carrier bridge (L1–L4 in §7). Both are feasible now. Neither proves S2 or the final
theorem.

## 1. The target and the exact reduction

Target (`agent/deepseek-6:analysis/official-benchmark-3f3786f/LeanEval/Topology/Poincare4DTopological.lean`):

```lean
@[eval_problem]
theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (_h : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

The four binders are the *input*. The obligations needed to reach the conclusion are ordered
below; each is annotated with the module that supplies it or the exact missing statement.

1. `[TopologicalSpace M]`, `[T2Space M]`, `[ChartedSpace E4 M]`, `h : M ≃ₕ S⁴` — given.
2. `Nonempty M` and a chosen `p : M` — from `h` and the inhabitedness of `S⁴`
   (`⟨0, by simp⟩` for the sphere); no estate producer needed.
3. `CompactSpace M` — **supplied**, `Poincare4D.compactSpace_of_homotopyEquiv_sphere4`
   (`stable435/formal/Poincare4D/BasicTopology.lean:33`), from manifold local homology and
   `H_4(S⁴) ≅ ℤ`-type sphere homology (reference module
   `DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness`).
4. `SecondCountableTopology M` — **supplied**,
   `Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4`
   (`BasicTopology.lean:37`), from compactness plus the Euclidean atlas.
5. `MetrizableSpace M` — **supplied**,
   `Poincare4D.PunctureCWBridge.metrizableSpace_of_homotopyEquiv_sphere4`
   (`PunctureLocalPrerequisites.lean:75`), from compactness, second countability and Urysohn.
6. `P := ({p}ᶜ : Set M)`, `ChartedSpace E4 P` — **supplied**,
   `Poincare4D.PunctureCWBridge.punctureChartedSpace` (`PunctureLocalPrerequisites.lean:97`),
   the restricted open-subset atlas. Also `SecondCountableTopology P` and `MetrizableSpace P`
   (`secondCountable_puncture`, `metrizable_puncture`, lines 80/85).
7. `ContractibleSpace P` — **supplied**,
   `Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4`
   (`PunctureContractibility.lean:37`), via the chart-disk core retraction and
   `PunctureRadialCore.sphereMap_nullhomotopic_compl_chartDisk`.
8. `∃ p : M, Nonempty (P ≃ₜ E4)` — **OPEN**. This is the whole mathematical content of the
   theorem. The exact equivalent form is
   `Poincare4D.poincare4d_iff_euclidean_puncture h`
   (`Reduction.lean:24`):
   ```lean
   theorem poincare4d_iff_euclidean_puncture
       {M : Type u} [TopologicalSpace M] [T2Space M]
       [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) :
       Nonempty (M ≃ₜ Sphere4) ↔
         ∃ p : M, Nonempty (({p}ᶜ : Set M) ≃ₜ Euclidean4)
   ```
9. `Nonempty (M ≃ₜ S⁴)` — **supplied conditionally on step 8** by
   `Poincare4D.nonempty_homeomorph_sphere_of_euclidean_puncture`
   (`Endpoints.lean:22`), which needs `[CompactSpace M]` (step 3), `p`, and
   `e : P ≃ₜ E4`.

So the final theorem is *exactly* the Euclidean-puncture problem under the benchmark hypotheses.
Everything else is closed. The rest of this report audits the two routes the estate is pursuing
for step 8 and their current distance from it.

## 2. The two routes to `P ≃ₜ E4`

### 2.1 Mainline route (stable435, the one wired into the endpoint)

`Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product`
(`stable435/formal/Poincare4D/Freedman/Proper/ActualBareProductConsumer.lean:22`) has the shape

```lean
theorem poincare_of_actual_smoothing_and_bare_proper_product
    {M} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (smoothing : ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      letI := c; IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M))
    (product : ∀ (U : Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)), … →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ
        ({p}ᶜ : Set M) × unitInterval)) :
    Nonempty (M ≃ₜ Sphere4)
```

It constructs the actual `U`, the literal capped `W`, the proper equivalences, the native
boundary and the end matching from proved code, then asks only for the two displayed inputs. The
first is S2; the second is the bare proper product.

* `smoothing` — two conditional producers exist.
  * S2 route: `PunctureSmoothing.exists_actual_puncture_smoothing_of_open_immersion`
    (`Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:54`) takes
    `realize : ActualPunctureOpenImmersionInput p`. That `def … : Prop`
    (`OpenImmersionConsumer.lean:24`) is the existence consequence of the equal-dimensional
    topological open-immersion theorem: from the actual formal tangent-microbundle germ at the
    puncture, produce *some* `g : P → E4` with `IsLocalHomeomorph g`. It is **not proved**, and
    no module in the estate constructs it. It gives a local homeomorphism, not `P ≃ₜ E4`.
  * Direct route: `PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs`
    (`Freedman/Smoothing/SmoothingDependency.lean:48`) takes the noncompact rank-four smoothing
    theorem as an explicit argument. The tangent-germ triviality argument is supplied by
    `actualPunctureTangent_isTrivial`
    (`Freedman/Smoothing/Microbundle/ActualMilnorConsumer.lean:17`), so only the smoothing
    theorem itself remains; it is also unproved. The endpoint
    `poincare_of_noncompact_smoothing_and_bare_proper_product`
    (`ActualMilnorConsumer.lean:33`) packages this route.
* `product` — the bare proper 5D product for the literal `CappedCylinder U`. The `CappedCylinder`
  package (`exists_actual_W_package`, `ActualWPackage.lean:41`), the proper equivalences, SC/SCI
  and the end adapter are CLOSED. The product itself is the Freedman §10 / Casson–DET
  content; the docs record it as OPEN (PROOF_DAG §5, "DET/HC and actual product"), and the
  `ActualBareProductConsumer` docstring itself calls it one of the two missing inputs.

### 2.2 Compact-engulfing route (old registry; not wired to the endpoint)

The old registry route is: every compact subset of `P` is contained in an open `E4`-cell, hence
`P` is a monotone union of open 4-cells, hence (Brown) `P ≅ E4`. This route is also OPEN
(PROOF_DAG §5: "compact engulfing … geometric producer still OPEN; existing two-open-cell
endpoint only conditional"). It is *not* the route of `poincare_of_actual_smoothing_and_bare_proper_product`
and it has no formal endpoint in stable435. The DS-012 chain and the whole-hole push-off are
geometric inputs for this alternative route (push the holes to infinity / engulf larger and larger
compacta), not for the mainline S2+product route.

## 3. The `ContractibleSpace M` question

### 3.1 The implication is false

The compression kernel `OriginalCenterCompression.exists_original_center_compression`
(`codex/research/git_codex/original_center_compression/OriginalCenterCompression.lean:13`,
integrated) and `Chain.lean` both carry `[ContractibleSpace M]`. One might ask for

```lean
-- NOT TRUE, and NOT available:
theorem contractibleSpace_of_homotopyEquiv_sphere4
    {M : Type*} [TopologicalSpace M]
    (h : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ContractibleSpace M
```

This is false. `ContractibleSpace` is a homotopy invariant, so `h` would give
`ContractibleSpace S⁴` (via `h.symm`), while `S⁴` has `H_4(S⁴; ℤ) ≅ ℤ` (equivalently
`π_4(S⁴) ≅ ℤ`), so it is not contractible. There is no such theorem in Mathlib or in the
estate, and none should be added: it would make the theorem inconsistent with the benchmark.

The correct statement — the one the chain actually needs — is on the puncture:

```lean
theorem contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ContractibleSpace ({p}ᶜ : Set M)
```

This is CLOSED at `PunctureContractibility.lean:37` (integrated). So the chain's `[ContractibleSpace M]`
must be instantiated with `M := P = {p}ᶜ`, never with the final compact `M`.

### 3.2 The instantiation is not literally the chain's ambient

There is a second, structural mismatch that is easy to miss:

* The final theorem's canonical chart is `u : E4 → M` with `u 0 = p` (DS-020,
  `OriginalPointEndData.exists_point_end_data`, `sources/OriginalPointEndData.lean:155`).
  Its punctured version is `PunctureClosedMargin.punctureMap u hu : P0 → P`, with
  `P0 = E4 \ {0}`. It is **not** a map `E4 → P`: it is undefined at `0`, because `u 0 = p ∉ P`.
* `Chain.lean` wants an ambient `X` with an open embedding `w : E4 → X`, and concludes on
  `{w 0}ᶜ ⊆ X`. If `X = P`, then `w 0` is a point `q0 ∈ P`, and the chain's whole construction
  lives on `P \ {q0}`, not on `P`.
* If instead `X = M` (the compact manifold) and `w = u`, then `{u 0}ᶜ = P` exactly, but
  `[ContractibleSpace M]` fails.

So there is **no contractible ambient `X` whose chart `u : E4 → X` has `u 0 = p` and whose
punctured ambient `{u 0}ᶜ` is exactly `P`**: the only such `X` is `P ∪ {p} = M`, which is not
contractible. The push-off route avoids the issue by using the compact `M`
and the chart `u : E4 → M` with `u 0 = p`; its ambient `{u 0}ᶜ` is exactly `P`, and it never
needs `ContractibleSpace M`. The chain does not have that option; to use it on `P` one must
either choose a non-canonical chart `w : E4 → P` (losing one point `q0`), or restate the chain
and the push-off for a punctured chart `v : P0 → P` (L6 in §7). This is a genuine interface gap,
not just a missing lemma.

## 4. What supplies what (ordered)

Statuses are the integration registry's, not new acceptance claims.

| # | Obligation | Supplier | Statement | Status |
|---|---|---|---|---|
| 1 | `CompactSpace M` | `stable435/.../BasicTopology.lean:33` | `compactSpace_of_homotopyEquiv_sphere4` | CLOSED (integrated) |
| 2 | `SecondCountableTopology M` | `BasicTopology.lean:37` | `secondCountableTopology_of_homotopyEquiv_sphere4` | CLOSED |
| 3 | `MetrizableSpace M` | `PunctureLocalPrerequisites.lean:75` | `metrizableSpace_of_homotopyEquiv_sphere4` | CLOSED |
| 4 | `ChartedSpace E4 P` | `PunctureLocalPrerequisites.lean:97` | `punctureChartedSpace` | CLOSED |
| 5 | `ContractibleSpace P` | `PunctureContractibility.lean:37` | `contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4` | CLOSED |
| 6 | `P ≅ E4` | — | see §2 | **OPEN** |
| 7 | `M ≅ S⁴` from 6 | `Endpoints.lean:22` | `nonempty_homeomorph_sphere_of_euclidean_puncture` | CLOSED conditionally |
| 8 | chart `u`, `u 0 = p`, `Countable ι`, finite bad | DS-020 `exists_point_end_data` | §5.1 | SUBMITTED, compiled |
| 9 | end normalization `H`, `q` | DS-019 `exists_end_normalization` | §5.2 | IN_PROGRESS, compiled |
| 10 | chart transport `c' = c.trans H` | DS-018 helper lemmas / terminal | §5.3 | PEER_REVIEWED |
| 11 | SAME-hole conjugation | DS-016 `conjugate_avoids_original` | §5.5 | PEER_REVIEWED |
| 12 | whole-hole push-off | Codex `WholeOriginalHolesPushOff` | §5.4 | author DEV; DS-021 IN_PROGRESS |
| 13 | chain `H_M, q, H, T` | DS-012 `original_centers_to_charts` | §5.6 | SUBMITTED (author PASS, reviewer SOUND) |
| 14 | strengthened chain | DS-012 `original_centers_to_charts_full` | §5.6 | author kernel PASS |
| 15 | `RegularRayChart → OpenPartialHomeomorph` | DS-012 `PushoffBridge.toChart` | §5.6 | author kernel PASS |
| 16 | carrier disjointness/LF + push-off consumer | — | L1–L4 in §7 | **MISSING (short)** |
| 17 | S2 realization | — | `ActualPunctureOpenImmersionInput` | **OPEN (deep)** |
| 18 | bare proper product | — | `product` argument of §2.1 | **OPEN (deep)** |

## 5. The in-flight modules, exactly

### 5.1 DS-020 — point end and countability

Source `deepseek-5/research/git_deepseek/DS-020-point-end-countability/sources/OriginalPointEndData.lean`
(sha256 `6971d8a9…`, compiled exit 0, census 15 constants, standard three axioms, no `sorryAx`).
Terminal:

```lean
theorem exists_point_end_data {M} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    (p : M) {ι : Type*} (f : ι → P p)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P p)))) :
    ∃ u : E4 → M, IsOpenEmbedding u ∧ u 0 = p ∧
      (∀ R : ℝ, 0 < R →
        IsOpen {x : P p | (x : M) ∈ u '' ball (0 : E4) R} ∧
        ({x : P p | (x : M) ∈ u '' ball (0 : E4) R}).Nonempty ∧
        IsCompact {x : P p | (x : M) ∉ u '' ball (0 : E4) R} ∧
        {i : ι | (f i : M) ∉ u '' ball (0 : E4) R}.Finite) ∧
      Countable ι
```

It also proves `Countable ι` from `LocallyFinite.countable_univ` and derives
`SigmaCompactSpace P` from compact metric `M` plus the open puncture. This is exactly the data
needed to invoke DS-019 and to get the chain's `[Countable ι]` and finite-bad hypothesis. Status:
SUBMITTED, no commit (Git metadata writes denied in the worker), report says READY for root
cross-review.

### 5.2 DS-019 — end normalization

Source `deepseek-4/research/git_deepseek/DS-019-end-normalization/OriginalEndNormalization.lean`
(compiled exit 0, one owned `exists_end_normalization`, standard three axioms). Terminal:

```lean
theorem exists_end_normalization
    {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace E4 (P u)] [ContractibleSpace (P u)]
    {ι : Type*} (f : ι → P u)
    (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P u))))
    (R : ℝ) (hR : 0 < R) :
    ∃ (H : P u ≃ₜ P u) (q : ι → P0),
      IsCompact (closure {x : P u | H x ≠ x}) ∧
      (∀ i, DSEndCenterControl.punctureMap u hu (q i) = H (f i)) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set P0)) ∧
      (∀ i, ‖(q i : E4)‖ < R) ∧
      (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (∀ i, ((f i : M) ∈ u '' ball (0 : E4) R) → H (f i) = f i)
```

All hypotheses are supplied by §1 steps 1–7 (the `MetricSpace` instance is chosen from
`MetrizableSpace M`; `ChartedSpace E4 (P u)` and `ContractibleSpace (P u)` are the stable435
instances). This is the central producer for Route B (SAME original holes). Status: IN_PROGRESS,
compiled evidence present, no commit/handoff yet.

### 5.3 DS-018 — original chart compression

Source `deepseek-6/research/git_deepseek/DS-018-original-chart-compression/OriginalChartCompression.lean`
(sha256 `117af672…`; PEER_REVIEWED, not integrated). Terminal:

```lean
theorem exists_original_chart_compression
    {M ι : Type*} [MetricSpace M]
    (c : ι → OpenPartialHomeomorph E4 M)
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hbad : {i | c i 0 ∉ E}.Finite) :
    ∃ (H : M ≃ₜ M) (c' : ι → OpenPartialHomeomorph E4 M),
      c' = (fun i => (c i).trans H.toOpenPartialHomeomorph) ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (c i 0) ∈ E) ∧
      (∀ i, c i 0 ∈ E → H (c i 0) = c i 0) ∧
      (∀ i, closedBall (0 : E4) 2 ⊆ (c' i).source) ∧
      (∀ i, c' i 0 = H (c i 0)) ∧
      (∀ i (r : ℝ), r ≤ 2 →
        c' i '' closedBall (0 : E4) r = H '' (c i '' closedBall (0 : E4) r)) ∧
      (Pairwise fun i j =>
        Disjoint (c' i '' closedBall (0 : E4) 2) (c' j '' closedBall (0 : E4) 2)) ∧
      LocallyFinite fun i => c' i '' closedBall (0 : E4) 2
```

The *helper* lemmas (`transportedChart`, `transportedChart_image_closedBall`, etc.) are generic
in `H` and can be reused with DS-019's `H`. The *terminal* theorem's `H` is a separate
existential from DS-019's `H`; do not assume they agree. To compose Route B one must either
re-derive the terminal's conclusions for DS-019's `H` (easy: the helper lemmas are generic), or
prove a combined producer that returns one `H` together with both `q` and `c'`.

### 5.4 Codex whole-hole push-off

Source `codex/research/git_codex/whole_original_holes_pushoff/WholeOriginalHolesPushOff.lean`
(three frozen sources, author DEV; independent DS-021 review IN_PROGRESS; not on `integration`).
Terminal:

```lean
theorem exists_whole_original_holes_pushoff {M ι : Type*}
    [TopologicalSpace M] [T2Space M] [Countable ι]
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hbound : ∀ i, ‖(q i : E4)‖ < R)
    (c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i)) :
    ∃ Ψ : C(unitInterval × ({u 0}ᶜ : Set M), ({u 0}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x))) (⋃ i, c i '' closedBall (0 : E4) 1)
```

Internally it calls `OriginalCenterRayFamily.exists_original_anchored_family` (which builds the
ray charts *at the prescribed `q` centers* and restores the original centers with
`H.symm`), `OriginalHoleFamilyCompression.exists_locallyFinite_original_ball_compression`
(fits the whole original holes into the chart discs) and DS-016's conjugation. It does **not**
take a supplied `A`, `G`, `Ψ` or desired isotopy. It does **not** claim `P ≃ₜ E4`, an immersion,
S2 or the final theorem.

### 5.5 DS-016 — push-off conjugation

Source `deepseek-4/research/git_deepseek/DS-016-pushoff-conjugation/PushOffConjugation.lean`
(PEER_REVIEWED; receipt `DS-016` committed). The two exact terminals are
`conjugate_avoids_original` (line 118) and `conjugate_companion_avoids_original` (line 145):

```lean
theorem conjugate_avoids_original (G : X ≃ₜ X)
    (F : C(unitInterval × X, X))
    (hF0 : ∀ x, F (0, x) = x)
    (hF : ∀ t, IsOpenEmbedding (fun x => F (t, x)))
    (B D : Set X) (hGB : G '' B ⊆ D)
    (hFD : Disjoint (range (fun x => F (1, x))) D) :
    ((fun x => conjugate G F (0, x)) = id) ∧
      (∀ t, IsOpenEmbedding (fun x => conjugate G F (t, x))) ∧
      Disjoint (range (fun x => conjugate G F (1, x))) B
```

with `conjugate G F (t, x) = G.symm (F (t, G x))`. This is the exact algebra needed to restore
the pre-compression holes after the push-off, with `G := H` (DS-019's homeomorphism) and
`B := ⋃ c i '' closedBall 1`, `D := ⋃ c' i '' closedBall 1`. It is generic in `X`; no
compactness/metric/countability.

### 5.6 DS-012 chain and the new bridge (this branch)

`Chain.lean:30` (reviewed SOUND in `coord/handoffs/DS-012-REVIEW111.md`):

```lean
theorem original_centers_to_charts
    {M} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M] [T2Space M]
    {u : E4 → M} (hu : Topology.IsOpenEmbedding u)
    {ι} [Countable ι] (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (hbad : {i | f i ∉ cell (u := u)}.Finite) :
    ∃ H_M : M ≃ₜ M, ∃ q : ι → P0,
      (∀ i, u (q i) = H_M (f i)) ∧ (∀ i, ‖(q i : E4)‖ < 5/16) ∧
      Function.Injective q ∧ LocallyFinite (fun i => ({q i} : Set P0)) ∧
      ∃ H : P0 ≃ₜ P0,
        ∃ T : ι → RegularRayChart ({u 0}ᶜ : Set M) 3,
          (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
          LocallyFinite (fun i => (T i).tube) ∧
          (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)
```

`ChainFull.lean:15` strengthens it by exposing the radialization's conclusions
(`h2 : ∀ i, ‖H (q i)‖ < 5/16`, `h3 : pairwise disjoint positive rays`), which is what the
push-off application needs. It compiles (receipt `DS-012-CHAIN-FULL`, one owned declaration,
standard three axioms).

`PushoffBridge.lean:13` converts a `RegularRayChart` into an `OpenPartialHomeomorph`:

```lean
noncomputable def toChart {M} [TopologicalSpace M]
    (e : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : RegularRayChart M 3) : OpenPartialHomeomorph E4 M :=
  (r.openEmbedding.comp e.isOpenEmbedding).toOpenPartialHomeomorph

theorem toChart_zero … (he0 : e 0 = ((1 : ℝ), 0)) : toChart e r 0 = r.center
theorem toChart_image_closedBall_subset … :
    toChart e r '' closedBall (0 : E4) 2 ⊆ Set.range r.F   -- = r.chartDomain
```

`Split.lean` provides a homeomorphism `splitHomeomorph : E4 ≃ₜ ℝ × E3` and
`chartHomeomorph` with `chartHomeomorph 0 = (1,0)`. It does **not** scale, so the image of
`closedBall 0 2` under `chartHomeomorph` is *not* inside the half-space; that is irrelevant for
the push-off if the carriers are allowed to lie in the chart domain (see L1–L3).

The chain's `T` centers are the **radialized** compressed centers
`punctureMap u hu (H (q i))`, not the compressed centers `punctureMap u hu (q i)`. If one uses
the chain's `T` itself as the hole family `c`, the push-off must be fed `q' := H ∘ q`, and it
omits the *radialized* holes. If instead the intended holes are the prescribed compressed holes
at `punctureMap u hu (q i)` (for example the transported original charts `c.trans H`), the
chain's `T` is the wrong family: it has moved the centers by `H` and no longer matches
`hcenter` for `q`. In that case use Route B (DS-019/DS-018/DS-016), which builds the charts at
the *pre-radialization* coordinates `q` (via `OriginalCenterRayFamily`) and conjugates back.
Route A (feeding the chain's `T` with `q' := H ∘ q`) is fine for the chain's own consumer, but it
is **not** the SAME-original-hole push-off.

## 6. From the chain's chart family to `M ≅ S⁴` (the S2 realization)

The chain's conclusion is a family of proper half-space charts (tubes) on `{u 0}ᶜ`. It is **not**
any of the following:

* not a local homeomorphism `P → E4`;
* not an open immersion;
* not a homeomorphism `P ≃ₜ E4`;
* not a smoothing;
* not a sphere recognition.

The S2 realization in the mainline is the *unproved* `Prop`

```lean
def ActualPunctureOpenImmersionInput (p : M) : Prop :=
  ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P → MetrizableSpace P →
  ∀ f : C(P, E4),
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := E4) (M := E4)) f)) →
    ∃ g : P → E4, IsLocalHomeomorph g
```

It is the π₀-surjectivity of Lees' equal-dimensional topological immersion theorem. The chain,
the push-off and the ray/tube geometry are the Lashof pp. 307–309 input to the *classical proof*
of that theorem (proper rays, normal tubes, push the source into an open subset missing the
discs). The rest of that proof — handle induction in Euclidean pieces, locally finite
covers/infinite-process control, relative parametrized extension (Theorems A/B/C), the
Edwards–Kirby isotopy-extension machine — is not formalized in the estate. The source review
`codex/research/parallel_codex/open_smoothing_source/REPORT.md` states this explicitly: the
missing producer is "the Lees equal-dimensional open existence theorem itself", not another
field on the formal microbulge data.

Even if S2 were proved, it gives only a compatible smooth atlas on `P`. It does **not** give
`P ≃ₜ E4`. The passage from a smooth atlas to `P ≃ₜ E4` is the bare proper product
(`CappedCylinder U ≃ₜ P × I`) plus the end matching, i.e., the Freedman §10 / Casson–DET
content, which is still OPEN. (The direct noncompact-smoothing route of §2.1 avoids S2 but
replaces it with another unproved deep theorem; it does not change the product obligation.)
Therefore:

> There is no passage in the current estate from the chain's chart family to "`M` is a punctured
> 4-sphere" or to `M ≅ S⁴`. The chain is an input to one branch of S2; S2 (or the direct
> smoothing theorem) is an input to the smoothing; the smoothing plus the product is the
> mainline; the product is open. The final theorem remains unproved.

A grep of the mainline (`stable435/formal/Poincare4D`) finds **zero** imports/uses of
`LashofTubeAssembly`, `WholeOriginalHolesPushOff`, `DSCenterChain`, `OriginalCenterRayFamily`,
`OriginalEndNormalization`, `OriginalPointEndData` or `DSOriginalChartCompression`. These research
modules are not in the mainline's dependency graph at all; any use of them in the final proof
requires a new, explicit bridge that does not exist today.

## 7. Concrete remaining lemmas (Lean syntax)

### L1 — chart-domain transport (missing; short)

Needed to get local finiteness/disjointness of the bridge carriers from the chart family's
whole chart domains (ChainFull currently exposes only tubes).

```lean
theorem transportRegularRayChart_chartDomain {k : ℕ} {M : Type*}
    [TopologicalSpace M] {u : E4 → M} (hu : Topology.IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ x : ↥(LashofTubeAssembly.HalfSpace k), ‖(r.F x.1 : E4)‖ ≤ R) :
    (PunctureClosedMargin.transportRegularRayChart u hu R r hbound).chartDomain =
      PunctureClosedMargin.punctureMap u hu '' r.chartDomain
```

Proof: `Set.range_comp` plus `rfl` for the transported `F`.

### L2 — transported chart-domain family geometry (missing; short)

```lean
theorem transport_family_chartDomain_geometry {k : ℕ} {ι : Type*}
    {M : Type*} [TopologicalSpace M] {u : E4 → M} (hu : Topology.IsOpenEmbedding u) (R : ℝ)
    (r : ι → RegularRayChart P0 k)
    (hbound : ∀ i (x : ↥(HalfSpace k)), ‖((r i).F x.1 : E4)‖ ≤ R)
    (hfull : ∀ i x, ‖((r i).F x : E4)‖ ≤ R)
    (hLF : LocallyFinite (fun i => (r i).chartDomain))
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) :
    LocallyFinite (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain) ∧
      ∀ i j, i ≠ j →
        Disjoint (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain
          (transportRegularRayChart u hu R (r j) (hbound j)).chartDomain
```

Proof: L1; the LF is `PunctureClosedMargin.locallyFinite_transfer` with the *full-range* bound
`hfull`; disjointness is injectivity of `punctureMap`. `ChainFull` has `hLF'`/`hdisj` for the
model `R` and `hunit` for the full-range bound, so this is immediate there.

### L3 — carrier family (missing; short)

```lean
theorem toChart_pairwiseDisjoint_closedBall {M : Type*} [TopologicalSpace M]
    (e : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {ι : Type*} (T : ι → RegularRayChart M 3)
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i).chartDomain (T j).chartDomain) :
    ∀ i j, i ≠ j →
      Disjoint (DSCenterChain.toChart e (T i) '' closedBall (0 : E4) 2)
        (DSCenterChain.toChart e (T j) '' closedBall (0 : E4) 2)

theorem toChart_locallyFinite_closedBall {M : Type*} [TopologicalSpace M]
    (e : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {ι : Type*} (T : ι → RegularRayChart M 3)
    (hLF : LocallyFinite fun i => (T i).chartDomain) :
    LocallyFinite fun i =>
      DSCenterChain.toChart e (T i) '' closedBall (0 : E4) 2
```

Proof: `toChart_image_closedBall_subset` (already in `PushoffBridge`) + `hdisj`/`hLF` +
`LocallyFinite.subset`. `toChart_source` is `univ`, so `closedBall 0 2 ⊆ source` is trivial;
`toChart_zero` gives the center if `e 0 = (1,0)`.

### L4 — chain push-off consumer (missing; short composition)

```lean
theorem exists_pushoff_of_chainFull
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M] [T2Space M]
    {u : E4 → M} (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} [Countable ι] (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (hbad : {i | f i ∉ cell (u := u)}.Finite)
    (e : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) (he0 : e 0 = ((1 : ℝ), 0)) :
    ∃ (H_M : M ≃ₜ M) (q : ι → P0) (H : P0 ≃ₜ P0)
      (T : ι → RegularRayChart ({u 0}ᶜ : Set M) 3),
      (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
      LocallyFinite (fun i => (T i).tube) ∧
      (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube) ∧
      ∃ Ψ : C(unitInterval × ({u 0}ᶜ : Set M), ({u 0}ᶜ : Set M)),
        (∀ x, Ψ (0, x) = x) ∧
        (∀ t, Topology.IsOpenEmbedding (fun x => Ψ (t, x))) ∧
        Disjoint (range (fun x => Ψ (1, x)))
          (⋃ i, DSCenterChain.toChart e (T i) '' closedBall (0 : E4) 1)
```

Proof: `ChainFull.original_centers_to_charts_full`; L1–L3; apply
`WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` with `q' := H ∘ q` and
`c i := toChart e (T i)`. This is a genuine p.309 push-off of the chain's radialized holes.

### L5 — SAME-original-hole push-off (missing; short composition, highest value)

```lean
theorem exists_same_original_holes_pushoff
    {M : Type*} [MetricSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E4 M] (p : M)
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u) (hu0 : u 0 = p)
    {ι : Type*} (f : ι → ({p}ᶜ : Set M))
    (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set ({p}ᶜ : Set M))))
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLFc : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (hcent : ∀ i, c i 0 = f i)
    (R : ℝ) (hR : 0 < R) :
    ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x)))
        (⋃ i, c i '' closedBall (0 : E4) 1)
```

Proof route (all pieces exist, modulo the `MetrizableSpace → MetricSpace` choice and the
DS-019/DS-018 coherence note in §5.3):

1. DS-020: `u`, `hu`, `hu0`, `Countable ι`.
2. `punctureChartedSpace p` + `contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4`
   (or the corresponding hypotheses of the theorem): the instances for DS-019.
3. DS-019 with `R`: `H : P ≃ₜ P`, `q : ι → P0`, `H(f i) = punctureMap u hu (q i)`, `q` injective,
   LF, bounded, finite superlevels.
4. Define `c' i := (c i).trans H.toOpenPartialHomeomorph`; DS-018's helper lemmas give
   `closedBall 0 2 ⊆ (c' i).source`, `c' i 0 = H (c i 0) = H (f i) = punctureMap u hu (q i)`,
   the exact image formula, pairwise disjointness and LF (the terminal's `H` is not used — only
   the generic lemmas).
5. `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff u hu R hR q hbound c' …`
   gives `F` on `{u 0}ᶜ` with endpoint range disjoint from `⋃ c' i '' closedBall 1`.
6. DS-016 `conjugate_avoids_original H F … B D` with
   `B := ⋃ i, c i '' closedBall 0 1`, `D := ⋃ i, c' i '' closedBall 0 1`:
   `H '' B = D` by the image formula; `range F(1) ∩ D = ∅`; conclude the conjugate `Ψ` avoids
   the original holes `B`.

This is the SAME-original-hole push-off that the DS-016/DS-018/DS-019/DS-021 dispatch is
assembling. It is conditional on the original hole charts `c : ι → OpenPartialHomeomorph E4 P` and
the locally finite center family `f`; those are **not** produced by the final theorem's
hypotheses (see §8).

### L6 — punctured-chart variant (missing; short but structural)

If one insists on using the chain with `X = P`, the chain must accept a punctured chart
`v : P0 → P` instead of `u : E4 → X`:

```lean
theorem whole_original_family_puncturedChart
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {v : P0 → M} (hv : Topology.IsOpenEmbedding v)
    {ι : Type*} [Countable ι] (q : ι → P0)
    (hinj : Function.Injective q) (hLF : LocallyFinite fun i => ({q i} : Set P0))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ H : P0 ≃ₜ P0, ∃ T : ι → RegularRayChart M 3,
      (∀ i, (T i).center = v (H (q i))) ∧
      LocallyFinite (fun i => (T i).tube) ∧
      (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)
```

This is `DSCompose.whole_original_family` with `u` replaced by the open embedding
`v := PunctureClosedMargin.punctureMap u hu : P0 → {u 0}ᶜ` and `M := {u 0}ᶜ`. It removes the
chart-origin mismatch of §3.2; the push-off would then need the same punctured-chart
generalization. Alternatively, keep the compact `M`/`u` and Route B, which already has the
correct ambient.

### L7 — S2 realization (missing; deep)

```lean
theorem actualPunctureOpenImmersionInput
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
    (p : M) : ActualPunctureOpenImmersionInput p
```

This is the Lees equal-dimensional topological open-immersion theorem specialized to the actual
puncture. It is a multi-theorem formalization (handle induction, Theorems A/B/C,
Edwards–Kirby), not a corollary of the chain. The source review says the chain and push-off
cover the p.307–309 geometric input, but the realization theorem itself is the missing producer.

### L7′ — direct noncompact smoothing theorem (missing; deep, alternative to L7)

```lean
theorem noncompact_rank_four_smoothing
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] (p : M) :
    ConnectedSpace P → NoncompactSpace P → SecondCountableTopology P → MetrizableSpace P →
    (actualPunctureTangent p).IsTrivial →
    ∃ c : ChartedSpace E4 P, letI := c; IsManifold (𝓘(ℝ,E4)) ∞ P
```

This is the second residual input of
`exists_actual_puncture_smoothing_of_microbundle_inputs`; it is the noncompact rank-four
smoothing theorem (Freedman p.366 Corollary 1.2), not proved. The tangent-triviality premise is
discharged by `actualPunctureTangent_isTrivial`. This route avoids S2 but is not easier: it
still needs the relative handle lifting / C producer assembly, and it does not give the product.

### L8 — bare proper product (missing; deep)

The `product` argument of
`poincare_of_actual_smoothing_and_bare_proper_product`: for every `U`, `c` and the actual
`CappedCylinder` data, `Nonempty (CappedCylinder U ≃ₜ P × I)`. This is the Freedman §10 /
Casson–DET product theorem for the literal capped construction. It is the second hard input and
is independent of S2 and of the chain.

## 8. Honest verdict

**The final theorem is not within reach of the current estate, and closing the DS-012 chain
(including L1–L4) would not change that.** Reasons, in order:

1. The chain and the whole-hole push-off are a formalization of Lashof pp. 307–309. That is one
   geometric input to the *classical proof* of S2. They do not prove S2, and there is no formal
   implication from them to `ActualPunctureOpenImmersionInput`.
2. Even S2 only gives a smoothing. The mainline still needs the bare proper product, which is the
   Freedman §10 / Casson–DET content and is OPEN. The direct noncompact-smoothing route (L7′)
   avoids S2 but replaces it with another unproved deep theorem; the compact-engulfing
   alternative is also OPEN and not wired to the endpoint.
3. The chain and the push-off are *conditional on geometric input that the final theorem does not
   supply*: the chain needs a locally finite family of original centers `f i` in a contractible
   charted ambient, and the SAME-hole push-off needs original hole charts `c i : E4 ⇸ P` with
   centers `f i`, closed-ball-2 sources, pairwise disjoint carriers and local finiteness. These
   holes are the points omitted in Lashof's immersion-theorem induction; producing them from a
   homotopy 4-sphere is part of the Freedman/Casson machinery, not of the chain. DS-020 produces
   the chart `u`, countability and finite-bad control, but not the holes or the centers.
4. The `ContractibleSpace M` of the compression is false at the final `M`; the correct space is
   the puncture `P`. The chain's canonical chart `u : E4 → M` with `u 0 = p` does not land in `P`,
   so the chain's ambient bookkeeping does not literally match the final puncture chart (L6).
5. The mainline has **no import edge** to any of the research modules. The chain is not on the
   final theorem's dependency graph; it is a parallel research construction. Any use requires
   an explicit new bridge, which does not exist today.

**Single highest-value next lemma.** On the current trunk, the highest-value feasible lemma is
**L5** (`exists_same_original_holes_pushoff`): it turns the reviewed whole-hole push-off plus
DS-019/DS-018/DS-016 into the SAME-original-hole push-off, which is the exact Lashof p.309 input
the S2 route needs. It is a short composition of existing pieces (no new mathematics), and it
closes the one milestone the DS-016/018/019/021 dispatch is actually assembling. If the chain's
own `T` family is the chosen input instead, the analogous milestone is **L4** with L1–L3 as its
short prerequisites.

For the *final theorem*, there is no single next lemma: the two remaining obligations are the
S2 realization (L7) and the bare proper product (L8), both deep theorems, not lemmas. Any claim
that the chain closes the final theorem, or that `M` is contractible, should be rejected.

## 9. Ten-line summary

1. The target is exactly `∃ p : M, ({p}ᶜ : Set M) ≃ₜ E4`, by `poincare4d_iff_euclidean_puncture`.
2. The soft prerequisites (compactness, metrizability, puncture atlas, contractibility of `P`) are CLOSED in stable435.
3. `ContractibleSpace M` is false for the final `M`; the chain must be instantiated at `P = {p}ᶜ`.
4. The chain's canonical chart `u : E4 → M` with `u 0 = p` does not land in `P`; this is a real ambient mismatch (L6).
5. The chain concludes a family of ray charts at radialized centers, not `P ≃ₜ E4`, not an immersion, not a smoothing.
6. The whole-hole push-off is Lashof p.309: an isotopy of `{u 0}ᶜ` into an open set missing the holes; it is one input to S2.
7. S2 is the unproved Prop `ActualPunctureOpenImmersionInput`; the chain/push-off are geometric inputs to its classical proof, not the theorem.
8. Even S2 gives only a smoothing; the mainline still needs the bare proper product (Freedman §10/DET), which is OPEN.
9. There is no formal edge from the research chain/push-off modules to the stable435 mainline; the final theorem is not within reach.
10. Highest-value feasible next lemma: L5, the SAME-original-hole push-off composition; the final theorem still needs L7 (S2) and L8 (product).

---

## CORRECTION (round 113) — two errors in this audit

**1. "The final theorem is not within reach" is WRONG as stated.**  The four-dimensional
*topological* Poincaré theorem is **proven mathematics** (Freedman, J. Differential Geom. 17 (1982)).
What is missing is **formalization work in this library**, not a mathematical obstruction.  The correct
statement of the gaps is:

* the S2/smoothing input (`ActualPunctureOpenImmersionInput`, or the direct noncompact smoothing
  theorem) is **not yet formalized** here;
* the bare proper product (`CappedCylinder U ≃ₜ P × I`, Freedman §10 / DET) is **not yet
  formalized** here;
* there is no import edge from the research modules to the stable435 mainline **yet**.

These are engineering/formalization gaps of known mathematical content — not open problems.  The
audit's verdict line ("the final theorem is not within reach of the current estate") must be read as
"not yet formalized with the current library", never as "mathematically unreachable".  No conclusion
about mathematical reachability should be drawn from the state of this library.

**2. The L5 assembly duplicates Codex's already-compiled producer.**  Codex's
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff` (in
`codex/research/git_codex/original_puncture_whole_holes/`) proves the SAME-original-hole push-off with
**strictly weaker hypotheses**: it takes only `(p) [ContractibleSpace {p}ᶜ] (c) (hc) (hsep) (hLF)`
and *derives* the chart `u`, the countability, the centre family `i ↦ c i 0`, its injectivity and local
finiteness, and the normalization internally.  My L5 (`workers/SameHolePushoff.lean`) instead takes
`u, hu, hu0, f, hf, hLF, hcent, R, hR` as inputs, so it is a weaker, redundant variant of the same
theorem.  The duplicate is recorded here so the integrator does not double-count it; Codex's producer
is the one to use, and my L5's only residual value is as an independent cross-check of the
`DS-016/018/019/020 + WholeOriginalHolesPushOff` interfaces (which it does confirm, since it assembles
the same six steps through the same compiled modules).
