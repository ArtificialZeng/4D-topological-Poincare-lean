# DS-012 ambient radialization — handoff

Task: `/Users/zeng/Lean4D-worktrees/integration/coord/tasks/DS-012-AMBIENT-RADIALIZATION.md`
(integration commit `4ba190dbbb76cfb56f942c28c62778bd961bc7a5`).

## Proof commit

`89ef25d847f8ccf732b12d4ae81a95a5b9137434` on `agent/deepseek` (the last commit touching
`research/git_deepseek/DS-012-ambient-radialization/AmbientRadial.lean`).

* source `AmbientRadial.lean` SHA256:
  `6d654115f576f28c0b11647f9bde1f58a17192629ad56ed315ebc8ba7285d53a`
* environment `coord/handoffs/DS-012-environment.json` SHA256:
  `00e8b5a571631809c7c78ad0821eae71d3f67e98eb48de8f69dc03d5c41f8881`
* author receipt of the final state: `coord/milestones/DS-012-INF3/20261018T174648Z`
  (`AUTHOR_KERNEL_PASS_PENDING_PEER`, 51 owned declarations, only
  `propext, Classical.choice, Quot.sound`; the receipt's `AllOwned.lean`/`AmbientRadial.olean`
  are the object-level evidence).

Compile command (from the worktree root):

```
python3 tools/lean_check.py --task <TASK> --environment coord/handoffs/DS-012-environment.json \
  research/git_deepseek/DS-012-ambient-radialization/AmbientRadial.lean
```

## Delivered statements (exact)

```
E4 := EuclideanSpace ℝ (Fin 4),  P0 := ({0}ᶜ : Set E4),  bound := 5/16,
posRay (x : E4) := {y : E4 | ∃ t : ℝ, 0 < t ∧ y = t • x}

exists_ambient_radialization_core (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, bound ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < bound) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite)
```

with `[Countable ι]` (arbitrary, empty/finite/infinite all valid).

Calibrations (the same `H` mechanism, nonempty and nonvacuous):

```
calibration_fin2 :  ∃ H, (four conclusions for q2) ∧ ¬ (H (q2 0) = q2 0 ∧ H (q2 1) = q2 1)
   -- q2 0 = (3/32)e0, q2 1 = (1/32)e0 (collinear)
calibration_infinite : ∃ H, (four conclusions for qInf) ∧ ¬ (∀ n, H (qInf n) = qInf n)
   -- qInf n = (1/(16(n+1))) e0, with qInf_locallyFinite, qInf_inj, qInf_bound
```

## Proof route (all pieces compiled)

1. `exists_neighborhoods` — DS003 `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`
   on the original singleton family inside the bound;
2. `exists_ball` — elementary metric shrinking (ball avoids the origin, stays in the neighbourhood
   and the bound);
3. `exists_radial_selection` — `CountableRadialSelection.exists_disjoint_positive_stems` through an
   injection `ι ↪ ℕ` (the contract's prescribed device; unused `ℕ` indices get `univ`);
4. `exists_punctured`/`exists_moves` — `BoundedFinitePointMove.exists_move_in_open` restricted to
   `P0` (the moves fix the origin, since the balls avoid it);
5. `exists_paste` — the locally finite pasting on the disjoint closed supports (choice-based pasted
   map; support invariance; round trips; pointwise continuity with
   `ContinuousWithinAt.congr_of_eventuallyEq` on the support and the trivial within-filter on the
   open complement);
6. `finite_of_isCompact_of_locallyFinite` — the compact/ball-cover engine for the fourth conclusion
   (its statement must use explicit set-builders; `Subtype.val ⁻¹' K` causes a `whnf` blow-up).

## What is NOT done / not claimed

* **Arbitrary positive bound `R`** in the core theorem (the contract "prefers" it): the delivered
  theorem is the exact `5/16` specialization, with `bound := 5/16` as a definition.  The
  construction is uniform in `R > 0`; the generalization would rename `bound` to a parameter
  throughout and re-run `exists_neighborhoods`/`exists_ball`/the core; it was not performed.
* no integration acceptance, no peer review: the receipt status is author-side
  `AUTHOR_KERNEL_PASS_PENDING_PEER`.
* the original Freedman/Poincaré theorem is **unproved**; this module is the ambient radialization
  consumer only.

## Reused frozen sources (as prescribed by the contract)

* `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings` — `DS003CorridorsReview`,
  independently rebuilt receipt `DS-001-DS003-REVIEW/20261018T121304Z`;
* `CountableRadialSelection.exists_disjoint_positive_stems` — source commit
  `c6951702efbdedeb4e8598ec1e7dce2dbfa99618`, source SHA
  `e8e7b57d9dfca362b70bd4b75ebb5ccdb016384f7345cb0aac8c77477ff35eb2`, peer FINAL
  `bdcaa870ad1050ae7427ecbf01aa2510de13141a311f64e19b190d46e8344e04`;
* `BoundedFinitePointMove.exists_move_in_open` — root acceptance `782f2cbce089a82715df333a575efdbb23385bd2`,
  frozen peer objects `codex/research/git_codex/bounded_finite_point_move_peer/evidence/objects`.

`deps/` in the scope holds the verbatim copies used to compile those sources into the task's
objects directory (`LocallyFinitePasting` is not needed by the final route; it is kept for
reference).

## Update (round 88): the arbitrary-bound general theorem delivered

The preferred arbitrary positive bound is now compiled as well:

```
exists_ambient_radialization_gen (R : ℝ) (hR : 0 < R) (q : ι → P0)
    (hinj : Function.Injective q) (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ H : P0 ≃ₜ P0,
      (∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x) ∧
      (∀ i, ‖(H (q i) : E4)‖ < R) ∧
      (∀ i j, i ≠ j → Disjoint (posRay (H (q i) : E4)) (posRay (H (q j) : E4))) ∧
      (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖(H (q i) : E4)‖}.Finite)
```

by **scaling reduction** with `c := (5/16)/R` from the `5/16` core:

* `scaleE4 c hc := Homeomorph.smul (Units.mk0 c hc)` (note: `Homeomorph.smul` takes a **unit**, not a
  nonzero scalar); it fixes the origin, and `exists_punctured` restricts it to `P0`;
* `posRay_smul` (positive multiples have the same whole ray) and
  `LocallyFinite.image_homeomorph` (a homeomorphism carries locally finite families);
* `scaleP0`/`scaleP0_norm`/`scaleP0_posRay`, the conjugate `S.trans (H'.trans S.symm)`
  (`trans` composes left-to-right), and the inverse-scaling identity
  `(S⁻¹ y : E4) = c⁻¹ • y`.

New proof commit: `bfb9d690c63698ac25bc149afd619d2bb94a20de`; source SHA256
`7e75fcffcff2505a0e4efb9ef76cc9fd2f79525041addafb0c8901c315afa582`; receipt
`coord/milestones/DS-012-GEN3/20261018T175133Z` (**75 owned declarations**, author status
`AUTHOR_KERNEL_PASS_PENDING_PEER`, only `propext, Classical.choice, Quot.sound`).  The submission
entry `coord/orchestrator/inbox/DS-012.json` now points at this commit and these hashes.

So DS-012 delivers: the `5/16` core (`exists_ambient_radialization_core`), the arbitrary-`R` general
theorem, and both calibrations (`calibration_fin2`, `calibration_infinite`).  Not done: peer review
and integration acceptance; the original Freedman/Poincaré theorem remains unproved.

## Submission mechanics (important, round 95)

`docs/GIT_TASK_INTAKE.md` states that the automated proof intake reads **only**
`refs/heads/agent/codex` and `refs/heads/agent/claude` (owner bindings `codex`/`claude`).  This
session's branch is `agent/deepseek` with owner `deepseek`, so `coord/orchestrator/inbox/DS-012.json`
on this branch is **not scanned** by the automated scheduler; it is schema-conformant and ready, but
it needs to be relayed/merged by the integration side (as happened for DS-010, whose acceptance was
recorded as MERGED after manual integration).  Conformance verified locally: exactly the seven
top-level envelope keys, 40-hex `candidate_sha`/`base_sha` (ancestors of this branch's HEAD),
64-hex source SHA256 matching the blob in the proof commit `2cd5fd4f…`, and the contract keys
`theorem_statement`, `mathematical_source`, `dependencies`, `allowed_paths`, `sources`.

No further mechanical step is available to this session; the handoff commit (this update) and the
inbox file are the deliverables for the integrator.

## Final state (round 98)

Proof commit `2ac0f0ac944d72ef139271ec47df6d6807dfce04` (98 owned declarations, receipt
`coord/milestones/DS-012-COHER/20261018T175555Z`): the `5/16` core, the arbitrary-`R` general
theorem (with its own nonempty calibration `calibration_general`), the consumer structure
`AmbientRadialization` with `exists_ambient_radialization`, the two contract calibrations, and the
**coherence theorem `core_from_gen`** (the general theorem specializes to the core statement — no
statement drift between the two deliverables).  The submission entry is synced to this commit.

## Consumer bridge to DS-015 (round 101)

DS-015's contract asks for a chart family from `q : ι → P0` under exactly two hypotheses:

1. `∀ ε > 0, {i | ε ≤ ‖q i‖}` finite;
2. `∀ i j, i ≠ j → ∀ a > 0, q i ≠ a • q j`.

These are **precisely** the fourth and third conclusions of a radialization, and the equivalence of
(2) with whole-ray disjointness is the bridge proved here:

* `AmbientRadialization.no_positive_multiple` — disjoint rays forbid `H (q i) = a • H (q j)`, `a > 0`;
* `AmbientRadialization.generic_hypotheses` — the pair (1)+(2) for the image family.

So the composition is: original `q` (injective, locally finite, inside the bound) → radialization
`R` (DS-012) → apply DS-015 to the image family `i ↦ R.H (q i)`, whose chart centers are the
radialized centers and whose ranges are pairwise disjoint/whole and locally finite.  Receipt
`DS-012-BRIDGE/20261018T181915Z` (100 declarations).

## End-to-end composition with DS-015 (validated, round 103)

DS-015's checkpointed source (`research/git_deepseek/DS-015-generic-punctured-family/sources/
GenericPuncturedRayFamily.lean` on `agent/deepseek-6`) has the main theorem

```
GenericPuncturedRayFamily.exists_regular_ray_family (q : ι → P)
    (hfinite : ∀ ε > 0, {i | ε ≤ ‖q i‖}.Finite)
    (hsep : ∀ i j, i ≠ j → ∀ a > 0, q i ≠ a • q j) :
    ∃ R : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3,
      (∀ i, (R i).center = q i) ∧ (ranges inside 3‖q i‖) ∧ (pairwise disjoint whole ranges) ∧
      LocallyFinite (fun i => range (R i).F)
```

whose two hypotheses are **exactly** my `AmbientRadialization.generic_hypotheses`.  The compiled
composition `Composition.lean` (this scope, audited with the combined environment
`coord/handoffs/DS-012-composition-environment.json`, receipt
`DS-012-COMPOSE/20261018T182305Z`, 1 owned declaration, standard three axioms) proves:

```
DSCompose.end_to_end (q) (hinj) (hLF) (hbound) :
    ∃ H : P0 ≃ₜ P0, ∃ R : ι → RegularRayChart P0 3,
      (∀ i, (R i).center = H (q i)) ∧ (ranges inside 3‖H (q i)‖) ∧
      (pairwise disjoint whole ranges) ∧ LocallyFinite (fun i => range (R i).F)
```

so from the ORIGINAL injective locally finite in-bound centers one obtains, by a single construction,
both the ambient radialization `H` and the whole proper ray chart family with centers `H (q i)`.
This is the first end-to-end validation of the DS-012 consumer chain against another worker's
checkpointed output.  (DS-015 itself is SUBMITTED, not accepted; this composition uses its
checkpointed source as a proof-development reference, not as an accepted dependency.)

## THE WHOLE ORIGINAL-CENTER FAMILY (round 105) — the registry's open item, constructed

`WholeOriginalFamily.lean` (audited, receipt `DS-012-WHOLE-FAMILY/20261018T182622Z`, 1 owned
declaration, standard three axioms; environment `coord/handoffs/DS-012-whole-family-environment.json`):

```
DSCompose.whole_original_family {M} [TopologicalSpace M] [T2Space M]
    {u : E4 → M} (hu : Topology.IsOpenEmbedding u) {ι} [Countable ι] (q : ι → P0)
    (hinj) (hLF) (hbound) :
    ∃ H : P0 ≃ₜ P0, ∃ T : ι → RegularRayChart ({u 0}ᶜ : Set M) 3,
      (∀ i, (T i).center = punctureMap u hu (H (q i))) ∧
      LocallyFinite (fun i => (T i).tube) ∧
      (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)
```

i.e. from the original centers (in the punctured chart model, injective, locally finite, inside the
bound) and the **same original open chart u**, one obtains a genuine ambient radialization `H` and a
**locally finite pairwise disjoint family of whole proper ray charts on the ORIGINAL manifold**, with
centers the transported radialized centers.  This is exactly the "global original-center family" that
every registry entry listed as open, built from the merged producers:

* my DS-012 radialization (four conclusions) + the DS-015 checkpointed chart producer (its exact
  two hypotheses are my conclusions — `Composition.lean`),
* the merged `CX-PUNCTURE-CLOSED-MARGIN` transport (`transportRegularRayChart`,
  `transport_family_geometry`) through the original chart `u`.

Caveats (honest): the input `q` is the centers already in the chart model — the passage from the
original centers in `M` through the merged `CX-ORIGINAL-CENTER-COMPRESSION` is the remaining
composition step (not yet done); DS-015 itself is SUBMITTED (used as a checkpointed proof reference);
and no acceptance is claimed.  **Also note**: the `radial_family_joint_bank` and other banks contain a
stale `AmbientRadial.olean`; my objects directory must come FIRST in `LEAN_PATH`.

## THE FULL ORIGINAL-CENTER CHAIN (round 110) — compression + radialization + charts, compiled

`Chain.lean` (audited, receipt `DS-012-CHAIN-ALL/20261018T183712Z`, 3 owned declarations, standard
three axioms; environment `coord/handoffs/DS-012-chain-environment.json`):

```
DSCenterChain.original_centers_to_charts (hu : IsOpenEmbedding u) (f : ι → M) (hf) (hLF)
    (hbad : {i | f i ∉ cell}.Finite) :
    ∃ H_M : M ≃ₜ M, ∃ q : ι → P0,
      (∀ i, u (q i) = H_M (f i)) ∧ (∀ i, ‖q i‖ < 5/16) ∧ Function.Injective q ∧
      LocallyFinite (fun i => {q i}) ∧
      ∃ H : P0 ≃ₜ P0, ∃ T : ι → RegularRayChart ({u 0}ᶜ) 3,
        (∀ i, (T i).center = punctureMap u hu (H (q i))) ∧
        LocallyFinite (fun i => (T i).tube) ∧ (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube)
```

for `M` a metric charted contractible Hausdorff space, `u` the ORIGINAL open chart, and `cell` the
small punctured chart cell.  This is the complete consumer chain in one theorem: the merged
`CX-ORIGINAL-CENTER-COMPRESSION` places the original centers in the cell, the coordinates avoid the
puncture and lie inside the bound, my DS-012 radialization separates the whole positive rays, and the
merged `CX-PUNCTURE-CLOSED-MARGIN` transport produces the whole proper ray chart family on the
original manifold with locally finite pairwise disjoint tubes.  Inputs are honest: the finite bad set
is the compression's own requirement, no Countable/Nonempty assumption beyond `[Countable ι]`, no
supplied charts or movers, and the conclusion is the actual family (not a restatement).

## Next consumer identified (round 111): the whole-hole push-off

Codex's frozen `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` (under
`codex/research/git_codex/whole_original_holes_pushoff/`) consumes exactly:

```
(u) (hu) (R : ℝ) (hR : 0 < R) (q : ι → P0) (hbound : ∀ i, ‖q i‖ < R)
(c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ)) (hc : ∀ i, closedBall 0 2 ⊆ (c i).source)
(hsep : Pairwise (fun i j => Disjoint (c i '' closedBall 0 2) (c j '' closedBall 0 2)))
(hLF : LocallyFinite (fun i => c i '' closedBall 0 2))
(hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i))
: ∃ Ψ : C(I × ({u 0}ᶜ), ({u 0}ᶜ)), Ψ (0,·) = id ∧ (∀ t, IsOpenEmbedding (Ψ (t,·))) ∧
  Disjoint (range (Ψ (1,·))) (⋃ i, c i '' closedBall 0 1)
```

My `original_centers_to_charts` supplies `q`, `hbound`, the radialization and the **whole proper ray
chart family** `T`, whose centers are exactly `punctureMap u hu (H (q i))` — the same form as
`hcenter`.  The missing bridge is the conversion of each `RegularRayChart` `T i` into an
`OpenPartialHomeomorph E4 ({u 0}ᶜ)` chart `c i` with:

* `c i 0 = (T i).center` (the chart's origin at the axis point `F (1, 0)`),
* `closedBall 0 2 ⊆ (c i).source` (a uniform model ball inside the chart source, via the fixed
  linear identification `E4 ≃ ℝ × EuclideanSpace ℝ (Fin 3)` and the ray chart's domain),
* `c i '' closedBall 0 2` pairwise disjoint and locally finite (from the chart family's disjointness
  and local finiteness of the whole domains).

Then the push-off applies verbatim, giving the actual isotopy of the punctured manifold whose
endpoint range avoids the SAME original closed unit chart balls — the "SAME-original-hole push-off"
that the current integration dispatch (DS-019/020/021) is assembling from the other side.  This
bridge is the next composition task on this trunk.

## L5 DELIVERED (round 112): the SAME-original-hole push-off, integrated

`workers/SameHolePushoff.lean` (audited, receipt `DS-012-L5/20261018T190801Z`, standard three axioms;
environment `coord/handoffs/DS-012-L5-environment.json`):

```
exists_same_original_holes_pushoff {M} [MetricSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E4 M] (p : M) [ContractibleSpace ({p}ᶜ : Set M)] (u : E4 → M)
    (hu : IsOpenEmbedding u) (hu0 : u 0 = p) {ι} (f : ι → {p}ᶜ) (hf) (hLF)
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ)) (hc) (hdisj) (hLFc) (hcent)
    (R : ℝ) (hR : 0 < R) :
    ∃ Ψ : C(I × {p}ᶜ, {p}ᶜ), (∀ x, Ψ (0,x) = x) ∧
      (∀ t, IsOpenEmbedding (Ψ (t,·))) ∧
      Disjoint (range (Ψ (1,·))) (⋃ i, c i '' closedBall 0 1)
```

the SAME-original-hole push-off (Lashof p. 309) — the S2 audit's highest-value feasible lemma —
assembled from all four CLI workers' compiled outputs:

1. **DS-020** `countable_of_locallyFinite_singletons` (countability from local finiteness);
2. puncture `ChartedSpace` derived internally (`TopologicalSpace.Opens.instChartedSpace`);
   `ContractibleSpace {p}ᶜ` is the single authorized extra hypothesis;
3. **DS-019** `exists_end_normalization` → `H`, `q`, `punctureMap u hu (q i) = H (f i)`, `‖q i‖ < R`;
4. **DS-018** `transportedChart` → `c' := c.trans H` with source/disjointness/LF/centre lemmas;
5. the merged `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` → the push-off `F`;
6. **DS-016** `PushOffConjugation.conjugate_avoids_original` → the conjugate avoiding the ORIGINAL
   holes.

The worker additionally verified by an `example` ascription that the compiled type is definitionally
the audit's L5 statement plus exactly that one hypothesis, and that `ChartedSpace E4 {p}ᶜ` is derived
(stronger than assuming it).  Two independent declarations audits agree: only
`propext, Classical.choice, Quot.sound`.

## Correction (round 113, after Codex's feedback)

**L5 is a duplicate.**  Codex's already-compiled
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`
(`codex/research/git_codex/original_puncture_whole_holes/OriginalPunctureWholeHoles.lean`) proves the
SAME-original-hole push-off with strictly weaker hypotheses: it takes only `(p)
[ContractibleSpace {p}ᶜ] (c) (hc) (hsep) (hLF)` and derives the chart `u`, the countability, the
centre family `i ↦ c i 0`, its injectivity/local finiteness and the normalization internally, whereas
my `SameHolePushoff.lean` takes `u, hu, hu0, f, hf, hLF, hcent, R, hR` as inputs.  The L5 entry above
must therefore **not** be counted as a new deliverable; its remaining value is an independent
cross-check of the `DS-016/018/019/020 + WholeOriginalHolesPushOff` interfaces, which it does confirm
by assembling the same six steps through the same compiled modules.

The `S2-GAP-AUDIT.md` verdict "the final theorem is not within reach" is also corrected there: the
four-dimensional topological Poincaré theorem is **proven mathematics** (Freedman 1982); the missing
pieces are formalization gaps (the S2/smoothing input, the DET proper product, the import edge to the
stable435 mainline), not mathematical obstructions.
