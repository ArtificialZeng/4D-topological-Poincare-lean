# TARGET — DS-001 proper tubes: the exact Lean contract

Status: `SOURCE_AUDIT` plus one `AUTHOR_KERNEL_PASS_PENDING_PEER` assembly lemma.
No peer acceptance, no integration, no original-theorem claim.

This file fixes the *exact* statements that the next implementation must prove, in consumer
order. It is deliberately written against Lashof's printed pp. 307–309 (Aarhus 1970; the
identical text is at AMS 1971 printed pp. 142–143), not against a paraphrase.

---

## 0. What is already proved here and is immediately consumable

`research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean` (275 lines) proves two
declarations. Both are in namespace `LashofTubeAssembly`.

### 0.1 Local finiteness selects at most one closed tube

```lean
theorem exists_isOpen_meets_at_most_one
    {ι : Type*} {T : ι → Set M}
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ i j, (U ∩ T i).Nonempty → (U ∩ T j).Nonempty → i = j
```

This is the exact point-set content of p. 309 “only a finite number of tubes meet any
compact set”: closedness upgrades “`x` is not in `T i`” to a neighbourhood, and local
finiteness reduces the infinitely many tubes to finitely many. It uses *closed* tubes;
open tubes would not suffice for the selection statement as used below.

### 0.2 Lashof p. 309: the simultaneous push isotopy

```lean
theorem exists_simultaneous_isotopy
    {ι : Type*} (T D : ι → Set M) (F : ι → unitInterval → M → M)
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T)
    (hDsub : ∀ i, D i ⊆ T i)
    (hFcont : ∀ i, Continuous (Function.uncurry (F i)))
    (hFemb : ∀ i t, IsOpenEmbedding (F i t))
    (hFzero : ∀ i, F i 0 = id)
    (hFout : ∀ i t, ∀ x, x ∉ T i → F i t x = x)
    (hFmap : ∀ (i : ι) (t : unitInterval) {x : M}, x ∈ T i → F i t x ∈ T i)
    (hDmiss : ∀ i, Disjoint (range (F i 1)) (D i)) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, D i)
```

Reading of the hypotheses, which are the *conclusions of the per-tube construction*, not
the desired global conclusion:

| hypothesis | geometric meaning | source |
|---|---|---|
| `hclosed`, `hdisj`, `hlf` | a locally finite pairwise disjoint family of closed tubes in the ORIGINAL `M` | p. 308 step 7 + p. 309 |
| `hDsub` | each prescribed disc lies in its tube | p. 308 “contains a small disc … in its interior” |
| `hFcont`, `hFemb`, `hFzero` | a genuine isotopy of `M` through open embeddings, starting at the identity | p. 309 “isotopy of H^m” |
| `hFout` | the tube push is the identity outside its tube, so it glues to the rest of `M` | p. 309 “fixed in a neigh of the boundary” |
| `hFmap` | the tube push stays inside its tube, so distinct tubes cannot collide | p. 309 “disjoint union” |
| `hDmiss` | the tube push moves the disc off itself | p. 309 “deforms H^m into H^m − disc” |

The conclusion is exactly p. 309: one isotopy of the original ambient space, through open
embeddings, whose time-one image misses every disc. The theorem is a *consumption* result.
It does not produce the tubes, their local flatness, or the per-tube pushes. No field of any
structure and no hypothesis contains the conclusion `∃ Ψ`.

---

## 1. The missing geometric producer (p. 308 step 7), stated exactly

The source asserts, without proof, the induction that produces the tubes. Here is the exact
statement that has to be proved. It is *not* a restatement of the consumer: its conclusion
is tube/disc/homeomorphism data, not an isotopy.

```lean
/-- The half-space model: `m = k + 1`. -/
abbrev HalfSpace (k : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) := {p | 0 ≤ p.1}

/-- The prescribed disc in the model, in the interior of `HalfSpace k`. -/
abbrev modelDisc (k : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
  {p | (p.1 - 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8) ^ 2}

/-- **Lashof p. 308 step 7, exact missing premise.**
A locally finite family of prescribed points in a connected noncompact topological
`(k+1)`-manifold, each reachable by a proper path, admits a locally finite pairwise
disjoint family of closed flat tubes homeomorphic to the half-space, each containing a
prescribed closed disc in its interior and glued along its boundary.

NOT PROVED HERE. -/
theorem exists_locally_finite_disjoint_flat_tubes
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
    [ConnectedSpace M] [NoncompactSpace M]
    {ι : Type*} [Countable ι] (p : ι → M)
    (hlf : LocallyFinite fun i => ({p i} : Set M))
    (hesc : ∀ i, ∃ r : C(Set.Ici (0 : ℝ), M), r ⟨0, le_rfl⟩ = p i ∧ IsProperMap r) :
    ∃ (T D : ι → Set M) (e : ∀ i, T i ≃ₜ HalfSpace k),
      (∀ i, IsClosed (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      LocallyFinite T ∧
      (∀ i, IsClosed (D i)) ∧
      (∀ i, D i ⊆ interior (T i)) ∧
      (∀ i, e i '' (Subtype.val ⁻¹' D i) = modelDisc k) ∧
      (∀ i, e i '' (Subtype.val ⁻¹' frontier (T i)) = frontier (HalfSpace k))
```

Remarks that the implementer must keep:

* `hesc` is exactly the p. 307 step 6 input: *some* proper path from each `p i`. It is not
  used by the consumer. It is used by the producer, and it is **not** a locally flat ray,
  an embedding, a tube, a disjointness statement or a local finiteness statement for tubes.
* The conclusion is a *new choice* of tubes. The source at p. 308 says “we can inductively
  construct locally flat paths … which do not intersect. Further we can construct normal
  tubes which are disjoint.” It does not straighten the p. 307 paths.
* The induction step needs a geometric lemma that is not in the source and not in Mathlib;
  see §3. Without it the producer is not derivable from `hesc` (parallel rays are a counter-
  example to *any* claim that given proper paths become disjoint and locally finite).
* The boundary condition `e i '' frontier (T i) = frontier (HalfSpace k)` is not cosmetic.
  It is what makes the per-tube push (which is fixed near `frontier (HalfSpace k)`) glue to
  the identity outside the tube. Without it, the patched map is discontinuous at `∂T i`.

---

## 2. The two Euclidean ingredients that remain

### 2.1 The “obvious isotopy of H^m” (p. 309), stated exactly

```lean
/-- **Lashof p. 309, the model push.  PROVED** in `TubeAssembly.lean` as
`LashofTubeAssembly.exists_halfspace_push`. -/
theorem exists_halfspace_push (k : ℕ) :
    ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)),
      Continuous (Function.uncurry Φ) ∧
      Φ 0 = id ∧
      (∀ t, IsOpenEmbedding (Φ t)) ∧
      (∀ t p, p.1 ≤ 1 / 4 → Φ t p = p) ∧
      Disjoint (range (Φ 1)) (modelDisc k)
```

**Proof (implemented).** The isotopy is the axial compression

```
Φ t (s, x) = (pushφ (1/4) t s, x),
pushφ ε t s = s                                 if s ≤ ε,
            = ((1-t)s² + 2tεs - tε²) / s        if s > ε.
```

`pushφ ε t` is strictly increasing for `t ∈ [0,1]` (derivative `(1-t) + tε²/s² > 0` on the
second branch), is the identity for `s ≤ ε`, and at `t = 1` equals
`2ε - ε²/s < 2ε`. Hence the time-one image is the half-space `{s < 1/2}`, which misses
`modelDisc k` (whose points have `s ≥ 7/8`). The image is a **smaller half-space** — a proper
subset homeomorphic to `H^m` — not a compactly supported perturbation. A compactly supported
push cannot omit a nonempty disc: on a connected noncompact manifold an injective continuous
map that is the identity outside a compact set is surjective (proper ⇒ closed image;
invariance of domain ⇒ open image; connectedness ⇒ clopen). So the compression is forced to
be “unbounded to infinity”, and this is consistent with the closed-tube boundary condition
because the map is exactly the identity on the collar `{s ≤ 1/4}`.

The same file proves the reusable lemmas `pushφ_of_le`, `pushφ_of_gt`, `pushφ_zero`,
`pushφ_strictMono`, `pushφ_nonneg`, `pushφ_one_lt`, `continuous_pushφ`,
`isOpenMap_of_strictMono`, `isOpenEmbedding_pushφ`, `modelDisc_first_ge`. Official Lean
4.35.0, exit 0; all owned declarations use only `propext, Classical.choice, Quot.sound`.
Receipt: `coord/milestones/DS-001-PROPER-TUBES/20261018T095832Z/`.

### 2.2 Tube from a locally flat proper ray

```lean
/-- **Topological tubular neighbourhood of a locally flat ray.**
NOT PROVED HERE; the local-flatness predicate and the normal-microbundle argument are not in
Mathlib. -/
theorem exists_closed_tube_of_locally_flat_ray
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
    (r : C(Set.Ici (0 : ℝ), M))
    (hinj : Function.Injective r)
    (hproper : IsProperMap r)
    (hflat : LocallyFlatRay r) :
    ∃ (T : Set M) (e : T ≃ₜ HalfSpace k),
      IsClosed T ∧ Set.range r ⊆ T ∧
      e '' (Subtype.val ⁻¹' frontier T) = frontier (HalfSpace k) ∧
      -- `e` carries the ray to the axis, monotonically in the second coordinate
      (∀ t, (e ⟨r t, ‹r t ∈ T›⟩).2 = 0)
```

Two independent obligations are hidden here and must be stated separately:

1. **Local flatness** (`LocallyFlatRay r`): for every `t` there is an open `U ∋ r t` and a
   homeomorphism `U ≃ₜ EuclideanSpace ℝ (Fin (k+1))` carrying `U ∩ range r` onto a straight
   line. This is the paper's word “locally flat”; it is not defined in the excerpt.
2. **Triviality of the normal tube**: the source explicitly says “The normal tube is
   trivial and hence homeomorphic to the half-space H^m.” In TOP this is the normal
   microbundle theorem plus triviality over the contractible base `[0,∞)` (Kister; fibre
   bundles over a contractible paracompact base are trivial). Neither is in Mathlib.

### 2.3 Conjugation to the ambient space

```lean
/-- From a tube homeomorphism and the model push, build the per-tube push used by
`exists_simultaneous_isotopy`.  NOT PROVED HERE. -/
theorem exists_tube_push_of_model_push
    {k : ℕ} {M : Type*} [TopologicalSpace M]
    {T D : Set M} (hT : IsClosed T) (hD : D ⊆ interior T)
    (e : T ≃ₜ HalfSpace k)
    (hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k)
    (hfront : e '' (Subtype.val ⁻¹' frontier T) = frontier (HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦemb : ∀ t, IsOpenEmbedding (Φ t))
    (hΦfix : ∀ t p, p.1 ≤ 1 / 2 → Φ t p = p) :
    ∃ F : unitInterval → M → M,
      Continuous (Function.uncurry F) ∧
      (∀ t, IsOpenEmbedding (F t)) ∧
      F 0 = id ∧
      (∀ t x, x ∉ T → F t x = x) ∧
      (∀ t {x}, x ∈ T → F t x ∈ T) ∧
      Disjoint (range (F 1)) D
```

The boundary condition `hfront` plus `hΦfix` is what makes `F` continuous at `∂T`; this is
the precise place where the source's “fixed in a neigh of the boundary” is used. The
continuity core is now proved as `LashofTubeAssembly.continuous_of_closed_pasting` (closed
tube, continuous self-map fixing the frontier, pasted to the identity outside); what remains
for this item is the subtype plumbing of the conjugated map and its injectivity/openness.

With `exists_halfspace_push` now proved, the only unproved input to this conjugation is the
tube homeomorphism `e` together with the boundary matching `hfront` (from §2.2) and the disc
matching `hdisc`. The conjugation itself is now compiled as
`LashofTubeAssembly.exists_tube_push_of_model_push` (with the concrete model input supplied by
`LashofTubeAssembly.exists_halfspace_push_strict`), whose conclusion has exactly the
per-tube hypotheses of `exists_simultaneous_isotopy` (`Continuous (uncurry F)`,
`∀ t, IsOpenEmbedding (F t)`, `F 0 = id`, identity outside `T`, preservation of `T`, and
`Disjoint (range (F 1)) D`). The conjugation's model data are now partly formalized:
`LashofTubeAssembly.HalfSpace` and `LashofTubeAssembly.tubePush` are defined, and
`tubePush_of_mem`, `tubePush_of_not_mem`, `tubePush_mapsTo`, `tubePush_zero` are proved;
`continuous_of_closed_pasting` proves the continuity core; `tubePush_disc` proves the
disc avoidance, `tubePush_injective` the injectivity, and `tubePush_continuous` the joint
continuity. `tubePush_mapsTo_interior` proves interior preservation from the matching
predicate `InteriorMatching e` and `Φ t (interior H) ⊆ interior H`. The frontier local-identity is proved as
`tubePush_eventuallyEq_id_of_frontier`, and `isOpen_subtypeVal_image_of_subset_open` is the
subspace-to-ambient openness tool. The only remaining piece is the local-homeomorphism/
open-embedding step: the conjugate of `Φ t` on `interior T` is open. The `e`-image of an open
`S ⊆ interior T` is ambient-open (`isOpen_image_e_of_isOpen`), so no `↥H`-restriction
openness is needed; only the element chase identifying the image with
`tubePush e Φ hΦmap t '' S` remains.

---

## 3. The one genuinely missing geometric lemma

The p. 308 induction is not formal. The step that must be proved (or isolated as an explicit
geometric hypothesis) is:

> Let `M` be a connected noncompact topological `m`-manifold, `m ≥ 3`. Let `T₁,…,Tₙ` be a
> finite pairwise disjoint family of closed flat tubes homeomorphic to `H^m`, and let `q` be a
> point outside them. Then there is a locally flat proper ray from `q` to infinity in
> `M − (T₁ ∪ … ∪ Tₙ)`, with a closed flat tube disjoint from `T₁ ∪ … ∪ Tₙ`.

This is what “inductively construct” needs at each stage. It is plausible in dimension
`m ≥ 3` (there is room to push a new arc off a finite union of codimension-zero tubes), but
the source gives no proof, and the local finiteness of the whole infinite family is a
separate, global obligation: disjointness and properness of each member do **not** imply
local finiteness of the family (take the pairwise disjoint proper rays
`γₙ(x) = (x, 1/n)`, `x ≥ 0`, in `ℝ²`; every neighbourhood of the origin meets infinitely
many of them).

No proof of this lemma is claimed here. It is the honest boundary of the present audit.

---

## 4. Euclidean non-vacuity instance (compiled)

`TubeAssembly.lean` proves the following genuine instance of the consumer conclusion:

```lean
theorem LashofTubeAssembly.euclidean_omission_instance (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (modelDisc k)
```

Here `M = ℝ × ℝ^k` is a genuine `(k+1)`-manifold, the tube is the whole space `T = univ`
(so local finiteness and disjointness are trivial), the disc is the genuine closed ball
`modelDisc k = {p | (p.1-1)² + ‖p.2‖² ≤ (1/8)²}`, and `Ψ` is the model push of §2.1 fed
through the p. 309 assembly. This is a real omission, not an empty-index or empty-disc
witness; it does not exercise the multi-tube patching. The two-tube example is also compiled, as
`LashofTubeAssembly.exists_two_tube_euclidean_omission (k : ℕ)`: the tubes `{s ≤ 0}` and
`{1 ≤ s}` with the reflected/shifted compressions `pushLeft`/`pushRight` give one isotopy
through open embeddings whose time-one image misses both genuine closed discs
`(s+1)² + ‖x‖² ≤ 1/64` and `(s-2)² + ‖x‖² ≤ 1/64`. This exercises
`exists_isOpen_meets_at_most_one` (closed, disjoint, locally finite tubes with nontrivial
pushes).

The following `Ioo 0 1 × E₃` model is a hand-verified, *not compiled* two-region
illustration of the same conclusion.

**Correction (from the independent review of commit `1e4f32c1`,
Codex `research/git_codex/deepseek_ds001_kernel_review/`).** The earlier version of this
paragraph used `F t (x,y) = (x/2 + t/4, y)`, whose time-zero map is `(x/2, y)`, **not** the
identity. The formula below is the corrected one. The compiled witness
`euclidean_omission_instance` is unaffected and is the primary non-vacuity witness; this
hand-verified illustration is retained only as an additional multi-region sketch.

Let `E₃ = EuclideanSpace ℝ (Fin 3)` and `M = Ioo 0 1 × E₃` (an open subset of `ℝ⁴`,
homeomorphic to `ℝ⁴`, hence a genuine topological `4`-manifold). Put

* one tube `T = univ` (a single tube; local finiteness and disjointness are then trivial),
* the disc `D = Icc (1/8) (1/4) × closedBall (0 : E₃) 1`, a closed subset of `M`,
* `F t (x, y) = ((1 - t / 2) * x + t / 4, y)`.

Then:

1. `F t (M) ⊆ M`, because `(1 - t/2) x + t/4 ∈ (t/4, 1 - t/4) ⊆ (0, 1)` for
   `x ∈ (0,1)` and `t ∈ [0,1]`.
2. `F` is continuous in `(t, x, y)` and `F 0 = id` (the coefficient is `1` and the constant
   is `0` at `t = 0`).
3. Each `F t` is injective (the coefficient `1 - t/2 ≥ 1/2` is nonzero, `y` is unchanged).
4. Each `F t` is an open embedding: it is the restriction to the open set `M` of the affine
   homeomorphism `(x, y) ↦ ((1 - t/2) x + t/4, y)` of `ℝ × E₃`, and its image
   `(t/4, 1 - t/4) × E₃` is open in `M`.
5. `F t = id` outside `T` is vacuous and `F t (T) ⊆ T`.
6. `F 1 (M) = (1/4, 3/4) × E₃` and `(1/4, 3/4) ∩ [1/8, 1/4] = ∅`, so
   `Disjoint (range (F 1)) D`.

So `exists_simultaneous_isotopy` applies and yields an isotopy of `Ioo 0 1 × E₃ ≅ ℝ⁴`,
through open embeddings, from the identity to a map whose image misses the genuine closed
`4`-dimensional set `D`. Its honest limitation: with `T = univ` it does not exercise the
local-finiteness/disjointness patching; that is the job of the compiled two-tube instance
`exists_two_tube_euclidean_omission`.

The compiled primary witness is `LashofTubeAssembly.euclidean_omission_instance` (see above);
the multi-tube compiled witness is `LashofTubeAssembly.exists_two_tube_euclidean_omission`.

---

## 5. The p. 309 reduction as one conditional theorem

`LashofTubeAssembly.TubeFamilyData M k ι` is the exact p. 308 producer contract: a locally
finite pairwise disjoint family of closed tubes `T i`, prescribed discs `D i ⊆ T i`, tube
homeomorphisms `e i : T i ≃ₜ H^k` with `e i '' (T i ∩ D i) = modelDisc k`,
`InteriorMatching (e i)`, and boundary points mapping into the `p.1 < 1/4` collar. The
compiled theorem `LashofTubeAssembly.lashof_p309_reduction` takes this datum and the model
push (concretely `exists_halfspace_push_strict`) and returns the global isotopy through open
embeddings whose time-one image misses `⋃ i, D i`. So the entire conditional p. 309 step is
one Lean theorem. The datum is not vacuous: `LashofTubeAssembly.slabTubeData` is a compiled
inhabitant in `ℝ × ℝ^k` (one slab tube `{p.1 ≤ 0}`, flipping coordinate, disc
`(p.1+1)² + ‖p.2‖² ≤ 1/64`), and `LashofTubeAssembly.slab_p309_instance` runs the reduction
on it. The remaining mathematical input is the *multi-tube* p. 308 construction (locally
finite disjoint tubes in a general 4-manifold), which is the geometric content, not the
interface. The two-tube compiled inhabitant `twoSlabTubeData` and its instance
`twoSlab_p309_instance` are now proved (disjoint slabs `{s ≤ 0}`, `{s ≥ 1}` with both
coordinates and genuine discs). Mathlib already supplies
`LocallyFinite.finite_nonempty_inter_compact` for the “finitely many tubes meet a compact
set” step. What remains is the *general* multi-tube p. 308 construction in a 4-manifold. The datum is
homeomorphism-invariant (`TubeFamilyData.mapHomeomorph`), so a model construction can be
transported to any homeomorphic ambient space. The induction bookkeeping is also formalized:
`locallyFinite_of_avoids_exhaustion` (choosing the n-th tube outside the n-th exhaustion set
gives local finiteness) and `locallyFinite_option_insert`/`pairwiseDisjoint_option_insert`
(adding one tube preserves the invariant). The remaining geometric input is the existence of
each new tube with its coordinate and matching data. For local finiteness,
`locallyFinite_of_heads_and_tails` matches the source structure: the prescribed discs are
locally finite heads, and each tube's tail avoids the exhaustion set (a tube cannot avoid an
exhaustion set containing its own starting point). The datum-level induction is formalized:
`TubeFamilyData.empty` (base) and `TubeFamilyData.insert` (step), so the p. 308 construction is
exactly an iteration of "produce one new tube".

## 6. Interface rules for the next implementer

1. **Do not put the isotopy in the producer.** `exists_locally_finite_disjoint_flat_tubes`
   ends at tubes/discs/homeomorphisms. The isotopy is produced only by
   `exists_simultaneous_isotopy`, from the per-tube pushes.
2. **Do not assume a given wild ray becomes flat.** The source constructs new rays
   (p. 308 “we can inductively construct locally flat paths”). A theorem that takes an
   arbitrary proper ray and returns a locally flat tube is false as stated; it needs the
   ray to be locally flat (or a hypothesis that a *new* ray can be chosen).
3. **Local finiteness is in the original `M`.** In the absolute case `X = ∅` there is no
   complement-space switch at all: `p i ∈ M`, the rays and tubes lie in `M`, local
   finiteness is measured by neighbourhoods in `M`, and the isotopy is a map `M → M`.
   The `{U i}` cover used at p. 307 is a cover of `M`.
4. **Closed tubes, not open ones.** `exists_isOpen_meets_at_most_one` and the continuity of
   the patched map use closedness. The source's tube is a closed half-space.
5. **No chart-ball-only substitution.** A locally finite disjoint family of chart balls is
   *not* the p. 307–309 input. The paper produces proper escape rays/tubes and then omits
   the discs by an unbounded isotopy; a compactly supported isotopy cannot omit a nonempty
   disc (see §2.1). Any omission theorem whose hypotheses are only chart balls must still
   construct the unbounded escape structure, and that construction is exactly §3.
