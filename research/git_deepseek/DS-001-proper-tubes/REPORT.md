# DS-001 — Lashof printed pp. 307–309: from proper paths to locally finite disjoint flat tubes

Task: `DS-001-PROPER-TUBES` (independent source/contract audit on `agent/deepseek`).
Primary source: R. Lashof, *The immersion approach to triangulation and smoothing*,
Proc. Adv. Study Inst. Alg. Top., Aarhus 1970, printed pp. 282–355; the passage under audit
is printed pp. 307–309. Cross-checked verbatim against the published version,
R. Lashof, same title, Proc. Symp. Pure Math. XXII (1971), printed pp. 131–164, at printed
pp. 142–143. Page images were read directly; the OCR text was used only as a search aid.

Status of this report: **SOURCE_AUDIT**, plus one compiled Lean assembly lemma
(`AUTHOR_KERNEL_PASS_PENDING_PEER`, not peer reviewed, not integrated). It does **not** prove
the original four-dimensional topological Poincaré theorem, the smoothing theorem, or the
p. 308 tube construction.

---

## 0. Verdict in one paragraph

Lashof's pp. 307–309 contain **three logically different things**, which the project must not
conflate.

1. **p. 307 step 6** is a *counting and covering* argument. From a locally finite countable
   cover of `M` by coordinate neighbourhoods `U i` with compact shrinkings `V i`, and from
   the hypothesis that every component of `M − X` is connected to infinity, it shows that the
   centres `p i` of the omitted top-handle discs are locally finite and that, for every
   compact `K`, all but finitely many `p i` can be joined to infinity by a proper path
   avoiding `X ∪ K`. It does **not** produce embedded, locally flat, pairwise disjoint rays
   or tubes.
2. **p. 308 step 7** is a *new geometric construction*, asserted in one sentence: “we can
   inductively construct locally flat paths from the `p i` to infinity, which do not
   intersect. Further we can construct normal tubes which are disjoint.” The source does not
   straighten the p. 307 paths; it chooses new ones. The construction, its induction step,
   and in particular the **local finiteness of the whole infinite tube family** are not
   proved in the source.
3. **p. 309** is the *assembly*: because only finitely many tubes meet a compact set, the
   union of the tubes has the disjoint-union topology, so the per-tube isotopies of `H^m`
   can be performed simultaneously, giving one isotopy `ψ t` of `M` into an open subset of
   `M` missing the discs.

Properness alone implies none of items 2 and 3. The exact missing premise is the p. 308
construction (stated precisely in §5 and in `TARGET.md`), not an isotopy: the isotopy is a
*consequence* of the tube data, and that consequence is what the Lean lemma in
`TubeAssembly.lean` proves.

In the absolute case `X = ∅` there is **no complement-space switch**: the centres, paths,
tubes and isotopy all live in the original (punctured, hence noncompact) manifold, and local
finiteness is measured by neighbourhoods of that manifold. This is the case relevant to the
project's `ActualPunctureOpenImmersionInput`; see §7.

---

## 1. Exact downstream consumption target

The final smoothing consumer is, in the actual source (read-only):

`stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24`

```lean
def ActualPunctureOpenImmersionInput (p : M) : Prop :=
  ConnectedSpace ({p}ᶜ : Set M) →
  NoncompactSpace ({p}ᶜ : Set M) →
  SecondCountableTopology ({p}ᶜ : Set M) →
  MetrizableSpace ({p}ᶜ : Set M) →
  ∀ f : C(({p}ᶜ : Set M), Euclidean4),
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)) →
    ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g
```

This is a `def` returning a `Prop` and is **not proved** in the repository. The downstream
`noncompact_smoothing_of_open_immersion` turns a supplied `ActualPunctureOpenImmersionInput`
into a smooth atlas on the same puncture. The task's geometric passage pp. 307–309 is *not*
this local homeomorphism and does not by itself produce it. Its exact role, in Lashof's own
proof, is p. 304:

> “We will then show that there is an isotopy `ψ t` of `M` into `M − ∪P̄ j`, fixed on
> `U 1`. If we let `f` be the restriction of `f̂` to `ψ 1(M)`, then `df` is homotopic to `g`.”

So the p. 309 output is an **open embedding `ψ 1 : M → M` whose image misses the omitted
discs**, used to pull back a map `f̂` that is only defined on `M − ∪P j`. It is a stage of
the handle-by-handle immersion construction, not the immersion itself.

Downstream dependencies, in consumer order:

1. `ψ 1` misses `∪D i` (compiled here as `exists_simultaneous_isotopy`).
2. `f := f̂ ∘ ψ 1` is a total map on the original `M` (p. 304); the differential homotopy
   `df ∼ g` is a separate differential-topology obligation.
3. The chartwise finite relative handle construction (Codex's CX-101…CX-106 line) supplies
   `f̂` on the handled part; pp. 307–309 only supply the omission of the highest-index
   (top) handles.
4. Lees' immersion theorem / the open-immersion input (`ActualPunctureOpenImmersionInput`)
   supplies the local homeomorphism. The p. 309 isotopy is not a substitute for it.

The distance from the compiled lemma to the actual S2 endpoint is therefore: **the p. 308
tube construction + the per-tube pushes + the chartwise immersion construction + Lees**. This
report closes none of those, but it fixes the first two precisely and proves the assembly
that consumes them.

---

## 2. The passage, read from the page images (not from OCR)

### 2.1 Setting: printed p. 304 (Lees' Immersion Theorem, General Case)

> “Cover `M` by a locally finite countable number of coord. neighs. `U i`, `i = 1,2,…`, and
> let `{V i}` be a shrinking of this cover such that `M ⊂ ∪ Int V i`, `V i` compact,
> `V i ⊂ U i`.”

> “… where `P j ⊂ V j` is a finite set of disjoint open discs in the interior of
> `V j − M j−1`, with the properties …”

> “We will then show that there is an isotopy `ψ t` of `M` into `M − ∪P̄ j`, fixed on `U 1`.”

Consequences that matter:

* The countable locally finite cover `{U i}` is the *only* global finiteness device in the
  passage. The locally finite cover of `M` is used at p. 306 step 5, at p. 307 step 6, and at
  p. 309.
* The discs `P j` are **open discs**, finitely many per chart `V j`, contained in the
  *interior* of `V j − M j−1`. The `p i` are their centres; they lie in `M − X`.
* The isotopy is required to be **fixed on a neighbourhood `U 1` of `X`**. In the absolute
  case `X = ∅` this fixes nothing.

### 2.2 Printed p. 306, step 5: what local finiteness is used for

> “Note that `f i` is defined on the same neighborhood of `X` as `f i−1`, except near `V i`.
> Since the `{U i}` are locally finite, on any compact set, the neigh of `X` is reduced only a
> finite number of times. Hence there is a neighborhood `U 1` of `X` on which all the `f i`
> agree with `g`.”

This is the “only finitely many changes near a compact set” use of local finiteness. It is a
statement about the *construction stages*, not about rays or tubes.

### 2.3 Printed p. 307, step 6: the counting argument

> “The isotopy `ψ t` of `M` into `M − ∪P̄ j`: The center points of the discs in `∪P j` form a
> countable sequence of points, `p 1, p 2, …, ∈ M − X`.”

> “Each `p i` is connected to infinity by a proper path in `M − X`. Given any compact subset
> `K` of `M`, we claim only a finite number of the `p i` are in `K`, and only a finite number
> of the corresponding paths need meet `K`. The first statement follows since only a finite
> number of the `U i` meet `K`. For the second statement consider”

> **Case 1: `X` compact.** “Only finite number of `U i` meet `X ∪ K`, say `U 1,…,U r`. Let
> `Λ r+1 = U r+1 ∪ U r+2 ∪ …`.”

> “Let `G` be a component of `Λ r+1`. Since `U i` connected, `G` is the union of a
> subcollection of the `U i` in `Λ r+1`. `G` is open, and `bG ∩ Λ r+1 = ∅` since `G` is
> closed in `Λ r+1` (being the complement of the union of other components). Either `G` is a
> component of `M − X` or `bG ≠ ∅`, since `bG = ∅` implies `G` is open and closed. If
> `bG ≠ ∅`, some `U j` in `G` meets `U 1 ∪ … ∪ U r`; hence only a finite number of such
> components, and therefore only a finite number of bounded components.”

> “Now there is an `n`, such that `p i ∈ Λ r+1`, `i > n`. Further, only a finite number can be
> in the bounded components. For the others, there is a proper path to infinity not meeting
> `X ∪ K`.”

> **Case 2: `X` closed, locally flat submanifold.** “If `dim X ≤ m − 2`, apply above argument
> with `K` in place of `X ∪ K`. Then either `G = M` or `bG ≠ ∅`. Hence again only a finite
> number of bounded components in `Λ r+1`. If `p i` is in a non-bounded component, the path to
> infinity in this component can be pushed off of `X` by general position arguments.”

> “If `dim X = m − 1`, we can replace `X` by a product neigh `X × [0,1]` of `X` in `M`,
> missing all the points `p i`. The closure of the components of the complement will again be
> noncompact. So now assume `dim X = n`.”

> “We can construct a locally finite cover `{U i}`, where `U i` is either an open coord.
> neigh. of `M − X` or the interior of `X`, or `U i` is a half-space with boundary on `∂X`.
> Then the closure of the components of `M − X` are unions of the `U i`. Since only a finite
> number of the `U i` meet `K`, only a finite number of the components have closures that meet
> `K`. Now apply the argument of Case 1 to the closure of each component that meets `K`, with
> `K` in place of `X ∪ K`. Further note that a path in the closure of a component of `M − X`
> which misses `K` can also be pushed off of `X`, since the closure of a component is a
> manifold with boundary, with boundary the intersection with `X`.”

**What this step actually establishes, precisely.**

* *(L1) Local finiteness of the centres.* Each `p i` is the centre of a disc in some `V i`,
  with finitely many discs per chart. Since `{V i}` is locally finite (it is a shrinking of
  the locally finite cover `{U i}` with `V i ⊂ U i`), only finitely many `p i` lie in a
  compact `K`. The source's one-line reason (“only a finite number of the `U i` meet `K`”)
  suppresses the fact that the discs are finitely many per chart; with infinitely many discs
  per chart the conclusion would not follow. The conclusion is correct.
* *(L2) Local finiteness of a suitable family of proper paths.* For each compact `K`, all but
  finitely many `p i` can be joined to infinity inside `Λ r+1` (which avoids `X ∪ K`). This is
  used to *choose* a family of proper paths with the property that for each compact `K` only
  finitely many of the chosen paths meet `K`.
* *(L3) Nothing about embeddings, flatness, tubes, disjointness or pairwise geometry.* The
  paths in (L2) are arbitrary continuous proper paths; the source says nothing about their
  images being disjoint or locally flat, and it does not use them as the final rays.

**Two real logical gaps in p. 307, both fixable but not spelled out.**

1. *(Simultaneous choice.)* The argument proves, for each compact `K` separately, that a path
   avoiding `K` exists for all but finitely many `i`. To obtain one family `(γ i)` such that
   for **every** compact `K` only finitely many `γ i` meet `K` requires a diagonal choice over
   a compact exhaustion `K n`: choose `N i → ∞` and let `γ i` avoid `K (N i)`; then for fixed
   `n` only the finitely many `i` with `N i ≤ n` can meet `K n`, because `K n ⊂ K (N i)` when
   `N i > n`. The source's phrase “the corresponding paths need meet `K`” gestures at this
   but does not give the diagonal. This is a bookkeeping gap, not a mathematical obstruction.
2. *(Proper path in an unbounded component.)* “For the others, there is a proper path to
   infinity not meeting `X ∪ K`” uses that an unbounded connected open subset of a connected
   noncompact manifold is connected to infinity by a proper path. This is true for a
   σ-compact locally compact locally path connected space by an exhaustion argument (this is
   exactly the content of Codex's `LashofProperRay.exists_proper_ray` for a connected
   noncompact space, applied to the component). The source does not prove it; the Lean side
   has a real producer for it.

**The role of the hypothesis “every component of `M − X` is connected to infinity”.** This is
the hypothesis at p. 304, and it is what makes “each `p i` is connected to infinity by a
proper path in `M − X`” true. It is an input of the theorem, not a consequence of anything.
In the absolute case `X = ∅` it becomes: the component of `M` containing `p i` has noncompact
closure; for connected `M` this is just `NoncompactSpace M`.

### 2.4 Printed p. 308, step 7: the new geometric construction

> “If `dim M ≥ 3`, we can inductively construct locally flat paths from the `p i` to infinity,
> which do not intersect. Further we can construct normal tubes which are disjoint. The normal
> tube is trivial and hence homeomorphic to the half-space `H^m`, and contains a small disc
> about the point in its interior. There is an obvious isotopy of `H^m`, fixed in a neigh of
> the boundary which deforms `H^m` into `H^m − disc`.”

This is the whole of the construction. It asserts, in one sentence and for countably many
`i` simultaneously:

1. **local flatness** of every new path,
2. **pairwise disjointness** of the new paths,
3. **existence of normal tubes**, pairwise disjoint,
4. **triviality** of each normal tube, hence a homeomorphism to `H^m`,
5. containment of “a small disc about the point in its interior”,
6. a per-tube push isotopy of `H^m`, fixed near the boundary, omitting the disc.

It does **not** follow from p. 307. In particular:

* The p. 307 paths are not embedded and are not locally flat. They are replaced.
* Even if each p. 307 path were embedded and locally flat, two given proper embedded rays can
  intersect; and a *family* of pairwise disjoint proper rays need not be locally finite as a
  family of subsets. Both properties are new choices, not consequences.
* The word “inductively” hides the induction step: given finitely many disjoint flat tubes,
  find a flat proper ray from the next `p i` to infinity avoiding them, with a tube disjoint
  from them. The source never proves this. The natural statement of the step is in `TARGET.md`
  §3.
* The local finiteness of the *whole infinite* family is asserted at p. 309, not derived at
  p. 308. It is a genuinely additional global condition; see §3.4 for an explicit
  counterexample showing that properness + pairwise disjointness do not imply it.

### 2.5 Printed p. 309: the assembly

> “… is an obvious isotopy of `H^m`, fixed in a neigh of the boundary which deforms `H^m` into
> `H^m − disc`. Since only a finite number of tubes meet any compact set, the topology of the
> union of the tubes in `M` is that of a disjoint union. Hence we may simultaneously perform
> the isotopy on all the tubes at once. This gives the desired isotopy `ψ t` of `M` into an
> open subset of `M` missing `∪P j`.”

> “8. If `dim M < 3`, then `M` is triangulable by classical results, and `M` is an infinite
> handle body, with handles of `dim < n`. Hence no points need be omitted.”

The case `dim M < 3` is not the project's case (`m = 4`). The p. 309 assembly is the part that
is formalized here.

---

## 3. The six separate conditions, checked one by one

The task requires separating (1) a proper continuous curve, (2) an embedded ray, (3) local
flatness, (4) a tubular neighbourhood, (5) pairwise disjointness and local finiteness of a
family in the *original* manifold, (6) the consumer. This section states each condition
precisely, says exactly what the source supplies, and gives the separation.

### 3.1 Proper continuous curve

**Definition.** A continuous map `r : [0,∞) → M` such that for every compact `K ⊂ M`,
`r ⁻¹' K` is compact. Equivalently (for locally compact `M`), `r` escapes every compact set.

**Source.** p. 307: “Each `p i` is connected to infinity by a proper path in `M − X`.” This is
the input hypothesis “every component of `M − X` is connected to infinity” instantiated at
`p i`.

**Lean.** `LashofProperRay.exists_proper_ray` (Codex, `research/git_codex/lashof_proper_ray_foundation/ProperRay.lean`,
source SHA256 `5e811aa8…`) proves exactly:

```lean
∃ r : C(Set.Ici (0 : ℝ), M), r ⟨0, le_rfl⟩ = p ∧ IsProperMap r
```

under `[T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
[LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]`. This is a genuine
producer and is the correct input for the absolute case's “some proper path exists”. Its
handoff records `AUTHOR_VERIFIED`, not independent acceptance; I read the source and its
receipt, but did not recompile it (it is outside this task's write scope and its acceptance
is Codex's gate). It supplies **only** a proper continuous curve: no injectivity, no local
flatness, no tube, no family, no disjointness, no local finiteness, no disc data, no isotopy.

**Separation.** Properness does not imply injectivity. A two-line Euclidean counterexample:
`r(t) = (t, |sin t|)` in `ℝ²` is proper (`‖r(t)‖ ≥ t → ∞`) but not injective (it attains
`(t,0)` and `(t,1)` at different parameters, and generally folds back on itself). The same
formula embedded in `ℝ⁴` works. Note that the paper's `p i` are not on the curve except at
the initial point; the curve is used only to certify escape.

### 3.2 Embedded ray

**Definition.** A proper continuous curve that is injective (equivalently, a closed embedding
of `[0,∞)`).

**Source.** p. 308 asserts “locally flat paths … which do not intersect”; an embedded ray is
implied but is not proved from p. 307.

**Lean.** Nothing in `ProperRay.lean` gives it. The natural statement would be
`Function.Injective r` plus `IsProperMap r`, which for `T2` codomain gives a closed embedding.

**Separation.** Properness does not imply injectivity (3.1). Even an injective proper curve
does not give local flatness (3.3). The p. 307 paths must not be assumed embedded.

### 3.3 Local flatness

**Definition used here.** A ray `r : [0,∞) → M` in a topological `m`-manifold is locally flat
if for every `t` there are an open neighbourhood `U` of `r t` and a homeomorphism
`φ : U → ℝ^m` such that `φ(U ∩ range r)` is contained in a straight line. Equivalently, the
germ of `M` along the ray is locally a product `ℝ × ℝ^{m−1}` with the ray as `ℝ × {0}`.

**Source.** p. 308: “locally flat paths” — asserted, not derived. The paper does not define
the term in the excerpt; the standard topological meaning is the one above. The paper uses
local flatness elsewhere for submanifolds (p. 308 `X` closed locally flat), consistently with
this meaning.

**Lean.** No definition, no theorem. This is a genuine missing definition plus missing
theorems (local flatness of the constructed rays).

**Separation.** Local flatness is not a consequence of being a proper embedded ray. In
dimension 4 there are wild arcs: the suspension of a Fox–Artin wild arc in `S³` gives a wild
arc in `S⁴` (and hence in `ℝ⁴`), which is an embedded arc with a point at which no coordinate
chart straightens it. The paper itself treats “locally flat” as an extra property to be
constructed. Conversely, a locally flat ray is exactly what is needed to build a product tube
(3.4). The audit does not need the counterexample to make the point: the source plainly
*constructs* flat rays instead of deriving flatness from properness.

### 3.4 Tubular neighbourhood, and its triviality

**Definition used here.** A closed neighbourhood `T` of `range r` together with a
homeomorphism `e : T → H^m := {p ∈ ℝ^m : p 1 ≥ 0}` such that `e` carries `range r` to the
axis and `e` carries the boundary `∂T` to `∂H^m`. The boundary condition is essential for
gluing the per-tube push to the identity outside `T`.

**Source.** p. 308: “we can construct normal tubes which are disjoint. The normal tube is
trivial and hence homeomorphic to the half-space `H^m`, and contains a small disc about the
point in its interior.”

Two distinct obligations are compressed here:

* **Existence of a normal tube.** In TOP, a locally flat embedding of a manifold has a normal
  microbundle (tubular neighbourhood theorem; for codimension 0 this is Brown's collaring
  theorem, for general codimension the locally flat normal microbundle theorem). This is not
  in Mathlib.
* **Triviality.** “The normal tube is trivial” is a second theorem: the base of the tube is
  the ray `[0,∞)`, which is contractible and paracompact, and fibre bundles (hence, via
  Kister, microbundles) over a contractible paracompact base are trivial. This is why the
  tube is homeomorphic to `H^m = [0,∞) × ℝ^{m−1}`, not merely to a nontrivial `ℝ^{m−1}`
  bundle over `[0,∞)`. The source gives no proof. For the formalization, this must be either
  proved from the local flatness + triviality of the normal microbundle over a ray, or taken
  as an explicit geometric input in the tube datum (which is what `TARGET.md` does).

**Separation.** A locally flat embedded ray does not by itself give a *closed* tube whose
boundary matches `∂H^m`; that is the tubular-neighbourhood theorem plus a choice of radius and
a corner-smoothing at the base. Properness is used to make the tube closed in `M` (a closed
subset of `M` with compact intersections with compact sets), but it is not the tube.

### 3.5 The family: pairwise disjointness and local finiteness **in the original `M`**

**Definition.** A family `(T i)` of subsets of `M` is locally finite if every point of `M` has
a neighbourhood meeting only finitely many `T i`; equivalently, every compact subset of `M`
meets only finitely many `T i`. Pairwise disjointness is `i ≠ j → Disjoint (T i) (T j)`.

**Source.** p. 309: “Since only a finite number of tubes meet any compact set, the topology of
the union of the tubes in `M` is that of a disjoint union.” Pairwise disjointness is p. 308
(“which do not intersect”; “normal tubes which are disjoint”). **Both are asserted as part of
the p. 308 construction; neither is derived from properness.**

**Lean.** Both are explicit hypotheses of `exists_simultaneous_isotopy`; no producer is
claimed. `exists_isOpen_meets_at_most_one` shows exactly how local finiteness plus closedness
plus disjointness is consumed.

**Separation: local finiteness is genuinely additional.** Even a family of pairwise disjoint
proper embedded rays with locally finite starting points need not be locally finite as a
family. Explicit Euclidean example in `ℝ²`: let `γ n(x) = (x, 1/n)` for `x ≥ 0`. Each `γ n`
is a proper embedded ray, the family is pairwise disjoint, and the starting points
`(0, 1/n)` are *not* locally finite at the origin (so this particular example violates (L1)).
A version with locally finite starting points is obtained by starting `γ n` at `(n,0)`,
running it to a small fixed disc `D` around `(0,10)` through pairwise disjoint strands, and
then to infinity: the `p n = (n,0)` are locally finite, the rays are pairwise disjoint and
proper, but `D` meets every `γ n`, so the family is not locally finite. This shows that
“proper + pairwise disjoint + locally finite centres” does not imply “locally finite tubes”;
the latter is an independent choice in the p. 308 induction.

**Properness is measured in `M`, not in a complement.** In the absolute case there is no
complement; all sets are subsets of the original noncompact manifold, and local finiteness is
with respect to its topology. In the general `X ≠ ∅` case, Case 2 of p. 308 moves to the
closures of the components of `M − X`, but those closures are subsets of `M` and the cover
`{U i}` is a cover of `M`; the paths and tubes are still constructed and measured in `M`. The
only new point is that a path in the closure of a component that misses `K` can be pushed off
`X` because that closure is a manifold with boundary `= X ∩ closure`. The source does not
switch to a complement space with a different topology.

### 3.6 The consumer

**Source.** p. 304 (restriction to `ψ 1(M)`), p. 309 (the isotopy), and p. 306 step 5 (the
common neighbourhood of `X`). The isotopy is through open embeddings into `M`, not onto `M`;
it is not a surjective ambient homeomorphism, and it cannot be, because its image misses a
nonempty union of discs.

**Lean.** The compiled `exists_simultaneous_isotopy` gives exactly this consumer-side object:
one `Ψ : C(unitInterval × M, M)`, `Ψ 0 = id`, each `Ψ t` an open embedding, and
`Disjoint (range (Ψ 1)) (⋃ i, D i)`. The actual `ActualPunctureOpenImmersionInput` consumer
additionally needs the immersion construction, which is separate.

---

## 4. The compiled Lean result

### 4.1 Source and build

File: `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`, 275 lines,
SHA256 `278b2e1f43eaabd3e1cbf17565ad7157c9548bfa1a5c26d5d29b1cf8d8ecf16d`.

Driver: `tools/lean_check.py --task DS-001-PROPER-TUBES <file>` (official pinned Lean
4.35.0, `-DautoImplicit=false`, isolated output under `.lake/collaboration/DS-001-PROPER-TUBES/`).
Exit code **0**; only two deprecation warnings (`dif_pos`, `dif_neg`). Evidence:
`coord/milestones/DS-001-PROPER-TUBES/20261018T094529Z/verification.json`.

Owned declarations (3; public 2, generated 1):

| declaration | axioms (transitive) |
|---|---|
| `LashofTubeAssembly.exists_isOpen_meets_at_most_one` | `propext, Classical.choice, Quot.sound` |
| `LashofTubeAssembly.exists_simultaneous_isotopy` | `propext, Classical.choice, Quot.sound` |
| `LashofTubeAssembly.exists_simultaneous_isotopy.match_1_1` (generated) | none |

No `sorry`, `admit`, `sorryAx`, no owned axiom, no `unsafe`/`partial`/`implemented_by`. The
audit covers private and generated names (the driver enumerates the module's constants).

### 4.2 What the proof does

1. `exists_isOpen_meets_at_most_one`: from local finiteness at `x`, take the finite set of
   tubes meeting a raw neighbourhood; discard the tubes not containing `x` into a finite
   union (closed, since finite and each closed), which omits `x`; the remaining open
   neighbourhood meets only tubes containing `x`, of which there is at most one by
   disjointness.
2. `exists_simultaneous_isotopy`: define the patched map `Ψf` by choosing the unique tube
   containing the space point and applying that tube's push; prove
   * local equality of `Ψf` with one given continuous map near every point (this is where
     local finiteness, closedness and disjointness are consumed);
   * continuity, via `ContinuousAt.congr`;
   * injectivity at each time, using disjointness and `hFmap`;
   * openness at each time, from the local description and the per-tube open maps;
   * `IsOpenEmbedding` at each time via
     `IsOpenEmbedding.of_continuous_injective_isOpenMap`;
   * `Ψ 0 = id`, from `hFzero`;
   * the time-one image misses `⋃ D i`, using `hDmiss`, `hDsub`, `hFmap` and disjointness.

### 4.3 What this does **not** prove

* It does not produce `T`, `D` or `F`; they are the geometric inputs.
* It does not prove the p. 308 induction, local flatness, or the tube triviality.
* It does not prove the “obvious isotopy of `H^m`”; that is a separate Euclidean target.
* It is not peer reviewed, not integrated, and does not imply the smoothing theorem or the
  original Poincaré theorem.

### 4.4 Addendum (same session): the p. 309 model push is now proved

After the first receipt, the same module was extended with the explicit Euclidean model push
of Lashof p. 309. The theorem is now **proved**, not merely stated:

```lean
theorem LashofTubeAssembly.exists_halfspace_push (k : ℕ) :
    ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)),
      Continuous (Function.uncurry Φ) ∧ Φ 0 = id ∧
      (∀ t, IsOpenEmbedding (Φ t)) ∧
      (∀ t p, p.1 ≤ 1 / 4 → Φ t p = p) ∧
      Disjoint (range (Φ 1)) (modelDisc k)
```

with `modelDisc k = {p | (p.1 - 1)² + ‖p.2‖² ≤ (1/8)²}`. The proof is the axial compression
`Φ t (s,x) = (pushφ (1/4) t s, x)` with

```
pushφ ε t s = s                          if s ≤ ε,
            = ((1-t)s² + 2tεs - tε²)/s   if s > ε.
```

`pushφ ε t` is strictly increasing for `t ∈ [0,1]`, is the identity for `s ≤ ε`, and at
`t = 1` is `2ε - ε²/s < 2ε`; hence the time-one image is the half-space `{s < 1/2}` and
misses the disc (whose points have `s ≥ 7/8`). The image is a smaller half-space, a proper
subset homeomorphic to `H^m`; this is consistent with the compact-support obstruction (a
compactly supported self-embedding of a connected noncompact manifold is surjective). The
reusable lemma `isOpenMap_of_strictMono` (a continuous strictly monotone real function is an
open map, via the intermediate value theorem) is also proved.

Verification of the extended module: official Lean 4.35.0, exit code 0; **27** owned
declarations (including generated/private names); every one uses only
`propext, Classical.choice, Quot.sound`; no `sorry`/`admit`/`sorryAx`/owned axiom/unsafe
bypass. Source SHA256
`23ddc1ae1f3e611c4f92746af3a3bcddcc1c1795aa9a38e443f7167ccfaeec21`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T095832Z/`. Status remains
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

A compiled non-vacuous Euclidean instance of the whole consumer is also proved:
`LashofTubeAssembly.euclidean_omission_instance (k : ℕ)` gives an isotopy of
`ℝ × ℝ^k` through open embeddings whose time-one image misses the genuine closed disc
`modelDisc k`. It uses one tube equal to the whole space, so it does not exercise the
multi-tube patching; the two-tube example is the next instance target. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T095939Z/` (28 owned declarations, same
axiom result).

**Two-tube instance (proved).** `LashofTubeAssembly.exists_two_tube_euclidean_omission (k : ℕ)`
is compiled: in `ℝ × ℝ^k` the two closed half-space tubes `{s ≤ 0}` and `{1 ≤ s}`, with
the reflected compression `pushLeft` and the shifted compression `pushRight`, produce one
global isotopy through open embeddings whose time-one image misses both genuine closed discs
`(s+1)² + ‖x‖² ≤ 1/64` and `(s-2)² + ‖x‖² ≤ 1/64`. This instance exercises
`exists_isOpen_meets_at_most_one`: the tubes are closed, pairwise disjoint and locally
finite, and each carries a nontrivial compression push. The proof uses top-level
pattern-matching definitions `Ttwo`, `Dtwo`, `Ftwo` (a `Bool.rec` bound by `let` did not
reduce definitionally in `change`). Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T100538Z/` (66 owned declarations, same axiom
result).

**Continuity core of the conjugation (proved).** `LashofTubeAssembly.continuous_of_closed_pasting`
proves: if `T` is closed, `g : T → X` is continuous and fixes `frontier T` pointwise, then the
map which is `g` on `T` and the identity outside `T` is continuous. The proof pastes along
the two closed sets `T` and `(interior T)ᶜ` (which cover `X`) and uses
`ContinuousOn.union_of_isClosed`. This is exactly the topological content of “fixed in a
neighbourhood of the boundary” in the conjugation §2.3; the remaining part there is the
subtype plumbing of the conjugated tube map and its injectivity/openness. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T100755Z/` (70 owned declarations, same axiom
result).

**Conjugation basics (proved).** `LashofTubeAssembly.HalfSpace` and
`LashofTubeAssembly.tubePush` define the half-space model and the conjugated push
`F t x = e.symm (Φ t (e x))` inside `T`, identity outside. Proved: the defining equations
(`tubePush_of_mem`, `tubePush_of_not_mem`), tube preservation (`tubePush_mapsTo`) and the
initial condition (`tubePush_zero`). Remaining for the full conjugation: disc avoidance,
injectivity, joint continuity on `I × T` (the fixed-time continuity core is already
`continuous_of_closed_pasting`), and the local-homeomorphism/open-embedding step. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101009Z/` (78 owned declarations, same axiom
result).

Two further pieces are now proved: `tubePush_disc` (the time-one image misses the prescribed
disc; it uses `e '' (T ∩ D) = modelDisc` and `range (Φ 1) ∩ modelDisc = ∅`) and
`tubePush_injective` (injectivity at each time, from the closed tube separating inside from
outside and injectivity of `Φ t`), together with the value lemma `tubePush_e_val`.
Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T101206Z/` (81 owned declarations,
same axiom result).

Joint continuity is now also proved (`tubePush_continuous`): if `T` is closed, `Φ` is
jointly continuous, and every frontier point `y` of `T` has `(e y).1 < 1/2` (so the model
push fixes it), then `Function.uncurry (tubePush e Φ hΦmap)` is continuous. The proof covers
`I × M` by the two closed preimage sets `{q | q.2 ∈ T}` and `{q | q.2 ∉ interior T}`; on the
first the map is the continuous conjugate, on the second it is the identity. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101429Z/` (84 owned declarations, same axiom
result).

Interior preservation is also proved: under the interior/boundary matching
`InteriorMatching e` (a tube point is in the ambient interior iff `(e y).1 > 0`) and
`Φ t (interior H) ⊆ interior H`, the conjugated push maps `interior T` into itself
(`tubePush_mapsTo_interior`). Remaining for the conjugation: the open-embedding step, now
reduced to the open-map property of the conjugated push on `interior T` (the conjugate of
`Φ t` restricted to `interior H`) plus the pointwise argument at the frontier. The frontier
half is now also proved: `tubePush_eventuallyEq_id_of_frontier` shows that at a frontier point
the conjugated push is *locally* the identity (not merely pointwise), by pulling back the
open fixed region `{p.1 < 1/2}` under `e`. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101719Z/` (87 owned declarations, same axiom
result).

The interior open-map has a reusable first step: `isOpen_subtypeVal_image_of_subset_open`
says that if `A` is open in a subspace `T` and `A ⊆ T ∩ O` for an ambient open `O ⊆ T`, then
the ambient coercion of `A` is open. This is the tool that turns “open in `T` and contained in
`interior T`” into “open in `M`”. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102104Z/` (88 owned declarations, same axiom
result).

**Disc nonemptiness (commit `PLACEHOLDER38`).**  `slabTubeData_D_nonempty` and
`twoSlabTubeData_D_nonempty` show the slab discs are nonempty (witnesses `(-1, 0)` and
`(2, 0)`), so the companion's disjointness conclusion on those instances has content rather
than being vacuous. Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115428Z/`
(547 owned declarations, same axiom result).

**Both consumers on the producer and the thin input (commit `162a4b78`).**
`TubeChartProducer.toHomeomorphismCompanion` and `FlatChartFamily.toHomeomorphismCompanion`
give the ambient-isotopy companion directly from the producer type and from the thin
chart-level geometric input, so each of the two producer interfaces now has both consumers
explicitly: `toGlobalIsotopy` (push-off) and `toHomeomorphismCompanion` (companion). Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T115258Z/` (545 owned declarations, same axiom
result).

**Chart-interface companion instance (commit `a18ca69e`).**
`euclidean_p309_homeomorphism_companion_instance` instantiates
`lashof_p309_homeomorphism_companion_from_tube_charts` on the L1 Euclidean chart, so the
chart-interface companion is exercised on a genuine chart (mirroring `euclidean_p309_instance`
for the push-off form). Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115205Z/`
(543 owned declarations, same axiom result).

**Companion at the chart interface (commit `94206094`).**
`lashof_p309_homeomorphism_companion_from_tube_charts` states the companion on the same
`TubeChart` family (and the same disjointness/local-finiteness hypotheses) as
`lashof_p309_from_tube_charts`, so a consumer of the chart data can choose either the
push-off conclusion (open embeddings, range omission) or the companion conclusion
(homeomorphisms, in-place disc displacement). Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T115127Z/` (542 owned declarations, same axiom
result).

**Companion non-vacuity (commit `7031718f`).**  `slab_p309_homeomorphism_companion` and
`twoSlab_p309_homeomorphism_companion` instantiate the end-to-end companion on the single
slab tube and on the two disjoint slab tubes, so the homeomorphism-level isotopy with the
disc-displacement conclusion is exercised on one- and two-tube families (mirroring the
push-off instances). Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115026Z/`
(541 owned declarations, same axiom result).

**Ambient-isotopy companion, end-to-end (commit `363d24c5`).**  `tubePush_disc_disjoint_bump`: the
bump push conjugated by a tube coordinate moves each prescribed disc off itself (the
`modelDisc` image displacement transported along the coordinate, using the chart membership
`disc_mem_modelDisc_of_chart`). `lashof_p309_homeomorphism_companion`: the **same
`TubeFamilyData`** consumed by the push-off theorem yields an isotopy through
**homeomorphisms** whose time-one image of the union of discs is disjoint from the union. The
two conclusions are different and neither replaces the other: the source's p. 309
range-omission needs non-surjective open embeddings, while this companion gives in-place disc
displacement by bijections. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T114908Z/` (539 owned declarations, same axiom
result).

**Ambient-isotopy companion, global assembly (commit `7b6cf8cf`).**
`exists_simultaneous_homeomorphism_isotopy`: for pairwise disjoint closed tubes with locally
finite family, bijective per-tube pushes that fix the complement, map the tube into itself and
move the tube's disc off itself, the patched simultaneous map is a **family of bijections**
and its time-one image of the union of discs is disjoint from the union. This is the
"isotopy through homeomorphisms moving the discs off themselves" form (the companion to the
push-off form, not a replacement: the range-omission conclusion needs non-surjective slices).
Remaining: connect it to `FlatChartFamily` and the packaged bump push for the end-to-end
statement. Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T114439Z/` (536 owned
declarations, same axiom result).

**Per-tube homeomorphism upgrade (commit `6cde4ff8`).**  `tubePush_bijective`: for any model push
that is bijective and preserves the half-space exactly (the bump push qualifies), the per-tube
push `tubePush` is **bijective**. This is the per-tube half of the ambient-isotopy companion
(an isotopy through homeomorphisms moving the discs off themselves); the global assembly
remains. Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T114317Z/` (534 owned
declarations, same axiom result).

**Packaged alternative model push (commit `b5357adc`).**  The bump-push development is packaged as
`exists_halfspace_homeomorph_push`: a family `Φ` with joint continuity, `Φ 0 = id`, bijective
(hence open-embedding) slices, the collar `p.1 < 1/4` fixed, the closed and open half-spaces
preserved exactly, and `Disjoint (Φ 1 '' modelDisc k) (modelDisc k)`. This is the
disc-displacement lemma suggested by Codex's p. 309 source review; it is **not** a
`lashof_p309_reduction` consumer (that conclusion needs non-surjective range omission).
Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T113859Z/` (533 owned declarations,
same axiom result).

**Inhabitants of the chart-level output (commit `910b8426`).**  The thin geometric structure is
non-vacuous: `euclideanFlatChartFamily` (the L1 tube) and `twoSlabFlatChartFamily` (the two
disjoint half-space tubes) are `FlatChartFamily` inhabitants inherited from the corresponding
`ChartFamilyData`s, so the bridge `FlatChartFamily.toChartFamilyData` and the end-to-end
`FlatChartFamily.toGlobalIsotopy` are exercised on one- and two-tube families. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T113621Z/` (532 owned declarations, same axiom
result).

**Chart-level geometric output and its bridge (commit `6128717f`).**  `FlatChartFamily M k ι` is
the thin structure a p. 308 producer supplies: per tube an open chart domain, a chart onto the
half-space, a closed tube that is the half-space preimage, plus family disjointness and local
finiteness of the chart domains (no discs, no matching data). `FlatChartFamily.toChartFamilyData`
builds the consumer contract (the disc is the coordinate preimage of `modelDisc`; the `hdisc`
proof is the surjectivity of the coordinate on the half-space), and
`FlatChartFamily.toGlobalIsotopy` gives the p. 309 isotopy end to end. Together with the
earlier interface this completes the formal part of the producer proposal
(`coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md`, steps 1–2); only the research-level
geometry (general position and locally flat product charts) remains. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T113535Z/` (514 owned declarations, same axiom
result).

**Bump push homeomorphism (commit `61975b68`).**  The bump push is now a homeomorphism, not only
an open embedding: `bumpF_surjective` (IVT on `[1/4, 2]`), `bumpF_bijective`,
`bumpPush_bijective`, `bumpPush_mem_halfSpace_iff` (the half-space is preserved exactly),
`bumpFHomeomorph : ℝ ≃ₜ ℝ` (via `StrictMono.orderIsoOfSurjective` and
`OrderIso.toHomeomorph`), `bumpPushHomeomorph : (ℝ × ℝ^k) ≃ₜ (ℝ × ℝ^k)` and
`bumpPushHalfSpaceHomeomorph : ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k)`, with computation lemmas.
This is the model-level core of the ambient-isotopy strengthening; remaining: a strengthened
model-push existence theorem, the per-tube bijectivity and the global assembly. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T113207Z/` (484 owned declarations, same axiom
result).

**Bump push strict monotonicity (commit `1c66f1c0`).**  The analytical core of the
ambient-isotopy strengthening is compiled: the product profile `bumpP = bumpL * bumpR` with
its cell formulas, the one-sided increase bound `bumpP s' - bumpP s ≤ (8/5)(s' - s)` for
`s ≤ s'` (a finite cell analysis), the strict monotonicity `bumpF_lt` of the slice
`s ↦ s + bumpφ t s` for `0 ≤ t ≤ 1` (via `bumpP_sub_le`: the slice grows at least
`(7/15)(s' - s)`), and the `StrictMono` wrapper `bumpF_strictMono`. What remains for the
homeomorphism is the surjectivity of each slice onto `[0, ∞)` (IVT) and the half-space /
per-tube / global assembly. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T112951Z/` (473 owned declarations, same axiom
result).

**Bump push properties (commit `4c4efaae`).**  The middle-interval clamp values
(`bumpL_of_mem`, `bumpR_of_mem`), the taper formulas
(`bumpφ_of_mem_left/right`), and the half-space and interior preservation of the bump push
(`bumpPush_mapsTo_halfSpace`, `bumpPush_mapsTo_interior`, for `0 ≤ t ≤ 1`) are compiled. The
remaining model-push property for the homeomorphism strengthening is the strict
monotonicity/surjectivity of each slice. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T112523Z/` (448 owned declarations, same axiom
result).

**Bump push for the ambient-isotopy strengthening (commit `1802b405`).**  The first part of the
strengthening replacing the (non-surjective) axial compression is compiled: the taper clamps
`bumpL`/`bumpR`, the profile `bumpφ` (`-t/3` on the disc interval `[7/8, 9/8]`, linear tapers,
zero on `[0, 1/4]` and `[2, ∞)`), their continuity and values, the bounds
`-t/3 ≤ bumpφ t s ≤ 0` for `t ≥ 0`, the push `bumpPush k t p = (p.1 + bumpφ t p.1, p.2)`, its
joint continuity, the collar fix (`p.1 ≤ 1/4` fixed), `bumpPush k 0 = id`, and
`disjoint_bumpPush_modelDisc`: at `t = 1` the disc is moved off itself (image first-coordinate
range disjoint from `[7/8, 9/8]`). The strict monotonicity/surjectivity of each slice (hence
the homeomorphism property) is the next step. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T112431Z/` (442 owned declarations, same axiom
result).

**Computation rules for the chart interface (commit `697858da`).**  Consumers can now compute the
chart data: `halfspaceCoordinateOfChart_apply` (the coordinate is the chart restricted to the
tube), `TubeChart.ofChart_T`/`_D`/`_e` (the tube, disc and coordinate of a chart built by
`TubeChart.ofChart` are exactly the supplied data) and `ChartFamilyData.toProducer_chart`.
All are definitional (`rfl`) rules, recorded with `@[simp]` so downstream proofs can reduce
the interface to its data. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T112020Z/` (416 owned declarations, same axiom
result).

**Two-tube inhabitant of the chart-level data (commit `86ce4865`).**  The two disjoint half-space
tubes `{s ≤ 0}` and `{s ≥ 1}` are compiled as `ChartFamilyData (ℝ × ℝ^k) k Bool`
(`twoSlabChartFamilyData`), with the flip chart `(-s, x)` and the shift chart `(s - 1, x)`,
the two discs, closedness, disc containment and matching, pairwise disjointness and (finite
index) local finiteness all proved. `twoSlab_p309_via_chartFamily` runs the chart-level path
on it, so the contract is non-vacuous with **more than one tube**. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111733Z/` (411 owned declarations, same axiom
result).

**Euclidean inhabitant of the chart-level data (commit `d617e627`).**  `euclideanChartFamilyData`
is the L1 tube as `ChartFamilyData E k Unit` (open domain `univ`, global chart, closed
half-space tube, the coordinate-preimage disc, all family fields proved), and
`euclidean_p309_via_chartFamily` runs the whole chart-level path
(`ChartFamilyData → TubeChartProducer → toGlobalIsotopy`) on it. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111435Z/` (378 owned declarations, same axiom
result).

**Weakened producer requirement (commit `3ee7c401`).**  `ChartFamilyData` no longer asks for the
tube family's local finiteness: it asks for **local finiteness of the chart domains** `U`, and
`ChartFamilyData.toProducer` derives the tube local finiteness from `T i ⊆ U i` by Mathlib's
`LocallyFinite.subset`. Both inhabitants (Euclidean and two-slab) are updated. This reduces
the producer's burden to a locally finite family of charts, which is what a locally flat /
general-position construction naturally supplies. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T112732Z/` (450 owned declarations, same axiom
result).

**Chart-level producer data (commit `3fc88104`).**  `ChartFamilyData M k ι` pins exactly what a
locally flat / general-position construction must supply: an open chart domain `U i`, a chart
`φ i : ↥(U i) ≃ₜ ℝ × ℝ^k`, a closed tube `T i ⊆ U i` that is the half-space preimage, a disc
`D i ⊆ T i` with the disc matching, and the family-level disjointness and local finiteness —
nothing about interior matching or the boundary collar, which are automatic.
`ChartFamilyData.toProducer` converts it mechanically to `TubeChartProducer`, hence (via
`TubeChartProducer.toGlobalIsotopy`) to the p. 309 isotopy. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111304Z/` (369 owned declarations, same axiom
result).

**The producer contract as a first-class type (commit `6dd9ca4f`).**  The remaining geometric
obligation is now a named Lean target: `TubeChartProducer M k ι` bundles a family of
`TubeChart`s with pairwise disjointness and local finiteness, and
`TubeChartProducer.toGlobalIsotopy` is the end-to-end p. 309 consumer (the isotopy through open
embeddings omitting the union of the discs). `euclideanTubeChartProducer` is the Euclidean L1
inhabitant, so the contract is non-vacuous. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111146Z/` (340 owned declarations, same axiom
result).

**Full `TubeChart` from a local chart (commit `9b96a6c6`).**  `TubeChart.ofChart` builds a full
per-tube chart from producer-level data: a chart `φ : ↥U ≃ₜ ℝ × ℝ^k` on an open set `U`, a
**closed** tube `T ⊆ U` that is exactly the half-space preimage, a disc `D ⊆ T` whose chart
image is `modelDisc`, and the disc-matching proof.  The interior matching and the boundary
collar are then automatic, via the compiled characterization
`mem_interior_of_chart_iff` (a point of the tube is interior iff its chart coordinate has
positive first component; the collar value is then `0 < 1/4` because a frontier point of a
closed tube lies in the tube and is not interior).  The remaining producer input is exactly
the locally flat chart and the disc. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111046Z/` (318 owned declarations, same axiom
result).

**Chart-to-coordinate bridge (commit `2c0fda14`).**  The constructive bridge for L4-c′ is
compiled: `halfspaceCoordinateOfChart` takes a chart `φ : ↥U ≃ₜ ℝ × ℝ^k` on an open set
`U ⊆ M` and a tube `T ⊆ U` that is exactly the half-space preimage
(`T = U ∩ φ⁻¹(HalfSpace k)`, expressed as the two implications), and returns the coordinate
`↥T ≃ₜ ↥(HalfSpace k)`. A producer with local flatness can therefore obtain `TubeChart.e`
directly; the remaining input is the locally flat chart with the disc and matching data.
Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T110848Z/` (315 owned declarations,
same axiom result).

**End-to-end p. 309 from charts (commit `f8ff524a`).**  The whole p. 309 assembly is now one
theorem: `lashof_p309_from_tube_charts` takes a family of `TubeChart`s that is pairwise
disjoint and locally finite and produces the simultaneous isotopy through open embeddings,
starting at the identity, whose time-one image misses the union of the prescribed discs. It
uses the compiled strict model push `exists_halfspace_push_strict` and the reviewed
`lashof_p309_reduction`; no push hypotheses remain. `euclidean_p309_instance` instantiates it
on the L1 half-space tube, so the chain is non-vacuous on a real geometric instance. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110324Z/` (305 owned declarations, same axiom
result).

**Per-tube chart interface (commit `0e3601e7`).**  The tube-coordinate side of L4 is now an
explicit interface: `TubeChart M k` bundles a closed tube, a prescribed disc, a half-space
coordinate `T ≃ₜ ↥(HalfSpace k)` and the disc/interior/frontier matching.
`TubeChart.toTubeFamilyData` packages one chart into a single-tube `TubeFamilyData`
generically (the only non-structural fields being closedness and the trivial locally finite
family over `Unit`), and `singleTubeChart` gives the Euclidean inhabitant directly from L1's
`singleTubeData`. A manifold producer of locally flat product charts can therefore target
`TubeChart` with no further packaging work. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110218Z/` (302 owned declarations, same axiom
result).

**L4-a: closed-to-open locally finite expansion (commit `70761f00`).**  The topological half of
the p. 308 tube local finiteness is compiled: `exists_locallyFinite_open_superset` says that a
pairwise disjoint locally finite family of closed sets in a paracompact space has a locally
finite family of open neighbourhoods. It is derived from Mathlib's paracompact
`precise_refinement` applied to the open cover `u i = M \ ⋃_{j ≠ i} S j` (a cover exactly
because the family is pairwise disjoint); each `S i` lands in `U i` because the refined cover
still covers and `U k ⊆ u k` for `k ≠ i`. Pseudo-emetric spaces are paracompact by a Mathlib
instance. Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T110126Z/` (270 owned
declarations, same axiom result).

**L1 complete: Euclidean compact-obstacle tube datum (commit `9be451a7`).**  The Euclidean
single-obstacle tube producer is now compiled end to end.  `interior_halfSpace` and
`frontier_halfSpace` give the model interior/frontier; `tube_eq_preimage_halfSpace`,
`interior_tube` and `frontier_tube` transfer them through the ambient coordinate;
`singleTubeData` is the resulting single-tube `TubeFamilyData` (tube `{⟪x - p, n⟫ ≤ r}`,
disc the coordinate preimage of `modelDisc`, closedness, local finiteness, disc containment,
disc matching, interior matching and the boundary collar); `tube_disjoint_obstacle` shows the
tube avoids an obstacle beyond its boundary; and `exists_singleTubeData_avoiding` combines it
with `exists_separating_functional`, so that for `p` outside the closed convex hull of a
nonempty compact obstacle there is a single-tube datum whose tube avoids the obstacle.
Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T105713Z/` (264 owned declarations,
same axiom result).

**Full L1 half-space coordinate (commit `d9d81c53`).**  The half-space tube coordinate is
compiled end to end: `orthonormalSplitHomeomorph` (`E ≃ₜ ℝ × (ℝ ∙ n)ᗮ`),
`orthComplementHomeomorph` (`(ℝ ∙ n)ᗮ ≃ₜ ℝ^k` for `finrank E = k + 1`, via equal-finrank
linear equivalence and the finite-dimensional linear homeomorphism),
`halfspaceCoordinateAmbient` (the composite `E ≃ₜ ℝ × ℝ^k`, translate by `-p`, split along
`n`, flip the first coordinate by `r`), the first-coordinate computation
`r - ⟪x - p, n⟫`, the membership characterization, and the restricted
`halfspaceCoordinate : ↥{⟪x - p, n⟫ ≤ r} ≃ₜ ↥(HalfSpace k)`. Only the datum assembly (disc as
the preimage of `modelDisc`, interior matching and boundary collar from the coordinate
formula) remains for a compiled L1 single-tube datum. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105440Z/` (248 owned declarations, same axiom
result).

**Orthogonal decomposition homeomorphism (commit `566f66f2`).**  The first half of the L1
half-space coordinate is compiled: `orthonormalSplitHomeomorph` gives
`E ≃ₜ ℝ × (ℝ ∙ n)ᗮ` for a unit vector `n`, by `x ↦ (⟪n, x⟫, x - ⟪n, x⟫ • n)` with the inverse
`(s, v) ↦ v + s • n` (a homeomorphism, not an isometry, because the product carries the sup
norm). The remaining half of L1's coordinate is a homeomorphism `(ℝ ∙ n)ᗮ ≃ₜ ℝ^k` and the
alignment with the standard half-space model. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105221Z/` (219 owned declarations, same axiom
result).

**Euclidean compact-obstacle tube geometry (commit `ad67959a`).**  The set geometry of L1 is now
compiled: `exists_separating_functional` (for `p` outside the closed convex hull of a nonempty
set, a unit normal `n` and `d > 0` with `d ≤ ⟪x - p, n⟫` on the set, via the nearest point of
the closed convex hull and the variational inequality — the hypothesis is sharp, as a half-space
through an interior point cannot avoid the obstacle), `halfspace_contains_ball`,
`halfspace_disjoint_obstacle`, and `exists_halfspace_tube_avoiding` (a closed half-space
containing the ball around `p` and disjoint from the obstacle).  What remains for a full
`TubeFamilyData` entry is only the half-space coordinate to `H^k`.  Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104956Z/` (210 owned declarations, same axiom
result).

**Remaining-gap staging note and axis-aligned tube geometry (commit `2524c946`).**  `GAP.md`
isolates the single remaining mathematical obligation (the p. 308 single-tube existence with
tail-avoidance), records why the obvious shortcuts fail (no global chart; a tube starting in
`K n` cannot avoid `K n`; at most two disjoint half-space slabs; local finiteness is asserted,
not automatic), stages the work as L1–L4 with exact statements, and anchors the literature.
Two elementary axis-aligned facts are compiled: `ball_subset_slab` and
`slab_disjoint_of_subset`. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104714Z/` (204 owned declarations, same axiom
result).

**Refined local-finiteness criterion (commit `5a41b7b7`).**  A subtlety in the previous
exhaustion criterion: a tube starting at a prescribed point `p_i` cannot avoid an exhaustion
set `K n` that contains `p_i`, so `locallyFinite_of_avoids_exhaustion` is not directly
applicable.  The source's actual structure is heads plus tails: the prescribed discs are
locally finite (they lie in a locally finite chart cover), while each tube's tail avoids
`K n`.  `locallyFinite_of_heads_and_tails` proves that if `T n ⊆ H n ∪ (K n)ᶜ`, the heads `H`
are locally finite, and `K` is a covering exhaustion, then the tubes are locally finite.  This
matches Lashof p. 308's construction and does not require the whole tube to avoid `K n`.
Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T104224Z/` (202 owned declarations, same
axiom result).

**Datum-level induction (commit `43883c98`).** The p. 308 induction is now formalized at the
contract level: `TubeFamilyData.empty` is the base case (the empty family over `Empty`), and
`TubeFamilyData.insert` adds one tube with its own coordinate, disc, interior and collar data,
disjoint from the family, using the Option insertion lemmas. So the construction reduces to a
single geometric obligation: **at each stage, produce one new tube** (closed, disjoint from
the current family and from the exhaustion set, with the half-space coordinate and matching
data). The family-level bookkeeping is proved. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104028Z/` (201 owned declarations, same axiom
result).

**Producer-side bookkeeping for the inductive construction (commit `e14e60a8`).** Three lemmas
formalize the mechanism by which Lashof p. 308's induction achieves local finiteness:
`locallyFinite_of_avoids_exhaustion` (if the n-th tube avoids the n-th member of an exhaustion
`K n ⊆ interior (K (n+1))` that covers, then the family is locally finite — the point in
`K N` gets the neighbourhood `interior (K (N+1))`, which meets only the first `N+1` tubes);
`locallyFinite_option_insert` and `pairwiseDisjoint_option_insert` (adding one more tube
preserves local finiteness and pairwise disjointness, i.e. the inductive invariant). What
remains geometric is the *existence* of each new tube with its matching data, not the
bookkeeping. Receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T103910Z/` (183 owned
declarations, same axiom result).

**Homeomorphism invariance of the tube datum (commit `f94b8bc3`).** `TubeFamilyData.mapHomeomorph`
transports a tube datum along a homeomorphism `c : M ≃ₜ N`: closedness, pairwise disjointness,
local finiteness (the non-trivial part), disc containment, the conjugated tube coordinates
`e i ∘ c.symm`, disc matching, interior matching (via `Homeomorph.image_interior`) and the
frontier collar (via `Homeomorph.image_frontier`) all transport. This is a producer-side tool:
a tube model built in one space (e.g. `ℝ × ℝ^k`) can be moved to any homeomorphic space, and
it confirms the contract is topological-invariant. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103733Z/` (179 owned declarations, same axiom
result).

**Two-tube inhabitant and instance (commit `2ffcb1c0`).** `twoSlabTubeData` is a compiled
two-tube inhabitant of `TubeFamilyData` in `ℝ × ℝ^k`: the disjoint closed tubes
`{p.1 ≤ 0}` and `{p.1 ≥ 1}`, with the flipping and shifted half-space coordinates, genuine
discs `(p.1+1)² + ‖p.2‖² ≤ 1/64` and `(p.1-2)² + ‖p.2‖² ≤ 1/64`, and all fields proved
(including multi-index local finiteness and pairwise disjointness). `twoSlab_p309_instance`
runs the reduction on it, yielding a global isotopy whose time-one image misses the union of
**both** discs. This is the first non-vacuous test of the multi-tube interface (union over the
index type, disjointness, local finiteness) through the whole chain. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103515Z/` (168 owned declarations, same axiom
result).

**Right-slab tube coordinate (commit `1d5acf7c`).** The producer-side pieces are extended for the
second slab: `interior_right_slab` (`interior {p.1 ≥ 1} = {p.1 > 1}`) and
`shiftRightHalfSpace`, the homeomorphism `↥{p.1 ≥ 1} ≃ₜ ↥(HalfSpace k)`, `(s,x) ↦ (s-1,x)`.
With the left-slab `flipLeftHalfSpace` these are the two tube coordinates needed for a
compiled two-tube inhabitant of `TubeFamilyData`. Also noted: Mathlib already provides
`LocallyFinite.finite_nonempty_inter_compact`, the p. 309 phrase “only a finite number of
tubes meet any compact set”, so that producer-side fact need not be reproved. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103356Z/` (155 owned declarations, same axiom
result).

**Compiled inhabitant of the tube datum (commit `3f3d9628`).** `TubeFamilyData` is not vacuous:
`slabTubeData` inhabits it in `ℝ × ℝ^k` with one closed slab tube `{p.1 ≤ 0}`, the flipping
half-space coordinate `(s,x) ↦ (-s,x)` (`interior_slab` identifies the slab interior), the
genuine disc `(p.1+1)² + ‖p.2‖² ≤ 1/64`, and all six fields proved. Applying the reduction
gives `slab_p309_instance`: a global isotopy through open embeddings whose time-one image
misses that genuine disc. This exercises the full conditional chain
(coordinate → conjugation → assembly) on real geometry, not just the consumer. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103159Z/` (143 owned declarations, same axiom
result).

**Full p. 309 reduction (commit `f54f4620`).** The exact producer contract is now a Lean
structure, `TubeFamilyData`: a locally finite pairwise disjoint family of closed tubes with
prescribed discs, tube homeomorphisms `e i : T i ≃ₜ H^k`, disc matching
`e i '' (T i ∩ D i) = modelDisc`, interior matching and boundary-collar matching. The theorem
`lashof_p309_reduction` consumes exactly this datum plus the (proved) model-push properties
and produces the global isotopy through open embeddings whose time-one image misses
`⋃ i, D i`. This is the whole p. 309 step as one conditional theorem: the only remaining
input is an inhabitant of `TubeFamilyData`, i.e., the p. 308 geometry. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102808Z/` (120 owned declarations including
structure projections, same axiom result).

**Model-input interface closed (commit `65decf59`).** The conjugation's fixed-collar threshold was
`< 1/2`, but the concrete axial compression only fixes `p.1 ≤ 1/4`; the threshold is now
`< 1/4` throughout the conjugation lemmas, which is exactly what the model push supplies.
Two new lemmas close the model-input side:
`pushφ_pos` (the axial compression strictly preserves `{p.1 > 0}`) and
`exists_halfspace_push_strict`, which exposes joint continuity, `Φ 0 = id`, slice open
embeddings, the `< 1/4` collar, `H`-preservation, strict interior preservation and
time-one disc omission — exactly the hypotheses of
`exists_tube_push_of_model_push`. Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102714Z/` (94 owned declarations, same axiom
result).

**The conjugation is complete (commits `994e6d17`, `3cb99a1c`).**
`isOpen_tubePush_image_interior` proves the interior open-map (the `e`-image of an open
`S ⊆ interior T` is ambient-open, `Φ t` of it is ambient-open, and `e.symm` brings it back
open in `T` and inside `interior T`); `tubePush_isOpenEmbedding` assembles continuity,
injectivity, the interior open-map and the frontier local identity into
`IsOpenEmbedding (tubePush e Φ hΦmap t)`; and `exists_tube_push_of_model_push` packages the
time-zero identity, outside identity, tube preservation and whole-image disc omission into
exactly the per-tube hypotheses of `exists_simultaneous_isotopy`. The conditional p. 309
chain is therefore closed end-to-end: the only remaining input is the p. 308 geometric
producer (closed locally finite disjoint tubes, tube homeomorphisms `e` with disc and
interior matching, and the model push). Receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102535Z/` (92 owned declarations, same axiom
result).

**Correction to the previous paragraph's gap.** The `H`-restriction of `Φ t` is *not* needed:
the `e`-image `E` of an open `S ⊆ interior T` is not merely open in `↥H`, it is **ambient
open**, because it is contained in the ambient-open `{p | 0 < p.1}` and the helper converts
“open in `↥H` and contained in an ambient open subset of `H`” into ambient openness. Hence
`Φ t '' E` is ambient open directly from `hΦemb`, without asking `Φ_H` to be open. This is
proved as `isOpen_image_e_of_isOpen` (89 owned declarations, receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102339Z/`). What remains for the open embedding
is only the element chase identifying the resulting ambient-open set with
`tubePush e Φ hΦmap t '' S`.

The remaining chain to the p. 309 isotopy is now: p. 308 tube producer (missing) → tube
homeomorphism with boundary matching (`TARGET.md` §2.2, missing) → conjugation
(`TARGET.md` §2.3: definitions, tube preservation and initial condition proved; continuity
core proved; disc/injectivity/openness missing) → **model push (proved)** + **p. 309 assembly
(proved)**.

---

## 5. The exact missing premise

The paper's p. 308 step 7 is the missing premise. Its precise Lean statement is in
`TARGET.md` §1; the essential content is:

> From a connected noncompact topological `(k+1)`-manifold `M` (`k+1 ≥ 3`), a locally finite
> family of points `p i ∈ M`, and, for each `i`, *some* proper path from `p i` to infinity,
> produce a locally finite pairwise disjoint family of closed tubes `T i ≃ H^{k+1}`, each
> containing a prescribed closed disc `D i` in its interior, with the tube boundary matched to
> `∂H^{k+1}`, and with the prescribed discs carried to the standard model disc.

This is **not** an isotopy statement and must not be replaced by one. The consumer
`exists_simultaneous_isotopy` then yields the isotopy. The p. 309 “obvious isotopy of `H^m`”
is a further explicit Euclidean construction; the per-tube push is its conjugation to each
tube.

There are two honest ways to proceed:

* **Prove it.** This requires (a) the induction step of `TARGET.md` §3, (b) the topological
  tubular-neighbourhood theorem for locally flat rays, (c) triviality of the normal tube, and
  (d) the half-space push. (a) is the hard geometric part; (b)+(c) are standard but absent
  from Mathlib; (d) is explicit real analysis.
* **Isolate it as an explicit geometric hypothesis** in a consumer theorem, with the exact
  fields above and a real Euclidean instance (as `TARGET.md` §4 does), and prove the consumer.
  This is honest only if the hypothesis is *not* the desired isotopy; it is a genuine supply
  of tubes and discs.

The audit recommends the second route for the immediate next step, because (a) is a research-
level geometric theorem (the p. 308 induction is not formal even in the paper), while the
consumer and the Euclidean model push are tractable and immediately useful to the project.

---

## 6. The dependency chain, verified where possible

```
[chart cover + shrinkings + top-handle discs]        p. 304, p. 306
        │  (L1) locally finite centres p i
        ▼
[some proper path from each p i]                     p. 307  (L2)
        │  (NOT: injective, flat, disjoint, tubular)
        ▼
[new locally flat pairwise disjoint proper rays]     p. 308 step 7  ← MISSING (asserted only)
        │  + normal tubes, disjoint, trivial ≅ H^m
        ▼
[locally finite tube family in the original M]       p. 309  ← asserted, not derived
        │
        ▼
[per-tube push isotopy of H^m]                       p. 309 "obvious isotopy"  ← PROVED (model push)
        │  conjugated to each tube, fixed near ∂T i
        ▼
[simultaneous isotopy Ψ of M]                        p. 309 ← PROVED HERE (consumer)
        │  Ψ 1 open embedding, image misses ∪D i
        ▼
[f := f̂ ∘ Ψ 1 on the original M]                     p. 304
        │  df ∼ g (separate differential-topology obligation)
        ▼
[immersion / local homeomorphism on the puncture]    Lees/Lashof, separate
        ▼
ActualPunctureOpenImmersionInput → smooth atlas      separate, unproved
```

The only link proved end-to-end in this task is the last-but-three: from a *supplied* locally
finite disjoint closed tube family with per-tube pushes, to the global isotopy. Every other
arrow is either a real theorem absent from Mathlib (tube existence/triviality, half-space
push) or an unproved assertion of the source (the p. 308 induction).

---

## 7. The absolute case `X = ∅` and the smoothing application

The project's final consumer works on the puncture `P = ({p}ᶜ : Set M)` of a closed
topological 4-manifold `M ≃ₕ S⁴`. `P` is connected, noncompact, second countable, locally
compact, metrizable and locally path connected. It is the ambient manifold for pp. 307–309 in
the absolute case. Consequences, checked against the source:

1. **No complement-space switch.** `X = ∅`, so `M − X = M = P`. The centres `p i`, the paths,
   the tubes and the isotopy are all in `P`; local finiteness is with respect to `P`'s
   topology. There is no question of “properness in the complement” for this case.
2. **The p. 307 cover is a cover of `P`.** The locally finite `{U i}` with compact shrinkings
   `{V i}` is chosen on the ambient manifold; the discs `P j` and the `p i` lie in it.
3. **The tubes escape to infinity in `P`.** `P` is noncompact, so proper rays exist; this is
   where the closedness of `M` is used (removing the point makes the space noncompact).
4. **The isotopy is fixed on a neighbourhood of `X`.** For `X = ∅` this is vacuous. The
   isotopy is *not* fixed outside a compact set: it moves points along the tubes to infinity.
   A compactly supported isotopy could not omit any nonempty disc: on a connected noncompact
   manifold, an injective continuous map that is the identity outside a compact set is
   surjective (proper ⇒ closed image; invariance of domain ⇒ open image; connectedness ⇒
   clopen). This is a precise reason why the p. 307–309 construction is necessarily
   unbounded and why a locally finite *compact* chart-ball family alone cannot replace it.
5. **The result is an isotopy of `P`, not of the closed `M`.** It is an open embedding
   `Ψ 1 : P → P` missing the omitted discs, exactly what p. 304 restricts `f̂` to.

The general noncompact locally-flat-`X` branch (Case 2 of p. 308) is not needed for this
application and is not audited in detail here. Its one delicate point, noted for completeness:
the phrase “we can replace `X` by a product neigh `X × [0,1]` of `X` in `M`” (p. 308,
`dim X = m−1`) presupposes a global product collar of `X`, which is not a consequence of
local flatness in general; Codex's `NEXT_CONSUMER.md` already flags this as a source-
interpretation issue. It is outside the absolute case.

---

## 8. Interface corrections proposed (with precise reasons)

These are proposed to Codex as contract changes; none is a claim that the original theorem is
false.

1. **The chart-ball omission contract is not the p. 307–309 theorem.** Codex's
   `TARGET.md` (`exists_relative_locally_finite_ball_omission`) takes a locally finite
   pairwise disjoint family of chart balls and concludes an isotopy into `M` missing them.
   The p. 307–309 argument does not have this form: it produces proper escape rays/tubes
   *first*, and the omission is performed along them. The chart balls are the objects to be
   omitted, not the escape structure. A compactly supported isotopy cannot omit a nonempty
   compact set (§7.4), so any proof of the chart-ball contract must construct an unbounded
   isotopy; the paper's only construction of that unbounded isotopy is via the tubes. The
   contract should therefore either (a) take the tube/ray data as an explicit input (as
   `TARGET.md` §1 does), or (b) state and prove the p. 308 induction as part of the theorem.
   As stated, the chart-ball hypotheses do not exhibit the escape data and are not justified
   by the cited pages.
2. **Do not route through `X`'s product collar in the absolute case.** For `X = ∅` the
   product-collar discussion is irrelevant. The absolute contract should not mention a
   product neighbourhood of `X`, coorientation, or normal-line triviality of `X`.
3. **The isotopy output is into `M`, not onto `M`.** The compiled lemma states this
   correctly. A contract requiring a surjective ambient homeomorphism whose range avoids a
   nonempty set is inconsistent (a surjection is onto).
4. **Closed tubes, not open tubes.** The consumer's continuity proof and the selection lemma
   need `IsClosed (T i)`. The source's `H^m` is a closed half-space. An open-tube version
   would need a different statement (the patch is not continuous at a boundary point of an
   open tube where another tube accumulates).
5. **Local finiteness must be a hypothesis of the family, not a consequence of properness.**
   §3.5 gives an explicit counterexample. Any producer contract that returns only “proper
   embedded rays” is insufficient for the consumer.

---

## 9. Verification, scope and honesty statement

* Compile: official Lean 4.35.0, `tools/lean_check.py --task DS-001-PROPER-TUBES
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`, exit code 0.
* Axiom audit: all owned declarations (including generated) use only
  `propext, Classical.choice, Quot.sound`; no `sorry`/`admit`/`sorryAx`; no owned axioms;
  no `unsafe`/`partial`/`implemented_by`.
* Status: `AUTHOR_KERNEL_PASS_PENDING_PEER`. This is **not** independent review, **not**
  integration, and **not** acceptance of any pre-existing Codex module (including
  `ProperRay.lean`).
* I did not recompile or re-audit Codex's `ProperRay.lean` (read-only, outside my write
  scope); its handoff records `AUTHOR_VERIFIED`.
* No original Poincaré theorem, smoothing theorem, or p. 308 construction is claimed.
* All page quotations were read from the rendered page images
  (`pdftoppm`, printed pp. 304, 305, 306, 307, 308, 309) and cross-checked against the
  AMS 1971 version, printed pp. 142–143. The OCR text was not used as the source of any
  quotation.
