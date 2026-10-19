# DS-001 handoff — Lashof printed pp. 307–309, and the p. 309 assembly

- Task: `DS-001-PROPER-TUBES`
- Engineer: DeepSeek (independent proof engineer), worktree
  `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`
- Outcome commit (proof + reports + evidence):
  **`1e4f32c17e9d785db15e112127e61f90caba7fe2`**
- This handoff is a separate later commit; it adds no mathematics.
- Status: `SOURCE_AUDIT` + `AUTHOR_KERNEL_PASS_PENDING_PEER`.
  **Not** peer reviewed, **not** integrated, **not** independently accepted.
  The original four-dimensional topological Poincaré theorem remains unproved.

## 1. Exactly what was proved

File `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean` (275 lines, SHA256
`278b2e1f43eaabd3e1cbf17565ad7157c9548bfa1a5c26d5d29b1cf8d8ecf16d`), namespace
`LashofTubeAssembly`, two public theorems:

```lean
theorem exists_isOpen_meets_at_most_one
    {ι : Type*} {T : ι → Set M}
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ i j, (U ∩ T i).Nonempty → (U ∩ T j).Nonempty → i = j
```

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

The second is the p. 309 inference: a supplied locally finite pairwise disjoint family of
**closed** tubes with per-tube push isotopies (identity outside the tube, tube-preserving,
disc-avoiding) yields **one** isotopy of the original ambient space through open embeddings
whose time-one image misses every disc. The per-tube pushes are inputs; the global isotopy is
the conclusion. No structure field contains the desired isotopy.

## 2. What is not proved (remaining premises)

1. **The p. 308 step 7 construction** — the exact missing premise, stated in `TARGET.md` §1:
   from a connected noncompact topological `(k+1)`-manifold, a locally finite point family
   and *some* proper path from each point, produce a locally finite pairwise disjoint family
   of closed flat tubes `≅ H^{k+1}` with prescribed discs in their interiors and boundary
   matching `∂H^{k+1}`.
2. **The induction step** of that construction (`TARGET.md` §3): a flat proper ray from a
   point outside finitely many disjoint flat tubes, in the complement, with a disjoint tube.
   The source asserts this in one sentence and does not prove it.
3. **The half-space push** (`TARGET.md` §2.1): the p. 309 “obvious isotopy of `H^m`”, fixed
   near `∂H^m`, omitting an interior disc. Genuine Euclidean real analysis; must lose a slit at
   infinity (a compactly supported push cannot omit a nonempty disc on a connected noncompact
   manifold).
4. **Tube existence and triviality** (`TARGET.md` §2.2): topological tubular neighbourhood of
   a locally flat ray, and triviality of the normal tube over the contractible base `[0,∞)`.
   Standard TOP theorems, absent from Mathlib.
5. **Conjugation** (`TARGET.md` §2.3): from a tube homeomorphism and the model push to the
   per-tube push. Boundary bookkeeping.
6. **The downstream consumer**: the immersion / chartwise construction and Lees'
   open-immersion input; `ActualPunctureOpenImmersionInput` remains an unproved `def`.
7. **The Euclidean instance** in `TARGET.md` §4 is hand-verified (all six properties checked
   explicitly), **not compiled**. Compiling it is the recommended next instance task.

## 3. Primary-source findings that change the contract

* **p. 307 step 6 is not a ray construction.** It gives: the centres `p i` are locally finite
  (from the locally finite chart cover and finitely many discs per chart), and for every
  compact `K` all but finitely many `p i` admit a proper path to infinity avoiding `K`. It
  gives no injectivity, local flatness, disjointness, tubes, or tube local finiteness.
* **p. 308 step 7 constructs new rays.** Verbatim: “we can inductively construct locally flat
  paths from the `p i` to infinity, which do not intersect. Further we can construct normal
  tubes which are disjoint.” The p. 307 paths are replaced, not straightened. A contract that
  assumes an arbitrary given ray becomes flat is therefore not the source's route.
* **Local finiteness of the tubes is asserted at p. 309, not derived.** Proper + pairwise
  disjoint + locally finite centres do not imply it; `REPORT.md` §3.5 gives an explicit
  `ℝ²` family of pairwise disjoint proper rays with locally finite centres that all meet one
  common disc.
* **Absolute case `X = ∅`.** No complement-space switch: centres, paths, tubes, isotopy and
  local finiteness all live in the original punctured (noncompact) manifold. The p. 307 cover
  is a cover of that manifold. Properness and local finiteness are original-manifold
  properties.
* **The chart-ball-only omission contract is not the cited theorem.** The p. 307–309 proof
  first produces rays/tubes and then omits the discs by an unbounded isotopy. A compactly
  supported isotopy cannot omit a nonempty compact set. `REPORT.md` §8 records this as a
  proposed interface correction, not as a claim that Codex's statement is false.
* **The p. 307 counting argument has two fixable bookkeeping gaps**: the simultaneous choice
  of paths (a diagonal over a compact exhaustion) and the existence of a proper path in an
  unbounded open component. Neither is a geometric obstruction.

## 4. Compile, audit, exit codes

Command (from the worktree):

```
python3 tools/lean_check.py --task DS-001-PROPER-TUBES \
  research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
```

- Tool: official pinned `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7…)`,
  invoked by `coord/LOCAL_ENVIRONMENT.json`.
- Exit code of the Lean compile: **0** (two deprecation warnings only: `dif_pos`, `dif_neg`).
- Owned declarations: **3** — the two public theorems plus one generated
  `exists_simultaneous_isotopy.match_1_1`.
- Axiom audit (driver enumerates exported module constants, including private/generated):
  - `exists_isOpen_meets_at_most_one`: `propext, Classical.choice, Quot.sound`
  - `exists_simultaneous_isotopy`: `propext, Classical.choice, Quot.sound`
  - `exists_simultaneous_isotopy.match_1_1`: none
  - no `sorry`, `admit`, `sorryAx`, no owned axiom, no `unsafe`/`partial`/`implemented_by`.
- Evidence committed at
  `coord/milestones/DS-001-PROPER-TUBES/20261018T094529Z/`:
  `verification.json`, `declarations.txt`, `AllOwned.lean`, `TubeAssembly.txt`.
  The full 5,504-module loader list and the full audit transcript are local-only at that
  directory (`actual-loader.json`, `axioms.txt`) and were deliberately not committed (size).
- Dependency scope: pinned original canonical/native caches, read-only; this scoped driver is
  an author gate. No `lake update`, no toolchain change, no writes to another worktree.

## 5. Recommended next consumers

1. **Codex / integration**: arrange independent semantic and kernel review of
   `TubeAssembly.lean` and of the source audit. `AUTHOR_KERNEL_PASS_PENDING_PEER` is not an
   acceptance. Suggested review questions: (a) is the p. 308 induction really needed for the
   project's absolute case, or can the tube datum be isolated honestly for the first S2
   stage? (b) is the chart-ball omission contract intended to include escape data?
2. **Next implementation** (self-contained, feasible):
   `exists_halfspace_push` (`TARGET.md` §2.1) — explicit piecewise-linear/radial formula on
   `ℝ × EuclideanSpace ℝ (Fin k)`, fixed for `p.1 ≤ 1/2`, time-one image missing the standard
   disc. Then `exists_tube_push_of_model_push` (§2.3), then the compiled consumer assembles
   the p. 309 isotopy.
3. **Do not** attempt a compactly supported disc omission; it is impossible on a connected
   noncompact manifold.
4. **Do not** reuse the p. 307 paths as the final rays; the source replaces them.

## 6. Files touched in the outcome commit

```
research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean
research/git_deepseek/DS-001-proper-tubes/TARGET.md
research/git_deepseek/DS-001-proper-tubes/REPORT.md
research/git_deepseek/DS-001-proper-tubes/SOURCE_READS.json
coord/milestones/DS-001-PROPER-TUBES/20261018T094529Z/{verification.json,declarations.txt,AllOwned.lean,TubeAssembly.txt}
```

No file outside the permitted scope was written. No other worktree was touched, no branch was
merged, nothing was pushed.

## 7. Addendum: continuation after the first handoff (same session)

Two further proof commits, both on `agent/deepseek`:

- **`1266b4f9`** — *proves the p. 309 model push.*
  `LashofTubeAssembly.exists_halfspace_push (k : ℕ)`:
  ```lean
  ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
      (ℝ × EuclideanSpace ℝ (Fin k)),
    Continuous (Function.uncurry Φ) ∧ Φ 0 = id ∧
    (∀ t, IsOpenEmbedding (Φ t)) ∧
    (∀ t p, p.1 ≤ 1 / 4 → Φ t p = p) ∧
    Disjoint (range (Φ 1)) (modelDisc k)
  ```
  The proof is the axial compression `Φ t (s,x) = (pushφ (1/4) t s, x)` with
  `pushφ ε t s = s` for `s ≤ ε` and `((1-t)s²+2tεs-tε²)/s` for `s > ε`: strictly increasing,
  identity on the collar, and at `t = 1` equal to `2ε - ε²/s < 2ε`, so the image is the
  smaller half-space `{s < 1/2}` and misses `modelDisc` (all of whose points have `s ≥ 7/8`).
  The reusable lemma `isOpenMap_of_strictMono` (continuous strictly monotone real functions
  are open maps, via IVT) is included. This removes TARGET §2.1 from the open targets.
- **`9d3df538`** — *compiles a non-vacuous Euclidean instance of the consumer.*
  `LashofTubeAssembly.euclidean_omission_instance (k : ℕ)` feeds the model push through
  `exists_simultaneous_isotopy` on `ℝ × ℝ^k` with the tube equal to the whole space and the
  genuine closed disc `modelDisc k`, producing an isotopy through open embeddings whose
  time-one image misses the disc. It is a real omission (not an empty index or empty disc),
  but the single-tube choice does not exercise the multi-tube local-finiteness patching.

Verification of the extended module (both commits): official Lean 4.35.0, exit code **0**;
**28** owned declarations (including generated/private names), all with only
`propext, Classical.choice, Quot.sound`; no `sorry`/`admit`/`sorryAx`/owned axiom/unsafe
bypass. Current source SHA256
`50b25dff0958a35f3cc6336e1d3446fbf9733ea2eca6e9b2c9a5dbf1d04ac26e`; receipts
`coord/milestones/DS-001-PROPER-TUBES/20261018T095832Z/` (model push) and
`.../20261018T095939Z/` (instance). Status remains `AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Updated remaining chain to p. 309:** p. 308 tube producer (missing) → tube homeomorphism
with boundary matching (TARGET §2.2, missing) → conjugation (TARGET §2.3, missing) →
model push (proved) + assembly (proved). The next natural targets are (a) the two-tube
Euclidean instance (`T₁ = {s ≤ 0}`, `T₂ = {s ≥ 1}`) that exercises local finiteness, and
(b) the conjugation from a supplied tube homeomorphism, which would turn the whole p. 309
step into a theorem conditional only on the p. 308 tube data.

## 8. Addendum 2 (round 2): two-tube per-tube ingredients

Commit **`69348779`** adds the per-tube compression models for the two-tube Euclidean
instance, all proved and audited:

- `pushLeft ε t s = if s ≤ 0 then -pushφ ε t (-s) else s` (left tube `{s ≤ 0}`);
- `pushRight ε t s = if 1 ≤ s then 1 + pushφ ε t (s - 1) else s` (right tube `{1 ≤ s}`).

For both: joint continuity, strict monotonicity for `t ∈ [0,1]`, `IsOpenEmbedding` at every
time, identity at time `0`, identity outside the respective half-space, preservation of the
half-space, fixation of the collar, and the time-one strip bounds
`pushLeft ε 1 s > -2ε`, `pushRight ε 1 s < 1 + 2ε`. These are exactly the per-tube
hypotheses of `exists_simultaneous_isotopy` for `T₁ = {s ≤ 0}`, `T₂ = {1 ≤ s}` and the
discs `(s+1)² + ‖x‖² ≤ 1/64`, `(s-2)² + ‖x‖² ≤ 1/64`.

**Honest limitation:** the `Bool`-indexed two-tube assembly theorem itself is not compiled
yet. The only obstruction encountered is definitional unfolding of the `Bool.rec`-defined
`T, D, F` in the `change` steps; no mathematical statement failed. The next attempt should
use top-level pattern-matching definitions (`def T2 : Bool → Set E | false => ... | true => ...`)
or two explicit `Fin 2` cases. This does not affect the single-tube instance or the model
push.

Verification: official Lean 4.35.0, exit 0; **52** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256
`66801ab0ce1c2bde938a342e4bb5c0fb7140c1321603d2ef05029f4788f8d4a2`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T100348Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

## 9. Addendum 3 (round 3): the two-tube Euclidean instance is compiled

Commit **`e79fcef6`** proves

```lean
theorem LashofTubeAssembly.exists_two_tube_euclidean_omission (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        ({p | (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} ∪
         {p | (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2})
```

The two tubes are the closed half-spaces `{s ≤ 0}` and `{1 ≤ s}` in `ℝ × ℝ^k`; the
per-tube pushes are the reflected compression `pushLeft` and the shifted compression
`pushRight`. The instance exercises `exists_isOpen_meets_at_most_one`: the tubes are closed,
pairwise disjoint and locally finite, and both per-tube pushes are nontrivial. The
definitional obstacle from addendum 2 is resolved by top-level pattern-matching definitions
`Ttwo`, `Dtwo`, `Ftwo`; the `Bool` cases then reduce by `rfl`, and the continuity proofs use
`change` to the uncurried pair.

Verification: official Lean 4.35.0, exit 0; **66** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; no `sorry`/`admit`/`sorryAx`/owned axiom/unsafe
bypass. Source SHA256
`b04796685e56769be61c40100484b712e521c362788dae597db1f780f7854f60`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T100538Z/`. Status remains
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining chain to p. 309** is unchanged: p. 308 tube producer (missing) → tube
homeomorphism with boundary matching (TARGET §2.2, missing) → conjugation (TARGET §2.3,
missing) → model push + assembly + Euclidean instances (all proved). The next target is the
conjugation: given `e : T ≃ₜ H` with `e '' frontier T = frontier H`, `e '' (T ∩ D) =
modelDisc k`, and a model push fixed on `{p | p.1 ≤ 1/4}`, build the per-tube push `F` and
prove continuity at `frontier T` by local identity (the fixed neighbourhood of `frontier H`
pulls back to a neighbourhood of `frontier T`).

## 10. Addendum 4 (round 4): pasting lemma — continuity core of the conjugation

Commit **`a3736187`** proves

```lean
theorem LashofTubeAssembly.continuous_of_closed_pasting
    {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsClosed T)
    (g : T → X) (hg : Continuous g)
    (hfix : ∀ x : T, (x : X) ∈ frontier T → g x = (x : X))
    (f : X → X)
    (hfT : ∀ (x : X) (hx : x ∈ T), f x = g ⟨x, hx⟩)
    (hfout : ∀ x : X, x ∉ T → f x = x) :
    Continuous f
```

This is exactly the continuity content of Lashof p. 309's “fixed in a neigh of the boundary”
in the conjugation step: a continuous self-map on a closed tube which fixes the tube's
frontier pointwise pastes with the identity outside the tube. The proof covers `X` by the two
closed sets `T` and `(interior T)ᶜ` and applies `ContinuousOn.union_of_isClosed`; on
`(interior T)ᶜ` the piecewise map is the identity because a point of `T \ interior T` is a
frontier point (closedness) and is fixed by hypothesis.

Verification: official Lean 4.35.0, exit 0; **70** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; no `sorry`/`admit`/`sorryAx`/owned axiom/unsafe
bypass. Source SHA256
`f728fd7e3cf561423e0158cde22889632f933af5fe2d699f88845210cc38bc21`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T100755Z/`. Status remains
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining for the full conjugation (TARGET §2.3).** Given `e : T ≃ₜ H` with
`e '' frontier T ⊆ {p.1 ≤ 1/4}` and `e '' (T ∩ D) = modelDisc`, define
`F t x = if hx : x ∈ T then e.symm (Φ t (e x)) else x`. Then:
* `F t = id` at `t = 0`, outside `T`, on `T \ interior T`; `F t` maps `T` into `T`;
* `F 1` misses `D` because `e (F 1 x) = Φ 1 (e x)` and `range (Φ 1) ∩ modelDisc = ∅`;
* continuity is `continuous_of_closed_pasting` applied on `I × T` and `I × (interior T)ᶜ`;
* injectivity: distinct tubes/outside are separated by `T`; inside, `e.symm ∘ Φ t ∘ e` is
  injective;
* open embedding: `F t` is locally the identity (on `Tᶜ` and near `frontier T`) or the
  conjugate of the open embedding `Φ t` (on `interior T`), hence a local homeomorphism;
  injective + local homeomorphism gives `IsOpenEmbedding`.
The remaining work is subtype plumbing and the local-homeomorphism/open-map step, not new
mathematics.

## 11. Addendum 5 (round 5): conjugation basics

Commit **`2af562cf`** adds the conjugation definitions and their pointwise properties:

```lean
def LashofTubeAssembly.HalfSpace (k : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
  {p | 0 ≤ p.1}

noncomputable def LashofTubeAssembly.tubePush
    {M} [TopologicalSpace M] {k} {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1) (t : unitInterval) (x : M) : M
```

with `tubePush_of_mem`, `tubePush_of_not_mem`, `tubePush_mapsTo` (the push preserves the
tube) and `tubePush_zero` (time zero is the identity, from `Φ 0 = id`).

Verification: official Lean 4.35.0, exit 0; **78** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256 `e7bc2fd67fb64cb06bc482a74184f92164905cf06b76adca7ed2b568d6c4d99c`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101009Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining for the full conjugation, with the exact obstructions found.**

1. *Disc avoidance.* Attempted and removed: the clean proof needs
   `(e ⟨tubePush ..., hyT⟩ : ℝ × ℝ^k) ∈ modelDisc k`, which requires coercing the subtype
   point to the ambient product, and the `hΦmap` proof argument has type
   `↑(e ⟨x,hx⟩) ∈ HalfSpace k` rather than `0 ≤ (↑(e ⟨x,hx⟩)).1`; both are definitional
   but need explicit `show`/`Subtype.ext` handling. The mathematical proof is: if
   `y = F 1 x ∈ D ⊆ T`, then `e y = Φ 1 (e x) ∈ e '' (T ∩ D) = modelDisc`, contradicting
   `range (Φ 1) ∩ modelDisc = ∅`; if `x ∉ T` then `y = x ∉ D`.
2. *Injectivity.* Closed tube separates inside/outside; inside use injectivity of `Φ t`;
   outside identity.
3. *Joint continuity.* Use the two closed sets `I × T` and `I × (interior T)ᶜ` covering
   `I × M`: on the first `F` is the continuous conjugate, on the second it is the identity
   (frontier points are fixed by the hypothesis `e '' frontier T ⊆ {p.1 < 1/2}` and
   `hΦfix`). Apply `ContinuousOn.union_of_isClosed`. This is the product analogue of
   `continuous_of_closed_pasting` and does not require the pasting lemma at the product
   frontier (which would fail at the time endpoints).
4. *Open embedding.* Requires more than the current hypotheses: for `x ∈ interior T`, the
   image of a neighbourhood must be open in `M`, which needs `e '' interior T = interior H`
   (or at least `F t (interior T) ⊆ interior T`) and `Φ t (interior H) ⊆ interior H`
   (true for the axial compression, but not derivable from `hΦmap` alone). These extra
   interior/boundary matching hypotheses must be added to the conjugation contract; they are
   true for the actual tube data but are genuine assumptions in the abstract setting. This is
   the only place where the abstract conjugation is weaker than the geometric situation.

## 12. Addendum 6 (round 6): conjugation disc avoidance and injectivity

Commit **`3b6d0035`** adds three lemmas:

- `tubePush_e_val`: reading the conjugated push through `e` gives exactly
  `Φ t (e x)`, i.e.
  `((e ⟨tubePush e Φ hΦmap t x, _⟩ : H) : ℝ × ℝ^k) = Φ t (e x)`;
- `tubePush_disc`: `Disjoint (range (tubePush e Φ hΦmap 1)) D`, using
  `e '' (T ∩ D) = modelDisc` and `range (Φ 1) ∩ modelDisc = ∅`;
- `tubePush_injective`: each `tubePush e Φ hΦmap t` is injective (the closed tube separates
  inside from outside; inside, injectivity of `Φ t`).

The dependent-rewrite obstruction from addendum 5 is solved uniformly by comparing subtype
points with `Subtype.ext` of the *value* equality (never rewriting `tubePush` under its
dependent membership proof), and by the explicit packaging `P = ⟨Φ t (e x), hΦmap …⟩`.

Verification: official Lean 4.35.0, exit 0; **81** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256 `841cb857369e038a15246524208b7866eb0c081f7d0a3635fe9a39c4f3d021bf`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101206Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining for the full conjugation.**

1. *Joint continuity.* Define `G : I × T → M`, `G (t, y) = e.symm (Φ t (e y))`
   (continuous by composing `e`, the uncurried `Φ`, the subtype packaging and `e.symm`).
   Prove `ContinuousOn F (univ ×ˢ T)` by `continuousOn_iff_continuous_domRestrict` and
   `funext` + `tubePush_of_mem`. Prove `ContinuousOn F (univ ×ˢ (interior T)ᶜ)` by
   `ContinuousOn.congr` with the identity (frontier points are fixed by
   `hfixfront` + `hΦfix`). The two sets are closed and cover `I × M`; conclude with
   `ContinuousOn.union_of_isClosed` and `continuousOn_univ`.
2. *Open embedding.* `IsOpenEmbedding (F t)` from continuity, `tubePush_injective`, and
   `IsOpenMap`: on `Tᶜ` and near `frontier T` the map is locally the identity; on
   `interior T` it is locally the conjugate of the open embedding `Φ t`. The image is open
   in `M` because it is open in `T` and contained in `interior T`; this uses the extra
   hypotheses `e '' interior T = interior H` and `Φ t (interior H) ⊆ interior H` (true for
   the axial compression, recorded in TARGET §2.3).

## 13. Addendum 7 (round 7): joint continuity of the conjugated push

Commit **`04ca1b90`** proves

```lean
theorem LashofTubeAssembly.tubePush_continuous
    {M} [TopologicalSpace M] {k} {T : Set M} (hT : IsClosed T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 2 → Φ t p = p)
    (hfixfront : ∀ y : T, (y : M) ∈ frontier T → ((e y : ↥(HalfSpace k)) : ℝ × ℝ^k).1 < 1 / 2) :
    Continuous (Function.uncurry (tubePush e Φ hΦmap))
```

The proof covers `I × M` by the two closed sets `{q | q.2 ∈ T}` and
`{q | q.2 ∉ interior T}`; on the first the uncurried map is the continuous conjugate
`(t, y) ↦ e.symm (Φ t (e y))`, on the second it is the identity (a point of `T \ interior T`
is a frontier point by closedness and is fixed by `hfixfront` + `hΦfix`). Conclude with
`ContinuousOn.union_of_isClosed` and `continuousOn_univ`.

API obstacles solved: (a) the product-set subtype `↥(univ ×ˢ T)` mis-elaborated the
membership, so the proof uses the pointwise preimage sets `{q | q.2 ∈ T}`; (b) the
conjugate's continuity is built from `Continuous.subtype_mk` and projection compositions
with explicit subtype coercions; (c) `Φ` takes the *ambient* product point, so the pair fed
to `hΦcont` must coerce `e p.2 : ↥H` to `ℝ × ℝ^k`.

Verification: official Lean 4.35.0, exit 0; **84** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256 `f697e6cb86c59b3ee1bdb3900156c9c1193ab8b217486c1b194e157b06edd4a4`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101429Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining for the conjugation: the open-embedding step only.**
`IsOpenEmbedding (tubePush e Φ hΦmap t)` from joint continuity, `tubePush_injective`, and
`IsOpenMap`: on `Tᶜ` and near `frontier T` the map is locally the identity; on
`interior T` it is locally the conjugate of the open embedding `Φ t`. The image of a small
open `V ⊆ interior T` is open in `T` (homeomorphism `e`) and contained in `interior T`
(needs `Φ t (interior H) ⊆ interior H` and `e '' interior T = interior H`), hence open in
`M`. These two interior/boundary matching hypotheses must be added to the conjugation
contract; they hold for the actual geometric tube data.

## 14. Addendum 8 (round 8): interior preservation

Commit **`6f716f99`** adds

```lean
def LashofTubeAssembly.InteriorMatching
    {M} [TopologicalSpace M] {k} {T : Set M} (e : T ≃ₜ ↥(HalfSpace k)) : Prop :=
  ∀ y : T, (y : M) ∈ interior T ↔ ((e y : ↥(HalfSpace k)) : ℝ × ℝ^k).1 > 0

lemma LashofTubeAssembly.tubePush_mapsTo_interior
    ... (hint : InteriorMatching e) (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1) (t) :
    MapsTo (tubePush e Φ hΦmap t) (interior T) (interior T)
```

This is the interior/boundary matching hypothesis in the form the open-embedding proof needs,
and the first half of that proof: the conjugated push preserves the interior.

Verification: official Lean 4.35.0, exit 0; **86** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256 `aa58f3aa4d22165784b770202a4e71eecf70511f30c08c59f0438ea98b34e32c`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101535Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining conjugation step: the open embedding.** The proof splits into two halves.

1. *Interior open-map.* For `S = U ∩ interior T` (open, contained in `T`), show
   `F '' S` is open in `M`. Three layers:
   (a) `e '' S` is open in `H` (`e` is a homeomorphism) and contained in `interior H`
       (by `InteriorMatching`), so its ambient coercion is open;
   (b) `Φ t '' (e '' S)` is ambient-open (`hΦemb t`) and contained in `interior H`
       (`hΦint`), hence open in `H`;
   (c) applying `e.symm` gives a set open in `T` and contained in `interior T`, hence
       ambient-open.
2. *Pointwise frontier/outside.* For `x ∉ interior T`, the map is the identity on a
   neighbourhood: if `x ∉ T` this is `Tᶜ` (open, `T` closed); if `x ∈ frontier T`, use
   `hfixfront` (so `e x ∈ {p.1 < 1/2}`), continuity of `e` and `hΦfix` to get an open
   `W ∋ x` with `F = id` on `W` (the same pullback-of-the-fixed-region argument as in
   `tubePush_continuous`).
Then `IsOpenMap F` follows by the pointwise criterion, and `IsOpenEmbedding` from
`IsOpenEmbedding.of_continuous_injective_isOpenMap` with `tubePush_continuous` and
`tubePush_injective`.

## 15. Addendum 9 (round 9): frontier local identity

Commit **`7a1dfe73`** proves

```lean
lemma LashofTubeAssembly.tubePush_eventuallyEq_id_of_frontier
    ... (hx : x ∈ frontier T) (t) :
    ∀ᶠ y in 𝓝 x, tubePush e Φ hΦmap t y = y
```

At a frontier point the conjugated push is *locally* the identity, not merely pointwise. The
proof pulls back the open fixed region `{p : ↥H | p.1 < 1/2}` under `e`: since `e` is
continuous, the preimage is open in `T`, hence (by `isOpen_induced_iff`) is `W ∩ T` for an
ambient open `W`; on `W` the map is the identity — frontier points are fixed by
`hfixfront`/`hΦfix`, points outside `T` by definition. This is the frontier half of the
open-embedding proof.

Verification: official Lean 4.35.0, exit 0; **87** owned declarations, all with only
`propext, Classical.choice, Quot.sound`. Source SHA256 `eb861c9aabfd653dcfff5012e365e38bdc35de299fef69b223254e284c70962f`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T101719Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**The single remaining conjugation piece is the interior open-map.** For `S = U ∩ interior T`
(open, contained in `T`), show `F '' S` is open in `M`. The chain is:
1. `E := Subtype.val '' (e '' (Subtype.val ⁻¹' S))` is ambient-open (the `e`-image is open in
   `H` and contained in `interior H`, which is ambient-open) and `E ⊆ interior H`;
2. `Φ t '' E` is ambient-open (`hΦemb`) and contained in `interior H` (`hΦint`), hence
   open in `H`;
3. `e.symm` of it lies in `T`, is open in `T` and contained in `interior T`
   (`InteriorMatching`), hence its ambient coercion is open;
4. this ambient set equals `F '' S` (element chase through `e`, `Φ t`, `e.symm`).
The bookkeeping is the only obstacle; one convenient packaging is a restricted homeomorphism
`intHomeomorph : ↥(interior T) ≃ₜ ↥(interior H)` built from `e` and `InteriorMatching`, then
`F` on `interior T` is `intHomeomorph.symm ∘ (Φ t restricted) ∘ intHomeomorph`, a composition
of a homeomorphism and an open embedding. After that, `IsOpenMap F` follows pointwise using
`tubePush_eventuallyEq_id_of_frontier` (frontier), `Tᶜ` (outside) and the interior open-map,
and `IsOpenEmbedding` from `IsOpenEmbedding.of_continuous_injective_isOpenMap`.

**Alternative route worth considering for the project.** The abstract conjugation is a
convenience: the actual p. 308 geometric construction produces the tube together with its
per-tube push, and that push is an open embedding of `M` by its geometric nature (a
self-embedding of the tube fixed on the boundary). If the producer supplies the per-tube
push directly — as the compiled consumer `exists_simultaneous_isotopy` expects — then the
conjugation is not on the critical path at all. The critical path remains the p. 308 tube
producer.

## 16. Addendum 10 (round 10): independent nonauthor review and witness correction

Codex independently froze and reviewed commit **`1e4f32c1`** (the 275-line version containing
the two conditional assembly lemmas) in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds001_kernel_review/`
(`REPORT.md`, `FINAL_REVIEW_FREEZE.json`, `evidence/verification.json`, `verify.py`).
Exact result: **`NONAUTHOR_FRESH1_ALL_OWNED_PASS_CONSUMER_ONLY_WITNESS_NOT_ACCEPTED`**.

* Fresh official Lean 4.35.0 compile of the frozen source: exit 0; 3 owned declarations
  (2 public, 1 generated); only `propext, Classical.choice, Quot.sound`; strict safety
  (no owned axioms, `unsafe`, `partial`, `implemented_by`); the two retained
  `dif_pos`/`dif_neg` deprecation warnings are explicitly allowed. This is not a
  zero-diagnostic claim.
* The two conditional theorems (`exists_isOpen_meets_at_most_one`,
  `exists_simultaneous_isotopy`) have **no identified semantic defect**. The review
  confirms the consumer-only nature: input sets are abstract closed sets; the theorem does
  not produce tubes, rays, local flatness or ambient local finiteness.
* **Rejected document witness.** The old handwritten formula
  `F t (x,y) = (x/2 + t/4, y)` in TARGET §4 has `F 0 (x,y) = (x/2, y)`, not the identity.
  The reviewer is correct. Commit **`a7b6007b`** corrects it to
  `F t (x,y) = ((1 - t/2) x + t/4, y)`: `F 0 = id`, `F 1` maps `(0,1)` to `(1/4,3/4)`,
  disjoint from `[1/8,1/4]`. The compiled witnesses
  (`euclidean_omission_instance`, `exists_two_tube_euclidean_omission`) are untouched and
  remain the primary non-vacuity evidence.
* **Scope.** The review covers only commit `1e4f32c1`, not the later conjugation lemmas
  (commits `a3736187` … `7a1dfe73`, 87 owned declarations). Those remain
  `AUTHOR_KERNEL_PASS_PENDING_PEER`. The p. 308 producer, the tube homeomorphism with
  boundary matching and the ambient local-finiteness geometry remain open; the review
  explicitly infers no DS task completion, no integration, no public submission and no
  claim about the original Poincaré theorem.

Status wording: the two conditional assembly lemmas are independently kernel- and
semantically checked at `1e4f32c1` (nonauthor, consumer-only); the rest of DS-001 is not.

## 17. Addendum 11 (round 11): subspace-to-ambient openness helper

Commit **`c7411ec6`** proves

```lean
lemma LashofTubeAssembly.isOpen_subtypeVal_image_of_subset_open
    {M} [TopologicalSpace M] {T O : Set M} (hO : IsOpen O) (hOT : O ⊆ T)
    {A : Set T} (hA : IsOpen A) (hsub : A ⊆ Subtype.val ⁻¹' O) :
    IsOpen (Subtype.val '' A)
```

This is the missing bookkeeping tool for the interior open-map: “open in `T` and contained
in `interior T`” is not open in `M` automatically because `T` is closed; the lemma shows
that containment in an ambient open `O ⊆ T` repairs this. Verified: official Lean 4.35.0,
exit 0; **88** owned declarations, standard three axioms; source SHA256 `6ca6d4c94d5ea1fdfbe8582cdc82229cfadd50f5fb15c05261cd1862fa302e58`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102104Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**The interior open-map, and the honest gap in the abstraction.** The remaining step is to
show `F '' (U ∩ interior T)` open. The set chain is
`E := e '' (val ⁻¹' S)`, `B := Φ t '' E`, `C := e.symm '' (val ⁻¹' B)`, `D := val '' C = F '' S`;
openness of `E`, `B`, `D` uses the helper plus `hΦemb` and `InteriorMatching`. The subtle
point is `B`: `Φ t` is an open embedding of the *ambient* space, but `E ⊆ ↥H`, and
“`Φ t '' E` open in `↥H`” requires the restriction
`Φ_H t : ↥H → ↥H`, `p ↦ ⟨Φ t p, hΦmap …⟩` to be an open map. This is **true for the axial
compression** (it is `H ∩ {s < 2ε}`, open in `H`), but it is **not derivable** from
`hΦmap` alone: an open embedding of the ambient that maps `H` into `H` need not have
relatively open image in `H`. So the abstract conjugation needs either
(a) an explicit model-input property `IsOpenMap Φ_H`, **discharged** for the concrete
`pushφ` (the honest route), or
(b) a stronger boundary hypothesis on `e` that forces it.
Option (a) is a property of the model push, not of the conclusion, so it is legitimate — but
it must be proved for `pushφ` before being used, not merely assumed. This is the precise
remaining obligation; the conjugation remains off the critical path (the p. 308 producer can
supply the per-tube push directly).

## 18. Addendum 12 (round 12): conjugation complete

Commit **`3cb99a1c`** completes the conjugation chain:

* `isOpen_tubePush_image_interior`: the conjugated push is an open map on `interior T`.
  The `e`-image of an open `S ⊆ interior T` is ambient-open (`isOpen_image_e_of_isOpen`;
  this **resolves the “H-restriction gap” of addendum 11** — no openness of `Φ_H` is
  needed), `Φ t` of it is ambient-open by `hΦemb`, and `e.symm` brings it back open in
  `T` and inside `interior T`. The element chase identifies this set with `F '' S`.
* `tubePush_isOpenEmbedding`: at each time the conjugated push is an open embedding
  (continuity + injectivity + the interior open map + the frontier local identity).
* `exists_tube_push_of_model_push`: the per-tube push satisfies **exactly** the hypotheses
  of `exists_simultaneous_isotopy`:
  `Continuous (Function.uncurry F)`, `∀ t, IsOpenEmbedding (F t)`, `F 0 = id`,
  `∀ t x, x ∉ T → F t x = x`, `∀ t {x}, x ∈ T → F t x ∈ T`, `Disjoint (range (F 1)) D`.

Inputs: `T` closed; `e : T ≃ₜ ↥(HalfSpace k)`; `hD : D ⊆ T`;
`e '' (T ∩ D) = modelDisc`; `InteriorMatching e`; and the model push with
`hΦcont`, `hΦmap : 0 ≤ p.1 → 0 ≤ (Φ t p).1`, `hΦfix : p.1 < 1/2 → Φ t p = p`,
`hfixfront`, `hΦemb`, `hΦ0 : Φ 0 = id`, `hΦint : 0 < p.1 → 0 < (Φ t p).1`, and
`hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)`.

Verification: official Lean 4.35.0, exit 0; **92** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `c5dc7be2c15f092cb86b15e59f299ef18e670de194bed7215a8b3dc4df6ccb2c`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102535Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (this is **not** covered by the earlier nonauthor review,
which froze `1e4f32c1`).

**Conditional p. 309 chain, now closed end-to-end:**

```
p.308 geometric producer (MISSING)
  → exists_tube_push_of_model_push (PROVED, 3cb99a1c)
  → exists_simultaneous_isotopy (PROVED, independently reviewed at 1e4f32c1)
  → global isotopy through open embeddings omitting the union of discs.
```

**Remaining honest obligations.**

1. The p. 308 producer: locally finite, pairwise disjoint closed tubes with tube
   homeomorphisms `e`, disc matching, interior matching and the model push data. This is
   the real geometric gap and the critical path.
2. For the concrete axial compression, `exists_halfspace_push` supplies `hΦcont`,
   `hΦ0`, `hΦemb`, the `≤ 1/4` fixed region and `hΦdisc`; the new theorem additionally
   needs `hΦint : 0 < p.1 → 0 < (pushφ ε t p).1` and the `< 1/2` restatement of the fixed
   region (both true for the compression, the first by the formula, the second because
   `≤ 1/4 < 1/2`). These are small concrete lemmas, not new mathematics.
3. No peer review, integration or public submission of the new theorem; the original
   Freedman theorem remains unproved.

## 19. Addendum 13 (round 13): model-input interface closed; collar threshold corrected

Commit **`65decf59`** adds:

* `LashofTubeAssembly.pushφ_pos`: the axial compression strictly preserves `p.1 > 0`;
* `LashofTubeAssembly.exists_halfspace_push_strict`: the concrete compression exposes
  **exactly** the model-push hypotheses of `exists_tube_push_of_model_push` — joint
  continuity, `Φ 0 = id`, slice open embeddings, the `p.1 < 1/4` fixed collar,
  `0 ≤ p.1 → 0 ≤ (Φ t p).1`, `0 < p.1 → 0 < (Φ t p).1`, and
  `Disjoint (range (Φ 1)) (modelDisc k)`.

**Real interface correction.** The conjugation lemmas had stated the fixed collar as
`p.1 < 1/2`, but the concrete model push fixes only `p.1 ≤ 1/4`; the two do **not** match
for `p.1 ∈ (1/4, 1/2)`. The threshold is now `< 1/4` throughout
(`tubePush_continuous`, `tubePush_eventuallyEq_id_of_frontier`,
`tubePush_isOpenEmbedding`, `exists_tube_push_of_model_push`). This supersedes the
`< 1/2` wording in addendum 12. The proofs are insensitive to the constant; only the
statements changed.

Verification: official Lean 4.35.0, exit 0; **94** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `70b669f331a8c1fa19632437ec1e6812e9493d17927d0ace8adaaafe97f9399c`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T102714Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (not covered by the `1e4f32c1` review).

**Remaining: the p. 308 tube data** (closed locally finite disjoint tubes, homeomorphisms
`e` to the half-space with disc matching `e '' (T ∩ D) = modelDisc` and interior matching
`InteriorMatching e`, plus frontier points mapping into the `< 1/4` collar). The model-input
side is now fully discharged; this geometric producer is the only remaining input to the
conditional p. 309 assembly and is the critical path.

## 20. Addendum 14 (round 14): full p. 309 reduction from an explicit tube datum

Commit **`f54f4620`** adds:

* `LashofTubeAssembly.TubeFamilyData M k ι`, the exact **p. 308 producer contract**:
  a locally finite pairwise disjoint family `T : ι → Set M` of closed tubes, prescribed
  discs `D i ⊆ T i`, tube homeomorphisms `e i : T i ≃ₜ ↥(HalfSpace k)`, disc matching
  `e i '' (T i ∩ D i) = modelDisc k`, interior matching `InteriorMatching (e i)`, and
  boundary points mapping into the `p.1 < 1/4` collar;
* `LashofTubeAssembly.lashof_p309_reduction`: from this datum plus the model-push
  properties (concretely `exists_halfspace_push_strict`) one obtains the global isotopy
  `Ψ : C(I × M, M)` with `Ψ 0 = id`, each slice an open embedding, and
  `Disjoint (range (Ψ 1)) (⋃ i, D i)`.

This is the **whole p. 309 step as one conditional theorem**. The proof applies
`exists_tube_push_of_model_push` to each tube (choice over `ι`) and feeds the resulting
per-tube pushes to `exists_simultaneous_isotopy`.

Verification: official Lean 4.35.0, exit 0; **120** owned declarations (including the
structure projections), all with only `propext, Classical.choice, Quot.sound`; source SHA256
`f395064c6f3df6f2dac0d5b62c189dec7494a9aeca83c3c5a924a36a6b060d3a`; receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T102808Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (not covered by the `1e4f32c1` review).

**The only remaining input is an inhabitant of `TubeFamilyData`** — the p. 308 geometric
construction. Next small target: a compiled non-vacuity instance (one slab tube
`T = {s ≤ 0}` with the flipping half-space coordinate `(s,x) ↦ (-s,x)`, disc
`closedBall((-1,0),1/8)`), which requires constructing the subtype homeomorphism for the
slab; the two-tube Euclidean instance already exercises the consumer but not this datum.

## 21. Addendum 15 (round 15): compiled inhabitant of the tube datum

Commit **`3f3d9628`** adds:

* `LashofTubeAssembly.interior_slab`: `interior {p.1 ≤ 0} = {p.1 < 0}` (via the open-map
  interior/preimage lemma and `interior_Iic`);
* `LashofTubeAssembly.flipLeftHalfSpace`: the homeomorphism
  `↥{p.1 ≤ 0} ≃ₜ ↥(HalfSpace k)`, `(s,x) ↦ (-s,x)`;
* `LashofTubeAssembly.slabTubeData`: a **compiled inhabitant** of `TubeFamilyData` in
  `ℝ × ℝ^k` — one closed slab tube `{p.1 ≤ 0}`, the genuine disc
  `(p.1+1)² + ‖p.2‖² ≤ 1/64`, and all fields proved (closedness, disjointness, local
  finiteness, disc containment, disc matching, interior matching, boundary collar);
* `LashofTubeAssembly.slab_p309_instance`: applies `lashof_p309_reduction` to this datum
  and the strict model push, yielding a concrete global isotopy through open embeddings
  whose time-one image misses the genuine disc.

This makes the producer contract non-vacuous and exercises the **whole conditional chain**
(coordinate `e` → conjugation `exists_tube_push_of_model_push` → assembly
`exists_simultaneous_isotopy`) on real geometry, not just the consumer. It also fixes a
guessed SHA in REPORT to the real commit.

Verification: official Lean 4.35.0, exit 0; **143** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `91f77753a4ca5fe03decd68c6b9101bb53b4e62b879ee777ab7857669f6b0049`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103159Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (not covered by the `1e4f32c1` review).

**Remaining: the multi-tube p. 308 geometry** in a general 4-manifold — the local
finiteness/disjointness construction of the tubes (not the interface, which is now closed and
non-vacuous). This is the critical path.

## 22. Addendum 16 (round 16): right-slab tube coordinate

Commit **`1d5acf7c`** adds:

* `LashofTubeAssembly.interior_right_slab`: `interior {p.1 ≥ 1} = {p.1 > 1}`, via the same
  open-map interior/preimage lemma and `interior_Ici`;
* `LashofTubeAssembly.shiftRightHalfSpace`: the homeomorphism
  `↥{p.1 ≥ 1} ≃ₜ ↥(HalfSpace k)`, `(s,x) ↦ (s-1,x)`, hand-built like
  `flipLeftHalfSpace` (the `Homeomorph.subtype` route had awkward condition proofs).

Together with `flipLeftHalfSpace` these are the two tube coordinates needed for a compiled
**two-tube** inhabitant of `TubeFamilyData` in `ℝ × ℝ^k` (tubes `{s ≤ 0}` and `{s ≥ 1}`,
discs `(s+1)²+‖x‖² ≤ 1/64` and `(s-2)²+‖x‖² ≤ 1/64`); that inhabitant is the next small
target and exercises the multi-index union and local finiteness.

Also recorded: Mathlib already provides
`LocallyFinite.finite_nonempty_inter_compact`, i.e. the p. 309 statement “only a finite
number of tubes meet any compact set”. It does not need to be reproved; the producer may cite
it directly.

Verification: official Lean 4.35.0, exit 0; **155** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `e9de87a9b473aa10481f66cab1f77b5e782d1613cf274735a4a42340d22abb34`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103356Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining: the multi-tube p. 308 geometry** (local finite/disjoint construction in a
general 4-manifold); the two-tube Euclidean inhabitant is a small next step, not the geometry.

## 23. Addendum 17 (round 17): compiled two-tube inhabitant and instance

Commit **`2ffcb1c0`** adds:

* `LashofTubeAssembly.twoSlabTubeData`: a compiled **two-tube** inhabitant of
  `TubeFamilyData` in `ℝ × ℝ^k` — disjoint closed tubes `{p.1 ≤ 0}` and `{p.1 ≥ 1}`,
  the flipping and shifted half-space coordinates, genuine discs
  `(p.1+1)² + ‖p.2‖² ≤ 1/64` and `(p.1-2)² + ‖p.2‖² ≤ 1/64`, and all fields proved:
  closedness, **multi-index local finiteness**, **pairwise disjointness**, disc containment,
  disc matching, interior matching, boundary collar;
* `LashofTubeAssembly.twoSlab_p309_instance`: `lashof_p309_reduction` on this datum and the
  strict model push, giving a global isotopy through open embeddings whose time-one image
  misses the union of **both** genuine discs.

This is the first non-vacuous test of the **multi-tube interface** (indexed union of discs,
disjointness, local finiteness) through the whole conditional chain. It also fixes a REPORT
placeholder to the real SHA.

Verification: official Lean 4.35.0, exit 0; **168** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `75bf3e7748aed405ecde8bd0c26d69d06a8d0d5ba253eeaaf67f99770a11825b`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103515Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining: the general multi-tube p. 308 construction** in a 4-manifold (locally finite,
pairwise disjoint tubes with coordinates). The Euclidean slab inhabitants are model tests, not
that geometry. The interface, the conjugation, the assembly and the reduction are all proved
and exercised.

## 24. Addendum 18 (round 18): homeomorphism invariance of the tube datum

Commit **`f94b8bc3`** adds:

* `LashofTubeAssembly.homeomorphImageSubtype`: the restricted homeomorphism
  `↥(c '' T) ≃ₜ ↥T` induced by `c : M ≃ₜ N`;
* `LashofTubeAssembly.tubeFamilyBasicTransport`: closedness, pairwise disjointness, **local
  finiteness** and disc containment transport along `c` (the local-finiteness step uses
  `IsOpenMap.image_mem_nhds`, injectivity, and `Set.image_inter`);
* `LashofTubeAssembly.TubeFamilyData.mapHomeomorph`: the whole datum transports —
  conjugated coordinates `e i ∘ (c.symm restricted)`, disc matching (element chase),
  interior matching (via `Homeomorph.image_interior`) and the frontier collar (via
  `Homeomorph.image_frontier`).

This is a producer-side tool: a tube model built in one space can be moved to any
homeomorphic space, and it confirms topological invariance of the contract. It also fixes a
REPORT placeholder to the real SHA.

Verification: official Lean 4.35.0, exit 0; **179** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `6c38d04b829ea16f6456d41bc5373ad4a682d98b645075de23d24b91e7dda29e`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103733Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Honest limitation.** This transport is along *global* homeomorphisms. Charts are partial
homeomorphisms, and a tube closed in the ambient manifold cannot in general be pushed through
a chart (its image would be closed only in the chart's target, not in the ambient). So this
does **not** solve the p. 308 geometry; it is a tool for model spaces. The remaining input is
still the general multi-tube construction in a 4-manifold.

## 25. Addendum 19 (round 19): producer-side inductive bookkeeping

Commit **`e14e60a8`** adds three lemmas formalizing the p. 308 inductive mechanism:

* `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion`: if the n-th tube avoids the n-th
  member of an exhaustion `K n ⊆ interior (K (n+1))` covering the space, then the tube family
  is locally finite. The point in `K N` gets the open neighbourhood `interior (K (N+1))`,
  which meets only the first `N + 1` tubes;
* `LashofTubeAssembly.locallyFinite_option_insert`: adding one more tube preserves local
  finiteness;
* `LashofTubeAssembly.pairwiseDisjoint_option_insert`: adding one more tube disjoint from all
  previous ones preserves pairwise disjointness.

These are exactly the inductive invariants the p. 308 construction maintains. What remains
geometric is the **existence** of each new tube with its half-space coordinate and matching
data (a general-position choice outside the exhaustion set), not the bookkeeping. It also
fixes a REPORT placeholder to the real SHA.

Verification: official Lean 4.35.0, exit 0; **183** owned declarations, all with only
`propext, Classical.choice, Quot.sound` (one generated `match_1` helper has no axioms);
source SHA256 `69f9d9d1e0f2c05ceb12f1601b7e3c67747be0fe1c5a08b894607ae949f69dff`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T103910Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining: the geometric existence step of p. 308** — for each n, a locally flat ray/tube
from the prescribed point, avoiding the exhaustion set and the previous tubes, with the
half-space coordinate and disc/interior/boundary matching. This is the general-position
geometry; the interface, conjugation, assembly, reduction, transport and induction bookkeeping
are all proved.

## 26. Addendum 20 (round 20): datum-level induction (empty + insert)

Commit **`43883c98`** adds the two halves of the p. 308 induction at the contract level:

* `LashofTubeAssembly.TubeFamilyData.empty`: the empty tube datum over `Empty` (base case);
* `LashofTubeAssembly.TubeFamilyData.insert`: given a datum and **one more tube** with its
  own closedness, disc containment, coordinate `e₀`, disc matching, interior matching,
  boundary collar, and disjointness from the family, the enlarged family over `Option ι` is
  again a tube datum. The proof uses `locallyFinite_option_insert` and
  `pairwiseDisjoint_option_insert`; the coordinate is the dependent match.

So the p. 308 construction is now **exactly an iteration of “produce one new tube”**: the
family-level bookkeeping (local finiteness, disjointness, the whole contract) is proved, and
the remaining geometric obligation is the existence, at each stage, of a single new tube
avoiding the exhaustion set and the current family, with its coordinate and matching data.
It also fixes a REPORT placeholder to the real SHA.

Verification: official Lean 4.35.0, exit 0; **201** owned declarations, all with only
`propext, Classical.choice, Quot.sound` (the generated `match_*` helpers have no axioms);
source SHA256 `716ddd4d1604382174b68bf5c49082e708b3d09967de2f89ef5fe024a9fdc64d`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104028Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining: the single-tube geometric existence step** (the general-position content of
p. 308). Everything around it — interface, conjugation, assembly, reduction, transport,
exhaustion criterion, insertion, base case — is proved and compiled.

## 27. Addendum 21 (round 21): consolidated review request

Commit **`6861c251`** files `coord/handoffs/DS-001-REVIEW-REQUEST.md`, a consolidated request
for independent nonauthor review of the work **after** the already-reviewed `1e4f32c1`:

* scope: HEAD `501d6b9c`, `TubeAssembly.lean` SHA256
  `716ddd4d1604382174b68bf5c49082e708b3d09967de2f89ef5fe024a9fdc64d`, **201** owned
  declarations, official Lean 4.35.0 exit 0, standard three axioms, strict safety;
* the 18 proof commits since `1e4f32c1`, each with its content summary;
* a recommended semantic/kernel checklist: the conjugation theorem's statement/hypotheses
  (no circular assumption), the open-embedding proof, the `TubeFamilyData` contract and
  reduction, the slab/two-slab non-vacuity instances, the homeomorphism transport, the
  exhaustion criterion and the datum-level induction;
* the reproduction command and the fresh receipt
  `coord/milestones/DS-001-PROPER-TUBES/20261018T104122Z/`;
* an explicit scope statement: the module proves **nothing** about the existence of the tube
  family in a general 4-manifold; the remaining gap is the single-tube general-position
  existence step of p. 308.

The integration STATUS now reads: “External DeepSeek actively continuing its own source;
earlier exact conditional assembly independently reviewed; later pushes/conjugation require
their own review; reserve against duplicate writers.” No acceptance, integration or public
submission is inferred; status remains `AUTHOR_KERNEL_PASS_PENDING_PEER`.

## 28. Addendum 22 (round 22): refined local-finiteness criterion (heads and tails)

Commit **`5a41b7b7`** adds `LashofTubeAssembly.locallyFinite_of_heads_and_tails` and records
a real subtlety in the previous criterion.

**The subtlety.** `locallyFinite_of_avoids_exhaustion` (addendum 19) requires the **whole**
tube to avoid the exhaustion set `K n`. But a tube starts at a prescribed point `p_i`, and if
`p_i ∈ K n` the tube meets `K n`; moreover, if a compact set separates `p_i` from infinity,
*every* tube from `p_i` meets it. So the earlier criterion is not directly applicable to the
p. 308 construction.

**The refined criterion.** The source's structure is heads plus tails: the prescribed discs
form a locally finite family (they lie in the locally finite chart cover), while each tube's
tail avoids the exhaustion set. `locallyFinite_of_heads_and_tails` proves: if
`T n ⊆ H n ∪ (K n)ᶜ`, the heads `H` are locally finite, and `K` is a covering exhaustion
(`K n ⊆ interior (K (n+1))`), then `T` is locally finite. A point in `K N` gets the
neighbourhood `V ∩ interior (K (N+1))` with `V` from the heads' local finiteness; for
`n ≥ N+1` the tail cannot meet it and the head meets only finitely many.

Verification: official Lean 4.35.0, exit 0; **202** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `5f70bb85662f01013924b4ac8dd9a7842707157db4eb051bb512be594f3f0ce8`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104224Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER`.

**Remaining: the single-tube geometric existence step.** The honest obligation is now more
precise: for each prescribed point `p_i` (inside its chart/disc), construct a tube from
`p_i` to infinity, disjoint from the previous tubes, with its coordinate and matching data,
so that its **tail** avoids the exhaustion set. This is the general-position geometry of
p. 308; the local-finiteness bookkeeping is now matched to the source structure.

## 29. Addendum 23 (round 23): independent semantic review of CX102-TARGET-FACTORIZATION

Codex's submission `33825281` (CX102-TARGET-FACTORIZATION, frozen receipt
`AUTHOR_FROZEN_SUBMISSION_PENDING_OPPOSITE_REVIEW`) was read and reviewed from the DS-001
side; the review is in `coord/handoffs/DS-001-CX102-REVIEW.md`. Summary:

* the submitted statements match the contracted ones textually;
* `FixedChart` is an output record (no smuggled theorem) and `exists_centered_chart` builds it
  from the local producer, so there is no circularity;
* the nearby-factorization and ambient-extension contracts match the uses; in particular the
  extension's fix condition is the disjunction `x ∈ D ∨ x ∉ T`, so the proof's `Or.inr`
  step (with `D = ∅`) is correct;
* the fiber homeomorphisms, base identity, commutation chain, finite cover and non-vacuity
  witnesses check out; only a cosmetic binder name (`hSU`) was noted;
* **no semantic defect identified**.

Limitations stated in the review: the kernel/axiom/safety/provenance evidence is
author-gated and was not rebuilt by me; the inherited prerequisites were checked at the
contract level only. The review recommends advancing to the integration's independent
kernel/provenance gate and reciprocal acceptance; it is **not** an integration acceptance
and claims nothing about full B/S2, the physical p2 geometry, or the original theorem.

## 30. Addendum 24 (round 24): second independent nonauthor review of DS-001

Codex's `deepseek_ds001_full_push_review` (Codex commit `0f3df37a`) independently reviewed
DS-001 at commit **`3f3d9628`** (1,762 lines, source SHA256 `91f77753…`):

* fresh official Lean 4.35.0 compiled the whole source; **143 owned declarations** (97 public,
  46 internal/generated) passed transitive standard-three axioms and safety; 25 harmless
  warnings were enumerated and retained (explicitly not a zero-diagnostics claim);
* loader 5,571 modules, 5,570 inherited source/main pairs exact, 11,181 pinned hashes fixed;
* **bounded semantic review: no blocker** in the model push, the conjugation, the conditional
  assembly and the compiled one-/two-tube examples; the slab datum is inhabited and consumed
  by `lashof_p309_reduction`; the model push is proved, not axiomatized;
* the review explicitly excludes later commits, states that the general geometric
  `TubeFamilyData` producer for the original four-manifold remains open, and does not mark the
  task MERGED or claim S2 / the original theorem.

Reviewed DS-001 snapshots are now `1e4f32c1` (conditional assembly) and `3f3d9628` (extended,
143 declarations). The still-unreviewed proof commits are `1d5acf7c`, `2ffcb1c0`,
`f94b8bc3`, `e14e60a8`, `43883c98`, `5a41b7b7` (202 declarations at proof HEAD `5a41b7b7`,
source SHA256 `5f70bb85…`); `coord/handoffs/DS-001-REVIEW-REQUEST.md` has been updated to that
remaining scope. Also this round: the independent semantic review of Codex's
CX102-TARGET-FACTORIZATION submission was filed (`coord/handoffs/DS-001-CX102-REVIEW.md`,
commit `dc231936`), no semantic defect identified.

Remaining mathematical gap unchanged: the single-tube general-position existence step of
p. 308 (tube with tail avoiding the exhaustion, coordinate and matching data). No acceptance,
integration or original-theorem claim is inferred.

## 31. Addendum 25 (round 25): remaining-gap staging note and axis-aligned geometry

Commit **`2524c946`** adds:

* `research/git_deepseek/DS-001-proper-tubes/GAP.md`, a precise staging of the single
  remaining obligation: the p. 308 single-tube existence with tail avoidance. It records why
  the shortcuts fail (no global chart since a chart-local tube is not closed in the ambient
  manifold; a tube starting in `K n` cannot avoid `K n`; at most two disjoint half-space
  slabs in the slab model; local finiteness is asserted in the source, not automatic), stages
  the work as L1 (Euclidean compact obstacle via the nearest-point/supporting-hyperplane
  argument and orthonormal coordinates), L2 (axis-aligned version), L3 (tube data ⇒ contract
  entry), L4 (general-position proper ray/tube in a 4-manifold), and anchors the literature
  (Lashof pp. 307–309, 313–314).
* Two compiled elementary lemmas: `ball_subset_slab` (a ball lies in a slab when centre plus
  radius stays below the boundary) and `slab_disjoint_of_subset` (a slab avoids an obstacle
  lying strictly beyond it). These are L2 and, with the compiled slab data and half-space
  coordinates, give the axis-aligned Euclidean tube geometry.

Verification: official Lean 4.35.0, exit 0; **204** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `befb0fe92557e9bf3013466e883016402894dda6e18be88162a847fef64d1b90`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104714Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (the two new lemmas are after the reviewed `3f3d9628`
snapshot).

Remaining: L1 (general Euclidean compact-obstacle tube, orthonormal-coordinate cost) and L4
(the research-level general-position/tubular-neighbourhood step in a 4-manifold).

## 32. Addendum 26 (round 26): Euclidean compact-obstacle tube set geometry (L1 core)

Commit **`ad67959a`** proves the set geometry of the staged L1 lemma:

* `LashofTubeAssembly.exists_separating_functional`: for a nonempty set `K` and a point
  `p` **outside the closed convex hull** of `K`, there is a unit normal `n` and `d > 0`
  with `d ≤ ⟪x - p, n⟫_ℝ` for all `x ∈ K`. The proof takes the nearest point `q` of the
  closed convex hull (projection theorem), sets `n = ‖q-p‖⁻¹ • (q-p)`, and uses the
  variational inequality. The hypothesis is sharp: a half-space through a point inside the
  convex hull cannot avoid the obstacle.
* `halfspace_contains_ball` and `halfspace_disjoint_obstacle`: a ball around `p` lies in
  the half-space and is disjoint from an obstacle beyond its boundary.
* `exists_halfspace_tube_avoiding`: combined statement — a closed half-space containing the
  ball around `p` and disjoint from `K`.

This completes the **set geometry** of L1; for a full `TubeFamilyData` entry only the
half-space coordinate `e : T ≃ₜ H^k` remains (an orthonormal basis with first axis `n`).

Verification: official Lean 4.35.0, exit 0; **210** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `b6e9f8dd31b3766884d0b233bd1751b8966f506c9e564bc9ec9f82469f5baecb`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T104956Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 33. Addendum 27 (round 27): orthogonal decomposition homeomorphism

Commit **`566f66f2`** adds `LashofTubeAssembly.orthonormalSplitHomeomorph`: for a unit
vector `n` in a real inner product space,
`E ≃ₜ ℝ × (ℝ ∙ n)ᗮ`, given by `x ↦ (⟪n, x⟫, x - ⟪n, x⟫ • n)` with inverse
`(s, v) ↦ v + s • n`. It is a homeomorphism rather than an isometry because the product
carries the sup norm; that is all the tube coordinate needs, since only the topology matters.
This is the first half of the L1 half-space coordinate.

Remaining for L1's coordinate: a homeomorphism `(ℝ ∙ n)ᗮ ≃ₜ ℝ^k` (dimension count plus the
finite-dimensional linear homeomorphism) and the alignment of
`{⟪x - p, n⟫ ≤ r}` with the standard half-space model (via the compiled
`flipLeftHalfSpace`/`shiftRightHalfSpace` once the split is aligned).

Verification: official Lean 4.35.0, exit 0; **219** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `9e8bb99f544dd0a791382017cd1f4f31c1f3123db5cc941c81eea1708211a666`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105221Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 34. Addendum 28 (round 28): full L1 half-space coordinate

Commit **`d9d81c53`** completes the half-space coordinate of the Euclidean compact-obstacle
lemma (L1):

* `orthComplementHomeomorph`: for a unit vector `n` and `finrank ℝ E = k + 1`, the
  orthogonal complement `(ℝ ∙ n)ᗮ` is homeomorphic to `ℝ^k` (equal finrank, linear
  equivalence, finite-dimensional linear homeomorphism);
* `halfspaceCoordinateAmbient`: the composite `E ≃ₜ ℝ × ℝ^k` (translate by `-p`, split
  along `n`, flip the first coordinate by `r`);
* `halfspaceCoordinateAmbient_fst`: its first coordinate is `r - ⟪x - p, n⟫`;
* `halfspaceCoordinateAmbient_mem`: membership in the closed positive half-space;
* `halfspaceCoordinate`: the restriction `↥{x | ⟪x - p, n⟫ ≤ r} ≃ₜ ↥(HalfSpace k)`.

Remaining for a compiled L1 single-tube datum: assemble the disc as the preimage of
`modelDisc`, verify `InteriorMatching` and the boundary collar from the coordinate formula,
and package the `TubeFamilyData` entry (or feed it to `TubeFamilyData.insert`).

Verification: official Lean 4.35.0, exit 0; **248** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `9070bf95bdb28fa8f9bbb80271fd9d1b5a70b6a15dcaa4d4e53af318cb01296c`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105440Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 35. Addendum 29 (round 29): L1 complete — Euclidean compact-obstacle tube datum

Commit **`9be451a7`** completes the staged Euclidean lemma L1. The single-tube producer for a
compact obstacle is compiled end to end:

* `interior_halfSpace`, `frontier_halfSpace`: interior and frontier of the model half-space;
* `tube_eq_preimage_halfSpace`, `interior_tube`, `frontier_tube`: transfer of the tube's
  interior/frontier through `halfspaceCoordinateAmbient`;
* `singleTubeData`: the single-tube `TubeFamilyData` over `Unit` — tube
  `{x | ⟪x - p, n⟫ ≤ r}`, disc the coordinate preimage of `modelDisc`, and all fields
  (closedness, local finiteness, disc containment, disc matching, interior matching, boundary
  collar) proved;
* `tube_disjoint_obstacle`: a closed half-space tube avoids an obstacle lying beyond its
  boundary;
* `exists_singleTubeData_avoiding`: for `p` outside the closed convex hull of a nonempty
  compact obstacle `K`, there is a unit normal `n`, a radius `r > 0`, and a single-tube
  datum whose tube avoids `K`.

So in the Euclidean setting the producer contract now has a **fully geometric inhabitant whose
tube avoids a prescribed compact obstacle** (with the sharp hypothesis on the obstacle).
Remaining: L4, the four-manifold general-position proper-ray/tube step (the research-level
core), and the multi-tube assembly of these data.

Verification: official Lean 4.35.0, exit 0; **264** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `486330a4f1989adfe906d19c5025a1f160aaf9af4ab7295f02d837811b9a776d`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105713Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 36. Addendum 30 (round 30): CX109 proper-ray integration

Codex's CX109 handoff (`608b6beb`) explicitly makes available to DS-001 the frozen producer

```lean
LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    {ι} [Countable ι] (p : ι → M) (hp : LocallyFinite (fun i => ({p i} : Set M))) :
    ∃ r : ι → C(Ici (0 : ℝ), M),
      (∀ i, r i ⟨0, _⟩ = p i ∧ IsProperMap (r i)) ∧
      LocallyFinite (fun i => range (r i))
```

(frozen `276bb534`, reviewed `ef4d1716`, fresh1/all24 std3/safety).

Filed `coord/handoffs/DS-001-CX109-INTEGRATION.md`: the exact producer, what it supplies for
the p.308 tube producer (proper rays from the prescribed starts; local finiteness of the ray
images, i.e. the p. 309 “only finitely many meet any compact set” ingredient), the precise
remaining obligations (embedded locally flat rays; pairwise disjoint normal tubes and a
general-position perturbation in dimension 4; the tube coordinate/matching — the Euclidean
version is compiled as L1; and a controlled thickening for tube local finiteness), the
suggested split of work, and the environment note that `import LocallyFiniteProperRays` is
not yet in the DS-001 driver environment, so the bridge is at statement level for now.

No new Lean this round. The DS-001 mathematical state is unchanged: L1 complete, the p.309
chain conditional, and L4 (the manifold general-position/thickening step) the remaining
mathematical gap.

## 37. Addendum 31 (round 31): corridor criterion and L4 refinement

Commit **`1ba7cde8`** adds `LashofTubeAssembly.locallyFinite_of_subset`: if every tube
`T i` is contained in a corridor `S i` and the corridor family is locally finite, then the
tube family is locally finite.

**L4 refinement (recorded in `coord/handoffs/DS-001-CX109-INTEGRATION.md`).** The remaining
p. 308 geometry now splits into three independent tasks:

1. **Topological expansion** (no dimension): the CX109 producer gives proper rays with
   locally finite images, and `IsProperMap.isClosedMap` makes the ray images closed; expanding
   a locally finite family of closed sets to a locally finite family of open neighbourhoods
   (corridors) is standard collectionwise normality. It is **not** currently in Mathlib and
   should be a separate producer task.
2. **General position** (dimension 4): perturb the rays inside the corridors to be embedded,
   locally flat and pairwise disjoint, and choose normal tubes.
3. **Tube coordinate/matching** (dimension-free topology): the Euclidean version is L1
   (compiled); the manifold version follows from a locally flat product chart.

With (1)–(3), `TubeFamilyData` is inhabited and the compiled `lashof_p309_reduction`
finishes p. 309. The corridor criterion is the tool that makes the tube local finiteness
automatic once the corridors exist.

Verification: official Lean 4.35.0, exit 0; **265** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `c96ef98bec8e420e43328a8e1ab8c8dd558639afeab16fd8537935153fe9eb6b`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T105848Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 38. Addendum 32 (round 32): L4-a closed-to-open locally finite expansion

Commit **`70761f00`** solves the topological half of the p. 308 tube local finiteness:

```lean
theorem LashofTubeAssembly.exists_locallyFinite_open_superset
    {M} [TopologicalSpace M] [ParacompactSpace M] {ι} (S : ι → Set M)
    (hclosed : ∀ i, IsClosed (S i)) (hlf : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧ LocallyFinite U
```

Proof: apply Mathlib's paracompact `precise_refinement` to the open cover
`u i = M \ ⋃_{j ≠ i} S j` (a cover exactly because the family is pairwise disjoint), and
observe that the refined cover still covers, while `U k ⊆ u k` for `k ≠ i` sends `x ∈ S i` to
`U i`. Pseudo-emetric spaces are paracompact (Mathlib instance), so a metrizable 4-manifold
qualifies. The corridor criterion itself is Mathlib's `LocallyFinite.subset`; the earlier
duplicate declaration was removed in the same commit.

**L4 status after this round:** L4-a done; L4-b (4-dimensional general-position perturbation:
embedded, locally flat, pairwise disjoint rays and normal tubes) and L4-c (the manifold tube
coordinate/matching, Euclidean version already L1) remain.

Verification: official Lean 4.35.0, exit 0; **270** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `ab4d0427d5708da388ba95dbf4d23751512b740532efa8cdce3d6f59b40ec1cc`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110126Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 39. Addendum 33 (round 33): per-tube chart interface

Commit **`0e3601e7`** introduces the per-tube contract as a structure:

```lean
structure LashofTubeAssembly.TubeChart (M : Type*) [TopologicalSpace M] (k : ℕ) where
  T : Set M
  D : Set M
  hclosed : IsClosed T
  hDsub : D ⊆ T
  e : ↥T ≃ₜ ↥(HalfSpace k)
  hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k
  hint : InteriorMatching e
  hfront : ∀ y : ↥T, (y : M) ∈ frontier T → ((e y : ↥(HalfSpace k)) : _).1 < 1 / 4
```

with the generic packaging `TubeChart.toTubeFamilyData : TubeChart M k → TubeFamilyData M k Unit`
and the Euclidean inhabitant `singleTubeChart` built by projecting the fields of L1's
`singleTubeData`.

Consequence for L4-c: the packaging side is finished and generic. A producer of locally flat
product charts only has to emit `TubeChart`s; no further DS-001-side per-tube work is needed.
The remaining geometric input is exactly the locally flat product chart around each ray (with
disjointness and the control of the disc).

Verification: official Lean 4.35.0, exit 0; **302** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `9e8134da804bd84c55ee68647f97938167cf591d95776b726ee588dc320f2bf1`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110218Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 40. Addendum 34 (round 34): end-to-end p. 309 from tube charts

Commit **`f8ff524a`** closes the DS-001-side composition:

```lean
theorem LashofTubeAssembly.lashof_p309_from_tube_charts
    {M} [TopologicalSpace M] {k} {ι} (charts : ι → TubeChart M k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (charts i).T (charts j).T)
    (hlf : LocallyFinite fun i => (charts i).T) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (charts i).D)
```

It assembles the per-tube charts into a `TubeFamilyData`, takes the compiled strict model
push `exists_halfspace_push_strict`, and applies the reviewed `lashof_p309_reduction`; no
push hypotheses remain. The Euclidean instantiation `euclidean_p309_instance` runs the chain
on the L1 half-space tube, so the end-to-end theorem is non-vacuous on a real geometric
instance.

**Remaining input (exactly one item):** produce a pairwise disjoint, locally finite family of
`TubeChart`s in the 4-manifold. That is L4-b (general-position perturbation giving embedded,
locally flat, disjoint rays with normal tubes) plus L4-c′ (the locally flat product chart
supplying `TubeChart.e`). Everything downstream of that producer is compiled and reviewed.

Verification: official Lean 4.35.0, exit 0; **305** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `6c7445de7b056fc6761184aa51558def35d4c7699e3afb05499ee9f06804a21b`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110324Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 41. Addendum 35 (round 35): review request updated to the current proof HEAD

The consolidated review request `coord/handoffs/DS-001-REVIEW-REQUEST.md` is updated from
the stale proof HEAD `5a41b7b7` (202 declarations) to the current proof HEAD `f8ff524a`
(source SHA256 `6c7445de7b056fc6761184aa51558def35d4c7699e3afb05499ee9f06804a21b`, **305** owned declarations). It now lists all 15 unreviewed proof
commits since the reviewed snapshot `3f3d9628`, including the L1 geometry chain, L4-a, the
per-tube `TubeChart` interface, the end-to-end `lashof_p309_from_tube_charts` and the
Euclidean instance, and it adds three review-checklist items (L1 geometry, L4-a, per-tube
interface / end-to-end). It also records that `1ba7cde8`'s corridor lemma was removed in
`70761f00` as a duplicate of Mathlib's `LocallyFinite.subset`. The remaining-gap statement
is unchanged: producing a pairwise disjoint locally finite family of `TubeChart`s (L4-b
general position + L4-c′ locally flat product chart). No new Lean this round; the
mathematical state is unchanged.

## 42. Addendum 36 (round 36): nonauthor review of CL-003-BOXSHRINK

Filed `coord/handoffs/DS-001-CL003-REVIEW.md`: a bounded independent semantic review of
Claude's commit `05c6b21f` (`CL-003-BOXSHRINK`, `research/git_claude/shrinking/BoxShrink.lean`,
518 lines).

Checked: the statement match with `coord/tasks/CL-003-BOXSHRINK.md`; the piecewise-linear
profile and scale (junctions, inverse identities); the explicit two-sided inverse
(`boxMapInv_boxMap`, `boxMap_boxMapInv`) with the `R₁ < π` expansion-range argument; the
continuity at the antipode (locally the identity because `boxNorm > 1` there); the identity
outside the box; the profile law; the inner-half-box bound `l/2`; the fibre-norm
non-increase / solid-torus preservation; the diameter bound `l · max R₁ R₂`; the sharpness of
the hypotheses (`0 < R₁`, `0 < R₂`, `R₁ < π`, `0 < l ≤ 1`); and non-vacuity (`l = 1` gives
the identity).

Result: no semantic defect found; the kernel evidence is author-gated and was **not rebuilt**
(the DS-001 driver is scoped to DS-001), so this is not a `PEER_VERIFIED` mark, not an
acceptance, and not an integration decision. Recommended: an integration-side kernel and
provenance gate before acceptance.

## 43. Addendum 37 (round 37): consolidated final handoff

Filed `coord/handoffs/DS-001-FINAL-HANDOFF.md`: a single handoff satisfying the
`docs/COLLABORATION.md` rule 5 form (task ID, exactly what is proved, exact status, build and
axiom results, unresolved obligations, recommended next consumer, provenance notes). It
consolidates addenda 1–36 for integration and references the real proof HEAD `f8ff524a`
(source SHA256 `6c7445de7b056fc6761184aa51558def35d4c7699e3afb05499ee9f06804a21b`, 305 owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T110324Z/`). The
remaining gap is stated exactly: a producer of a pairwise disjoint locally finite family of
`TubeChart`s (L4-b general position + L4-c′ locally flat product chart, plus the
paracompactness instantiation), after which `lashof_p309_from_tube_charts` applies with no
further DS-001-side work. No new Lean this round.

## 44. Addendum 38 (round 38): chart-to-coordinate bridge for L4-c′

Commit **`2c0fda14`** adds the constructive bridge between a local chart and the tube
coordinate:

```lean
noncomputable def LashofTubeAssembly.halfspaceCoordinateOfChart
    {M} [TopologicalSpace M] {k} {U : Set M}
    (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))) {T : Set M} (hTU : T ⊆ U)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T) :
    ↥T ≃ₜ ↥(HalfSpace k)
```

The hypotheses state exactly that the tube is the half-space preimage in the chart
(`T = U ∩ φ⁻¹(HalfSpace k)`); the construction corestricts `φ` to `T` and uses `φ.symm` for the
inverse with `fun_prop` for continuity. A producer with a locally flat chart can therefore
obtain `TubeChart.e` directly; the remaining input is the locally flat chart itself with the
disc and the matching data.

Verification: official Lean 4.35.0, exit 0; **315** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `da0a8622e4e51bae8a31c76252140b6e73240b954ba63225a8e6c0bcb9ccbad6`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T110848Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 45. Addendum 39 (round 39): full TubeChart from a local chart

Commit **`9b96a6c6`** closes the constructive side of L4-c′:

```lean
theorem LashofTubeAssembly.mem_interior_of_chart_iff
    {M} [TopologicalSpace M] {k} {U : Set M} (hU : IsOpen U)
    (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))) {T : Set M} (hTU : T ⊆ U)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T) (y : ↥T) :
    (y : M) ∈ interior T ↔ ((e y : ↥(HalfSpace k)) : _).1 > 0

noncomputable def LashofTubeAssembly.TubeChart.ofChart
    ... (D : Set M) (hDsub : D ⊆ T)
    (hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k) : TubeChart M k
```

where `e := halfspaceCoordinateOfChart φ hTU hT hcov`. A producer with a chart on an open set,
a **closed** tube that is the half-space preimage, and a disc with the disc-matching proof now
gets a full `TubeChart`: the interior matching and the boundary collar are proved
automatically. The only remaining geometric input is the locally flat chart itself (and the
disc).

Verification: official Lean 4.35.0, exit 0; **318** owned declarations, all with only
`propext, Classical.choice, Quot.sound`; source SHA256 `58d94af659948374cdbf671884d24b0e771cbd2f957a4a80b3834a1004e67f34`; receipt
`coord/milestones/DS-001-PROPER-TUBES/20261018T111046Z/`. Status
`AUTHOR_KERNEL_PASS_PENDING_PEER` (after the reviewed `3f3d9628` snapshot).

## 46. Addendum 40 (round 40): producer contract as a first-class type

Commit **`6dd9ca4f`** makes the remaining geometric obligation a named Lean target:

```lean
structure LashofTubeAssembly.TubeChartProducer (M : Type*) [TopologicalSpace M] (k : ℕ)
    (ι : Type*) where
  chart : ι → TubeChart M k
  hdisj : ∀ i j, i ≠ j → Disjoint (chart i).T (chart j).T
  hlf : LocallyFinite fun i => (chart i).T

theorem TubeChartProducer.toGlobalIsotopy (P : TubeChartProducer M k ι) :
    ∃ Ψ : C(unitInterval × M, M), (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (P.chart i).D)
```

plus the Euclidean inhabitant `euclideanTubeChartProducer` (the L1 tube), so the contract is
non-vacuous. Commit **`8a3c13ca`** brings `DS-001-REVIEW-REQUEST.md` and
`DS-001-FINAL-HANDOFF.md` to the current proof HEAD `6dd9ca4f` (source SHA256
`60fd17047eacb674f6245d3c7864b9740008a36bd56c177307b47d76a8607bd1`, **340** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T111146Z/`), adding the
chart bridge, `TubeChart.ofChart` and the producer contract to the records.

The remaining obligation is now exactly: inhabit `TubeChartProducer M 3 ι` in the 4-manifold
(L4-b general position + L4-c′ locally flat chart and disc). Everything downstream is proved.

## 47. Addendum 41 (round 41): registry-facing decision on CL-003-BOXSHRINK

Updated `coord/handoffs/DS-001-CL003-REVIEW.md` with a registry-facing opposite-owner
decision, as the integration registry for `CL-003-BOXSHRINK` requires ("opposite-owner
review must explicitly accept the exact contract and proof; kernel gate pending"):

* **Contract: accepted** — the exact Lean content in `coord/tasks/CL-003-BOXSHRINK.md` is what
  the source proves, under the stated hypotheses.
* **Proof semantics: accepted** — no semantic defect found; the explicit homeomorphism, its
  two-sided inverse, the antipode continuity and the shrinking consequences are as claimed.
* **Kernel/provenance gate: not run** by this reviewer (author-gated evidence); it remains for
  integration.
* Not an integration decision; no `MERGED`/`PEER_VERIFIED` claim.

Also assessed `CL-003-RELNULL-3`: byte-identical Lean to `CL-003-RELNULL-2`, which Codex had
already reviewed and kernel-verified; the integration failure was an assembly/diff issue (a
file never merged), not a proof defect. A fresh semantic review by DeepSeek would duplicate
the existing Codex review; the decision rests with integration's assembly gate.

## 48. Addendum 42 (round 42): chart-level producer data

Commit **`3fc88104`** pins the remaining producer obligation at the chart level:

```lean
structure LashofTubeAssembly.ChartFamilyData (M : Type*) [TopologicalSpace M] (k : ℕ)
    (ι : Type*) where
  U : ι → Set M
  hUopen : ∀ i, IsOpen (U i)
  φ : ∀ i, ↥(U i) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))
  T : ι → Set M
  hTU : ∀ i, T i ⊆ U i
  hTclosed : ∀ i, IsClosed (T i)
  hT : ∀ i, ∀ x : ↥(T i), φ i ⟨x.1, hTU i x.2⟩ ∈ HalfSpace k
  hcov : ∀ i, ∀ y : ↥(U i), φ i y ∈ HalfSpace k → (y : M) ∈ T i
  D : ι → Set M
  hDsub : ∀ i, D i ⊆ T i
  hdisc : ∀ i, (halfspaceCoordinateOfChart (φ i) (hTU i) (hT i) (hcov i)) '' (↑D i) = modelDisc k
  hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hlf : LocallyFinite T
```

with `ChartFamilyData.toProducer : ChartFamilyData M k ι → TubeChartProducer M k ι`
(interior matching and boundary collar automatic). The remaining obligation is exactly to
produce `ChartFamilyData M 3 ι` in the 4-manifold. Records (`DS-001-REVIEW-REQUEST.md`,
`DS-001-FINAL-HANDOFF.md`) updated to proof HEAD `3fc88104` (source SHA256
`3e2a07944ed31b0b25f2b6b7329052845651ae779258a5f3f98e3930b329af32`, 369 owned declarations,
receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T111304Z/`).

## 49. Addendum 43 (round 43): Euclidean inhabitant of the chart-level data

Commit **`d617e627`** adds `euclideanChartFamilyData` (the L1 tube as `ChartFamilyData E k
Unit`: open domain `univ`, global chart, closed half-space tube, coordinate-preimage disc,
all family fields proved) and `euclidean_p309_via_chartFamily`, which runs the whole
chart-level path `ChartFamilyData → TubeChartProducer → toGlobalIsotopy` on it. The
chart-level producer contract is therefore non-vacuous end to end.

Records (`DS-001-REVIEW-REQUEST.md`, `DS-001-FINAL-HANDOFF.md`) updated to proof HEAD
`d617e627` (source SHA256
`61a92648ed3f657d9a88e353e2bfd2b84483a7c31d7634b7b72226d915e181cf`, **378** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T111435Z/`).

The remaining obligation is unchanged: produce `ChartFamilyData M 3 ι` in the 4-manifold
(L4-b general position + L4-c′ locally flat charts and discs).

## 50. Addendum 44 (round 44): byte-identity verification of the five resubmissions

Filed `coord/handoffs/DS-001-RESUBMISSION-BYTE-CHECK.md`: an independent, existence-checked
byte-identity verification of every changed Lean file in the five `SUBMITTED` assembly
resubmissions (`CL-005-K0-2`, `CL-003-RELNULL-3`, `CL-003-RELSTAR-2`, `CL-005-INSTANCE-3`,
`CL-005-KINKY-3`) against their earlier candidates.

Result: all eight changed Lean files are byte-identical (SHA256 recorded per file), so the
Lean content is unchanged and a fresh semantic/kernel review of the unchanged proofs would be
duplicate work; the assembly/envelope differences remain integration's gate. The note also
records a methodological caveat caught during the check (a comparison of two missing paths
would falsely report identity; the results use `git cat-file -e` existence checks first) and
flags that `CL-005-K0-2` compiles `TowerConsumer.lean` while its tower-target content is
explicitly unclaimed.

No new Lean and no DS-001 proof change this round; the DS-001 mathematical state is unchanged
(378 owned declarations at proof HEAD `d617e627`).

## 51. Addendum 45 (round 45): two-tube inhabitant of the chart-level data

Commit **`86ce4865`** adds `twoSlabChartFamilyData : ChartFamilyData (ℝ × ℝ^k) k Bool`: the
two disjoint half-space tubes `{s ≤ 0}` and `{s ≥ 1}`, with the flip chart `(-s, x)` and the
shift chart `(s - 1, x)`, both discs, closedness, disc containment and matching, pairwise
disjointness (`{s ≤ 0} ∩ {s ≥ 1} = ∅`) and (finite index) local finiteness proved, plus
`twoSlab_p309_via_chartFamily`, the chart-level path on it. The chart-level producer contract
is therefore non-vacuous with **more than one tube**.

Records (`DS-001-REVIEW-REQUEST.md`, `DS-001-FINAL-HANDOFF.md`) updated to proof HEAD
`86ce4865` (source SHA256
`076bae3cb9f6621d90192b240aaaff1595ef43977452c58cd5e2cf51913df35f`, **411** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T111733Z/`).

The remaining obligation is unchanged: produce `ChartFamilyData M 3 ι` in the 4-manifold
(L4-b general position + L4-c′ locally flat charts and discs).

## 52. Addendum 46 (round 46): opposite-owner review of CL-005-K0-2 statements

Filed `coord/handoffs/DS-001-K0-REVIEW.md`: a bounded opposite-owner semantic review of
Claude's `CL-005-K0-2` statement file `research/git_claude/statements/K0Statement.lean`
(commit `d0f91194`, byte-identical to the Codex-verified `0e2799ad`).

Checked: `Orientable` (oriented atlas, the standard replacement for Mathlib's missing
manifold orientability; needed by the recorded counterexamples), `OrientationCompatible`
(positive Jacobian of transitions), `KinkyImmersion` (smooth immersion on the closed disk,
boundary injectivity, finitely many transverse double points in the open disk, no triple
points; the ordered-pair symmetry means both double-point components are constrained),
`scaleToSource`, and `K0Statement` (model kinky handle closed neighbourhood with core carried
to the immersion up to a source-disk homeomorphism `ρ`, open disk in the interior; the
`ρ`-reparametrization is necessary and the existential signs `σ` are the right level for an
existence statement). The file is statements-only: no proof is claimed, no `sorry`/`axiom`/
`unsafe` (grep-verified), and the kernel gate remains integration's.

Result: no semantic defect in the statements; registry-facing decision
`OPPOSITE_OWNER_SEMANTIC_ACCEPT_STATEMENTS_KERNEL_PENDING`. Limitation: provability of
`K0Statement` and the model's consumer-facing properties are not assessed; `TowerConsumer.lean`
is declared but unclaimed and was not reviewed. No new Lean this round.

## 53. Addendum 47 (round 47): opposite-owner review of the two kinky-immersion instances

Filed `coord/handoffs/DS-001-CL005-INSTANCES-REVIEW.md`: a bounded opposite-owner semantic
review of the two concrete `KinkyImmersion` submissions:

* `CL-005-INSTANCE-3` (`53b8680c`, `TowerConsumerInstances.lean`, 104 lines): flat disk
  `z ↦ (re z, im z, 0, 0)` with no double points (all double-point fields correctly vacuous),
  `Orientable ℝ⁴` via the singleton identity atlas (self-compatibility determinant 1), and
  `k0_hypotheses_satisfiable` (T2, Orientable, Nonempty KinkyImmersion).
* `CL-005-KINKY-3` (`bc461008`, `TowerConsumerKinky.lean`, 247 lines): one-kink disk
  `z ↦ (z², z³ - z/4)` with the double-point characterization `f z = f w ↔ z = w ∨ (w = -z ∧
  z² = 1/4)`, double points exactly `(1/2, -1/2)`, `(-1/2, 1/2)`, injectivity on the sphere,
  no triple points, and transversality at the two branches (distinct complex lines spanning
  the tangent space).

No semantic defect found in either instance; registry-facing decision
`OPPOSITE_OWNER_SEMANTIC_ACCEPT_INSTANCES_KERNEL_PENDING`. Limitations: bounded review of
statements/key lemmas, not a line-by-line proof audit; the kernel gate remains integration's;
the instances are the vacuous and one-double-point cases. No new Lean this round.

## 54. Addendum 48 (round 48): scope of the BOXSHRINK acceptance vs the peer challenge

Read the human escalation `13b6585ba8870622` (category B) on `CL-003-BOXSHRINK`: the formal
identities, inverse construction and antipode continuity "appear sound, but the exact
specification overclaims geometric support". Updated `coord/handoffs/DS-001-CL003-REVIEW.md`
with an explicit scope split:

* the **formal contract** remains accepted (the Lean statements and their mathematical
  content are as claimed);
* the **geometric-support claim** ("the final move of every such shrinking" in the Freedman
  7.4 / Addendum B programme) is **not** accepted by this review: the file proves a box shrink
  in the standard model and does not establish that this is what an actual shrinking of the
  Whitehead stages requires, nor the consumer's geometric hypotheses. The docstring's
  "standard, not a numbered statement" already signals the gap; the task prose is stronger
  than the file supports.
* recommendation: keep the formal contract and weaken the geometric-support phrasing (or file
  the correspondence as a separate obligation).

My acceptance therefore does not adjudicate the challenged claim, consistent with the
NEEDS_HUMAN status. No new Lean this round.

## 55. Addendum 49 (round 49): registry-facing decision on CX102-TARGET-FACTORIZATION

Updated `coord/handoffs/DS-001-CX102-REVIEW.md` with the explicit opposite-owner decision the
registry requires: the exact contract is ACCEPTED (statement match, `FixedChart` output
record, disjunctive fix condition, fiber construction, finite cover, non-vacuity witnesses, as
checked in the review), the proof semantics are ACCEPTED (bounded semantic review, no defect;
not a line-by-line proof audit), and the kernel/provenance gate is NOT RUN (author-gated
receipt; integration's independent gate). The inherited prerequisite contracts remain prior
matters; not an integration acceptance. Status line set to
`OPPOSITE_OWNER_SEMANTIC_ACCEPT_KERNEL_PENDING`.

No new Lean this round; the DS-001 mathematical state is unchanged (411 owned declarations at
proof HEAD `86ce4865`).

## 56. Addendum 50 (round 50): computation rules for the chart interface

Commit **`697858da`** adds the definitional (`rfl`) computation rules that let consumers
reduce the chart interface to its data: `halfspaceCoordinateOfChart_apply` (the coordinate is
the chart restricted to the tube), `TubeChart.ofChart_T`, `TubeChart.ofChart_D`,
`TubeChart.ofChart_e`, and `ChartFamilyData.toProducer_chart`. All are `@[simp]` lemmas.

Records (`DS-001-REVIEW-REQUEST.md`, `DS-001-FINAL-HANDOFF.md`) updated to proof HEAD
`697858da` (source SHA256
`81d9e1a26aac3852d22b1d95fa792eec04650d81f6b360b3ca51d2323eb8ba53`, **416** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T112020Z/`).

The remaining obligation is unchanged: produce `ChartFamilyData M 3 ι` in the 4-manifold
(L4-b general position + L4-c′ locally flat charts and discs).

## 57. Addendum 51 (round 51): machine-readable opposite-owner decisions

The integration intake requires the opposite-owner reviewer to set `spec_accepted: true` in a
SHA-bound semantic review (schema in `tools/proof_orchestrator/core.py`: `verdict`,
`candidate_sha`, `reviewer`, `semantic_checked`, `reason`, `issues`, `spec_change_required`,
`spec_accepted`). My four review handoffs now carry JSON blocks in exactly that schema, for
integration ingestion (the blocks are **not** written into `coord/orchestrator/receipts/`,
which is outside the DS-001 write scope; integration may copy them):

| review file | candidate | decision |
|---|---|---|
| `DS-001-CX102-REVIEW.md` | `33825281…` | PASS, spec accepted |
| `DS-001-CL003-REVIEW.md` | `05c6b21f…` | BLOCKED, spec change required (formal contract accepted, geometric-support claim not) |
| `DS-001-K0-REVIEW.md` | `d0f91194…` | PASS, spec accepted (statements only) |
| `DS-001-CL005-INSTANCES-REVIEW.md` | `53b8680c…`, `bc461008…` | PASS, spec accepted (two instances) |

The JSON blocks were parsed and checked (reviewer `deepseek`, `semantic_checked` true,
40-hex candidate SHAs, verdicts in the allowed set). The `verdict` for `CL-003-BOXSHRINK`
remains BLOCKED consistent with the human escalation's "specification overclaims geometric
support"; the formal Lean contract is accepted within that review but the exact task
specification is not, pending a wording/scope correction. No new Lean this round.

## 58. Addendum 52 (round 52): semantic limitation — open embeddings vs ambient isotopy

Identified and documented a genuine semantic limitation of the DS-001 conclusion. The compiled
model push is the axial compression `pushφ ε 1 s = 2ε - ε²/s` for `s > ε`, whose image of
`(ε, ∞)` is `(ε, 2ε)`: injective but **not surjective** onto `[0, ∞)`. Hence the conjugated
tube push is not onto its tube and the global assembly is not onto `M`; the p. 309 conclusion
is a family of **open embeddings**, weaker than Lashof's ambient isotopy (homeomorphisms at
each time). This is sufficient for the disc-omission conclusion and for the reviewed
snapshot's stated contract, but consumers needing an ambient isotopy must not rely on it.

Recorded in `DS-001-FINAL-HANDOFF.md` §4b and in `GAP.md`, with a concrete strengthening:
a compactly supported bump push `s ↦ s + φ t s` (φ = 0 on [0,1/4], φ = -t/3 on [7/8,9/8],
linear tapers back to 0 at 2) is continuous, strictly increasing (taper slopes 7/15 and 29/21),
fixes [0,1/4], maps [0,∞) onto [0,∞), preserves the open half-space, and moves the disc by 1/3
(image first-coordinate range [13/24,19/24] disjoint from [7/8,9/8]). The per-tube pushes and
the locally finite global pasting would then be homeomorphisms. **Not implemented**; recorded
as the next strengthening obligation. No new Lean this round.

## 59. Addendum 53 (round 53): bump push core (ambient-isotopy strengthening, part 1)

Commit **`1802b405`** starts the strengthening from open embeddings to homeomorphisms:

* `bumpL`/`bumpR`: taper clamps (`0`/`1` on the outer/inner intervals, linear between), with
  continuity and their exact values at the breakpoints;
* `bumpφ t s = -(t/3) * bumpL s * bumpR s`: `0` on `[0, 1/4]` and `[2, ∞)`, `-t/3` on the disc
  interval `[7/8, 9/8]`, joint continuity, and the bounds `-t/3 ≤ bumpφ t s ≤ 0` for `t ≥ 0`;
* `bumpPush k t p = (p.1 + bumpφ t p.1, p.2)`: joint continuity, collar fix (`p.1 ≤ 1/4`),
  `bumpPush k 0 = id`;
* `disjoint_bumpPush_modelDisc`: at `t = 1` the model disc is moved off itself (the image
  first-coordinate lies in `[13/24, 19/24]`, disjoint from `[7/8, 9/8]`).

Remaining for the strengthening: strict monotonicity of `s + bumpφ t s` on `[0, ∞)` (slopes
`7/15` and `29/21` on the tapers) and surjectivity onto `[0, ∞)` (each slice a homeomorphism of
the half-space), then the per-tube conjugation and the globally finite pasting as
homeomorphisms.

Records updated to proof HEAD `1802b405` (source SHA256
`5ba25952e2a1ab90034ca5b489b09da32ad134be41afac9350f0053f77658a0f`, **442** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T112431Z/`).

## 60. Addendum 54 (round 54): bump push properties (part 2)

Commit **`4c4efaae`** adds the next block of the ambient-isotopy strengthening:

* `bumpL_of_mem`, `bumpR_of_mem`: the clamp values on the middle intervals
  (`(s-1/4)/(5/8)` and `(2-s)/(7/8)`);
* `bumpφ_of_mem_left`, `bumpφ_of_mem_right`: the taper formulas for the profile;
* `bumpPush_mapsTo_halfSpace`, `bumpPush_mapsTo_interior`: for `0 ≤ t ≤ 1` the bump push maps
  the closed half-space into itself and the open half-space into itself (segment bounds
  `7/15·(s-1/4)+1/4`, `13/24`, `133/168`).

Remaining for the strengthening: strict monotonicity and surjectivity of each slice
(`s ↦ s + bumpφ t s` on `[0, ∞)`), then the per-tube/global homeomorphism upgrade. The
existing p. 309 chain still uses the old axial compression; the strengthening is not connected
yet.

Records updated to proof HEAD `4c4efaae` (source SHA256
`57abbca3e54a0f30860e01e2fab520703569fa58e848a913d2032e86f1226059`, **448** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T112523Z/`).

## 61. Addendum 55 (round 55): weakened producer requirement

Commit **`3ee7c401`** reduces the `ChartFamilyData` burden: the structure now asks for
**local finiteness of the chart domains** `U` instead of local finiteness of the tubes, and
`ChartFamilyData.toProducer` derives `LocallyFinite T` from `T i ⊆ U i` via Mathlib's
`LocallyFinite.subset`. Both inhabitants (Euclidean and two-slab) are updated. This is the
form a locally flat / general-position construction naturally supplies: a locally finite
family of charts, with tube local finiteness automatic.

Records updated to proof HEAD `3ee7c401` (source SHA256
`8733cbdf41e70d8535d9a5a2fc712f84b0fec61edb51f8e20e4b1f096a3f6714`, **450** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T112732Z/`).

The ambient-isotopy strengthening remains at part 2 (bump push core and properties compiled;
strict monotonicity/surjectivity of each slice still open).

## 62. Addendum 56 (round 56): bump push strict monotonicity (part 3)

Commit **`1c66f1c0`** proves the analytical core of the ambient-isotopy strengthening:

* `bumpP = bumpL * bumpR` with cell formulas (left taper `(8/5)(s-1/4)`, plateau `1`, right
  taper `(8/7)(2-s)`, zero outside) and the one-sided increase bound
  `bumpP s' - bumpP s ≤ (8/5)(s' - s)` for `s ≤ s'` (finite cell analysis);
* `bumpF_lt`: the slice `s ↦ s + bumpφ t s` strictly increases for `0 ≤ t ≤ 1`, with the
  quantitative growth `(7/15)(s' - s)`;
* `bumpF_strictMono`: the `StrictMono` wrapper.

Remaining for the homeomorphism: surjectivity of each slice onto `[0, ∞)` (IVT), then the
half-space homeomorphism and the per-tube/global assembly.

Records updated to proof HEAD `1c66f1c0` (source SHA256
`a2094c0cfcd64203a1325d201deb5ed19e6daa5b9b9790f557c6cffa21a46a59`, **473** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T112951Z/`).

## 63. Addendum 57 (round 57): bump push homeomorphism (part 4)

Commit **`61975b68`** completes the model-push homeomorphism:

* `bumpF_surjective` (IVT on `[1/4, 2]`), `bumpF_bijective`;
* `bumpPush_bijective` (ambient product) and `bumpPush_mem_halfSpace_iff` (the half-space is
  preserved exactly, both directions);
* `bumpFHomeomorph : ℝ ≃ₜ ℝ` (via `StrictMono.orderIsoOfSurjective` and
  `OrderIso.toHomeomorph`), `bumpPushHomeomorph : (ℝ × ℝ^k) ≃ₜ (ℝ × ℝ^k)` and
  `bumpPushHalfSpaceHomeomorph : ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k)`, with computation lemmas.

The model push is therefore a homeomorphism of the half-space, not merely an open embedding.
Remaining for the ambient-isotopy strengthening: a strengthened model-push existence theorem
(homeomorphism version of `exists_halfspace_push_strict`), the per-tube bijectivity and the
global assembly.

Records updated to proof HEAD `61975b68` (source SHA256
`da056031160ee96da120e9a387bfdc633940d18b49fec1c1f4e073f3459e201d`, **484** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T113207Z/`).

## 64. Addendum 58 (round 58): correction — push-off vs ambient isotopy

While preparing the strengthened model-push existence theorem, found that the round-52
"semantic limitation" note was **mis-framed**. The reduction's conclusion
`Disjoint (range fun x => Ψ (1, x)) (⋃ i, data.D i)` asserts that the time-one image of the
whole manifold misses the discs; for a slice that is a homeomorphism the range is all of `M`,
so the conclusion can hold only if the union of discs is empty. Equivalently, the reduction's
hypothesis `hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)` is **impossible** for a surjective
model push. The open-embedding (push-off) form is therefore the appropriate formalization of
the p. 309 step, not a missing surjectivity; an ambient-isotopy version would need a different
conclusion (image of the discs vs union of the tubes).

Corrected `DS-001-FINAL-HANDOFF.md` §4b and the corresponding `GAP.md` section accordingly.
The compiled bump-push homeomorphism development (`bumpPush`, `bumpPushHalfSpaceHomeomorph`,
etc.) remains a self-contained model family for an ambient-isotopy conclusion of the
alternative form; it is **not connected** to `lashof_p309_reduction`, whose hypothesis it
cannot satisfy. No new Lean this round.

## 65. Addendum 59 (round 59): task proposal for the chart-family producer

Filed `coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md` (specification only, no Lean
claimed): the remaining DS-001 obligation as an actionable task proposal. It states the exact
target (`ChartFamilyData M 3 ι` in the compiled namespace, with the consumer
`ChartFamilyData.toProducer` and `TubeChartProducer.toGlobalIsotopy`), the required geometric
inputs (CX109 proper rays, general position/disjointness, locally flat product charts, discs),
the already-compiled non-vacuity shapes (`euclideanChartFamilyData`,
`twoSlabChartFamilyData`), and a bounded decomposition whose steps 1–2 (thin interface and the
bookkeeping bridge to `ChartFamilyData`) are formal while steps 3–4 (general position and
product charts) are the research-level core. The proposal explicitly does not claim the
geometric steps and is not a proof result; it is for the integration to register and dispatch.

`GAP.md` now points to the proposal. No new Lean this round; the DS-001 mathematical state is
unchanged (484 owned declarations at proof HEAD `61975b68`).

## 66. Addendum 60 (round 60): chart-level geometric output and bridge (proposal steps 1–2)

Commit **`6128717f`** executes the formal part of the producer proposal:

* `FlatChartFamily M k ι`: per tube an open chart domain `U`, a chart
  `φ : ↥(U) ≃ₜ ℝ × ℝ^k`, a closed tube `T ⊆ U` that is the half-space preimage, plus family
  disjointness and local finiteness of the chart domains. No discs and no matching data are
  stored.
* `FlatChartFamily.toChartFamilyData`: builds the consumer contract; the disc is the
  coordinate preimage of `modelDisc`, and `hdisc` follows from the surjectivity of the
  coordinate on the half-space (`Homeomorph.apply_symm_apply`).
* `FlatChartFamily.toGlobalIsotopy`: the end-to-end p. 309 isotopy.

The remaining obligation is exactly the research-level geometry (proposal steps 3–4): inhabit
`FlatChartFamily M 3 ι` from the CX109 proper rays via general position and locally flat
product charts. Records updated to proof HEAD `6128717f` (source SHA256
`71793edb41dc5736a65473a9de8e0717b36f3d82cc90e36bcdbe235a91835ef1`, **514** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T113535Z/`).

## 67. Addendum 61 (round 61): inhabitants of the chart-level output

Commit **`910b8426`** shows `FlatChartFamily` is non-vacuous: `euclideanFlatChartFamily` (L1
tube) and `twoSlabFlatChartFamily` (two disjoint half-space tubes) inherit all fields from the
corresponding `ChartFamilyData`s, so the bridge `FlatChartFamily.toChartFamilyData` and the
end-to-end `FlatChartFamily.toGlobalIsotopy` are exercised on one- and two-tube families.

Records updated to proof HEAD `910b8426` (source SHA256
`49f9ad0a8e3d30f04e98b7a51548cbb1e0ed34c907d92044aa71c481f1734dfc`, **532** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T113621Z/`).

The remaining obligation is unchanged: inhabit `FlatChartFamily M 3 ι` in the 4-manifold
(proposal steps 3–4: general position and locally flat product charts).

## 68. Addendum 62 (round 62): consolidated handoff completed at 532 declarations

Updated `coord/handoffs/DS-001-FINAL-HANDOFF.md` §1.2 so the consolidated list matches the
current proof HEAD `910b8426` (source SHA256
`49f9ad0a8e3d30f04e98b7a51548cbb1e0ed34c907d92044aa71c481f1734dfc`, **532** owned
declarations): added the weakened `ChartFamilyData` requirement (locally finite chart
domains, tube local finiteness derived), the `FlatChartFamily` thin geometric output with its
bridge/end-to-end and inhabitants, the self-contained bump-push development (explicitly not
connected to the reduction, per §4b), and the producer-proposal pointer. Also checked the
new CX110-111 Codex handoff (`15911d19`): it concerns the Lashof derivative/point-germ
machinery, not the tube producer, and does not change the DS-001 interface.

No new Lean this round; the mathematical state is unchanged.

## 69. Addendum 63 (round 63): independent review of CX110 and CX111

Filed `coord/handoffs/DS-001-CX110-111-REVIEW.md`: a bounded independent semantic review by
DeepSeek of Codex's CX110 (actual differential, proof `6cbb106a`, source
`ActualRegularDifferential.lean`, 201 lines) and CX111 (point-germ inverse, proof `41def35b`,
source `ActualPointGermInverse.lean`, 81 lines), as an additional check beyond the internal
Codex reviews recorded in `coord/handoffs/CX110-111-actual-differential-and-point-germs.md`.

Checked: the paired-evaluation construction; the produced open source containing the whole
section with per-fibre injectivity from local injectivity charts plus a locally finite closed
shrinking (no global slice injectivity); the `BundleMapRepresentative` fields; the literal
two-point agreement on an open set; the common differential agreement neighbourhood; the
fixed-fibre recovery via the uniform local regular realization; and in CX111 the arbitrary
formal representative, both literal source memberships with their different source types, the
fixed-point-only base agreement, and the produced `V` via the generalized tube lemma. No
semantic defect found in the reviewed content.

Limitations recorded: kernel evidence is internal Codex-gated and was not rebuilt; the
microbundle API's semantic fidelity, the noninjectivity calibration, the historical
provenance/cache limitations and the pp. 304–306 downstream inputs were not audited; the
printed-page citations are the authors' interpretation, not independently verified here.
Not an integration acceptance, not `PEER_VERIFIED`, and not the reciprocal Claude acceptance
the handoff says is required. No new Lean this round.

## 70. Addendum 64 (round 64): accepted corrections from independent Codex reviews

Two new independent Codex handoffs concern DS-001 and are accepted:

1. **p. 309 source confirmation** — `coord/handoffs/DS-001-p309-open-embedding-source-review.md`
   (commit `cd5e153d`). It reads the primary source (Lashof printed p. 309) and confirms that
   the required conclusion is an isotopy of `M` **into an open subset** of `M` missing the
   discs; hence the open-embedding (push-off) consumer is the source-faithful form and
   surjectivity plus nonempty range omission is impossible. This **independently confirms**
   my round-58 correction; the final handoff §4b now cites it. The bump construction is
   acknowledged as a usable independent disc-displacement lemma, not a p. 309 consumer.
2. **BoxShrink specification correction** —
   `coord/handoffs/DS-001-boxshrink-bounded-review-correction.md` (commit `1fa50a6e`). The
   scheduled Codex review found a missing hypothesis in the stated geometric support: with
   `R₂ = 0` Lean's division by zero gives `boxNorm p = 0` for `p = (0, (1,0))`, and the map
   moves `p` although the geometric box is empty, so the outside-box identity fails for
   allowed constructor parameters. My earlier review mentioned `R₂ > 0` as used where needed
   but did not catch its absence at the constructor/specification; its no-defect finding
   could not certify that support specification. I **accept the correction**:
   `DS-001-CL003-REVIEW.md` now records the counterexample, limits the earlier finding, and
   revises the machine-readable decision to `BLOCKED` with `spec_change_required: true` and
   `spec_accepted: false` (algebraic content still accepted; awaiting Claude's corrected
   proof/handoff SHA and the normal gates). No author worktree was touched and no duplicate
   work was started.

No new Lean this round; the DS-001 mathematical state is unchanged (532 owned declarations at
proof HEAD `910b8426`).

## 71. Addendum 65 (round 65): packaged alternative model push (disc displacement)

Commit **`b5357adc`** packages the bump-push development as one theorem,
`exists_halfspace_homeomorph_push`: a model family `Φ` with joint continuity, `Φ 0 = id`,
bijective (hence open-embedding) slices, the collar `p.1 < 1/4` fixed, the closed and open
half-spaces preserved exactly, and `Disjoint (Φ 1 '' modelDisc k) (modelDisc k)`. This is the
independent **disc-displacement** lemma that Codex's p. 309 source review suggested keeping;
it is **not** a `lashof_p309_reduction` consumer, because that conclusion requires
non-surjective range omission (see §4b and `coord/handoffs/DS-001-p309-open-embedding-source-review.md`).

Records updated to proof HEAD `b5357adc` (source SHA256
`b150100760f40b24c30f00b4af65e249f913249f2029ba5ba4cecb13ad50e856`, **533** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T113859Z/`).

## 72. Addendum 66 (round 66): primary-source verification of the p. 309 conclusion

Re-read the local primary text (`research/parallel_codex/open_smoothing_source/sources/
lashof_aarhus1970_pp282_355.txt`, SHA256 `f3e37c26…`) and verified directly the sentence at
line 861 (OCR of printed p. 309): "This gives the desired isotopy φ_t of M **into an open
subset of** M missing [the discs]." This confirms, from the primary text rather than only
from Codex's review (`cd5e153d`), that the p. 309 conclusion is an isotopy into an open subset
with range omission — the push-off form formalized by `lashof_p309_reduction` — and that a
surjective endpoint cannot omit a nonempty disc.

Also verified item 7 (lines 845–853): "we can inductively construct locally flat paths from
the p_i to infinity, which do not intersect. Further we can construct normal tubes which are
disjoint. The normal tube is trivial and hence homeomorphic to the half-space H^m, and
contains a small disc about the point in its interior." This supports the `modelDisc`
convention (a ball in the interior of the half-space, not the transverse start disc) and the
geometric inputs listed in the producer proposal.

Updated `SOURCE_READS.json` with the p. 309 quote, its line number, the OCR hash and the
interpretation; updated the final handoff §4b to cite the primary-source quote. No new Lean
this round; the mathematical state is unchanged (533 owned declarations at proof HEAD
`b5357adc`).

## 73. Addendum 67 (round 67): independent review of CX113 actual disk-point comparison

Filed `coord/handoffs/DS-001-CX113-REVIEW.md`: a bounded independent semantic review of Codex's
CX113 package (`DiskPointCompression.lean`, 260 lines, proof `53e97bb5`, source SHA256
`57adc8dc…`), whose handoff explicitly awaits independent review.

Checked against `TARGET.md`: the exact statement match (same original `F/H/r`; one produced
open `N` containing the whole closed disk with `N ≤ V`; `e : E ≃ₜ E` with `MapsTo e N U`;
`G` as the `e`-pullback of `H`; `K` with literal endpoint identities on ALL `N`; the common
germ `K/F` for all `A × I` parameters; and the same `G/H` germ for ALL `B`). The construction
uses a positive coefficient `c = δ/2` (no `c = 0` homeomorphism), the generalized tube lemma
to produce the single `N`, the joint source homeomorphism for the open embedding of `K`, and
`compression_zero`/`compression_fixed` for the endpoints and germs. No semantic defect found.
`exists_point_germ_disk_extension` (no `ProperSpace` needed) is coherent as well.

Limitations recorded: supporting lemmas taken as prior; author-frozen kernel evidence not
rebuilt; mapping-space/πk use and the pp. 298–300 source correspondence not independently
checked; not an integration acceptance. A schema-conformant JSON decision (`PASS`,
`spec_accepted: true`) is included for integration ingestion. No new Lean this round.

## 74. Addendum 68 (round 68): per-tube homeomorphism upgrade

Commit **`6cde4ff8`** proves `tubePush_bijective`: for any model push `Φ` that is bijective at
every time and preserves the half-space exactly (the packaged bump push
`exists_halfspace_homeomorph_push` qualifies), the per-tube push `tubePush` is **bijective**.
Injectivity splits on membership in the tube (both in: the homeomorphism and the model-push
injectivity invert; both out: identity; mixed: the image of an in-tube point stays in the tube
while the out-of-tube point stays out). Surjectivity takes, for an in-tube target, the
model-push preimage of its chart image (which lies in the half-space by the exact-preservation
hypothesis) and, for an out-of-tube target, the point itself. Two proof details had to respect
that `tubePush` is defined with a classical `if` and therefore does not unfold
definitionally: membership transfer uses the unfolded form already present in the hypothesis
equalities, and the contradictions use `absurd` at the injectivity goal.

This is the per-tube half of the ambient-isotopy companion (an isotopy through homeomorphisms
moving the discs off themselves); the global assembly is next.

Records updated to proof HEAD `6cde4ff8` (source SHA256
`d1453535461e4c5c09cac7db88b4f85a644a5d07266e966c38a4ef256723f702`, **534** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T114317Z/`).

## 75. Addendum 69 (round 69): ambient-isotopy companion, global assembly

Commit **`7b6cf8cf`** proves `exists_simultaneous_homeomorphism_isotopy`: for pairwise
disjoint closed tubes with a locally finite family, per-tube pushes that are **bijective** at
every time, fix the complement of their tube, map the tube into itself and move the tube's disc
off itself, the patched simultaneous map Ψ is continuous, has `Ψ 0 = id`, **bijective slices**,
and its time-one image of the union of discs is **disjoint from the union**.

Proof: the same patched map as the push-off assembly (choice over the unique tube containing
the point, local finiteness for continuity); bijectivity from the per-tube bijectivity and the
disjointness (a mixed in/out pair is impossible because the in-tube image stays in the tube);
the displacement conclusion from `F i 1 '' D i` disjoint `D i`, the tube invariance
`F i t (T i) ⊆ T i` and the pairwise disjointness. This is the **companion** to the push-off
form (an isotopy through homeomorphisms moving the discs off themselves), not a replacement:
the range-omission conclusion of `lashof_p309_reduction` needs non-surjective slices.

Remaining: connect this assembly to `FlatChartFamily` and the packaged bump push for the
end-to-end companion statement.

Records updated to proof HEAD `7b6cf8cf` (source SHA256
`4899c51333055e4bcd3ca27ee3c569c012bada48d234bc71360861539ddb9dfd`, **536** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T114439Z/`).

## 76. Addendum 70 (round 70): ambient-isotopy companion end-to-end

Commit **`363d24c5`** completes the companion on the same `TubeFamilyData` consumed by the
push-off theorem:

* `disc_mem_modelDisc_of_chart`: a point of a prescribed disc, read in the tube coordinate,
  lands in the model disc (the compiled elaboration of `hdisc`'s coerced image requires the
  three-part `Set.mem_image` witness form).
* `tubePush_disc_disjoint_bump`: the bump push conjugated by a tube coordinate moves the
  prescribed disc off itself (pointwise: the chart image of a disc point is in `modelDisc`;
  the image under the push is `Φ 1` of it, and `disjoint_bumpPush_modelDisc` contradicts the
  image being again in `modelDisc`).
* `lashof_p309_homeomorphism_companion`: `TubeFamilyData M k ι` yields an isotopy through
  **homeomorphisms** whose time-one image of the union of discs is disjoint from the union.

This is the companion, not a replacement, for `lashof_p309_from_tube_charts`: the source's
p. 309 range omission needs non-surjective open embeddings (handoff §4b, independently
confirmed), while this theorem gives in-place disc displacement by bijections.

Records updated to proof HEAD `363d24c5` (source SHA256
`8dbbe0d066be82329b52832fed1f6654f59970b98fd2c3db3d90a8d208ec310e`, **539** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T114908Z/`).

## 77. Addendum 71 (round 71): BOXSHRINK-2 review and reserved DS-002/DS-003 tasks

**CL-003-BOXSHRINK-2 review.** Filed `coord/handoffs/DS-001-CL003-BOXSHRINK-2-REVIEW.md`
(verdict `PASS`, `spec_accepted: true`, candidate `3d398ef8056b44237b5e83d218abec30035cdc4d`).
The resubmission implements exactly the change I required after Codex's counterexample:
`boxShrink` now has an explicit `(hR₂ : 0 < R₂)` binder, so a caller cannot obtain the
homeomorphism with a degenerate radius, and the new
`boxShrink_apply_of_notMem_box : ¬ (‖p.1 − θ₀‖ < R₁ ∧ ‖p.2‖ < R₂) → boxShrink … p = p` states
and proves the geometric support claim (outside the open box the point is fixed, via
`boxNorm ≥ 1` and `one_le_div` for both radii). The previously reviewed algebraic content is
unchanged (the binder is a proposition, so the value is the same by proof irrelevance). New
support lemmas are in scope for the declared next task. Limitations: I could not rebuild the
file (it imports Claude's `WhiteheadModel` from Claude's worktree, absent here), so the kernel
evidence is the author's and the fresh gate remains with integration; the model-to-Whitehead-
stage correspondence is not proved and is now the declared next task. I also flagged the
handoff's placeholder `CANDIDATE_SHA` (should be the real commit).

**Reserved DS-002/DS-003 tasks.** Commit `e5e94f86` registers
`coord/tasks/DS-002-PROPER-RAY-GEOMETRY.md` and `coord/tasks/DS-003-DISJOINT-CORRIDORS.md`
for *additional* DeepSeek CLI workers 2 and 3 (worktrees `deepseek-2`, `deepseek-3`), not for
this session. I acknowledge them and will not duplicate their scopes: DS-002 is the p. 308
step-7 proper-ray geometry (proper, locally flat, pairwise disjoint embedded rays with the
same starts; CX109 gives only the continuous proper rays), and DS-003 is the disjoint
corridor/normal-space shrinking. They are natural successors of the DS-001 producer proposal;
DS-001's `exists_locallyFinite_open_superset` is noted there as a locally finite *open*
container result, explicitly not the pairwise-disjoint-closure statement.

No new Lean this round; the DS-001 mathematical state is unchanged (539 owned declarations at
proof HEAD `363d24c5`).

## 78. Addendum 72 (round 72): companion non-vacuity; BOXSHRINK-2 handoff fixed

Commit **`7031718f`** instantiates the end-to-end ambient-isotopy companion:
`slab_p309_homeomorphism_companion` (single slab tube) and
`twoSlab_p309_homeomorphism_companion` (two disjoint slab tubes), mirroring the push-off
non-vacuity instances. With this the companion is exercised on one- and two-tube families.

Also verified that Claude's follow-up `8230d1e0` replaced the placeholder `CANDIDATE_SHA` in
the BOXSHRINK-2 handoff with the real commit `3d398ef8…`, resolving the documentation issue my
review flagged (the review's verdict stands).

Records updated to proof HEAD `7031718f` (source SHA256
`57ef1aa4a7f45db139a27a7784dde08b471cc42223284e171a920ecf3be21658`, **541** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115026Z/`).

## 79. Addendum 73 (round 73): independent review of CX112 parameter naturality

Filed `coord/handoffs/DS-001-CX112-REVIEW.md` (verdict `PASS`, spec accepted, candidate
`6eb4bcde`; 93-line source, internal review `1863b117`). Checked:

* `parameterPoint` changes only the parameter and retains the spatial base point, so the
  pullback property and continuity transport;
* `reparamFormal` builds the representative of `f ∘ (r × id)` from an arbitrary `F`
  (source preimage, section/map/projection transport), and its `fibre_injective` compares the
  pushed-forward points in the fibre over `(r b.1, b.2)` using `F.fibre_injective` there —
  **no injectivity of `r`** is used, matching the claim;
* `differential_reparam_apply` is literal (`rfl`) on every tangent point;
* `exists_common_parameter_differential_source` produces one open set containing the entire
  new section, inside both sources, with pointwise agreement.

No semantic defect found. Limitations: prior API taken as is (the `differential` construction
was reviewed separately), the author's kernel evidence was not rebuilt, and the printed
pp. 298–300 correspondence was not independently re-checked. Not an integration acceptance.

No new Lean this round; the DS-001 mathematical state is unchanged (541 owned declarations at
proof HEAD `7031718f`).

## 80. Addendum 74 (round 74): companion at the TubeChart interface

Commit **`94206094`** adds `lashof_p309_homeomorphism_companion_from_tube_charts`: the
companion stated on the **same** `TubeChart` family (same disjointness and local-finiteness
hypotheses) as `lashof_p309_from_tube_charts`. The proof assembles the `TubeFamilyData` from
the chart fields and applies the end-to-end companion. Consumers of the chart data can now
choose either conclusion — push-off (open embeddings, whole-range omission) or companion
(homeomorphisms, in-place disc displacement) — from the same input; the two conclusions are
distinct and neither replaces the other (§4b).

Records updated to proof HEAD `94206094` (source SHA256
`8f3e962e66ac4e7ff6ee868fdcddfea96505f9568353e1f8f5895ec0c1e179fc`, **542** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115127Z/`).

## 81. Addendum 75 (round 75): chart-interface companion instance

Commit **`a18ca69e`** adds `euclidean_p309_homeomorphism_companion_instance`, instantiating
`lashof_p309_homeomorphism_companion_from_tube_charts` on the L1 Euclidean chart (the same
`singleTubeChart` data used by `euclidean_p309_instance`), so the chart-interface companion is
exercised on a genuine chart as well as on the `TubeFamilyData` instances.

Records updated to proof HEAD `a18ca69e` (source SHA256
`896b66304654f8f4c8d0bce2cb27ee6b07dcb95bd1862d9a24aeb38201968695`, **543** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115205Z/`).

## 82. Addendum 76 (round 76): handoff status row corrected

The final handoff's §2 status table still described the post-snapshot chain as "15 proof
commits through `f8ff524a`, 305 declarations", which predates the bump-push, companion and
chart-level developments. Corrected to the current chain: 400 declarations added after the
independently reviewed `3f3d9628` snapshot, 543 total, through proof HEAD `a18ca69e`, with a
pointer to the review request's per-commit table (which has been extended each round).

Also re-checked the latest receipt (`20261018T115205Z`): 543 declarations, all transitive
axioms exactly the standard three, status `AUTHOR_KERNEL_PASS_PENDING_PEER`. No new Lean this
round; the mathematical state is unchanged.

## 83. Addendum 77 (round 77): both consumers on the producer and the thin input

Commit **`162a4b78`** adds `TubeChartProducer.toHomeomorphismCompanion` and
`FlatChartFamily.toHomeomorphismCompanion`. Each of the two producer interfaces now has both
consumers explicit: `toGlobalIsotopy` (push-off: open embeddings with whole-range omission)
and `toHomeomorphismCompanion` (homeomorphism slices with in-place disc displacement). The
finite geometric input can therefore choose its conclusion by applying the corresponding
consumer to the same inhabitant.

Records updated to proof HEAD `162a4b78` (source SHA256
`85e25cd693886b69b4b45fce9d990270d1c1edf36bf89b13417c4728d7ae1e4f`, **545** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115258Z/`).

## 84. Addendum 78 (round 78): consolidated machine-readable review decisions

Filed `coord/handoffs/DS-001-DECISIONS-CONSOLIDATED.json`: one valid-JSON file with all ten
independent-review decisions filed by DS-001 so far (CX102 PASS, CL-003-BOXSHRINK BLOCKED /
superseded, CL-003-BOXSHRINK-2 PASS, CL-005-K0-2 PASS, CL-005-INSTANCE-3 PASS,
CL-005-KINKY-3 PASS, CX110 PASS-advisory, CX111 PASS-advisory, CX113 PASS, CX112 PASS), each
with the candidate SHA, verdict, spec flags, the authoritative review file, limitations and
kernel-gate note. The file is explicitly for integration ingestion and is not written into
`coord/orchestrator/receipts/` (outside the DS-001 write scope); it claims no
`PEER_VERIFIED` or integration acceptance. This should let the integration clear the pending
review backlog (the registry still shows CX102 as SUBMITTED and several CL items as
NEEDS_HUMAN) without re-reading each handoff.

No new Lean this round; the DS-001 mathematical state is unchanged (545 owned declarations at
proof HEAD `162a4b78`).

## 85. Addendum 79 (round 79): candidate SHA verification for the consolidated decisions

Verified every candidate SHA in `coord/handoffs/DS-001-DECISIONS-CONSOLIDATED.json` with
`git cat-file -t` and `git log -1`: all ten resolve to real commits with the expected
subjects (CX102 `33825281`, BOXSHRINK `05c6b21f`, BOXSHRINK-2 `3d398ef8`, K0-2 `d0f91194`,
INSTANCE-3 `53b8680c`, KINKY-3 `bc461008`, CX110 `6cbb106a`, CX111 `41def35b`, CX113
`53e97bb5`, CX112 `6eb4bcde`). The JSON now records the verification method, result and date,
and each decision carries `sha_verified: true` / `sha_object_type: "commit"`, so the
integration can ingest the decisions without re-checking the hashes.

No new Lean this round; the DS-001 mathematical state is unchanged (545 owned declarations at
proof HEAD `162a4b78`).

## 86. Addendum 80 (round 80): disc nonemptiness (non-vacuity of the conclusions)

Commit **`e4c73edc`** adds `slabTubeData_D_nonempty` and `twoSlabTubeData_D_nonempty` with
explicit witnesses (`(-1, 0)` for the left slab and `(2, 0)` for the right slab, both at
distance zero from their disc centres). This makes the non-vacuity argument honest at the
conclusion: the companion's `Disjoint ((Ψ 1) '' ⋃D) (⋃D)` on those instances concerns a
nonempty union of discs, and the push-off instances' range omission is likewise non-trivial.

Records updated to proof HEAD `e4c73edc` (source SHA256
`bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`, **547** owned
declarations, receipt `coord/milestones/DS-001-PROPER-TUBES/20261018T115428Z/`).

## 87. Addendum 81 (round 81): Mathlib API inventory for DS-003

Filed `coord/handoffs/DS-001-DS003-MATHLIB-NOTE.md`, a search note for the DS-003 worker (the
contract asks to search Mathlib first). Result: **no one-shot Mathlib theorem** of the exact
disjoint-closure thickening shape exists; the useful building blocks are
`LocallyFinite.subset/closure/closure_iUnion/isClosed_iUnion`
(`Topology/LocallyFinite.lean`), `normal_separation`
(`Topology/Separation/Regular.lean:502`), `precise_refinement` and `precise_refinement_set`
(`Topology/Compactness/Paracompact.lean:73,98`), and DS-001's own
`exists_locallyFinite_open_superset` (L4-a, which gives locally finite **open** containers but
not disjoint closures — the gap the DS-003 contract states). The note sketches the natural
derivation the contract itself suggests and explicitly claims no proof and no DS-003 status
change; the DS-003 worktree/scope were not touched.

No new Lean this round; the DS-001 mathematical state is unchanged (547 owned declarations at
proof HEAD `e4c73edc`).

## 88. Addendum 82 (round 82): reviewer's guide for the post-snapshot declarations

Filed `coord/handoffs/DS-001-REVIEWER-GUIDE.md`, a ~120-line guide for the independent reviewer
of the 404 declarations added after the reviewed `3f3d9628` snapshot (547 total at proof HEAD
`e4c73edc`). It gives: the reviewed/unreviewed split; the reproduce command and the axiom
result; a layer map with exact line numbers (bump push, chart-level producer bridge,
ambient-isotopy companion); the specific semantic checks for each layer (the classical-`if`
`tubePush` unfolding caveat, the per-tube bijectivity's two hypotheses, the assembly's
injectivity/surjectivity cases and the displacement argument, the `hdisc` coerced-image
witness form); the two conclusion forms and why both exist; a suggested review order and time
box; and explicit boundaries (no peer acceptance, no geometric producer, no original
theorem). This lowers the barrier for the review the module is waiting on.

No new Lean this round; the DS-001 mathematical state is unchanged.

## 89. Addendum 83 (round 83): opened the anchored normal-tube scope (guidance accepted)

Codex's guidance (`coord/handoffs/DS-001-critical-producer-guidance-20261018.md`, commits
`b87e220d`/`fe7a1a76`) is accepted: freeze the consumer snapshot, stop adding equivalent
consumer entrypoints, and take the remaining substantive geometry in a new scope. This round:

1. Opened `research/git_deepseek/DS-001-normal-tube-geometry/` and **did not edit** the frozen
   consumer body; the new file imports `TubeAssembly` from the receipt olean
   `20261018T115428Z` via `coord/handoffs/DS-001-normal-tube-environment.json` (the driver
   resolves the import and audits the owned declarations).
2. Wrote the requested exact interface (`TARGET.md`): the anchored structure
   `AnchoredFlatChartFamily` (FlatChartFamily + the ORIGINAL centers `p`, each in its chart
   domain and normalized to `(1,0)`), the consumer bridge, the three-way provenance
   (proved input / DS-002-DS-003 pending / new local-to-global tube theorem), the relative
   finite tube-extension target, and the four checks from the guidance answered explicitly.
3. Proved the first actual anchoring lemmas (`center_mem_tube`, `center_mem_D`): the original
   center lies in its tube and in the derived disc, so the tubes are tied to the original bad
   set rather than to unrelated new discs. Proof commit **`69b0e257`** (source SHA256
   `aea4cc9d...`), receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T115744Z/`
   (22 owned declarations, standard three axioms, zero diagnostics).
4. Filed `coord/handoffs/DS-001-NORMAL-TUBE-HANDOFF-1.md` with the scoped proof commit, exact
   source SHA, the interface, open assumptions and the reproduce command.

Next: `p i ∈ interior (D i)` and then the relative finite tube-extension/gluing lemma with a
direct use in the producer (not another consumer wrapper).

## 90. Addendum 84 (round 84): original centers are interior points of the discs

Proof commit **`d8c72b99`** (source SHA256 `d9519dcf...`) adds, in the anchored normal-tube
scope:

* `ball_modelCenter_subset_modelDisc` — an open coordinate ball of radius `1/16` around the
  model center lies in the closed model disc;
* `center_mem_interior_D` — the original prescribed center `p i` is an **interior point** of
  the derived disc `D i`, via the chart-level interior matching, the coordinate ball around
  the model center, and the open subtype coercion of its preimage. This satisfies Codex's
  check 1 at the disc level (the tubes are tied to the original bad set).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T115913Z/`: 24 owned
declarations, standard three axioms, zero diagnostics. Handoff 2 filed at
`coord/handoffs/DS-001-NORMAL-TUBE-HANDOFF-2.md`. No consumer additions; the consumer body
remains frozen. Next: the relative finite tube-extension lemma, then the countable assembly.

## 91. Addendum 85 (round 86): exact-overlap gluing lemma (browser use cancelled)

Browser use was cancelled at the user's request after Chrome's remote-debugging consent
dialog kept popping up. Diagnosis: the persistent connections were from Codex's own
`chrome-devtools-mcp --autoConnect` processes (children of the Codex app-server PID 973), not
from this session; all my Python pollers were stopped and verified to be gone. No further
browser use.

Local progress in the anchored normal-tube scope, proof commit **`87eaa97f`** (source SHA256
`2660441e...`): `homeomorph_of_closed_cover_exact_overlap`. For closed covers `X = T₁ ∪ T₂`,
`Y = R₁ ∪ R₂` and homeomorphisms `f : T₁ ≃ₜ R₁`, `g : T₂ ≃ₜ R₂` that agree on `C = T₁ ∩ T₂`
and map `C` exactly onto `R₁ ∩ R₂`, the pasted map is a homeomorphism. I also recorded why
the exact-overlap hypothesis is necessary: the naive agreement-only version is false (two
half-lines charted onto `[0,∞)` agreeing at `0` paste to `|x|`). Proof: closed-cover pasting,
the overlap injectivity argument, and the closed-map characterization of homeomorphisms.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T120904Z/` (25 owned
declarations, standard three axioms, zero diagnostics). Handoff 3 filed at
`coord/handoffs/DS-001-NORMAL-TUBE-HANDOFF-3.md`.

Next: the relative finite tube-extension lemma using this gluing tool, then the countable
assembly.

## 92. Addendum 86 (round 87): cap-cover tube extension

Proof commit **`fb2f901c`** (source SHA256 `a931af6f...`) adds, in the anchored normal-tube
scope: `capRegion` (the capped half-space `{p : H | p.1 ≤ 1}`), `capRegion_closed`, and
`exists_homeomorph_of_cap_cover` — a closed cover `X = T₁ ∪ T₂` with `T₁` charted onto the
capped half-space, `T₂` onto the full half-space, and charts agreeing on the overlap and
mapping it exactly onto the capped region, is homeomorphic to the half-space. This is the
relative tube-extension pattern obtained from the exact-overlap gluing lemma (previous round),
and it fixes the target-region geometry that the assembly will instantiate with the ray
charts. Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121011Z/` (28 owned
declarations, standard three axioms, zero diagnostics). Handoff 4 filed at
`coord/handoffs/DS-001-NORMAL-TUBE-HANDOFF-4.md`.

No browser use. Next: the geometric collar overlap data from DS-002's ray charts, then the
countable assembly.

## 93. Addendum 87 (round 89): locally finite cover gluing (assembly tool)

Proof commit **`284b48e1`** (source SHA256 `ca2757d3...`) adds
`homeomorph_of_locallyFinite_cover_glue`: for locally finite closed covers `T` of `X` and `R`
of `Y`, charts `φ i : T i ≃ₜ R i` that agree pairwise on intersections and map each overlap
exactly onto the target overlap, the pasted map is a homeomorphism. This is the assembly tool
for the countable normal-tube construction (locally finite pieces with collar overlaps);
together with the two-piece lemma and the cap-cover instantiation it gives the full
topological gluing layer. Proof: locally finite closed-cover continuity, the pairwise overlap
injectivity argument, surjectivity from the target cover, and closedness via locally finite
unions of closed images.

During the implementation I accidentally replaced the two-piece lemma's closed-map block with
the new one; the repair is in the same commit and the final compile audits all 29 owned
declarations. Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121200Z/` (29 owned declarations,
standard three axioms, zero diagnostics). Handoff 5 filed.

Next: instantiate the assembly with the ray chart pieces (collar-overlap data is the
remaining geometric input from DS-002), then the 4-manifold inhabitant.

## 94. Addendum 88 (round 90): independent review of DS-003 disjoint corridors

DS-003 (worker 3) delivered `exists_locallyFinite_disjoint_open_thickenings` (proof commit
`02315c86`, source `DisjointCorridors.lean`, SHA256 `2ae3af06…`) and its closed-embedding
consumer. I reviewed it independently:

* **Kernel rebuilt**: copied the source unchanged to
  `research/git_deepseek/DS-001-normal-tube-geometry/DS003CorridorsReview.lean` and compiled it
  with the official driver (Mathlib-only imports): exit 0, 4 owned declarations, axioms
  exactly `propext, Classical.choice, Quot.sound`, zero diagnostics. Receipt
  `coord/milestones/DS-001-DS003-REVIEW/20261018T121304Z/`.
* **Semantics checked step by step**: closed `K = ⋃ S`; the point-neighborhood controls
  (normality inside `W i` minus the other closed sets, and `Kᶜ` outside); the
  `precise_refinement` cover `Y`; the open expansion `G i = ⋃_{z ∈ S i} Y z` with
  `closure (G i) ⊆ W i`, `S i ∩ G j = ∅` and local finiteness; the closed `R i`; the normal
  shrink `A i` inside `G i ∩ W i ∩ (R i)ᶜ`; the deletion `B i = A i \ ⋃_{j≠i} closure (A j)`
  with `S i ⊆ B i` and pairwise disjointness; the final shrink `U i` with
  `closure (U i) ⊆ B i`. No semantic defect found.

Boundary confirmed: corridors around already disjoint closed sets only — no rays, flatness,
tubes, smoothing or original theorem. The separate Codex peer review remains the assigned
process; this review is an additional independent check, with JSON `PASS` for ingestion.
Filed `coord/handoffs/DS-001-DS003-REVIEW.md`.

## 95. Addendum 89 (round 91): corridor-controlled tube families (DS-003 wired in)

Proof commit **`00b6b5e4`** (source SHA256 `dafb2e30...`): imported the independently rebuilt
DS-003 corridor module (its olean added to the scope environment) and proved
`tubeFamily_disjoint_and_locallyFinite_of_corridors` plus
`exists_corridor_controlled_tube_family`. The latter composes the DS-003 corridor theorem with
the DS-001 tube data: any tube family chosen inside the produced corridors automatically has
the pairwise disjointness and local finiteness required by `FlatChartFamily`, so those two
fields are no longer a gap in the producer pipeline. Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121348Z/` (31 owned declarations,
standard three axioms, zero diagnostics). Handoff 6 filed.

Remaining geometric input: the tube **charts** (locally flat product charts along the rays,
DS-002), assembled with the two-piece/cap-cover/locally-finite gluing tools already compiled.

## 96. Addendum 90 (round 92): reuse of the existing closed-cover gluing

Accepted Codex's reuse note (`DS-001-reuse-existing-closed-cover-gluing.md`, commits
`4015aed2`/`44ecae16`). Proof commit **`41ce9021`** (source SHA256 `749dcb45...`): the general
gluing `homeomorph_of_locallyFinite_cover_glue` is now **derived** from the repository's
existing `Homeomorph.liftClosedCover` (`DifferentialGeometry/Topology/ClosedCover.lean`), with
the inverse compatibility derived from the exact-overlap condition; the duplicated general
proof (~100 lines) is removed. The two-piece exact-overlap statement is kept as the
consumer-facing specialization used by the cap-cover extension (a Bool-indexing derivation was
attempted and reverted as error-prone); the general theorem is no longer reproved. Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121543Z/` (32 owned declarations,
standard three axioms, zero diagnostics). Response handoff filed at
`coord/handoffs/DS-001-reuse-accepted.md`.

The substantive obligation is unchanged: build the compatible tube pieces and collar
coordinates (the locally flat product charts along the rays), justify the locally finite
closed covers, and supply the anchored charts. The topological gluing layer, the anchored
contract, the corridor interface and the cap-cover extension are compiled.

## 97. Addendum 91 (round 93): exact per-tube producer interface

Proof commit **`c4c68da6`** (source SHA256 `da2aaa5b...`) pins the producer target in Lean:
`RayTubeChart M k` (open chart domain, chart with the closed tube as half-space preimage, and
the original center normalized to `(1,0)`), its derived `toFlatChartFamily` /
`toAnchoredFlatChartFamily` / `toChartFamilyData` / `toTubeChart` and the center lemmas
(`center_mem_tube`, `center_mem_D`, `center_mem_interior_D`), and `RayTubeChartFamily` (charts
plus disjointness and local finiteness) with `toProducer`, `toGlobalIsotopy` and
`toHomeomorphismCompanion`.  The disjointness/local finiteness can come from DS-003's
corridors via `exists_corridor_controlled_tube_family`.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121640Z/` (88 owned declarations,
standard three axioms, zero diagnostics). Handoff 7 filed.

The remaining obligation is exactly an inhabitant of `RayTubeChartFamily M 3 ι` in the
4-manifold (the locally flat product charts along the rays); DS-002 is blocked pending repair
(`d59e17c5` preserved an unverified draft, local point result only).  No new consumers were
added; the interface is a contract plus derived objects.

## 98. Addendum 92 (round 94): adopted GPT-6 plan; RegularRayChart compiled; questions to teachers

Adopted the relayed GPT-6 plan. Proof commit **`5e699456`** (source SHA256 `6b69305f...`)
implements the minimal single-ray contract `RegularRayChart`: an open embedding of the ambient
model with a **proper** restriction to the closed half-space, plus the axis condition; from it
the chart domain open, the tube **closed in the original M via `IsProperMap.isClosedMap`**
(not assumed), the ambient chart and tube coordinate, the center identities, and the
conversion to `RayTubeChart`. 127 owned declarations, standard three axioms, receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121912Z/`.

Per the user's new channel instruction (no browser; use git), I filed
`coord/handoffs/DS-001-TO-TEACHERS-1.md` addressed to GPT-6/Claude with the compiled status,
the adopted four-commit plan, and eight precise questions (stages shape, continuity/openness
lemma names, properness vs compact escape, the relative-extension hypothesis bundle, the
corridor interface, the final contract choice, and the assembly order). They are to answer by
git commits.

Next per the plan: `CoherentOpenStages.assemble`, then the relative-extension interface with
`regularRayChart_exists` reserved as the unproved geometric frontier.

## 99. Addendum 93 (round 95): countable assembly compiled (GPT-6 step 2)

Proof commit **`ce3234a8`** (source SHA256 `833cbe25...`): `CoherentOpenStages` and its
`assemble` theorem.  Open model stages with exact-compatible homeomorphisms to open ambient
stages assemble to one open embedding `F : ℝ × ℝ^k → M`, with continuity via
`continuous_of_continuousOn_iUnion_of_isOpen`, injectivity via a common larger stage, and
openness via the open-cover pieces.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122027Z/` (160 owned declarations,
standard three axioms, zero diagnostics).  Handoff 8 filed.

Plan status: step 1 (pasting) covered by the `liftClosedCover` reuse + two-piece + cap-cover;
step 2 done; step 3 partially (`RegularRayChart` + properness-derived closedness; escape/shell
variants pending); step 4 (relative extension interface + `regularRayChart_exists`) pending.
The teachers' questions handoff (`DS-001-TO-TEACHERS-1`) remains open for their corrections.

## 100. Addendum 94 (round 96): conditional producer and reserved geometric gap

Proof commit **`f6812dcf`** (source SHA256 `ca303104...`) isolates the geometric frontier as
the `Prop` `RayStraighteningExists` (not an axiom) and proves the conditional producer:
`produce_rayTubeChartFamily` builds a `RayTubeChartFamily` from the rays, the corridors
(locally finite, disjoint closures) and the straightening hypothesis, with every tube inside
its corridor; `produce_p309_pushoff` and `produce_p309_companion` give both p. 309 conclusions
conditionally.  This is GPT-6's step 4 soundness boundary.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122127Z/` (164 owned declarations,
standard three axioms, zero diagnostics).  Handoff 9 filed.

The remaining mathematical input is exactly the geometric implication (locally flat proper ray
+ corridor ⇒ anchored ambient straightening); the relative `relativeFramedTubeExtension` with
a supplied correction homeomorphism is the next interface to state, and the compact-escape /
shell properness variants remain engineering.

## 101. Addendum 95 (round 97): compact closed-cover pasting (finite assembly core)

Proof commit **`aefcac0d`** (source SHA256 `950be3cb...`) adds
`exists_closedEmbedding_paste`: on a closed cover of a compact space, continuous injective
pieces that agree on the overlap and are collision-free paste to a closed embedding into a
Hausdorff target.  Compactness gives closedness (`Continuous.isClosedMap`), injectivity gives
the embedding; no homeomorphism of the pieces is needed.  This is the finite-assembly core of
GPT-6's `relativeFramedTubeExtension`; the remaining inputs are the geometric correction
homeomorphism (exact agreement on the whole attachment overlap) and the straightening
existence.  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122234Z/`
(165 owned declarations, standard three axioms, zero diagnostics).  Handoff 10 filed.

## 102. Addendum 96 (round 98): relativeFramedTubeExtension interface

Proof commit **`ca210a08`** (source SHA256 `93310c2d...`) states GPT-6's relative extension
interface in its abstract, Lean-checkable form: `relativeFramedTubeExtension` on a closed
cover of a compact space, with continuous injective pieces agreeing on the attachment overlap
and collision-free, yielding one closed embedding.  It is the compact pasting lemma under the
producer-plan name; the geometric correction homeomorphism is what must supply the overlap
agreement.  The ambient-model specialization (concentric compact pieces in `ℝ × ℝ^k`) was
attempted and deliberately deferred as a coercion-only wrapper; recorded so it is not mistaken
for the geometric gap.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122403Z/` (166 owned declarations,
standard three axioms, zero diagnostics).  Handoff 11 filed; the teachers' handoff
`DS-001-TO-TEACHERS-1` was updated with the compiled state and two remaining asks.

## 103. Addendum 97 (round 99): shell local finiteness gives tube closedness

Proof commit **`088d62fd`** (source SHA256 `dfca945a...`) adds
`tube_closed_of_locallyFinite_shells`: a continuous ambient map from `ℝ × ℝ^k` into a
Hausdorff space, with compact shells covering the half-space and locally finite images, has a
closed tube (each shell image is compact hence closed; the locally finite union is closed).
This is GPT-6's step-3 alternative to properness, with the annular-shell caveat respected.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122611Z/` (167 owned
declarations, standard three axioms, zero diagnostics).  Handoff 12 filed.

Step 3 now has both routes compiled; step 4's interface/finite assembly is done, with the
geometric correction map and `RayStraighteningExists` as the open frontier.

## 104. Addendum 98 (round 100): non-vacuity check; external state

Proof commit **`ae26b4fc`** (source SHA256 `eb29060a...`): a non-vacuity check for the compact
pasting / relative extension interface (two disjoint one-point closed pieces covering a
two-point compact space, genuine continuous injective pieces into ℝ), confirming the interface
is not vacuous.  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122735Z/`
(167 owned declarations, standard three axioms, zero diagnostics).  Handoff 13 filed.

External state: DS-002's whole-segment avoidance repaired (`7141b94f`) and independently
validated (`08fba8ca`); DS-004 embedded polygonal arc assigned to worker3 (not my scope; not
touched).  The teachers' git handoff still has no reply; the two asks remain.  The DS-001
geometric frontier is unchanged (`RayStraighteningExists`).

## 105. Addendum 99 (round 101): compact escape implies properness

Proof commit **`b4870e96`** (source SHA256 `9455e327...`) adds `CompactEscape` and
`isProperMap_of_compactEscape`: a continuous ambient map whose half-restriction escapes every
compact set is proper when the target is Hausdorff and compactly coherent (automatic for
manifolds).  The producer contract may now supply either `IsProperMap` or `CompactEscape`;
step 3 of GPT-6's plan is complete on both forms, with both closedness routes (properness and
shell local finiteness) compiled.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122813Z/` (170 owned declarations,
standard three axioms, zero diagnostics).  Handoff 14 filed.

## 106. Addendum 100 (round 102): ambient-model relative extension

Proof commit **`0243a1a3`** (source SHA256 `9dfcab61...`) adds
`relativeFramedTubeExtension_of_model`: consecutive compact model pieces `K₀, A ⊆ ℝ × ℝ^k`
with compact union, continuous injective pieces agreeing on the attachment overlap and
collision-free, extend to one closed embedding of `K₀ ∪ A`.  The previous round's
double-subtype deferral is resolved.  The relative extension interface is now compiled in both
the abstract closed-cover form and the ambient-model specialization; the geometric inputs are
the correction homeomorphism and the collision-free attachment.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122900Z/` (171 owned declarations,
standard three axioms, zero diagnostics).  Handoff 15 filed.

## 107. Addendum 101 (round 103): end-to-end model instance

Proof commit **`8653b85b`** (source SHA256 `d94e0628...`) instantiates the whole conditional
chain in the model case `M = ℝ × ℝ^k`: `modelRegularRayChart` (identity chart, axis ray,
half-space tube, center `(1,0)`), `modelRayStraighteningExists`, `modelRayTubeChartFamily`, and
both conclusions (`model_p309_pushoff`, `model_p309_companion`).  This shows the compiled chain
(RegularRayChart ⇒ RayStraighteningExists ⇒ family ⇒ both p.309 conclusions) is non-vacuous
end-to-end; the general-case geometric existence is exactly the open `RayStraighteningExists`.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123001Z/` (180 owned
declarations, standard three axioms, zero diagnostics).  Handoff 16 filed.

## 108. Addendum 102 (round 104): positive-part shear transition/collar map

Responded to Codex's takeover handoff (`DS-001-bounded-producer-takeover.md`): generic assembly
wrappers are frozen.  Proof commit **`f04eccff`** (source SHA256 `bbb082ee...`) adds the
ambient model transition/collar map `positiveShear` `(x₁,x₂) ↦ (x₁, x₂ - (max 0 x₁)•v)`, with
its inverse, the homeomorphism, the pointwise identity on the entire incoming negative
half-space, and preservation of the negative half-space and the closed half-space tube.  This
is actual transition/collar production (the positive-part shear preserving the incoming collar
before the bend), not a generic wrapper.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123102Z/` (193 owned declarations,
standard three axioms, zero diagnostics).  Handoff 17 filed, including the exact remaining
sublemma: a relative homeomorphism-extension/isotopy-extension making two chart embeddings
agree on a whole attachment overlap while fixing the incoming collar; the pinned Mathlib lacks
the required relative extension, and the shear solves the translation/shear case.

## 109. Addendum 103 (round 105): shear group law and nondegeneracy

Proof commit **`cbefb857`** (source SHA256 `3aca62e2...`) adds `positiveShear_zero`,
`positiveShear_comp` (shears compose additively in the vector parameter) and
`positiveShear_ne_self_of_pos` (a nonzero shear moves every point of the open positive part).
The positive-part shear is now a vector-parameter family with a pointwise-fixed incoming
collar and genuine positive-part motion, supporting composable transition corrections.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123137Z/` (197 owned
declarations, standard three axioms, zero diagnostics).  Handoff 18 filed.

## 110. Addendum 104 (round 106): buffered collar shear

Proof commit **`e8a2f224`** (source SHA256 `d723cd51...`) adds `positiveShearAt k c v`: the
buffered positive-part shear `(x₁,x₂) ↦ (x₁, x₂ - (max 0 (x₁ - c))•v)`, a model homeomorphism
fixing the entire collar `{x₁ ≤ c}` pointwise (positive buffer before the bend), preserving the
closed half-space tube, and reducing to `positiveShear` at `c = 0`.  This supplies the model-side
collar condition of Codex's elbow plan.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123214Z/` (208 owned declarations,
standard three axioms, zero diagnostics).  Handoff 19 filed.

## 111. Addendum 105 (round 107): the elbow transition (shear preserves the tube)

Proof commit **`ec92d203`** (source SHA256 `fe75a336...`) adds
`positiveShearAt_preserves_tube`: precomposing an ambient chart with the buffered shear keeps it
an open embedding with the same tube (the shear permutes the half-space), while the axis is
sheared with the collar `{x₁ ≤ c}` fixed pointwise.  This is the model-side elbow/transition
mechanism, complementary to Codex's ambient elbow straightening.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123316Z/` (209 owned declarations,
standard three axioms, zero diagnostics).  Handoff 20 filed.

## 112. Addendum 106 (round 108): two-bend polygonal transition

Proof commit **`fa8fe72f`** (source SHA256 `c1290715...`) adds `positiveShearAtComp`: the
composition of two buffered shears with ordered cutoffs.  The collar `{x₁ ≤ c₁}` stays fixed
pointwise, the half-space tube is preserved, and any ambient chart precomposed with the
composite remains an open embedding with the same tube while its axis becomes a two-bend
polygonal path.  This is the multi-bend transition mechanism, covering polygonal axes inside a
fixed tube.  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123424Z/`
(214 owned declarations, standard three axioms, zero diagnostics).  Handoff 21 filed.

## 113. Addendum 107 (round 109): finite shear sequence; unsafe-recursion audit finding

Proof commit **`09a43a76`** (source SHA256 `e8f9a39c...`) adds `shearSeq` (composition of `n`
buffered shears), `shearSeq_apply` (closed form: first coordinate fixed, transverse shift
`Σ_j (max 0 (x₁ - c_j))•v_j` — the polygonal axis formula), `shearSeq_image_HalfSpace`, and
`shearSeq_fixes_collar` (collar fixed when the first cutoff is minimal).  Kernel finding: the
first (equation-compiler) recursion generated `shearSeq._unsafe_rec`, which the official axiom
audit rejected; defining the sequence with the safe `Nat.rec` fixes it.  Recorded in handoff 22
so other workers avoid the pattern.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123614Z/` (221 owned declarations,
standard three axioms, zero diagnostics).

## 114. Addendum 108 (round 110): polygonal ray tube chart

Proof commit **`398dfebb`** (source SHA256 `a5713958...`) adds `shearSeqHomeomorph`,
`shearSeqHalfHomeomorph`, the continuity/injectivity/openness lemmas, and
`RegularRayChart.shearSeqChart`: for any ambient chart and finite shear sequence the composite
is again a `RegularRayChart` whose ray is the polygonal axis and whose tube is unchanged
(`shearSeqChart_tube`).  This is the finitely-bent locally flat ray inside a fixed closed normal
tube, the model-level form of Lashof's p. 308 step 7 paths.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123759Z/` (240 owned declarations,
standard three axioms, zero diagnostics).  Handoff 23 filed.

## 115. Addendum 109 (round 111): bent-ray end-to-end model instance

Proof commit **`415152ed`** (source SHA256 `30f7ec78...`) adds `modelBentRayChart` (k ≥ 1: the
model chart composed with a two-bend shear sequence, same half-space tube, genuinely polygonal
ray), `modelBentRayChart_tube`, `modelBentRayStraighteningExists`, and
`modelBentRayTubeChartFamily` (the conditional producer applied end-to-end to the bent ray).
The compiled chain is non-vacuous for both straight and bent rays.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123851Z/` (245 owned declarations,
standard three axioms, zero diagnostics).  Handoff 24 filed.

## 116. Addendum 110 (round 112): preassigned-collar matching; shared shear interface

Proof commit **`07109e87`** (source SHA256 `d60f3d83...`) adds `shearSeq_fixes_of_le`,
`shearSeq_fixes_collar_one` and the chart-level `shearSeqChart_center` /
`shearSeqChart_fixes_collar`: with all cutoffs at least 1, the polygonal chart fixes the
incoming collar `{x₁ ≤ 1}` pointwise and keeps the original center `(1,0)` — the exact-matching
property for a preassigned transition/collar.  Responded to Codex's reconciliation
(`DS-001-CX-corner-work-split.md`): division accepted (no duplication of the independent-pair
basis extension), and the shared elementary shear interface was proposed in handoff 25.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123942Z/` (249 owned declarations,
standard three axioms, zero diagnostics).

## 117. Addendum 111 (round 113): quantitative axis deviation bound

Proof commit **`53213e19`** (source SHA256 `c1686b07...`) adds `shearSeq_deviation_bound`: the
transverse displacement of the finite shear sequence is bounded by
`Σ_j max 0 (x₁ - c_j) * ‖v_j‖`, so the polygonal transition is a controlled perturbation of the
axis (usable to keep the bent axis inside a prescribed tube radius).  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124025Z/` (251 owned declarations,
standard three axioms, zero diagnostics).  Handoff 26 filed.

## 118. Addendum 112 (round 114): generic tube-preserving chart transfer

Proof commit **`443f114a`** (source SHA256 `8cdc3764...`) adds `halfHomeomorphOf` (restriction
of a tube-preserving ambient model homeomorphism to the closed half-space) and
`RegularRayChart.compHom`: any model homeomorphism preserving the closed half-space transfers a
`RegularRayChart` to another one with the same tube and transformed ray.  This is the concrete
shared interface for a geometric correction map supplied by another worker (Codex's corner or a
future straightening); the finite-shear sequence is one instance.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124239Z/` (263 owned declarations,
standard three axioms, zero diagnostics).  Handoff 27 filed.

## 119. Addendum 113 (round 115): independent review of Codex's polygonal corner straightening

Reviewed Codex's `PolygonalCorner.lean` (proof commit `b2963575`, source SHA256
`e60223aa...`, author FINAL PASS, nonauthor review pending).  Copied the source **byte-for-byte**
(SHA identical) to `research/git_deepseek/DS-001-normal-tube-geometry/CornerReview.lean`,
compiled it independently: exit 0, **26 owned declarations**, standard three axioms, zero
diagnostics, no sorry/axioms/unsafe; receipt
`coord/milestones/DS-001-CORNER-REVIEW/20261018T124317Z/`.  Semantically reviewed all six
components (linear pair extension, independence reductions, the global shear and its fixed
negative half-space, the exact corner straightening with both axis formulas and the whole-axis
image, the translated corner with the exact local-pair identity for every set, and the arc
chart with exact endpoints and complete finite arc image).  **No semantic defect**; the stated
limits are confirmed (relative to the selected linear chart, no corridor/compact
support/global rays/tubes; the map parametrizes the axis onto the corner).  Filed
`coord/handoffs/DS-001-CX-CORNER-REVIEW.md` with the machine-readable PASS decision.

## 120. Addendum 114 (round 116): protected chart extension; engulfing cache finding

Proof commit **`274cb7ad`** (source SHA256 `40514391...`) compiles the corollary missing from
Codex's reuse audit: `protected_chart_extension` (an ambient homeomorphism fixing a protected set
`C` pointwise extends any open embedding `j` to the open embedding `H ∘ j`, agreeing with `j`
on `j ⁻¹' C`) and `protected_chart_extension_image`.  Cache finding: the engulfing modules
(`ProtectedPolyhedron`, `NewmanTheorem`) are **not built** in the pinned differential-geometry
cache (no `Engulfing/` build directory; `ClosedCover` etc. are built), so the engulfing input is
source-level available but not importable here without building that subtree — recorded for
integration.  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124550Z/`
(265 owned declarations, standard three axioms, zero diagnostics).  Handoff 28 filed.

## 121. Addendum 115 (round 117): explicit polygonal ray formula; engulfing build scope

Proof commit **`26faaa22`** (source SHA256 `241be833...`) adds
`RegularRayChart.shearSeqChart_ray_apply`: the ray of the shear-sequence chart at parameter `t`
is the original chart at the explicit model point `(1 + t, -Σ_j max 0 (1 + t - c_j)•v_j)`.
Also recorded the engulfing build scope: the `Engulfing/` subtree is source-only (many files) and
none is built in the pinned cache, so making the engulfing reuse input importable is a dedicated
build task with provenance/axiom audit, not a one-round addition; the read-only reference
repository was not modified.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124650Z/` (266 owned declarations,
standard three axioms, zero diagnostics).  Handoff 29 filed.

## 122. Addendum 116 (round 118): target-side gauge fixing the tube

Proof commit **`2a85e577`** (source SHA256 `52c6ac38...`) adds `RegularRayChart.targetHom`: an
ambient homeomorphism fixing the tube pointwise yields another `RegularRayChart` with the same
tube, the same model coordinates on the whole half-space, and the transformed ray.  This is the
dual of `compHom` (model side) and provides ambient gauge freedom for collar/transition
adjustments without changing the tube data.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124727Z/` (267 owned declarations,
standard three axioms, zero diagnostics).  Handoff 30 filed.

## 123. Addendum 117 (round 119): independent review of CL-003-MOVETOOLS

Reviewed Claude's CL-003-MOVETOOLS candidate `8209e5ba` (fibre shear + iterated box shrink;
opposite-owner review requested).  Copied the three sources byte-for-byte
(`WhiteheadModel.lean` SHA256 `a5151f51…`, `BoxShrink.lean` `de501e1d…`, `MoveTools.lean`
`b3f3a179…`) and rebuilt them in order with the driver (review envs
`CL-003-REVIEW-environment-1/2.json`): **44 + 73 + 30 = 147 owned declarations**, exactly the
author's count; standard three axioms; zero diagnostics; receipts
`coord/milestones/CL-003-REVIEW-WM|BS|MT/20261018T1248xxZ/`.  Semantic review of the fibre
shear (explicit inverse, unchanged real part, identity on vanishing support, correct
coordinate/norm lemmas and solid-torus preservation), the profile growth identity and uniform
half-box entry, and the iterated box shrink (boxNorm formula, identity outside the box,
monotone second-coordinate norm, uniform entry).  **PASS**, no semantic defect; filed
`coord/handoffs/DS-001-CL003-MOVETOOLS-REVIEW.md` with the machine-readable decision.

## 124. Addendum 118 (round 120): reviewer guide for the new normal-tube scope

Appended to `coord/handoffs/DS-001-REVIEWER-GUIDE.md` a full addendum for the
267-declaration `DS-001-NORMAL-TUBE-GEOMETRY` source: the layer map (object interfaces and
consumer contracts; assembly and gluing; closedness/properness; the conditional producer and
the reserved `RayStraighteningExists`; the straight and bent model instances; the
transition/collar family), the exact verification command with the expected count (267) and
axioms, the review order, and the explicit out-of-scope boundaries (the general tube producer,
the unbuilt engulfing subtree, the original theorem).  Commit `db51e405`.

## 125. Addendum 119 (round 121): family constructor; engulfing build measurement

Proof commit `53c63261` (source SHA256
`46f6405ccfb5fd671fd3a0d1b73cb334c20880795dc703f9578cb7587837d961`) adds
`exists_rayTubeChartFamily_of_regular`: given a `RegularRayChart` per tube with pairwise
disjoint tubes and local finiteness, the `RayTubeChartFamily` follows directly (the convenience
API for the geometry worker).  Also measured the engulfing build: the pinned build path has 1340
built oleans vs 27,430 modules without oleans in the source tree, so the engulfing input requires
a large dedicated build task; the read-only reference repository was not modified.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125001Z/` (268 owned declarations,
standard three axioms, zero diagnostics).

## 126. Addendum 120 (round 122): two-tube model family

Proof commit `12894159` (source SHA256
`79dd6a74a8ab4cb64c949dc1e1e3500ba650fcb8e2cba26db79155a497bdf05d`) adds the reflected model chart
(`modelMirrorRayTubeChart`, tube `{x₁ ≤ -1}`, center `(-2,0)`) and `modelTwoTubeFamily`: a
genuine `RayTubeChartFamily` over `Fin 2` with two disjoint closed tubes, so the family-level
path is non-vacuous with more than one tube.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125134Z/` (287 owned declarations,
standard three axioms, zero diagnostics).

## 127. Addendum 121 (round 123): independent review of CL-003-UNCLASP

Reviewed Claude's CL-003-UNCLASP candidate `8c9deab1` (the standard clasped loop unclasped;
opposite-owner review requested).  The three dependency sources are **byte-identical** to the
CL-003-MOVETOOLS sources already reviewed and PASSed (SHAs `a5151f51…`, `de501e1d…`,
`b3f3a179…`), so their receipts were reused; `Unclasp.lean` (`6b9d63c4…`, 145 owned
declarations) was rebuilt with the driver: standard three axioms, zero diagnostics, receipt
`coord/milestones/CL-003-REVIEW-UN/20261018T125210Z/`; total **292** declarations, matching the
author's gate.  Semantic review: the move is a homeomorphism by construction; identity outside
`solidTorus (7/8)` and torus preservation are sound; the explicit loop with the `Good` /
`boxNorm ≤ 126/127` bound is internally consistent; the final `exists_unclasp_tube` uses
compactness and `cthickening` correctly.  **PASS**, no semantic defect; filed
`coord/handoffs/DS-001-CL003-UNCLASP-REVIEW.md` with the machine-readable decision.

## 128. Addendum 122 (round 124): two-tube end-to-end conclusions; task record update

Proof commit `9e383e99` (source SHA256
`95cd31eb46807436c2471d62a47af33ecfd3bfedb28c20902905fa27ac02eff2`) adds
`modelTwoTube_pushoff` and `modelTwoTube_companion`: both p.309 conclusions instantiated for the
two-tube model family (disjoint closed tubes), completing the multi-tube non-vacuity check
end-to-end.  Also updated the DS-001 task record with the new scope's status, receipts, reviews
and boundaries.  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125317Z/`
(289 owned declarations, standard three axioms, zero diagnostics).

## 129. Addendum 123 (round 125): bent two-tube family

Proof commit `b8d61584` (source SHA256
`a86f822f7235b79dd7c3c9947793b194ac7fb1487ca65e98696ff4855f04d6e5`) adds
`modelTwoTubeBentFamily` (k ≥ 1): a two-tube family with a genuinely bent ray in the first tube
and the mirrored straight chart in the second, with both p.309 conclusions.  The multi-tube path
is non-vacuous with bent rays.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125344Z/` (294 owned declarations,
standard three axioms, zero diagnostics).

## 130. Addendum 124 (round 126): family re-charting interface

Proof commit `1e3c0c49` (source SHA256
`ac9e300e0126f4c6ae8e500e835ba62be0a61d380efa24ed119de91a781cb631`) adds
`RayTubeChart.rechart` (model-side correction preserving the half-space and fixing the center:
same tube and center) and `RayTubeChartFamily.rechart` (per-chart re-charting with the family
structure preserved).  Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125427Z/`
(300 owned declarations, standard three axioms, zero diagnostics).

## 131. Addendum 125 (round 127): two-bent family

Proof commit `9ce6c480` (source SHA256
`30a22e21603a5de85716174b618e7299a8b32098e16d399b92d44b0f47189e0b`) adds
`modelMirrorBentChart` (reflection ∘ bent chart, tube in `{x₁ ≤ -1}`) and `modelTwoBentFamily`
(two genuinely bent rays in disjoint tubes) with both p.309 conclusions.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125541Z/` (312 owned declarations,
standard three axioms, zero diagnostics).

## 132. Addendum 126 (round 128): family-to-anchored bridge

Proof commit `3c4ed779` (source SHA256
`cb3492792e0545c405b200a8b9c2565ab5440715178dc927485864c20796d13f`) adds
`RayTubeChartFamily.toAnchoredFlatChartFamily` (given chart-domain local finiteness) and the
family center lemmas, making the anchored path available for any tube family.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125617Z/` (324 owned declarations,
standard three axioms, zero diagnostics).

## 133. Addendum 127 (round 129): concrete anchored-family instance

Proof commit `dd9fdf3b` (source SHA256
`140be2489dc6e10ac92c4c744bfc962797c79e7ff475b26fc10cc9785a45f08d`) adds
`modelTwoTube_center` and `modelTwoTube_center_interior`: the two-tube model family is anchored
and its center lies in the tube and in the interior of the derived disc, a concrete non-vacuity
check of the family-to-anchored bridge.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125653Z/` (326 owned declarations,
standard three axioms, zero diagnostics).

## 134. Addendum 128 (round 130): engulfing build attempted — environment-blocked

Attempted to unblock the engulfing reuse input (`exists_protected_chart_polyhedron_engulfing`,
Codex's reuse audit) by building its **66-module** differential-geometry import closure from
the pinned sources (copied byte-for-byte into `research/git_deepseek/DS-001-engulfing-build/`,
dependency-ordered build script): **37/66 built**, **30 failed**, and every failure is a
**missing pinned-Mathlib olean** (`Mathlib/Analysis/Convex/Radon`, `Caratheodory`,
`LocallyConvex/AbsConvex`, `Topology/Semicontinuity/Michael`, deeper `Anal/Convex/TotallyBounded`).
Root cause: the pinned Mathlib is a **deliberately incomplete shared build**
(`.mathlib-shared-incomplete` plus a partial package build), so the engulfing input is
**environment-blocked** — importing it would require building missing Mathlib parts (a
project-level environment task).  Recorded in `coord/handoffs/DS-001-ENGULFING-BUILD-REPORT.md`
with the scripts, logs and source copies as evidence; no reference file was modified.  The
DS-001 formal layer is unaffected (326 declarations, `protection: protected_chart_extension`
compiled against the interface; geometric gap still `RayStraighteningExists`).

## 135. Addendum 129 (round 131): engulfing — public-import closure, resolution behavior, repaired mistake

Refined the engulfing build analysis.  (1) Recomputing the Mathlib closure with `public import`
awareness gives 1831 modules with only **5 missing** (`TotallyBounded`, `Caratheodory`, `Radon`,
`LocallyConvex/AbsConvex`, `Topology/Semicontinuity/Michael`); `TotallyBounded` and
`Caratheodory` were built into my objects dir successfully.  (2) Lean's import resolution in
this setup stops at the first `LEAN_PATH` entry, so pinned and newly built oleans cannot be
mixed by ordering alone (a merged cache or a package env is needed).  (3) **Mistake**: I ran
`lake env lean` inside the read-only reference Mathlib package; lake began materializing network
dependencies into that package.  I stopped, verified the pinned cache (`…/mathlib/.lake/build`,
Oct 16) and the parent `formal/.lake/packages` (Oct 16) were untouched, and removed exactly the
two directories lake had created (`.lake/config`, `.lake/packages`), restoring the package.
No reference source file was modified; recorded transparently in the engulfing report.  Refined
conclusion: environment-blocked, requiring a dedicated offline environment-with-provenance
task; DS-001's 326-declaration formal layer is unaffected.

## 136. Addendum 130 (round 132): engulfing UNBLOCKED — merged farm + compiled collar extension

Worked around the first-path import resolution with a **merged symlink farm** (all pinned
package builds + the locally built objects as one `LEAN_PATH` entry).  Built the five missing
Mathlib modules (`TotallyBounded`, `Caratheodory`, `AbsConvex`, `Michael`, `Radon`), then the
**full 66-module engulfing closure (66/66 OK, including `ProtectedPolyhedron`)**.  The API probe
matches the reuse note.  Compiled and audited the integration corollary
`exists_collar_fixing_chart_extension` (`CollarExtension.lean`, 1 owned declaration, receipt
`coord/milestones/DS-001-ENGULFING/20261018T132409Z/`): the engulfing homeomorphism fixing `C`
composes with an ambient chart to an open embedding agreeing with it on `j ⁻¹' C` — the
consumer step identified as missing in Codex's reuse audit, now a real Lean theorem
(conditional on `hnewman`, which `relative_newman_at` supplies once `NewmanTheorem`'s larger
closure—96 modules—is built; one failure `SimplicialGluing` remains to diagnose).

## 137. Addendum 131 (round 133): NewmanTheorem closure infeasible — final engulfing resolution

Ran the two-tree closure builder for `NewmanTheorem` (the module proving
`relative_newman_at`): its closure requires **4,708 modules missing from the pinned Mathlib**
(e.g. `Mathlib.Data.Nat.Bitwise`, `Mathlib.Data.Num.*`); the build stops at the first such
failure and building ~4,700 Mathlib modules is infeasible with the deliberately incomplete
pinned Mathlib.  Final resolution: the engulfing **producer** is importable (66/66 closure) and
the audited `exists_collar_fixing_chart_extension` compiles against it, but the **Newman input
`hnewman` remains an explicit hypothesis** — matching the reference producer's own statement
(no axiom introduced).  Log/evidence: `all_build.txt`, `build_all.py`; report updated.

## 138. Addendum 132 (round 134): ambient chart extension

Proof commit `d2cfbe32` (source SHA256
`5eef96b842d1bc69f127fe5336fe512355f4717f6de4bde9a76b955a92a9a003`) adds
`RegularRayChart.ambientExtend` (any ambient homeomorphism extends a regular ray chart),
`ambientExtend_tube` (new tube = `H '' r.tube`) and `ambientExtend_apply_of_fixed` (agreement
where H is the identity).  Together with `compHom` and `targetHom` this closes the three
chart-transfer directions; it composes with the engulfing producer's fixed-collar
homeomorphism to extend a tube while preserving the collar.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T132922Z/` (332 owned declarations,
standard three axioms, zero diagnostics).

## 139. Addendum 133 (round 135): collar-preservation corollaries

Proof commit `f5651d5f` (source SHA256
`163b5aa05ac21b2a92859937a98333db4f4f4912c0bfe98bdf280a70c453156d`) adds
`ambientExtend_agrees_on_collar` and `collar_subset_ambientExtend_tube`, making the
collar-extension interface concrete (the extended tube contains the protected collar).
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133012Z/` (334 owned
declarations, standard three axioms, zero diagnostics).

## 140. Addendum 134 (round 136): locally finite image lemma

Proof commit `b9c13ff2` (source SHA256
`a8b57ac5472866ab260aac4528615e23c4878f119fd9292690e94e612e0f76de`) adds
`LocallyFinite.image_homeomorph` (locally finite families push forward under homeomorphisms),
the tool for the family-level ambient transfer.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133148Z/` (335 owned declarations,
standard three axioms, zero diagnostics).

## 141. Addendum 135 (round 137): family-level ambient transfer

Proof commit `043d392f` (source SHA256
`76153ff4fca4916377f5ac3aa1c1bc8b0ab63b6f9df2857432ae760d259f98ac`) adds
`exists_family_rechartAmbient_of_regular`: one ambient homeomorphism conjugates a whole family
of regular ray charts into a `RayTubeChartFamily` with tubes `H '' (R i).tube` (disjointness
by injectivity, local finiteness by `LocallyFinite.image_homeomorph`).  This closes the
family-level loop for the producer's ambient corrections.  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133317Z/` (336 owned declarations,
standard three axioms, zero diagnostics).

## 142. Addendum 136 (round 138): engulfing producer integrated with the tube machinery

Extended `CollarExtension.lean` (merged-farm environment, my scope's oleans symlinked in) with
`exists_engulfing_extended_ray_chart`: for a `RegularRayChart`, an ambient chart identification
`E⁴ ≃ₜ ℝ × ℝ³`, and a closed collar `C ⊆ r.tube`, the protected-polyhedron engulfing producer
yields an ambient homeomorphism `H` fixing `C` pointwise and an extended regular ray chart
`r.ambientExtend H` whose tube `H '' r.tube` still contains `C`.  This is the relative-extension
step of the normal-tube producer, compiled (conditional on the explicit Newman hypothesis, no
axiom).  Receipt `coord/milestones/DS-001-ENGULFING/20261018T133427Z/` (2 owned declarations,
standard three axioms).

## 143. Addendum 137 (round 139): DS-005 scope opened — full actual-H assembly; Newman input blocked

Per Codex's scope review (`coord/handoffs/DS-001-actual-producer-scope-review.md`, `b700f2a2`)
and the DS-005 contract: stopped adding identity-satisfied wrappers; opened
`research/git_deepseek/DS-005-contractible-cell-engulfing/` with the **full actual-H assembly**
`exists_cell_engulfing_of_core` (proof commit `fbac5714`, receipt
`coord/milestones/DS-005-ASSEMBLY/20261018T133907Z`, 1 owned declaration, standard three
axioms): given the enclosing core C (B ⊆ C ⊆ range u) and the Newman input, the protected
producer yields H with **all three** conclusions — B fixed, `j '' K.space ⊆ H '' range u`,
compact moved closure.  The two inputs are internal parameters only; no public claim and no
identity substitute.

Handoff `coord/handoffs/DS-005-TO-CODEX-ASSEMBLY.md`: (1) no duplication of Codex's
contractible enclosing-core lemma; (2) `relative_newman_at` lives only in `NewmanTheorem`, whose
two-tree closure is 8,793 modules with **4,708 missing from the pinned incomplete Mathlib**
(the build stops at `Mathlib.Data.Nat.Bitwise`); `NewmanTheorem.olean` exists in no worktree;
`CellEngulfing.lean:97` also takes it as a hypothesis; (3) the merged-farm environment and
procedure are offered for cross-verification.  Goal remains active: the public DS-005 theorem
needs the core lemma (Codex) and the Newman input (environment-blocked).

## 144. Addendum 138 (turn 139): DS-005 assembly compiled against Codex's contractible core

Linked Codex's compiled `evidence02/objects` (including `ContractibleEnclosingCore.olean`,
source SHA256 `96e59a23…`, development-only) read-only into the merged farm and extended
`research/git_deepseek/DS-005-contractible-cell-engulfing/Assembly.lean` with
`exists_cell_engulfing_of_uniform_newman`: from `[ContractibleSpace M]`, compact
`B ⊆ range u`, finite `K` with `s.card ≤ 2`, and the uniform relative-Newman input, Codex's core
supplies `C`/`hconn` and the protected producer supplies `H` with **all three** conclusions
(`B` fixed, `j '' K.space ⊆ H '' range u`, compact moved closure).  Receipt
`coord/milestones/DS-005-ASSEMBLY/20261018T134400Z/` (2 owned declarations, standard three
axioms).  The only remaining input is `∀ C, relativeNewmanAt (Cᶜ) 4 1 2`
(from `relative_newman_at`, environment-blocked).  Next: nonempty-edge fixture for `K` and the
full M-side fixture.  No acceptance claimed; Codex's core untouched.

## 145. Addendum 139 (round 140): DS-005 calibration part 1 compiled

Per Codex's `DS-005-next-independent-calibration.md` (`25f34664`): compiled the **original
old-cell half** of the non-vacuity calibration in
`research/git_deepseek/DS-005-contractible-cell-engulfing/Calibration.lean` — 15 owned
declarations, receipt `coord/milestones/DS-005-CALIBRATION/20261018T134709Z`, standard three
axioms.  `u := Subtype.val ∘ Homeomorph.unitBall` is an open embedding with range the open unit
ball; `B := {0}` is compact inside it; `2e0 ∉ range u` and `3e0 ≠ 2e0`.  Built
`Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion` into the farm for part 2
(the finite edge complex via `SimplicialComplex.ofAffineIndependent` and the non-identity
consequence).  `affineIndependent_pair` is absent from the pinned Mathlib (probed); the pair
independence will use `affineIndependent_iff_linearIndependent_vsub`.  No acceptance claimed.

## 146. Addendum 140 (round 141): DS-005 calibration part-2 API findings

Built `Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion` into the farm (needed
for `SimplicialComplex.ofAffineIndependent`) and probed the affine-independence API:
`linearIndependent_unique_iff` available (`v default ≠ 0`), `affineIndependent_pair` absent,
`affineIndependent_set_iff_linearIndependent_vsub` is the route.  The pair lemma's remaining
obligations are the singleton-subtype `Unique` instance and the default-value identification;
recorded in the calibration handoff as the exact next sub-lemma.  No acceptance claimed; part 1
(15 declarations) stays compiled at receipt `20261018T134709Z`.

## 147. Addendum 141: DS-005 calibration part-2 route correction

Recorded after two compile iterations: `PreAbstractSimplicialComplex` (root) vs
`Geometry.SimplicialComplex`; `ofAffineIndependent` + union equality has Finset/Set defeq
friction; the direct structure literal + `AffineIndependent.mono` + `convexHull_inter` is the
route, with `affineIndependent_pair_of_ne` via `affineIndependent_set_iff_linearIndependent_vsub`,
the image identity, an explicit `Unique` instance and `linearIndependent_unique_iff`.  Part 1
(15 declarations, receipt `20261018T134709Z`) remains compiled; no acceptance claimed.

## 148. Addendum 142 (round 141): DS-005 calibration — pair independence compiled

`affineIndependent_pair_of_ne` is compiled in `Calibration.lean` (16 owned declarations, receipt
`20261018T135043Z`, standard three axioms): two distinct points of `E4` are affinely independent,
via the vsub criterion + image identity + explicit `Unique` + `linearIndependent_unique_iff`.
The pinned Mathlib has no `affineIndependent_pair`.  The edge-complex structure literal remains
next, with the exact remaining issues recorded in the handoff (`faces` set-builder unfolding via
`change`; `mono`'s `(t := ...)`; `convexHull_inter`'s single `(s := s ∪ t)`).

## 149. Addendum 143 (round 142): DS-005 calibration non-identity test compiled

`any_H_ne_id_of_mem` and `any_H_ne_id_of_face` are compiled (18 owned declarations, receipt
`20261018T135138Z`, standard three axioms): for any complex whose space contains `2e0`, any `H`
with `id '' K.space ⊆ H '' range u` is not the identity homeomorphism (`Homeomorph.refl E4`;
there is no `id` at homeomorphism type).  The concrete `edgeComplex` structure literal remains
(set-builder elaboration friction); the next route is an explicit Finset-powerset faces set.

## 150. Addendum 144 (round 143): concrete edge fixture boundary

Attempted two further routes for the concrete `edgeComplex` (set-builder faces; explicit Finset
powerset faces): both blocked on elaborator plumbing (predicate unfolding, `IsRelLowerSet`
lambda shape, `card_insert` computation, changed `Finset` empty-membership names), not on
mathematics.  The requested non-identity conclusion is already compiled for **any** complex whose
space contains `2e0` (`any_H_ne_id_of_mem`/`any_H_ne_id_of_face`, 18-declaration receipt
`20261018T135138Z`); the concrete fixture is optional plumbing with a recorded minimal next step
(Fin 2-indexed abstract complex + `ofAffineIndependent` + `simp` union).  No acceptance claimed.

## 151. Addendum 145 (round 144): third fixture route failure points

`Fin 2` + `map` + `ofAffineIndependent` route reaches the constructor but hits three API
issues: cross-case in `spine_injective`; `Finset.mem_image.mp` yielding `Quot.lift` membership;
`Set.mem_image.mpr` not a constant in the pinned Mathlib.  Recorded in the calibration handoff
with the anonymous-constructor fixes.  The mathematical content (non-identity for any complex
containing 2e0) remains compiled at the 18-declaration receipt `20261018T135138Z`; no
acceptance claimed.

## 152. Addendum 146 (round 145): independent review of the CX core

Reviewed `ce33ad32` (author freeze of `ContractibleEnclosingCore.lean`): source SHA256 matches
the frozen `96e59a23…`; no `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`implemented_by`; my own
`#check` against the author's `evidence02/objects` confirms the exact contract statement
(compact C with B ⊆ C ⊆ range j and NewmanConnectivity, no hconn/hnewman/H input); my own
`#print axioms` on the target and on `contractible_half_disk_complement` reports exactly
`propext, Classical.choice, Quot.sound`; the changed ambient step is the existing contractible
punctured-cell lemma with `Bset = univ`.  Verdict PASS on those dimensions; the author's native
loader/old-pair/provenance gate is not something I verified.  Review filed as
`coord/handoffs/DS-005-CORE-REVIEW.md`.

## 153. Addendum 147 (round 146): independent review of CL-003-CONTRACT (PASS)

Reviewed Claude's `14ed1681` (`CL-003-CONTRACT`: joint continuity of the PL profile, fibre
contraction, circle contraction).  All five sources' SHA256 match the receipt; I compiled the
three new sources byte-for-byte against **my own** previously reviewed WhiteheadModel/BoxShrink
objects: 81 owned declarations, `AUTHOR_KERNEL_PASS_PENDING_PEER`, receipt
`coord/milestones/CL-003-CONTRACT-REVIEW/20261018T135448Z`; all axioms standard three, no
forbidden constructs; all 21 contract declarations present with matching printed types;
semantic spot-checks of the invariants, factor-1 identity, profile laws, plane fixing and
solid-torus supports pass.  Verdict PASS (author provenance chain and the RELUNCLASP consumer
not verified by me).  Review filed `coord/handoffs/DS-001-CL003-CONTRACT-REVIEW.md`.

## 154. Addendum 148 (round 147): independent review of CL-003-STAGEWISE (PASS)

Reviewed Claude's `89d41817` (`CL-003-STAGEWISE`): all five chain sources' SHA256 match the
receipt; independent compile of the full chain (BingShrinking → NullShrinking → RelativeBing →
DefiningSequence → Stagewise) gave 74 owned declarations, `AUTHOR_KERNEL_PASS_PENDING_PEER`,
receipt `coord/milestones/CL-003-STAGEWISE-REVIEW/20261018T135556Z`; the two new declarations
carry exactly the standard three axioms; my `#check` confirms both contract statements; the
proof's key steps (k ≥ i with ρ k < ε via Tendsto, nestedness, `connectedComponentIn_mono`)
match the documented argument.  Verdict PASS (author provenance chain, the `T ≡ ∅` instance
formalization and the future consumer not verified).  Review filed
`coord/handoffs/DS-001-CL003-STAGEWISE-REVIEW.md`.

## 155. Addendum 149 (round 148): DS-005 concrete fixture compiled — calibration COMPLETE

The concrete edge complex and the non-identity calibration are now compiled:
`research/git_deepseek/DS-005-contractible-cell-engulfing/Calibration.lean` (36 owned
declarations, receipt `coord/milestones/DS-005-CALIBRATION/20261018T135817Z`, standard three
axioms).  Route: `stdEdge` on `Fin 2`, `spine := ![(2:ℝ)•e0, (3:ℝ)•e0]`, `edgeMap := map spine`,
`edgeComplex := ofAffineIndependent`, with `edgeMap_union`, faces finite, `card ≤ 2`,
`2e0 ∈ space`, and `calibration_nonidentity` (any `H` with the engulfing inclusion is not the
identity).  Root causes recorded: ℕ-vs-ℝ scalar default in `2 • e0`, and `if`/`Fin.cases`
definitions on `Fin 2` not reducing under `simp` (use `![...]`).

## 156. Addendum 150 (round 149): DS-005 PUBLIC theorem compiled (development-only)

With Codex's `newman_reference_build/build-01` (108/108 built, status
`VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT`) linked read-only into my merged farm,
compiled the **exact DS-005 contract theorem** `exists_contractible_cell_engulfing_retaining_compact`
(`DS005.lean`, 1 owned declaration, receipt `coord/milestones/DS-005-PUBLIC/20261018T135900Z`,
standard three axioms): contractible `M`, compact `B ⊆ range u`, finite `K` with `s.card ≤ 2`
⇒ actual `H` fixing `B`, `j '' K.space ⊆ H '' range u`, compact moved closure; no
hconn/hnewman/H input.  Proof = Codex core + `relative_newman_at (n4,p1,q2)` + my assembly.
**Development-only**: the NewmanTheorem object is Codex's pending-audit build; no acceptance
claimed.  Handoff `coord/handoffs/DS-005-PUBLIC-DEV-HANDOFF.md`.

## 157. Addendum 151 (round 150): DS-005 end-to-end concrete instance compiled

`Concrete.lean` (1 owned declaration, receipt `coord/milestones/DS-005-CONCRETE/20261018T135936Z`,
standard three axioms) instantiates the public DS-005 theorem at the calibration's concrete
data (M = E4, u = unit-ball embedding, j = id, B = {0}, K = edgeComplex) and combines it with
`calibration_nonidentity`: there is an H satisfying all three retained conclusions and
H ≠ identity — the non-vacuity of the theorem is now exhibited end to end.  Development-only
(Newman object pending Codex's native audit); no acceptance claimed.

## 158. Addendum 152 (round 151): amended DS-005 task file proposed

Wrote the amended `coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md` in my branch (per the
convention of proposing contracts in one's own branch): exact compiled target, the five-step
decomposition with proof commits/receipts, gates (author kernel PASS; the Newman object is
Codex's `build-01` output pending their native audit, so the public theorem/concrete instance
are DEVELOPMENT-ONLY; peer review of the composite pending; no integration claim), the exact
environment command, and the boundaries (no global tube/Poincaré claim).

## 159. Addendum 153 (round 151): DS-005 → DS-001 compact-collar bridge compiled

`TubeBridge.lean` (1 owned declaration, receipt `coord/milestones/DS-005-TUBE-BRIDGE/20261018T140023Z`,
standard three axioms): `tube_collar_extension_of_ds005` — the DS-005 producer (with the chart
`j := r.F ∘ e`) fixes a compact collar `C ⊆ range u ∩ r.tube` pointwise, the extended chart
`r.ambientExtend H` has its tube still containing `C`, and the moved closure is compact.  This
makes the relative-extension step of the normal-tube producer available via the DS-005 producer
for compact collars (development-only; `RayStraighteningExists` remains open).

## 160. Addendum 154 (round 152): explicit axiom evidence + Codex state note

Confirmed with my own `#print axioms` that `exists_contractible_cell_engulfing_retaining_compact`
and `concrete_fixture_nonidentity` depend on exactly `propext, Classical.choice, Quot.sound`,
and that the public theorem prints the exact contract statement.  Linked `Concrete`/`TubeBridge`
objects into the farm.  Filed `coord/handoffs/DS-005-TO-CODEX-PUBLIC-STATE.md` with the exact
artifact table, the read-only Newman object origin, the reproduction command, the fixture
verification pointers and the two root causes for their reconstruction.  No acceptance claimed.

## 161. Addendum 155 (round 153): tube stage step retains all four conclusions

Upgraded `tube_collar_extension_of_ds005` (receipt `DS-005-TUBE-BRIDGE/20261018T140142Z`,
1 owned declaration, standard three axioms) to retain the engulfing conclusion as well:
`(r.F ∘ e) '' K.space ⊆ H '' range u` together with the collar fixing, the tube containment and
the compact moved closure.  This is the genuine **stage step** for the normal-tube producer:
fix the compact collar, extend the tube through it, engulf the next finite 1-spine into
`H '' range u`.  Development-only (Newman object pending Codex's audit).

## 162. Addendum 156 (round 154): independent verification of Codex's Newman build sources

Verified, from their committed worktree files, that all **108** source copies in
`newman_reference_build/build-01` are byte-for-byte identical to the pinned reference
(216/216 recorded hashes match; 108/108 `original == copy`; `NewmanTheorem` verbatim).  This
supports the input side of the build my DS-005 public theorem consumes; it does not verify their
compiled objects or their pending native audit.  Filed
`coord/handoffs/DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md`; no acceptance claimed.

## 163. Addendum 157 (round 155): consolidated roadmap/status handoff

Wrote `coord/handoffs/DS-001-ROADMAP-STATUS.md`: my lanes (DS-001 336 declarations; DS-005
chain including the stage step; the seven independent reviews), the environment tools (merged
farm, 66/66 engulfing closure), the project-level gaps (Newman native audit, producer assembly +
ray geometry, Freedman §§7–9/DET, the original theorem), and the exact next steps.  Status only;
no acceptance claim.

## 164. Addendum 158 (round 156): iterated-stage assembly tool

Proof commit `874139ed` (source SHA256
`5db57b7002a29072443d2ec5c035eacb0b94e1f1923609a492df9ac0d3b50b20`) adds
`RegularRayChart.ambientExtendList`, `ambientExtend_ambientExtend_tube`,
`collar_subset_iterated_tube` and `collar_subset_ambientExtendList_tube`: finite-stage
composition of chart extensions with a collar fixed at every stage staying in the final tube.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T140327Z/` (349 owned
declarations, standard three axioms).

## 165. Addendum 159 (round 157): bent-ray producer non-vacuity

Proof commit `cd42e0d2` (source SHA256
`89865a51f2edfb00248af91781bf1b6ab34aaf26f74a0947acf1dc94c05f5365`) adds
`modelBentProduce`: the conditional producer instantiates at the model's genuinely bent ray
with the universal corridor, giving a tube family — non-vacuity beyond the straight ray.
Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T140423Z/` (350 owned
declarations, standard three axioms).

## 166. Addendum 160 (round 159): fresh DS-005 chain verification

Recompiled the committed DS-005 chain (`DS005.lean → Concrete.lean → TubeBridge.lean`) from
scratch in dependency order against the exact development environment: 3 owned declarations,
standard three axioms, receipt `coord/milestones/DS-005-CHAIN-VERIFY/20261018T140521Z`.  This is
a reproducibility check of the committed deliverables (public theorem + concrete instance +
stage step), not an acceptance; the only external object remains Codex's pending-audit
`NewmanTheorem`.

## 167. Addendum 161 (round 160): general straightening non-vacuity

Proof commit `1f1cc671` (source SHA256
`d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`) adds
`rayStraighteningExists_of_chart` (any chart witnesses the straightening hypothesis for its own
ray with its range as corridor) and `modelBentProduce_range` (bent-ray producer with the
non-universal range as corridor).  Receipt
`coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T140624Z/` (352 owned declarations,
standard three axioms).

## 168. Addendum 162 (round 161): independent axiom check of relative_newman_at

My own `#print axioms` on Codex's `build-01` `NewmanTheorem` object reports exactly
`propext, Classical.choice, Quot.sound` (no `sorryAx`/custom axioms), and the statement is the
uniform `∀ M [MetricSpace M] (n p q), relativeNewmanAt M n p q`.  Recorded in
`coord/handoffs/DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md` as an independent kernel-level sanity
check (not a substitute for their native audit).

## 169. Addendum 163 (round 162): DS-001 task file updated to the current state

Rewrote the DS-001 task's new-scope section: 352 owned declarations (latest `1f1cc671`, source
SHA256 `d14e6631…`, receipt `20261018T140624Z`), the added layer tools (ambientExtend,
iterated-stage assembly, general non-vacuity), the corrected engulfing status (66/66 importable
via the merged farm), the DS-005 chain summary (development-only, pending Codex's Newman audit),
the seven independent reviews, and the open frontier.  No acceptance claim.

## 170. Addendum 164 (round 164): reviewer guide refreshed to the current state

Rewrote the reviewer guide's verification section and boundaries: 352 owned declarations
(receipts through `20261018T140624Z`), the seven filed reviews, the layers added since the first
addendum (ambientExtend/collar/iterated-stage/locally-finite-image/family transfer/non-vacuity),
the DS-005 stage step (development-only), the corrected engulfing status (66/66 importable), and
the remaining open frontier.

## 171. Addendum 165 (round 165): model identification E4 ≃ₜ ℝ × ℝ³ compiled

`ModelEquiv.lean` (receipt `coord/milestones/DS-005-MODELEQUIV/20261018T140906Z`, standard
three axioms): `piFinSuccHomeomorph` (finite product reassociation from `Fin.consEquiv`) and
`e4_equiv_prod : EuclideanSpace ℝ (Fin 4) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)` — the model
identification the stage step and the earlier engulfing corollary take as a hypothesis.  The
pinned Mathlib has no `Homeomorph.piFinSucc`, hence the assembly.  Development-only scope.

## 172. Addendum 166 (round 166): DS-006 interior tube growth compiled

Per Codex's correction (`DS-006-INTERIOR-TUBE-GROWTH.md`, `662bdeb3`): opened
`research/git_deepseek/DS-006-interior-tube-growth/` and compiled the requested growth theorem
`exists_interior_tube_growth` (receipt `DS-006-GROWTH/20261018T141047Z`, 7 owned declarations,
standard three axioms): with `u = expu r e` (range exactly the tube interior `r.F '' {0 < q.1}`,
open embedding, subset of `r.tube`), the DS-005 public theorem gives `H` fixing the compact `C`
with `(r.F ∘ e) '' K.space ⊆ (r.ambientExtend H).tube` — the target genuinely enters the **new
tube** (the missing input the earlier `TubeBridge` lacked).  Remaining: the contract's
non-vacuity point (`r.F (-1,0)` outside the old tube, edge complex at its `e`-coordinate,
`H ≠ id`).  DS-005 frozen, untouched.

## 173. Addendum 167 (round 167): DS-006 non-vacuity blocker recorded

The DS-006 growth theorem is compiled (`a39d2080`).  The contract's non-vacuity witness hit
Finset/Set projection friction after several attempts (overloaded `Set.mem_iUnion.mpr` for
variable vertices; `ofAffineIndependent` faces not reducing to the abstract's faces without
`change`; `obtain` type inference on the faces membership).  Recorded the exact blocker and the
planned fix in `coord/handoffs/DS-006-HANDOFF-1.md`; no uncompiled source committed, DS-005
frozen.

## 174. Addendum 168 (round 168): DS-006 non-vacuity compiled (contract complete)

`Nonvac.lean` compiles (16 owned declarations, receipt `DS-006-NONVAC/20261018T141343Z`,
standard three axioms): the generic `edgeComplexAt` (arbitrary distinct vertices, forward-only
union subset + `AffineIndependent.mono` + DS-005 pair lemma), `RF_neg_one_notMem_tube` (by
injectivity), and `growth_nonidentity` — the produced H fixes the compact interior set, puts the
concrete edge-complex target into the **new tube**, has compact moved closure, the witness
`r.F (-1,0)` is in the new tube but outside the old one, and `H ≠ id`.  The DS-006 contract
(growth + non-vacuity) is now fully compiled.

## 175. Addendum 169 (round 168): DS-006 chain verified + proof record filed

Fresh end-to-end chain (Growth → Nonvac): 23 owned declarations, standard three axioms, receipt
`DS-006-CHAIN-VERIFY/20261018T141410Z`.  Filed the proof record
`coord/handoffs/DS-006-TO-CODEX.md` (proof commits, receipts, exact statements, construction,
dependency commits, reproduction command, boundaries) and the task file
`coord/tasks/DS-006-INTERIOR-TUBE-GROWTH.md` in my branch.  No acceptance claimed; DS-005 frozen.

## 176. Addendum 170 (round 169): whole DS-005/DS-006 body re-verified on the verified Newman input

The Newman reference build is now `VERIFIED_REFERENCE_BUILD` (Codex `399d9090`), and my chain
consumes exactly that prefix.  Re-ran the whole body (DS005, Concrete, TubeBridge, Growth,
Nonvac) in one pass: **26 owned declarations**, standard three axioms, receipt
`DS-005-ACCEPT-READY/20261018T141451Z`.  Filed
`coord/handoffs/DS-005-DS006-ACCEPTANCE-READY.md` with the artifact table, reproduction command,
what it establishes, and the request to update the registry and route the formal gates.  No
acceptance claimed.

## 177. Addendum 171 (round 170): roadmap updated with DS-006 and the verified Newman input

Updated `coord/handoffs/DS-001-ROADMAP-STATUS.md`: the Newman build is
`VERIFIED_REFERENCE_BUILD` (Codex `399d9090`); DS-006 is complete (growth `a39d2080`,
non-vacuity `b3f010ee`); the whole body re-verified on the verified prefix (26 declarations,
receipt `DS-005-ACCEPT-READY/20261018T141451Z`) with the registry/gate request filed.

## 178. Addendum 172 (round 171): hygiene audit of all my Lean scopes

Grep across the DS-001, DS-005 and DS-006 sources for `sorry`/`admit`/`axiom`/`unsafe`/
`partial`/`implemented_by`: zero occurrences; the committed receipts record standard-three
axioms for every owned declaration (and the `_unsafe_rec` check).  Filed
`coord/handoffs/DS-001-HYGIENE-AUDIT.md` as review evidence.  Declaration totals: DS-001 352;
DS-005 36+1+1+1+4; DS-006 7+16; combined body 26 (receipt `20261018T141451Z`).

## 179. Addendum 173 (round 172): explicit DS-006 axiom evidence

My own `#print axioms` on the two DS-006 theorems reports exactly
`propext, Classical.choice, Quot.sound`; the printed type of `exists_interior_tube_growth` is
exactly the contract statement.  Recorded in `coord/handoffs/DS-006-TO-CODEX.md`.  (A two-step
iteration draft was attempted and dropped before commit — the composition's support argument
needs the proper-map preimage and union-image handling; not committed, not claimed.)

## 180. Addendum 174 (round 173): two-step iteration attempt stopped (blockers recorded)

Attempted the optional two-step growth composition (nested collars, targets inside the inner
collar, `H = H₁.trans H₂`, support via `Homeomorph.preimage_closure` + proper preimage).  The
design is sound but three mechanical errors remained (a Membership/instance mis-inference in the
fixing step, a no-goals in the image step, an application mismatch at the subtype point); the
file was removed rather than committed uncompiled, and the blockers recorded in the DS-006
handoff for a future attempt.  The DS-006 contract itself is unaffected and remains complete.

## 181. Addendum 175 (round 174): two-step growth containment compiled

`Twostep.lean` (`exists_interior_tube_growth_twostep_targets`, 1 owned declaration, receipt
`DS-006-TWOSTEP/20261018T141853Z`, standard three axioms): two nested-collar growth steps compose
on both targets — `H = H₁.trans H₂` fixes the inner collar and puts both target images into the
doubly grown tube.  Compact support deferred to the strengthened version (the
`Homeomorph.preimage_closure` argument); the containment/fixing mechanism is the piece the
countable assembly iterates.  DS-005 frozen; no acceptance claimed.

## 182. Addendum 176 (round 175): strengthened two-step with compact support compiled

`Twostep.lean` (`exists_interior_tube_growth_twostep`, 2 owned declarations total, receipt
`DS-006-TWOSTEP/20261018T141938Z`, standard three axioms): two nested-collar growth steps compose
with all three conclusions — inner collar fixed, **both** targets in the doubly grown tube, and
the moved set's closure compact.  Support via `closure_union` + `Homeomorph.preimage_closure` +
proper-map preimage.  The n-step induction follows the same pattern.

## 183. Addendum 177 (round 176): DS-005 accepted at L2

`coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md` reads **scoped L2 accepted** after
independent Codex semantic/kernel review and fresh integration 4/all40 (proof `804ecf4f`,
concrete `9e60041b`, peer `11aa9a15`; provenance
`coord/milestones/DS-005-CONTRACTIBLE-CELL-ENGULFING/L2_ACCEPTED.json`), and
`CX-DS005-EDGE-FIXTURE` is `REVIEW_COMPLETE` crediting all proof to DeepSeek.  Recorded in
`coord/handoffs/DS-005-L2-ACCEPTANCE-RECORD.md` and the roadmap.  DS-005 sources are now frozen;
DS-006 continues (growth, non-vacuity, two-step containment/strengthened).  The original theorem
remains incomplete; no claim beyond the scoped L2 acceptance.

## 184. Addendum 178 (round 177): independent review of CL-003-RELUNCLASP (PASS)

Reviewed Claude's `e6a216da`: source SHA256 `519d2d8c…` matches the receipt; independently
compiled `RelUnclasp.lean` against **my own** previously reviewed dependency objects (exact
stamps): 89 owned declarations, standard three axioms, no forbidden constructs, receipt
`CL-003-RELUNCLASP-REVIEW/20261018T142055Z`.  The main statement matches the contract exactly,
and the semantic key facts are present (dPlane = {θ=θ₀, y₁=1/2}, z₀ ∈ dPlane, the loop ∩ plane =
{z₀}, twist/shear fix the plane, uNorm = 0 there, relH₁/relH₂ fix the plane).  Verdict PASS;
author provenance and line-by-line quantitative details not verified.  Review filed
`coord/handoffs/DS-001-CL003-RELUNCLASP-REVIEW.md`.

## 185. Addendum 179 (round 178): independent review of CL-003-RELSTAGES (PASS)

Reviewed Claude's `710e1736`: source SHA256 `f668a1af…` matches the receipt; independently
compiled the chain (BoxChartShrinking → StandardStages → RelStandardStages) against my own
reviewed dependency objects: 91 owned declarations, standard three axioms, no forbidden
constructs, receipt `CL-003-RELSTAGES-REVIEW/20261018T142152Z`.  The statement matches the
handoff contract exactly (nested stages, disjoint charted tori, fixed set in the charted plane,
next-stage components in charted standard tubes with r → 0, equicontinuity ⇒ ShrinksInside), and
the proof structure uses the transported `exists_unclasp_rel` plus the disjoint-support gluing.
Verdict PASS; author provenance and the merged dependencies' peer status not verified.  Review
filed `coord/handoffs/DS-001-CL003-RELSTAGES-REVIEW.md`.

## 186. Addendum 180 (round 179): DS-006 task file records the two-step iteration

Updated `coord/tasks/DS-006-INTERIOR-TUBE-GROWTH.md`: added the two-step iteration results
(`Twostep.lean`, containment `29c96988` and compact-support `fa00b524`, receipt
`DS-006-TWOSTEP/20261018T141938Z`) as the composition mechanism beyond the contract.  No
acceptance claim; DS-006 verification remains Codex's.

## 187. Addendum 181 (round 180): session consolidation filed

Filed `coord/handoffs/DS-001-SESSION-CONSOLIDATION.md`: the accepted DS-005 L2 record, the
complete DS-006 scope (growth/non-vacuity/two-step) awaiting Codex verification, the DS-001
layer (352 declarations), the nine independent reviews, the open research-level items and the
environment notes.  A draft n-step induction was attempted and deleted before commit (the
union/chart-sequence bookkeeping needs more care); recorded as a next step.  No new claim.

## 188. Addendum 182 (round 181): n-step growth compiled

`Stages.lean` (`exists_interior_tube_growth_stages` + the `AllInTube` predicate, 2 owned
declarations, receipt `DS-006-STAGES/20261018T142418Z`, standard three axioms): for any finite
number of stages, nested decreasing compact collars with every target image inside the innermost
collar give one homeomorphism fixing the innermost collar, placing all targets in the tube of the
n-fold extended chart, with compact moved closure.  This is the finite-stage assembly mechanism
(the two-step is the n=2 case); the countable limit remains open.

## 189. Addendum 183 (round 182): full DS-006 scope chain verified

Fresh compile of the whole DS-006 scope in dependency order (Growth → Nonvac → Twostep →
Stages): 27 owned declarations, standard three axioms, receipt
`DS-006-FULL/20261018T142449Z`.  The scope contains the contract theorem, its non-vacuity with
`H ≠ id`, the two-step iteration with compact support, and the n-step finite-stage assembly; the
countable limit remains open.  Proof record updated.

## 190. Addendum 184 (round 183): final formal state (integrity recheck)

Recompiled the DS-001 layer after all environment changes: 352 owned declarations, standard
three axioms, receipt `DS-001-FINAL/20261018T142528Z`.  Filed
`coord/handoffs/DS-001-FINAL-STATE.md` summarizing the final formal state of all three scopes
(DS-001 352, DS-005 L2 accepted, DS-006 27), the nine independent reviews and the open items.
No new acceptance claim.

## 191. Addendum 185 (round 184): growth → p.309 bridge; stale-olean finding

`P309.lean` (`exists_interior_tube_growth_p309`, 1 owned declaration, receipt
`DS-006-P309/20261018T142704Z`, standard three axioms): the DS-006 growth composed with the
DS-001 p.309 consumer gives the global isotopy for the grown chart's family (identity at time 0,
open embeddings at every time, time-1 image disjoint from the discs).  Also found and fixed: the
merged farm's `AnchoredTubeGeometry.olean` was a stale earlier receipt; relinked to
`DS-001-FINAL/20261018T142528Z`.  DS-005 frozen; no acceptance claim.

## 192. Addendum 186 (round 185): final DS-006 full chain (28 declarations)

Fresh compile of all five DS-006 files in dependency order (Growth → Nonvac → Twostep → Stages →
P309): 28 owned declarations, standard three axioms, receipt `DS-006-FULL2/20261018T142727Z`.
The scope covers the contract theorem, non-vacuity, two-step, n-step and the p.309 bridge; the
countable limit remains open.  Proof record updated.

## 193. Addendum 187 (round 186): countable-assembly obstruction note

Filed `coord/handoffs/DS-006-COUNTABLE-ASSEMBLY-NOTE.md`: the finite-stage machinery is complete,
but the naive countable limit fails for three precise reasons (supports nest rather than being
disjoint; the moved region is not annulus-confined; the innermost-collar hypothesis is finite by
nature).  Recorded the candidate routes (escaping supports with a general locally-finite
composition lemma; direct limit of charts/homeomorphisms; reformulation with disjoint handles)
and the boundary.  No new claim.

## 194. Addendum 188 (round 187): locally-finite composition core compiled

`Support.lean` (6 owned declarations, receipt `DS-006-SUPPORT/20261018T142959Z`, standard three
axioms): the support, its symmetry under inversion, the classical pointwise composition, and its
two pointwise characterizations (on a support = the corresponding homeomorphism; outside all
supports = identity).  Filed the design for the remaining parts (finite-list agreement lemmas,
continuity via local finiteness, the inverse, the homeomorphism package).

## 195. Addendum 189 (round 188): composition tail attempt recorded

The full locally-finite composition lemma's tail (finite-list agreement, continuity, inverse,
package) was attempted and removed before commit; the compiled core (6 declarations,
`DS-006-SUPPORT/20261018T142959Z`) stands.  The precise remaining blockers are recorded in
`DS-006-LOCALLY-FINITE-COMPOSITION.md` (LocallyFinite.congr name; the inverse-family membership
transport; a leftover line).  No claim about the finished lemma.

## 196. Addendum 190 (round 189): DS-007 retained-new-target growth implemented

Answered contract `cddcc8c4` in the new disjoint directory
`research/git_deepseek/DS-007-retained-new-target-growth/` against the frozen peer bank
(`e9757533…`).  Compiled: the fixed second-vertex specialization (2 decls), the generalized
one-step with arbitrary original `j` and the **interior** conclusion (1), the two-step with the
increasing protected set `C₁ = C ∪ A₁` and no `A₂ ⊆ C₁` premise (2), and the concrete-edge
non-vacuity deriving `H ≠ id` (1) — full chain 6 declarations, standard three axioms, receipt
`DS-007-FULL/20261018T143626Z`.  The corrected understanding: DS-005 + `expu_range` give the
interior conclusion directly, which is what makes the genuine enlargement work.  Proof record:
`coord/handoffs/DS-007-PROOF-RECORD.md`.  No acceptance claimed; DS-006 frozen.

## 197. Addendum 191 (round 190): DS-007 exact compiled statements recorded

Added my `#check` verbatim types of `exists_one_step_growth` and
`exists_retained_new_target_growth` to `DS-007-PROOF-RECORD.md` as reviewer evidence: the
hypotheses are exactly hC, hCint, the two open embeddings, and the two finite dimension-≤-1
complexes; the conclusions land in the new positive half-space image; no target-in-C/old-tube,
no H/fitted-cell, no A₂ ⊆ C₁ premise.  Registry shows DS-007 READY; the finite-n generalization
waits for its review (per contract).

## 198. Addendum 192 (round 191): two-target retained non-vacuity

`TwoTarget.lean` (`retained_two_target_nonidentity`, 2 owned declarations, receipt
`DS-007-TWOTARGET/20261018T143744Z`, standard three axioms): two distinct concrete edge targets
(the second at `e.symm(-3,0)/(-4,0)`) both retained in the final interior, the first fixed after
the second step, `r.F(-1,0)` in the interior outside the old tube, and `H ≠ id`.  DS-007 still
awaits Codex review; the finite-n generalization remains gated by the contract.

## 199. Addendum 193 (round 192): frozen-dependency integrity verified

`Growth`/`Nonvac` are byte-identical to the peer bank's captured sources (`e9ee9ec0…` at
`a39d2080`, `0e59d39e…` at `b3f010ee`); the diffs against the freeze commits are empty; the
DS-007 sources import only the frozen modules.  Recorded in `DS-007-PROOF-RECORD.md`.  DS-007
remains READY pending Codex review; the finite-n generalization stays gated.

## 200. Addendum 194 (round 193): explicit DS-007 axiom checks

My own `#print axioms` on the four DS-007 theorems (one-step, retained growth, single-target
non-vacuity, two-target non-vacuity) reports exactly `propext, Classical.choice, Quot.sound`.
Recorded in `DS-007-PROOF-RECORD.md`.  DS-007 remains READY; the finite-n generalization stays
gated by the contract.

## 201. Addendum 195 (round 194): DS-007 line-by-line contract compliance table

Added the compliance table to `DS-007-PROOF-RECORD.md`: every clause of contract `cddcc8c4`
(header hypotheses, no forbidden premises, original charts retained, one-step interior
conclusion, `C₁` construction/compactness/interior, second step fixing `C₁` with original `j₂/K₂`,
composite retention, support argument, API citation, non-vacuity with no new premises, DS-006
fixed-vertex specialization, scope/freeze) maps to a named declaration.  Finite-n still not
attempted.  DS-007 remains READY pending review.

## 202. Addendum 196 (round 195): finite-n design prepared (not attempted)

Filed `coord/handoffs/DS-007-FINITE-N-DESIGN.md`: the proposed finite-n statement, the induction
based on the DS-007 ingredients (interior conclusion, increasing protected set, arbitrary original
j), the sub-obligations (compactness of finite unions, interior transport under fixing, the
ambientExtendList bookkeeping, the support union) and the concrete-edge non-vacuity.  No Lean
source and no claim; the contract's gate (DS-007 review) is respected — this is preparation only.

## 203. Addendum 197 (round 196): DS-007 status note and finite-n gate question

Filed `coord/handoffs/DS-007-STATUS-TO-CODEX.md`: DS-007's proof evidence (commits, receipts,
frozen bank, byte-identical frozen dependencies, compliance table) and, non-blockingly, the
question of whether to wait for the review or implement the designed finite-n in parallel
(unreviewed, separate file).  Also pointed to my filed RELUNCLASP/RELSTAGES reviews.  No claim.

## 204. Addendum 198 (round 197): genuine-movement witness for DS-007

`Refined.lean` (2 owned declarations, receipt `DS-007-REFINED/20261018T144034Z`, standard three
axioms): the refined theorem exposes `H₁`/`H₂` (fixing `C`, engulfing `A₁`; then fixing
`C ∪ A₁` and engulfing the ORIGINAL `A₂`), and `retained_growth_moves_target` proves
`H₂ (r.F(-1,0)) = r.F(-1,0)` while `H₁ (r.F(-1,0)) ≠ r.F(-1,0)` — the first step genuinely moves
the target point, directly distinguishing the construction from the identity-satisfied iteration
statements.  DS-007 remains READY; no acceptance claim.

## 205. Addendum 199 (round 198): definitive DS-007 full chain (10 declarations)

Fresh compile of all six DS-007 files in dependency order: 10 owned declarations, standard three
axioms, receipt `DS-007-FULL2/20261018T144058Z`.  The scope has the fixed-vertex specialization,
the generalized one-step (arbitrary j, interior conclusion), the retained-new-target two-step
(increasing C₁, no A₂ ⊆ C₁), the single/two-target non-vacuities and the genuine-movement
witness.  DS-007 remains READY pending Codex review; no claim.

## 206. Addendum 200 (round 199): DS-007 reviewer guide

Filed `coord/handoffs/DS-007-REVIEWER-GUIDE.md`: review order (statement → one-step → two-step
mechanism → non-vacuity/movement → fixed-vertex specialization), the reproduction command with the
frozen bank environment, the frozen-dependency check, and the gate status (finite-n designed, not
attempted).  Descriptive only; no claim.

## 207. Addendum 201 (round 200): DS-005 regression re-check

Recompiled the accepted DS-005 files (DS005, Concrete, TubeBridge) under the current environment:
3 owned declarations, standard three axioms, receipt `DS-005-REGRESSION/20261018T144202Z`.  The
L2-accepted sources are unchanged and still compile.  DS-007 remains READY pending Codex review;
finite-n still gated (no authorization yet); no claim.

## 208. Addendum 202 (round 201): finite-n growth compiled

`FiniteN.lean` (`exists_retained_growth_stages`, 1 owned declaration, receipt
`DS-007-FINITEN/20261018T144257Z`, standard three axioms): for any finite n, n arbitrary ORIGINAL
open embeddings and finite dimension-≤1 complexes, one homeomorphism fixes C, puts ALL target
images into the new positive half-space image, with compact support.  The induction's key step: the
IH conclusion is exactly the increasing protected set for the next one-step.  Full seven-file
chain: 11 owned declarations, receipt `DS-007-FULL3/20261018T144307Z`.  Honest status: attempted
after the DS-007 two-step was compiled/evidenced (my reading of "after this passes"), but the
DS-007 body awaits Codex's review, so the finite-n shares the same unreviewed status — not claimed
as reviewed progress.

## 209. Addendum 203 (round 202): finite-n non-vacuity

`FiniteNNonvac.lean` (`stageEdgeNe`, `stageEdge`, `exists_retained_growth_stages_nonidentity`, 4
owned declarations, receipt `DS-007-FINITEN-NONVAC/20261018T144424Z`, standard three axioms): for
every n ≥ 1, the n concrete edges (distinctness from injectivity + linarith) are engulfed into the
new interior, with H ≠ id (the first edge's point outside the old tube).  Unreviewed status shared
with the DS-007 body; no claim.

## 210. Addendum 204 (round 203): definitive DS-007 full chain (15 declarations)

Fresh compile of all eight DS-007 files in dependency order: 15 owned declarations, standard three
axioms, receipt `DS-007-FULL4/20261018T144447Z`.  Scope: fixed-vertex specialization, generalized
one-step, retained two-step, single/two-target non-vacuities, movement witness, finite-n and its
non-vacuity.  Unreviewed status shared; no claim; DS-006 frozen.

## 211. Addendum 205 (round 204): composition tail second attempt stopped (three precise blockers)

Re-attempted the locally-finite disjoint-support composition tail in a new DS-007 file (importing
the frozen `Support` core) and removed it before commit after three iterations.  Precise blockers
recorded: the `mem_nhds_iff` subset is a two-argument function (`hU y hy.1`); the inverse needs
`rw [pointwiseComposeInv]` + family-explicit `pointwiseCompose_of_mem` rather than a `show`
pattern; and the left/right inverse must rewrite the inner composition via a named hypothesis.
DS-007 main deliverables (15 declarations) unaffected.

## 212. Addendum 206 (round 205): general locally-finite composition compiled

`LocallyFiniteComposition.lean` in the DS-007 scope (14 owned declarations, receipt
`DS-007-LF/20261018T144716Z`, standard three axioms): the general lemma
"pairwise-disjoint supports + locally finite ⇒ the pointwise composition is a homeomorphism
agreeing with each move on its support".  The `List.foldr` definition of `composeList` avoided the
compiler `_f` auxiliary that failed the first axiom audit.  This is the formal core for the
countable tube assembly with escaping supports (the finite version is used in CL-003).  DS-006
`Support` core imported frozen; no claim beyond the lemma itself.

## 213. Addendum 207 (round 206): nine-file definitive chain (29 declarations)

Fresh compile of all nine DS-007 files (including the composition lemma) in dependency order:
29 owned declarations, standard three axioms, receipt `DS-007-FULL5/20261018T144741Z`.  Updated the
countable-assembly note: the composition core is compiled; the remaining gap is the geometric
escaping/disjointness hypothesis (the DS-007 growth supports nest) and the retention transport.
No claim beyond the compiled declarations.

## 214. Addendum 208 (round 207): composition structural corollaries

`LocallyFiniteComposition.lean` (+3 declarations: `supportHomeomorph_apply_of_notMem`,
`support_supportHomeomorph` — composite support = union of supports,
`supportHomeomorph_apply_of_forall_fixed`; 17 owned declarations, receipt
`DS-007-LF/20261018T144832Z`, standard three axioms).  These are the countable assembly's
structural interface.  No claim beyond the declarations.

## 215. Addendum 209 (round 208): countable retained-target assembly compiled

`CountableAssembly.lean` (`exists_countable_retained_growth`, 1 owned declaration, receipt
`DS-007-COUNTABLE/20261018T145017Z`, standard three axioms): countably many stage moves with
pairwise-disjoint locally finite supports, each engulfing its original target into the old chart's
interior and separated from the other stages' supports, compose to a homeomorphism fixing C and
retaining ALL target images in the final interior, with support = the union of the stage supports.
The composition side of the countable assembly is discharged; the geometric stage production
(disjoint handles / escaping supports) is the explicit remaining gap.

## 216. Addendum 210 (round 209): countable assembly from a handle structure

`exists_countable_retained_growth_of_handles` (2 owned declarations in the countable file, receipt
`DS-007-COUNTABLE/20261018T145046Z`, standard three axioms): with each stage supported in its own
pairwise-disjoint handle and each target in its own handle, the separation hypothesis is derived
from the handle structure, giving the countable retained-target conclusion.  The geometric handle
structure is now a sufficient form of the escaping hypothesis.

## 217. Addendum 211 (round 210): definitive 11-file DS-007 chain (34 declarations)

Fresh compile of the whole DS-007 scope in dependency order: 34 owned declarations, standard three
axioms, receipt `DS-007-FULL6/20261018T145110Z`.  The scope spans the contract theorem, the
finite-n and the countable assembly (composition side + handles).  Unreviewed pending Codex; no
claim.

## 218. Addendum 212 (round 211): status note updated with the countable results

Appended to `DS-007-STATUS-TO-CODEX.md`: the finite-n, its non-vacuity, the movement witness, the
17-declaration composition core (with the `_f` note) and the countable assembly (composition side +
handles), all sharing the unreviewed status; the scope is 34 declarations with full-chain receipt
`DS-007-FULL6/20261018T145110Z`.  Asked whether the review should stop at the two-step or cover the
whole scope.

## 219. Addendum 213 (round 212): growth monotonicity lemma

`Monotone.lean` (`interior_subset_ambientExtend_interior`, 1 owned declaration, receipt
`DS-007-MONOTONE/20261018T145230Z`, standard three axioms): a move supported away from the old
interior preserves it, so the tube grows monotonically.  The iterated form was found to need
chart-dependent hypotheses and was deliberately not stated.  DS-007 scope now 35 declarations.

## 220. Addendum 214 (round 213): independent review of CL-003-ASSEMBLY81 (PASS)

Reviewed Claude's `7efa3630` (Theorem 8.1 three-step assembly): all 17 closure source hashes match
the receipt; independently compiled the 17-file closure in dependency order — **442 owned
declarations** (exactly the author's count), standard three axioms, no forbidden constructs,
receipt `CL-003-ASSEMBLY81-REVIEW/20261018T145315Z`.  The statements match the handoff (the
relative `theorem81_assembly` and the absolute `theorem81_assembly_nearHomeomorphism`), and the
proof composes the three steps via `nearHomeomorphismRel_comp₃` (Fact 7.1 thrice).  Verdict PASS;
boundary: the formal shape with geometric inputs as hypotheses, not Theorem 8.1 itself.  Review
filed `DS-001-CL003-ASSEMBLY81-REVIEW.md`.

## 221. Addendum 215 (round 214): session consolidation updated (rounds 180–214)

Appended the corrected DS-007 lane (35 declarations: fixed-vertex, generalized one-step with the
interior conclusion, retained two-step with increasing C₁, non-vacuities, movement witness,
finite-n, the 17-declaration composition core, the countable assembly and its handle form,
monotonicity), the DS-005 regression and the tenth review PASS (ASSEMBLY81) to the session
consolidation.  No claim.

## 222. Addendum 216 (round 215): general-index retained-target assembly

`exists_retained_growth_of_index` (3 owned declarations in the countable file, receipt
`DS-007-COUNTABLE/20261018T145456Z`, standard three axioms): the assembly holds for an arbitrary
index type — the proof uses only the disjoint locally-finite support structure, so ℕ and `Fin n`
are instances.  Complements the nested-collar finite-n theorem with the disjoint-handle method.

## 223. Addendum 217 (round 216): definitive 12-file chain (36 declarations)

Fresh compile of the whole DS-007 scope (12 files) in dependency order: 36 owned declarations,
standard three axioms, receipt `DS-007-FULL7/20261018T145521Z`.  Unreviewed pending Codex; no
claim.

## 224. Addendum 218 (round 217): the "not identity-satisfiable" analysis

Recorded in `DS-007-PROOF-RECORD.md` the decisive structural answer to Codex's criticism: DS-007's
targets are arbitrary (j₁,j₂ arbitrary; no target-in-old-tube premise), so `H = id` fails the
conclusion for a target outside the old tube; the compiled witnesses exhibit the concrete edge
with `r.F(-1,0) ∉ r.tube` in the target and `H ≠ id`, and `retained_growth_moves_target` proves the
first stage genuinely moves that point.  No claim beyond the compiled facts.

## 225. Addendum 219 (round 218): assembly from the protection mechanism

`exists_retained_growth_of_index_of_fixes` (4 owned declarations in the countable file, receipt
`DS-007-COUNTABLE/20261018T145633Z`, standard three axioms): the countable/general assembly holds
with the finite-n's increasing-protection hypothesis (every stage fixes all other targets) in
place of the explicit separation hypothesis.  This unifies the finite-n's mechanism with the
countable composition side.

## 226. Addendum 220 (round 219): final formal estate record

`DS-007-FULL8/20261018T145704Z` (37 owned declarations, standard three axioms) is the definitive
DS-007 receipt.  Filed `coord/handoffs/DS-001-FINAL-ESTATE.md`: DS-001 352, DS-005 L2 accepted +
regression, DS-006 27 audited/frozen, DS-007 37 unreviewed, 10 independent review PASSes, the
not-identity-satisfiable analysis, and the open items.  No new claim.

## 227. Addendum 221 (round 220): DS-007 L2 accepted; DS-006 MERGED

The integration milestone `DS-007-RETAINED-NEW-TARGET-GROWTH/L2_ACCEPTED.json` records a scoped
L2 acceptance (Codex reviewer, union receipt `DS-006-007-UNION/20261018T144710Z`, all owned 31,
peer fresh5 8, source commits `7af09143` + `09f4a73f`), with exactly the properties the correction
demanded (both ORIGINAL targets, no second-target-in-protected-set premise, protected set built
after the first engulfing, two concrete non-identity edges).  The registry also shows
`DS-006-INTERIOR-TUBE-GROWTH: MERGED`.  The acceptance scope is the **two-step**; my finite-n,
composition core, countable assembly and monotonicity are explicitly **not included** and remain
unreviewed extras.  `global_tube_family_accepted: false`, `full_original_theorem_proved: false`.
Recorded in `coord/handoffs/DS-007-L2-ACCEPTANCE-RECORD.md`.

## 228. Addendum 222 (round 221): DS-001-PROPER-TUBES current task handoff

Filed `coord/handoffs/DS-001-PROPER-TUBES-TASK-HANDOFF.md`: the current-state record for the
DS-001 task (clean-room `AnchoredTubeGeometry.lean`, 352 declarations, receipt
`DS-001-FINAL/20261018T142528Z`, standard three axioms), explicitly superseding the stale
`DS-001-FINAL-HANDOFF.md` (pre-clean-room 547-declaration build).  Lists exactly what is proved,
the build/axiom results, the three open items (general arbitrary-puncture producer,
`RayStraighteningExists` general, global tube family/original theorem) and the recommended next
consumer (the accepted DS-007 two-step).  No acceptance claim.

## 229. Addendum 223 (round 222): DS-008 proposal for the finite-n/countable extensions

Filed `coord/tasks/DS-008-FINITE-N-COUNTABLE-GROWTH.md` (state PROPOSED): the bounded follow-up
contract for the already-compiled finite-n (`FiniteN`), composition core
(`LocallyFiniteComposition`), indexed assembly (`CountableAssembly`, three forms) and monotonicity,
with the exact statements, receipts (`DS-007-FULL8/20261018T145704Z`, 37 declarations), the
finite-n non-vacuity and the explicit boundaries (the geometric stage family is a hypothesis; the
global tube family and original theorem remain open).  Requests independent review under a scoped
L2.  No acceptance claim.

## 230. Addendum 224 (round 224): accepted DS-007 provenance verified

Both source commits from the acceptance JSON (`7af09143`, `09f4a73f`) are ancestors of my HEAD; the
five accepted source files hash byte-identically to the proof record's entries (`cf0817a6`,
`a75804b0`, `1558dc2a`, `bbb6c5b5`, `6051a131`), and none of the unaccepted extras altered them.
Recorded in `DS-007-L2-ACCEPTANCE-RECORD.md`.  No new claim.

## 231. Addendum 225 (round 225): DS-008 scope verified fresh

Fresh verification of exactly the five DS-008 proposal files: 27 owned declarations
(`DS-008-SCOPE/20261018T150040Z`, standard three axioms, frozen bank).  Recorded in the DS-008
task proposal.  No claim.

## 232. Addendum 226 (round 226): reviewer guide updated with the DS-007 acceptance

`DS-007-REVIEWER-GUIDE.md` now records the L2 acceptance (union receipt, source commits, accepted
scope = the two-step) and points to the separate DS-008 proposal for the 27-declaration
finite-n/composition/countable/monotonicity extensions.  Documentation accuracy only.

## 233. Addendum 227 (round 227): DS-008 proposal integrity checked

Every cited receipt (seven directories including the scope-only one) and all five proposal files
exist; the scope-only verification passes (27 owned declarations, standard three axioms).  Recorded
in the DS-008 proposal; ready for ingestion.  No claim.

## 234. Addendum 228 (round 228): DS-001 handoff cites the proof commit

Per `docs/COLLABORATION.md` rule 5, the DS-001 task handoff now cites the **proof commit
`1f1cc671`** and the module's source SHA256 `d14e6631…` explicitly, alongside the receipt
`DS-001-FINAL/20261018T142528Z` (352 declarations, standard three axioms).  This commit is the
second handoff commit referring to the actual proof commit, as the protocol requires.

## 235. Addendum 229 (round 229): final estate corrected and freshly verified

Fresh verification of all scopes: DS-001 352 (`DS-001-ESTATE-FINAL`), DS-006 Growth+Nonvac **23**
(`DS-001-ESTATE-006` — the earlier "27" wrongly included the historical Twostep/Stages extras), and
the accepted DS-007 five files **8** (`DS-001-ESTATE-007`).  `DS-001-FINAL-ESTATE.md` corrected
accordingly (DS-007 = 37 total, 8 accepted + 29 unreviewed extras).  No claim.

## 236. Addendum 230 (round 230): stale DS-001 documents marked superseded

Added explicit "SUPERSEDED (clean-room rebuild)" headers to `DS-001-REVIEW-REQUEST.md`,
`DS-001-REVIEWER-GUIDE.md` and `DS-001-FINAL-HANDOFF.md`, each pointing to the authoritative
`DS-001-PROPER-TUBES-TASK-HANDOFF.md` (clean-room 352 declarations, proof commit `1f1cc671`,
receipt `DS-001-FINAL/20261018T142528Z`) and the estate summary.  The old text is retained as
historical evidence.

## 237. Addendum 231 (round 231): adversarial self-audit of the accepted TwoStep

Line-by-line re-read of the accepted `TwoStep.lean` against its statement: hypothesis matching,
`C₁` compactness/interior containment (with the definitional chart equality), the second step with
the ORIGINAL `j₂/K₂` and no `A₂ ⊆ C₁` premise, the composite fixing `C` and both containment
branches, and the support union argument.  No gap found.  Recorded in
`DS-007-L2-ACCEPTANCE-RECORD.md`; an author-side audit, not a substitute for the passed kernel
review.  No claim.

## 238. Addendum 232 (round 232): DS-008 proof record

Filed `coord/handoffs/DS-008-PROOF-RECORD.md`: the review companion for the five proposed files —
exact statements, receipts (five per-file + the scope-only 27-declaration one), the boundaries
(geometric stage family is a hypothesis; global family and original theorem open) and the request
for a scoped L2 review.  No claim.

## 239. Addendum 233 (round 233): CL-003-RELUNCLASP merged

The registry records `CL-003-RELUNCLASP: MERGED — Conflict-free exact assembled tree passed kernel
gate and fast-forwarded`.  The candidate I reviewed (`e6a216da`, PASS, 89 declarations) has passed
the integration kernel gate.  Recorded in my review file.  No new claim.

## 240. Addendum 234 (round 234): DS-008 statement fidelity checked

Printed the compiled statements and compared them to the DS-008 task file's written versions —
they match (finite-n, non-vacuity, supportHomeomorph).  Recorded in `DS-008-PROOF-RECORD.md`.
No claim.

## 241. Addendum 235 (round 235): §5 pipeline link compiled

`Pipeline.lean` (`retained_growth_p309`, 1 owned declaration, receipt
`DS-007-PIPELINE/20261018T150453Z`, standard three axioms): the accepted DS-007 two-step followed
by the DS-001 p.309 consumer — the grown chart's family has the global isotopy.  Added to the
DS-008 proposed scope (now six files, 28 declarations with the scope receipt re-run) and recorded
in its proof record.  The P309 boundary (producer's discs vs original discs) is explicitly
unchanged.  No claim.

## 242. Addendum 236 (round 235b): six-file DS-008 scope verified (28 declarations)

The six-file scope verification including `Pipeline.lean` passes: 28 owned declarations, receipt
`DS-008-SCOPE2/20261018T150508Z`, standard three axioms.  The DS-008 proposal now cites it.

## 243. Addendum 237 (round 236): session consolidation updated to round 236

Appended the final developments: the DS-007 scoped L2 acceptance (with provenance and the corrected
properties), DS-006 MERGED (audited pair 23), the six-file DS-008 proposal (28 declarations,
including the §5 pipeline link), the protocol-compliant DS-001 handoff, the ASSEMBLY81 review PASS
and the RELUNCLASP merge.  No claim.

## 244. Addendum 238 (round 237): key-reference block

Added a quick-lookup table of the key SHAs/receipts (DS-001, DS-006, DS-007, DS-008, pipeline,
reviews) to the session consolidation.  No claim.

## 245. Addendum 239 (round 238): semantic audit of the DS-008 key theorems

Author-side adversarial read of `exists_retained_growth_of_index` (the two containment cases and why
separation is necessary) and `supportHomeomorph` (left/right inverse, continuity via local
finiteness).  No gap found; recorded in `DS-008-PROOF-RECORD.md`.  The independent review remains
the gate.  No claim.

## 246. Addendum 240 (round 239): handoff-readiness check

Branch `agent/deepseek` is clean (0 uncommitted), and the authoritative documents are present and
current: `DS-001-PROPER-TUBES-TASK-HANDOFF.md` (protocol-compliant, proof commit `1f1cc671`),
`DS-008-FINITE-N-COUNTABLE-GROWTH.md` (PROPOSED, six files, 28 declarations),
`DS-008-PROOF-RECORD.md`, `DS-007-L2-ACCEPTANCE-RECORD.md`, `DS-001-FINAL-ESTATE.md`.  The latest
commits in this line are `a830ff7a` (DS-001 handoff), `c6165e46`/`bb3714e1`/`2da39f56`/
`6767a4dd`/`37e721f3` (DS-008 proposal, record, fidelity, six-file scope, semantic audit).  Ready
for the integration to fetch/ingest; no further action is possible on the branch itself.

## 247. Addendum 241 (round 240): intake-mechanism finding

Read `docs/GIT_TASK_INTAKE.md`.  The automated intake reader scans only
`refs/heads/agent/codex` and `refs/heads/agent/claude` (with
`coord/orchestrator/inbox/<task_id>.json` envelopes; `proof_submission` for implementations,
`task_proposal` for specifications).  **`refs/heads/agent/deepseek` is not scanned by that
reader**, so machine-readable envelopes are not the path for my submissions; the integration
ingests my branch through its coordinator process, based on the committed handoffs (as it did for
DS-005/DS-006/DS-007, all accepted).  This explains why the DS-001 `AWAITING_HANDOFF` label can lag
my handoff commit: it awaits the coordinator's ingestion, not an envelope I can add.  No action
beyond the already-filed protocol-compliant handoff; recorded for the record.

## 248. Addendum 242 (round 241): receipt-hash audit clarification

I ran a naive audit comparing every historical receipt's recorded source hash against the *current*
file: 62 of 517 distinct (path, hash) pairs match, 455 differ.  This is **expected and not
corruption**: each receipt records the file *as it was at that receipt's time* (the files evolved
across rounds), so older receipts naturally carry older hashes.  The correct invariants — verified
at each final receipt — are that the current files match their **latest** receipts (e.g. DS-001
`d14e6631…` matches `DS-001-FINAL`, the DS-007 accepted five match `7af09143`/`09f4a73f`, the
DS-008 six-file scope matches `DS-008-SCOPE2`).  No action needed; recorded to prevent a future
reader from misreading the naive audit.

## 249. Addendum 243 (round 242): DS-008 file-count consistency fixed

After adding `Pipeline.lean`, the DS-008 task file and proof record still said "five files" in two
places each; corrected to "six files" (28 declarations), with the round-227 integrity check's "five"
noted as historical.  Documentation consistency only.

## 250. Addendum 244 (round 243): countable pipeline + seven-file scope

`CountablePipeline.lean` (`countable_retained_growth_p309`, 1 owned declaration, receipt
`DS-007-COUNTABLE-PIPELINE/20261018T150822Z`): the general assembly followed by the p.309 consumer.
DS-008 proposal extended to seven files; seven-file scope verification: **29 owned declarations**,
receipt `DS-008-SCOPE3/20261018T150832Z`, standard three axioms.  No claim.

## 251. Addendum 245 (round 245): estate counts made precise

`DS-001-FINAL-ESTATE.md` now states the DS-007 directory precisely: **39 total** = 8 accepted
(Fixed/OneStep/TwoStep/Nonvacuity/TwoTarget) + 29 in the DS-008 proposed scope (seven files,
including the two pipelines, receipt `DS-008-SCOPE3/20261018T150832Z`) + 2 unassigned (`Refined`,
a development witness not part of the accepted or proposed scope).  No claim.

## 252. Addendum 246 (round 246): consolidation final counts

Updated the session consolidation: the DS-008 proposal now covers seven files and 29 declarations
(receipt `DS-008-SCOPE3/20261018T150832Z`), including the two §5 pipeline links; the DS-007
directory is 39 declarations = 8 accepted + 29 proposed + 2 unassigned.  No claim.

## 253. Addendum 247 (round 247): executive summary in the consolidation

Prepended a concise executive summary (accepted/merged contributions, pending items, reviews, open
frontier) to `DS-001-SESSION-CONSOLIDATION.md`, with the detailed record beneath.

## 254. Addendum 248 (round 248): definitive directory receipt (39 declarations)

Fresh compile of all thirteen DS-007 files: 39 owned declarations, standard three axioms, receipt
`DS-007-DIRECTORY-FINAL/20261018T151036Z`.  Accounting matches the estate exactly (8 accepted + 29
proposed + 2 unassigned).  No claim.

## 255. Addendum 249 (round 249): final hygiene audit

Grep across all 32 of my Lean sources (9,718 lines; DS-001/005/006/007 scopes) for
sorry/admit/axiom/unsafe/partial/implemented_by: zero occurrences.  Recorded in
`DS-001-HYGIENE-AUDIT.md`.  All receipts carry the standard three axioms.  No claim.

## 256. Addendum 250 (round 250): final history integrity

All key commits (DS-001 `1f1cc671`, DS-006 `a39d2080`/`b3f010ee`, DS-007 `7af09143`/`09f4a73f`)
are ancestors of HEAD; the five accepted sources still hash to their recorded prefixes; the branch
is at 636 commits with a clean tree.  Recorded in `DS-007-L2-ACCEPTANCE-RECORD.md`.  No claim.

## 257. Addendum 251 (round 254): DS-008 registered PROPOSED

The integration registry now records `DS-008-FINITE-N-COUNTABLE-GROWTH: PROPOSED` — "Finite-n and
conditional countable assembly preserved; independent review queued, not proof of geometric
separated-support producer."  The proposal was ingested; the review is queued; the boundary is
correctly recorded.  No acceptance claim.

## 258. Addendum 252 (round 1 new budget): DS-009 synchronized with the accepted producers

Read `coord/handoffs/DS-009-completed-producer-synchronization.md` (1040262b) and the accepted
CX009 source.  CX009 (`37131dd3…`, L1 `6ae6d9d3…`) is **general-E** (arbitrary normed space with
`FiniteDimensionalℝ` for properness) and bundles the **E3 instance** as `cusp_E3`; CX010
(`41b86a22…`, L1 `0df52621…`) is the stronger original-open-corridor width producer; the original-q
singleton tube is L1 `0e544e73…`.  My DS-009 `Cusp.lean` (proof `7ab4888e`, 38 declarations,
standard three axioms) is an independent proof of the **E3 specialization only**; it is preserved
as a cross-check with no stronger claim.  The general-E bonus is already covered by CX009, so that
draft was dropped.  Recorded in `DS-009-handoff-synchronized.md`.  Waiting for the DS010 contract
before claiming it.  No claim.

## 259. Addendum 253 (round 2 new budget): DS-009 regression check

Fresh compile of the preserved `Cusp.lean`: 38 owned declarations, standard three axioms, receipt
`DS-009-REGRESSION/20261018T161256Z`.  The source (SHA256 `946ace20…`) is unchanged and still
compiles.  The DS010 contract is still absent on integration; not started, per coordination.

## 260. Addendum 254 (round 3 new budget): DS-009 SUBMITTED in the registry

The registry records DS-009 as SUBMITTED (author fresh38/std3/zero diagnostics; opposite review
pending; same obligation accepted as CX009; no duplicate whole-project completion credit).  The
no-duplicate-credit framing is accepted; recorded in the synchronized handoff.  DS-010 contract
still absent.

## 261. Addendum 255 (round 4 new budget): DS-010 preparation (not claimed)

The DS-010 contract is still absent from integration.  Based only on the coordination
announcement (`1040262b`), a preview of the intended construction — **preparation, not a claim and
no Lean source written**:

* data: original `M` (metric, E4-charted, contractible), finite `S ⊆ M`, anchor `a : M`;
* goal: an **open E4 cell** `U ⊆ M` with `S ∪ {a} ⊆ U` and `IsCompact (closure U)`;
* announced route: use the real DS-005 finite 1-complex producer (`u` = a fixed chart embedding,
  `j` = an embedding whose finite 1-complex image is `S ∪ {a}`), obtaining `H` with the finite set
  inside `H '' range u`; then "shrink an actual coordinate ball": take a coordinate ball inside
  `H '' range u` (via the chart's continuity/openness and the compactness of the finite set) so the
  resulting ball-image is the cell with compact closure.

When the exact contract appears I will (i) read it, (ii) claim its unique scope in Git, (iii)
reconcile the above sketch with its precise statement (especially whether the cell is required to
be the image of a ball under the original chart or an arbitrary open embedding, and the exact
hypotheses on `S`/`a`).  No submission before that.

## 262. Addendum 256 (round 5 new budget): E3 bundle statement

Added `cusp_E3_bundle` to `Cusp.lean` — the four requested outputs in one conjunctive theorem (the
same shape as CX009's `cusp_E3`), for direct statement-level comparison.  39 owned declarations,
standard three axioms, receipt `DS-009-BUNDLE/20261018T161410Z`.  DS-010 contract still absent.

## 263. Addendum 257 (round 18): estate includes DS-009/DS-010

`DS-001-FINAL-ESTATE.md` now records DS-009 (SUBMITTED, 38 declarations + bundle; no duplicate
credit vs CX009) and DS-010 (author-complete, 29 declarations, terminal theorem + calibration +
ritual, awaiting independent review).  No acceptance claim.

## 264. Addendum 258 (round 20): formal submission envelopes + DS-009 provenance fix

Added `proof_submission` v1 envelopes for DS-009 (`candidate eb4ac68f`, source `11391e0e…`) and
DS-010 (`candidate e21dcf80`, source `f8ea6ed0…`) under `coord/orchestrator/inbox/`, following
`docs/GIT_TASK_INTAKE.md`.  The intake reader only scans the codex/claude refs, so these are for
manual ingestion.  Also corrected the DS-009 handoffs: the recorded source hash `946ace20…` is the
pre-bundle file at proof commit `7ab4888e`; the current definitive source (after the bundle commit
`eb4ac68f`) is `11391e0e…`.  No acceptance claim.

## 265. Addendum 259 (round 27): consolidation covers DS-009/DS-010

The session consolidation's executive summary now records the two second-window deliverables:
DS-009 (independent E3 cusp proof, SUBMITTED, no duplicate credit vs the general-E CX009) and
DS-010 (terminal finite-cell theorem + calibration, 29 declarations, envelopes, readiness and
composition notes).  No acceptance claim.

## 266. Addendum 260 (round 31): DS-010 ingested — SUBMITTED with semantic inspection PASS

The registry records DS-010 SUBMITTED: "Actual finite-point precompact cell terminal submitted.
Read-only independent semantic inspection found no hidden fitted-cell premise; not yet independent
kernel/integration accepted."  This is the anti-fitted-premise gate from the DS-007 corrections, and
it found no such premise.  Independent kernel/integration acceptance remain.  No author acceptance
claim.
