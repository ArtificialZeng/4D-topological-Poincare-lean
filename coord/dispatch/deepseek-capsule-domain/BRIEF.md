# DS-047 — generic capsule-domain geometry for the actual Whitehead disk

Status: READY candidate pending root's registration and actual delivery.
Owner: DeepSeek. This is an independent proof task, not completed mathematics.

## Consumer and exclusive scope

Claude owns the source-correct Whitehead map
`δ(s,t) = ((s : Real.Angle), (t : ℂ) * WI s)`, its original longitude boundary
image, double locus and subsequent four-dimensional graph lift. DS047 supplies
only the literal planar capsule parameter domain and its boundary/interior.
Do not implement δ, import WhiteheadTube, choose a graph height or define the
Freedman diagonal tori. The geometric application uses
`a=-15/128`, `b=2π+15/128`, `d=1/128`; keep this task generic.

Mathematical basis: elementary positive fiberwise affine coordinate change,
plus transport of interior/frontier under a homeomorphism. Its use is the
current source-derived Whitehead longitude disk needed for the Freedman §6
diagonal/spanning-disk construction. This helper is not itself a named theorem
in Freedman and does not close the diagonal geometry or a flat-disk theorem.
Root's source correspondence is in
`coord/handoffs/WHITEHEAD-CAPSULE-CANDIDATE-CHECK.md`; reading that whole document
is optional because no Whitehead lemma is required by this task.

Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
Exclusive mathematical scope:

`research/git_deepseek/DS-047-capsule-domain/`

Main module `CapsuleDomain.lean`, namespace `DS047CapsuleDomain`.
Associated handoff: `coord/handoffs/DS-047-CAPSULE-DOMAIN-HANDOFF.md`.
Do not modify another task, Claude's source or an inherited dependency cache.

## Exact definitions and targets

```lean
noncomputable def mid (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def radius (a b d t : ℝ) : ℝ :=
  (b - a) / 2 + d * Real.sqrt (1 - t ^ 2)

noncomputable def capsule (a b d : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) ≤ p.1 ∧
    p.1 ≤ b + d * Real.sqrt (1 - p.2 ^ 2)}
def unitSquare : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

noncomputable def topSide (a b : ℝ) : Set (ℝ × ℝ) := Set.Icc a b ×ˢ {1}
noncomputable def bottomSide (a b : ℝ) : Set (ℝ × ℝ) := Set.Icc a b ×ˢ {-1}
noncomputable def leftCap (a d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (a - d * Real.sqrt (1 - t ^ 2), t)) '' Set.Icc (-1) 1
noncomputable def rightCap (b d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (b + d * Real.sqrt (1 - t ^ 2), t)) '' Set.Icc (-1) 1
```

Under explicit `hab : a < b`, `hd : 0 < d`, construct the actual global map:

```lean
noncomputable def capsuleHomeomorph (a b d : ℝ)
    (hab : a < b) (hd : 0 < d) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)

theorem capsuleHomeomorph_apply (a b d : ℝ) (hab : a < b) (hd : 0 < d)
    (p : ℝ × ℝ) :
    capsuleHomeomorph a b d hab hd p =
      (mid a b + p.1 * radius a b d p.2, p.2)

theorem capsuleHomeomorph_symm_apply (a b d : ℝ) (hab : a < b) (hd : 0 < d)
    (p : ℝ × ℝ) :
    (capsuleHomeomorph a b d hab hd).symm p =
      ((p.1 - mid a b) / radius a b d p.2, p.2)

theorem capsuleHomeomorph_image_square (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    capsuleHomeomorph a b d hab hd '' unitSquare = capsule a b d

theorem isCompact_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    IsCompact (capsule a b d)

theorem interior_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    interior (capsule a b d) =
      {p : ℝ × ℝ | |p.2| < 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) < p.1 ∧
        p.1 < b + d * Real.sqrt (1 - p.2 ^ 2)}

theorem frontier_capsule (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    frontier (capsule a b d) =
      topSide a b ∪ bottomSide a b ∪ leftCap a d ∪ rightCap b d
```

These signatures omit bodies solely because this is a contract. Do not paste
them into imported Lean with `sorry`. Source ordering of the four boundary arcs
may change only by an equivalent explicit union formula, with a compatibility
lemma under the names above.

The homeomorphism is on **all** `ℝ×ℝ`, not merely the square. For `|t|>1`, real
sqrt equals zero; the radius remains strictly positive because `(b-a)/2>0`.
Use the exact original domain, including both `t=±1` edges and cap endpoints.

First compile and commit the global homeomorphism, its two formulas and the
square-image theorem. Then immediately continue compactness, interior and
frontier in the same task, without waiting for review. Convexity and a
homeomorphism from the Euclidean closed disk are **not required** by this packet.

## Existing APIs to reuse; bounded deduplication

The active Claude shrinking sources had no capsule implementation when checked.
The narrow Mathlib search found:

* `Equiv.prodShear` (`Mathlib/Logic/Equiv/Prod.lean:302`) builds a product
  equivalence where the second-coordinate equivalence depends on the first.
  It can be used after swapping coordinates, with the real affine fiber map,
  if this avoids re-proving inverse identities.
* `Homeomorph.mulLeft₀`, `Homeomorph.addLeft`, `Homeomorph.prodComm` provide
  fixed-coordinate pieces. `Homeomorph.shearMulRight` is a fixed group shear,
  not directly the variable positive scale in this task.
* `Homeomorph.image_interior`, `Homeomorph.image_frontier`.
* `interior_prod_eq`, `frontier_prod_eq` from
  `Mathlib/Topology/Constructions/SumProd.lean`.
* `interior_Icc`, `frontier_Icc` from
  `Mathlib/Topology/Order/DenselyOrdered.lean`.
* `Real.continuous_sqrt`, `Real.sqrt_nonneg`.

The searched normed ball/homeomorphism files provide open-ball and radial
sphere-product maps, not a directly matching square-to-Euclidean-closed-disk
map. No claim of global library absence is made; that conversion is outside
the current hard targets. Do not rebuild a general library merely to produce it.

## Compiler and evidence

`environment.json` reuses DS045's tested **official Lean 4.35.0 + Mathlib only**
environment, replacing the author object directory with DS047's own objects.
There are no Claude or DS045 mathematical-module imports. Pinned Mathlib commit:
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
`Smoke.lean` validates the actual imports and statement syntax without target
proofs; `smoke.json` and `smoke.log` record the result.

Suggested imports are exactly those at the top of `Smoke.lean`. Compile:

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-capsule-domain/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-047-capsule-domain/CapsuleDomain.lean \
  CapsuleDomain
```

The helper writes only DS047 objects/evidence. Do not run `lake update` or
write inherited cache banks. Compile a separate local `Audit.lean` importing
`CapsuleDomain`, printing axioms of every terminal result; only standard
`propext`, `Classical.choice`, `Quot.sound` are allowed. No `sorry`, `admit`,
`sorryAx` or custom unproved axioms.

Commit source and reproducible author evidence; create a second handoff commit
with the proof SHA, exact compiled claims, unresolved issues and next consumer.
Do not push. No status-only repetitions or unassigned task expansion.
