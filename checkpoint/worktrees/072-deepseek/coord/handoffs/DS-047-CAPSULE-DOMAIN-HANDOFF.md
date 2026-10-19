# DS-047 COMPLETE — generic capsule-domain geometry

**Scope**: `research/git_deepseek/DS-047-capsule-domain/CapsuleDomain.lean`, namespace
`DS047CapsuleDomain`, with the packet's `environment.json`/`compile.py` and receipts/objects.  No
other task's files or inherited caches edited; no installation or restart.

## Actual compiler result

```
python3 …/DS-047-capsule-domain/compile.py …/CapsuleDomain.lean CapsuleDomain
→ exit_code 0, 2.26 s, source SHA256 4a626922c25ebff3857bb9cf3d97b45f1858322a6922b65b6038441fa03f5b0c
```

## Exactly the contracted definitions and target theorems

```lean
noncomputable def mid (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def radius (a b d t : ℝ) : ℝ := (b - a) / 2 + d * Real.sqrt (1 - t ^ 2)
noncomputable def capsule (a b d : ℝ) : Set (ℝ × ℝ) := …
def unitSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
noncomputable def topSide / bottomSide / leftCap / rightCap …

noncomputable def capsuleHomeomorph (a b d : ℝ) (hab : a < b) (hd : 0 < d) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ)

theorem capsuleHomeomorph_apply … : capsuleHomeomorph a b d hab hd p =
    (mid a b + p.1 * radius a b d p.2, p.2)
theorem capsuleHomeomorph_symm_apply … : (capsuleHomeomorph a b d hab hd).symm p =
    ((p.1 - mid a b) / radius a b d p.2, p.2)
theorem capsuleHomeomorph_image_square … : capsuleHomeomorph a b d hab hd '' unitSquare = capsule a b d
theorem isCompact_capsule … : IsCompact (capsule a b d)
theorem interior_capsule … : interior (capsule a b d) = {p | |p.2| < 1 ∧ a - d*sqrt(1-p.2^2) < p.1 ∧ p.1 < b + d*sqrt(1-p.2^2)}
theorem frontier_capsule … : frontier (capsule a b d) =
    topSide a b ∪ bottomSide a b ∪ leftCap a d ∪ rightCap b d
```

Auxiliary in the same scope: `radius_pos`, `continuous_radius`, `mid_sub_radius`, `mid_add_radius`,
`radius_one`, `radius_neg_one`, `interior_unitSquare`, `frontier_unitSquare`, and the four image
lemmas `image_leftCap`, `image_rightCap`, `image_topSide`, `image_bottomSide`.

## Axiom audit (`#print axioms`, same run)

All six terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms.

## Proof outline

* The homeomorphism is a `Homeomorph` built from the global fiberwise map `x ↦ mid + x·radius` and its
  displayed inverse, with `radius a b d t ≥ (b − a)/2 > 0` everywhere; the round trips are the affine
  identities, and both directions are continuous (`Continuous.prodMk` plus `Continuous.div` on the
  strictly positive radius).
* `capsuleHomeomorph_image_square`: `|x| ≤ 1` and `radius > 0` give `mid − radius ≤ mid + x·radius ≤
  mid + radius`, which are exactly the capsule bounds via `mid_sub_radius`/`mid_add_radius`; conversely
  the capsule bounds give `|(p.1 − mid)/radius| ≤ 1`.
* Compactness: the square is compact and the capsule is its image under the homeomorphism.
* Interior: `Homeomorph.image_interior`, `interior_prod_eq`, `interior_Icc` reduce it to the image of
  the open square, i.e. the strict inequalities; the reverse direction divides by the positive radius.
* Frontier: `Homeomorph.image_frontier` with `frontier_prod_eq`, `frontier_Icc`, `closure_Icc` gives the
  four edges of the square; the four image lemmas identify their images with `leftCap`, `rightCap`,
  `topSide`, `bottomSide` (using `radius (±1) = (b − a)/2`), and `ac_rfl` reorders the union to the
  contracted formula.

## Boundary

This is the literal planar capsule parameter domain and its boundary/interior only.  It does not
implement the Whitehead map `δ`, import `WhiteheadTube`, choose a graph height, define `B_i` or the
Freedman diagonal tori, and it does not establish convexity or a homeomorphism from the Euclidean
closed disk.  `a, b, d` stay generic (the application values are not baked in).
