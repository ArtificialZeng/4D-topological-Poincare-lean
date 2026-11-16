# B2S5 Euclidean GP imports and precise residual suppliers

No object was copied and no environment was changed. The following are the exact author-source statements requested for import or re-proof in this environment family. Namespace: `Poincare4D.GPL`; `E = ℂ × ℂ`, `disk = closedBall 0 1`. Their definitions and full qualified paths are recorded below.

## theorem exists_small_finite_transverse

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_general_position/source/GPLRegular.lean:156`.

```lean
theorem exists_small_finite_transverse {ι κ : Type*} [Countable ι] [Countable κ]
    (f : ι → ℂ → E) (g : κ → ℂ → E)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (I : ι → Set ℂ) (J : κ → Set ℂ)
    (hI : ∀ i, IsCompact (I i)) (hJ : ∀ j, IsCompact (J j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i j,
      {p : E | p.1 ∈ I i ∧ p.2 ∈ J j ∧ f i p.1 + v = g j p.2}.Finite ∧
      ∀ z ∈ I i, ∀ w ∈ J j, f i z + v = g j w →
        SheetTransverse (fun x => f i x + v) (g j) z w
```

## def diskTransversalityTarget

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_general_position/source/GPLStatements.lean:99`.

```lean
def diskTransversalityTarget : Prop :=
  ∀ (f g : ℂ → E) (F : Set E) (ε : ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ z ∈ disk, Function.Injective (fderiv ℝ f z)) → NormalOnDisk g →
    IsClosed F → 0 < ε →
    (f '' sphere 0 1 ⊆ F) →
    (∃ U : Set E, IsOpen U ∧ F ⊆ U ∧
      ∀ z ∈ disk, ∀ w ∈ disk, f z ∈ U → f z = g w → SheetTransverse f g z w) →
    ∃ (H : ℝ → E ≃ₜ E) (K : Set E),
      SmallIsotopy H K ε ∧ Disjoint K F ∧ FixesNear H F ∧
      {p : ℂ × ℂ | p.1 ∈ disk ∧ p.2 ∈ disk ∧ H 1 (f p.1) = g p.2}.Finite ∧
      (∀ z ∈ disk, ∀ w ∈ disk, H 1 (f z) = g w →
        SheetTransverse (fun x => H 1 (f x)) g z w)
```

## theorem c1_sheet_stability

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_general_position/source/GPLStable.lean:101`.

```lean
theorem c1_sheet_stability {C : Set E} (hC : IsCompact C) {f g : ℂ → E}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ht : ∀ p ∈ C, f p.1 = g p.2 → SheetTransverse f g p.1 p.2) :
    ∃ m R δ : ℝ, 0 < m ∧ 0 < R ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ p ∈ C, m ≤ max ‖f p.1 - g p.2‖
        |((fderiv ℝ f p.1).coprod (fderiv ℝ g p.2)).det|) ∧
      (∀ p ∈ C, ‖(fderiv ℝ f p.1).coprod (fderiv ℝ g p.2)‖ ≤ R) ∧
      ∀ f' : ℂ → E,
        (∀ p ∈ C, ‖f' p.1 - f p.1‖ < m / 2) →
        (∀ p ∈ C, ‖fderiv ℝ f' p.1 - fderiv ℝ f p.1‖ < δ) →
        ∀ p ∈ C, f' p.1 = g p.2 → SheetTransverse f' g p.1 p.2
```

## What these statements do and do not supply

`SheetTransverse f g z w` means the determinant of the coprod of the two real
derivatives is nonzero. `NormalOnDisk g` already asserts immersion, finite
off-diagonal coincidences, transverse sheets and no triple points.
`SmallIsotopy` includes smooth joint forward/inverse families, common compact
support, stationary ends and displacement bounds. `FixesNear` is equality on
an open neighbourhood of the named closed set.

1. The regular-value theorem gives finitely many transverse intersections of
   two families of sheets under a translation of one family. It does not itself
   construct a single relative normal filling from an arbitrary disk map.
2. `diskTransversalityTarget_holds` (GPLDisk.lean:13) moves an ALREADY immersed f
   against an ALREADY normal g. Its good fixed-neighbourhood hypothesis is an
   input. An ambient diffeomorphism of f preserves its self-coincidences and
   differential rank. This is not a producer of a generic immersed filling.
3. `c1_sheet_stability` preserves transverse sheet contacts under controlled
   C1 perturbation; it is useful in a finite relative chart assembly. That
   assembly, the initial immersion and avoidance of the curve obstacle are
   still needed here.

## Exact suppliers remaining after the local radius-separation proofs

`EuclideanNormalFillingInput` in source/B2SDiskReparam.lean is the precise
relative general-position supplier needed: for every actual `DiskInput E4`,
a smooth filling with SAME boundary values, image in `D.V \ D.A`, injective
manifold derivative on the disk, and a finite set of unequal coincident source
pairs. It asks no pre-existing immersion of the arbitrary input disk. It needs
relative boundary rank adjustment, generic immersion/self-transversality,
compactness and avoidance of the closed countable smooth-curve obstacle.
This theorem remains OPEN; the three cited results are ancestors, not an
already checked proof of it.

`FiniteSourceShiftInput` in the same module is a separate planar source supplier:
for any finite collection of points strictly inside the unit disk, every small
common displacement is realized at those points by a C∞ diffeomorphism of ℂ,
compactly supported inside that disk, preserving the disk and fixing its boundary.
The sign convention is ψ(p)=p-b. This is not the ambient FOUR-dimensional
`GPLSupported` target. Its required source version can be re-proved here or
imported under a non-colliding module name. Estimated proof size M (100–250
lines with a suitable global inverse/flow API), not advertised as a 40-line proof.

The local results `exists_small_separating_center`, `radialDiskOfReparam` and
`radiusReparam_of_source_shifts` carry the remaining radius argument: a small
center avoids finitely many perpendicular bisectors, a supported source shift
separates every interior double pair, boundary pairs are already separated by
boundary injectivity, and precomposition preserves immersion and the disk image.
The conditional theorem `euclidean_radial_of_suppliers` exposes BOTH needed
suppliers. It is not an unconditional proof of B2S5Disk.

## Environment disposition

The accepted chart modules belong to the author's separate environment family.
No new B2S proof imports them, assumes their implementation, or copies their
objects. The original RadiusTarget collision and its affected assembly theorem
remain excluded. Import staging/re-proof selection belongs to the lead.
