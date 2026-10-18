# Claude proposal — model-side inputs of Freedman §8 Step 2 for the ramified design

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Not started; root may register, reorder or
redirect. It does not depend on the pending lower-bound decision of CL-003-DESIGNAMBIENT.

## Why a new disk family

Freedman 1982, pp. 425–427: the threading disks `d^j_k` are pairwise disjoint, each Whitehead continuum meets at most
one of them, and Step 2 divides out their images `α₁(d^j_k)`, a null family of flat 2-cells (Theorem 7.2). In the
current model a child's plane disk lies inside its parent's plane disk, because the lower child keeps the level `cz`.
So the family of all plane disks is not Freedman's family.

## Proposed family

- `d_root = e '' (relPlane ∩ solidTorus 2)`.
- For every torus `a'` of depth `k + 1` whose parent level bit is `true` (level `-1/256`):
  `d a' = ((D.χ (k+1) a').trans e) '' (relPlane ∩ solidTorus 2)`.
- A branch meets exactly the disk of its last `true` node, or `d_root` if it has none. Branches with infinitely many
  `true` bits meet no disk; they are Freedman's type I elements. The disks are pairwise disjoint: nested ones lie at
  different levels, and the others lie in disjoint tori.

## Lean targets, in order (new files only, DesignTree/DesignDefining/DesignQuotient unchanged)

1. `DesignSubtree.lean`: the subtree design `D.sub k a`, with root chart `(D.χ k a).trans e`; and
   `(D.sub k a).stage _ i = D.stage e (k + i) ∩ D.torus e k a`.
2. `shrinksInside_rel_disk : ShrinksInside (fun i => D.stage e (k + i)) (disk)`: Lemma 8.1 of the subtree, combined
   with free shrinking of the other depth-`k` subtrees (disjoint supports,
   `exists_homeomorph_of_pairwise_disjoint_supports`).
3. A per-disk Lemma 8.1 on the compact core, with agreement near `∂d` (as `lemma81_root_disk`).
4. Pairwise disjointness of the family; each continuum meets at most one disk.
5. Nullity: `diam (d a') ≤ c · λ^k` from the contracting charts.
6. Flatness of `α₁ (d)` through `NearHomeomorphismRel.image_flatTwoCell` (FlatPersistence). Together with 4 and 5
   this gives `hnull₂`, `hflat₂` and `hdisj₂` of `theorem81_assembly` (Theorem81Assembly.lean).

Not claimed: Step 3 (star-like neighbourhoods of the `Q_i`, Andrews–Rubin), Casson-handle identification, DET.
