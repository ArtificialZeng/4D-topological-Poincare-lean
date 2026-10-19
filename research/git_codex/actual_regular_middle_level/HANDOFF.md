# Handoff — actual original interior regular middle level

- Task: CX-ACTUAL-REGULAR-MIDDLE-LEVEL.
- Author: Codex (not external Claude / DeepSeek).
- Proof: `17c3f98384ef63523619a4b37a10efb31b6779a5`.
- Status: AUTHOR_VERIFIED; official 4.35 source compilation and all66-owned gate PASS.
- Scope: only `research/git_codex/actual_regular_middle_level/`.
- Exact specification was saved in task.md and sent to root BEFORE proof.

## Closed actual geometry

The literal point set, with its unchanged subspace topology, is

```lean
InteriorLevel U g c :=
  {w : CappedCylinder (U : Set P) // g w = c ∧ nativeModel.IsInteriorPoint w}
```

There are no hidden regularity, chart, ambient manifold, flow or submersion
certificates in this point set.

1. `exists_actual_interior_level_chart U g hg c w hreg` produces a genuine
   `OpenPartialHomeomorph (InteriorLevel U g c) Euclidean4` containing w.
   Its regularity input concerns ONLY THE SELECTED ORIGINAL POINT w; no
   all-level regularity was substituted for it.
2. `interiorLevelEuclideanChartedSpace U g hg c hr` and
   `interiorLevelEuclideanIsManifold U g hg c hr` produce the actual covering
   Euclidean4 atlas and compatible C∞ manifold structure on this same point set.
   Here, and only for the global atlas, hr explicitly asserts that every point
   of this literal interior level is noncritical in the original native W.
3. `interiorLevelEuclidean_inclusion_smooth` proves smoothness of the literal
   inclusion back into the original native capped W, using THAT SAME Euclidean4
   atlas. The change from the reference MorseModel4 atlas is proved compatible
   by a real continuous linear model change and its smooth identity map.
4. `actualHeightLevel_has_chart` is a nonvacuous original-cap test: P=Euclidean4,
   U=all P, physical height c=1/2, actual point w=(0,1/2). Its native interior
   membership and original nonzero derivative are proved. The derivative proof
   uses the orientation-correct native Icc unit vector, not a false constant
   Euclidean identification.

The full inferred types and printed axioms are in build/Audit-001.log; the exact
pointwise source type is also in PointwiseLevelCharts.lean and task.md.

## Proof route / faithful source correspondence

The actual native open interior `intrinsicInterior nativeModel ∞` is recharted
by the existing reference InteriorAtlas machinery. MFDeriv.Interior and the
existing critical-point model-transport theorem prove agreement with the
ORIGINAL native derivative. The real reference regular-level/product-coordinate
IFT produces the local chart; its LevelAtlas produces the compatible smooth
level atlas, transported through a literal point-preserving subtype homeomorphism.

Boundarylessness is proved for the Euclidean model ON THE ACTUAL OPEN INTERIOR.
No Boundaryless model or manifold structure is asserted for the whole native W.
The regular slab product supplier `202f637e5` is NOT used to infer the dimension
or Euclideanity of a factor. No product-factor cancellation argument occurs.

## Actual validation / dependencies

- Official Lean 4.35.0 release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Five mathematical sources + Audit: EXIT 0, zero warnings.
- All 66 owned declarations, including generated proof/simp constants: only
  propext, Classical.choice, Quot.sound. Owned axioms / unsafe / partial /
  implementedBy rejected by the gate.
- Final hashes, exact commands, logs, durations and per-module counts are in
  verification.json. The preexisting reference object is not counted as new math.

Frozen namespace banks were complementary and incomplete. Run
`python3 prepare_dependencies.py` to create the private ignored symlink overlay.
Exactly ONE missing unchanged reference module Homeomorph.Transport is compiled
into that overlay; its command/source hash are in dependency-build.json. No
original source or object bank is modified and no library rebuild is performed.

**For a new consumer**, prepend BOTH this scope's `objects` AND its
`dependency_objects` to the existing LEAN_PATH (in that order). The latter
resolves the complementary DifferentialGeometry namespace banks and the one
reference object; adding only `objects` can reproduce the old missing-object
namespace diagnostic. The saved environment.json already contains the full
working order.

## Precise residual boundary

This addresses the INTERIOR-only manifold prerequisite of audit W02 before
W03 intersection data can be instantiated. The full level `{w // g w = c}` may
meet bottom(P) or top(U), and its original halfspace atlas / end transversality
remain separate work. No connectedness, simple connectivity, good fundamental
group, algebraic or geometric dual sphere, generic immersed disk family,
π₁-negligible complement, DET, 2/3 cancellation or proper product is inferred.
The complete original Freedman topological Poincaré theorem remains unproved
by this scope. No architecture, audit verdict or completion percentage changed.

The shared C index is released after this handoff commit. No unrelated path was
staged, no other worktree was changed, and no public remote operation occurred.
