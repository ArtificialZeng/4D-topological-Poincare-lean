# DS-048 COMPLETE — original longitude disk: compact embedded carrier and boundary

**Scope**: `research/git_deepseek/DS-048-original-span-disk/OriginalSpanDisk.lean`, namespace
`DS048OriginalSpanDisk`, with the packet's `environment.json`/`compile.py` and its own receipts.
Importers only: `CapsuleDomain` (DS047 `bc9ea05a`) and `WhiteheadSpanningDiskHeight` (Claude
`8633fec3`/`fdaf5cd2`, bank `/Users/zeng/Lean4D-worktrees/claude/.lake/dev-objects`).  Neither
producer was modified or rebuilt; the original `spanDomain`, `spanEdge`, `spanInner`, `heightLift`,
`tubeChart` are used unchanged.

## Actual compiler result

```
python3 …/DS-048-original-span-disk/compile.py …/OriginalSpanDisk.lean OriginalSpanDisk
→ exit_code 0, 2.49 s, source SHA256 23570ef427bb29c468eb291e09e82eff34fa4a8a1c988bfafb5cc916ef9b7f13
```

## Terminals proved (all real bodies)

1. Parameter identification and topology transport:
```lean
theorem capsule_spanDomain : DS047CapsuleDomain.capsule spanA spanB spanD = spanDomain
theorem isCompact_spanDomain : IsCompact spanDomain
theorem interior_spanDomain : interior spanDomain = spanInner
theorem frontier_spanDomain : frontier spanDomain = spanEdge
```
2. Closed embedding and homeomorphism onto the very image of the literal lift, for `ε > 0`:
```lean
theorem isClosedEmbedding_lift (ε : ℝ) (hε : 0 < ε) (y₀ : ℝ) :
    IsClosedEmbedding (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p)
noncomputable def spanLiftHomeomorph (ε) (hε) (y₀) :
    spanDomain ≃ₜ Set.range (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p)
theorem spanLiftHomeomorph_apply : (spanLiftHomeomorph ε hε y₀ p).val = heightLift … p
```
3. Square parametrization of the original parameter domain and of the embedded image:
```lean
noncomputable def squareHomeomorph : DS047CapsuleDomain.unitSquare ≃ₜ spanDomain
theorem squareHomeomorph_apply : (squareHomeomorph p).val =
    (DS047CapsuleDomain.mid spanA spanB + p.val.1 * DS047CapsuleDomain.radius spanA spanB spanD p.val.2, p.val.2)
noncomputable def squareParametrization (ε) (hε) (y₀) :
    DS047CapsuleDomain.unitSquare ≃ₜ Set.range (fun p : spanDomain => heightLift … p)
theorem squareParametrization_apply : (squareParametrization ε hε y₀ p).val =
    heightLift (fun q => y₀ + spanHeight ε q) (squareHomeomorph p).val
```
4. The original core as the lifted frontier, and the torus containment:
```lean
theorem lift_image_frontier (ε y₀) :
    heightLift (fun q => y₀ + spanHeight ε q) '' frontier spanDomain =
      Set.range (fun u : Real.Angle => (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient))
theorem lift_image_subset_solidTorus (ε) (hε : 0 < ε) (y₀) (hy : |y₀| + ε ≤ 2) :
    (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p) '' univ ⊆ solidTorus 2
```

## Axiom audit (`#print axioms`, same run)

All ten terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms, no assumed compactness/embedding/homeomorphism/boundary identity.

## Proof outline

* `capsule_spanDomain` is definitional: `spanCap t = spanD * sqrt (1 − t²)` and the capsule formula
  are the same term; `spanA < spanB` and `spanD_pos` are the proved generic constants.
* Compactness, interior and frontier transport immediately: DS047's `isCompact_capsule`,
  `interior_capsule`, and `frontier spanDomain = closure spanDomain \ interior spanDomain =
  spanDomain \ spanInner = spanEdge` (`closure_sdiff_interior`, closedness from compactness).
* Closed embedding: continuous lift (`continuous_heightLift_spanHeight`) plus injectivity on
  `spanDomain` (`injOn_heightLift_spanHeight hε`) on a compact domain into a T2 space
  (`Continuous.isClosedEmbedding`); the homeomorphism onto the range is
  `Continuous.homeoOfEquivCompactToT2` with the evident surjection onto the image.
* Square homeomorphism: restrict the global `capsuleHomeomorph` via
  `capsuleHomeomorph_image_square` and `capsule_spanDomain`, both directions continuous.
* Boundary: rewrite `frontier spanDomain` to `spanEdge` and apply Claude's
  `heightLift_spanHeight_image_spanEdge`; the torus claim is the pointwise
  `heightLift_spanHeight_mem_solidTorus`.

## Unresolved inputs / boundaries

Nothing in this scope assumes the desired conclusions.  **Not** claimed: the graph image's ambient
frontier (it has empty interior in dimension four — the core is the image of the parameter frontier,
not an ambient boundary), local flatness, collar removal, avoiding the child tube, Cantor-level values
on hatched disks, or any tube-intersection/height control (Claude's).  No installation, restart,
dependency rebuild, push or duplicate worker.

## Attribution

Parameter domain and its geometry: DS047, DeepSeek `bc9ea05a`.  Original spanning map, height lift,
injectivity criterion, edge image and torus containment: Claude `8633fec3` and `fdaf5cd2` (module
`WhiteheadSpanningDiskHeight`, bank `.lake/dev-objects`).  This task is only the join.
