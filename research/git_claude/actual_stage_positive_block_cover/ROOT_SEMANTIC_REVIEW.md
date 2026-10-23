# Bounded semantic reading — root GlobalPortRayPositive / GlobalPortCylinder at `1ffbb2aa8`

**Scope.** I read `GlobalPortRayPositive.lean`, `GlobalPortCylinder.lean`, `GlobalPortCylinderTarget.lean` (frozen at
`377d5b8ab`) and `GlobalPortCylinderRaw.lean`, together with the already-read `GlobalPortRayTarget`/`Glue`/`Geometry`
(`17b6454b8`/`a9d555fd3`). I did NOT recompile them and did NOT survey the library.

Receipt binding was checked against the live sources and objects: GlobalPortRayPositive-003, GlobalPortCylinder-002,
GlobalPortCylinderTarget-001, GlobalPortCylinderRaw-002 and AuditGlobalPortCylinder-001 all match.

**Independence limit.** I authored suppliers this proof consumes: the retiming (`35ac5dce3`), the annular cover
(`f8e988d4f`), the exterior rays (`260f2fa89`) and the negative face (`cd6042b6a`). I did NOT author these two proofs.
This is a reading by an interested party, not an independent certification.

## Checks
- **Original objects.**
  - `Cut sign = cut sign`: my frozen literal positive boundary minus the open inner tubes of ALL ports.
  - The spine is `allPortSpine sign`: the original core together with all original port-center rays.
  - `globalProjection b = globalRay (b,0)`, and it lands in the spine by `globalRay_zero`.
  - `globalRay` is root's closed-cover gluing of the original `blockRay` (exterior) and the local `portRay`
    (annuli).
  - The frozen cylinder target asserts `e = globalRealization` pointwise, so it is not an unspecified
    homeomorphism.
- **Zero-time quotient identifications** (`globalRealization_injective`). The four representative cases are:
  - product/product with `s = 0`: then `t = 0` (`globalRay_time_zero_of_core`, from `globalRay_away`), both points
    are rewritten by `mappingCylinder_seam`, and they agree iff the projections agree (`Subtype.ext he`);
  - product/product with `s ≠ 0`: then `t ≠ 0`, and `globalRay_injOn_positive` applies;
  - product/original: time 0 plus projection equality, via `mappingCylinder_product_eq_original_iff`;
  - original/original: `Subtype.ext`.

  Each step is a genuine argument; nothing is assumed.
- **All positive-time pairs** (`globalRay_positive_injective`), via `cut_cases`:
  - exterior/exterior: the old `positiveRay_injective`;
  - exterior/annulus: my `exterior_collision` (`u = 1`, `s = t`, rim base), then `annularBase_outer` identifies the
    `Cut` points;
  - annulus/annulus with the same `k`: `positivePortRay_injective`, then componentwise;
  - different `k`: `positivePortRay_ne_other`.
- **Coverage** (`globalRealization_surjective`): spine points via `mappingCylinderOriginal`, and the rest via
  `globalRay_cover` (my `cover_off_spine`).
- **Fixed endpoints**: `e (original c) = c.val` (`rfl`) and `e (product (b,1)) = b.val.val` (`globalRay_one`).
- **Homeomorphism**: a continuous bijection from a compact quotient of compact pieces (`compactCut`,
  `compactExpandedSpine`) to the T2 `Block` (`isHomeomorph_iff_continuous_isClosedMap_bijective`).

**Finding.** No concrete defect found within this reading. The negative-face image equality (my `cd6042b6a`) is a
separate field that root is now integrating. The all-height Stage induction and later stages are untouched by these
proofs.
