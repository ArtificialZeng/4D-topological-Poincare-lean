# REPORT — CL-ACTUAL-POSITIVE-RAY-OPEN

- Contract: integration `a4d8e0e5f`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_positive_ray_open/`.
- Commits: ACK `cf52f2956`, freeze `7d92c9717` (committed BEFORE the proof), proof `f83202f09`.
- Status: AUTHOR_VERIFIED.

**Part 1 (bounded review).** `b095bf319` in `actual_native_clearing_milestone_review/DELTA_ANNULAR.md`:
- `1800e0943` + `4ff274fa4` are PASS_WITH_SCOPE, with no defect.
- Checked: the same `G`/`K` gives all-time full-foot fixing; compact `A` and the zero-section separations are derived;
  the three tube-lemma minimum radii are positive, on closed disks; the isotopy direction is inverse; `A` is the
  original set and `G` does not fix it.
- The end-circle separation is an explicit, inherited premise.
- Disclosure: I supplied `fullBand` (`0c2c12779`) and `nativeBand` (`ec0811eef`), so independence covers root assembly
  only.

## Theorems (`source/PositiveRayOpen.lean`)

| theorem | line | statement |
|---|---|---|
| `positiveRayOpenTarget_holds : positiveRayOpenTarget` | `:130` | the whole target |
| `exact_consumer` | `:137` | the frozen raw consumer |
| `isOpenEmbedding_positiveRay sign` | `:101` | `IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)` on the EXISTING `PositiveBoundary sign × PositiveTime` (`PositiveTime = (0,1]`, unchanged), into the ORIGINAL `Block sign` |
| `range_positiveRay sign` | `:37` | `range positiveRay = (range FiniteKinkCore.coreDisk)ᶜ`, from root's `positiveRay_away` and `positiveRay_cover` |
| `positiveRay_eq_presentation` | `:114` | `positiveRay p = (blockPresentation sign).realization (mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2))`, by `rfl`: the positive product chart of the ACTUAL presentation (`dbd9f7237`) |
| `isOpenEmbedding_cylinderProduct sign` | `:118` | the positive product part of the ordinary `MappingCylinder (blockProjection sign)` is an open embedding (pulled back by `realization.symm`) |

There are no premises.

## Proof (no injectivity of the projection is assumed)

1. `blockRay : PositiveBoundary × I → Block` is continuous. The domain is compact (root `compactPositive`) and the
   target is the T2 original quotient, so it is a CLOSED map (`Continuous.isClosedMap`).
2. `V := (range coreDisk)ᶜ` is open, because `range coreDisk` is compact. `blockRay⁻¹' V` is EXACTLY the positive times
   (`mem_preimage_iff` `:55`):
   - at `t = 0`, `blockRay` gives the projection, which lies in the core (root `blockRay_zero`);
   - at `t ≠ 0`, it gives a `positiveRay` value, which lies off the core (root `blockRay_positive`,
     `positiveRay_away`).
3. `restricted := V.restrictPreimage blockRay` is continuous and closed (`IsClosedMap.restrictPreimage`). It is
   bijective, by root `positiveRay_injective` and `positiveRay_cover`. So it is a homeomorphism
   (`isHomeomorph_iff_continuous_isClosedMap_bijective`, `:88`).
4. `positiveRay = val ∘ restricted ∘ g`, by `rfl`, where `g` lifts through the embedding `(0,1] ↪ I` (`timeIn` `:46`).
   This is an embedding, and its range is `V`, which is open. That gives an open embedding.
5. Clause 4: `mappingCylinderProduct ∘ timeIn = realization.symm ∘ positiveRay`, an open embedding.

The DG full-product embedding lemma, which needs an embedding projection, is NOT used.

## Consumer and scope

Root's original annular open normal neighbourhood can combine:
- canonical `ExplicitFiniteTubeInterior.isOpenEmbedding_interiorBoundaryTube`;
- `actualAttachingTubeMain`;
- this open positive-ray chart with the positive clock interval.

This fills the open-image gap left by `fullBand`, which is only a closed embedding. Not claimed: prescribed framing,
actual Casson moves, 4.3, DET. The original theorem is OPEN.

## Evidence

- **Official 4.35 builds** (root `4ff274fa4` `actual_relative_annular_full_feet` LEAN_PATH verbatim, own objects
  prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `c3da6da0…` | `b7e09cb4…` |
  | Raw-001 | `da0d2dcc…` | `c1ac010f…` |
  | Proof-001 | `c2d84578…` | `9973bf31…` |
  | Gate-001 | `fa226bac…` | `88cebdaf…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001:**
  - ALL18 owned declarations (private 0, generated 0), every one std3;
  - no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 39,680;
  - `@exactRaw`;
  - 11 direct USES.
- **Direct pins only.** Root `dbd9f7237` `KinkyBlockCylinderMain/Map/Boundary/Descent/Positive/Injection`. Each olean
  matches its receipt, and each receipt's source matches both the commit blob and the live file.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–006. Runs 001 and 004 failed and are retained.
