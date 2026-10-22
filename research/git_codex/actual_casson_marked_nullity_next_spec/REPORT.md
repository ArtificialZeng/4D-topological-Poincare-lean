# Original marked cut: exact next SAME-space nullity task

Status: **TARGET COMPILED; NO NEW NULLITY PROOF CLAIMED.** The proposed next module proves the original inner-torus signed child relation inside the existing working footprint. The original marked cut, of a different slope, remains OPEN.

## Source-start check

The original marked cut does start in `saSet T v`. It is `z ↦ innerTorPoint T v j (z, β)`, with literal local realization radii `(7/64, 3/16)`. The first radius is strictly below `normalRadius = 1/8`. More directly, `MarkedAtlas.gMap_markFwd` identifies the actual `saMarkedChart` on unit complex pairs with `innerOpenPoint` at radial coordinates `(0,0)`, which is this SAME `innerTorPoint`. Thus the native cut definition `u ↦ c ((u : ℂ), (β : ℂ))` uses the original marked inner torus; no new torus or diagonal marking is substituted.

This source inspection is reflected in the first frozen target, `originalCutStartsInSeamTarget`; its Lean proof is assigned to the next author, not claimed by this packet. Do not confuse this with `childTor`, whose literal radii are `(1/8,3/16)` and which lies on the physical boundary. The existing collar homotopy starts on that boundary and cannot simply be regarded as a map into the working footprint.

## Executable geometric module

The second frozen target is `interiorChildLineNullityTarget`. It asks, from only original `T`, no-terminal-vertices, `v`, `j`, angular marks `α,β`, and `k = ±1`, for an actual continuous null homotopy in SAME `saSet T v`, starting at

`θ ↦ innerTorPoint T v j (α * phaseCoordinate θ ^ (-epsZ (T.sign 1 v j) * k), β * phaseCoordinate θ ^ k)`.

No successful null homotopy, desired atlas extension, or replacement marking is an input. Suggested fresh author scope: `claude/research/git_claude/actual_interior_child_line_nullity/`. The fully actionable proof contract is [TASK.md](TASK.md).

Use the actual finite-block SDR at fixed time `s = 1/8` on the existing depth-one `childTransport`, before applying `blockIn`. `transport_good` gives boundary membership, and the existing non-outer-mark argument supplies the other premise of `ThreeStageMeridian.track_props`. Since `0 < s < 1`, the pushed transport is off the core and off the physical boundary, hence lies in the depth-one interior part of SAME `saSet`. Its endpoints are the SDR-pushed original face torus; its basepoint track is the SDR-pushed original child longitude.

To null that basepoint track, construct its actual SDR cylinder for `r ∈ [0,s]`. At `r = 0`, use the corrected child seam and the strict normal radius `meridianRadius = normalRadius / 2`, together with `childTransport_track`, `seam_one`, and `seam_mem_saSet`. At positive time use `track_props` and `child_mem`. The zero edge is the SAME corrected `depthTwoLoop`; consume the newly proved `depthTwoContractionInSeam_holds`. This reuses the new working-space contraction, not the old complement-valued existential nullity.

Now use `lineLoop_null_core` / `lineLoop_null` in the subtype `saSet T v`. These already handle the moving basepoint track, angular translations and `k = ±1`. They yield the signed line relation on the pushed torus.

The final adapter is a concrete local radial interpolation, not an arbitrary collar homeomorphism. `C = portRadius / (portRadius - normalRadius) = 2` and `coefficient C a b = min 1 (max 0 (C*(a-b)/a))`. At the original face radii `(a,b) = (1/8,3/16)`, the two coefficients are `0` and `2/3`. The actual SDR at `s=1/8` therefore has radii `(7/64,23/128)`, whereas `innerTorPoint` has `(7/64,24/128)`. Interpolate the second radius positively between these two values, keeping the first fixed. This remains inside the original local piece, in physical interior because `7/64 < 1/8`, and off both local core axes because both radii stay positive. Preserve both original angle factors literally. The next author must prove these equations using `realization_localHomotopy`, `homotopyAmbient_fst/snd`, and `realization_circlePatch`; these calculations are not additional hypotheses.

## Precise remaining obstruction to the original cut consumer

The signed line relation is slope `±(-eps,1)`, equivalently the child relation `Z^eps = W` after the appropriate based-loop identifications. The original marked cut is slope `(1,0)`. The old proof explicitly uses a separate `W`-meridian nullity before deducing `Z`-nullity: see `CoordinateLoops.wLoop_null_base` and `coordinateLoops_holds`.

That old meridian filling goes through `lemma41_meridian_filling` / depth-zero `LongitudeNull.longitudeAt`. The present footprint has depth-one interiors, depth-two interiors and their seams; it supplies no depth-zero route. Moving the child transport into the interior does not remove this separate requirement. Thus even successful completion of both new frozen targets does NOT prove `originalMarkedCutNullityGoal` or the native immersed-cap nullity input. A genuine SAME-working-space meridian null homotopy, or a rigorous obstruction showing that the chosen footprint is insufficient, remains to be established. The absence of depth-zero charts alone is not a non-nullity proof. No such impossibility result is claimed.

## Exact APIs and provenance

Paths below are relative to `/Users/zeng/Lean4D-worktrees/claude/`. Exact immutable commits and source hashes for every selected source are in [SOURCE_PINS.json](evidence/SOURCE_PINS.json).

| Source | Exact relevant API / location |
|---|---|
| `research/git_claude/actual_seam_working_nullity/source/SeamNullity.lean` | namespace `Poincare4D.ActualSeamAtlasNullityDispatch`; `pushOffInterior_holds`, `depthTwoContractionInSeam_holds`; proof `c42c3d0e987620923b2d90b45809e7bf01df4cf5` |
| `research/git_claude/actual_three_stage_smooth_atlas/source/SeamAtlas.lean` | `saSet` line 169; `seam_mem_saSet` 241; `saMarkedChart` 267; `seamAtlas_holds` 300 |
| `research/git_claude/actual_three_stage_smooth_atlas/source/MarkedAtlas.lean` | `gMap_markFwd` 360; actual marked-chart membership 379 |
| `research/git_claude/actual_three_stage_smooth_atlas/source/SmoothAtlasTarget.lean` | `annulusMark` 204; unit-pair radial coordinates are zero |
| `research/git_claude/actual_three_stage_meridian/source/ChildTorus.lean` | `lineLoop_null_core` 86; `lineLoop_null` 260; `child_mem` 319; `seam_one` 383; `realization_circlePatch` 424; `childTransport` 531; endpoint/track equations 560, 578, 593; `depthTwoLoop` 636 |
| `research/git_claude/actual_three_stage_meridian/source/ThreeStageMeridian.lean` | `realization_localHomotopy` 58; `homotopyAmbient_fst/snd` 68,76; `track_props` 239 |
| `research/git_claude/actual_three_stage_meridian/source/Transport.lean` | actual `transportFun` 940; `transport_good` 1108 |
| `stable435/formal/Poincare4D/FiniteKinkRetraction.lean` | `homotopyFun` 77; continuity 80; local formula 96; time-zero formula 110 |
| `stable435/formal/Poincare4D/GlobalPlumbingRetraction.lean` | `C` 22 |
| `stable435/formal/Poincare4D/LocalPlumbingRetraction.lean` | `coefficient` 22; `homotopyAmbient` 112 |
| `research/git_claude/actual_distinguished_torus_pi1/source/CoordinateLoops.lean` | missing separate meridian input at `wLoop_null_base` 211 and `coordinateLoops_holds` 239 |
| `research/git_claude/actual_torus_product_neighborhood/source/TorusNeighborhoodTarget.lean` | `innerTorPoint` 120; boundary defect 143; old collar target 162 |
| `research/git_claude/native_torus_generator_immersed_cap/source/ImmersedCapTarget.lean` | original `cutLoop` 55; cap consumes its actual nullity |

The accepted new supplier gate is `9b8155f48ff317722e849ba6c92679295958cf21`, ALL19, with final report `7818c5d3dee56ac14cc4d7aa11b4d737eb32b24b`. Selected source/snapshot/log/object bindings were checked; no entire dependency bank was rehashed or rebuilt. The supplier report explicitly preserves its earlier unrecorded scratch-probe failure; this packet is an interface check, not a new audit of that proof.

## Target compilation and scope

`source/InteriorMarkedLineTarget.lean`, namespace `Poincare4D.ActualCassonMarkedNullityNextSpec`, is frozen at SHA256 `f42df4a648bb41dfa1a7ad1f39db0e0cbb14d5a77e0adcd8dd0007121d5c0bb8`. `build/InteriorMarkedLineTarget-001.json` records official Lean 4.35 exit 0, zero warnings, and std3 definition dependencies. This checks the exact proposed types only. No theorem discharging either new target is present. The environment prepends only this packet's object directory to the accepted supplier environment; no dependencies were compiled. Existing native adapter `fb91fee87a42fa84d5be9b0dd01a563d8de18231` is not rebuilt or changed.

`originalMarkedCutNullityGoal`, `nativeCutNullityGoal`, full infinite Casson standardness and DET remain OPEN. Original expert Freedman semantic certification: NOT_REVIEWED. No model was launched, no author source was edited, and no task was dispatched by this packet.
