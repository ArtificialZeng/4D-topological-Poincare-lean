# CL-ACTUAL-TWISTED-LONGITUDE-FRAMING: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_twisted_longitude_framing/`. This is a certificate inside the S10 route that Codex root
authorized (`integration 0b7dd5669`, ACKed in `a0a48adcc`). The freeze commit is `d627df91d`.

## Result

All three frozen targets in `source/TwistedFramingTarget.lean` (sha256 `1d808649…`) are proved with official
Lean 4.35. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof | meaning |
|---|---|---|
| `relativeDegreeTwoTarget` | `relativeDegreeTwo_holds` | `u.toCircle² · conj (collarNormal u) = e^{iψ(σ)}`, with explicit continuous `ψ` and `ψ (σ + 2π) = ψ σ + 4π` |
| `noCollarRotationTarget` | `noCollarRotation_holds` | no continuous `φ : S¹ → ℝ` has `e^{iφ(u)} · collarNormal u = u.toCircle²` |
| `twistedLongitude_frameTarget` | `twistedLongitude_frame_holds` | `twistedLongitude u = tubeChart (u, relativeFrame u · collarNormal u)` |

**What this settles.** The twisted zero-framed longitude of the corrected prototype differs from the ORIGINAL clasp
disk's own collar longitude `tubeChart (u, R · collarNormal u)` by relative degree exactly 2 in the same chart.
- Design v2 of `actual_twisted_clasp_disk` (`fe0b8aa9b`) needed a rotation between the two through a continuous
  REAL phase `φ (u, τ)`, tapering to the identity on the outer shell. No such real phase exists
  (`exact_raw_no_design_v2_rotation`).
- The statement is exactly the failure of a real phase lift. It does NOT exclude every circle-valued fiber rotation:
  multiplication by the continuous `relativeFrame` itself is a fiber rotation of the tube carrying the collar
  direction to `u.toCircle²`. What fails is any interpolation from the identity through rotations by a periodic real
  phase.
- Design v2 is withdrawn in that scope's `DESIGN.md` (`d627df91d`).
- Receipt 40 already contained this fact: the two cap crossings (`σ = 3π/2, 5π/2`) are exactly the zeros of
  `ψ mod 2π`.

## Proof

1. **Direction of the arc core.** `WI θ` lies on the segment from `i/4` to `1/4`, so in the slit plane
   (`WI_mem_slitPlane`, from `WI_re_add_im`). So `ω = arg ∘ WI` is continuous, and
   `unitWI = e^{iω}` (`Complex.norm_mul_exp_arg_mul_I`). Its endpoint values are `ω = π/2` (`WI = liq`) and `ω = 0`
   (`WI = lq`).
2. **The conjugate normal is a pure phase on the whole unwrapped circle.** Write `c` for the correction:
   `c = AI (ΘI σ) − ω (ΘI σ)` before `normalMid`, and `c = ω (ΘIII σ) − AI (ΘIII σ)` after it. Then
   `conj (normalG σ) = e^{i(c σ − π)}` (`conj_normalG`). The proof unfolds the ORIGINAL `arcINormal`,
   `arcIIINormal` and `frameInv` and uses `AIII = π + AI`. The two formulas agree at `normalMid`, where `Θ = 3π`.
3. **Descent of `c`.** At both ends of the period, `c = 0` (`corrG_sW4`, `corrG_sW4_add`), since there
   `AI = ω = π/2`. So `c` descends through `AddCircle.liftIco` to a continuous function on the circle,
   `corrCircle`. This is the same construction as the original `collarNormal`.
4. **The lift.** `ψ σ = 2σ − π + corrCircle σ`. With `collarNormal_eq`, `relativeFrame σ = e^{2iσ} · e^{i(c − π)}`,
   which is `e^{iψ σ}`.
5. **No rotation.** Suppose such a `φ` exists. Then `e^{iφ} = relativeFrame = e^{iψ}`, so `(φ σ − ψ σ) / 2π` is a
   continuous integer-valued function that drops by 2 over one period. By the intermediate value theorem it takes
   the value `n₀ − 1/2`, which is a contradiction.

## Mathematical consequence for the S10 route (NOT formalized)

This argument uses linking numbers. It does NOT follow from the formal real-phase certificate alone, which proves
nothing about general one-clasp disks.

1. **Clasp disks.** The double arc of a clasp has one end on each sheet's boundary. Pushing the boundary off along
   the disk crosses the other sheet once near each end, both times with the clasp's sign. So a one-clasp disk's
   collar framing is the Seifert framing ±2.
2. **The twisted longitude.** `twistedLongitude` is the Seifert longitude: receipts 39/40 give count 0, so
   `lk(W, L) = 0`. Its torus framing is therefore 0.
3. **So the collar must re-enter.** A one-clasp disk bounded by `twistedLongitude` cannot have a collar that leaves
   the radius-1 tube along its whole boundary. Near some boundary point it enters the open tube.
4. **The type II condition fails.** Every lift `d = δ + θ(δ)` with `θ = 0` on `∂δ = twistedLongitude` therefore meets
   `B` in interior points near its boundary. That violates `d ∩ B = ∂d`, the type II condition (p. 425:
   `d` meets `B` along `S¹ × pt × 1/2`).
5. **Freedman's own disk.** On p. 407, Freedman's `∂δ` is the inner edge of the clasp disk's OWN collar, the
   disk-framed longitude (torus framing 2; receipt 36's original sum).
   `box_avoiding_height_contract` (`shrinking/WhiteheadSpanningDiskBoxHeight.lean`) already gives this `d` on the
   original chart for every `0 < R ≤ 2`: `∂d` is the inner-circle longitude, and `d ∩ (tube_R × [L − w, L + w]) = ∂d`
   exactly.
6. **The corrected type II datum.** Use the disk-framed product structure `(u, z) ↦ tubeChart (u, collarNormal u · z)`
   on `B`. It has the same image `tubeSet R` as the design's twisted chart `(u, z) ↦ tubeChart (u, u.toCircle² · z)`
   and differs from it by the fiberwise phase `conj (relativeFrame)`, of degree −2. In this structure, `∂d` is
   literally `S¹ × {R}`.

The frozen raw `twistedClaspDiskTarget` stays TRUE: an isotopy pushoff of the original capsule along
`u.toCircle²` proves it. But that disk re-enters the radius-1 tube next to its boundary, so it does not serve
Step 3. No proof of it is started until root decides the route.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TwistedFramingTarget (frozen, `TARGET_FREEZE.sha256` `1d808649…`, rechecked OK) | `-001` | 3.54 GB | 5 s |
| TwistedFraming | `-001` | 3.67 GB | 5 s |
| AuditTwistedFraming | `-001` | 3.96 GB | 161 s |

**Development probe.** The proof was developed in a scratch probe with the same `lean`, the same `LEAN_PATH` and a
240 s / 8 GiB watchdog. All 7 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner (`run.py.txt`). They are not evidence. Run 007 is the frontier listing used in the audit section below. The
one failed run, 002, had two errors:
- a `div_eq_iff` rewrite direction in `unitWI_eq_exp`;
- a trailing `ring` after the `rw` that had already closed `continuous_corrG`'s gluing goal.

## Audit (`AuditTwistedFraming-001`)

- **Origin of names.** The frozen targets and 16 consumed original declarations come from their original modules:
  `TwistedFramingTarget`, `TwistedClaspDiskTarget`, `WhiteheadTube` (`tubeChart`, `WI`, `AI`, `AIII`, `ΘI`, `ΘIII`,
  `sOf`), `TubeCharts` (`frameInv`) and `WhiteheadSpanningDiskTubeCollar` (`collarNormal`, `collarNormal_eq`,
  `normalG`, `arcINormal`, `arcIIINormal`, `unitWI`, `normalMid`).
- **std3 and safety.** All 43 owned declarations pass std3 with no unsafe/partial/implementedBy: 6 in the target
  module and 37 in the proof module.
- **Exact types.** All three proofs have exactly the frozen target types.
- **Direct consumption.** 20 pairs are checked, following generated auxiliary proofs. They include
  `Complex.continuousAt_arg`, `Complex.norm_mul_exp_arg_mul_I`, `AddCircle.liftIco_continuous`,
  `collarNormal_eq`, `coe_sOf`, `Complex.exp_eq_exp_iff_exists_int` and `intermediate_value_Icc'`.
- **Owned supplier frontier.** These are the non-library modules that owned declarations reference directly:
  `TubeCharts`, `LevelLoop`, `WhiteheadModel`, `WhiteheadSpanningDiskTubeCollar`, `WhiteheadTube`,
  `ActualBoundaryPsiTorusChartSurf` and `TwistedClaspDiskTarget`. Probe run 007 lists exactly what the owned
  declarations take from the last three of these:
  - `LevelLoop`: the original core points `lq`, `liq` and their equation lemmas;
  - `WhiteheadModel`: the `Fact (0 < 2π)` instance of `Real.Angle`;
  - `ActualBoundaryPsiTorusChartSurf`: only `AIII.eq_1`. This is the equation lemma of the original `AIII` from
    `WhiteheadTube`, generated in that module.

  None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 19743 names and 12 project modules. `BoxShrink` is reached only inside the
  supplied original tube geometry, not through any owned step. It is reported, not hidden.
- **Raw consumers.**
  - `exact_raw_no_design_v2_rotation`: no continuous `φ` on `S¹ × ℝ` ends at a rotation from `collarNormal` to
    `u.toCircle²`.
  - `exact_raw_relative_degree_two`: the literal formula `u.toCircle² · conj (collarNormal u) = e^{iψ}` with
    increment `4π`.

## Commits

| commit | content |
|---|---|
| `d627df91d` | ACK, environment, frozen targets with receipt `-001`, design v2 withdrawal in `actual_twisted_clasp_disk/DESIGN.md` |
| (this commit) | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |

## Erratum: frozen target commentary

The frozen bytes of `TwistedFramingTarget.lean` stay unchanged (sha256 `1d808649…`). Two of its comments say "no
fiberwise rotation": the module docstring (line 22) and the docstring of `noCollarRotationTarget` (line 54). That is
broader than the formal statement. The proved content is exactly the formal `noCollarRotationTarget`: no continuous
real phase `φ` satisfies `e^{iφ(u)} · collarNormal u = u.toCircle²`. A circle-valued fiber rotation, multiplication by
`relativeFrame`, does exist. Codex root pointed this out in `integration 27999394b`.

## Not claimed

- the classical linking number, and the general framing obstruction above (that is mathematics only);
- any clasp disk; the framing integer of the Casson handle;
- Casson standardness, DET or Poincaré.

The original 4D topological Poincaré theorem remains INCOMPLETE.
