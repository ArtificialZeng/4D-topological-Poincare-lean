# Actual free-face isotopy: next producer diagnosis

Status: completed bounded source-interface diagnosis, 2026-10-22; original raw theorem MISSING. Read-only analysis of W11; no Lean source edits, no builds, no Git, no model launches. The original `fullTubeCorrectionTarget` remains OPEN. The following obstruction concerns a proposed method, not that original existential theorem. The final producer below supersedes the preliminary inner-core-only proposal while preserving the early findings for provenance.

## Immediate finding for W11

Do not project the entire suspension family `E_t` through the already produced above-critical regular band `B` for all `t ∈ [0,1]`. The initial free face is not contained in `g > c`.

Write `ε = (A.qI p).ε = A.b/4`, `r = (A.qI p).r`, `δ = (A.qI p).δ`, and `χ = (A.DI p).χ = (indexTwoChart F p hk2).χ`. For a free-face point `(x,y)` with `‖x‖ = ‖y‖ = 1`, W11's actual formula is

`m₀ = recombine (sqrt(2ε+r²) • x) (sqrt(smoothCap ε r δ (2ε+r²)) • y)`.

By the literal definition, `smoothCap ε r δ (2ε+r²) = r²` (the coefficient of `smoothTransition` is zero). The Morse normal-form formula therefore gives

`g (χ m₀) = c + (r² − (2ε+r²))/2 = c − ε = c − A.b/4 < c`.

This is an exact algebraic consequence of the source definitions, not a numerical experiment or a separately compiled new lemma. CP1 supplies membership in the actual chart ball. Since a suspension path starts at identity, its initial rim has this height. The target explicitly requires `Icc lo hi ⊆ Ioo c c₃`, so its existing regular-band value/flow-to-level laws cannot be applied there. Smooth complete `B.flow` is defined on all points, but the formula `flow x (g x − s)` is not proved to land at level `s` outside the band.

Source anchors:

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_free_face_tube_correction/source/TubeCorrectionTarget.lean:57`: `freeFaceModel`; lines 188 onward retain existential `A,S,E,e,a,B,ψ,H` and the above-critical band.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean:2728`: literal `smoothCap`; line 679: `morseNormalForm_split`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_joint_rounding_contract/ActualJointRoundingContract.lean:19`: actual ratios `ε=b/4`, `r=sqrt b/2`, `δ=b/20`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean:47`: actual field/flow record; `value` only applies when both starting and target heights are in the regular band.

## Concrete producer direction under investigation

The original raw target is existential in `S` and `B`. It permits producing those fields with compatible local coordinate laws in this SAME original chart; it does not require proving a universal theorem about arbitrary independently chosen tubes. A promising stronger output is literal equality of the produced free-face image with `domeSubtube D₂ κ`, which would allow the level isotopy `K_t = id`. This equality is not yet proved.

For `a = ‖u‖² ∈ [0,2ε+r²]`, put `C(a)=smoothCap ε r δ a` and propose

`Q_t(u,y) = recombine u (sqrt((1−t) C(a) + t(a+2ε)) • y)`, `‖y‖=1`.

On the inner rounding region this is precisely the zero set of the normalized model family. Its endpoint keeps the negative coordinate and positive direction, and lies at `g=c+ε`. A band field with local coordinate value `(0,−v/‖v‖²)` has `dg(V)=-1`; its upward flow from `c+ε` to `s=c+R²/2` would send the endpoint to `χ(recombine u (sqrt(a+R²) • y))`, the intended original belt-tube formula. The same-chart type/coordinate and field-patching obligations are still being checked.

The cutoff boundary is a real obligation. Actual ratios give `r²=ε=b/4`, `a≤3b/4`, and candidate `‖Q_t‖²≤2b`, with equality at `t=1`, `a=3b/4`. The existing numerical construction locally sets `R₀=sqrt(2b)` (`UniformClusterRounding.lean:43`, with the square identity at line 55). Thus the candidate touches the inner cutoff boundary exactly at the terminal rim; it does not lie in the strictly smaller open ball. Further, the exported `exists_roundingData_with_scales` at line 208 does not retain that equality. A new producer must retain the actual stronger numerical witness or prove sufficient new bounds, and must prove the radial derivative formula at the cutoff seam before constructing an open positive-rate neighborhood. Do not replace these obligations with an assumed successful local flow, isotopy, or tube matching.

Numerical supplier: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_joint_handles/resume-010/UniformClusterRounding.lean`.

Human certification of the original full Freedman theorem: NOT_REVIEWED. No framing/DET or full-theorem completion is claimed.


## Final preferred route: retain the actual cutoff and use its positive radial derivative

The explicit linear interpolation `Q_t` above is a useful bound, but it is not the general trajectory of the actual rounded family. The exported `JointRoundings` record does not assert `R₀²=2b`. There is a better route that works with the existing numerical record and does not need that strengthening.

Use `b=A.b>0`, `ε=b/4`, `r²=b/4`, `δ=b/20`, `κ²=2ε+r²=3b/4`, and `a=‖u‖²∈[0,κ²]`. Set

- `C(a)=smoothCap ε r δ a`;
- `Δ=R₁²−R₀²>0`;
- `σ(a,w)=Real.smoothTransition ((a+w−R₀²)/Δ)`;
- `β(a)=C(a)−a+2ε`.

On the actual selected interior chart, with `w=‖v‖²`, the normalized family is the full scalar expression

`F(t,a,w) = 1/2 * [w − ((1−t)C(a)+t(a+2ε)) + (1−t)β(a)σ(a,w)]`.

This follows from `modelSublevelFamily`, `modelRoundedFunction`, the original Morse normal form, the actual correction formula, and `q.ε=b/4`. The formula includes the outer rounding cutoff; it is not a replacement definition of `normalizedFamily`. Transport it through the actual chart using the uniform selected-correction neighborhood and original model-on-core theorems. The model region needed below is strictly inside `R₁`, hence inside `R₂` and the original chart. In particular it lies in `correctionBall`, whose inclusion in `range(oldMap)` supplies the selected-branch theorem. Native tangent-vector identities must be transported by the derivative of this chart; a raw coordinate identification of tangent fibres is not a global trivialization.

The following are short mathematical deductions from the inspected source formulas, **not newly kernel-checked lemmas**:

1. For `0≤a≤3b/4`, `b/5 ≤ C(a) ≤ b/4` and `C(a)≥a−b/2`, so `β(a)≥0`. The first lower bound is `smoothCap_ge_sub`; the upper bound is `smoothCap_le_max_sub`. The second lower bound follows directly because `a−2ε−r²≤0` and `0≤smoothTransition≤1`.
2. Existing `q.big` gives `R₀²≥8b/5`. Existing `q.transition` gives `Δ>40δ=2b`. Therefore `R₁²>18b/5>2b`. This strict inequality is available for every actual `JointRoundings` record. No new scale-success hypothesis is necessary.
3. On `0≤t≤1` and `w>0`, the existing theorem `fderiv_modelSublevelFamily_direction_pos` gives

   `d_x F_t (recombine 0 v) = w * [1+(1−t)β(a) * smoothTransition'((a+w−R₀²)/Δ)/Δ] ≥ w > 0`.

   `smoothTransition_deriv_nonneg` is already proved. Thus the seam at `R₀` is handled by the **full derivative formula**, including the cutoff term. There is no need to assert that an open neighborhood lies within `‖m‖<R₀`.
4. `∂_t F = (C(a)−a−2ε−β(a)σ(a,w))/2 ≤ −b/8 < 0` on this domain. This is a new scalar inequality to formalize, using `C≤b/4`, `a≥0` and `βσ≥0`. It is not a property exported for arbitrary existing suspension fields.
5. At `w=C(a)`, `a+w≤b<R₀²`, so `σ=0` and `F≤0`. At `w=a+2ε`, `F≥0`. Strict radial monotonicity gives a unique root `w(t,a)` in `[C(a),a+2ε]`. At time zero the root is `C(a)`; at time one it is `a+2ε`. Its positive lower bound is `b/5`; its upper bound is `5b/4`. The scalar implicit-function theorem gives local smoothness, with uniqueness gluing the local roots. This root/regularity lemma remains to be written.
6. The entire compact corridor `a≤3b/4`, `C(a)≤w≤a+b/2`, `t∈[0,1]` satisfies `a+w≤2b<R₁²` and `c−b/4≤g(χ(u,v))≤c+b/4`. It is separated from both the positive-coordinate pole and the original deep set `g≤c−b`, and lies in the actual native interior. For the chosen radial suspension, `dg/dt=−∂_tF·w/d_xF(0,v)>0` along the zero graph. The earlier rim still starts below `c`; increasing height is not above-critical height at all times.

Exact existing derivative supplier: `.../stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelHandle.lean:3143`. Its right-hand side has exactly the factor above after substituting `morseNormalForm_split` and `modelAttachedFunction`. Nonnegative transition derivative: line 2645. Full scalar family definition: line 2589; rounded function: line 1555. Lower cap bound: `ModelCell.lean:3514`; cap upper bound: `ModelHandle.lean:1800`.

## What the actual S and B currently provide

`GeneralComparisonSuspension U H ε` is a compact smooth field on the actual native `W×ℝ`, with a spatial field normalized by `d_xH(V)=-1`, and

`Z_spatial = χ_cutoff * (∂_tH) * V`, `Z_time=ρ_cutoff*temporalCutoff`.

It gives `dH(Z)=0` on the thin family strip, unit time speed on active points for `t∈[0,1]`, and tangency at physical ends. It gives no prescribed negative coordinates, positive directions, `dg(Z)>0`, or transversality to the separately chosen `B` field. Source: `native_joint_suspension/GeneralComparisonSuspension.lean:26` and `:45`. The existing endpoint API constructs a spatial homeomorphism at time one. A full spatial `E_t` family would require generalizing the inverse/time-tracking adapter; the product-space `timeHomeomorph` alone does not identify spatial slices. The proposed endpoint calculation only needs a concrete product integral curve and its uniqueness, so no global spatial-isotopy adapter is required for the preferred route.

`SmoothRegularFlow` provides an actual compact smooth field, complete jointly smooth flow, physical-end preservation and the band value law `g(flow x τ)=g x−τ`. `SmoothTransportFamily` retains those exact maps as genuine level diffeomorphisms. It provides no radial coordinate law in `D₂`. Its construction proves rate `−1` on the regular band; that implies transversality to original `g` levels, **not** to the moving `H_t=0` hypersurfaces. `HasBandBeltFramedTransport` transports the existing original sphere frame along any such `B`; it does not establish a relation to the actual free face.

Consequently even a proved ambient `E_t` would not justify projecting its moving faces: in addition to the height problem, projection would need transversality to `B` and at most one intersection with each `B` orbit. Ambient embedding alone does not imply either. Those hypotheses are absent from the current records and should not be invented.

## Finite obligations to give Claude

These are proof obligations for internally produced data, not new assumptions on the frozen original theorem. A conditional internal leaf is useful only if clearly marked as such; final acceptance requires discharging all leaves from the original inputs.

1. **Actual model-rate and root leaf.** For any existing `A` and actual `p`, prove the scalar formula and inequalities above, the unique positive root `w(t,a)`, its continuity/smoothness near the compact parameter rectangle, its endpoints and bounds. Prove `κ=sqrt(3b/4)>0` and `κ<handleRadius D₂` using `κ²<R₀²`, `R₀<R₁<R₂` and `A.boundI`. This can be a first independently compiled deliverable with no flow assumptions. It must use the full cutoff formula, not the preliminary interpolation as an asserted exact path.
2. **Native controlled spatial-field leaf.** Push `R(u,v)=(0,v)` through the original `χ` derivative. Produce an open neighborhood of the compact corridor on which its actual `spatialRate` for `normalizedFamily A` is positive. The support neighborhood must lie in the same original chart, actual native interior, `g>c−b`, and the selected-correction neighborhood excluding other kernels. On it use `V_rad=−R/spatialRate(H,R)`. Existing `LocalSpatialNormalization.normalizedField_rate` and `normalizedField_smoothOn` supply normalization and smoothness after the seed and its positive rate are proved. Choose a compact smooth bump equal to one on the corridor, supported inside that open neighborhood. Splice with the already produced global field as `(1−bump)V_old+bump V_rad`, extending the supported local term smoothly by zero. Prove actual tangent-bundle smoothness across the chart boundary, exact rate `−1` on the entire original family strip, compact support and physical-end tangency. The affine rate calculation works because both fields have rate `−1` wherever the bump is nonzero on the strip. The cutoff existence, compact inclusion, support and smooth zero-extension proofs are required; they are not assumed.
3. **Chosen suspension and actual trajectory leaf.** Instantiate the existing deep suspension construction with this field, retaining equality of `S.normalized.V` with the chosen field. The current existential constructor hides this equality in its output although its proof sets `normalized := V`; strengthen a narrow new constructor output. Preserve the actual support `tsupport S.χ ⊆ {g>c−b}` and old deep-fixing proof. Prove that

   `t ↦ (χ(recombine u (sqrt(w(t,‖u‖²)) • y)),t)`

   is an integral curve of the actual `S.Z` on `[0,1]`. On this zero graph both suspension cutoffs equal one. The root derivative gives exactly the spatial ODE. Apply actual integral-curve uniqueness to obtain the formula for `S.dynamics.flow (χ freeFaceModel,0) t`, and hence for the literal `S.endpointHomeomorph`. End result:

   `E(χ freeFaceModel(x,y)) = χ(recombine (κ•x) (sqrt(κ²‖x‖²+b/2)•y))`.

   Rebuild `e,a` from this same `S` using the existing sublevel and pasting constructors. Taking arbitrary output `S` from the old existential theorem and asserting it is radial is invalid.
4. **Controlled band-field leaf.** Let `R=handleRadius D₂`, `ℓ=c+b/4`, `s=c+R²/2`. On the compact same-chart corridor

   `{χ(recombine u (sqrt(‖u‖²+2(h−c))•y)) : ‖u‖≤κ, ‖y‖=1, ℓ≤h≤s}`,

   prescribe `V_B=(dχ)(0,−v/‖v‖²)`. Prove the corridor lies strictly inside the smooth chart and in the actual native interior, using `κ<R`, the existing `beltModelPoint_inside` bound at `s` and smaller norm at intermediate heights. Its positive-coordinate square is at least `b/2`; it lies strictly in the chosen band `lo<g<hi`. Produce a smooth bump supported in that open interior band, equal to one on the corridor. Splice with the original regular slab field, preserving global rate bounds, exact rate `−1` on the band, compact support and end tangency. Reuse completeness, `exists_smooth_native_complete_family`, and `transportFamilyOfFlow` to build the genuine `B`. Prove the explicit negative-time flow formula by actual ODE uniqueness. This is a construction of `B`, not a new radial-flow assumption on raw input.
5. **Literal matching and unchanged raw consumer.** The negative-time band flow for `τ=ℓ−s` sends `(u,sqrt(‖u‖²+b/2)y)` to `(u,sqrt(‖u‖²+R²)y)`. `BeltNormalCoordinates.beltModelPoint` and `ActualBeltProductNeighborhood.beltTubeMap` show this is exactly the original `D₂` tube, in the same chart. Scaling the closed unit disk by `κ` gives surjectivity as well as inclusion, so prove

   `freeFaceLevelImage A H p = domeSubtube D₂ κ`.

   Choose `K_t=Homeomorph.refl _` on the SAME literal `FullLevel U g s`. Its physical-end laws hold identically. Reuse W11 `conditionalCorrection_holds` to produce `J` and all retained collar/deep/face laws; optionally prove `J=id`, but that extra identity is unnecessary. Reuse `has_band_belt_framed_transport` for the newly built `B`, and the existing arbitrary-`B` open-face collar and trace laws. Finish an expanded consumer of unchanged `fullTubeCorrectionTarget` with no extra producer, isotope, matching or positivity input.

This gives a concrete, finite route to the original existential target. The genuinely missing implementation is the compatible native field patching plus actual trajectory identification (leaves 2–4), not a theorem that arbitrary tubes are isotopic. The scalar root leaf is supported by an existing exact derivative theorem and explicit quantitative bounds. None of these new leaves has been formalized or compiled in this read-only task.

## Evidence binding and scope

W11 source, snapshot, object and log hashes were compared directly with its three actual receipts; all match, all receipts have exit code zero. No dependencies were rebuilt. The gate source audits both owned mathematical modules, including private/generated declarations, rejecting owned axioms and unsafe/partial/implementedBy declarations and permitting only `propext`, `Classical.choice`, `Quot.sound`. The actual log records `TubeCorrection 44`, `TubeCorrectionTarget 32`, total `76`; no warning/error lines were found. Its expanded consumers establish the conditional correction and fixed-output leaf equivalence, not the missing unconditional producer.

| Module / receipt | Source SHA256 | Receipt SHA256 |
|---|---|---|
| TubeCorrectionTarget / 001 | `17c301cb593af1081f6ec15c132cb2ac6c70c35be3d8ff044b7bdc6464e36437` | `a17de4ad4f9fa30729feb872beadd4182431cd6b748af6b190131431c7b3c660` |
| TubeCorrection / 001 | `abc03d4825a4104a5684f1f6fa0f9d1ef6afb68705af49381e3bd83f342461b2` | `26a10a4ab8e28c91ffd60dadeb9a315687620677fdb9f60811d25ecf3aece271` |
| GateTC / 001 | `bba31482aa9640fed974f690e326cdf20dd8d2738428d46c3dd7050605cfab40` | `b9d408730748f5bcfc8f2386b3647c7465609e4387ea59df32a639e4bcfe247a` |

The parent/source-reported Git labels `ade7362e9` and `c2f0a34c2` are context labels; no Git operation was performed to certify them. `SPEC.json` pins the inspected supporting source bytes and the W11 receipt/object/log bindings. Supporting model sources were read for interfaces and formulas; this task is not a new dependency-closure kernel audit. Original full Freedman human-semantic certification remains NOT_REVIEWED. Full tube correction, later common-crossing compatibility, meridian reparametrization, framing/Whitney/DET and the original theorem are not claimed complete.
