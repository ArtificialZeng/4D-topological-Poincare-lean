# CL-NATIVE-TORUS-GENERATOR-IMMERSED-CAP: relative immersed cap on a native annular torus chart (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/native_torus_generator_immersed_cap/`. Contract: integration `df0e871da`
(`coord/lead/tasks/CL-NATIVE-TORUS-GENERATOR-IMMERSED-CAP/TASK.md`). Source: Freedman 1982, Lemma 4.2,
p. 388, first surgery step ("use a null homotopy of one generator of τ to surgery τ into an immersed
sphere").

## Status

The frozen target `immersedCapTarget` is proved (Final) at its exact frozen type: `immersedCap_holds`.

The gate `AuditImmersedCap-001` passes:
- 55 owned declarations over 3 modules, all std3, none unsafe, partial or implementedBy;
- the supplier's origin and consumption are checked (see below);
- the exact expanded raw consumer passes.

The freeze files of this scope and of the four earlier scopes verify. Nothing has been independently
reviewed and nothing was pushed. The final original theorem remains INCOMPLETE.

**This is a conditional native theorem.** It assumes a genuine smooth 4-manifold `X` and a genuine smooth
chart `c`. It is NOT yet applied to the actual `ThreeStageLowSpineComplement`, which has no smooth atlas in
the current model. No topological chart is made smooth.

## The frozen target (`ImmersedCapTarget.lean`, `9423cb569`)

**Raw inputs, all visible.**
- `X`: `T2Space`, `ChartedSpace (EuclideanHalfSpace 4) X`, `IsManifold JFour ∞ X`.
- `Y : Opens X`, every point of which is `JFour`-interior.
- `c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞`. On `annulus ε = {|‖z‖ − 1| < ε, |‖w‖ − 1| < ε}`, with
  `ε > 0`, it is defined and lands in `Y`.
- `β : Circle`. The literal cut loop `u ↦ c(u, β)` is built from the chart as `C(Circle, Y)` (`cutLoop`). Its
  nullhomotopy in `Y` is the only topological input.

**Output.**
- `d : ℂ → X`, `ContMDiff IPlane JFour ∞`.
- `mfderiv d z` is injective at EVERY `z` in the closed unit disk.
- For some `0 < ε' < ε`, `d z = c(z, β)` whenever `|‖z‖ − 1| < ε'`. This is the SAME literal annular germ.
- `H : C(I × ℂ, X)` with `H(1, ·) = d`, `H(0, z) ∈ Y` on the closed disk, and `H(t, z) = c(z, β)` on that
  collar for all `t`.

No cap, immersion, frame or chart cover is an input.

## The proof

### 1. Cap (`exists_cap`)
The null cut loop, precomposed with `sphere 0 1 → Circle`, is null. `exists_continuous_closedBall_of_nullhomotopic`
then gives `F : C(closedBall 0 1, Y)` with `F(w) = c(w, β)` on `‖w‖ = 1`. `capExt F` extends it to `ℂ` by
radial retraction `w ↦ (max 1 ‖w‖)⁻¹ • w`.

### 2. Radial profile
- `η = min ε (1/4) / 4` (`collarEta`), so `4η ≤ ε` and `4η ≤ 1/4`.
- `μ` (`bump`) is the product of two `Real.smoothTransition` ramps. It lies in `[0, 1]`, equals `1` on
  `[1 − 3η, 1 + 3η]`, and equals `0` for `r ≤ 1 − 4η` or `r ≥ 1 + 4η`.
- `ρ(r) = 1 + μ(r)(r − 1)` (`radial`). Then:
  - `ρ` is smooth (`contDiff_radial`);
  - `|ρ − 1| < 4η ≤ ε` (`radial_near`);
  - `ρ = r` on `|r − 1| ≤ 3η` (`radial_eq_self`);
  - `ρ(1/2) = 1` (`radial_half`).

### 3. Collared cap `δ` (`collarCap`)
`δ(z) = F̃(2z)` for `‖z‖ ≤ 1/2`, and `δ(z) = c(ρ(‖z‖) z/‖z‖, β)` otherwise.
- **Seam** (`collarCap_seam`). At `‖z‖ = 1/2`, `F̃(2z) = c(2z, β)` by the cap law, and
  `ρ(1/2) z/‖z‖ = 2z`.
- **Continuity** (`continuous_collarCap`). By `continuous_if_le`.
- **Annulus** (`radialScale_mem_annulus`). `‖ρ(‖z‖) z/‖z‖‖ = ρ(‖z‖)`, so the chart argument lies in
  `annulus ε`.
- **Smoothness off `closedBall 0 (1/2)`** (`collarCap_smooth`). Near such `z`, `δ` is `c` composed with a
  smooth map into the open chart source.
- **Collar** (`collarCap_collar`). On `|‖z‖ − 1| ≤ 3η`, `δ(z) = c(z, β)` literally.
- **Immersion on the collar** (`chartLine_injective`, `collarCap_immersion`).
  - `c` is a local diffeomorphism, so its `mfderiv` is invertible.
  - `z ↦ (z, β)` has derivative `v ↦ (v, 0)`.
  - Germ equality transfers this to `δ`.
- **Values in `Y`** (`collarCap_mem`). Cap values by construction; chart values by `himg` on the annulus.

### 4. Relative completion, called once (`ImmersedCap.lean`)
`ManifoldRelativeCompletion.exact_expanded_raw_consumer` from the sealed Codex2 scope
`manifold_relative_completion` is used. It is `rawTarget_holds` for the original
`manifoldRelativeImmersionTarget`. It receives:
- `S = closedBall 0 1`;
- `N = closedBall 0 (1/2)`, which contains every non-smooth point;
- `U = ball 0 (1 − 2η)`, with `N ⊆ U ⊆ S`;
- smoothness off `N`; immersion on `S \ U` (there `|‖z‖ − 1| ≤ 2η < 3η`);
- interiority of `δ(S)`, from `δ(S) ⊆ Y` and the hypothesis on `Y`. It is not assumed.

It returns a smooth `d` immersed on `S`, with `d =ᶠ δ` near every point outside a compact `C ⊆ U`, and a
homotopy from `δ` to `d` fixed off `U`. With `ε' = 2η`, `|‖z‖ − 1| < ε'` forces `z ∉ U ⊇ C`. So
`d z = δ z = c(z, β)`, and the homotopy is fixed there.

## Gate (`AuditImmersedCap.lean`)
- **Origins.**
  - `immersedCapTarget`, `annulus` and `cutLoop` come from `ImmersedCapTarget`.
  - `exact_expanded_raw_consumer` comes from `ManifoldCompletionConsumer`.
  - `rawTarget_holds` comes from `ManifoldRelativeFinal`.
  - `rawTarget` comes from `ManifoldCompletionTarget`.
  - `manifoldRelativeImmersionTarget`, `IPlane`, `JFour` and `ICoord` come from `ManifoldRelativeTarget`.
  - SphereFilling comes from DG.
- **Supplier semantics.**
  - `rawTarget` is literally `manifoldRelativeImmersionTarget`, and `rawTarget_holds : rawTarget`.
  - The supplier consumer's proof uses `rawTarget_holds`.
  - `immersedCap_holds` uses the supplier consumer.
- **Owned declarations.** All std3, with no axioms and nothing unsafe, partial or implementedBy. Private and
  internal names are printed.
- **Frozen type.** `immersedCap_holds` has exactly the type `immersedCapTarget`.
- **Exact expanded raw consumer `exact_expanded_immersed_cap`.**
  - Inputs, written out in `𝓘(ℝ, ℂ × ℂ)` and `𝓡∂ 4`:
    - the raw annulus conditions on `c.source` and on the image in `Y`;
    - a raw null homotopy `G : C(I × Circle, X)` of `u ↦ c(u, β)` with values in `Y`.
  - Output: the full statement, with rank at every `‖z‖ ≤ 1` and the collar equations.

## What this does NOT give, and the exact remaining obligations
1. **Actual ambient structure.** This is the hard missing input. It is a `ChartedSpace`/`IsManifold`
   structure on an open set of `ThreeStageLowSpineComplement T` containing the cap and the torus
   neighbourhood, with a smooth chart `c` whose annulus germ is the actual `innerOpenPoint` product chart.
   - The current open charts are TOPOLOGICAL.
   - Their transitions would have to be proved smooth: plumbing coordinates and corrected seams.
   - The interior working set `Y` and the nullity of the cut loop in `Y` must also be supplied. The actual
     cut loop is null in the whole complement (`cutLoop_null`, `ac7a34d72`). Nullity inside a chosen open
     `Y` has to be arranged.
2. **The second cap and pair separation.** The sphere needs two parallel copies of the cap, pushed off along
   a normal framing of the cut circle and disjoint from each other.
3. **Smooth seam rounding to S².** Glue `d`, its parallel copy and the retained cylinder `c(u, w)`, for `w`
   off the cut, into a smooth immersed sphere.
4. **Surface `d`, single incidence, signed count and algebraic dual.** As in the compression report: an
   actual immersed surface meeting `τ` once transversally, cap intersections in cancelling pairs with
   π₁-null Whitney loops, and `d · S = ±1`.
5. Casson standardness, weak Lemma 3.1, CH, DET and Poincaré.

## Commits and receipts

| Commit | Content |
|---|---|
| `9423cb569` | Scope; target frozen (`ImmersedCapTarget`, sha256 in `TARGET_FREEZE.sha256`) |
| `77d5c990f` | `CapCollarify`, `ImmersedCap`, gate `AuditImmersedCap` |
| this commit | This report |

| Receipt | Exit | Notes |
|---|---|---|
| `ImmersedCapTarget-001` | 0 | Target frozen. |
| `CapCollarify-001` | 0 | |
| `ImmersedCap-001` | 0 | |
| `AuditImmersedCap-001` | 0 | 55 declarations over 3 modules, std3. Prints `SUPPLIER_ORIGINAL_RELATIVE_COMPLETION_CONSUMED`, `IMMERSED_CAP_PROVED_EXACT_FROZEN_TYPE_VIA_ORIGINAL_RELATIVE_COMPLETION`, `IMMERSED_CAP_ALL_OWNED_STD3_SAFETY_PASS` and `IMMERSED_CAP_EXACT_EXPANDED_RAW_CONSUMER_PASS`. |

Every official attempt in this scope exited 0. Development used a scratch probe with the same Lean binary
and `LEAN_PATH`, which produced no receipts. One probe of the gate crashed: `ConstantInfo.value!` panicked
on the in-file consumer. The gate now reads proof values by pattern matching and does not inspect the
in-file consumer's value.
