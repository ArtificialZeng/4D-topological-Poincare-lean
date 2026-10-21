# Actual native axis and oriented cone control

**AUTHOR_COMPILED_BOTH_STAGES_AND_ORIENTATION; ALL86_STD3_SAFETY_PASS.** Four new mathematical modules prove both assigned stages, including the oriented-tube refinement and arbitrarily small width bounds. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No Git operation was performed; this is a source-hash-bound author handoff, with no claimed proof commit yet.

## What is proved

In the same actual capped cylinder, original `g`, actual `D : GradientLikeStrip fiveModel g a b crit` and actual `F : RelativeGradientFlow D`, let `B : AxisData D F hp hq`. Here `crit` remains the original finite critical set; in the actual isolated-pair application it is instantiated with the literal `{p,q}`. No D/F replacement occurs.

The raw data give p-index0 and q-index1; positive ν,γ; `c₁=g p+γ<c₂=g q−ν`; pure-negative q-vector u₀ at squared radius2ν and p-vector y₀ at squared radius2γ, both strictly inside their actual rm balls; and the genuine equation

`F.flow(c₂−c₁)(χq u₀)=χp y₀`.

Set `e₁=(morseNorm 5 y₀)⁻¹ • y₀`. The record also retains the literal numeric and domain hypotheses requested by root: `rp<ρA≤sqrt(2γ)≤ρB<rmp`, the whole axis-height interval lies in `(a,b)`, every point at those heights avoids **all** original closedSmallBalls, that whole height band is in `F.regularFlowDomain c₂`, and lo/hi strictly enclose the axis heights. These are raw geometric hypotheses, not a projection or cone certificate. Their later actual buffer-level instantiation remains a consumer of root entry geometry plus DS184/DS185.

1. `AxisData.pi_axis`: for **every** ρ∈[ρA,ρB], `F.π c₂ (χp(ρ • e₁))=χq u₀`.
2. `AxisData.axis_mem_tube`: the whole segment is in the same actual `nativeTransverseTube F hq lo hi c₂`.
3. `AxisData.zeta_axis` and `coordinates_axis`: ζ=0 and the actual q-coordinate w=u₀ on the entire segment.
4. `AxisData.exists_cone_control`: an arbitrarily prescribed positive ζ radius yields a produced narrow **closed** conical annulus entering the actual tube with that ζ bound.
5. `AxisData.exists_oriented_cone_control`: with the honest selected-arm orientation data `σ=1 ∨ σ=-1` and `0<σ*B.qUq B.u₀`, this same conclusion lands in the **actual oriented tube**. For arbitrary `δmax>0` and `τmax>0`, it produces

`0<δ<δmax`, `0<τ<τmax`, `τ²≤1/4`, `δ<ρA/2`,

and for every original p-coordinate y,

`ρA≤morseNorm y≤ρB`, `perpSq e₁ y≤τ²*(axial e₁ y)²+2δ²`, `−δ≤axial e₁ y`

imply `χp y∈orientedTube` and `‖ζ(χp y)‖<δ′`.

`qUq` is the first and, because kq=1, unique negative q-coordinate. `axial` and `perpSq` use exactly the reference's real Euclidean inner product convention. `orientedTube` is literally the existing native tube intersected with `{x | 0<σ*uq(w x)}`; `orientedConeDomain` intersects that actual set with the actual ζ small ball. No abstract replacement space or given successful cone appears in the terminal theorem.

## Proof route and provenance

`NativeCancelAxisTube.lean` first proves the exact p-normal-form height formula. The existing actual `IndexZeroFlowRay.native_flow_ray_of_index_zero` supplies a positive ray factor for forward time. The real `F.f_flow_eq_sub_of_levels`, using whole-band avoidance, fixes its norm and uniquely identifies the smaller positive radius. Applying this once in either radius order and using the actual group law gives `axis_eq_flow_entry`; the supplied original entry equation then gives π constancy by time cancellation. No ODE or reference `D.flow` is reintroduced.

`NativeAxisConeGeometry.lean` uses Mathlib's `IsCompact.exists_thickening_subset_open` on the literal compact segment `{ρ • e | ρ∈[A,B]}`. It proves the needed small-cone distance estimate, rather than assuming a cone-containment hypothesis. A sufficiently small δ and τ force the axial component positive despite the permitted tail `−δ≤axial`; the distance squared to the same-radius positive axis point is at most twice `perpSq`. This enters a uniform open neighborhood. The result is valid in any real inner product space, so no finite-dimensional compact-support theorem is duplicated.

`NativeCancelAxisCone.lean` constructs O from the actual tube and actual ζ; its openness uses the actual Z supplier's proved tube openness and ζ continuity. It pulls O back through the **original p-chart restricted to its real source ball** and applies the compact-axis lemma in Euclidean coordinates. Thus neither chart-source membership nor manifold interiority is inferred from an arbitrary topological map.

The direction refinement is isolated in `NativeCancelOrientedAxisCone.lean`, leaving the three already compiled mathematical sources unchanged. π constancy gives w=u₀ and hence the raw selected-arm sign on the whole axis. The orientation function is continuous on the actual tube. The same open-neighborhood argument applies to the constructed oriented O. Widths may then be replaced by `min Δ (δmax/2)` and `min T (τmax/2)`; squared-width monotonicity proves that the smaller closed cone stays inside the previously produced one.

Relevant original consumers: [CancelField1073](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:1073) (`CancelConsts`), [CancelField2610](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:2610) (`exists_cone_ball`), and [CancelField2643](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:2643) (`cone_of_ball`). Their source was read; the reference cancellation bank was not rebuilt. This result supplies the requested actual **closed conical-annulus/oriented-domain** control. It does not itself instantiate the full reference `hcone` field with its differently normalized strict cone formula, nor prove `hdB` or construct `CancelConsts`.

## Actual evidence

Compiler: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

| Module | Selected receipt | Exit | Owned |
| --- | --- | --- | --- |
| NativeCancelAxisTube | NativeCancelAxisTube-003 | 0 | 60 |
| NativeAxisConeGeometry | NativeAxisConeGeometry-002 | 0 | 1 |
| NativeCancelAxisCone | NativeCancelAxisCone-002 | 0 | 10 |
| NativeCancelOrientedAxisCone | NativeCancelOrientedAxisCone-002 | 0 | 15 |

The first three were checked once by `AuditAxisTube-001` (all71 declarations). After root requested the direction refinement, `AuditOrientedAxisCone-001` checks only the new fourth module (all15), with its terminal theorem's **full transitive** axiom dependencies. Both gates actually exit0. All86 mathematical declarations, including private/generated names, pass standard `propext`, `Classical.choice`, `Quot.sound` checks and reject owned axiom/unsafe/partial/implementedBy declarations. No repeated first-three-module math compilation or owned audit was run for the fourth-module addition. Successful mathematical logs contain ordinary linter/informational output where noted; no empty-log claim is made. Every failed attempt and its exact source snapshot is retained as `.lean.txt` alongside its receipt.

The final source hashes are in `SOURCE_HASHES.json`; exact source signatures and actual compiler type outputs are in `exact-types.txt`. All six `source/*.lean` files (four math, two audits) have actual successful selected receipts. `objects/` contains the actual local oleans for immediate downstream use.

Direct existing suppliers are the actual native Z proof (root-supplied full SHA `dabc46d6fc01398fd659eb20076096d415ec119f`), actual native flow ray (root-supplied prefix `c7fb177b`), and original chart interior (`ed0c88d929700f9172c6018cd8cbfc4e0dd72c1c`), through the existing native import environment. Source fingerprints are recorded. DS184 (`6f8246f34a64ec12eca5f6b72e4c61ea07151ec6`) and DS185 are the honest numeric/domain/support producers for later instantiation; no claim is made that their modules already construct this record or the selected entry data at every required buffer level.

## Remaining scope

Root still must instantiate the raw actual buffer-level entry/band/arm-sign data, join the level-transition derivative/inner-product producer with this domain control, prove the whole negative axial-defect estimate, choose the remaining constants, and assemble the genuine compact cancellation field. DS185 retains annuli and closed support compactness/interiority/norm bounds; Claude retains level-transition derivative work. This task neither edits nor duplicates those sources. It proves no 0/1 cancellation, DET, Whitney theorem, global product, Casson-handle standardness or original Freedman conclusion.
