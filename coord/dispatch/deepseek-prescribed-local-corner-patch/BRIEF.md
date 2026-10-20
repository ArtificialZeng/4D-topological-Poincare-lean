# DS102 — prescribed actual local corner patch

Prepared 2026-10-20 for root registration and execution. This packet only specifies the next proof. It is not a claim, running process, task-state change, proof receipt, or semantic acceptance. Root starts the released DeepSeek slot after registering this exact scope. Do not independently launch another writer.

Task ID: `DS-102-PRESCRIBED-LOCAL-CORNER-PATCH`.
Owner/worktree: DeepSeek, `/Users/zeng/Lean4D-worktrees/deepseek-4`.
Exclusive NEW writable scope:
`research/git_deepseek/DS-102-prescribed-local-corner-patch/`.
At most THREE mathematical modules; suggested two: `PrescribedLocalCornerPatch.lean`, `ActualTwoTubeCornerPatch.lean`, plus owned `Audit.lean` and evidence. No old math, other-agent scope, Git/index, task/registry/dispatch state, reference-library, package, atlas, or toolchain edits. No unchanged reference rebuild or full project build.

## Actual source-bound prerequisites

1. Actual simultaneous ambient corner chart, host commit supplied by root:
   **`16dd8b499e245292e566fe0eae4eaba8bf8c869a`**.
   Source/objects directory:
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/`.
   Both mathematical modules and all-owned Audit actually compiled with official Lean4.35 before this packet: math receipts `ActualPairedNormalProjection-011`, `ActualTransverseCornerChart-011`, Audit `Audit-001`; all 53 owned declarations standard-three only.
2. SAME actual piecewise-smooth regular boundary circle, host commit supplied by root:
   **`26f1cd37eec61c99f541e46dbc0ba12f2b39f5ed`**.
   Source/objects directory:
   `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-101-piecewise-smooth-whitney-circle/`.
   Its two mathematical modules and all-owned Audit actually compiled: `PiecewiseSmoothCircle-005`, `ActualPiecewiseSmoothWhitneyCircle-002`, `Audit-001`, all two owned declarations standard-three only. The DS101 circle retains the SAME actual ambient pieces; no reselected curves are allowed here.

Read-only source hashes verified during packet preparation:

| Directory | Source | SHA256 |
| --- | --- | --- |
| Codex53 | `ActualPairedNormalProjection.lean` | `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4` |
| Codex53 | `ActualTransverseCornerChart.lean` | `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7` |
| Codex53 | `Audit.lean` | `a2f36abaa345cb766e48b25afa833faff327ed34d1ddad7ead5d3a6d875b47a8` |
| Codex53 | `environment.json` | `4787592c18e0dc9dfa28e2d9ad5b6e329e9cd0669a79592f055c8ca8829adf66` |
| DS101 | `PiecewiseSmoothCircle.lean` | `fe54c68a220babcf9a57ba5c9d90334ce736652dfcce30366c301a2f79c9d279` |
| DS101 | `ActualPiecewiseSmoothWhitneyCircle.lean` | `e074e661e02b9d572da9babc69a7d18c2496d7719f475ca5e17ab5248b92c9d2` |
| DS101 | `Audit.lean` | `e014d33db329161fdbe562523c9a2e823efeff32309d7ec45bc9705cc164d486` |
| DS101 | `environment.json` | `d1c747a6bcd45888fef999e44321a0c8f0c599479598d29d28becfde19d07ae2` |

Do not rebuild or re-prove Codex53/DS101. DS101 is actual-boundary provenance and an optional direct import, not a mathematical necessity for the generic neighborhood/compactness helper. The SAME curves already supplied in that context are admissible inputs below.

## Bounded read and exact existing API

Read only Codex53 `ActualTransverseCornerChart.lean`, then `ActualPairedNormalProjection.lean` as necessary; DS101 main actual theorem/REPORT only for SAME-curve provenance. For a concrete compiler error, inspect only the directly needed smooth-on composition, partial-homeomorphism, compact-product, or closed-embedding API. No survey or duplicate broad census.

Import `ActualTransverseCornerChart`. Suggested new namespace:
`Poincare4D.PrescribedLocalCornerPatch`.

Use the SAME ambient halfspace model, not a boundaryless substitute:

```lean
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart

namespace Poincare4D.PrescribedLocalCornerPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)
```

The genuine already-produced type is
`ActualCornerChart O T Q S a b p`. Its EXACT field names are:

```lean
chart : OpenPartialHomeomorph X (E2×E2)
mem_source : p∈chart.source
native_interior : (𝓡∂ 4).IsInteriorPoint p
source_subset : chart.source⊆(O:Set X)∩Q
coordinate_eq : EqOn chart (pairedNormal O T Q S a b) chart.source
center_eq : chart p=0
smooth : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,E2×E2) ∞ chart chart.source
inverse_smooth : ContMDiffOn 𝓘(ℝ,E2×E2) (𝓡∂ 4) ∞ chart.symm chart.target
first_zero_iff : ∀x∈chart.source,
  (chart x).1=0 ↔ x∈range (normalSlice O T a)
second_zero_iff : ∀x∈chart.source,
  (chart x).2=0 ↔ x∈range (normalSlice Q S b)
```

Its source and target are genuine open sets. Native interior is already internally proved from the actual tube differential; do not assume boundaryless `X`, redo an IFT, or ask for a new chart certificate.

`[T2Space X]` is an honest retained hypothesis for closed embedding of a compact domain into the whole ambient space. A chart alone makes its own open source Hausdorff, not necessarily all `X`. Actual regular full levels inherit the condition from `[T2Space P]`; do not silently omit it in a generic theorem.

## Required generic theorem — full Lean contract

These definitions/structure and signatures are the complete requested interface, not a claim they already compile. Equivalent names/field organization are acceptable only if EVERY displayed mathematical conclusion and original input is retained. The resulting mathematical source must compile, with no placeholder.

```lean
-- These sets are literal subsets of the ordinary normed product ℝ×ℝ.
def closedSquare (ε : ℝ) : Set (ℝ×ℝ) :=
  Icc (-ε) ε ×ˢ Icc (-ε) ε

def openSquare (ε : ℝ) : Set (ℝ×ℝ) :=
  Ioo (-2*ε) (2*ε) ×ˢ Ioo (-2*ε) (2*ε)

def mixedCornerCoordinates {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (z : ℝ×ℝ) : E2×E2 :=
  ((C.chart (B z.2)).1,(C.chart (A z.1)).2)

structure PrescribedPatchData {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (ε : ℝ) (H : (ℝ×ℝ)→X) : Prop where
  formula : ∀z : ℝ×ℝ,
    H z=C.chart.symm ((C.chart (B z.2)).1,(C.chart (A z.1)).2)
  curves_source : ∀τ∈Ioo (-2*ε) (2*ε),
    A τ∈C.chart.source ∧ B τ∈C.chart.source
  coordinates_target : ∀z∈openSquare ε,
    mixedCornerCoordinates O T Q S a b C A B z∈C.chart.target
  smooth_open : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞ H (openSquare ε)
  continuous_closed : ContinuousOn H (closedSquare ε)
  closed_embedding : IsClosedEmbedding
    (fun z : {z : ℝ×ℝ // z∈closedSquare ε} => H z.val)
  image_source : ∀z∈openSquare ε,H z∈C.chart.source
  image_tubes : ∀z∈openSquare ε,H z∈(O:Set X)∩Q
  first_edge : ∀τ : ℝ, |τ|≤ε → H (τ,0)=A τ
  second_edge : ∀τ : ℝ, |τ|≤ε → H (0,τ)=B τ
  first_sphere_iff : ∀z∈openSquare ε,
    H z∈range (normalSlice O T a) ↔ z.2=0
  second_sphere_iff : ∀z∈openSquare ε,
    H z∈range (normalSlice Q S b) ↔ z.1=0
  positive_avoids : ∀z∈openSquare ε,0<z.1 → 0<z.2 →
    H z∉range (normalSlice O T a) ∧ H z∉range (normalSlice Q S b)

theorem exists_prescribed_local_corner_patch {p : X}
    (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=p) (hB0 : B 0=p)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b)) :
    ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
      PrescribedPatchData O T Q S a b C A B ε H
```

The global equality `formula` only defines a total function; the chart inverse outside its target has no geometric meaning. ALL range, locus, smoothness and neighborhood assertions are on the true OPEN square `W = openSquare ε` (and hence on `K = closedSquare ε`). The closed embedding is EXACTLY the displayed map from the subtype of `K`, not an embedding of all `ℝ×ℝ`, a range-only assertion, or a caller-supplied patch. Keep `K/W` and the factor `2` as written.

## Mandatory actual TWO-TUBE meeting consumer — full Lean contract

This is required completion, not optional. The original consumer must take literal full tubes, actual meeting and true `MeetTransverseAt`, and produce its chart by the existing actual geometric theorem. It must not take `C`, a patch, a target-neighborhood inclusion, or a desired inverse as an original input.

In the SAME namespace and telescope above, in the second module:

```lean
theorem exists_actual_two_tube_prescribed_corner_patch
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=normalSlice O T a u)
    (hB0 : B 0=normalSlice O T a u)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b)) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
        PrescribedPatchData O T Q S a b C A B ε H
```

Call `Poincare4D.ActualTransverseSphereCornerChart.exists_actual_corner_chart O T Q S a b u v h ht` exactly as its frozen source supplies, obtain its actual `C`, then apply the generic helper to the SAME given `A B`. This small consumer must ACTUALLY COMPILE; stopping with only a generic chart-input helper is incomplete.

## Actual boundary context: do not alter DS100's telescope

DS101's actual theorem is
`Poincare4D.PiecewiseSmoothWhitneyCircle.exists_actual_piecewise_smooth_parallel_whitney_boundary_circles`.
It retains ambient curves `A τ = normalSlice O T a (Γ τ)` and `B τ = f i (Δ τ)` with actual original source memberships, global smoothness/injectivity/nonzero velocities, and common endpoint data. At its first endpoint they have exactly the form needed here; at its other endpoint one may precompose with `τ↦1+τ` while retaining the SAME original curve germs. Rebuilding or reselecting curves/circle is forbidden.

However, the generic DS100/DS101 telescope has only one supplied full tube `T` plus target sphere `f i` and `ContinuousNormalFrame (f i)`. A continuous normal frame is NOT a second actual smooth normal tube in the available API. Do NOT silently strengthen that theorem or claim an unconditional DS100/DS101 original-data corner patch. The mandatory consumer above uses two genuine tubes honestly. In the actual original band setting, BOTH already exist as `bandBeltTube` and `bandAttachingTube`; `bandAttachingTube_zero_section` identifies the second zero slice with the ORIGINAL `bandAttachingSphere`. Codex53's `exists_actual_band_corner_chart` already makes that concrete. A later specialized boundary consumer may use this true band context without changing any DS100 source or telescope.

## Short proof route, preserving prescribed germs

1. Use `C.mem_source`, `C.center_eq` and the open source/target. Since `A 0=B 0=p`, continuity gives genuine real neighborhoods on which BOTH original curves are in `C.chart.source`. Use `C.first_zero_iff` and `hAfirst` to get `(C.chart(A τ)).1=0` there; similarly `(C.chart(B τ)).2=0`. These are facts on actual curve points, not linearized tangent statements.
2. The map `z↦((C.chart(B z.2)).1,(C.chart(A z.1)).2)` is continuous AT `(0,0)` and sends it to zero. Justify chart continuity at the true curve points from `continuousOn` on its open source; the total chart function need not be globally continuous. Since zero lies in the true open target, choose an ACTUAL positive radius so every mixed coordinate in the larger OPEN square lies in the target. Intersect with the real source-neighborhood bounds. For the ordinary real product norm, `‖(s,t)‖ = max |s| |t|`; a smaller choice such as one quarter of a common positive ball radius yields the required `(-2ε,2ε)^2` containment. Do NOT assume the desired square/patch containment as a new input.
3. Define `H` by the EXACT displayed inverse-chart formula globally. On `W`, use the actual `coordinates_target`, `C.inverse_smooth`, the smooth original curves and `C.smooth` on its true source to prove `smooth_open` by smooth-on compositions and `prodMk_space`. This proves a smooth local parameterization, not immersion. No inverse function theorem is needed here.
4. For `H(s,0)`, the mixed coordinate is exactly `C.chart(A s)`, because `C.chart(B 0)=0` and the first coordinate of `C.chart(A s)` is zero. Use the actual inverse law. Do the symmetric calculation for `H(0,t)`. Preserve the original parameter values, not reparameterized straight-line rays.
5. If `(C.chart(B t)).1=0` with `B t` in the chart source, then its second coordinate is already zero, so `C.chart(B t)=C.chart(B 0)=0`. Chart injectivity on its TRUE source and `hBinj` force `t=0`. Similarly `(C.chart(A s)).2=0` iff `s=0`. Apply the chart's exact sphere-locus statements to `H` to get both requested equivalences and positive-interior avoidance on `W`.
6. If `H(s,t)=H(s′,t′)` on `K`, apply `C.chart` and the actual target inverse law to equate mixed coordinates. Each separate curve coordinate is injective on the selected source interval by curve injectivity, chart injectivity and its complementary coordinate being zero. Thus `s=s′` and `t=t′`. The product of closed real intervals `K` is compact; continuity from smoothness on the larger `W`, injectivity of this SAME subtype-restricted map, and `[T2Space X]` yield `IsClosedEmbedding`. Do not replace this argument with a desired embedding premise.

No nonzero-velocity assumption is needed for the required topological closed embedding. Smooth injectivity alone does NOT guarantee derivative injectivity; do not call the patch an immersion, local-flatness theorem, smoothly embedded submanifold, framed disk, or a whole Whitney disk unless the missing derivative/global work is separately proved. Do not expand scope to such work. DS100 endpoint independence and DS101 circle construction are already owned and compiled; no repetition.

## Official 4.35 environment, minimal modules and reproducible gate

Pinned executable:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

Create ONLY new scoped `environment.json`. Start from the exact Codex53 environment:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/environment.json`.
Prefix the NEW DS102 `objects` bank and ensure the actual Codex53 `objects` bank precedes inherited dependencies. Retain all its inherited banks in order. For the actual boundary context, append the DS101 bank and missing paths from its exact environment (stable deduplication, no reordered conflicting reference banks):
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-101-piecewise-smooth-whitney-circle/environment.json`.
Both environment hashes are pinned above. The DS101 generic helper is not a required math import, so avoid importing it unless the real consumer needs it; do retain its host/source provenance.

Suggested imports: helper `import ActualTransverseCornerChart`; actual consumer `import PrescribedLocalCornerPatch`. Do not rebuild the imported modules. Up to one third mathematical helper is allowed only if it removes a concrete local composition/compactness obstruction; no library/API census. A scoped temporary probe may inspect only the exact compiler-error API. Write own mathematical source EARLY, compile the generic helper, then immediately compile the mandatory actual consumer.

Use official4.35 with absolute cwd and current scoped `LEAN_PATH`, compile to NEW `objects/<Module>.olean`. Record actual argv/cwd, source SHA256 before and after, source_stable, exit code, observed finished_at, real log path/log SHA256 for EACH final math module and Audit. Do not mutate a source while its compilation is live. Compilation and audit must match CURRENT final mathematical sources; no success claim from stale objects.

The final all-owned Audit MUST enumerate all declarations owned by every NEW math module, including generated/private declarations and generated names in imported namespaces. Allow only `propext`, `Classical.choice`, `Quot.sound`; reject owned axioms, sorry/admit/sorryAx, unsafe, partial, implementedBy. Reuse the memoized module-ID Audit method from Codex53; do not repeat unchanged prerequisite audits. No completion without BOTH generic helper and literal TWO-TUBE original consumer compiled.

Finish `REPORT.md`, `verification.json`, and `READY_FOR_COMMIT.json` with exact prerequisite full SHAs/source hashes, per-module successful source-stable receipts/log hashes, all-owned count and exact relative files list. Reserve the last eight steps of a bounded 40-step execution for evidence/Audit/manifest. Keep `.gitignore` out of `READY_FOR_COMMIT.files`; exclude objects/cache and all old/dependency sources. No Git staging/commit/index or task-state edits. Root performs trusted-host commit and separate semantic review. If a precise spec/API obstruction occurs, preserve exact owned source/error and report it before exhaustion rather than dropping mandatory conclusions or inventing premises.

## Explicit scope boundary

Required result: SAME prescribed local curve germs, genuine chosen open neighborhood, exact inverse-chart formula, smooth local parametrization, closed embedded square, exact prescribed edges, and exact original-sphere avoidance statements. It is a LOCAL corner patch only. No global Whitney disk, global filling, local flatness/immersion without proof, normal framing, Whitney move, DET, cancellation, product, or original Poincare conclusion is requested or inferred.
