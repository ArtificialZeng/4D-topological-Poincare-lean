# DS103 — derivative injectivity of the SAME prescribed local corner patch

Prepared 2026-10-20 for root registration/start of the released DeepSeek slot. This packet is a precise proof task, not a task claim, running process, completed result, or semantic acceptance. Root registers and starts it. Do not independently launch another writer.

Task ID: `DS-103-PRESCRIBED-CORNER-IMMERSION`.
Worktree: `/Users/zeng/Lean4D-worktrees/deepseek-4`.
Exclusive NEW scope: `research/git_deepseek/DS-103-prescribed-corner-immersion/`.
At most THREE math modules; prefer `PrescribedCornerImmersion.lean` and `ActualTwoTubeCornerImmersion.lean`, plus all-owned `Audit.lean` and evidence. No old math, other-agent scope, root's independent scalar/partial-frame scope, Git/index, registry/task/dispatch state, reference, atlas, package or toolchain edits. Do not read or duplicate root's active scalar/partial-frame work.

## Actually compiled, host-committed prerequisite pins

DS102 host commit supplied by root: **`a98630c680cedf4c74a9319d71eaecb57d4a2f1d`**.
Directory and object bank:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-102-prescribed-local-corner-patch/` and its `objects/`.
Its author compiled both mathematical modules, then root ran the first all-owned Audit (28 declarations, standard-three) and Probe after STEP_LIMIT, without changing mathematical source. Successful current-source receipts: `PrescribedLocalCornerPatch-006`, `ActualTwoTubeCornerPatch-001`, `Audit-001`, `Probe-001`. This packet does not require waiting for another unchanged prerequisite compile/review.

Actual simultaneous ambient chart Codex53 host commit: **`16dd8b499e245292e566fe0eae4eaba8bf8c869a`**.
Directory/bank:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/` and `objects/`.
Both mathematical modules and all-owned53 standard-three Audit actually passed.

SAME original regular ambient curves and piecewise-smooth boundary-circle context DS101 host commit: **`26f1cd37eec61c99f541e46dbc0ba12f2b39f5ed`**.
Directory/bank:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-101-piecewise-smooth-whitney-circle/` and `objects/`.
Both math modules and all-owned2 standard-three Audit actually passed. It retains SAME ambient curve pieces and their everywhere nonzero actual manifold velocities. DS101 is provenance for the real original curve inputs; no globally smooth glued circle or derivative at its joins is available or needed.

Source hashes verified read-only during packet preparation:

| Pin | Source | SHA256 |
| --- | --- | --- |
| DS102 | `PrescribedLocalCornerPatch.lean` | `855e9de5d98668a1b1016e6c043fd67c16f4dc7f4ee471e423609eb6bd860ca5` |
| DS102 | `ActualTwoTubeCornerPatch.lean` | `2d739fe68364a7143266495b34be5bc0d24a33df683776977c0eb94c7099f72a` |
| DS102 | `Audit.lean` | `183d53d98c26c4cd47cc8360c853e5604b80b1b497e304c83c9a10863098388e` |
| DS102 | `environment.json` | `6e8d57d46c9a4c46520992759c649a523ddc4b0d22725900c27466bb22b62eb3` |
| Codex53 | `ActualPairedNormalProjection.lean` | `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4` |
| Codex53 | `ActualTransverseCornerChart.lean` | `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7` |
| Codex53 | `environment.json` | `4787592c18e0dc9dfa28e2d9ad5b6e329e9cd0669a79592f055c8ca8829adf66` |
| DS101 | `PiecewiseSmoothCircle.lean` | `fe54c68a220babcf9a57ba5c9d90334ce736652dfcce30366c301a2f79c9d279` |
| DS101 | `ActualPiecewiseSmoothWhitneyCircle.lean` | `e074e661e02b9d572da9babc69a7d18c2496d7719f475ca5e17ab5248b92c9d2` |

## Narrow direct context and existing names

Read DS102 `PrescribedLocalCornerPatch.lean` and `ActualTwoTubeCornerPatch.lean`, only the actual Codex53 `ActualCornerChart` fields/producer, and the directly used Mathlib derivative APIs on a concrete error. No survey, repeated library/dependency census, unchanged reference compilation, IFT reconstruction, DS100 velocity independence repetition, DS101 circle reconstruction, or new patch construction.

Suggested helper import: `import ActualTwoTubeCornerPatch`.
Suggested namespace: `Poincare4D.PrescribedCornerImmersion`.

Use this unchanged ambient setup:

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
open Poincare4D.PrescribedLocalCornerPatch

namespace Poincare4D.PrescribedCornerImmersion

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

Actual Codex53 `C : ActualCornerChart O T Q S a b p` has fields:
`chart`, `mem_source`, `native_interior`, `source_subset`, `coordinate_eq`, `center_eq`, `smooth`, `inverse_smooth`, `first_zero_iff`, `second_zero_iff`.
In particular:

```lean
C.smooth : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,E2×E2) ∞ C.chart C.chart.source
C.inverse_smooth : ContMDiffOn 𝓘(ℝ,E2×E2) (𝓡∂ 4) ∞ C.chart.symm C.chart.target
C.first_zero_iff : ∀x∈C.chart.source,
  (C.chart x).1=0 ↔ x∈range (normalSlice O T a)
C.second_zero_iff : ∀x∈C.chart.source,
  (C.chart x).2=0 ↔ x∈range (normalSlice Q S b)
```

DS102's exact definitions are:

```lean
closedSquare ε = Icc (-ε) ε ×ˢ Icc (-ε) ε
openSquare ε = Ioo (-2*ε) (2*ε) ×ˢ Ioo (-2*ε) (2*ε)
mixedCornerCoordinates O T Q S a b C A B z =
  ((C.chart (B z.2)).1,(C.chart (A z.1)).2)
```

`hH : PrescribedPatchData O T Q S a b C A B ε H` already contains these EXACT fields (reuse them unchanged):

```lean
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
```

## Required generic theorem — full Lean target

This is the precise new interface, not an assertion that it already compiles. Keep this mathematical content and every original object. A different theorem name/helper decomposition is allowed; weakening WHOLE-W injectivity, shrinking/replacing `ε/H/C`, or adding a desired derivative certificate is not.

```lean
theorem prescribed_patch_mfderiv_injective {p : X}
    (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b))
    (hAvel : ∀τ : ℝ,
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1 : ℝ)≠0)
    (hBvel : ∀τ : ℝ,
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B τ (1 : ℝ)≠0)
    {ε : ℝ} (hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) :
    ∀z∈openSquare ε,
      Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z)
```

The generic helper needs neither an extra input derivative equivalence for `C`, nor input coordinate velocities for `α/β`, nor an immersion certificate. It needs no global injectivity/endpoint hypotheses for `A/B` beyond what is already encoded in the GIVEN patch; its actual consumer retains those DS102 hypotheses because that is how the patch is produced. Use actual manifold velocities at the same true points. No assumption that the total chart function is globally smooth on `X`, no boundaryless `X`, and no globally smooth glued circle.

## Mandatory SAME-object actual TWO-TUBE consumer — full Lean target

In the second module import the compiled helper. Retain the EXACT DS102 original-data telescope and append ONLY the true actual nonzero-curve velocity inputs. This must invoke DS102's `exists_actual_two_tube_prescribed_corner_patch` ONCE and return its SAME actual `C,ε,H,hH` plus derivative injectivity. Do not choose another chart, another patch, another radius, or reselect curves.

```lean
theorem exists_actual_two_tube_immersed_prescribed_corner_patch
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
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b))
    (hAvel : ∀τ : ℝ,
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1 : ℝ)≠0)
    (hBvel : ∀τ : ℝ,
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B τ (1 : ℝ)≠0) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
        PrescribedPatchData O T Q S a b C A B ε H ∧
        (∀z∈openSquare ε,
          Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z))
```

The actual construction route is exactly: obtain `⟨C,ε,hε,H,hH⟩` from `Poincare4D.PrescribedLocalCornerPatch.exists_actual_two_tube_prescribed_corner_patch O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond` once, then apply the generic new theorem to THOSE objects with `hAvel,hBvel`. Preserve `hH` itself, hence every original closed embedding, prescribed-edge, sphere-locus and positive-interior conjunct. A generic theorem alone is not completion; this literal actual consumer must ACTUALLY COMPILE.

## Bounded proof path and exact existing derivative-equivalence API

1. Derive the actual chart differential equivalence at every actual `x∈C.chart.source` from its genuine smooth maps and true open domains. The already existing Mathlib API is in `Mathlib/Geometry/Manifold/MFDeriv/Atlas.lean`, namespace `OpenPartialHomeomorph.MDifferentiable`:

```lean
protected def mfderiv
    (he : e.MDifferentiable I I') {x : M} (hx : x∈e.source) :
    TangentSpace I x ≃L[ℝ] TangentSpace I' (e x)

theorem mfderiv_injective {x : M} (hx : x∈e.source) :
    Injective (mfderiv I I' e x)
```

In the second theorem `he` is the section's differentiability hypothesis. For THIS actual chart construct it internally, for example:

```lean
have hCdiff : C.chart.MDifferentiable (𝓡∂ 4) 𝓘(ℝ,E2×E2) :=
  ⟨fun x hx => (C.smooth x hx).mdifferentiableWithinAt (by simp),
   fun y hy => (C.inverse_smooth y hy).mdifferentiableWithinAt (by simp)⟩
-- hCdiff.mfderiv hx is the actual equivalence, with forward map the true mfderiv.
```

No new chosen tangent trivialization or desired derivative inverse is needed. Compose with `NormedSpace.fromTangentSpace` only if actual normed target representation requires it; preserve correct actual tangent types. `DiffeomorphDerivative.lean` already shows this exact API pattern; do not rebuild it. A small own helper that PRODUCES this equivalence is allowed, not an input certificate.

2. Set `J=Ioo(-2*ε)(2*ε)`, `α(τ)=(C.chart(A τ)).2`, `β(τ)=(C.chart(B τ)).1`. On all of `J`, `hH.curves_source` plus the actual plane-iff fields and global original memberships show `(C.chart(A τ)).1=0` and `(C.chart(B τ)).2=0`. Since `J` is open, these are local identities around EACH `τ∈J`; use local derivative equality with the zero map. Do not differentiate a pointwise equality without its neighborhood justification.
3. At each such `τ`, the genuine chain rule with the actual chart equivalence and the given nonzero ambient velocity at `1` makes `d(C.chart∘A)_τ(1)` nonzero and `d(C.chart∘B)_τ(1)` nonzero. Their opposite components vanish by step2, so the remaining ordinary coordinate velocities `α′(τ),β′(τ)` are nonzero. Derive these facts; do not take them as new premises. For a one-dimensional real source, a continuous linear map is determined by its value at `1`; use linearity/scalar multiplication to obtain the relevant derivative formulas.
4. The ACTUAL `mixedCornerCoordinates` map has, at each `z=(s,t)∈W`, the off-diagonal derivative `(ds,dt) ↦ (dt • β′(t), ds • α′(s))`. Prove it using the actual projection/composition chain rule and normed product derivatives. Nonzero `α′,β′` make this map injective via `smul_eq_zero` over ℝ. A small pure linear helper for this off-diagonal map is allowed if useful; its hypotheses must then be supplied by step3, not added to the terminal theorem.
5. `hH.formula`, `hH.coordinates_target` and the chart's TRUE target right-inverse law give `C.chart ∘ H = mixedCornerCoordinates` on ALL `W`. Because `W` is open, this is eventual equality at any `z∈W`. `hH.smooth_open`, `hH.image_source` and `C.smooth` supply the genuine differentiability and chain rule:
   `d(C.chart∘H)_z = dC_(H z) ∘ dH_z`.
   Its equality with the injective mixed derivative forces `dH_z` injective. Do not merely infer derivative injectivity from the already topological `hH.closed_embedding`; that inference is false in general.

All statements stay on the SAME full openSquare `ε`. No shrink is necessary: DS102 already supplies true curve-source and mixed-target containments on this whole domain, and the original nonzero velocities are global. No new endpoint-independence or actual critical/global-flow work is required. No need for a global smooth total chart map outside its source.

## Honest original-data boundary

Generic DS100/DS101 target-sphere `ContinuousNormalFrame (f i)` does NOT supply a second full smooth normal tube in the available API. Do not alter or strengthen that generic telescope, infer an absent second tube, or claim an unconditional generic DS101 original-data immersion. The mandatory consumer here honestly uses the SAME two literal actual tubes already used by DS102.

In the real original band setting both full tubes already exist (`bandBeltTube`, `bandAttachingTube`), with exact original sphere identity `bandAttachingTube_zero_section`; Codex53 has a direct band chart consumer. DS101 supplies nonzero velocities of the SAME ambient pieces `A τ=normalSlice O T a (Γ τ)`, `B τ=f i (Δ τ)` everywhere; the circle itself is only piecewise smooth. No derivative at a nonsmooth circle join or global smoothness of the glued circle is needed. Preserve the actual curve germs and parameters.

## Official4.35 environment, early source, bounded API probes and receipts

Pinned compiler:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.
Start a NEW scoped `environment.json` from the exact DS102 environment (SHA256 `6e8d57d46c9a4c46520992759c649a523ddc4b0d22725900c27466bb22b62eb3`), prefix only OWN DS103 objects, ensure existing DS102 objects then Codex53 objects remain before inherited dependencies, and retain all inherited paths in order. DS102 already includes the actual DS101 context bank. No dependency rebuild, alternate atlas/model, version switch, or package update.

Write own mathematical source EARLY, compile the generic derivative producer, then immediately write/compile the mandatory actual two-tube consumer. At most three math modules. A concrete own probe is optional, limited to TWO narrow API reads/lookups responding to specific compiler errors; no iterative broad exploration. The exact derivative-equivalence API has already been supplied above. Preserve a precise obstruction/error if blocked instead of weakening the target or adding desired conclusions as premises. Do not read root's independent scalar/partial-frame scope.

In own `.gitignore` explicitly include these unignore rules so successful receipts/logs can be staged by host (plus ordinary `objects/`/cache ignores):

```gitignore
objects/
__pycache__/
!build/
!build/*.log
!build/*.json
```

Keep `.gitignore` OUT of `READY_FOR_COMMIT.files`. Do not touch Git/index yourself. The host manifest must include each successful actual math/Audit `.log` and `.json`, not only sources. Avoid DS102's prior host log-staging failure by preserving visible build evidence from the start.

Compile only owned changed modules to own `objects` using official4.35/current `LEAN_PATH`, recording absolute argv/cwd, source SHA256 before/after, source_stable, exit code, observed finished_at, actual log_path/log_sha256. Do not edit sources during live compilation. Reserve the final eight of the bounded40 steps for all-owned Audit and truthful evidence/manifest.

Audit EVERY declaration owned by every NEW mathematical module, including private/generated and generated names in imported namespaces; allow only `propext`, `Classical.choice`, `Quot.sound`; reject owned axioms, sorry/admit/sorryAx, unsafe, partial, implementedBy. Use the already successful memoized module-ID audit pattern; no unchanged dependency audit or rebuild.

Finish `REPORT.md`, `verification.json`, `READY_FOR_COMMIT.json` with full prerequisite host SHA/source hashes, current source-stable successful receipts for BOTH generic+actual math modules and Audit, exact relative files list including final logs/receipts, all-owned count, and precise next_step. Exclude objects/cache, `.gitignore`, old/dependency sources and unrelated files. Do not fabricate success, source stability, timestamps, log hashes, semantic acceptance, or original-theorem completion. Root handles trusted-host commit and independent semantic review/state.

## Exact claim boundary

Only after the actual derivative-injectivity theorem compiles may this be called a local immersed prescribed patch. Keep all SAME DS102 topological embedded-square, exact prescribed-edge and actual-sphere avoidance data. No framing, global Whitney disk, disk filling, global local-flatness conclusion, Whitney move, DET, cancellation, product, or Poincare conclusion is requested or inferred.
