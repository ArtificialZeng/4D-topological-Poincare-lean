# A complete three-side-fixed boundary-twist patch: exact CP1/CP2 contract

Status: **SPEC_READY; explicit mathematics checked, not yet Lean-certified.** No mathematical source was edited or compiled in this scope. The construction below is an explicit proposed producer, not a theorem imported from the literature. It eliminates the previous strip's unfixed top while exposing a genuine zero of the prescribed **disk-normal** class. It does not yet prove the original global Whitney framing correction.

## 1. Immediate bounded C2 task and genuine consumer

C2 may own a NEW `actual_complete_boundary_twist_patch` scope, reusing its sealed strip environment at `2012d905e98163e53594228c97547440a42b964f` and C1's endpoint-flat scalar suppliers. C1 independently owns the old endpoint-flat strip and its actual quotient calculation; do not duplicate either. Prove CP1 first, commit, then CP2. The formulas are the target data, not hypotheses. Actual embedding, rank, sheet incidence and quotient zeros must be produced.

The source patch is `[0,1] × [0,2]`. Its bottom is the physical Whitney boundary; its other three sides are gluing seams in the original disk. The unchanged open top germ is around **v=2**, not v=1. A positive affine rescaling can later place this rectangle in an original collar room; that native placement and same original disk replacement are separate producers.

Exact reusable C1 names (live source bytes pinned in SOURCE_PINS.json):

- `Poincare4D.EndpointFlatTwistStrip.flatTime`, `angle`, in `EndpointFlatTarget.lean:13–14`.
- `flatTime_smooth`, `flatTime_left`, `flatTime_right`, `flatTime_bounds`, `flatTime_strict`, `flatTime_deriv_pos`, `crossing_parameter`, in `FlatScalar.lean:10,31–78`.
- `crossing_parameter` produces a unique real τ with `1/4<τ<3/4`, `flatTime τ=1/4`, `0<deriv flatTime τ`, and `∀u, flatTime u=1/4 ↔ u=τ`.
- Existing `Plane`, `Four` and `sheet` are C2's `ActualBoundaryTwistStrip` objects. Its `baseline` is curved, so **define a new straightBaseline**, do not silently reuse that name.

## 2. Fixed explicit map

Let `h(u)=flatTime(u)=smoothTransition(2u−1/2)`, `θ(u)=2πh(u)` and

```
κ(v) = 1 − smoothTransition(2v−1)
p(v) = v κ(v)
B(u,v) = (u,0,v,0)
F(u,v) = (u,
          p(v) sin θ(u),
          v + p(v)(cos θ(u)−1),
          −p(v) sin θ(u)/2 + v p(v)(1−cos θ(u))).
```

All four ambient indices below are zero-based. The fixed sheet is `x₂=x₃=0`; `e₁=(0,1,0,0)` is its tangent transverse to the common boundary direction `e₀`.

Cutoff facts to prove from existing SmoothTransition APIs: κ is smooth, `0≤κ≤1`, κ=1 for v≤1/2, κ=0 for v≥1, and κ′≤0. Thus p=v below 1/2 and p=0 above 1. On v≥0, p≥0 and `p′=κ+vκ′≤1`. These facts, including derivative bounds in the transition, are sufficient; no arbitrary successful interpolation input is needed.

### CP1 raw target shape

The following is a target specification, not an elaborated source file. C2 must freeze its real Lean version before proving it.

```lean
def cutoff (v : ℝ) := 1 - Real.smoothTransition (2*v-1)
def amplitude (v : ℝ) := v * cutoff v
def straightBaseline (q : Plane) : Four := ![q.1,0,q.2,0]
def completePatch (q : Plane) : Four :=
  let s := Real.sin (angle q.1)
  let c := Real.cos (angle q.1)
  let p := amplitude q.2
  ![q.1, p*s, q.2+p*(c-1), -p*s/2+q.2*p*(1-c)]
def sheetReading (q : Plane) : Plane :=
  ((completePatch q) 2, (completePatch q) 3)
def rectangle : Set Plane := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 2

def completePatchGeometryTarget : Prop :=
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧
    0<deriv flatTime τ ∧
    ContDiff ℝ ∞ completePatch ∧
    (∀ q, Function.Injective (fderiv ℝ completePatch q)) ∧
    Set.InjOn completePatch {q | 0≤q.2} ∧
    Set.EqOn completePatch straightBaseline
      {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} ∧
    (∀ q, 0≤q.2 → completePatch q≠straightBaseline q →
      q∈Set.Icc (1/4:ℝ) (3/4) ×ˢ Set.Icc (0:ℝ) 1) ∧
    (∀ u, completePatch (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ completePatch (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u, fderiv ℝ completePatch (u,0) (0,1)=
      ![0,Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (completePatch (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    completePatch (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ sheetReading (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,
        Real.pi*deriv flatTime τ*a/2+b/2)) ∧
    Function.Bijective (fderiv ℝ sheetReading (τ,1/2))
```

Additionally record compactness of the literal support container and `IsEmbedding` of the restriction to `rectangle` (continuous injective map from a compact space to a Hausdorff space). A global `Injective completePatch` is **false in general** on negative-v extensions; the target deliberately asks InjOn the entire upper half-plane. A claim of globally compact support in ℝ² is also false for this extension; support is compact relative to the source half-plane and hence the actual patch.

## 3. Checked rank, injectivity and incidence calculations

Put s=sinθ, c=cosθ, k=p′, t=θ′. The derivative columns are

```
F_u = (1, p*c*t, -p*s*t, -p*c*t/2 + v*p*s*t)
F_v = (0, k*s, 1+k*(c-1), -k*s/2 + (p+v*k)*(1-c)).
```

Let `(a,b,d)` be the last three entries of F_v. For v≤1/2, k=1 and `(a,b)=(s,c)`, so F_v≠0. For v>1/2, if a=b=0, then s=0, c=−1 and k=1/2 (the s≠0 case gives k=0,b=1, and c=1 gives b=1). Then d=2p+v>0. Since F_u has first coordinate1 and F_v first coordinate0, the derivative is injective on ALL ℝ², including cutoff boundaries.

For injectivity on v,w≥0, the first coordinate fixes u. If s≠0, the second coordinate fixes p and the third fixes v. If s=0,c=1 the third coordinate is v. If s=0,c=−1, the last two coordinates are `Y=v−2p(v)`, `Z=2v p(v)`; each v solves `v²−Yv−Z=0`. Equal Y,Z imply `(v−w)(v+w−Y)=0`. The second factor is `w+2p(v)≥0`; if zero, w=0,p(v)=0, and equality of Y forces v=0. Therefore v=w. No monotonicity/injectivity of amplitude is being assumed.

For a sheet intersection with v>0, the two normal coordinates imply

```
v=p(1−c),     s=2v(1−c),     1+4v²=2κ(v).
```

The last identity and κ≤1 give v≤1/2. Hence κ=1 and v=1/2, c=0,s=1. The old trig lemma applied to h and `crossing_parameter` gives u=τ. This excludes EVERY transition-region extra crossing, not merely generic additional crossings.

At the crossing, the normal derivative is

```
(a,b) ↦ (−θ′(τ)*a/2, θ′(τ)*a/4+b/2),
determinant = −θ′(τ)/4 = −π*h′(τ)/2 < 0.
```

The off-diagonal term θ′a/4 is essential: this new map's fourth coordinate differs from C1's old strip. Do not copy its old diagonal normal derivative.

## 4. CP2: genuine quotient section, one actual zero and its sign

Define the real quotient, not a surrogate bundle:

```
Q(q) = Four ⧸ range(fderiv ℝ completePatch q)
σ(q) = Submodule.Quotient.mk e₁ : Q(q).
```

The key raw output is

```
∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
  (σ(u,v)=0 ↔ u=τ ∧ v=1/4).
```

Thus σ is nonzero on the whole boundary of the source rectangle, not only on its physical bottom. This interior zero is not a disk self-intersection and is not the sheet intersection at v=1/2; the three notions must stay distinct.

### Checked exact zero calculation

Since first(F_u)=1 and first(F_v)=0, `σ=0` iff `b=d=0`, where b,d are the derivative entries above. Rank then ensures a≠0.

For 0≤v≤1/2, k=1,p=v, hence `b=c` and `d=−s/2+2v(1−c)`. Their simultaneous zero forces c=0,s=1,v=1/4.

For v>1/2, b=0 implies `k(1−c)=1`, so k>0 and k≤1. If d=0 then

```
k*s/2 = p/k + v.
```

The right side is >1/2, while `(k*s)²=2k−1≤1`, so the left side is ≤1/2. Contradiction. Here k≤1 uses κ′≤0 and v≥0; omitting that derivative fact would invalidate this exclusion.

### Actual local quotient coordinates and derivative

On the open set U={q | a(q)≠0}, put `w̄_i=w_i−w₀(F_u)_i` and define

```
R(q)(w) = (w̄₂ − (b/a)w̄₁, w̄₃ − (d/a)w̄₁).
```

Prove `ker R(q)=range DF(q)` and surjectivity, and OUTPUT

```
E(q) : Q(q) ≃L[ℝ] Plane,
E(q)(Quotient.mk w)=R(q)(w),
E(q)[e₂]=(1,0), E(q)[e₃]=(0,1).
```

The decomposition
`w=w₀ F_u+(w̄₁/a)F_v+R(q)(w).1 e₂+R(q)(w).2 e₃`
proves these facts. Joint smoothness of R on U gives a coherent local reading; independent pointwise basis choices are insufficient. At q₀=(τ,1/4), a=1, F_v=e₁ and the ambient determinant of `(F_u,F_v,e₂,e₃)` is +1, so this is the positive local quotient orientation for the ordinary ordered source and ambient bases.

For the actual section,

```
E(q)σ(q)=r(q):=(−b/a,−d/a).
```

Near q₀ (where κ=1),

```
r(u,v) = (−cot θ(u), 1/2−2v*(1−cosθ(u))/sinθ(u)),
Dr(q₀)(A,B) = (θ′(τ)A, −θ′(τ)A/2−2B),
det Dr(q₀) = −2θ′(τ) = −4π*h′(τ) < 0.
```

CP2 must prove this derivative, nondegeneracy, sign and actual quotient identity. Calling it local topological index −1 requires the corresponding local-degree theorem; unless that API is actually instantiated, the Lean milestone is **one negative nondegenerate zero**, not a finished integer correction theorem. C2 can use `r` defined by the rational expressions globally (division at zero is harmless as a total expression), but its asserted quotient interpretation and smoothness are only on U.

Suggested exact CP2 raw target fields: the SAME τ as CP1; the zero iff above; R kernel/surjectivity/coherent quotient readings on U; `r(q₀)=0`; the displayed derivative formula and bijectivity; the explicit 2×2 determinant equality and negativity. No successful zero count, quotient frame, winding or integer-change input is permitted.

## 5. What this fixes, and exactly what remains for original Whitney framing

The old unclosed strip has actual bottom coordinates `(cosθ,sin²θ/2)` in its free global disk-normal frame, a null loop. The new closure does not retroactively change that computation. It changes how a full patch normal trivialization meets the top and side germs: the actual section [e₁] now has one interior zero while remaining nonzero on every patch boundary edge. This supplies genuine input for a relative Euler/boundary-degree comparison.

The canonical final consumer is `Poincare4D.ActualWholeBoundaryInteger.WholeBoundaryIntegerData` and `HasWholeFrontierExtension`, in `actual_whole_boundary_integer/source/WholeBoundaryIntegerTarget.lean:33–74`. Its original section must be the actual lift constructed as `actualFrontierLift B ε`, not a favorable arbitrary `WholeBoundarySection`:

- `codex-3/.../WholeBoundarySectionFinal.lean:133`: `frontierNativeCurve` pastes the real lower/upper curves, including corners.
- `:168`: `actualFrontierLift` casts that SAME native curve into the actual tangent fibre.
- `:197–220`: the actual section producer uses that lift.

Remaining precise leaves:

1. **Native insertion:** a genuine adapted room simultaneously identifies the original sheet with the literal sheet and the original disk patch with straight B, preserves the original boundary parameter and actual normal representative, and contains this rescaled patch. It is not supplied by C2's ℝ⁴ formula. Prove the new disk map is smooth/rank, globally has only the tracked extra sheet intersection, and does not acquire collisions with the original outside patch. The compact three-side germs make pasting possible; they do not prove those ambient separation facts.
2. **New original collar:** `ProtectedGenericDisk.eq_open` identifies the old disk with its old collar near the WHOLE frontier. The new inward derivative differs on the chosen lower interval, so the unchanged old collar record cannot be reused. Produce a new collar with original arcs/corner neighborhoods and its own full actual section. Do not claim the old boundary-germ-fixed homotopy contract survives unchanged.
3. **Full patch relative Euler/degree:** obtain a coherent full actual normal trivialization, prove the boundary winding of the actual nonzero section equals the sum of local indices, and instantiate the single negative zero above. CP2's local coordinates alone are not a global trivialization.
4. **Canonical original comparison/excision:** identify the inserted patch's boundary class with the NEW full `actualFrontierLift`, transport the unchanged outside/corners in the actual old/new quotient bundles, and prove `integerNew = integerOld − 1` with explicit orientation convention (or +1 for the reflected construction). Equality of boundary base points does not identify different tangent-plane quotients. Existing scalar winding additivity only consumes this geometric comparison.
5. Iterate actual ±1 corrections while recording every added sheet intersection and preserving existing marked geometry. Embedded Whitney disks, DET, Whitney moves, 2/3 cancellation and the full Poincare theorem remain open formalization dependencies.

A mirror `(F₀,F₁,F₂,−F₃)` fixes the same B and sheet and reverses the local normal-zero determinant; an opposite-sign corollary may follow after CP1/CP2, with the ambient orientation kept fixed. Do not delay the first completed negative patch for that optional corollary.

## 6. Acceptance and source status

Freeze real targets; compile on the established official Lean 4.35.0 environment; run owned raw-consumer and standard-three-axiom/private-generated safety gates. Preserve C1/C2 predecessor declarations. Author-compiled candidates can be consumed immediately; global framing milestone requires the original-section semantic comparison above. This document changes no project completion percentage and reports no new Lean proof.

Source correspondence is limited: the classical boundary-twist operation changes relative framing and introduces a disk–sheet intersection, as in the existing primary Whitney-tower notes already recorded by the project. The explicit formula, its cutoff and the calculations here are our construction, to be kernel-verified; they are not asserted to be a verbatim published parameterization.
