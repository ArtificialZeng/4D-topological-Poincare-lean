# Next actual boundary-twist localization leaf

**SPEC_READY for endpoint-flat strip; full compactly supported original boundary twist still MISSING.** Documentation-only source diagnosis. No Lean source was written, compiled or changed; none of the additional statements below is reported as a new Lean theorem. C2's current original strip, derivatives, exact incidence and SHEET-normal winding are real suppliers and are not reproved here.

## 1. Exact next bounded C1 producer

Suggested NEW scope `codex/research/git_codex/actual_endpoint_flat_twist_strip/`, separate from C2's current `actual_boundary_twist_strip`. Reuse its exact `Plane`, `Four`, `sheet`, `baseline`, trig incidence and winding objects. Keep the ORIGINAL first coordinate; replacing the whole source by `(h(u),v)` would lose immersion where `h` is flat.

```lean
namespace Poincare4D.EndpointFlatTwistStrip
open Poincare4D.ActualBoundaryTwistStrip
def flatTime (u : ℝ) : ℝ := Real.smoothTransition (2*u-1/2)
def flatStrip (p : Plane) : Four :=
  ![p.1, p.2*Real.sin (2*Real.pi*flatTime p.1),
    p.2*Real.cos (2*Real.pi*flatTime p.1),
    p.2^2-p.2*Real.sin (2*Real.pi*flatTime p.1)/2]
def flatNormal (p : Plane) : Plane := ((flatStrip p) 2,(flatStrip p) 3)

def endpointFlatStripTarget : Prop :=
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧
    0<deriv flatTime τ ∧
    ContDiff ℝ ∞ flatStrip ∧ Injective flatStrip ∧
    (∀ p, Injective (fderiv ℝ flatStrip p)) ∧
    EqOn flatStrip baseline {p | p.1<1/4 ∨ 3/4<p.1} ∧
    (∀ u, flatStrip (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ flatStrip (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤1 →
      (flatStrip (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    flatStrip (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ flatNormal (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,b/2)) ∧
    Bijective (fderiv ℝ flatNormal (τ,1/2)) ∧
    (∀ u, fderiv ℝ flatNormal (u,0) (0,1)=
      (Real.cos (2*Real.pi*flatTime u),-Real.sin (2*Real.pi*flatTime u)/2)) ∧
    flatStrip (τ,1)≠baseline (τ,1)
```

This is a proposed exact target shape, **not elaborated here**. It contains no successful germ/rank/incidence/map input. The final explicit top inequality prevents the producer being mislabeled as a fully localized twist.

### Why this task is achievable and nonduplicate

`Real.smoothTransition.contDiff`, `.zero_of_nonpos`, `.one_of_one_le`, `.continuous`, `.monotone` already exist in pinned `SmoothTransition.lean:162–234`. Thus the entire open vertical side strips agree with baseline, not only their values at u=0,1. ALL derivatives there follow from real open `EqOn`, without demanding infinite endpoint jets as an input.

The only small scalar prerequisite absent as a named API in that file is positive derivative / strict monotonicity of smoothTransition on `(0,1)`. Derive it directly from the existing positive denominator and exp(-1/x) formula; do not assume it. IVT then provides a unique `τ` with `flatTime τ=1/4`; positivity gives actual transverse incidence. The existing `cosine_zero_in_unit` applies to `flatTime u`; the other cosine-zero level is excluded by v≥0 just as in C2. No new Sard/transversality framework is needed.

Global injectivity and rank retain the original proof's recovery: first coordinate recovers u, and `sin(θ)*F₁+cos(θ)*F₂=v`. In the derivative the new θ' terms cancel in that recovery. This remains valid on flat plateaus because the first coordinate is u, not h(u). The new normal crossing determinant is `-π*h'(τ)/2`, not the old numerical `-π/2` by unsupported reparametrization.

Optional after the geometry: the bottom nonzero normal-to-SHEET path is the existing ellipse with time h(u). The explicit endpoint-relative homotopy uses time `(1-s)*h(u)+s*u`. It does not create an arbitrary circle section or identify this sheet loop with the actual Whitney normal obstruction. Do not delay the genuine open side-germ checkpoint for optional winding packaging.

## 2. Top closure is a distinct actual geometric gap

Endpoint flattening does **not** fix the top. At `(τ,1)` the second coordinate is 1 while baseline's is 0. It therefore cannot yet be inserted into an unchanged original disk along all three non-bottom sides.

A naive angular cutoff `θ(u,v)=2π*h(u)*χ(v)` is also insufficient: when h(1)=1 and χ(v)=1/2, the right vertical edge has third coordinate `-v`, not baseline `+v`. More generally a nonvanishing unit recovery pair along every horizontal row would supply an endpoint-fixed homotopy from the once-around row to the constant top row. This flags the missing geometry, not an impossibility theorem for boundary twisting. A correct outer closure must change that recovery mechanism or use an actual additional embedded transition/cap, and prove smoothness/rank, seam open germs and incidence for the whole modified patch. Pointwise interpolation of f−baseline does not prove those facts.

## 3. Concrete SHEET-versus-DISK quotient warning

The existing ellipse has winding −1 in the normal plane to `sheet`. It is not the same quotient as normal-to-DISK. This distinction can be seen in the literal model without appealing to absent geometry.

Put s=sinθ, c=cosθ. The actual derivative has a global left inverse `(w₀, s*w₁+c*w₂)`. Its kernel is spanned by `n₁=(0,c,−s,0)` and `n₂=(0,0,0,1)`, hence their quotient classes give a coherent free disk-normal frame on the whole parameter plane. For the actual sheet-tangent transverse vector `e₁=(0,1,0,0)`,

```
e₁ = s*F_v + c*n₁ + (s²/2−2*v*s)*n₂.
```

At bottom v=0 its quotient coordinates are `(c,s²/2)`, **not** `(c,−s/2)`. The closed bottom coordinate path is null: it lies in the closed upper half-plane, is nonzero and can be homotoped to +i through `(1-t)*(c+i*s²/2)+t*i`, with positivity for t>0. This is a source-level linear-algebra calculation, not a newly compiled quotient/winding theorem. It does not assert that the complete ORIGINAL Whitney obstruction is zero; the original other edges/corners and top closure are not in this model. It does demonstrate concretely why the existing sheet ellipse −1 cannot itself be used as the desired obstruction-change proof.

## 4. Ultimate original consumer — keep these separate

After the endpoint-flat producer, the actual required theorem is a compactly supported replacement of the SAME `ProtectedGenericDisk.beta` in an actual open-edge room, preserving the original boundary map and its boundary-tangent germ, leaving the original corner neighborhoods unchanged, and producing the NEW collar together with actual global smooth/rank and exact new disk–sheet incidence. The fixed sheet must be the original `normalSlice O T a` or its other-sheet counterpart in a genuine adapted native chart; none of those coincidences/domain containments is supplied merely by the Euclidean formula.

Current `ProtectedGenericDisk.eq_open` identifies the OLD disk with the OLD collar on the entire frontier neighborhood. It cannot remain the same unchanged germ where the inward derivative changes. Produce a genuinely new collar, retaining the old corners and arcs. Reuse `actualFrontierLift B ε` of `WholeBoundarySectionFinal.lean:168`, which includes the actual corner interpolation and actual sheet representatives. Do not select a new free-frame section or modify only a weak middle-edge record to make the integer favorable.

The final integer comparison must be in the NEW actual normal quotient `TangentSpace/(range mfderiv betaNew)`, using the section prescribed by that new original collar. Old and new disk tangent planes may differ even at the same boundary point, so equality of ambient points does not identify the two quotient bundles. The intended ±1 transformation must be proved through actual coordinates/orientation and the complete preserved corners. Existing scalar winding-additivity/naturality lemmas can consume this comparison **after** it is produced; they do not supply the geometric replacement or comparison.

Actual global disk replacement, complete prescribed-section integer change, repeated integer correction, DET/Whitney moves/handle cancellation and full Poincare remain unproved here. The proposed C1 task only closes a necessary genuine open vertical-germ leaf; its top failure is deliberately part of the target.
