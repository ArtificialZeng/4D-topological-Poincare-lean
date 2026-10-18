# Explicit local cusp: exact proof task, not a compiled theorem

Status: mathematical construction and implementation specification only. DeepSeek owns the DS-009 proof; this document adds no Lean wrapper, axiom, compilation or acceptance claim. The formula is proposed in this coordination, not attributed to Lashof. It supplies one concrete geometric ingredient for the frozen `RegularRayChart` consumer.

## Exact first producer

Let E be a finite-dimensional real normed vector space. In Lean, use `[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]`. The required actual instance is `E := EuclideanSpace ℝ (Fin 3)`; a generic helper without that compiled instance does not complete DS-009. The product is the ordinary Lean product norm/topology, not an identification of its norm with the Euclidean norm on E4.

Given real c, λ with λ>0 and continuous w:ℝ→ℝ with w(t)>0 for every t, define exactly

```text
β(z) = (1 + ‖z‖)⁻¹ • z,
T(s,z) = c + λ exp(s) + ‖z‖²,
G(s,z) = (T(s,z), w(T(s,z)) • β(z)).
```

The last component equals `(w(T)/(1+‖z‖)) • z`, the literal DS-009 formula. Required outputs, all from these hypotheses:

```text
IsOpenEmbedding G;
IsProperMap (fun x : {x : ℝ × E // 0 ≤ x.1} => G x.val);
∀ x, c < (G x).1 ∧ ‖(G x).2‖ < w ((G x).1);
G (1,0) = (c + λ exp(1), 0).
```

Neither c>0 nor a global positive lower bound for w is required. Finite dimensionality is needed for the compactness argument; open embedding and the image/center identities do not need it. No desired chart, fitted inverse, properness, injectivity or corridor conclusion may be an input.

## Open embedding, with the actual inverse

First make β an open partial homeomorphism from E onto the open unit ball. For r=‖z‖≥0,

```text
‖β(z)‖ = r/(1+r) < 1;
β⁻¹(u) = (1-‖u‖)⁻¹ • u   when ‖u‖<1.
```

The inverse identity follows from `1-r/(1+r)=1/(1+r)` and, conversely, `‖u‖/(1-‖u‖)` for the norm of β⁻¹(u). All denominators are strictly positive on the stated domains. Norm, inversion away from zero and scalar multiplication prove continuity. This is an elementary new helper for the **rational** formula.

There is a literal API mismatch to avoid: pinned Mathlib `OpenPartialHomeomorph.univUnitBall` uses `z / sqrt(1+‖z‖²)`, with inverse `u / sqrt(1-‖u‖²)`. It does not directly certify the displayed rational β. The square-root alternative would work geometrically, but changing to it is an explicit target revision, not simplification of the current formula.

Factor G as K∘A, where

```text
A(s,z) = (c + λ exp(s) + ‖z‖², z),
D = {(t,z) | c + ‖z‖² < t},
A⁻¹(t,z) = (log((t-c-‖z‖²)/λ), z) on D;

K(t,z) = (t, w(t) • β(z)),
Q = {(t,y) | ‖y‖ < w(t)},
K⁻¹(t,y) = (t, β⁻¹((w(t))⁻¹ • y)) on Q.
```

A is a homeomorphism from the whole product onto the open set D. K is a homeomorphism from the whole product onto the open set Q; the positive continuous width makes Q open and its inverse continuous. Thus both are open embeddings and so is G. For a direct single-chart construction, put

```text
z(t,y) = β⁻¹((w(t))⁻¹ • y),
Ω = {(t,y) | ‖y‖ < w(t) and c + ‖z(t,y)‖² < t}.
```

The second inequality is imposed on Q, where z is continuous; hence Ω is open in the ambient product. G has range exactly Ω, and its inverse there is

```text
(t,y) ↦ (log((t-c-‖z(t,y)‖²)/λ), z(t,y)).
```

The factor λ in the logarithm is necessary. Extending the inverse as a total Lean function does not remove the domain conditions needed in the inverse/continuity proofs.

## Whole closed-halfspace properness

It is enough to prove that the scalar height T restricted to H⁺={s≥0} is proper. If a compact K⊂ℝ has upper bound B, enlarge B to ensure B≥c+λ+1. A point of T⁻¹(K) in H⁺ satisfies

```text
0 ≤ s,
‖z‖² ≤ B-c,
exp(s) ≤ (B-c)/λ,
s ≤ exp(s) ≤ (B-c)/λ.
```

The last inequality follows, for example, from `s+1≤exp(s)`. Set S=(B-c)/λ and R=1+(B-c), both positive. For r=‖z‖, `r≤1+r²`, so r≤R. The preimage is therefore contained in the compact rectangle `[0,S] × closedBall(0,R)`. It is closed there, since T is continuous and compact K is closed in ℝ. Transporting this compact set to the literal closed-halfspace subtype proves its compactness in the correct domain topology. This is a compact-preimage proof for **all transverse coordinates**, not just the axis.

Pinned Mathlib provides two useful exact APIs:

* `isProperMap_iff_isCompact_preimage` in `Topology/Maps/Proper/CompactlyGenerated.lean:29`, for Hausdorff compactly coherent targets (in particular ℝ).
* `isProperMap_of_comp_of_t2` in `Topology/Maps/Proper/Basic.lean:153`: if f,g are continuous, g∘f is proper and the intermediate target is Hausdorff, then f is proper. Take f=G|H⁺ and g=Prod.fst, after proving T|H⁺ proper.

This route avoids unnecessary width estimates in the properness proof. As either s→+∞ or ‖z‖→∞ in H⁺, height escapes to +∞. The term ‖z‖² is what prevents transverse compression from converging to a finite target boundary.

The image bound follows from λ exp(s)>0 and ‖β(z)‖<1; positivity of w allows multiplication. At (1,0), β(0)=0 and ‖0‖²=0, yielding the exact center identity.

## Actual corridor and puncture consumer, separate next step

Let V⊂ℝ×E3 be open, exclude 0, and contain every (t,0) for t≥a>0. Let T₀>a be the original transformed center. Choose c=(a+T₀)/2 and λ=(T₀-c)/exp(1). Then c>0, λ>0 and G(1,0)=(T₀,0).

The width can itself be produced from this **given open set**, rather than assumed fitted:

```text
w(t) = min(1, (1/2) infDist((max(c,t),0), Vᶜ)).
```

Because Vᶜ is nonempty closed and each sampled axis point belongs to V, w is positive and continuous on all ℝ. For t≥c, the slice `{t}×ball(0,w(t))` lies in V. Here the product distance between (t,y) and (t,0) is ‖y‖; the formula does not silently use an E4 Euclidean product norm. Thus the entire range of G lies in V. Exact source APIs are `Metric.continuous_infDist_pt`, `Metric.infDist_pos_iff_notMem_closure`, and `IsClosed.notMem_iff_infDist_pos` in `Topology/MetricSpace/HausdorffDistance.lean:556–584`.

After a coordinate linear homeomorphism into E4 and inversion x↦x/‖x‖² on E4\{0}, this yields a genuine regular ray chart in the selected punctured corridor. Properness first passes from the full target to the punctured subtype (the map avoids 0), then through the homeomorphisms. Define its actual ray by t↦F(1+t,0); the axis equation is then literal. Properness here is in punctured E4, not in all E4 including the deleted endpoint. Constructing the coordinate map, subtype transports and package is still a separate uncompiled obligation.

The full global family additionally requires a genuine original-center radialization homeomorphism, pairwise disjoint radial stems, locally finite corridor selection and pullback to the original centers. None is asserted by DS-009 or supplied as a desired-family premise to this first local task.
