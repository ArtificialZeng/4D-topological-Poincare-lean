# B2S continuation 3 — product birth and Euclidean radius separation

Claude leads. Original theorem INCOMPLETE. Accepted freeze and the five active
`B2SWorkerTargets` are unchanged. Neither excluded module is imported. No worker
is dispatched here; all six NEW helper targets below remain unproved.

## Checked dependency graph

```mermaid
flowchart TD
  C[OPEN smooth product cutoff factory] --> PX[ProductCutoffs data]
  PX --> SX[proved axial and transverse bounds]
  SX --> DF[proved actual Frechet derivative]
  DF --> NC[proved exact product critical set]
  NC --> PB[proved product birth relative to positive baseline]
  PB -. OPEN core-preserving normalization and geometric data .-> B4[frozen B2S4]
  CH[proved local smooth baseline chart] -. raw pullback fails frozen normalization .-> B4
  GP[OPEN relative normal-filling supplier] --> N[EuclideanNormalDisk]
  N --> R[RadiusReparam]
  SHIFT[OPEN supported planar source shifts] --> R
  CENTER[proved finite small-center separation] --> R
  R --> RD[proved RadialDisk output in E4]
```

## Current leaves, size and checked ancestors

| Leaf | Status / size | Exact ancestor or dependency | Remaining boundary |
|---|---|---|---|
| Axial transition | PROVED; 58-line module | `product_axial_lower`, `product_axial_positive`, B2SBirthSlopeX | explicit cutoff values/derivative bounds are hypotheses |
| Transverse transition | PROVED; ~50 lines | `norm_sub_norm_le`, `product_transverse_positive`, B2SBirthSlopeT | normed-space lemma applied to actual transverse derivative |
| Product function calculus | PROVED; two modules <110 lines each | B2SBirthProduct, B2SBirthProductDeriv; Mathlib CLM calculus, PiL2 norm and Riesz map | exact Q derivative norm is 2*norm(y), not assumed |
| No extra critical points | PROVED; <100 lines | B2SBirthNoCrit, both slope bounds, actual derivative formula | input ProductCutoffs and explicit smallness inequalities |
| Product birth | PROVED CONDITIONALLY on cutoff data; <50 lines | B2SBirth.product_birth_exists | not LocalBirth: reference baseline differs from x0 |
| Baseline coordinate chart | PROVED; <130 lines | B2SBirthChart; Mathlib InverseFunctionTheorem/ContDiff.lean | local C∞ inverse at every point; raw chart does not fix core normalization |
| Literal B2S4 producer | OPEN; geometric normalization has no verified <=300-line decomposition | accepted LocalBirth fields; baseline chart obstruction below | factory of cutoffs, compatible whole-core normalization and remaining model geometry |
| Finite unequal-pair radii | PROVED; <70 lines | B2SDiskCenters; Polynomial.finite_setOfPred_isRoot | arbitrarily small center; no ambient GP assumed |
| Reparametrized radial disk | PROVED CONDITIONALLY; <120 lines | B2SDiskReparam; actual mfderiv chain rule; accepted rings lemma | input normal disk and terminal source reparametrization |
| Source-radius assembly | PROVED CONDITIONALLY; <100 lines | B2SDiskAssembly; finite center lemma and boundary embedding | exact NormalFilling and FiniteSourceShift suppliers are exposed |
| Euclidean GP normal filling | OPEN / L–XL | requested GPLRegular/GPLDisk/GPLStable statements in B2S_GP_NEEDS.md | those statements are ancestors, not this supplier |
| Planar source shift | OPEN / M, estimated 100–250 lines with suitable flow/inverse API | `FiniteSourceShiftInput`, B2SDiskReparam | distinct from target-space 4D GPLSupported; no object copied |

All line budgets for unproved work are estimates, not verified proof lengths.
The earlier B2/B3/A3/B1 interfaces remain as in the archived continuation-2 DAG.
This checkpoint closes neither B2S4 nor B2S5Disk nor the original B2 consumer.

## Explicit constants and actual slope certificates

Choose positive a,R,c and
`s0=s1=min(a^2/(16*(1+2*c)), R^2/(16*a*c))`.
B2SBirthSlopeX/T prove positivity and BOTH required smallness inequalities.
The axial bound is `3*a^2-s1-2*c*(s0+s1)`; the transverse bound is
`2*R-(s0+s1)*(2*a)*(c/R)`. B2SBirthNoCrit proves exact critical points
`(r,0),(-r,0)` when s1=3*r^2, r>0, r<=a. The producer chooses r=sqrt(s1/3).
ProductSupport is the actual compact box `[-2a,2a] × closedBall(0,2R)`.
Outside it the height is exactly the positive regular baseline, not a label.

The deterministic dev/num script tests 100,000 points with a C2 quintic cutoff;
its sampled minima are positive and the model gradients vanish at the two roots.
It is NOT a C∞ construction, exact certificate or premise of a Lean proof.

## Verified normalization obstruction — exact reason B2S4 stays OPEN

The accepted LocalBirth fixes the formula
`h(x)=x0+bump(x)*(birth(3*r^2)(x)-x0)`, with bump=1 on a neighbourhood of the
ENTIRE connecting segment. It therefore fixes `h(axis r)=-2*r^3`.
The proposed baseline chart sends `(r,0)` to `(r^3+s0*r,0)` and retains the
critical value -2*r^3 under raw pullback. For r>0,s0>0,r^2+s0<1 that coordinate
is strictly smaller than r. The compiled `frozen_birth_chart_obstruction`
proves that any frozen LocalBirth with that critical point and value is
impossible. It uses the actual frozen formula and exact critical-locus field.

This does NOT disprove B2S4 or rule out another normalized construction. It
shows why the plain regular-coordinate chart is insufficient. One still needs
an extension/gluing that retains the literal cubic on a neighbourhood of the
whole segment, makes the exterior the coordinate function, and returns a
single C∞ bump valued in [0,1] as required by the freeze. No such theorem is
silently assumed here and no accepted statement was changed. The five active
worker statements, even if supplied, do not alone prove this compatibility.

## Exact GP requirements and local progress

B2S_GP_NEEDS.md contains full signatures and author-source paths for
`exists_small_finite_transverse`, `diskTransversalityTarget_holds`'s frozen target,
and `c1_sheet_stability`, plus their actual hypotheses. Their objects were not
copied or imported from the other environment family.

The local center proof uses c(t)=t+i*t^2. Equal distances of unequal z,w from
c(t) give a nonzero real polynomial of degree at most two. Finitely many such
pairs exclude finitely many t, so any neighbourhood of zero contains an allowed
center. This creates unequal radii; it does not duplicate the active worker's
finite-gap STABILITY target.

`EuclideanNormalFillingInput` is the exact missing GP supplier: same boundary,
image in D.V minus D.A, smooth immersed disk and finite unequal source pairs.
`FiniteSourceShiftInput` supplies a source diffeomorphism compactly supported
inside the unit disk, equal to z-b at finitely many interior points. The proved
`radiusReparam_of_source_shifts` separates all interior double-pair radii;
boundary-boundary coincidences are excluded by boundary injectivity, and
boundary-interior pairs already have distinct radii. `radialDiskOfReparam`
uses actual mfderiv composition and preserves the disk image. The theorem
`euclidean_radial_of_suppliers` gives the complete Euclidean frozen output
under these TWO explicit hypotheses. Neither supplier is a new axiom or proof.

## NEW bounded helper candidates (not assigned)

Exact compiled Props are in source/B2SWorkerTargets2.lean, including the explicit
profile functions and derivatives. Four are planned 40–70-line Mathlib proofs; the two compactness plumbing
targets may be smaller and must not be padded. These are estimates using
existing chain-rule/compactness APIs, not guarantees or wraps
around the missing geometric producer. None duplicates an active worker target.

| New target | Estimated proof | Hints |
|---|---:|---|
| W2TransitionDerivativeBound | 50–70 lines | smoothTransition is constant outside [0,1]; at endpoints use global min/max. Continuity of its derivative and compactness bound its absolute value. |
| W2AxialProfile | 50–70 | chain rule for sigma((4a²-t²)/(3a²)); outside 2a use flat derivative; inside use abs(t)<=2a. c=4M/3. |
| W2TransverseProfile | 50–70 | derivative of norm-squared in real Hilbert space, Riesz isometry and norm(y)<=2R. Same flat-endpoint cases and c=4M/3. |
| W2SmallProductSupport | 15–30 | take a small ball in V, choose a=R=radius/8, and use the max norm on the product. |
| W2GlobalBaselineBijective | 50–70 | t³+s0*t is strictly increasing for s0>0; use IVT on [-B,B], B=abs(b-Q(y))+1. This gives a global chart ingredient, not the missing core normalization. |
| W2UniformDiagonalGap | 25–60 | local injectivity cover of the compact disk; a Lebesgue-number argument excludes sufficiently close unequal coincident source pairs. Immersion -> local injectivity is a separate input. |

These actual statements, not new proof claims, follow:

```lean
def axialProfile (a t : ℝ) : ℝ := Real.smoothTransition ((4*a^2-t^2)/(3*a^2))
def axialProfileD (a t : ℝ) : ℝ :=
  deriv Real.smoothTransition ((4*a^2-t^2)/(3*a^2)) * (-2*t/(3*a^2))
def transverseProfile (R : ℝ) (y : BirthTrans) : ℝ :=
  Real.smoothTransition ((4*R^2-‖y‖^2)/(3*R^2))
def transverseProfileD (R : ℝ) (y : BirthTrans) : BirthTrans →L[ℝ] ℝ :=
  (-2*deriv Real.smoothTransition ((4*R^2-‖y‖^2)/(3*R^2))/(3*R^2)) •
    InnerProductSpace.toDual ℝ BirthTrans y

/-- New helper candidates only; none is asserted as a proved theorem. -/
def W2TransitionDerivativeBound : Prop := ∃ M : ℝ, 0 < M ∧
  (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) ∧
  (∀ t : ℝ, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0)

def W2AxialProfile : Prop := ∀ a M : ℝ, 0 < a → 0 < M →
  (∀ t, |deriv Real.smoothTransition t| ≤ M) →
  (∀ t, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0) →
  ContDiff ℝ ∞ (axialProfile a) ∧ ∀ t : ℝ,
    HasDerivAt (axialProfile a) (axialProfileD a t) t ∧
    axialProfile a t ∈ Icc 0 1 ∧ |axialProfileD a t| ≤ (4*M/3)/a ∧
    (|t| ≤ a → axialProfile a t = 1 ∧ axialProfileD a t = 0) ∧
    (2*a ≤ |t| → axialProfile a t = 0 ∧ axialProfileD a t = 0)

def W2TransverseProfile : Prop := ∀ R M : ℝ, 0 < R → 0 < M →
  (∀ t, |deriv Real.smoothTransition t| ≤ M) →
  (∀ t, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0) →
  ContDiff ℝ ∞ (transverseProfile R) ∧ ∀ y : BirthTrans,
    HasFDerivAt (transverseProfile R) (transverseProfileD R y) y ∧
    transverseProfile R y ∈ Icc 0 1 ∧ ‖transverseProfileD R y‖ ≤ (4*M/3)/R ∧
    (‖y‖ ≤ R → transverseProfile R y = 1 ∧ transverseProfileD R y = 0) ∧
    (2*R ≤ ‖y‖ → transverseProfile R y = 0 ∧ transverseProfileD R y = 0)

def W2SmallProductSupport : Prop := ∀ V : Set BirthSpace, IsOpen V → (0:BirthSpace) ∈ V →
  ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ productSupport a R ⊆ V

def W2GlobalBaselineBijective : Prop := ∀ s0 : ℝ, 0 < s0 → ∀ (y : BirthTrans) (b : ℝ),
  ∃! t : ℝ, t^3+s0*t+transverseQ y = b

def W2UniformDiagonalGap : Prop := ∀ F : ℂ → E4,
  (∀ z ∈ Metric.closedBall (0:ℂ) 1, ∃ U : Set ℂ,
    IsOpen U ∧ z ∈ U ∧ Set.InjOn F U) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall (0:ℂ) 1,
    ∀ w ∈ Metric.closedBall (0:ℂ) 1, F z = F w → dist z w < δ → z = w
```
