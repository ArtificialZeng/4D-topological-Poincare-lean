# LEAD-CX-H1-ARC report — 2026-11-16

Claude leads. Work was confined to this scope; no network, subagents, installs,
state-changing Git commands or environment edits were used. I2 was read-only.
The original four-dimensional theorem is not claimed.

## Proved result E

`ARC.Final.embeddedArcTarget_holds` proves the exact frozen definition
`ARC.embeddedArcTarget E` for every finite-dimensional real inner product space.
Completeness and nontriviality are supplied internally. See
`source/ARCStatements.lean` and `STATEMENT_FREEZE.sha256` for the frozen statement.
The dimension assumption is `2 ≤ Module.finrank ℝ E`.

The final form allows a positive constant initial speed c, and asks for
`deriv γ 1 = d • v` with d positive. The proof actually chooses d=1.
It retains global C∞ smoothness, injectivity and nonvanishing derivative on
[0,1], both endpoints, and the whole image in the requested open set.
The positive terminal tangent clause suffices for the strict transversality
sign after composition with a defining function. It supplies no automatic
relative exterior-avoidance assertion at frontier endpoints.

`straight_segment_instance` directly proves the frozen conclusion for the
explicit affine segment with u=v=q-p and b=c=d=1. The comment in the frozen
statement explains the false dimension-one variant (0 to 1, initial direction
-1). This is an argued rejection, not a separately formalised counterexample.

## Proof route and source modules

* ARCBump: identity plus a strict Lipschitz contraction is bijective; its inverse
  is continuous, and smooth when the perturbation is smooth. The derivative is
  a unit by the norm-small geometric-series theorem. The actual ball-supported
  local translation is `local_move`. Probe 005 first verified the generic step;
  probe 006 verified the complete ball-supported module before official 001.
* ARCMoves: supported smooth ambient homeomorphisms fixing a neighbourhood of
  p form the allowed moves. Local reachability is equivalent in both directions
  using the inverse of a move centred at the limit point.
* ARCReach: locally constant membership propagates on preconnected sets.
  Punctured balls are connected in dimension at least two, via the global
  punctured-space theorem and the actual normed-space-to-ball homeomorphism.
  This deals with the exceptional starting point, which cannot itself be the
  terminal point of an injective arc. `reach_joined` proves the orbit result.
* ARCStart: transports a short affine seed to the requested endpoint. A smooth
  homeomorphism with smooth inverse has injective differential; thus the curve
  remains immersed as well as embedded.
* ARCTurn: a scalar cutoff times a linear functional changes a terminal velocity
  w to a nearby v while fixing the endpoint. Its size is controlled by the
  finite Lipschitz constant of the compactly supported scalar function.
* ARCEnd: the derivative orbit is locally constant on E minus zero. Connectedness
  makes it all of E minus zero. Composing with this move prescribes the terminal
  velocity, while preserving a smaller initial germ.
* ARCFinal: removes the auxiliary CompleteSpace and Nontrivial instances from
  the public theorem interface.
* ARCSite: checks the previous worker's exact-core-to-site constructor as an
  explicit conditional theorem. It does not produce the core.

## Exact open boundary for T

`Poincare4D.H1.Handle.H1I2.exactArcCoreTarget U` is defined in
`source/ARCSite.lean`. It is exactly:

```lean
∀ (X : Set (W U)) (N : NeatFrontier U X) (A : ArcRequest X),
  ∃ f : Disk 1 → W U,
    ContMDiff 𝓘(ℝ, Disk 1) nativeModel ∞ f ∧
    InjOn f (coreDom A.placement 1) ∧
    (∀ x ∈ coreDom A.placement 1,
      Injective (mfderiv 𝓘(ℝ, Disk 1) nativeModel f x)) ∧
    CoreStratum A.placement f ∧
    f '' attachArc A.placement 1 = {A.source, A.target} ∧
    f '' (coreDom A.placement 1 \ attachArc A.placement 1) ⊆ Xᶜ ∧
    (∀ x ∈ attachArc A.placement 1,
      Transverse .attach (N.ρ ∘ f) x) ∧
    f '' coreDom A.placement 1 ⊆ A.support
```

`arcSiteLeaf_of_exactCore : exactArcCoreTarget U → ArcSiteLeaf U` is proved.
`exactArcCoreTarget U` and the frozen `ArcSiteLeaf U` remain OPEN.
No declaration `arcSiteLeaf_holds` is introduced.

The existing `request_endpoint_collars` and `collar_negative_exterior` supply
actual transverse exterior germs in both requested strata. What is missing is
transport and gluing: a global relative embedded curve in the stratum, staying
outside X away from its endpoints, assembled from those two germs and the given
continuous exterior path. An arbitrary open neighbourhood of a frontier point
contains points of X, so the Euclidean open-set theorem alone cannot establish
this relative conclusion. A path may also cross several charts; no single
chart containment is assumed or inferred.

## Small follow-up lemmas for a weaker prover

These are proposed isolated statements, not claimed proved results. Each is
intended as a roughly 40–70-line proof after the indicated prerequisite helpers
are available; this is a decomposition estimate, not evidence of completion.
Use the same Lean wrappers, statement probes and bounded modules. In the first,
second and sixth statements E is a finite-dimensional real inner product space.
All norms, derivatives and intervals are real. The code blocks state the exact
intended interfaces in their stated contexts.

### 1. Scalar coordinate for a regular endpoint (40–55 lines)

Context: `γ : ℝ → E`, `q w : E`, `ℓ : E →L[ℝ] ℝ`.

```lean
ContDiff ℝ ∞ γ → γ 1 = q → deriv γ 1 = w → ℓ w = 1 →
∃ (η : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
  ContDiffAt ℝ ∞ η 0 ∧ η 0 = 1 ∧ deriv η 0 = 1 ∧
  ∀ s ∈ Set.Ioo (-ε) ε, ℓ (γ (η s) - q) = s
```

Hint: apply the one-dimensional inverse function theorem to
`t ↦ ℓ (γ t - q)` at 1. Its derivative is one. Restrict to a small target
interval and use the smooth local inverse, including its derivative formula.

### 2. Supported endpoint graph straightening (55–70 lines)

Context: `γ : ℝ → E`, `q w : E`, `ℓ : E →L[ℝ] ℝ`, `η : ℝ → ℝ`, `r ε : ℝ`.

```lean
ContDiff ℝ ∞ γ → γ 1 = q → deriv γ 1 = w → ℓ w = 1 →
0 < r → 0 < ε → ContDiffAt ℝ ∞ η 0 → η 0 = 1 → deriv η 0 = 1 →
(∀ s ∈ Set.Ioo (-ε) ε, ℓ (γ (η s) - q) = s) →
∃ (φ : E ≃ₜ E) (b : ℝ), 0 < b ∧
  ContDiff ℝ ∞ (φ : E → E) ∧ ContDiff ℝ ∞ (φ.symm : E → E) ∧
  φ q = q ∧ (∀ z, z ∉ Metric.ball q r → φ z = z) ∧
  ∀ s ∈ Set.Ioo (-b) b, φ (γ (η s)) = q + s • w
```

Hint: the graph correction has zero value and zero differential at q. Cut it
off in a sufficiently small ball, bound its Lipschitz constant below one, and
use `perturbationHomeomorph` plus `perturbation_smooth`. Prove the cutoff
Lipschitz estimate separately if it exceeds this proof budget. This lemma is
stronger than the terminal tangent clause proved here and is still open.

### 3. Smooth gluing of matching germs (40–50 lines)

Context: `F` is a real normed vector space; `f g : ℝ → F`, `a : ℝ`.

```lean
ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → f =ᶠ[nhds a] g →
ContDiff ℝ ∞ ((Set.Iic a).piecewise f g)
```

Hint: at the seam the piecewise map equals f in a neighbourhood. Strictly
away from the seam it locally equals the appropriate branch. Apply
`contDiff_iff_contDiffAt`; do not glue only finitely many derivatives.

### 4. Injectivity of a separated glued arc (40–60 lines)

Context: `F` is any type; `f g : ℝ → F`, `a : ℝ`.

```lean
0 < a → a < 1 →
Set.InjOn f (Set.Icc 0 a) → Set.InjOn g (Set.Icc a 1) → f a = g a →
(f '' Set.Icc 0 a) ∩ (g '' Set.Icc a 1) = {f a} →
Set.InjOn ((Set.Iic a).piecewise f g) (Set.Icc 0 1)
```

Hint: split the two parameters at a. In the cross case the image-intersection
hypothesis forces both points to be the seam. Keep injectivity distinct from
smooth gluing so the geometric separation premise remains visible.

### 5. Extension of a chart-supported smooth change (55–70 lines with a topological extension helper)

Context: `M` has `TopologicalSpace`, `T2Space`, `ChartedSpace E M`, and
`IsManifold 𝓘(ℝ,E) ∞ M`; `e : OpenPartialHomeomorph M E`, `φ : E ≃ₜ E`,
`K : Set E`.

```lean
ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source →
ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target →
IsCompact K → K ⊆ e.target →
ContDiff ℝ ∞ (φ : E → E) → ContDiff ℝ ∞ (φ.symm : E → E) →
(∀ z, z ∉ K → φ z = z) →
∃ Φ : M ≃ₜ M,
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Φ ∧
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Φ.symm ∧
  (∀ x, x ∉ e.source → Φ x = x) ∧
  ∀ x ∈ e.source, Φ x = e.symm (φ (e x))
```

Hint: first show φ preserves e.target, since it is the identity off K. Extend
the conjugate by the identity. Compact support strictly inside the chart gives
identity neighbourhoods at every seam point; use local equality for smoothness.
Prove the topological extension separately if no existing helper fits. Run this
on the interior stratum and the actual side manifold separately.

### 6. Local connectivity of a regular exterior (50–70 lines with the submersion chart)

Context: `ρ : E → ℝ`, `p : E`, `O : Set E`, `c : ℝ`.

```lean
ContDiff ℝ ∞ ρ → IsOpen O → p ∈ O → ρ p = c → fderiv ℝ ρ p ≠ 0 →
∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧
  ∀ x ∈ V, ρ x < c → ∀ y ∈ V, ρ y < c →
    JoinedIn (O ∩ {z | ρ z < c}) x y
```

Hint: use a submersion chart for the nonzero real-valued differential. Choose
a small product box in O; its negative half is convex in the chart. This is the
local ingredient for comparing the continuous requested path with the actual
negative-time endpoint collars. The manuscript's neat-frontier regularity must
supply this on each actual stratum; do not assume it for arbitrary X.

## Receipts, audit and protocol record

All official attempts are recorded under build/, including source snapshots,
logs, hashes and resource peaks. All successful source modules have fewer than
300 lines. Every successful official source was first probed successfully.
The sole failed official attempt is ARCTurn-001, exit 1; ARCTurn-002 passes.

Procedural correction: ARCTurn-001 was accidentally launched in the same tool
orchestration as reading a failed probe result, without first inspecting it.
This violated the prescribed order and is counted as a strike. It was not used
as evidence. All later builds followed an inspected exit-zero probe. The first
broad read-only inventory also exceeded the requested output cap; later output
was bounded. Neither incident changed files outside the scope.

The final throwing ARCAudit checks the exact public Euclidean interface and
conditional site interface, rejects an unexpected unconditional site theorem,
and checks every owned declaration including private/generated declarations
for forbidden construction flags and nonstandard axioms in its full closure.
Final audit results and the complete exit table are in HANDOFF.md.
