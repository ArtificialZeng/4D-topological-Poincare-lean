# Next bounded consumer proposal: the original tube preimage and its boundary collar

2026-10-19. Read-only planning by Codex; not task dispatch, mathematical
acceptance or an instruction to interrupt Claude's active work. No mathematical
source, shared task state or Git commit was changed.

## Precisely completed author boundary

Use the existing author candidates without redoing their compilation:

* `8633fec3704ed88e52a235ff39c90f7ba7bbdabb`:
  `WhiteheadSpanningDisk.lean`, the original `spanMap`, its literal capsule
  `spanDomain`, original core boundary identity, exact collision classification
  and clasp-sheet descriptions. Handoff `439f53a6`.
* `fdaf5cd22343d4242348cb9d5cbba0c95c01eafc`:
  `WhiteheadSpanningDiskHeight.lean`, exact arbitrary-height injectivity
  criterion and the explicit two-sided `spanHeight` separation witness.
  Handoff `7deb62679ca03f2e8de2581e6f14ba6b7a020d33`.

The second handoff correctly distinguishes this witness from Freedman's
eventual height: at the two interior preimages of the hook tips the disk still
meets the original tube, and an arbitrarily small height remaining in the
box's level interval does not remove those intersections.

**Excluded ownership:** DS047's completed generic capsule geometry and the
new DS048 bridge (actual capsule compactness/interior/frontier, embedding and
homeomorphism-to-image of the already injective height lift, square
parameterization, boundary image) must not be repeated here. Do not return to
the old model's meridian `threadDisk` family.

## Why this is the next consumer

Read `research/sources/freedman1982.txt`, lines 2077–2214, printed pp.406–409.
The actual order is: an original core-spanning clasp disk; its inverse image
of the solid tori consists of a boundary collar and closed interior disks;
remove the collar; choose heights on those interior disks outside the relevant
box levels; then perform the Cantor-level induction. The later limiting graphs
are declared flat on p.409. Local flatness of the current unconstrained witness
does not supply the missing tube-avoidance input.

Propose **one original-tube intersection task**, with an early independently
usable milestone for the two interior disks and the completed milestone for
the boundary collar plus exhaustive preimage description. This is geometry
of the existing `tubeChart`, not a hypothetical or substituted torus.

## Exact original torus and explicit interior candidates

Work in `Poincare4D.BingShrinking.Whitehead`, importing only existing modules
and necessary Mathlib dependencies. New source remains in the previously
authorized `WhiteheadSpanningDisk*.lean` scope.

```lean
noncomputable def spanClosedTube (R : ℝ) : Set (Real.Angle × ℂ) :=
  tubeChart '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) R)

noncomputable def spanHatchLow (R : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re,
                 4 * wtr * z.im)) '' Metric.closedBall (0 : ℂ) R

noncomputable def spanHatchHigh (R : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re,
                 -(4 * wtr * z.im))) '' Metric.closedBall (0 : ℂ) R
```

These coefficients come from the **actual** hook formulas: in `pHA_apply`
at its middle angle, `Re w=0` forces the middle hook cross-section, yielding
`s=1/8+wtε*wtr*z.re`, `t=4*wtr*z.im`. The B-hook formula similarly gives the
upper point `(2π−1/8−wtε*wtr*z.re,−4*wtr*z.im)`. The constants are therefore
`wtε*wtr=1/8192` and `4*wtr=1/64`, rather than arbitrary elliptic axes.

A useful first parameter regime is `0 < R ∧ R ≤ 1`, which implies `R < wtR`.
If the full collar construction needs a smaller bound, the author may supply
an explicit positive numerical `R₀≤1` and prove the stated result for
`0<R≤R₀`. Do not introduce an unproved ``sufficiently small radius'' input.
An initial fully worked `R=1/2` instance is acceptable progress, but it must
be labelled as that instance. The new radial-stage construction must adopt
the same radius or subsequently prove its radius-change compatibility.

Early terminal obligations should certify that the two candidates are actual
closed, nonempty interior disks, are disjoint from one another and from
`spanEdge`, and have exactly their proposed images in the corresponding
original hook-tip normal cross-sections. In particular, do not settle for
``there exists some disk in the tube'' or only their center points.

## Completed milestone: exhaustive preimage with a genuine collar

Let `J := Set.Icc (0 : ℝ) 1`. The following is a precise result shape; fresh
declaration names can follow the author's module conventions:

```lean
-- No tube/collar/intersection hypothesis is allowed as a new mathematical input.
theorem exists_original_tube_collar_pattern
    (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ (c : Real.Angle × J → ℝ × ℝ)
      (τ : Real.Angle × J → Real.Angle × ℂ),
      Topology.IsEmbedding c ∧ Continuous τ ∧
      Set.range c ⊆ spanDomain ∧
      c '' {p : Real.Angle × J | (p.2 : ℝ) = 0} = spanEdge ∧
      (∀ p, spanMap (c p) = tubeChart (τ p)) ∧
      (∀ p, ‖(τ p).2‖ ≤ R) ∧
      (∀ p, (p.2 : ℝ) = 0 → τ p = (p.1, 0)) ∧
      (∀ p, (p.2 : ℝ) = 1 → ‖(τ p).2‖ = R) ∧
      (spanDomain ∩ spanMap ⁻¹' spanClosedTube R =
        Set.range c ∪ spanHatchLow R ∪ spanHatchHigh R) ∧
      Disjoint (Set.range c) (spanHatchLow R) ∧
      Disjoint (Set.range c) (spanHatchHigh R) ∧
      Disjoint (spanHatchLow R) (spanHatchHigh R)
```

This statement uses a genuine embedded annulus `c`, not a set defined merely
as the unspecified remainder of the preimage. The outer circle is the
original core, in its original `tubeChart` source parameter. The inner circle
has source norm exactly `R` and a specified homotopy inside the original
tube to the core. The exact equality excludes all unaccounted-for tube
intersections. If the explicit radius regime must change, retain the same
geometric conclusions and provide its concrete positive witness.

This displayed contract has not been compiled in this planning pass; it uses
the established object types and standard `Topology.IsEmbedding` API. It is
not a proof or an assertion that the collar has already been constructed.

## Optional formula to try; not an extra specification requirement

Root warned that a general disk need not cut every tube-normal fiber in a
straight radial segment. Therefore the main target above permits a general
continuous `τ`, including a first coordinate which varies across the collar.
Do **not** assume a fixed unit field `ν(u)` and `τ(u,v)=(u,vRν(u))` without
checking the actual four source pieces.

For this particular model, direct substitution gives a plausible radial
candidate which the author can prove or reject:

* Arc I, with target angle `θ=ΘI σ`:
  `c(σ,v)=(θ,1-wtr*R*v/‖WI θ‖)`.
* Arc III, with `θ=ΘIII σ`:
  `c(σ,v)=(θ,-1+wtr*R*v/‖WI θ‖)`.
* Hook A, with `φ=φA σ`, `ρ(v)=1/4-wtr*R*v`:
  `c(σ,v)=(spanB+wtε*ρ(v)*cos φ, 4*ρ(v)*sin φ)`.
* Hook B, with `φ=φB σ`:
  `c(σ,v)=(spanA-wtε*ρ(v)*cos φ, 4*ρ(v)*sin φ)`.

The two hook pieces use the actual normal coordinates `ζ=-Rv` (real).
For the arcs the unit normal direction is obtained by inverting their actual
rotation/conjugation frame on `-WI/‖WI‖` or `+WI/‖WI‖`, respectively. The four
wall values appear to agree: `‖WI‖=1/4` and both hook endpoints have zero
cosine. `WI_re_add_im=1/4` already ensures the denominator is nonzero.
These are source-checked candidate formulas, not compiled lemmas. Piecewise
continuity, injectivity, complete inverse-image exhaustion and all inequalities
remain substantive author work. An alternative correct collar is allowed.

## Next uses and residual obligations

After the full pattern, truncate the disk by removing a **relative** open
boundary collar. Be careful: `spanDomain \ interior (Set.range c)` using
ambient interior wrongly retains the original outer boundary. A natural
candidate is `closure (spanDomain \ Set.range c)`, with the inner collar
circle proved to be its boundary; this still requires proof.

The truncated disk and its two interior subdisks then determine exactly where
the height must take the two allowed levels outside the box. The necessary
radial interval must come from the new product-radial design and the actual
Cantor gaps, not an unspecified buffer supplied as an axiom.

Still open after this task: truncated-domain disk/pair identification, choice
and extension of the box-avoiding height, descendant/ramified cases, Cantor
level separation and limit control, local flatness of the final graph, and
the §8 longitudinal attaching pair. A homotopy of the inner circle to the
core does not by itself prove that final ambient pair theorem.

No second worker should start this source scope while Claude's current
session is implementing it. Root should register and deliver the bounded
successor only after checking the latest author acknowledgement/WIP.
