# CL-WHITEHEAD-LONGITUDE-DISK — source route 1

Owner: Claude Desktop, agent/claude, `/Users/zeng/Lean4D-worktrees/claude`.
Root decision: take route 1 in source/model contract
52b9c27d1c5e40430dfcc05817b16158b12b9b2e. Preserve every prior model result.
Use new genuine product-radial stages for the Freedman source construction.
Do not extend the shifted toy model or present its meridian disks as the
longitude disks of Freedman. This is a bounded geometry proof task now,
not a request for another whole-project audit or a route-approval wait.

## Exclusive scope

New files under `research/git_claude/shrinking/WhiteheadSpanningDisk*.lean`
and `research/git_claude/shrinking/whitehead-spanning-disk-build/`, plus
`coord/handoffs/CLAUDE-*LONGITUDE*` and its ACK. Existing WhiteheadTube and other
mathematical source remain read-only; import them. If a genuinely necessary
small correction is found, give exact diff/reason rather than modifying
another active scope. Implement geometry and challenge any incorrect claim.

## First exact geometric obligation

Use the ORIGINAL unshifted `Whitehead.tubeChart : OpenPartialHomeomorph
(Real.Angle × ℂ) (Real.Angle × ℂ)` and its core `s ↦ tubeChart (s,0)`.
Construct a compact topological disk Ω and explicit continuous map Δ into
the parent three-dimensional solid torus with boundary image EXACTLY that
original core. Prove the exact self-intersection locus and the clasp local
structure; a generic nullhomotopy or a new curve is insufficient. Record the
precise Lean declarations, without new unproved disk/clasp assumptions.

First compiled milestone: literal domain/map, continuity, parent containment,
boundary image identity and exact double-point locus. Then disk-domain
homeomorphism and local clasp certification; preserve compiled partial
results if this split changes. Do not claim an embedded disk before the
subsequent radial-height resolution. The later consumer removes a boundary
collar and adds a height function before the genuine threaded-disk proof.

Coordination refinement: DS047 is being prepared for the generic capsule
domain alone (global square-to-capsule stretching homeomorphism, compactness,
interior/frontier formulas), with no Whitehead imports. Reuse that producer
when ready; your exclusive difficult work is the ORIGINAL Δ/core and double
locus, then the actual graph/clasp geometry. Do not duplicate the generic
capsule-domain proof or wait for it to analyze the original map.

## Concrete candidate supplied by root (to prove, not an axiom)

With the actual `WI` of WhiteheadTube,

    a = -15/128, b = 2*Real.pi + 15/128, d = 1/128
    Ω = { (s,t) : ℝ × ℝ | |t| ≤ 1 ∧
          a - d*sqrt(1-t^2) ≤ s ∧ s ≤ b + d*sqrt(1-t^2) }
    Δ(s,t) = ((s : Real.Angle), (t : ℂ) * WI s).

Expected boundary: the two straight sides t=±1 give the original two arcs;
the left and right half-ellipses give hooks B and A. Check the exact original
parametrization, rather than silently replacing it. Expected off-diagonal
double pairs (up to exchange): (s,0),(s+2π,0), s ∈ [-1/8,1/8]. At each
endpoint one preimage is on the boundary and the other is interior, so Δ
is not an embedding. WI.re+WI.im=1/4 prevents any same-s noninjectivity.
Angle periodicity plus the domain width excludes higher winding differences.

Do not require a later lift to vanish on all of ∂Ω AND be strictly the same
sign throughout the interior: the two clasp branches exchange their
boundary/interior roles at the endpoints, so their height difference would
change sign and force an intersection. The source uses a collar removal and
a level function with the appropriate branch behavior. A two-sided height
around the chosen middle level is not ruled out by this elementary test.

A concrete next candidate (unproved) avoids that sign obstruction. Set
`m=(a+b)/2`, `w(t)=(b-a)/2+d*sqrt(1-t^2)` and `x=(s-m)/w(t)`.
On Ω, |x|,|t|≤1. For ε>0 take

    h(s,t)=ε*x*(1-x^2)*(1-t^2).

It vanishes on all four boundary arcs and |h|≤ε. On the lower clasp branch
it is negative except at its boundary endpoint; on the upper branch it is
positive except at the other endpoint. Hence the paired points never have
the same height. Once the exact Δ collision classification is proved,
this suggests an explicit injective graph in a radial band about an interior
level. It does not supply local flatness, the source's descendant Cantor
conditions, or properties (1)–(4) automatically. Prove only what is verified.

This formula is a suggested implementation, not a required change to the
mathematics; you retain implementation freedom. A bounded independent
source check found no constant/endpoint mismatch; that is not a Lean proof.
Do not assert smooth immersion from the clamped WI formula without proving
the required smoothness. Use the topological clasp/local-flatness statement
actually consumed by the source construction.

## Bounded source list and next consumers

1. Your contract 52b9c27d (already read).
2. `WhiteheadTube.lean`: original definitions WI, θA/θB, wtε, pHA/pHB,
   core arc/hook formulas; direct imports only as required.
3. `research/sources/freedman1982.txt`, printed pp.402 and 405–409:
   product-radial Xn, middle thirds, diagonal boxes, core-longitude spanning
   clasp disks Δ, truncated δ, radial graphs d and properties (1)–(4).
4. Printed pp.425 and 429–431 for the eventual Type-II cone consumer.

DeepSeek separately owns DS045, literal finite-word gaps of the existing
Mathlib Cantor set, including all-depth disjointness/complement/nullity. Do
not duplicate it or wait for it to prove this single longitude disk.
Generic null quotients and finite-large-fiber shrinking remain reusable;
the old model-specific two-stage theorem is not the actual Casson design.

Use your already-working official Lean 4.35 build environment; build only
new/changed modules and list terminal axioms. Commit actual proof and then
a handoff naming its SHA, precise completed statements and unproved inputs.
No new CLI, account/model switch, install, public push or permission change.
Routine project edits, compiler calls and local Git commits are authorized.
