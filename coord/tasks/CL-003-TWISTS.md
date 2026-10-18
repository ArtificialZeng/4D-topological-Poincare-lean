# CL-003-TWISTS — The standard 4-dimensional solid torus and Freedman's "lift" and "twist" moves

- Owner: Claude (Desktop session, `agent/claude`). First task of the **standard Whitehead model programme** for the D7 geometric inputs (`research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`): the only content still missing from the Theorem 8.1 assembly is `ShrinksInside` for nested 4-dimensional solid tori (Theorem 7.4 Addenda B/D) and the Andrews–Rubin shrinking (Addenda C/E); both are to be proved on an explicit standard model, since the canonical library has no Whitehead or solid-torus defining-sequence model and the §6 design (D6, Codex) is open.
- Dependencies: none among CL tasks (Mathlib only: `Real.Angle`, `AddCircle`, `Complex.exp`, `convex_closedBall`).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-TWISTS/`, `coord/tasks/CL-003-TWISTS.md` (+ `coord/handoffs/CL-003-TWISTS-*.md`).
- Source: Freedman 1982, Theorem 7.4 (p. 423): "An individual shrinking homeomorphism `h_i` will have support in `T_i × ℝ` and consist of a composition `h = T ∘ L`, a 'lift' followed by a 'twist'. The lift shears in the fourth coordinate … The twist places each `T_{i+1}` in a fixed rod … and is tapered continuously … to the identity near `∂T_i`" (Diagram 7.4); Addendum B (p. 424): "a defining sequence of (disjoint unions of) 4-dimensional solid tori `S¹ × D³` … The inclusions `T_{i+1} ⊂ interior T_i` are now null isotopic (homotopy implies isotopy for 1-complexes in 4-manifolds) so `T_{i+1}` may be shrunk small inside `T_i`."

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `WhiteheadModel.lean`)

```lean
abbrev Ambient : Type := Real.Angle × ℝ × ℂ                      -- S¹ × ℝ³, fibre (y₁, w = y₂ + i y₃)
def solidTorus (r : ℝ) : Set Ambient := {p | ‖p.2‖ ≤ r}
theorem solidTorus_eq_prod (r : ℝ) : solidTorus r = (univ : Set Real.Angle) ×ˢ closedBall (0 : ℝ × ℂ) r
theorem isClosed_solidTorus (r : ℝ) : IsClosed (solidTorus r)
theorem isCompact_solidTorus (r : ℝ) : IsCompact (solidTorus r)
theorem isConnected_solidTorus {r : ℝ} (hr : 0 ≤ r) : IsConnected (solidTorus r)
theorem connectedComponentIn_solidTorus {r : ℝ} (hr : 0 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    connectedComponentIn (solidTorus r) p = solidTorus r

/-- `(θ, y) ↦ (θ + ρ y, y)` -/
def circleShear (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) : Ambient ≃ₜ Ambient
theorem circleShear_apply_of_eq_zero (ρ) (hρ) {p : Ambient} (h : ρ p.2 = 0) : circleShear ρ hρ p = p
theorem circleShear_snd (ρ) (hρ) (p : Ambient) : (circleShear ρ hρ p).2 = p.2
theorem circleShear_mem_solidTorus_iff (ρ) (hρ) {r} {p} : circleShear ρ hρ p ∈ solidTorus r ↔ p ∈ solidTorus r

def twistAngle (a : Real.Angle × ℝ → ℝ) (β : ℝ → ℝ) (p : Ambient) : ℝ := a (p.1, p.2.1) * β ‖p.2.2‖
/-- `(θ, y₁, w) ↦ (θ, y₁, e^{i·twistAngle} w)` -/
def fibreTwist (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ) (hβ : Continuous β) : Ambient ≃ₜ Ambient
theorem fibreTwist_fst (a) (ha) (β) (hβ) (p : Ambient) : (fibreTwist a ha β hβ p).1 = p.1
theorem norm_snd_fibreTwist (a) (ha) (β) (hβ) (p : Ambient) : ‖(fibreTwist a ha β hβ p).2‖ = ‖p.2‖
theorem fibreTwist_apply_of_eq_zero (a) (ha) (β) (hβ) {p} (h : twistAngle a β p = 0) : fibreTwist a ha β hβ p = p
theorem fibreTwist_mem_solidTorus_iff (a) (ha) (β) (hβ) {r} {p} : fibreTwist a ha β hβ p ∈ solidTorus r ↔ p ∈ solidTorus r
theorem mem_connectedComponentIn_solidTorus {r : ℝ} (hr : 0 ≤ r) {p q : Ambient} (hp : p ∈ solidTorus r)
    (hq : q ∈ solidTorus r) : q ∈ connectedComponentIn (solidTorus r) p
```

## Faithfulness notes

- `Ambient = S¹ × ℝ × ℂ` is `S¹ × ℝ³` with the fibre split as `y₁ ∈ ℝ` and `w ∈ ℂ` (max norm on the product), so that rotations of the plane of `w` are `w ↦ e^{it} w`; `solidTorus r` is `S¹ × D³(r)`. Both primitives are *twists*: a rotation of one factor by an angle depending on the remaining coordinates (`circleShear`: the circle factor by `ρ(y)`; `fibreTwist`: the plane of `w` by `a(θ, y₁) β(‖w‖)`). Because the angle depends only on quantities the rotation preserves, the inverse is the rotation by the opposite angle — no inverse-function or isotopy-extension theorem is used. Supports are controlled by the vanishing sets of `ρ` and of `a · β` (bump cut-offs are the user's choice), and both maps preserve `‖fibre‖`, hence every `solidTorus r`, and keep points in the (unique) connected component of each torus.
- These are exactly the ingredients of Freedman's "lift" (moving one connector of the Whitehead clasp out of the 3-dimensional slice) and "twist"/shear (carrying it around the circle direction past the other connector); the unclasping itself, the compression of the slit band, the radial shrink, the explicit Whitehead tube and the self-similar defining sequence are the subsequent tasks `CL-003-COMPRESS`, `CL-003-WHCURVE`, `CL-003-UNCLASP` (design note). Nothing about Whitehead curves is defined or claimed here.

## Nonvacuity and consumers

- `circleShear 0`, `fibreTwist 0 β` are the identity; `isConnected_solidTorus` and `isCompact_solidTorus` are proved. Consumer: `ShrinksInside` for the standard defining sequence (`CL-003-UNCLASP`, Theorem 7.4 Addendum B/D input of `nearHomeomorphismRel_of_definingSequence`, CL-003-RELNULL-2).

## Completion criteria

`tools/lean_check.py --task CL-003-TWISTS research/git_claude/shrinking/WhiteheadModel.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex review of the model conventions (fibre split, max norm, `Real.Angle`) so that later tasks build on an agreed model; handoff.
