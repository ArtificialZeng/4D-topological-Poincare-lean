# CL-003-RELUNCLASP — Relative unclasping: the standard tube collapses to a point of a transverse disk, fixing the disk

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-CONTRACT** (submitted `14ed1681`), **CL-003-UNCLASP** (MERGED), **CL-003-MOVETOOLS** (MERGED), **CL-003-BOXSHRINK-2** (MERGED), **CL-003-TWISTS** (MERGED). D8 lane: the geometric content of Lemma 8.1 (Diagram 8.2) on the standard model.
- Dependencies: `CL-003-CONTRACT` (`FibreContraction`, `CircleContraction`, `ScaleJoint`), `CL-003-UNCLASP` (`Unclasp`: the loop, `unclaspTwist`, `unclaspShear`, `Good`, `whiteheadLoop_good`, `whiteheadTube`, `cutΘ`, `cutY`, `c₁`, `θ₀`, `R₁`), `CL-003-MOVETOOLS` (`exists_iterate_profile_le_half`, `iterate_profile_nonneg/antitone`), `CL-003-BOXSHRINK-2`, `CL-003-TWISTS`. Mathlib: `IsCompact.exists_isMinOn`, `IsCompact.exists_cthickening_subset_open`, `closedBall_subset_cthickening`, `exists_pow_lt_of_lt_one`, `Real.Angle.coe_two_pi`, `AddCircle.norm_coe_eq_abs_iff`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELUNCLASP/`, `coord/tasks/CL-003-RELUNCLASP.md` (+ `coord/handoffs/CL-003-RELUNCLASP-*.md`, outside the candidate diff).
- Source: Freedman 1982, Lemma 8.1 (p. 427): "the shrinking homeomorphisms described in Theorem 7.4 Addendum D … can be chosen to be the identity on `d` and near boundary `d`. But this is easily seen, as in Theorem 7.4, Addendum B, the shrinking homeomorphisms consist of an unclasping (away from `d`) followed by an ambient isotopy which may be taken to be the identity near `d` (see Diagram 8.2)"; Diagram 8.2 (p. 428): "The point `z` is an intersection of `d` and `S_n`. … ambient isotopy fixed near `d ∪ S_{n−1}` makes `S_n` small".

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `RelUnclasp.lean`)

```lean
def z₀ : Ambient := pt θ₀r (1 / 2) (-(1 / 4)) 0              -- the point of strand P at θ = θ₀
def dPlane : Set Ambient := {p | p.1 = θ₀ ∧ p.2.1 = 1 / 2}    -- the transverse plane through z₀
theorem z₀_mem_dPlane, z₀_mem_whiteheadLoop
theorem eq_z₀_of_mem_whiteheadLoop_of_mem_dPlane (hp : p ∈ whiteheadLoop) (hd : p ∈ dPlane) : p = z₀
theorem cutΘ_θ₀ : cutΘ θ₀ = 0
theorem unclaspTwist_apply_of_mem_dPlane (hp : p ∈ dPlane) : unclaspTwist p = p
theorem unclaspShear_apply_of_mem_dPlane (hp : p ∈ dPlane) : unclaspShear p = p
theorem twistShear_apply_of_notMem (hp : p ∉ solidTorus (7/8)) : unclaspShear (unclaspTwist p) = p
def movedLoop : Set Ambient := (fun p => unclaspShear (unclaspTwist p)) '' whiteheadLoop
theorem eq_z₀_of_mem_movedLoop_of_mem_dPlane (hq : q ∈ movedLoop) (hd : q ∈ dPlane) : q = z₀
def Rc : ℝ := 3 / 2
def uNorm (q : Real.Angle × ℝ) : ℝ := max (‖q.1 - θ₀‖ / R₁) (|q.2 - 1 / 2| / Rc)
theorem uNorm_le_of_good (hq : Good q) : uNorm (q.1, q.2.1) ≤ 126 / 127
theorem exists_delta (hη : 0 < η) : ∃ δ > 0, ∀ q ∈ movedLoop, uNorm (q.1, q.2.1) < δ → ‖q.2.2 - c₁‖ ≤ η
def bump (δ r : ℝ) : ℝ := rcut (δ / 2) δ r * cut (126 / 127) 1 r
def ℓ₁ (δ l : ℝ) (q : Real.Angle × ℝ) : ℝ := 1 - (1 - l) * bump δ (uNorm q)      -- 1 near the plane, l on the loop away from it
def ℓ₂ (l' : ℝ) (w : ℂ) : ℝ := 1 - (1 - l') * cut 1 (5 / 4) ‖w - c₁‖               -- l' near the fibre of z₀
def relH₁ (δ : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : Ambient ≃ₜ Ambient   -- fibreContraction c₁ (ℓ₁ δ l), R = 3/2
def relH₂ (hl' : 0 < l') (hl'1 : l' ≤ 1) : Ambient ≃ₜ Ambient        -- circleContraction θ₀ (1/2) (ℓ₂ l'), R₁, Rc
def relH₂Iter (hl') (hl'1) (m : ℕ) : Ambient ≃ₜ Ambient
theorem iterate_profile_le_pow (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (j) : (profile l)^[j] r ≤ l ^ j * r

/-- Lemma 8.1's shrinking move on the model -/
theorem exists_unclasp_rel {s : ℝ} (hs : 0 < s) :
    ∃ (g : Ambient ≃ₜ Ambient) (r₀ : ℝ), 0 < r₀ ∧ (∀ p ∈ dPlane, g p = p) ∧
      (∀ p, p ∉ solidTorus 2 → g p = p) ∧ (∀ r, 2 ≤ r → ∀ p ∈ solidTorus r, g p ∈ solidTorus r) ∧
      ∀ p ∈ whiteheadTube r₀, dist (g p) z₀ < s
```

## Faithfulness notes

- **The disk.** `dPlane = {θ = θ₀, y₁ = 1/2}` is a flat 2-plane (coordinates `(y₂, y₃)`) through the point `z₀` of strand `P`, transverse to the strand (which runs in the `θ` direction); `eq_z₀_of_mem_whiteheadLoop_of_mem_dPlane`: the loop meets the plane only at `z₀` (strand `Q` and hook 2 have `y₁ ≠ 1/2`; hook 1 and the connectors are at angles `≠ θ₀`, checked through the norm of the angle difference). This is Diagram 8.2's "point `z`, an intersection of `d` and `S_n`" for the standard tube.
- **The unclasping is away from `d`.** The lift (`fibreTwist` near `θ₂`) and the twist (`circleShear` on the fibre neighbourhood of hook 2) fix `dPlane` pointwise: their cutoffs vanish at `θ₀` (`‖θ₀ − θ₂‖ = 59π/64 ≥ π/32`) and at `y₁ = 1/2`. They also preserve `dPlane` as a set, so the moved loop still meets the plane only at `z₀`.
- **The isotopy fixed near `d`** is `relH₁` followed by `relH₂` iterated: `relH₁` contracts the fibre coordinate towards `c₁` (the fibre of `z₀`) by the factor `l` wherever the `(θ, y₁)`-box norm `uNorm` lies in `[δ, 126/127]` (all of the moved loop away from the plane), and is the identity for `uNorm ≤ δ/2` (near the plane) and `uNorm ≥ 1`; by compactness (`exists_delta`) the points of the moved loop with `uNorm < δ` already have fibre coordinate within `s/4` of `c₁`. Then `relH₂` contracts `(θ, y₁)` towards `(θ₀, 1/2)` with factor `1/2` on the fibre neighbourhood `‖w − c₁‖ ≤ 1` of the moved loop; since every point has `uNorm ≤ 126/127 < 1`, `m` iterations enter the half-box (`exists_iterate_profile_le_half`) and `j` more make `uNorm ≤ 2^{-j-1}`. The composite fixes `dPlane` pointwise (`ℓ₁ = 1` there; `relH₂` fixes the plane `{θ = θ₀, y₁ = 1/2}` by construction), is the identity outside `solidTorus 2` and preserves every `solidTorus r`, `r ≥ 2`. In dimension 4 the plane does not separate, which is why the loop (through `z₀`) can be collapsed onto `z₀` without moving the plane; the formulas encode this directly.
- **The tube**: by compactness the closed `r₀`-tube around the loop is carried into the open ball of radius `s` about `z₀`.
- **Why `solidTorus 2`.** The fibre contraction needs a ball of radius `3/2` around `c₁ = −1/4` (the moved loop's fibre coordinates lie within `3/4` of `c₁`, and the contraction must act on the inner half-ball), hence support in `solidTorus (‖c₁‖ + 3/2) = solidTorus (7/4) ⊂ solidTorus 2`; the stage torus of the relative theorems is therefore `solidTorus 2` (the absolute `StandardStages` used `solidTorus 1`; the unclasping itself is supported in `solidTorus (7/8)`).
- **Not claimed**: the tube is a solid torus; the fixed set is the whole plane rather than a disk with "identity near `∂d`" (the plane contains any disk around `z₀`; restricting `A` to a disk is weaker); nothing about the §6 design.

## Nonvacuity and consumers

- `z₀ ∈ whiteheadLoop ∩ dPlane`; for `s` large the identity-free statement is nontrivial since `g` must fix the whole plane. Consumer: `shrinksInside_rel_of_standardWhiteheadStages` (`RelStandardStages.lean`, next): stages of charted `solidTorus 2`'s with the fixed set `A` the charted plane and next-stage components charted tubes of radii `→ 0`.

## Completion criteria

`tools/lean_check.py --task CL-003-RELUNCLASP` over the import closure (`WhiteheadModel BoxShrink ScaleJoint FibreContraction CircleContraction MoveTools Unclasp RelUnclasp`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
