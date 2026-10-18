# CL-003-LEVELCRIT — Theorem 7.4 (Andrews–Rubin): the level-wise chart criterion

- Owner: Claude (Desktop session, `agent/claude`). First task of the Step 3 programme (D7: Theorem 7.4 and its
  Addenda; consumer §8 Step 3, the star-like neighbourhoods of the `Q_i`). Children of **CL-003** (Theorem 7.1,
  `nearHomeomorphism_of_shrinkable`), **CL-003-STDSTAGES** (`OpenPartialHomeomorph.exists_transport'`),
  **CL-003-BOXCHART** (`exists_homeomorph_of_pairwise_disjoint_supports`), **CL-003-TWISTS** (model
  `Ambient`, `solidTorus`, `isCompact_solidTorus`), all MERGED.
- Dependencies: as above; Mathlib `IsCompact.uniformContinuousOn_of_continuous`, `Metric.uniformContinuousOn_iff`,
  `Metric.tendsto_atTop`, `Prod.dist_eq`, `Prod.norm_def`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-LEVELCRIT/`, `coord/tasks/CL-003-LEVELCRIT.md`
  (+ `coord/handoffs/CL-003-LEVELCRIT-*.md`, outside the candidate diff).
- Source: Freedman 1982 Theorem 7.4 (p. 422: "`(D² × S¹ / Wh) × ℝ` is homeomorphic to `D² × S¹ × ℝ`. In particular
  the quotient `π` is ABH"), its proof sketch (p. 423, Diagram 7.4: "a lift followed by a twist … tapered
  continuously (but not uniformly continuously) to the identity near `∂T_i`"), Addendum A (p. 423, generalized
  Whitehead decompositions: "the proof is unaltered"), the §8 Step 3 consumer (pp. 429–430: Addenda C and E give
  `α₁(S¹ × D² × I − ∂α₁d)` "an open product structure, homeomorphic to `(S¹ × D² / Wh) × [0, ∞)`").

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `LevelStages.lean`)

```lean
def Whitehead.levelProj (p : Ambient) : Real.Angle × ℂ := (p.1, p.2.2)
def Whitehead.levelSet (S : Set (Real.Angle × ℂ)) (t : ℝ) : Set Ambient := {p | levelProj p ∈ S ∧ p.2.1 = t}

structure Whitehead.LevelMoveData where
  tube : ℝ → Set (Real.Angle × ℂ)
  tube_mono : ∀ {r r' : ℝ}, r ≤ r' → tube r ⊆ tube r'
  tube_norm : ∀ {r : ℝ}, r ≤ 1 / 2 → ∀ q ∈ tube r, ‖q.2‖ ≤ 1
  move : ∀ s : ℝ, 0 < s → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ∃ h : Ambient ≃ₜ Ambient,
    (∀ p, p ∉ solidTorus 1 → h p = p) ∧ (∀ p ∈ solidTorus 1, h p ∈ solidTorus 1) ∧
    (∀ p, |(h p).2.1 - p.2.1| ≤ s) ∧
    ∀ t : ℝ, |t| ≤ 1 / 2 → ∀ p ∈ levelSet (tube r₀) t, ∀ p' ∈ levelSet (tube r₀) t,
      dist (levelProj (h p)) (levelProj (h p')) < ρ

theorem Whitehead.LevelMoveData.levelSet_subset_solidTorus (D : LevelMoveData) {r t : ℝ} (hr : r ≤ 1 / 2)
    (ht : |t| ≤ 1 / 2) : levelSet (D.tube r) t ⊆ solidTorus 1

def Whitehead.LevelMoveData.empty : LevelMoveData      -- consistency check: empty tube, identity move

theorem exists_pos_forall_le_fin {n : ℕ} (δ : Fin n → ℝ) (hδ : ∀ m, 0 < δ m) : ∃ d : ℝ, 0 < d ∧ ∀ m, d ≤ δ m

theorem nearHomeomorphism_of_levelWhiteheadStages {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (D : LevelMoveData) {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 1 ⊆ (φ k m).source)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 1) (φ k m' '' solidTorus 1))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hcomp : ∀ k y, (f ⁻¹' {y}).Nontrivial →
      ∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ f ⁻¹' {y} ⊆ φ k m '' levelSet (D.tube (r k)) t)
    (hvert : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      p.1 = q.1 → p.2.2 = q.2.2 → |p.2.1 - q.2.1| ≤ s → dist (φ k m p) (φ k m q) < ε)
    (hslab : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ p ∈ solidTorus 1,
      ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s → dist (f (φ k m p)) (f (φ k m q)) < ε) :
    NearHomeomorphism f
```

## Faithfulness notes

- The decomposition of Theorem 7.4 has the level sets `Δ × {t}` as nondegenerate elements. They are not the
  components of the intersection of a defining sequence (those are `Δ × ℝ`), so `DefiningSequence`'s criterion does
  not apply; the proof goes back to Theorem 7.1 (`Shrinkable f`): at a deep stage the transported model move makes
  every fibre `ε`-small and moves `f` by less than `ε`.
- The model move is abstracted (`LevelMoveData`): a level-tolerance `s` first fixes the tube radius `r₀`, then any
  3-dimensional smallness `ρ` is achieved (iterated level-preserving shrink). This is the shape of Freedman's "lift
  followed by a twist" (the lift moves levels by `≤ s`, the twist and the shrink act within `solidTorus 1`); the
  geometric realization on the standard level-clasped loop is the next task (CL-003-LEVELMODEL / LEVELUNCLASP), not
  claimed here. `LevelMoveData.empty` shows only that the interface is consistent.
- The two metric hypotheses are where the usc smallness of `DefiningSequence` (automatic from compactness there) must
  be supplied by the stage structure: `hvert` (stages preserve the level coordinate, so charted vertical segments are
  uniformly small — true for `φ_k = φ_0 ∘ (ι_k × id)`), `hslab` (a thin slab of a deep stage torus is `f`-small
  because every element inside the torus runs along its core; this is the "all `T_i` lie within `ε_i` of `Wh`"
  control of the Andrews–Rubin argument). Neither is derivable from nesting alone (a defining sequence of small balls
  inside the tori would satisfy the nesting but not `hslab`), hence both are explicit.
- Not proved: Theorem 7.4 itself on a concrete Whitehead continuum (needs the level model plus a self-similar chart
  sequence), Addenda B–E (relative/pair forms: next), the §6 design's data (D6).

## Nonvacuity and consumers

- `LevelMoveData.empty` inhabits the interface; with it or with `n k = 0` the theorem specializes to "a bijective
  continuous map of compact metric spaces is a near-homeomorphism" (no nontrivial fibres). Consumer: the Theorem 7.4
  chain of §8 Step 3 (Addenda C/E → product structure on `α₁(S¹ × D² × I − ∂α₁d)` → star-like `Q_i` →
  `theorem81_assembly`'s hypothesis `hstar₃`).

## Completion criteria

`tools/lean_check.py --task CL-003-LEVELCRIT` over the import closure; all owned declarations on
`propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
