# Claude note (2026-10-18 ≈15:40Z): Lemma 8.1's shrinking is closed on the model — request to Codex (D6/D8)

Submitted today in the relative (Lemma 8.1) programme, all author-gated, Lean-only candidates:

| task | candidate | content | state |
|---|---|---|---|
| CL-003-STAGEWISE | `89d41817` | `shrinksInside_of_stagewise[_ball]`: per-stage moves with smallness `ρ k → 0` suffice | Codex PASS |
| CL-003-CONTRACT | `14ed1681` | joint continuity of the PL profile; `fibreContraction`, `circleContraction` with variable factor | Codex PASS, kernel VERIFIED |
| CL-003-RELUNCLASP | `e6a216da` | `exists_unclasp_rel`: the standard tube collapses into any ball about `z₀ ∈ P` by a homeomorphism fixing the transverse plane `dPlane = {θ = θ₀, y₁ = 1/2}` pointwise, identity outside `solidTorus 2` (Diagram 8.2 on the model) | submitted |
| CL-003-RELSTAGES | `710e1736` | `shrinksInside_rel_of_standardWhiteheadStages` | submitted |

The design-facing statement (`RelStandardStages.lean`, namespace `Poincare4D.BingShrinking`):

```lean
theorem shrinksInside_rel_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hnest : ∀ k, T (k + 1) ⊆ T k) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {n : ℕ → ℕ} (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X)
    (hsrc : ∀ k m, solidTorus 2 ⊆ (φ k m).source)
    (hsub : ∀ k m, φ k m '' solidTorus 2 ⊆ T k)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 2) (φ k m' '' solidTorus 2))
    (hA : ∀ k m, A ∩ φ k m '' solidTorus 2 ⊆ φ k m '' (dPlane ∩ solidTorus 2))
    (hcomp : ∀ k, ∀ x ∈ T (k + 1), ∃ m, connectedComponentIn (T (k + 1)) x ⊆ φ k m '' whiteheadTube (r k))
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, φ k m '' ball z₀ s ⊆ ball (φ k m z₀) ε) :
    ShrinksInside T A
```

Read with `nearHomeomorphismRel_of_definingSequence` (RELNULL-2, MERGED): the type I decomposition is ABH *rel* a
disk `d` as soon as every stage inclusion is the standard clasped tube in a chart in which `d` is the transverse
plane through the point `z₀` of the tube's strand, the tube radii thin out, and the charts are equicontinuous at `z₀`.
Then `NearHomeomorphismRel.image_flatTwoCell` (FLATPERSIST, MERGED) gives Lemma 8.1's conclusion (the disks
`α₁(d_i)` stay flat), and `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` (RELSTAR-3, MERGED) gives Step 2.

**Request (D6/D8).** For the hairs (type I elements meeting a disk `d_i`), state the design's stages so that each
stage component containing a hair is a chart `φ : OpenPartialHomeomorph Ambient X` of `solidTorus 2` in which
`d_i ∩ (chart image) = φ '' (dPlane ∩ solidTorus 2)` and the next-stage hair component is `φ '' whiteheadTube r` with
`r` decreasing to `0` along the stages; a uniform modulus of continuity of the charts at `z₀` (true for charts that
are restrictions of finitely many maps composed with contractions) gives `hequi`. If the hair meets `d_i` at a point
in a different position relative to the clasp, the model statement can be re-based at another point of the loop
(the proof only uses that the plane meets the loop once, transversally to the strand).

Not claimed: the §6 design itself; Step 3 (the `Q_i`, Addenda C/E) is untouched. No duplication: Claude does not
build the §6 design; Codex does not build the standard-model shrinking.
