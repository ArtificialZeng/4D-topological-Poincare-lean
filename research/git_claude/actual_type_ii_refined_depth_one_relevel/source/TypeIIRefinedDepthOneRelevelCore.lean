import TypeIIRefinedDepthOneRelevelGeometry
import TypeIIRelevelStep

/-!
# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: the actual scalar relevel in the SAME base tuple

`refinedRelevel_holds : originalRefinedDepthOneRelevelTarget`.

`relevelBase_holds` is invoked ONCE and its whole tuple is kept. The proof follows the accepted relevel-step pattern
with the actual refined family:
- **Exits.** `exists_exitLevels_near` gives exits at each old parent value (radius `ε₀`, forbidden set `∅`), coded
  by `Fintype.equivFin Refined`. Distinct parents keep distinct exits through the `8 ε₀` parent separation.
- **The perturbation.** `exists_relevel_finset` runs on the nonempty refined pieces, with the actual rooms and
  `θ₁ = parentHeight` there.
- **Scales.** `exists_sep` and `common_margin` at depth `e.length + 4`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedRelevel

open Set Metric Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The SAME base tuple with the refined depth-one labels and the actual scalar relevel** (frozen
`originalRefinedDepthOneRelevelTarget`). -/
theorem refinedRelevel_holds : originalRefinedDepthOneRelevelTarget := by
  classical
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5⟩ :=
    Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds T D w e ε hε
  obtain ⟨hKc, hKd, hUo, hKU, hUsub, hcov⟩ := refined_geometry T D w (gapCentre e)
  obtain ⟨hθc, hθb, hbex, hε₀, hsep, hgap0⟩ := hinv
  have : Finite (Refined T D w) := by unfold Refined; infer_instance
  have : Fintype (Refined T D w) := Fintype.ofFinite _
  -- exits near each old parent value
  choose y hyinj hy using fun p : Bool × Desc T D w 0 =>
    Poincare4D.BingShrinking.Whitehead.CantorExit.exists_exitLevels_near (hbex p).1.1 hε₀ (∅ : Finset ℝ)
  let b0 : Bool × Desc T D w 0 → ℝ := fun i => a (i.1, eqDesc0 T D w i.2)
  let parent : Refined T D w → Bool × Desc T D w 0 := fun q => (q.1.1.1, par T D w 0 q.1.1.2)
  let code : Refined T D w → ℕ := fun q => ((Fintype.equivFin (Refined T D w) q : Fin _) : ℕ)
  let b₂ : Refined T D w → ℝ := fun q => y (parent q) (code q)
  have hb₂near : ∀ q, |b₂ q - b0 (parent q)| < ε₀ := fun q => (hy _ _).2.1
  have hb₂ex : ∀ q, b₂ q ∈ cantorExitLevels := fun q => (hy _ _).1
  have hb₂inj : Function.Injective b₂ := by
    intro q q' heq
    by_cases hp : parent q = parent q'
    · have e1 : y (parent q) (code q) = y (parent q) (code q') := by
        have : b₂ q' = y (parent q) (code q') := by simp only [b₂, hp]
        rw [← this]; exact heq
      have hc := hyinj (parent q) e1
      exact (Fintype.equivFin (Refined T D w)).injective (Fin.ext hc)
    · exfalso
      have s := hsep _ _ hp
      have n1 := abs_lt.1 (hb₂near q)
      have n2 := abs_lt.1 (hb₂near q')
      have : b₂ q = b₂ q' := heq
      rcases abs_cases (b0 (parent q) - b0 (parent q')) with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at s <;> linarith
  -- the actual relevel on the nonempty refined pieces
  let s : Finset (Refined T D w) := Finset.univ.filter (fun q => (refinedK (gapCentre e) q).Nonempty)
  have hc : ∀ q ∈ s, ∀ x ∈ refinedU (gapCentre e) q, θ₁ x = b0 (parent q) :=
    fun q _ x hx => hθb (parent q) x (interior_subset (hUsub q hx))
  obtain ⟨r, hr, hrU, θ₂, hθ₂c, hθ₂K, hθ₂out, hθ₂M⟩ :=
    Poincare4D.BingShrinking.Whitehead.exists_relevel_finset (θ := θ₁) hθc s (K := refinedK (gapCentre e))
      (U := refinedU (gapCentre e)) (c := fun q => b0 (parent q)) (v := b₂)
      (fun q _ => hKc q) (fun q hq => (Finset.mem_filter.1 hq).2) (fun q _ => hUo q) (fun q _ => hKU q) hc
      (fun q _ q' _ hqq => hKd q q' hqq) hε₀.le (fun q _ => (hb₂near q).le)
  -- the new scale
  obtain ⟨σ, hσ, hσsep⟩ := Poincare4D.ActualTypeIIRelevelStep.exists_sep hb₂inj
  obtain ⟨ρ, hρ, hρgap⟩ := Poincare4D.ActualTypeIIFirstHeight.common_margin hb₂ex (e.length + 4)
  let ε₂ := min (ε₀ / 2) (min (σ / 8) (ρ / 4))
  have hε₂pos : 0 < ε₂ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε₂1 : ε₂ ≤ ε₀ / 2 := min_le_left _ _
  have hε₂2 : ε₂ ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂3 : ε₂ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀,
    ⟨hθc, hθb, hbex, hε₀, hsep, hgap0⟩, h4, h5, hKc, hKd, hUo, hKU, hUsub, hcov,
    θ₂, b₂, ε₂, r, hθ₂c, hb₂inj, hb₂ex, hb₂near, ?_, hε₂pos, hε₂1, hr, ?_, ?_, ?_, ?_, ?_, hθ₂M⟩
  · intro q x hx
    exact hθ₂K q (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx⟩⟩) x hx
  · intro q q' hqq
    have := hσsep q q' hqq
    linarith
  · intro q y' hy' v hv
    exact hρgap q y' (by linarith) v hv
  · intro q hq
    exact hrU q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
  · intro x hx
    exact hθ₂out x fun q hq => hx q (Finset.mem_filter.1 hq).2
  · intro x hx
    refine hθ₂out x fun q hq hxq => ?_
    exact hx (parent q) (hUsub q (hrU q hq hxq))

end Poincare4D.ActualTypeIIRefinedRelevel
