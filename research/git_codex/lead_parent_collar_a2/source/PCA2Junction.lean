import PCA2Formula

/-! Simultaneous junction/profile choices; the two original cutoff scales are kept explicit. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- The analytic conclusion supplied by A3 at its chosen cutoff scale. -/
def JunctionGood (negative j : Bool) (δ ρ : ℝ) (lam : ℝ → ℝ) (η : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧
  InjOn (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}) ∧
  (∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
    (fderiv ℝ (jPolarR2 negative j lam η) q).IsInvertible) ∧
  IsOpen (jPolarR2 negative j lam η '' (jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}))

/-- Scalar and analytic data before constructing any map into the block. -/
structure JunctionPreparation (negative : Bool) (δ ρ ε₀ : ℝ) where
  η₀ : ℝ
  η₀_pos : 0 < η₀
  η₀_small : η₀ ≤ 1 / 32
  η₀_review : η₀ < 9 / 1000
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ ε₀
  ε_lt : ε < δ
  ε_small : δ + ε ≤ 1 / 16
  κ : ℝ
  κ_pos : 0 < κ
  κ_ratio : κ / η₀ < 1 / 8
  cone_fits : ε + κ ≤ η₀
  L : ℝ
  L_pos : 0 < L
  L_le : L ≤ 1 / 4
  lam : ℝ → ℝ
  profile : IsProfile lam δ L κ
  profile_quarter : IsProfile lam δ (1 / 4) κ
  box : Bool → ℝ
  box_pos : ∀ j, 0 < box j
  box_small : ∀ j, box j ≤ 1 / 32
  common_half : ∀ j, η₀ ≤ box j / 2
  good : ∀ j, JunctionGood negative j δ ρ lam (box j)

/-- Both A3 instances admit one common, arbitrarily flat profile and all scalar A2 bounds.
The supplied analytic certificates still refer to `box j`, not to `η₀`. -/
theorem prepare_junctions (hJ : pcollA3JunctionTargetR2) (negative : Bool)
    (δ ρ ε₀ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ < 1 / 16)
    (hε₀ : 0 < ε₀) : Nonempty (JunctionPreparation negative δ ρ ε₀) := by
  obtain ⟨a, c, ha, ha32, hc, hca⟩ := hJ negative false ρ hρ
  obtain ⟨b, d, hb, hb32, hd, hdb⟩ := hJ negative true ρ hρ
  let η : ℝ := min (a / 2) (min (b / 2) (1 / 256))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hηa : η ≤ a / 2 := min_le_left _ _
  have hηb : η ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη256 : η ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  let t : ℝ := min c (min d (min (c * a / η) (d * b / η)))
  have ht : 0 < t := lt_min hc (lt_min hd (lt_min (by positivity) (by positivity)))
  have htc : t ≤ c := min_le_left _ _
  have htd : t ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have htca : t ≤ c * a / η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htdb : t ≤ d * b / η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε, κ, L, lam, hε, hεle, hεδ, hεsmall, hκ, hL, hL4, hLt, hκt, hratio, hfits, hp⟩ :=
    exists_small_data δ η t ε₀ hδ (hδρ.trans hρ) hη ht hε₀
  have hκca : κ ≤ c * a := hκt.trans ((le_div_iff₀ hη).mp htca)
  have hκdb : κ ≤ d * b := hκt.trans ((le_div_iff₀ hη).mp htdb)
  refine ⟨{
    η₀ := η, η₀_pos := hη, η₀_small := (by linarith),
    η₀_review := (by linarith),
    ε := ε, ε_pos := hε, ε_le := hεle, ε_lt := hεδ, ε_small := hεsmall,
    κ := κ, κ_pos := hκ, κ_ratio := hratio, cone_fits := hfits,
    L := L, L_pos := hL, L_le := hL4, lam := lam,
    profile := hp, profile_quarter := profile_mono hp hL4,
    box := fun j => if j then b else a,
    box_pos := ?_, box_small := ?_, common_half := ?_, good := ?_ }⟩
  · intro j; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption
  · intro j; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption
  · intro j; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption
  · intro j
    cases j with
    | false => exact hca δ lam L κ hδ hδρ hp (hLt.trans htc) hκca
    | true => exact hdb δ lam L κ hδ hδρ hp (hLt.trans htd) hκdb

/-- A shared half-box is contained in both the shared-scale box and the supplied box. -/
theorem half_box_subset {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : JunctionPreparation negative δ ρ ε₀) (j : Bool) :
    jBoxR2 j δ ρ (P.η₀ / 2) ⊆ jBoxR2 j δ ρ (P.box j) := by
  intro q hq
  rcases hq with ⟨hx, hy, hz, hreg⟩
  refine ⟨?_, ?_, hz, hreg⟩ <;> linarith [P.common_half j, P.box_pos j]

/-- The common pinned cone agrees with the supplied cone on the common half-box. -/
theorem shared_cone_eq {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : JunctionPreparation negative δ ρ ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ jBoxR2 j δ ρ (P.η₀ / 2)) :
    jPolarR2 negative j P.lam P.η₀ q = jPolarR2 negative j P.lam (P.box j) q := by
  apply jPolarR2_same_inner negative j P.lam P.η₀_pos (P.box_pos j) q hq.1.le
  exact hq.1.le.trans (by linarith [P.common_half j, P.box_pos j])

/-- Injectivity transfers to the common half-box, with the common cutoff parameter. -/
theorem shared_half_inj {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : JunctionPreparation negative δ ρ ε₀) (j : Bool) :
    InjOn (jPolarR2 negative j P.lam P.η₀)
      (jBoxR2 j δ ρ (P.η₀ / 2) ∩ {q | q.1.im ≤ 0}) := by
  intro q hq q' hq' heq
  apply (P.good j).2.1
    ⟨half_box_subset P j hq.1, hq.2⟩ ⟨half_box_subset P j hq'.1, hq'.2⟩
  rw [← shared_cone_eq P j q hq.1, ← shared_cone_eq P j q' hq'.1]
  exact heq

end PCA2
end Poincare4D.ParentCollarLead
