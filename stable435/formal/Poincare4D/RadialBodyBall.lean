import Poincare4D.StandardDottedComplement
import Poincare4D.CocoreBall

/-! The radial body of the independent dotted-slice complement is a genuine
closed three-ball. The proof uses its actual convex Euclidean cap, not a
homeomorphism field in a model structure. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardDottedComplement
open Set Metric Topology

abbrev E3 := CocoreBall.E3

def cap (ε : ℝ) : Set E3 := closedBall 0 1 ∩ {x | ε ≤ x 0}

theorem image_radialBody (ε : ℝ) :
    CocoreBall.linearCoordinates '' radialBody ε = cap ε := by
  have hm (p : ℝ × ℂ) : p ∈ radialBody ε ↔ CocoreBall.linearCoordinates p ∈ cap ε := by
    have hn := CocoreBall.norm_linearCoordinates_sq p
    have hp := norm_nonneg (CocoreBall.linearCoordinates p)
    change (ε ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1) ↔
      (CocoreBall.linearCoordinates p ∈ closedBall 0 1 ∧ ε ≤ p.1)
    rw [mem_closedBall_zero_iff]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨by nlinarith, h₁⟩
    · exact ⟨h₂, by nlinarith⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hm p).mp hp
  · intro hx
    refine ⟨CocoreBall.linearCoordinates.symm x, ?_, CocoreBall.linearCoordinates.apply_symm_apply x⟩
    apply (hm _).mpr
    simpa only [Homeomorph.apply_symm_apply] using hx

theorem convex_cap (ε : ℝ) : Convex ℝ (cap ε) := by
  refine (convex_closedBall (0 : E3) 1).inter ?_
  intro x hx y hy a b ha hb hab
  change ε ≤ a * x 0 + b * y 0
  calc
    ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
    _ ≤ a * x 0 + b * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)

theorem isClosed_cap (ε : ℝ) : IsClosed (cap ε) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))

theorem isCompact_cap (ε : ℝ) : IsCompact (cap ε) :=
  (isCompact_closedBall (0 : E3) 1).of_isClosed_subset (isClosed_cap ε) inter_subset_left

theorem interior_cap_nonempty {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (interior (cap ε)).Nonempty := by
  let a : ℝ := (ε + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have haε : ε < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  let x : E3 := CocoreBall.linearCoordinates (a, 0)
  have hnx : ‖x‖ = a := by
    have hn := CocoreBall.norm_linearCoordinates_sq (a, 0)
    change ‖x‖ ^ 2 = a ^ 2 + ‖(0 : ℂ)‖ ^ 2 at hn
    norm_num at hn
    nlinarith [norm_nonneg x]
  have hopen : IsOpen (ball (0 : E3) 1 ∩ {y : E3 | ε < y 0}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hsub : ball (0 : E3) 1 ∩ {y : E3 | ε < y 0} ⊆ cap ε := by
    intro y hy
    change y ∈ ball (0 : E3) 1 ∧ ε < y 0 at hy
    change y ∈ closedBall (0 : E3) 1 ∧ ε ≤ y 0
    exact ⟨ball_subset_closedBall hy.1, hy.2.le⟩
  refine ⟨x, interior_maximal hsub hopen ?_⟩
  exact ⟨mem_ball_zero_iff.mpr (hnx ▸ ha1), haε⟩

/-- A full ambient homeomorphism straightens the actual convex cap and its
entire frontier. -/
theorem exists_cap_straightening {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ H : E3 ≃ₜ E3, H '' interior (cap ε) = ball 0 1 ∧
      H '' cap ε = closedBall 0 1 ∧ H '' frontier (cap ε) = sphere 0 1 := by
  obtain ⟨H, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_cap ε) (interior_cap_nonempty hε hε1) (isCompact_cap ε).isBounded
  exact ⟨H, hi, (isClosed_cap ε).closure_eq ▸ hc, hf⟩

def capStraightening {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : E3 ≃ₜ E3 :=
  (exists_cap_straightening hε hε1).choose

theorem capStraightening_image {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    capStraightening hε hε1 '' cap ε = closedBall 0 1 :=
  (exists_cap_straightening hε hε1).choose_spec.2.1

/-- The complete independent radial body, with its subspace topology. -/
def radialBodyBall {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    radialBody ε ≃ₜ closedBall (0 : E3) 1 :=
  ((CocoreBall.linearCoordinates.image (radialBody ε)).trans
    (Homeomorph.setCongr (image_radialBody ε))).trans
    (((capStraightening hε hε1).image (cap ε)).trans
      (Homeomorph.setCongr (capStraightening_image hε hε1)))

@[simp] theorem radialBodyBall_value {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (p : radialBody ε) :
    (radialBodyBall hε hε1 p : E3) = capStraightening hε hε1 (CocoreBall.linearCoordinates p) := rfl

/-- Thus the whole independent four-dimensional complement is an actual
circle times a closed three-ball, rather than merely of that homotopy type. -/
def productBallCoordinates {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Space ε ≃ₜ Circle × closedBall (0 : E3) 1 :=
  (coordinates hε).trans ((Homeomorph.refl Circle).prodCongr (radialBodyBall hε hε1))

end Poincare4D.StandardDottedComplement
