import H3XProbeReflectionPlane
import H3XProbeSelectedIdent

/-! A two-hit local geometric reference for the minimal B profile. The unit
spheres lie in transverse affine three-spaces in real four-space. This model
does not supply the anchored H2 layout or an attached six-stage tower. -/
noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.H3X

abbrev PairPoint := ℝ × ℝ × ℝ × ℝ

def roundDescending : Set PairPoint :=
  {p | p.2.2.2 = 0 ∧ p.1^2 + p.2.1^2 + p.2.2.1^2 = 1}

def roundAscending : Set PairPoint :=
  {p | p.2.2.1 = 0 ∧ (p.1-1)^2 + p.2.1^2 + p.2.2.2^2 = 1}

private def qheight : ℝ := Real.sqrt 3 / 2

private theorem qheight_pos : 0 < qheight := by
  unfold qheight
  positivity

private theorem qheight_sq : qheight^2 = 3/4 := by
  unfold qheight
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  nlinarith

def roundHit (s : Bool) : PairPoint :=
  (1/2, if s then qheight else -qheight, 0, 0)

theorem round_hits_mem (s : Bool) : roundHit s ∈ roundDescending ∩ roundAscending := by
  let y : ℝ := if s then qheight else -qheight
  have hy : y^2 = 3/4 := by cases s <;> simp [y, qheight_sq]
  change ((0 : ℝ) = 0 ∧ (1/2 : ℝ)^2 + y^2 + 0^2 = 1) ∧
    ((0 : ℝ) = 0 ∧ ((1/2 : ℝ)-1)^2 + y^2 + 0^2 = 1)
  exact ⟨⟨rfl, by rw [hy]; norm_num⟩, ⟨rfl, by rw [hy]; norm_num⟩⟩

theorem round_pair_exact_hits (p : PairPoint) :
    p ∈ roundDescending ∩ roundAscending ↔ ∃ s, p = roundHit s := by
  rcases p with ⟨x,y,z,w⟩
  constructor
  · rintro ⟨⟨hw, hd⟩, ⟨hz, ha⟩⟩
    dsimp at hw hd hz ha
    subst w
    subst z
    have hx : x = 1/2 := by nlinarith
    subst x
    have hy : y^2 = qheight^2 := by nlinarith [qheight_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · exact ⟨true, by simp [roundHit, h]⟩
    · exact ⟨false, by simp [roundHit, h]⟩
  · rintro ⟨s, hs⟩
    rw [hs]
    exact round_hits_mem s

theorem round_two_hits_distinct : roundHit true ≠ roundHit false := by
  intro he
  have hf := congrArg (fun p : PairPoint => p.2.1) he
  simp [roundHit] at hf
  linarith [qheight_pos]

/-- The real tangent spaces at each crossing have zero intersection. -/
theorem round_hits_transverse_tangents (s : Bool) (v : PairPoint)
    (hD4 : v.2.2.2 = 0) (hA3 : v.2.2.1 = 0)
    (hD : (roundHit s).1 * v.1 + (roundHit s).2.1 * v.2.1 = 0)
    (hA : ((roundHit s).1 - 1) * v.1 + (roundHit s).2.1 * v.2.1 = 0) :
    v = 0 := by
  rcases v with ⟨x,y,z,w⟩
  dsimp at hD4 hA3 hD hA
  subst w
  subst z
  have hx : x = 0 := by linarith
  subst x
  have hy : y = 0 := by
    have hh : (roundHit s).2.1 ≠ 0 := by
      cases s <;> simp [roundHit, ne_of_gt qheight_pos]
    exact (mul_eq_zero.mp (by simpa using hD)).resolve_left hh
  subst y
  rfl

/-- Oriented normal determinant of the two defining planar circle equations,
after removing the two fixed coordinate normals. -/
def roundNormalDet (s : Bool) : ℝ :=
  (roundHit s).1 * (roundHit s).2.1 -
    (roundHit s).2.1 * ((roundHit s).1 - 1)

theorem round_hits_opposite_orientation :
    0 < roundNormalDet true ∧ roundNormalDet false < 0 := by
  constructor <;> simp [roundNormalDet, roundHit] <;> linarith [qheight_pos]

/-- One model B slot has exactly two distinct physical endpoints. -/
theorem round_hit_coverage : Nonempty ((Fin 1 × Bool) ≃ ↥(roundDescending ∩ roundAscending)) := by
  classical
  let f : Fin 1 × Bool → ↥(roundDescending ∩ roundAscending) :=
    fun x => ⟨roundHit x.2, round_hits_mem x.2⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨a,s⟩ ⟨b,t⟩ he
    have hf := congrArg Subtype.val he
    change roundHit s = roundHit t at hf
    have hs : s = t := by
      cases s <;> cases t
      · rfl
      · exact (round_two_hits_distinct hf.symm).elim
      · exact (round_two_hits_distinct hf).elim
      · rfl
    exact Prod.ext (Subsingleton.elim _ _) hs
  · intro p
    obtain ⟨s, hs⟩ := (round_pair_exact_hits p.val).mp p.property
    exact ⟨(0,s), Subtype.ext hs.symm⟩

#print axioms round_pair_exact_hits
#print axioms round_hits_transverse_tangents
#print axioms round_hits_opposite_orientation
#print axioms round_hit_coverage
end Poincare4D.H3X
