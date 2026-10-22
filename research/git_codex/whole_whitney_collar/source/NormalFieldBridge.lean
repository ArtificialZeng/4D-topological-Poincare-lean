import CornerTubeOverlap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.WholeWhitneyCollar
open ActualSmoothMorseNormalProducts

def normalDet (u v : E2) : ℝ := u 0*v 1-u 1*v 0

def normalQuarterTurn (u : E2) : E2 := WithLp.toLp 2 ![-u 1,u 0]

def normalBridgeMiddle (u v : E2) : E2 :=
  if 0≤normalDet u v then normalQuarterTurn u else -normalQuarterTurn u

def normalBezier (u v : E2) (t : ℝ) : E2 :=
  (1-t)^2 • u+(2*t*(1-t)) • normalBridgeMiddle u v+t^2 • v

theorem normal_quarter_turn_det_pos {u : E2} (hu : u≠0) :
    0<normalDet u (normalQuarterTurn u) := by
  have hcoord : u 0≠0 ∨ u 1≠0 := by
    by_contra hh
    push Not at hh
    apply hu
    ext i
    fin_cases i <;> simp [hh.1,hh.2]
  have he : normalDet u (normalQuarterTurn u)=(u 0)^2+(u 1)^2 := by
    simp [normalDet,normalQuarterTurn]
    ring
  rw [he]
  rcases hcoord with h0|h1
  · nlinarith [sq_pos_of_ne_zero h0,sq_nonneg (u 1)]
  · nlinarith [sq_pos_of_ne_zero h1,sq_nonneg (u 0)]

theorem normal_bezier_endpoints (u v : E2) : normalBezier u v 0=u ∧ normalBezier u v 1=v := by
  simp [normalBezier]

theorem normal_bezier_contDiff (u v : E2) : ContDiff ℝ ∞ (normalBezier u v) := by
  unfold normalBezier
  fun_prop

/-- An explicit quadratic bridge through a signed quarter-turn avoids the
origin for the whole interval. This is ordinary two-dimensional geometry;
no connectedness assertion about arbitrary complements is used. -/
theorem normal_bezier_nonzero {u v : E2} (hu : u≠0) (hv : v≠0)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : normalBezier u v t≠0 := by
  by_cases ht0 : t=0
  · simpa [ht0,(normal_bezier_endpoints u v).1] using hu
  by_cases ht1 : t=1
  · simpa [ht1,(normal_bezier_endpoints u v).2] using hv
  have htpos : 0<t := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact False.elim (ht0 h.symm)
    · exact h
  have htlt : t<1 := by
    rcases eq_or_lt_of_le ht.2 with h|h
    · exact False.elim (ht1 h)
    · exact h
  have hp : 0<2*t*(1-t) := by positivity
  have hD := normal_quarter_turn_det_pos hu
  have he : normalDet u (normalBezier u v t)=
      (2*t*(1-t))*normalDet u (normalBridgeMiddle u v)+t^2*normalDet u v := by
    simp [normalDet,normalBezier]
    ring
  intro hz
  have hzero : normalDet u (normalBezier u v t)=0 := by rw [hz]; simp [normalDet]
  rw [he] at hzero
  by_cases hsign : 0≤normalDet u v
  · have hw : normalBridgeMiddle u v=normalQuarterTurn u := ite_eq_left hsign
    rw [hw] at hzero
    have hpos := mul_pos hp hD
    have hnon := mul_nonneg (sq_nonneg t) hsign
    linarith
  · have hw : normalBridgeMiddle u v= -normalQuarterTurn u := ite_eq_right hsign
    rw [hw] at hzero
    have hneg : normalDet u (-normalQuarterTurn u)= -normalDet u (normalQuarterTurn u) := by
      simp [normalDet]; ring
    rw [hneg] at hzero
    have hpos := mul_pos hp hD
    have hnon := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (le_of_not_ge hsign)
    linarith

/-- A real smooth nonvanishing field with constant endpoint germs, produced
from only the TWO ACTUAL nonzero inward normal vectors. The constant tails
are needed when matching full corner ribbons, rather than just jets. -/
theorem exists_normal_bridge {u v : E2} (hu : u≠0) (hv : v≠0) :
    ∃ N : ℝ→E2, ContDiff ℝ ∞ N ∧ (∀ t,N t≠0) ∧
      (∀ t≤(1/3:ℝ),N t=u) ∧ (∀ t,(2/3:ℝ)≤t → N t=v) := by
  let θ : ℝ→ℝ := fun t=>Real.smoothTransition (3*t-1)
  let N : ℝ→E2 := normalBezier u v ∘ θ
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨N,(normal_bezier_contDiff u v).comp hθ,?_,?_,?_⟩
  · intro t
    exact normal_bezier_nonzero hu hv ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro t ht
    change normalBezier u v (Real.smoothTransition (3*t-1))=u
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact (normal_bezier_endpoints u v).1
  · intro t ht
    change normalBezier u v (Real.smoothTransition (3*t-1))=v
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    exact (normal_bezier_endpoints u v).2


/-- The SAME produced field has a global positive norm bound, so an actual
full tube admits a single positive ribbon width. -/
theorem exists_bounded_normal_bridge {u v : E2} (hu : u≠0) (hv : v≠0) :
    ∃ (N : ℝ→E2) (M : ℝ), ContDiff ℝ ∞ N ∧ (∀ t,N t≠0) ∧
      (∀ t≤(1/3:ℝ),N t=u) ∧ (∀ t,(2/3:ℝ)≤t → N t=v) ∧
      0<M ∧ ∀ t,‖N t‖≤M := by
  obtain ⟨N,hN,hn,hleft,hright⟩ := exists_normal_bridge hu hv
  have hK : IsCompact (N '' Icc (0:ℝ) 1) := isCompact_Icc.image hN.continuous
  obtain ⟨M,hM,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨N,M,hN,hn,hleft,hright,hM,?_⟩
  intro t
  apply hbound
  by_cases ht0 : t<0
  · exact ⟨0,by norm_num,(hleft 0 (by norm_num)).trans (hleft t (by linarith)).symm⟩
  by_cases ht1 : 1<t
  · exact ⟨1,by norm_num,(hright 1 (by norm_num)).trans (hright t (by linarith)).symm⟩
  exact ⟨t,⟨le_of_not_gt ht0,le_of_not_gt ht1⟩,rfl⟩

end Poincare4D.WholeWhitneyCollar
