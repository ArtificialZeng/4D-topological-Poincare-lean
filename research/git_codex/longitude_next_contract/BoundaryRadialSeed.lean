import WhiteheadLongitudeIntersection

/-! A nonzero radial coordinate on the ORIGINAL capsule boundary.  This is a
producer for the next global boundary winding contract, not a linking theorem. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.BoundaryRadialSeed

open Set Real

def center : ℝ × ℝ := (Real.pi, 0)

theorem center_mem_spanInner : center ∈ spanInner := by
  apply mem_spanInner.2
  rw [show center.2 = 0 from rfl, show center.1 = Real.pi from rfl, spanCap_zero]
  constructor
  · norm_num
  · constructor <;> simp only [spanA, spanB, spanD] <;> linarith [Real.pi_pos]

theorem center_not_mem_spanEdge : center ∉ spanEdge :=
  fun h => (mem_spanEdge.1 h).2 center_mem_spanInner

def radial (p : ℝ × ℝ) : ℂ := ((p.1 - Real.pi : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

theorem radial_ne_zero {p : ℝ × ℝ} (hp : p ∈ spanEdge) : radial p ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [radial] at hre him
  have he : p = center := by
    apply Prod.ext
    · change p.1 = Real.pi
      linarith
    · exact him
  exact center_not_mem_spanEdge (he ▸ hp)

theorem continuous_radial : Continuous radial := by
  unfold radial
  exact (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

#print axioms center_mem_spanInner
#print axioms center_not_mem_spanEdge
#print axioms radial_ne_zero
#print axioms continuous_radial

end Poincare4D.BingShrinking.Whitehead.BoundaryRadialSeed
