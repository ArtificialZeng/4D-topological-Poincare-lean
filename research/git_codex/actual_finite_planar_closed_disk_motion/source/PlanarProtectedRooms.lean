import ActualFiniteSourceFootTarget
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Topology

/-- A genuine corridor for finitely many protected centers inside the actual disk.
No PL disk or successful path is input. Whole feet are shrunk before these motions. -/
theorem finite_point_room_preconnected (R : ℝ) (hR : 0<R)
    (K : Set ℂ) (hK : K.Finite) :
    IsPreconnected (ball (0:ℂ) R \ K) := by
  let e := OpenPartialHomeomorph.univBall (0:ℂ) R
  have heSource : e.source=univ := OpenPartialHomeomorph.univBall_source _ _
  have heTarget : e.target=ball (0:ℂ) R := OpenPartialHomeomorph.univBall_target _ hR
  have heInj : Injective e := by
    intro x y h
    exact e.injOn (heSource ▸ mem_univ _) (heSource ▸ mem_univ _) h
  have hPre : (e ⁻¹' K).Countable := hK.countable.preimage heInj
  have hdim : 1<Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank (by simp)
  have hConn := hPre.isPathConnected_compl_of_one_lt_rank hdim
  have hImage : e '' (e ⁻¹' K)ᶜ=ball (0:ℂ) R \ K := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨heTarget ▸ e.map_source (heSource ▸ mem_univ _),hz⟩
    · rintro ⟨hx,hxK⟩
      have ht : x∈e.target := heTarget ▸ hx
      refine ⟨e.symm x,?_,e.right_inv ht⟩
      change e (e.symm x)∉K
      rw [e.right_inv ht]
      exact hxK
  rw [←hImage]
  exact (hConn.image (OpenPartialHomeomorph.continuous_univBall (0:ℂ) R)).isConnected.isPreconnected

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_point_room_preconnected
