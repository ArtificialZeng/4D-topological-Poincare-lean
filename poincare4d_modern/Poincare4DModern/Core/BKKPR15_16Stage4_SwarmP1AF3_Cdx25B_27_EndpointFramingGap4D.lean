import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_23_ArrivalCoordinates4D

/-! The two independently regular annulus segments cannot be pasted at
the common core by simply relabeling the framing disk: the base segment
has variable normal radius but the vertical arrival boundary has fixed
normal radius. A genuine frame-turn segment is needed. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A nonzero second framing coordinate has no matching point on the
entire fixed-radius arrival boundary, for any reparametrization. This
is an obstruction to naive gluing of these particular coordinate maps,
not an obstruction to constructing another annulus. -/
theorem cdx25B_base_arrival_frames_need_turn
    (Ψ : SmoothEucDiffeo 2) (y d : ℝ) (x : Euc 2) (ρ C R e : ℝ)
    (he : 0 < e) (q q' : attachingRegion)
    (hq : (q.1.2 : Euc 2) 1 ≠ 0)
    (hpos : 0 < R+e*(q.1.2 : Euc 2) 1) (hR : 0 < R) :
    cdx25B_baseAnnulusCoord Ψ y d R e
      (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) ≠
    cdx25B_arrivalCoord x ρ C (2*(R-C))
      (euc2ProdToEuc4 ((3/2 : ℝ) • q'.1.1.1,q'.1.2.1)) := by
  let z := euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)
  have hfst : euc4FstCLM z = (3/2 : ℝ) • q.1.1.1 := by ext i; fin_cases i <;> rfl
  have hsnd : euc4SndCLM z = q.1.2.1 := by ext i; fin_cases i <;> rfl
  have hz : z ∈ cdx25B_baseAnnulusDom R e := by
    refine ⟨?_,?_⟩
    · rw [hfst]
      exact smul_ne_zero (by norm_num : (3/2 : ℝ) ≠ 0)
        (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num))
    · change 0 < R+e*(euc4SndCLM z) 1
      rwa [hsnd]
  have hBase := cdx25B_baseAnnulus_norm Ψ y d R e hz
  rw [hsnd] at hBase
  have hArr := cdx25B_arrival_boundary x ρ C (2*(R-C)) (by norm_num : (0:ℝ)<3/2) q'
  rw [show C+2*(R-C)*((3/2 : ℝ)-1) = R by ring] at hArr
  intro heq
  change cdx25B_baseAnnulusCoord Ψ y d R e z = _ at heq
  rw [hArr] at heq
  have hnorm := congrArg (fun w : Euc4 => ‖euc4SndCLM w‖) heq
  rw [hBase] at hnorm
  have hS : euc4SndCLM (euc2ProdToEuc4 (x+ρ • q'.1.2.1,R • q'.1.1.1)) = R • q'.1.1.1 := by
    ext i; fin_cases i <;> rfl
  rw [hS,norm_smul,Real.norm_of_nonneg hR.le,mem_sphere_zero_iff_norm.mp q'.2,mul_one] at hnorm
  exact (mul_ne_zero he.ne' hq) (by linarith)

#print axioms cdx25B_base_arrival_frames_need_turn
end Poincare4DModern.Core
