import PCTSEdgePreflight

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)
open FiniteKinkPorts (center Label)
open BoundaryPeriodicLocal (epsilon phaseConstant)

/-- The frozen port-coordinate calculation, with regularized depth in the angles
and TRUE depth in the radii. Adapted from JunctionFormula.patchCoord_jLocal. -/
theorem patchCoord_jLocalR {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (lam : ℝ → ℝ) (q : Ambient) :
    patchCoord sign (k,j) (jDisk (sign k) (center ((k,j) : Label n)) (jLocalR (sign k) j lam q)) =
      collarRealR (sign k) lam (toCollar q) := by
  have he := epsilon_sq (sign k)
  unfold patchCoord portMap jDisk jLocalR collarRealR collarCoordR toCollar collarAngle
  cases j
  · simp only [Bool.false_eq_true,ite_false,ContinuousLinearMap.id_apply,add_sub_cancel_left]
    refine Prod.ext rfl ?_
    change _ • expI _ = _ • expI _
    congr 2
    linear_combination (-(smoothWeight (regDepth lam (-q.1.im) q.2) _ * q.2.im))*he
  · simp only [ite_true,add_sub_cancel_left]
    change KinkyPlumbing.signedSwap (sign k) _ = _
    rw [KinkyPlumbing.signedSwap_apply]
    cases hs : sign k
    · simp only [KinkyPlumbing.planeTwist,Bool.false_eq_true,ite_false,ContinuousLinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon,phaseConstant]; ring
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon,phaseConstant]
    · simp only [KinkyPlumbing.planeTwist,ite_true,Complex.conjCLE_apply]
      refine Prod.ext ?_ ?_
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon,phaseConstant]; ring
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon,phaseConstant]; ring

theorem jDisk_jLocalR {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (lam : ℝ → ℝ) (q : Ambient) :
    jDisk (sign k) (center ((k,j) : Label n)) (jLocalR (sign k) j lam q) = localDiskF sign k j lam q := by
  have h := congrArg (fun x : Ambient => portMap sign (k,j) x+(center (k,j),0))
    (patchCoord_jLocalR sign k j lam q)
  rw [diskPoint_patchCoord] at h
  exact h

end PCTS
end Poincare4D.ParentCollarLead
