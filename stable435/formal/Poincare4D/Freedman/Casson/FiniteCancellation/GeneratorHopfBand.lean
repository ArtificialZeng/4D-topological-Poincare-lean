import Poincare4D.ExplicitPeriodicTube
import Poincare4D.GlobalPlumbingCore

/-! The actual local transverse ribbon and the distinguished Hopf annulus.
These are whole-parameter identities for the literal periodic family. They
are not an unknot certificate or a completed relative Kirby comparison. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorHopfBand
open Set Metric Topology
open GlobalSelfPlumbing BoundaryPeriodicLocal

def hopfProduct (negative : Bool) (p : KinkyPlumbing.Ambient) : Plane :=
  p.1 * KinkyPlumbing.planeTwist negative p.2

theorem hopfProduct_swap (negative : Bool) (p : KinkyPlumbing.Ambient) :
    hopfProduct negative (KinkyPlumbing.signedSwap negative p) = hopfProduct negative p := by
  simp only [hopfProduct,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.planeTwist_involutive]
  exact mul_comm _ _

theorem planeTwist_exp (negative : Bool) (θ : ℝ) :
    KinkyPlumbing.planeTwist negative (Circle.exp θ : Plane) =
      (Circle.exp (epsilon negative * θ) : Plane) := by
  cases negative
  · simp [KinkyPlumbing.planeTwist,epsilon]
  · change star (Circle.exp θ : Plane) = (Circle.exp ((-1 : ℝ) * θ) : Plane)
    rw [neg_one_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]
    rfl

theorem local_hopf_angle (negative : Bool) (s u v : ℝ) :
    (localCoordinates negative (s,u,v)).2.1 +
      epsilon negative * (localCoordinates negative (s,u,v)).2.2 =
        phaseConstant negative + epsilon negative * v := by
  let q : Coordinates := liftedBaseHomeomorph negative (s,u,v)
  have hv : q.2.2 = v := rfl
  change (angleMap negative q).2.1 + epsilon negative * (angleMap negative q).2.2 = _
  cases negative <;> simp [angleMap,epsilon,phaseConstant,hv] <;> ring

theorem hopfProduct_polarMap (negative : Bool) (q : Coordinates) :
    hopfProduct negative (polarMap q) =
      (LocalPlumbingBoundary.firstRadius normalRadius q.1 *
        LocalPlumbingBoundary.secondRadius normalRadius q.1) •
          (Circle.exp (q.2.1 + epsilon negative * q.2.2) : Plane) := by
  simp only [hopfProduct,polarMap,map_smul,planeTwist_exp]
  rw [Circle.exp_add,Circle.coe_mul]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

/-- The local u-ribbon is the actual Hopf-band direction; v measures its
transverse Hopf phase, with the sign prescribed by the signed plumbing. -/
theorem actual_local_hopfProduct (negative : Bool) (s u v : ℝ) :
    hopfProduct negative (polarMap (localCoordinates negative (s,u,v))) =
      (LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative (s,u,v)).1 *
        LocalPlumbingBoundary.secondRadius normalRadius (localCoordinates negative (s,u,v)).1) •
          (Circle.exp (phaseConstant negative + epsilon negative * v) : Plane) := by
  rw [hopfProduct_polarMap,local_hopf_angle]

def hopfBandSet (negative : Bool) : Set KinkyPlumbing.Ambient :=
  {p | (hopfProduct negative p).im = 0 ∧
    0 < -(epsilon negative) * (hopfProduct negative p).re}

theorem actual_local_zero_v_mem_hopfBand (negative : Bool) (s u : ℝ)
    (hs : (localCoordinates negative (s,u,0)).1 ∈ Icc (-gap) gap) :
    polarMap (localCoordinates negative (s,u,0)) ∈ hopfBandSet negative := by
  have hb := closed_radii hs
  have hp : 0 < LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative (s,u,0)).1 *
      LocalPlumbingBoundary.secondRadius normalRadius (localCoordinates negative (s,u,0)).1 :=
    mul_pos ((by norm_num : 0 < normalRadius).trans_le hb.1)
      ((by norm_num : 0 < normalRadius).trans_le hb.2.1)
  change (hopfProduct negative _).im = 0 ∧ 0 < -(epsilon negative) * (hopfProduct negative _).re
  rw [actual_local_hopfProduct]
  cases negative
  · simpa [phaseConstant,epsilon,Circle.coe_exp] using (And.intro (rfl : (0 : ℝ) = 0) hp)
  · simpa [phaseConstant,epsilon] using (And.intro (rfl : (0 : ℝ) = 0) hp)

/-- The same identity on the literal finite-width local part of the tube. -/
theorem localFamily_zero_v_hopfBand (negative : Bool) (t : unitInterval)
    (u : Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) :
    polarMap (localCoordinates negative (longitudinal negative t,(u : ℝ),0)) ∈ hopfBandSet negative := by
  apply actual_local_zero_v_mem_hopfBand
  exact sigma_mem_of_between negative _ _ _ (longitudinal_mem negative t)
    ((abs_lt.mpr u.property).trans BoundaryPeriodicFamily.width_lt_local)

/-- The full local port torus has the same Hopf phase convention at both
holes. This checks the signed interchange, rather than reading one sheet only. -/
theorem full_port_hopfProduct (negative side : Bool) (a : Torus) :
    hopfProduct negative
      (if side then KinkyPlumbing.signedSwap negative ((a.1 : Plane),(a.2 : Plane))
        else ((a.1 : Plane),(a.2 : Plane))) =
      (a.1 : Plane) * KinkyPlumbing.planeTwist negative (a.2 : Plane) := by
  cases side
  · rfl
  · exact hopfProduct_swap negative _

end Poincare4D.CoreFramedTubeBridge.GeneratorHopfBand
