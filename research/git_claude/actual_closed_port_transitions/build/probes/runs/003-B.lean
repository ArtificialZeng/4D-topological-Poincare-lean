import ClosedPortTransitionsTarget
import CorrectedSeamSmoothPieces
import Poincare4D.FiniteKinkRepresentatives
import Poincare4D.FiniteGeneratorCorridor

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedPortTransitionsProof
open Set Metric Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open KinkyPlumbing (Ambient)
open ActualPeriodicBoundarySmoothPieces (Piece)
open ActualCorrectedSeamSmoothPiecesNext (piece physicalMap outsideF)
open ActualClosedPortTransitionsNext
open PlumbingOrientationTransitions (localChange localChange_involutive det_localChange)

section Affine
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool)

theorem contDiff_portTransition : ContDiff ℝ ∞ (portTransition sign k b) :=
  (localChange (sign k) b).contDiff.add contDiff_const

theorem contDiff_portTransitionInv : ContDiff ℝ ∞ (portTransitionInv sign k b) :=
  (localChange (sign k) b).contDiff.comp (contDiff_id.sub contDiff_const)

theorem portTransition_leftInverse : LeftInverse (portTransitionInv sign k b) (portTransition sign k b) := by
  intro x
  simp only [portTransitionInv, portTransition, add_sub_cancel_right, localChange_involutive]

theorem portTransition_rightInverse : RightInverse (portTransitionInv sign k b) (portTransition sign k b) := by
  intro y
  simp only [portTransitionInv, portTransition, localChange_involutive, sub_add_cancel]

theorem fderiv_portTransition (x : Ambient) :
    fderiv ℝ (portTransition sign k b) x = (localChange (sign k) b : Ambient →L[ℝ] Ambient) :=
  ((localChange (sign k) b : Ambient →L[ℝ] Ambient).hasFDerivAt.add_const _).fderiv

theorem injective_fderiv_portTransition (x : Ambient) : Injective (fderiv ℝ (portTransition sign k b) x) := by
  rw [fderiv_portTransition]
  exact (localChange (sign k) b).injective

end Affine

section Ports
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n)

/-- The canonical realization of a local port point, before the switch: `id` on the left, `signedSwap` on the right. -/
theorem localChange_realization_port (b : Bool) (p : GlobalSelfPlumbing.Torus) :
    localChange (sign k) b (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius)
      (GlobalSelfPlumbing.localPorts (sign k) (b, p))) = ((p.1 : Plane), (p.2 : Plane)) := by
  cases b
  · rfl
  · change localChange (sign k) true (KinkyPlumbing.signedSwap (sign k) ((p.1 : Plane), (p.2 : Plane))) = _
    exact localChange_involutive (sign k) true _

/-- **(1a)** The exact law on every original port parameter, full closed normal disk. -/
theorem port_law (b : Bool) (p : GlobalSelfPlumbing.Torus) :
    FiniteKinkPlumbing.localInclusion sign k (GlobalSelfPlumbing.localPorts (sign k) (b, p)) =
        FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨(k, b), p⟩) ∧
      portPair (FiniteKinkPorts.outsidePort ⟨(k, b), p⟩) =
        portTransition sign k b (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius)
          (GlobalSelfPlumbing.localPorts (sign k) (b, p))) := by
  refine ⟨DifferentialGeometry.Topology.adjunction_coherence (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort ⟨(k, b), p⟩, ?_⟩
  rw [portTransition, localChange_realization_port]
  change ((FiniteKinkPorts.center (k, b) + (p.1 : Plane)), (p.2 : Plane)) = _
  exact Prod.ext (add_comm _ _) (add_zero _).symm

/-- **(1b)** Every actual local = outside equality is a port point of some side `b`. -/
theorem equality_law (q : GlobalSelfPlumbing.LocalPatch (sign k)) (r : FiniteKinkPorts.Outside n)
    (h : FiniteKinkPlumbing.localInclusion sign k q = FiniteKinkPlumbing.outsideInclusion sign r) :
    ∃ b : Bool, ∃ p : GlobalSelfPlumbing.Torus, q = GlobalSelfPlumbing.localPorts (sign k) (b, p) ∧
      r = FiniteKinkPorts.outsidePort ⟨(k, b), p⟩ := by
  obtain ⟨⟨⟨j, b⟩, p⟩, ha, hr⟩ := (FiniteKinkPlumbing.locals_eq_outside_iff sign ⟨k, q⟩ r).mp h
  have hj : j = k := congrArg Sigma.fst ha
  subst hj
  exact ⟨b, p, (eq_of_heq (Sigma.mk.inj ha).2).symm, hr.symm⟩

theorem equality_clause (q : GlobalSelfPlumbing.LocalPatch (sign k)) (r : FiniteKinkPorts.Outside n)
    (h : FiniteKinkPlumbing.localInclusion sign k q = FiniteKinkPlumbing.outsideInclusion sign r) :
    ∃ b : Bool,
      portPair r = portTransition sign k b
        (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q) ∧
      dist (r.1 : Plane) (FiniteKinkPorts.center (k, b)) = portRadius := by
  obtain ⟨b, p, rfl, rfl⟩ := equality_law sign k q r h
  refine ⟨b, (port_law sign k b p).2, ?_⟩
  change dist (FiniteKinkPorts.center (k, b) + (p.1 : Plane)) (FiniteKinkPorts.center (k, b)) = portRadius
  rw [dist_eq_norm, add_sub_cancel_left]
  exact mem_sphere_zero_iff_norm.mp p.1.2

theorem norm_planeTwist (negative : Bool) (z : Plane) : ‖KinkyPlumbing.planeTwist negative z‖ = ‖z‖ := by
  cases negative <;> simp [KinkyPlumbing.planeTwist]

/-- The side-`false` and side-`true` changes never give the same outside pair (normal radius `1/8`, same-kink
centres `2` apart). -/
theorem not_false_true (r : FiniteKinkPorts.Outside n) (x : Ambient)
    (hb : portPair r = portTransition sign k false x) (hc : portPair r = portTransition sign k true x) : False := by
  have hr2 : ‖(r.2 : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp r.2.2
  have h1 := congrArg Prod.fst (hb.symm.trans hc)
  have h2 := congrArg Prod.snd hb
  have h3 := congrArg Prod.snd hc
  simp only [portTransition, portPair, localChange, Bool.false_eq_true, ↓reduceIte,
    ContinuousLinearEquiv.refl_apply, KinkyPlumbing.signedSwap_apply, Prod.fst_add, Prod.snd_add,
    add_zero] at h1 h2 h3
  have hx2 : ‖x.2‖ ≤ normalRadius := h2 ▸ hr2
  have hx1 : ‖x.1‖ ≤ normalRadius := by
    rw [← norm_planeTwist (sign k) x.1, ← h3]; exact hr2
  have hsep : dist (FiniteKinkPorts.center (k, false)) (FiniteKinkPorts.center (k, true)) = 2 := by
    rw [dist_eq_norm]; simp [FiniteKinkPorts.center, FiniteKinkPorts.centerReal]; norm_num
  have hle : dist (FiniteKinkPorts.center (k, false)) (FiniteKinkPorts.center (k, true)) ≤ ‖x.1‖ + ‖x.2‖ := by
    rw [dist_eq_norm]
    have he : FiniteKinkPorts.center (k, false) - FiniteKinkPorts.center (k, true) =
        KinkyPlumbing.planeTwist (sign k) x.2 - x.1 := by
      linear_combination h1
    rw [he]
    calc ‖KinkyPlumbing.planeTwist (sign k) x.2 - x.1‖ ≤ ‖KinkyPlumbing.planeTwist (sign k) x.2‖ + ‖x.1‖ :=
          norm_sub_le _ _
      _ = ‖x.1‖ + ‖x.2‖ := by rw [norm_planeTwist, add_comm]
  norm_num [normalRadius] at hx1 hx2
  linarith

/-- The side carrying an actual outside pair is unique. -/
theorem side_unique (r : FiniteKinkPorts.Outside n) (x : Ambient) (b c : Bool)
    (hb : portPair r = portTransition sign k b x) (hc : portPair r = portTransition sign k c x) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (not_false_true sign k r x hb hc).elim
  · exact (not_false_true sign k r x hc hb).elim
  · rfl

end Ports

section Seam
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n)

example : ((0 : ℝ) : DifferentialGeometry.Topology.loopCircle) = ((1 : ℝ) : DifferentialGeometry.Topology.loopCircle) := by
  rw [AddCircle.coe_period]; rfl

end Seam
end Poincare4D.ActualClosedPortTransitionsProof
