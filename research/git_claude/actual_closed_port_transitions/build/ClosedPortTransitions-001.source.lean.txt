import ClosedPortTransitionsTarget
import CorrectedSeamSmoothPieces
import Poincare4D.FiniteKinkRepresentatives
import Poincare4D.FiniteGeneratorCorridor


/-!
# CL-ACTUAL-CLOSED-PORT-TRANSITIONS: proof

The actual affine change from local `closedRealization` coordinates to outside physical coordinates on the CLOSED
ports, including the normal rim. It is consumed directly by the frozen 19-piece seam maps of `ad9765a2d`.

- **(0) Affine regularity.** `T(sign,k,b) = localChange (sign k) b + (center (k,b), 0)` and its inverse
  `localChange (y - c)` are `ContDiff ℝ ∞` (`localChange_involutive`). `fderiv T = localChange`, with det 1
  (`det_localChange`, reused), so the derivative is injective.
- **(1a) Port law.** Every port parameter `p : Torus` has the full closed normal disk.
  `adjunction_coherence` gives `localInclusion (localPorts (b,p)) = outsideInclusion (outsidePort ⟨(k,b),p⟩)`. The
  realizations are `closedRealization_outerSolidTorus = id` on side `false` and `realization_rightOuter = signedSwap`
  on side `true`; with `localChange_involutive` this gives `pair = T b (closedRealization …)`.
- **(1b) Every equality.** `locals_eq_outside_iff` turns any actual `localInclusion q = outsideInclusion r` into a port
  witness. No strict normal bound is used. `side_unique`: the two sides never carry the same outside pair, since the
  normal coordinates are `≤ 1/8` and same-kink centres are `2` apart.
- **(2) Seam consumer.** This uses my sealed `local_clause`/`outside_clause` at the SAME parameter. At `t = 0/1` it
  also needs `seamPoint (0,w) = seamPoint (1,w)` (`AddCircle.coe_period`). The side is forced through
  `outsideF_fst`, `gamma_one`/`gamma_zero` and `center_formula`: the wrong centre is `≥ 7/4` away, not
  `portRadius`. Result: `t = 1/2` is side `true`, and `t = 0` against `t = 1` is side `false`.

This is closed-port compatibility only. NOT claimed: full Stage PS (the concave-corner collar is root's
`actual_finite_concave_collar_ps`), generator-disk general position, K4, DET, the theorem.
-/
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
open DifferentialGeometry.Topology (loopCircle)
open ActualCorrectedSeamSmoothPiecesNext (seamPoint scaled firstHalf)

theorem outsideF_fst (t : ℝ) (w : ℂ) :
    (outsideF sign k (t, w)).1 = FiniteKinkGeneratorTubes.blockCenter k +
      BoundaryPeriodicOutside.gamma (2 - 2 * t) (scaled sign k w).re := rfl

/-- `portRadius • direction` has norm `1/4`, so a point `±2` away from a centre is never on that port circle. -/
theorem norm_port_term (u : ℝ) : ‖portRadius • BoundaryPeriodicOutside.direction u‖ = portRadius := by
  rw [norm_smul, BoundaryPeriodicOutside.norm_direction, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem gamma_one_far (u : ℝ) :
    dist (FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma 1 u)
      (FiniteKinkPorts.center (k, false)) ≠ portRadius := by
  rw [← FiniteKinkGeneratorTubes.center_formula, dist_add_left, BoundaryPeriodicOutside.gamma_one, dist_eq_norm]
  intro h
  have he : (-1 + portRadius • BoundaryPeriodicOutside.direction (-u)) - GlobalSelfPlumbing.center false =
      -((2 : Plane) - portRadius • BoundaryPeriodicOutside.direction (-u)) := by
    simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte]; ring
  rw [he, norm_neg] at h
  have hl := norm_sub_norm_le (2 : Plane) (portRadius • BoundaryPeriodicOutside.direction (-u))
  rw [norm_port_term, h] at hl
  norm_num at hl

theorem gamma_zero_far (u : ℝ) :
    dist (FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma 0 u)
      (FiniteKinkPorts.center (k, true)) ≠ portRadius := by
  rw [← FiniteKinkGeneratorTubes.center_formula, dist_add_left, BoundaryPeriodicOutside.gamma_zero, dist_eq_norm]
  intro h
  have he : (1 + portRadius • BoundaryPeriodicOutside.direction u) - GlobalSelfPlumbing.center true =
      (2 : Plane) + portRadius • BoundaryPeriodicOutside.direction u := by
    simp only [GlobalSelfPlumbing.center, ↓reduceIte]; ring
  rw [he] at h
  have hl := norm_sub_norm_le (2 : Plane) (-(portRadius • BoundaryPeriodicOutside.direction u))
  rw [sub_neg_eq_add, norm_neg, norm_port_term, h] at hl
  norm_num at hl

theorem loopCircle_zero_eq_one : ((0 : ℝ) : loopCircle) = ((1 : ℝ) : loopCircle) := by
  rw [AddCircle.coe_period]; rfl

theorem seamPoint_zero_eq_one (count : Fin n → ℕ) (w : ℂ) (hw : w ∈ closedBall (0:ℂ) normalRadius) :
    seamPoint count k ((0 : ℝ), w) hw = seamPoint count k ((1 : ℝ), w) hw := by
  show ((FiniteOuterCoordinates.circleCoordinate (count k)).symm ((0 : ℝ) : loopCircle),
      (⟨w, hw⟩ : closedBall (0:ℂ) normalRadius)) =
    ((FiniteOuterCoordinates.circleCoordinate (count k)).symm ((1 : ℝ) : loopCircle), ⟨w, hw⟩)
  rw [loopCircle_zero_eq_one]

theorem exists_local_piece (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1/2) (w : ℂ) (hw : w ∈ closedBall (0:ℂ) normalRadius) :
    ∃ j : Piece, (t, w) ∈ piece sign k (.inl j) := by
  have hc : firstHalf sign k (t, w) ∈ ⋃ j, ActualPeriodicBoundarySmoothPieces.cell (sign k) j := by
    rw [ActualPeriodicBoundarySmoothPieces.cells_cover]; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  exact ⟨j, ⟨⟨⟨ht0, by linarith⟩, hw⟩, ht⟩, hj⟩

/-- **(2a)** At `t = 1/2` the frozen local piece map and frozen `outsideF` are related by `T` exactly for side
`true`. -/
theorem half_law (j : Piece) (w : ℂ) (hp : ((1/2 : ℝ), w) ∈ piece sign k (.inl j)) (b : Bool) :
    portTransition sign k b (physicalMap sign k (.inl j) ((1/2 : ℝ), w)) = outsideF sign k ((1/2 : ℝ), w) ↔
      b = true := by
  let count : Fin n → ℕ := fun _ => 0
  let childSign : ∀ k, Fin (count k) → Bool := fun _ => Fin.elim0
  have hpo : ((1/2 : ℝ), w) ∈ piece sign k (.inr ()) := ⟨hp.1.1, show (1/2 : ℝ) ≤ 1/2 from le_rfl⟩
  obtain ⟨rl, hrl1, hrl2, -⟩ := ActualCorrectedSeamSmoothPiecesProof.local_clause sign count childSign k j _ hp
  obtain ⟨ro, hro1, hro2, -⟩ := ActualCorrectedSeamSmoothPiecesProof.outside_clause sign count childSign k _ hpo
  obtain ⟨b0, hb0, hd⟩ := equality_clause sign k rl ro (hrl2.trans hro2.symm)
  rw [hrl1] at hb0
  have hro : portPair ro = outsideF sign k ((1/2 : ℝ), w) := hro1
  have hb0t : b0 = true := by
    cases b0
    · exfalso
      have hfst := congrArg Prod.fst hro
      change (ro.1 : Plane) = (outsideF sign k ((1/2 : ℝ), w)).1 at hfst
      rw [hfst, outsideF_fst, show (2:ℝ) - 2 * (1/2) = 1 by norm_num] at hd
      exact gamma_one_far k _ hd
    · rfl
  subst hb0t
  constructor
  · intro h
    exact side_unique sign k ro _ b true (hro.trans h.symm) hb0
  · rintro rfl
    exact hb0.symm.trans hro

/-- **(2b)** At `t = 0/1` the frozen local piece map at `(0,w)` and frozen `outsideF` at `(1,w)` are related by `T`
exactly for side `false`. -/
theorem zero_one_law (j : Piece) (w : ℂ) (hp : ((0 : ℝ), w) ∈ piece sign k (.inl j)) (b : Bool) :
    portTransition sign k b (physicalMap sign k (.inl j) ((0 : ℝ), w)) = outsideF sign k ((1 : ℝ), w) ↔
      b = false := by
  let count : Fin n → ℕ := fun _ => 0
  let childSign : ∀ k, Fin (count k) → Bool := fun _ => Fin.elim0
  have hpo : ((1 : ℝ), w) ∈ piece sign k (.inr ()) :=
    ⟨⟨⟨by norm_num, le_rfl⟩, hp.1.1.2⟩, show (1/2 : ℝ) ≤ 1 by norm_num⟩
  obtain ⟨rl, hrl1, hrl2, -⟩ := ActualCorrectedSeamSmoothPiecesProof.local_clause sign count childSign k j _ hp
  obtain ⟨ro, hro1, hro2, -⟩ := ActualCorrectedSeamSmoothPiecesProof.outside_clause sign count childSign k _ hpo
  have hs := seamPoint_zero_eq_one k count w hp.1.1.2
  obtain ⟨b0, hb0, hd⟩ := equality_clause sign k rl ro
    (hrl2.trans ((congrArg (CoreFramedTubeBridge.explicitAttachMap sign count k) hs).trans hro2.symm))
  rw [hrl1] at hb0
  have hro : portPair ro = outsideF sign k ((1 : ℝ), w) := hro1
  have hb0f : b0 = false := by
    cases b0
    · rfl
    · exfalso
      have hfst := congrArg Prod.fst hro
      change (ro.1 : Plane) = (outsideF sign k ((1 : ℝ), w)).1 at hfst
      rw [hfst, outsideF_fst, show (2:ℝ) - 2 * 1 = 0 by norm_num] at hd
      exact gamma_zero_far k _ hd
  subst hb0f
  constructor
  · intro h
    exact side_unique sign k ro _ b false (hro.trans h.symm) hb0
  · rintro rfl
    exact hb0.symm.trans hro

end Seam

/-- **The frozen target.** -/
theorem closedPortTransitionsTarget_holds : closedPortTransitionsTarget := by
  intro n sign k
  refine ⟨fun b => ⟨contDiff_portTransition sign k b, contDiff_portTransitionInv sign k b,
      portTransition_leftInverse sign k b, portTransition_rightInverse sign k b, fderiv_portTransition sign k b,
      det_localChange (sign k) b, injective_fderiv_portTransition sign k b⟩,
    fun b p => port_law sign k b p, fun q r h => equality_clause sign k q r h,
    fun w hw => exists_local_piece sign k (1/2) (by norm_num) le_rfl w hw,
    fun j w hp b => half_law sign k j w hp b,
    fun w hw => exists_local_piece sign k 0 le_rfl (by norm_num) w hw,
    fun j w hp b => zero_one_law sign k j w hp b⟩

end Poincare4D.ActualClosedPortTransitionsProof

#print axioms Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds
