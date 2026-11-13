import PCA2Coords2
import PCA2UniformData

/-! A periodic total map from explicit coordinate data, with no membership fallback on the parent side.
The cone-membership hypothesis is explicit; global separation is not asserted here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
open Set Metric ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)
attribute [local instance] Classical.propDecidable

structure PieceParameters {n : ℕ} (sign : Fin n → Bool) (k : Fin n) where
  ε : ℝ
  ε_pos : 0 < ε
  η : ℝ
  η_pos : 0 < η
  η_small : η ≤ 1 / 32
  κ : ℝ
  lam : ℝ → ℝ
  profile : IsProfile lam (ExplicitFiniteGeneratorTubes.radius sign k) (1 / 4) κ
  small : ExplicitFiniteGeneratorTubes.radius sign k + ε ≤ 1 / 16
  fits : ε + κ ≤ η
  outside_width : ExplicitFiniteGeneratorTubes.radius sign k + ε ≤ BoundaryPeriodicFamily.outsideWidth
  cone_mem : ∀ j q, q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε →
    0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < η →
    jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j lam η q) ∈ cReg (k, j)

def phaseReduce (q : ℂ × ℂ) : ℂ × ℂ := (⟨Int.fract q.1.re, q.1.im⟩, q.2)

theorem phaseReduce_periodic (q : ℂ × ℂ) : phaseReduce (q.1 + 1, q.2) = phaseReduce q := by
  simp [phaseReduce, Int.fract_add_one]

theorem phaseReduce_parent {δ ε : ℝ} (q : ℂ × ℂ) :
    phaseReduce q ∈ parentSide δ ε ↔ q ∈ parentSide δ ε := Iff.rfl

theorem phaseReduce_self (q : ℂ × ℂ) (ht : 0 ≤ q.1.re ∧ q.1.re < 1) : phaseReduce q = q := by
  change (Complex.mk (Int.fract q.1.re) q.1.im, q.2) = q
  rw [Int.fract_eq_self.mpr ht]

/-- A typed raw point on the fundamental interval; all branches have actual membership proofs. -/
def rawPoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (P : PieceParameters sign k)
    (N : ℕ) (q : ℂ × ℂ) (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) : FiniteKinkPlumbing.Space sign := by
  by_cases hcore : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · exact CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k (coreTorus sign k N q hcore.2)
  · by_cases hleft : q.1.re < P.η
    · exact cdisk sign (k, false) ⟨_, P.cone_mem false q hq
        (by simpa only [jSide, jTau, Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero] using ht.1)
        (by simpa only [jSide, jTau, Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero] using hleft)⟩
    · by_cases hlocal : q.1.re ≤ 1 / 2 - P.η
      · exact localPoint sign k P.lam q (parent_local_mem (sign k) P.lam P.profile
          (ExplicitFiniteGeneratorTubes.radius_pos sign k) P.η_pos P.η_small P.small P.fits q hq
          (le_of_not_gt hleft) hlocal)
      · by_cases hright : q.1.re ≤ 1 / 2
        · exact cdisk sign (k, true) ⟨_, P.cone_mem true q hq
            (by simp only [jSide, jTau, ↓reduceIte, neg_one_mul]; linarith)
            (by simp only [jSide, jTau, ↓reduceIte, neg_one_mul]; linarith)⟩
        · have hout := outside_mem sign k q ⟨by linarith, ht.2.le⟩
            ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le P.outside_width))
            ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans P.small))
            (by
              have hdepth := (neg_le_abs q.1.im).trans_lt hq.1.1
              have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
              norm_num [normalRadius]
              linarith [P.small]) hq.2
          exact FiniteKinkPlumbing.outsideInclusion sign (Classical.choose hout)

/-- Total extension; the extra branch is used only outside the parent domain. -/
def pieceMap {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (P : PieceParameters sign k)
    (N : ℕ) (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  if h : phaseReduce q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε then
    rawPoint P N (phaseReduce q) h ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  else CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k
    (coreTorus sign k N (0, 0) (by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).le))

theorem pieceMap_periodic {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ) :
    pieceMap P N (q.1 + 1, q.2) = pieceMap P N q := by
  simp only [pieceMap, phaseReduce_periodic]

/-- The exact attaching trace, for every parent point of depth zero in the closed disk. -/
theorem pieceMap_trace {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (h0 : q.1.im = 0) (hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) :
    ∃ a : FiniteKinkPorts.OuterTorus N,
      a.1 = (FiniteOuterCoordinates.circleCoordinate N).symm ((q.1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2 ∧
      pieceMap P N q = CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k a := by
  refine ⟨coreTorus sign k N (phaseReduce q) hζ, ?_, rfl, ?_⟩
  · simp only [coreTorus, phaseReduce, AddCircle.coe_fract]
  · simp only [pieceMap, dite_eq_left ((phaseReduce_parent q).mpr hq), rawPoint,
      dite_eq_left (show (phaseReduce q).1.im = 0 ∧ ‖(phaseReduce q).2‖ ≤
        ExplicitFiniteGeneratorTubes.radius sign k from ⟨h0, hζ⟩)]

/-- Pinned local formula follows from the actual branch choice, not from a fallback. -/
theorem pieceMap_local_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hd : 0 < regDepth P.lam (-q.1.im) q.2) (hlo : P.η ≤ q.1.re) (hhi : q.1.re ≤ 1 / 2 - P.η) :
    ∃ h : collarRealR (sign k) P.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      pieceMap P N q = localPoint sign k P.lam q h := by
  have hm := parent_local_mem (sign k) P.lam P.profile (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    P.η_pos P.η_small P.small P.fits q hq hlo hhi
  have hcore : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) := by
    rintro ⟨hz, hζ⟩
    have hl := P.profile.2.1 _ hζ
    have he : regDepth P.lam (-q.1.im) q.2 = 0 := by simp [regDepth, hz, hl]
    linarith
  have hphase := phaseReduce_self q ⟨by linarith [P.η_pos], by linarith [P.η_pos]⟩
  refine ⟨hm, ?_⟩
  simp only [pieceMap, hphase, dite_eq_left hq, rawPoint, dite_eq_right hcore,
    dite_eq_right (not_lt.mpr hlo), dite_eq_left hhi]

/-- Every pinned local side of a junction uses exactly the specified cone, including its endpoint. -/
theorem pieceMap_cone_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (N : ℕ) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hd : 0 < regDepth P.lam (-q.1.im) q.2)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j))
    (hhi : jSide j * (q.1.re - jTau j) < P.η) :
    ∃ h : jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j),
      pieceMap P N q = cdisk sign (k, j) ⟨_, h⟩ := by
  have hcore : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) := by
    rintro ⟨hz, hζ⟩
    have hl := P.profile.2.1 _ hζ
    have he : regDepth P.lam (-q.1.im) q.2 = 0 := by simp [regDepth, hz, hl]
    linarith
  refine ⟨P.cone_mem j q hq hlo hhi, ?_⟩
  cases j with
  | false =>
    simp only [jSide, jTau, Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero] at hlo hhi
    have hphase := phaseReduce_self q ⟨hlo, by linarith [P.η_small]⟩
    simp only [pieceMap, hphase, dite_eq_left hq, rawPoint, dite_eq_right hcore, dite_eq_left hhi]
  | true =>
    simp only [jSide, jTau, ↓reduceIte, neg_one_mul] at hlo hhi
    have hleft : ¬ q.1.re < P.η := by linarith [P.η_small]
    have hlocal : ¬ q.1.re ≤ 1 / 2 - P.η := by linarith
    have hright : q.1.re ≤ 1 / 2 := by linarith
    have hphase := phaseReduce_self q ⟨by linarith [P.η_small], by linarith⟩
    simp only [pieceMap, hphase, dite_eq_left hq, rawPoint, dite_eq_right hcore,
      dite_eq_right hleft, dite_eq_right hlocal, dite_eq_left hright]

/-- At a junction slice the cone is the outside polar point, with base radius exactly portRadius. -/
theorem cone_endpoint_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (j : Bool) (q : ℂ × ℂ) (hre : q.1.re = jTau j)
    (hu : |q.2.re| < 1)
    (h : jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j)) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k (q + jLift j) ∧
      cdisk sign (k, j) ⟨_, h⟩ = FiniteKinkPlumbing.outsideInclusion sign o := by
  have he : (jOut (sign k) j ((jTau j : ℂ), q.2)).1.re = portRadius :=
    congrArg (fun y : ℂ × ℂ => y.1.re) (jOut_slice (sign k) j q.2 hu)
  have hr : (jOut (sign k) j q).1.re = portRadius := by
    simpa only [jOut, jOutT, Complex.ofReal_re, hre] using he
  have hp := jPolarR2_outside (sign k) j P.lam P.η q (by rw [hre]; simp)
  let p := jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q)
  have hd : dist p.1 (FiniteKinkPorts.center (k, j)) = portRadius := by
    dsimp [p]
    rw [hp]
    simp only [jDisk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_expI, mul_one, hr, abs_of_pos (by norm_num [portRadius] : 0 < portRadius)]
  have hd' : portRadius ≤ dist p.1 (FiniteKinkPorts.center (k, j)) := hd.ge
  let o : FiniteKinkPorts.Outside n :=
    (⟨p.1, ThreeStageSmoothAtlas.outside_mem hd' h.2.1⟩, ⟨p.2, mem_closedBall_zero_iff.mpr h.2.2⟩)
  refine ⟨o, ?_, ?_⟩
  · change p = parentCoord sign k (q + jLift j)
    dsimp [p]
    rw [hp, jDisk_jOut]
  · exact cdisk_out sign (k, j) ⟨_, h⟩ hd'

/-- The pinned outside formula, including both junction endpoints. -/
theorem pieceMap_outside_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (P : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hd : 0 < regDepth P.lam (-q.1.im) q.2) (hlo : 1 / 2 ≤ q.1.re) (hhi : q.1.re ≤ 1) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q ∧
      pieceMap P N q = FiniteKinkPlumbing.outsideInclusion sign o := by
  have hu : |q.2.re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le (P.small.trans (by norm_num)))
  by_cases he0 : q.1.re = 1 / 2
  · have hx : jSide true * (q.1.re - jTau true) = 0 := by simp [jTau, he0]
    obtain ⟨h, hg⟩ := pieceMap_cone_formula P N true q hq hd (by rw [hx]) (by rw [hx]; exact P.η_pos)
    obtain ⟨o, ho, hc⟩ := cone_endpoint_outside P true q (by simpa [jTau] using he0) hu h
    have hlift : jLift true = 0 := rfl
    exact ⟨o, by simpa only [hlift, add_zero] using ho, hg.trans hc⟩
  · by_cases he1 : q.1.re = 1
    · let q0 : ℂ × ℂ := (q.1 - 1, q.2)
      have hq0 : q0 ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε := by
        simpa [parentSide, SmoothStageLead.seamModel, q0] using hq
      have hre0 : q0.1.re = 0 := by simp [q0, he1]
      have hreg : 0 < regDepth P.lam (-q0.1.im) q0.2 := by simpa [q0] using hd
      have hx : jSide false * (q0.1.re - jTau false) = 0 := by simp [jTau, jSide, hre0]
      obtain ⟨h, hg⟩ := pieceMap_cone_formula P N false q0 hq0 hreg (by rw [hx]) (by rw [hx]; exact P.η_pos)
      obtain ⟨o, ho, hc⟩ := cone_endpoint_outside P false q0 (by simpa [jTau] using hre0) hu h
      have hp : pieceMap P N q = pieceMap P N q0 := by
        have hsum : (q0.1 + 1, q0.2) = q := by simp [q0]
        rw [← hsum, pieceMap_periodic]
      exact ⟨o, by simpa [jLift, q0] using ho, hp.trans (hg.trans hc)⟩
    · have ht0 : 1 / 2 < q.1.re := lt_of_le_of_ne hlo (Ne.symm he0)
      have ht1 : q.1.re < 1 := lt_of_le_of_ne hhi he1
      have hphase := phaseReduce_self q ⟨by linarith, ht1⟩
      have hcore : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) := by
        rintro ⟨hz, hζ⟩
        have hl := P.profile.2.1 _ hζ
        have he : regDepth P.lam (-q.1.im) q.2 = 0 := by simp [regDepth, hz, hl]
        linarith
      have hleft : ¬ q.1.re < P.η := by linarith [P.η_small]
      have hlocal : ¬ q.1.re ≤ 1 / 2 - P.η := by linarith [P.η_pos]
      have hright : ¬ q.1.re ≤ 1 / 2 := not_le.mpr ht0
      have hout := outside_mem sign k q ⟨hlo, hhi⟩
        ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le P.outside_width))
        ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans P.small))
        (by
          have hdepth := (neg_le_abs q.1.im).trans_lt hq.1.1
          have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
          norm_num [normalRadius]
          linarith [P.small]) hq.2
      refine ⟨Classical.choose hout, Classical.choose_spec hout, ?_⟩
      simp only [pieceMap, hphase, dite_eq_left hq, rawPoint, dite_eq_right hcore,
        dite_eq_right hleft, dite_eq_right hlocal, dite_eq_right hright]

end PCA2
end Poincare4D.ParentCollarLead
