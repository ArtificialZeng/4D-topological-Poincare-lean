import PCA2ConeOrder
import PCA2ReadoutLocalRegion

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

def positivePhaseReadout (x : Ambient) : ℝ := 2*(gap-(‖x.1‖-‖x.2‖))

theorem positivePhaseReadout_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) (hn : sign k = false) :
    positivePhaseReadout (collarRealR (sign k) C.lam (toCollar q)) = q.1.re := by
  have hh := congrArg (fun c : ℝ × ℝ × ℝ × ℝ => 2*(gap-c.2.1)) (localPolarReadout_left C q hq)
  change positivePhaseReadout (collarRealR (sign k) C.lam (toCollar q)) =
    2*(gap-(collarCoordR (sign k) C.lam (toCollar q)).2.1) at hh
  rw [hh]
  simp [collarCoordR,toCollar,collarBase,collarAngle,hn,lineMap_real,leftParameter,rightParameter,
    gap,normalRadius,portRadius]
  ring

theorem positivePhaseReadout_port {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (y : ℂ × ℂ)
    (hb : 0 < y.1.re) (hn : 0 < y.1.im) :
    positivePhaseReadout (patchCoord sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y)) =
      positiveLocalPhase j y := by
  cases j <;> simp [positivePhaseReadout,positiveLocalPhase,patchCoord,portMap,jDisk,
    KinkyPlumbing.signedSwap_apply,norm_planeTwist,norm_smul,Real.norm_eq_abs,norm_expI,
    abs_of_pos hb,abs_of_pos hn]

/-- Actual positive-sign cone/local exclusion in the part where the cone blend weight is zero. -/
theorem positive_zero_weight_cone_ne_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hlo' : T.coordinates.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-T.coordinates.η)
    (hn : sign k = false) (hw : jWeightR j T.coordinates.lam q = 0) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  obtain ⟨hm,he⟩ := pieceMap_cone_formula T.coordinates N j q hq
    (parent_noncore_depth T.coordinates q hq hc) hlo hhi
  obtain ⟨hm',he'⟩ := pieceMap_local_formula T.coordinates N q' hq'
    (parent_noncore_depth T.coordinates q' hq' hc') hlo' hhi'
  intro heq
  have hh := he.symm.trans (heq.trans he')
  let y := jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q
  let p : cReg (k,j) := ⟨jDisk (sign k) (FiniteKinkPorts.center (k,j)) y,hm⟩
  have hcd : cdisk sign (k,j) p = localPoint sign k T.coordinates.lam q' hm' := hh
  by_cases hout : portRadius ≤ dist (p : Ambient).1 (FiniteKinkPorts.center (k,j))
  · rw [cdisk_out sign (k,j) p hout] at hcd
    exact local_point_ne_outside T.coordinates q' hq' hlo' hhi' hm' _ hcd.symm
  · rw [cdisk_le sign (k,j) p (lt_of_not_ge hout).le] at hcd
    have hs := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective hcd
    have hr := congrArg (fun x => KinkyPlumbing.closedRealization (sign k)
      (by norm_num : normalRadius ≤ portRadius) x) hs
    rw [realization_symm,realization_symm] at hr
    have hp := congrArg positivePhaseReadout hr
    have hOK := cone_angles_produced T j q hq hlo hhi
    have hb : 0 < y.1.re := (by norm_num [normalRadius] : (0 : ℝ) < normalRadius).trans hOK.1
    rw [positivePhaseReadout_port sign k j y hb hOK.2.2.1,
      positivePhaseReadout_local T.coordinates q' hq' hn] at hp
    have hord := positive_zero_weight_order T j q hq hlo hhi hn hw
    change positiveLocalPhase j y = q'.1.re at hp
    change jSide j*(positiveLocalPhase j y-jTau j) < T.coordinates.η at hord
    rw [hp] at hord
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hord
    all_goals linarith

end Poincare4D.ParentCollarLead.PCA2
