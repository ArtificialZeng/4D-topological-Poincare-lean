import CLRPositiveOrder

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
open PCA2

theorem positive_cone_ne_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hlo' : T.coordinates.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-T.coordinates.η)
    (hn : sign k = false) :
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
    have hord := CLR.positive_cone_order T j q hq hlo hhi (parent_noncore_depth T.coordinates q hq hc) hn
    change positiveLocalPhase j y = q'.1.re at hp
    change jSide j*(positiveLocalPhase j y-jTau j) < T.coordinates.η at hord
    rw [hp] at hord
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hord
    all_goals linarith


end Poincare4D.ParentCollarLead.CLR
