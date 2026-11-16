import CLRLowering

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
namespace CLR
open PCA2

theorem negative_zero_cone_ne_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hlo' : T.coordinates.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-T.coordinates.η)
    (hn : sign k = true) (hw : jWeightR j T.coordinates.lam q = 0) :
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
    have hOK := cone_angles_produced T j q hq hlo hhi
    have hy : jPolarOK true y := by
      dsimp [y]
      simpa only [hn] using hOK
    change patchCoord sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y) =
      collarRealR (sign k) T.coordinates.lam (toCollar q') at hr
    have hr' : patchCoord sign (k,j) (jDisk true (FiniteKinkPorts.center (k,j)) y) =
        collarRealR true T.coordinates.lam (toCollar q') := by simpa only [hn] using hr
    have hpol := negative_polar_recovery T.coordinates j q' y hq' hn hy hr'
    change jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q = jLocalR true j T.coordinates.lam q' at hpol
    simp only [hn,jPolarR2,hw,zero_smul,add_zero] at hpol
    have hphase := lowering_phase_bound T.coordinates j q q' hq hq' hpol
    have hcut := cutGap_le_edge T j q hq hlo hhi
    have hlower : T.coordinates.η-jSide j*(q.1.re-jTau j) ≤ |q.1.re-q'.1.re| := by
      cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero]
      · linarith [neg_le_abs (q.1.re-q'.1.re)]
      · linarith [le_abs_self (q.1.re-q'.1.re)]
    linarith only [hphase,hcut,hlower,hhi]

theorem remaining_case_prepared {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : ConeLocalRemainingCase T N := by
  intro j q q' hq hq' hc hc' hcone hlocal _
  obtain ⟨hlo,hhi⟩ := hcone
  obtain ⟨hlo',hhi'⟩ := hlocal
  cases hn : sign k
  · exact positive_cone_ne_local T N j q q' hq hq' hc hc' hlo hhi hlo' hhi' hn
  · by_cases hw : jWeightR j T.coordinates.lam q = 0
    · exact negative_zero_cone_ne_local T N j q q' hq hq' hc hc' hlo hhi hlo' hhi' hn hw
    · exact negative_active_cone_ne_local T N j q q' hq hq' hc hc' hlo hhi hlo' hhi' hn hw

end CLR

/-- The requested cone/local remaining-case field for every actual chosen tube. -/
theorem coneLocalRemainingCase_holds (hJ : junctionSmallTarget) {n : ℕ}
    (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k ε₀ hε₀) N :=
  CLR.remaining_case_prepared (PCA2.chosenTube hJ sign k ε₀ hε₀) N

end Poincare4D.ParentCollarLead
