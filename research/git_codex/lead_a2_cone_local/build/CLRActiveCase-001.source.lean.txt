import CLRNegativeOrder

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open BoundaryPeriodicLocal (gap)
open PCA2

def radialReadout (j : Bool) (x : Ambient) : ℝ := jSide j*(‖x.1‖-‖x.2‖)

theorem radialReadout_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    radialReadout j (collarRealR (sign k) C.lam (toCollar q)) =
      jSide j*(regBase (sign k) C.lam q).1 := by
  have hh := congrArg (fun c : ℝ × ℝ × ℝ × ℝ => jSide j*c.2.1) (localPolarReadout_left C q hq)
  change radialReadout j (collarRealR (sign k) C.lam (toCollar q)) =
    jSide j*(collarCoordR (sign k) C.lam (toCollar q)).2.1 at hh
  simpa only [collarCoordR,toCollar,regBase,collarAngle] using hh

theorem radialReadout_port {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (y : ℂ × ℂ)
    (hb : 0 < y.1.re) (hn : 0 < y.1.im) :
    radialReadout j (patchCoord sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y)) =
      y.1.re-y.1.im := by
  cases j <;> simp [radialReadout,jSide,patchCoord,portMap,jDisk,
    KinkyPlumbing.signedSwap_apply,norm_planeTwist,norm_smul,Real.norm_eq_abs,norm_expI,
    abs_of_pos hb,abs_of_pos hn]

theorem negative_active_cone_ne_local {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hlo' : T.coordinates.η ≤ q'.1.re) (hhi' : q'.1.re ≤ 1/2-T.coordinates.η)
    (hn : sign k = true) (hw : jWeightR j T.coordinates.lam q ≠ 0) :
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
    have hp := congrArg (radialReadout j) hr
    have hOK := cone_angles_produced T j q hq hlo hhi
    have hb : 0 < y.1.re := (by norm_num [normalRadius] : (0 : ℝ) < normalRadius).trans hOK.1
    rw [radialReadout_port sign k j y hb hOK.2.2.1,
      radialReadout_local T.coordinates j q' hq'] at hp
    have hcone : gap-T.coordinates.η/2 < y.1.re-y.1.im := by
      dsimp [y]
      rw [hn]
      exact negative_active_order T j q hq hlo hhi
        (parent_noncore_depth T.coordinates q hq hc) hw hn
    have hlocal : jSide j*(regBase (sign k) T.coordinates.lam q').1 < gap-T.coordinates.η := by
      rw [hn]
      have hh := negative_local_margin T q' hq' hlo' hhi'
      calc
        _ ≤ |(regBase true T.coordinates.lam q').1| := by
          cases j <;> simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
          · exact le_abs_self _
          · exact neg_le_abs _
        _ < _ := hh
    change y.1.re-y.1.im = jSide j*(regBase (sign k) T.coordinates.lam q').1 at hp
    linarith [T.coordinates.η_pos]

end Poincare4D.ParentCollarLead.CLR
