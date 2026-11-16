import PCA2OutsideBox9

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

theorem parent_box_abs {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (habs : |q.1.re-jTau j| < T.coordinates.η) :
    q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η := by
  refine ⟨habs,hq.1.1.trans_le ?_,hq.1.2.1.trans T.disk_lt,?_⟩
  · have hε : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
    linarith [T.coordinates.η_pos]
  · by_cases hneg : q.1.im < 0
    · exact Or.inl hneg
    · exact Or.inr (lt_of_not_ge (fun h => hc ⟨le_antisymm hq.2 (le_of_not_gt hneg),h⟩))

/-- The block-valued outside formula is exactly the port chart on the outside half-box. -/
theorem outside_piece_cdisk {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (r : ℂ × ℂ)
    (hr : r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hd : 0 < regDepth T.coordinates.lam (-r.1.im) r.2)
    (habs : |r.1.re-jTau j| < T.coordinates.η)
    (hs : jSide j*(r.1.re-jTau j) ≤ 0) :
    ∃ hm : jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jOut (sign k) j r) ∈ cReg (k,j),
      pieceMap T.coordinates N (r+jLift j) = cdisk sign (k,j) ⟨_,hm⟩ := by
  have hmem := outside_box_disk_mem T j r hr habs hs
  have hr' : r+jLift j ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε := by
    cases j <;> simpa [parentSide,SmoothStageLead.seamModel,jLift] using hr
  have hd' : 0 < regDepth T.coordinates.lam (-(r+jLift j).1.im) (r+jLift j).2 := by
    cases j <;> simpa [jLift] using hd
  have ht : (r+jLift j).1.re ∈ Icc (1/2 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp habs
    have hη := T.coordinates.η_small
    cases j <;> simp [jLift,jTau,jSide] at hs hl hu ⊢ <;> constructor <;> linarith
  obtain ⟨o,ho,hG⟩ := pieceMap_outside_formula T.coordinates N (r+jLift j) hr' hd' ht.1 ht.2
  let p : cReg (k,j) := ⟨jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jOut (sign k) j r),hmem⟩
  have hp : (p : Ambient) = ((o.1 : ℂ),(o.2 : ℂ)) := (jDisk_jOut sign k j r).trans ho.symm
  have hdo : portRadius ≤ dist (o.1 : ℂ) (FiniteKinkPorts.center (k,j)) := by
    apply le_of_not_gt
    intro h
    exact o.1.2.2 (mem_iUnion.mpr ⟨(k,j),mem_ball.mpr h⟩)
  have hdp : portRadius ≤ dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) := by
    rw [congrArg Prod.fst hp]
    exact hdo
  refine ⟨hmem,?_⟩
  change pieceMap T.coordinates N (r+jLift j) = cdisk sign (k,j) p
  rw [hG,cdisk_out sign (k,j) p hdp]
  congr 1
  apply Prod.ext <;> apply Subtype.ext
  · exact (congrArg Prod.fst hp).symm
  · exact (congrArg Prod.snd hp).symm

/-- Common-box cone/outside equality identifies the port-lifted source points by the certificate. -/
theorem common_box_cone_outside_eq {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q r : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hr : r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(r.1.im = 0 ∧ ‖r.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (habs : |r.1.re-jTau j| < T.coordinates.η) (hs : jSide j*(r.1.re-jTau j) ≤ 0)
    (he : pieceMap T.coordinates N q = pieceMap T.coordinates N (r+jLift j)) : q = r := by
  obtain ⟨h,hG⟩ := pieceMap_cone_formula T.coordinates N j q hq
    (parent_noncore_depth T.coordinates q hq hc) hlo hhi
  obtain ⟨h',hG'⟩ := outside_piece_cdisk T N j r hr
    (parent_noncore_depth T.coordinates r hr hc') habs hs
  have hdisk := congrArg Subtype.val ((cdisk_injective sign (k,j)) (hG.symm.trans (he.trans hG')))
  have hp := jDisk_injOn (sign k) (FiniteKinkPorts.center (k,j))
    (cone_angles_produced T j q hq hlo hhi) (outside_box_polarOK T j r hr habs hs) hdisk
  rw [← jPolarR2_outside (sign k) j T.coordinates.lam T.coordinates.η r hs] at hp
  exact (T.small.data.good j).2.1 ⟨parent_cone_box T j q hq hc hlo hhi,hq.2⟩
    ⟨parent_box_abs T j r hr hc' habs,hr.2⟩ hp

/-- On fundamental phases a common-box cone/outside pair is genuinely disjoint. -/
theorem cone_outside_near_ne {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q o : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (ho : o ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(o.1.im = 0 ∧ ‖o.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (ht : o.1.re ∈ Ioo (1/2 : ℝ) 1)
    (habs : |(o-jLift j).1.re-jTau j| < T.coordinates.η) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N o := by
  let r := o-jLift j
  have hr : r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε := by
    cases j <;> simpa [r,parentSide,SmoothStageLead.seamModel,jLift] using ho
  have hcr : ¬(r.1.im = 0 ∧ ‖r.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) := by
    cases j <;> simpa [r,jLift] using hc'
  have hs : jSide j*(r.1.re-jTau j) ≤ 0 := by
    cases j <;> simp [r,jLift,jSide,jTau] <;> linarith [ht.1,ht.2]
  intro he
  have he' : pieceMap T.coordinates N q = pieceMap T.coordinates N (r+jLift j) := by
    simpa only [r,sub_add_cancel] using he
  have hh := common_box_cone_outside_eq T N j q r hq hr hc hcr hlo hhi habs hs he'
  have hreal := congrArg (fun p : ℂ × ℂ => p.1.re) hh
  cases j <;> simp [r,jLift,jSide,jTau] at hlo hreal <;> linarith [ht.1,ht.2]

end Poincare4D.ParentCollarLead.PCA2
