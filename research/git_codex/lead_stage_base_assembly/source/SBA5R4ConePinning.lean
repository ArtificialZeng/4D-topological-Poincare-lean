import SBA5R4OutsideStrict
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem cdisk_fullPortRep (a : FiniteKinkPorts.Label n) (p : cReg a) :
    SBase.FullPortRep sign a p.val (cdisk sign a p) := by
  refine ⟨⟨p.val,⟨p.property.2.1,p.property.2.2⟩⟩,rfl,?_⟩
  unfold cdisk SBase.fullPortMap
  split_ifs <;> rfl

theorem outsideRep_fullPort (a : FiniteKinkPorts.Label n) (y : Ambient) (x : SBase.Block sign)
    (hrep : SBase.OutsideRep sign y x) (hd : dist y.1 (FiniteKinkPorts.center a) < 1/2) :
    SBase.FullPortRep sign a y x := by
  obtain ⟨o,ho,hx⟩ := hrep
  subst y
  have hge : portRadius ≤ dist (o.1 : ℂ) (FiniteKinkPorts.center a) := by
    by_contra h
    exact o.1.property.2 (mem_iUnion.mpr ⟨a,not_le.mp h⟩)
  let p : SBase.fullPortSource a := ⟨SBase.outsideCoords o,hd,mem_closedBall_zero_iff.mp o.2.property⟩
  refine ⟨p,rfl,?_⟩
  rw [SBase.fullPortMap_out sign a p hge]
  exact hx

theorem parent_junction_outside_rep (P : ParentCollarR2 sign k N) (j : Bool) (r : Ambient)
    (hr : r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hphase : |r.1.re-jTau j| < P.η₀) (hout : jSide j * (r.1.re-jTau j) ≤ 0) :
    SBase.OutsideRep sign (jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j P.lam P.η₀ r)) (P.G r) := by
  let r' := r+jLift j
  have hside : r' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε := by
    cases j <;> simpa [r',jLift,parentSide,SmoothStageLead.seamModel] using
      (show r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε from ⟨hr.1,RevPC.parentPiece_im hr⟩)
  have hmem : r' ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε := by
    cases j <;> simpa [r',jLift,parentPiece,SmoothStageLead.seamModel] using hr
  have hl : (1/2 : ℝ) ≤ r'.1.re := by
    cases j <;> simp [r',jLift,jSide,jTau] at hout hphase ⊢ <;>
      have hs := P.η₀_small <;> linarith [(abs_lt.mp hphase).1,(abs_lt.mp hphase).2]
  have hu : r'.1.re ≤ 1 := by
    cases j <;> simp [r',jLift,jSide,jTau] at hout hphase ⊢ <;>
      have hs := P.η₀_small <;> linarith [(abs_lt.mp hphase).1,(abs_lt.mp hphase).2]
  obtain ⟨o,ho,hg⟩ := P.outside_formula r' hside (parent_regular P hmem) hl hu
  have hperiod : P.G r' = P.G r := by
    cases j
    · change P.G (r.1+1,r.2+0) = P.G r
      simpa only [add_zero] using P.periodic r ⟨hr.1,RevPC.parentPiece_im hr⟩
    · change P.G (r.1+0,r.2+0) = P.G r
      simp
  refine ⟨o,?_,?_⟩
  · rw [polar_outside_agreement _ _ _ _ _ hout,jDisk_jOut]
    exact ho
  · exact hperiod.symm.trans hg

theorem cone_neighborhood_fullPort (P : ParentCollarR2 sign k N) (hP : ParentJunctionCertified P)
    (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hl : 0 ≤ jSide j * (q.1.re-jTau j))
    (hu : jSide j * (q.1.re-jTau j) < P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      SBase.FullPortRep sign (k,j)
        (jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jPolarR2 (sign k) j P.lam P.η₀ r)) (P.G r) := by
  have habs : |q.1.re-jTau j| < P.η₀ := by
    cases j <;> simp [jSide,jTau] at hl hu ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨ρ,hρ,_,hc⟩ := hP
  have hbox := parent_in_junctionBox P hρ hq j habs
  have hs := (hc j).1.contDiffAt ((junctionBox_isOpen j _ _ _).mem_nhds hbox)
  have hphys := (contDiff_jDisk (sign k) (FiniteKinkPorts.center (k,j))).contDiffAt.comp q hs
  obtain ⟨hreg,hg⟩ := P.cone_formula j q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hu
  have hn : ∀ᶠ r : Ambient in 𝓝 q,
      dist (jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jPolarR2 (sign k) j P.lam P.η₀ r)).1
        (FiniteKinkPorts.center (k,j)) < 1/2 :=
    (hphys.continuousAt.fst.dist continuousAt_const).eventually (isOpen_Iio.mem_nhds hreg.2.1)
  have hphase : ∀ᶠ r : Ambient in 𝓝 q, |r.1.re-jTau j| < P.η₀ :=
    ((Complex.continuous_re.comp continuous_fst).continuousAt.sub continuousAt_const).abs.eventually
      (isOpen_Iio.mem_nhds habs)
  filter_upwards [hn,hphase] with r hd hp hr
  by_cases hcone : 0 ≤ jSide j * (r.1.re-jTau j)
  · have hlt : jSide j * (r.1.re-jTau j) < P.η₀ := by
      cases j <;> simp [jSide,jTau] at hp ⊢ <;> linarith [(abs_lt.mp hp).1,(abs_lt.mp hp).2]
    obtain ⟨hreg,hg⟩ := P.cone_formula j r ⟨hr.1,RevPC.parentPiece_im hr⟩ (parent_regular P hr) hcone hlt
    rw [hg]
    exact cdisk_fullPortRep (k,j) ⟨_,hreg⟩
  · exact outsideRep_fullPort (k,j) _ _
      (parent_junction_outside_rep P j r hr hp (le_of_not_ge hcone)) hd
end Poincare4D.SBA5.R4
