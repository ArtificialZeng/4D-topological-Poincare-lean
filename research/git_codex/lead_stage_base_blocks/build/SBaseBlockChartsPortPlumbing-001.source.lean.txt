import SBaseBlockChartsCross
import SBaseBlockChartsPlumbingCompat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 Compat argNear)
open ThreeStageSmoothAtlas (collarRadius1 collarRadius2 collarRadialInv)
open InteriorHalfSpace (E4)
open FiniteKinkPorts (Label center)
variable {n : ℕ}

theorem plumbingGE_smooth_distinct (α β : ℝ) (z : Ambient) (hz1 : z.1≠0) (hz2 : z.2≠0)
    (ha : z.1*(Circle.exp (-α):ℂ)∈Complex.slitPlane) (hb : z.2*(Circle.exp (-β):ℂ)∈Complex.slitPlane)
    (hN : ‖z.1‖≠‖z.2‖) : ContDiffAt ℝ ∞ (plumbingGE α β) z := by
  have hρ1 : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.1‖) z := (contDiffAt_norm ℝ hz1).comp z contDiffAt_fst
  have hρ2 : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) z := (contDiffAt_norm ℝ hz2).comp z contDiffAt_snd
  let m := ‖z.1‖+‖z.2‖-2*normalRadius
  let s := ‖z.1‖-‖z.2‖
  have hne : m^2+3*s^2≠0 := by
    have hs : s≠0 := sub_ne_zero.mpr hN
    have hh : 0<s^2 := sq_pos_of_ne_zero hs
    nlinarith [sq_nonneg m]
  have hM := (hρ1.add hρ2).sub (contDiffAt_const (c := 2*normalRadius))
  have hS := hρ1.sub hρ2
  have hQ := ((hM.pow 2).add ((hS.pow 2).const_smul (3:ℝ))).sqrt hne
  have hA := (ThreeStageSmoothAtlas.cda_argAt α ha).comp z contDiffAt_fst
  have hB := (ThreeStageSmoothAtlas.cda_argAt β hb).comp z contDiffAt_snd
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact ((hM.const_smul (-2:ℝ)).add hQ).div_const 3
  · exact hS
  · exact hA.sub contDiffAt_const
  · exact hB.sub contDiffAt_const

theorem plumbing_fullPort_collision (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (u : plumbingDomain σ η) (p : fullPortSource (k,b))
    (he : plumbingBlock sign k σ η α β u=fullPortMap sign (k,b) p) :
    p.val=ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingCoord α β u)+(FiniteKinkPorts.center (k,b),0) ∧
    ThreeStageSmoothAtlas.patchCoord sign (k,b) p=plumbingCoord α β u := by
  by_cases hd : portRadius≤dist p.val.1 (FiniteKinkPorts.center (k,b))
  · rw [fullPortMap_out sign (k,b) p hd] at he
    exfalso
    apply ThreeStageSmoothAtlas.cell_ne_lower sign k (plumbingLocal sign k σ η α β u) ?_ ?_ _ he
    · change ‖(KinkyPlumbing.closedRealization (sign k) _ ((ThreeStageSmoothAtlas.homeo sign k).symm (plumbingCross σ η α β u))).1‖<portRadius
      rw [ThreeStageSmoothAtlas.realization_symm]
      change ‖(plumbingCoord α β u).1‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).1]
      exact u.property.2.2.2.2.2.1
    · change ‖(KinkyPlumbing.closedRealization (sign k) _ ((ThreeStageSmoothAtlas.homeo sign k).symm (plumbingCross σ η α β u))).2‖<portRadius
      rw [ThreeStageSmoothAtlas.realization_symm]
      change ‖(plumbingCoord α β u).2‖<portRadius
      rw [(plumbingCoord_norms σ η α β u).2]
      exact u.property.2.2.2.2.2.2.2
  · rw [fullPortMap_in sign (k,b) p (not_le.mp hd)] at he
    have hq := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective he
    have hr := congrArg (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (ThreeStageSmoothAtlas.homeo sign k q : Ambient)) hq
    dsimp only [plumbingLocal] at hr
    simp only [Homeomorph.apply_symm_apply] at hr
    change plumbingCoord α β u=ThreeStageSmoothAtlas.patchCoord sign (k,b) p at hr
    have hp := ThreeStageSmoothAtlas.diskPoint_patchCoord sign (k,b) p.val
    rw [← hr] at hp
    exact ⟨hp.symm,hr.symm⟩

theorem plumbingFE_sigma_smooth (α β : ℝ) (y : E4) (hy : y 1≠0) : ContDiffAt ℝ ∞ (plumbingFE α β) y := by
  have h0 : ContDiffAt ℝ ∞ (fun y : E4 => y 0) y := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y 1) y := by fun_prop
  have hQ : ContDiffAt ℝ ∞ (fun y : E4 => Real.sqrt ((y 1)^2+(y 0)^2)) y := by
    simpa only [add_comm] using ThreeStageSmoothAtlas.cda_sqrt_sum h1 h0 hy
  have hr1 : ContDiffAt ℝ ∞ (fun y : E4 => collarRadius1 (y 0) (y 1)) y :=
    (contDiffAt_const.add ((h1.add hQ).div_const 2)).sub h0
  have hr2 : ContDiffAt ℝ ∞ (fun y : E4 => collarRadius2 (y 0) (y 1)) y :=
    (contDiffAt_const.add ((h1.neg.add hQ).div_const 2)).sub h0
  have hc := ThreeStageSmoothAtlas.contDiff_expI
  unfold plumbingFE
  fun_prop

theorem plumbing_norm_difference (σ η α β : ℝ) (u : plumbingDomain σ η) :
    ‖(plumbingCoord α β u).1‖-‖(plumbingCoord α β u).2‖=u.val.val 1 := by
  rw [(plumbingCoord_norms σ η α β u).1,(plumbingCoord_norms σ η α β u).2]
  unfold collarRadius1 collarRadius2
  ring

theorem plumbing_sigma_ne_of_annulus (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (u : plumbingDomain σ η) (p : fullPortSource (k,b))
    (hAnn : normalRadius<dist p.val.1 (center (k,b)))
    (he : ThreeStageSmoothAtlas.patchCoord sign (k,b) p=plumbingCoord α β u) : u.val.val 1≠0 := by
  have hN := congrArg (fun z : Ambient => ‖z.1‖-‖z.2‖) he
  rw [plumbing_norm_difference σ η α β u] at hN
  have hnorm := p.property.2
  rw [dist_eq_norm] at hAnn
  cases b
  · change ‖p.val.1-center (k,false)‖-‖p.val.2‖=u.val.val 1 at hN
    intro h
    rw [h] at hN
    linarith
  · change ‖KinkyPlumbing.planeTwist (sign k) p.val.2‖-‖KinkyPlumbing.planeTwist (sign k) (p.val.1-center (k,true))‖=u.val.val 1 at hN
    rw [ThreeStageSmoothAtlas.norm_planeTwist,ThreeStageSmoothAtlas.norm_planeTwist] at hN
    intro h
    rw [h] at hN
    linarith

theorem port_full_annulus (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center a)=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius)
    (p : fullPortSource a) (hp : fullPortMap sign a p∈(portChart sign a c θ κ hc hκ0 hκ).source) :
    normalRadius<dist p.val.1 (center a) := by
  have hv := (portChart sign a c θ κ hc hκ0 hκ).map_source hp
  rw [(portChart_topology sign a c θ κ hc hκ0 hκ).1] at hv
  have he := fullPort_inverse_info sign a _ _ (portCoordinates sign a c θ κ hc hκ0 hκ).inverse p hp
  rw [he]
  exact hv.2.2.1

def plumbingPortTransition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (α β θ : ℝ) (y : E4) : E4 :=
  normalG θ (ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingFE α β y)+(center (k,b),0))
def portPlumbingTransition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (α β θ : ℝ) (y : E4) : E4 :=
  plumbingGE α β (ThreeStageSmoothAtlas.patchCoord sign (k,b) (normalF θ y))

theorem plumbing_port_transition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center (k,b))=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ portChart sign (k,b) c θ κ hc hκ0 hκ) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ portChart sign (k,b) c θ κ hc hκ0 hκ).source ∩ range (𝓡∂ 4)) := by
  let e := plumbingChart sign k σ η α β hσ hη
  let P := portChart sign (k,b) c θ κ hc hκ0 hκ
  let A := portCoordinates sign (k,b) c θ κ hc hκ0 hκ
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ P).source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (e.symm ≫ₕ P) ∘ (𝓡∂ 4).symm) y=plumbingPortTransition sign k b α β θ y ∧
      ContDiffAt ℝ ∞ (plumbingPortTransition sign k b α β θ) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    let u : plumbingDomain σ η := ⟨(𝓡∂ 4).symm y,by rw [← (plumbingChart_topology sign k σ η α β hσ hη).1];exact hu.1⟩
    have huval : u.val.val=y := hyv
    have hex : e.symm ((𝓡∂ 4).symm y)=plumbingBlock sign k σ η α β u := plumbingChart_symm sign k σ η α β hσ hη u
    have hps := hu.2
    change e.symm ((𝓡∂ 4).symm y)∈P.source at hps
    rw [hex] at hps
    obtain ⟨p,_,hp⟩ := A.inverse _ (P.map_source hps)
    have hep : plumbingBlock sign k σ η α β u=fullPortMap sign (k,b) p := (P.left_inv hps).symm.trans hp
    have hpS : fullPortMap sign (k,b) p∈P.source := by rw [← hep];exact hps
    have hcol := plumbing_fullPort_collision sign k b σ η α β u p hep
    have hsigma := plumbing_sigma_ne_of_annulus sign k b σ η α β u p
      (port_full_annulus sign (k,b) c θ κ hc hκ0 hκ p hpS) hcol.2
    have hG := A.smooth_forward p hpS
    change ContDiffAt ℝ ∞ (normalG θ) p.val at hG
    rw [hcol.1] at hG
    change ContDiffAt ℝ ∞ (normalG θ) (ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingFE α β u.val.val)+(center (k,b),0)) at hG
    rw [huval] at hG hsigma
    have hL : ContDiff ℝ ∞ (fun z : Ambient => ThreeStageSmoothAtlas.portMap sign (k,b) z+(center (k,b),0)) :=
      (ThreeStageSmoothAtlas.portMap sign (k,b)).contDiff.add contDiff_const
    refine ⟨?_,hG.comp y (hL.contDiffAt.comp y (plumbingFE_sigma_smooth α β y hsigma))⟩
    change (P (e.symm ((𝓡∂ 4).symm y))).val=_
    rw [hex,hep,A.forward p hpS,hcol.1]
    change normalG θ (ThreeStageSmoothAtlas.portMap sign (k,b) (plumbingFE α β u.val.val)+(center (k,b),0))=_
    rw [huval]
    rfl
  have hs : ContDiffOn ℝ ∞ (plumbingPortTransition sign k b α β θ) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem port_plumbing_transition (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center (k,b))=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((portChart sign (k,b) c θ κ hc hκ0 hκ).symm ≫ₕ plumbingChart sign k σ η α β hσ hη) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((portChart sign (k,b) c θ κ hc hκ0 hκ).symm ≫ₕ plumbingChart sign k σ η α β hσ hη).source ∩ range (𝓡∂ 4)) := by
  let e := plumbingChart sign k σ η α β hσ hη
  let P := portChart sign (k,b) c θ κ hc hκ0 hκ
  let A := portCoordinates sign (k,b) c θ κ hc hκ0 hκ
  let S := (𝓡∂ 4).symm ⁻¹' (P.symm ≫ₕ e).source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (P.symm ≫ₕ e) ∘ (𝓡∂ 4).symm) y=portPlumbingTransition sign k b α β θ y ∧
      ContDiffAt ℝ ∞ (portPlumbingTransition sign k b α β θ) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨p,hp,hx⟩ := A.inverse _ hu.1
    have hpraw : p.val=normalF θ y := hp.trans (congrArg (normalF θ) hyv)
    have hs := hu.2
    change P.symm ((𝓡∂ 4).symm y)∈e.source at hs
    rw [hx,plumbingChart_source] at hs
    obtain ⟨v,hv⟩ := hs
    have hpS : fullPortMap sign (k,b) p∈P.source := by rw [← hx];exact P.map_target hu.1
    have hcol := plumbing_fullPort_collision sign k b σ η α β v p hv
    have hsigma := plumbing_sigma_ne_of_annulus sign k b σ η α β v p
      (port_full_annulus sign (k,b) c θ κ hc hκ0 hκ p hpS) hcol.2
    have hRaw : ThreeStageSmoothAtlas.patchCoord sign (k,b) (normalF θ y)=plumbingCoord α β v := by rw [← hpraw];exact hcol.2
    have hVal : portPlumbingTransition sign k b α β θ y=v.val.val := by
      unfold portPlumbingTransition
      rw [hRaw]
      exact plumbingGE_FE σ η α β v
    refine ⟨?_,?_⟩
    · change (e (P.symm ((𝓡∂ 4).symm y))).val=_
      rw [hx,← hv,plumbingChart_apply]
      exact hVal.symm
    · have hz1 : (plumbingCoord α β v).1≠0 := norm_pos_iff.mp (by rw [(plumbingCoord_norms σ η α β v).1];exact v.property.2.2.2.2.1)
      have hz2 : (plumbingCoord α β v).2≠0 := norm_pos_iff.mp (by rw [(plumbingCoord_norms σ η α β v).2];exact v.property.2.2.2.2.2.2.1)
      have ha : (plumbingCoord α β v).1*(Circle.exp (-α):ℂ)∈Complex.slitPlane := polar_slit v.property.2.2.2.2.1 (by simpa using v.property.2.2.1)
      have hb : (plumbingCoord α β v).2*(Circle.exp (-β):ℂ)∈Complex.slitPlane := polar_slit v.property.2.2.2.2.2.2.1 (by simpa using v.property.2.2.2.1)
      have hN : ‖(plumbingCoord α β v).1‖≠‖(plumbingCoord α β v).2‖ := by
        intro heq
        have h := plumbing_norm_difference σ η α β v
        rw [heq,sub_self] at h
        exact hsigma h.symm
      have hG := plumbingGE_smooth_distinct α β (plumbingCoord α β v) hz1 hz2 ha hb hN
      rw [← hRaw] at hG
      have hP : ContDiff ℝ ∞ (ThreeStageSmoothAtlas.patchCoord sign (k,b)) := by unfold ThreeStageSmoothAtlas.patchCoord;fun_prop
      exact hG.comp y (hP.contDiffAt.comp y (A.smooth_inverse y hu.1 hy.2))
  have hs : ContDiffOn ℝ ∞ (portPlumbingTransition sign k b α β θ) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem plumbingChart_port_same_compat (sign : Fin n → Bool) (k : Fin n) (b : Bool) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center (k,b))=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius) :
    Compat (plumbingChart sign k σ η α β hσ hη) (portChart sign (k,b) c θ κ hc hκ0 hκ) := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨plumbing_port_transition sign k b σ η α β hσ hη c θ κ hc hκ0 hκ,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact port_plumbing_transition sign k b σ η α β hσ hη c θ κ hc hκ0 hκ

theorem plumbing_port_other_disjoint (sign : Fin n → Bool) (k : Fin n) (a : Label n) (hka : k≠a.1) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center a)=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius) :
    Disjoint (plumbingChart sign k σ η α β hσ hη).source (portChart sign a c θ κ hc hκ0 hκ).source := by
  rw [disjoint_left]
  intro x hx hx'
  rw [plumbingChart_source] at hx
  rw [portChart,chartFrom_source] at hx'
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hx'
  let p := portToClosed a c θ κ hκ v
  have he : plumbingBlock sign k σ η α β u=portDiskMap sign a p := hu.trans hv.symm
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [portDiskMap_out sign a p hd] at he
    exact plumbingBlock_ne_outside sign k σ η α β u _ he
  · rw [portDiskMap_in sign a p (not_le.mp hd)] at he
    have hSig := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
    exact hka (congrArg Sigma.fst hSig)

theorem plumbingChart_port_compat (sign : Fin n → Bool) (k : Fin n) (a : Label n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (c : ℂ) (θ κ : ℝ)
    (hc : dist c (center a)=portRadius) (hκ0 : 0<κ) (hκ : κ<normalRadius) :
    Compat (plumbingChart sign k σ η α β hσ hη) (portChart sign a c θ κ hc hκ0 hκ) := by
  rcases a with ⟨l,b⟩
  by_cases h : k=l
  · subst l;exact plumbingChart_port_same_compat sign k b σ η α β hσ hη c θ κ hc hκ0 hκ
  · exact SmoothStageLead.compat_of_disjoint (plumbing_port_other_disjoint sign k (l,b) h σ η α β hσ hη c θ κ hc hκ0 hκ)

end Poincare4D.SBase
