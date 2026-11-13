import SBaseBlockChartsPlumbingChart
import SBaseBlockChartsRimFaces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 Compat)
open InteriorHalfSpace (E4)
open FiniteKinkPorts (Label center outerRadius bandRadius)
variable {n : ℕ}

theorem fullPort_eq_outside (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a)
    (o : FiniteKinkPorts.Outside n) (he : fullPortMap sign a p=FiniteKinkPlumbing.outsideInclusion sign o) : p.val=outsideCoords o := by
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [fullPortMap_out sign a p hd] at he
    exact congrArg outsideCoords ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he)
  · exact False.elim ((fullPortMap_in_ne_lower sign a p (not_le.mp hd) o) he)

theorem port_outside_transition (sign : Fin n → Bool) (a : Label n) {e e' : Chart sign}
    (A : FullPortCoordinates sign a e) (B : OutsideCoordinates sign e') :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)) := by
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y=B.G (A.F y) ∧ ContDiffAt ℝ ∞ (B.G ∘ A.F) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨p,hp,hxP⟩ := A.inverse _ hu.1
    obtain ⟨o,_,hxO⟩ := B.inverse _ (e'.map_source hu.2)
    have hx : e.symm ((𝓡∂ 4).symm y)=FiniteKinkPlumbing.outsideInclusion sign o :=
      (e'.left_inv hu.2).symm.trans hxO
    have hc : outsideCoords o=A.F y := by
      have hpc := fullPort_eq_outside sign a p o (hxP.symm.trans hx)
      exact hpc.symm.trans (hp.trans (congrArg A.F hyv))
    have hos : FiniteKinkPlumbing.outsideInclusion sign o∈e'.source := by rw [← hx];exact hu.2
    have hG := B.smooth_forward o hos
    rw [hc] at hG
    refine ⟨?_,hG.comp y (A.smooth_inverse y hu.1 hy.2)⟩
    change (e' (e.symm ((𝓡∂ 4).symm y))).val=_
    rw [hx,B.forward o hos,hc]
  have hs : ContDiffOn ℝ ∞ (B.G ∘ A.F) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem outside_port_transition (sign : Fin n → Bool) (a : Label n) {e e' : Chart sign}
    (A : OutsideCoordinates sign e) (B : FullPortCoordinates sign a e') :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)) := by
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y=B.G (A.F y) ∧ ContDiffAt ℝ ∞ (B.G ∘ A.F) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨o,ho,hxO⟩ := A.inverse _ hu.1
    obtain ⟨p,_,hxP⟩ := B.inverse _ (e'.map_source hu.2)
    have hx : e.symm ((𝓡∂ 4).symm y)=fullPortMap sign a p := (e'.left_inv hu.2).symm.trans hxP
    have hc : p.val=A.F y := by
      exact (fullPort_eq_outside sign a p o (hx.symm.trans hxO)).trans (ho.trans (congrArg A.F hyv))
    have hps : fullPortMap sign a p∈e'.source := by rw [← hx];exact hu.2
    have hG := B.smooth_forward p hps
    rw [hc] at hG
    refine ⟨?_,hG.comp y (A.smooth_inverse y hu.1 hy.2)⟩
    change (e' (e.symm ((𝓡∂ 4).symm y))).val=_
    rw [hx,B.forward p hps,hc]
  have hs : ContDiffOn ℝ ∞ (B.G ∘ A.F) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem port_outside_compat (sign : Fin n → Bool) (a : Label n) {e e' : Chart sign}
    (A : FullPortCoordinates sign a e) (B : OutsideCoordinates sign e') : Compat e e' := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨port_outside_transition sign a A B,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact outside_port_transition sign a B A

theorem plumbingBlock_ne_outside (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ) (u : plumbingDomain σ η)
    (o : FiniteKinkPorts.Outside n) : plumbingBlock sign k σ η α β u≠FiniteKinkPlumbing.outsideInclusion sign o := by
  apply ThreeStageSmoothAtlas.cell_ne_lower sign k (plumbingLocal sign k σ η α β u)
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

theorem plumbing_outside_disjoint (sign : Fin n → Bool) (k : Fin n) (σ η α β : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hη : 0<η) (e : Chart sign)
    (he : ∀ u∈e.target,∃ o : FiniteKinkPorts.Outside n,e.symm u=FiniteKinkPlumbing.outsideInclusion sign o) :
    Disjoint (plumbingChart sign k σ η α β hσ hη).source e.source := by
  rw [disjoint_left]
  intro x hx hx'
  rw [plumbingChart_source] at hx
  obtain ⟨u,hu⟩ := hx
  obtain ⟨o,ho⟩ := he _ (e.map_source hx')
  rw [e.left_inv hx'] at ho
  exact plumbingBlock_ne_outside sign k σ η α β u o (hu.trans ho)

theorem portChart_normal_compat (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (d : ℂ) (φ κ : ℝ) (hκ : κ<normalRadius) (e : Chart sign) (he : NormalChart sign d φ κ e) :
    Compat (portChart sign a c θ η hc hη0 hη) e :=
  port_outside_compat sign a (portCoordinates sign a c θ η hc hη0 hη)
    (normalOutsideCoordinates sign d φ κ hκ e he.1 he.2.1)

theorem portChart_outer_compat (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (κ α : ℝ) (hκ0 : 0<κ) (hκ : κ<1/16) :
    Compat (portChart sign a c θ η hc hη0 hη) (rootOuterChart sign κ α hκ0 hκ) :=
  port_outside_compat sign a (portCoordinates sign a c θ η hc hη0 hη) (rootOuterCoordinates sign κ α hκ0 hκ)

theorem portDiskMap_ne_outer (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (o : FiniteKinkPorts.Outside n) (hband : bandRadius n<‖(o.1:ℂ)‖) :
    portDiskMap sign a p≠FiniteKinkPlumbing.outsideInclusion sign o := by
  intro he
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [portDiskMap_out sign a p hd] at he
    have hq := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    have hn := congrArg (fun q : FiniteKinkPorts.Outside n => ‖(q.1:ℂ)‖) hq
    change ‖p.val.1‖=‖(o.1:ℂ)‖ at hn
    rw [← hn] at hband
    have ht := dist_triangle p.val.1 (center a) 0
    rw [dist_zero_right,dist_zero_right] at ht
    have hc := FiniteKinkPorts.norm_center_le a
    unfold bandRadius outerRadius at hband
    linarith [p.property.1]
  · exact (portDiskMap_in_ne_lower sign a p (not_le.mp hd) o) he

theorem portChart_rim_disjoint (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (κ α β : ℝ) (hκ0 : 0<κ) (hκ : κ<1/16) :
    Disjoint (portChart sign a c θ η hc hη0 hη).source (rootRimChart sign κ α β hκ0 hκ).source := by
  rw [disjoint_left]
  intro x hx hx'
  rw [portChart,chartFrom_source] at hx
  rw [rootRimChart,chartFrom_source] at hx'
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hx'
  exact portDiskMap_ne_outer sign a (portToClosed a c θ η hη u) (rimOutside n κ α β hκ v)
    (rimOutside_band κ α β hκ v) (hu.trans hv.symm)

theorem portChart_rim_compat (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (κ α β : ℝ) (hκ0 : 0<κ) (hκ : κ<1/16) :
    Compat (portChart sign a c θ η hc hη0 hη) (rootRimChart sign κ α β hκ0 hκ) :=
  SmoothStageLead.compat_of_disjoint (portChart_rim_disjoint sign a c θ η hc hη0 hη κ α β hκ0 hκ)

theorem portDiskMap_collision_label (sign : Fin n → Bool) (a b : Label n) (p : closedPortSource a) (q : closedPortSource b)
    (he : portDiskMap sign a p=portDiskMap sign b q) : a=b := by
  by_cases hp : portRadius≤dist p.val.1 (center a) <;> by_cases hq : portRadius≤dist q.val.1 (center b)
  · rw [portDiskMap_out sign a p hp,portDiskMap_out sign b q hq] at he
    have hh := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    have hb : p.val.1=q.val.1 := congrArg (fun o : FiniteKinkPorts.Outside n => (o.1:ℂ)) hh
    by_contra hab
    have hs := FiniteKinkPorts.center_separation a b hab
    have ht := dist_triangle (center a) p.val.1 (center b)
    rw [dist_comm (center a) p.val.1,hb] at ht
    have hp' := p.property.1
    rw [hb] at hp'
    linarith [hp',q.property.1]
  · rw [portDiskMap_out sign a p hp] at he
    exact False.elim ((portDiskMap_in_ne_lower sign b q (not_le.mp hq) _) he.symm)
  · rw [portDiskMap_out sign b q hq] at he
    exact False.elim ((portDiskMap_in_ne_lower sign a p (not_le.mp hp) _) he)
  · rw [portDiskMap_in sign a p (not_le.mp hp),portDiskMap_in sign b q (not_le.mp hq)] at he
    rcases a with ⟨k,s⟩
    rcases b with ⟨l,t⟩
    have hSig := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
    have hkl : k=l := congrArg Sigma.fst hSig
    subst l
    have hLoc := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective he
    have hCoord := congrArg (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (ThreeStageSmoothAtlas.homeo sign k q : Ambient)) hLoc
    simp only [Homeomorph.apply_symm_apply] at hCoord
    change ThreeStageSmoothAtlas.patchCoord sign (k,s) p=ThreeStageSmoothAtlas.patchCoord sign (k,t) q at hCoord
    cases s <;> cases t
    · rfl
    · have hn := congrArg (fun z : Ambient => ‖z.1‖) hCoord
      change ‖p.val.1-center (k,false)‖=‖KinkyPlumbing.planeTwist (sign k) q.val.2‖ at hn
      rw [ThreeStageSmoothAtlas.norm_planeTwist] at hn
      have hb : normalRadius<‖p.val.1-center (k,false)‖ := by simpa only [dist_eq_norm] using p.property.2.2
      linarith [q.property.2.1]
    · have hn := congrArg (fun z : Ambient => ‖z.2‖) hCoord
      change ‖KinkyPlumbing.planeTwist (sign k) (p.val.1-center (k,true))‖=‖q.val.2‖ at hn
      rw [ThreeStageSmoothAtlas.norm_planeTwist] at hn
      have hb : normalRadius<‖p.val.1-center (k,true)‖ := by simpa only [dist_eq_norm] using p.property.2.2
      linarith [q.property.2.1]
    · rfl

theorem portChart_different_disjoint (sign : Fin n → Bool) (a b : Label n) (hab : a≠b) (c d : ℂ) (θ φ η κ : ℝ)
    (hc : dist c (center a)=portRadius) (hd : dist d (center b)=portRadius)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<normalRadius) (hκ : κ<normalRadius) :
    Disjoint (portChart sign a c θ η hc hη0 hη).source (portChart sign b d φ κ hd hκ0 hκ).source := by
  rw [disjoint_left]
  intro x hx hx'
  rw [portChart,chartFrom_source] at hx hx'
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hx'
  exact hab (portDiskMap_collision_label sign a b (portToClosed a c θ η hη u) (portToClosed b d φ κ hκ v) (hu.trans hv.symm))

theorem portChart_all_compat (sign : Fin n → Bool) (a b : Label n) (c d : ℂ) (θ φ η κ : ℝ)
    (hc : dist c (center a)=portRadius) (hd : dist d (center b)=portRadius)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<normalRadius) (hκ : κ<normalRadius) :
    Compat (portChart sign a c θ η hc hη0 hη) (portChart sign b d φ κ hd hκ0 hκ) := by
  by_cases h : a=b
  · subst b;exact portChart_compat sign a c d θ φ η κ hc hd hη0 hκ0 hη hκ
  · exact SmoothStageLead.compat_of_disjoint (portChart_different_disjoint sign a b h c d θ φ η κ hc hd hη0 hκ0 hη hκ)

end Poincare4D.SBase
