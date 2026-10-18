import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorHoleSquare
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideCutSource

/-! The complete two original planar hole disks together with the complete
original ribbon are a marked closed disk, proved by their ACTUAL fibers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideFilledBand
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicOutside
open GeneratorOutsideCutQuad GeneratorHoleSquare
variable {r : ℝ}

abbrev HoleFeet := Bool×GeneratorRadiusChange.HandleDisk
abbrev BandEnds (r : ℝ) := Bool×closedBall (0:ℝ) r

def bandEnd (a : BandEnds r) : SmallStrip r := (if a.1 then 1 else 0,a.2)
def holeEnd (hr0 : 0<r) (a : BandEnds r) : HoleFeet :=
  (a.1,holeArc a.1 r (normalCoordinates hr0 a.2))

def holeMap : C(HoleFeet,Plane) :=
  ⟨fun p=>GlobalSelfPlumbing.center p.1+portRadius • (p.2:Plane),by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    change Continuous (fun d : GeneratorRadiusChange.HandleDisk=>GlobalSelfPlumbing.center b+portRadius • (d:Plane))
    exact (continuous_const : Continuous (fun _ : GeneratorRadiusChange.HandleDisk=>GlobalSelfPlumbing.center b)).add
      ((show Continuous (fun d : GeneratorRadiusChange.HandleDisk=>(d:Plane)) from continuous_subtype_val).const_smul portRadius)⟩

theorem shortAngle_coordinates (hr0 : 0<r) (b : Bool) (u : closedBall (0:ℝ) r) :
    shortAngle b r (normalCoordinates hr0 u)=(if b then -(u:ℝ) else (u:ℝ))/2 := by
  have he : r*(2*(((u:ℝ)+r)/(2*r))-1)=(u:ℝ) := by field_simp; ring
  cases b
  · change (r*(2*(((u:ℝ)+r)/(2*r))-1))/2=(u:ℝ)/2
    rw [he]
  · change -(r*(2*(((u:ℝ)+r)/(2*r))-1))/2= -(u:ℝ)/2
    rw [he]

theorem band_hole_coherence (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (a : BandEnds r) :
    strip hstrip (bandEnd a)=holeMap (holeEnd hr0 a) := by
  dsimp only [strip,bandEnd,holeMap,holeEnd,GeneratorOutsideRibbon.ribbon,
    ContinuousMap.comp_apply,ContinuousMap.coe_mk,Set.inclusion,holeArc]
  rw [shortAngle_coordinates]
  cases a.1 <;> simp only [Bool.false_eq_true,↓reduceIte,Icc.coe_zero,Icc.coe_one,gamma_zero,gamma_one,direction,GlobalSelfPlumbing.center]

theorem norm_holeMap (p : HoleFeet) : dist (holeMap p) (GlobalSelfPlumbing.center p.1)≤portRadius := by
  rw [dist_eq_norm]
  change ‖GlobalSelfPlumbing.center p.1+portRadius • (p.2:Plane)-GlobalSelfPlumbing.center p.1‖≤_
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤portRadius)]
  exact mul_le_of_le_one_right (by norm_num : 0≤portRadius) (mem_closedBall_zero_iff.mp p.2.property)

theorem injective_holeMap : Function.Injective holeMap := by
  intro p q he
  have hb : p.1=q.1 := by
    by_contra hb
    have hd := dist_triangle (GlobalSelfPlumbing.center p.1) (holeMap p) (GlobalSelfPlumbing.center q.1)
    have hdp : dist (GlobalSelfPlumbing.center p.1) (holeMap p)≤portRadius := by rw [dist_comm]; exact norm_holeMap p
    have hdq : dist (holeMap p) (GlobalSelfPlumbing.center q.1)≤portRadius := he ▸ norm_holeMap q
    have hc := dist_center_of_ne hb
    rw [hc] at hd
    norm_num only [portRadius] at hdp hdq
    linarith
  apply Prod.ext hb
  apply Subtype.ext
  have hh : portRadius • (p.2:Plane)=portRadius • (q.2:Plane) := by
    change GlobalSelfPlumbing.center p.1+portRadius • (p.2:Plane)=GlobalSelfPlumbing.center q.1+portRadius • (q.2:Plane) at he
    rw [hb] at he
    exact add_left_cancel he
  exact (smul_right_injective Plane (by norm_num [portRadius] : portRadius≠0)) hh

theorem band_eq_hole_iff (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : SmallStrip r) (q : HoleFeet) :
    strip hstrip p=holeMap q ↔∃a : BandEnds r,bandEnd a=p∧holeEnd hr0 a=q := by
  constructor
  · intro he
    let p' : GeneratorOutsideRibbon.Source := (p.1,Set.inclusion (closedBall_subset_closedBall hstrip) p.2)
    have hbase : (GeneratorOutsideRibbon.ribbon p')∈outsideBase := (GeneratorOutsideSurface.ribbonBase p').property
    have hge : portRadius≤dist (strip hstrip p) (GlobalSelfPlumbing.center q.1) := by
      rw [dist_eq_norm]
      exact BoundaryPeriodicPortInverse.outsideBase_norm_sub_center hbase q.1
    have hle : dist (strip hstrip p) (GlobalSelfPlumbing.center q.1)≤portRadius := he ▸ norm_holeMap q
    have ht := GeneratorSeifertPhase.ribbon_meets_port_time p' q.1 (le_antisymm hle hge)
    let a : BandEnds r := (q.1,p.2)
    have hp : bandEnd a=p := Prod.ext ht.symm rfl
    refine ⟨a,hp,injective_holeMap ?_⟩
    rw [←band_hole_coherence hr0 hstrip,hp,he]
  · rintro ⟨a,rfl,rfl⟩
    exact band_hole_coherence hr0 hstrip a

abbrev BandModel (hr0 : 0<r) := AdjunctionSpace bandEnd (holeEnd hr0)

def bandCoordinates (hr0 : 0<r) : SmallStrip r≃ₜ(unitInterval×unitInterval) :=
  (Homeomorph.refl unitInterval).prodCongr (normalCoordinates hr0)

def feetCoordinates (hr0 : 0<r) (hrpi : r<Real.pi) : HoleFeet≃ₜStandardJoiningCylinder.Feet unitInterval where
  toFun p := (p.1,holeSquare hr0 hrpi p.1 p.2)
  invFun p := (p.1,(holeSquare hr0 hrpi p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact continuous_const.prodMk (holeSquare hr0 hrpi b).continuous
  continuous_invFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact continuous_const.prodMk (holeSquare hr0 hrpi b).symm.continuous

def bandHomeomorph (hr0 : 0<r) (hrpi : r<Real.pi) : BandModel hr0≃ₜStandardJoiningCylinder.LongCylinder unitInterval :=
  (adjunctionHomeomorph bandEnd (holeEnd hr0)
    (StandardJoiningCylinder.endInclusion unitInterval) (StandardJoiningCylinder.footAttachment unitInterval)
    ((Equiv.refl Bool).prodCongr (normalCoordinates hr0).toEquiv)
    (bandCoordinates hr0) (feetCoordinates hr0 hrpi)
    (fun a=>rfl) (fun a=>by
      apply Prod.ext
      · rfl
      · exact holeSquare_arc hr0 hrpi a.1 (normalCoordinates hr0 a.2))).trans
    (StandardJoiningCylinder.homeomorph unitInterval)

def filledBand (hstrip : r≤GeneratorOutsideRibbon.radius) : Set Plane := range (strip hstrip)∪range holeMap

instance compactFilledBand (hstrip : r≤GeneratorOutsideRibbon.radius) : CompactSpace (filledBand hstrip) :=
  isCompact_iff_compactSpace.mp ((isCompact_range (strip hstrip).continuous).union (isCompact_range holeMap.continuous))

def representative (hstrip : r≤GeneratorOutsideRibbon.radius) : C(SmallStrip r⊕HoleFeet,filledBand hstrip) :=
  ⟨fun p=>match p with
    | Sum.inl p=>⟨strip hstrip p,Or.inl (mem_range_self p)⟩
    | Sum.inr p=>⟨holeMap p,Or.inr (mem_range_self p)⟩,by
    apply Continuous.subtype_mk
    convert (strip hstrip).continuous.sumElim holeMap.continuous using 1
    funext p
    cases p <;> rfl⟩

theorem surjective_representative (hstrip : r≤GeneratorOutsideRibbon.radius) : Function.Surjective (representative hstrip) := by
  rintro ⟨x,⟨p,rfl⟩|⟨p,rfl⟩⟩
  · exact ⟨Sum.inl p,rfl⟩
  · exact ⟨Sum.inr p,rfl⟩

def actualBandHomeomorph (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) : BandModel hr0≃ₜfilledBand hstrip :=
  adjunctionHomeomorphOfFibers bandEnd (holeEnd hr0) (representative hstrip)
    (IsQuotientMap.of_surjective_continuous (surjective_representative hstrip) (representative hstrip).continuous)
    (fun _ _ he=>injective_strip hstrip (congrArg Subtype.val he))
    (fun _ _ he=>injective_holeMap (congrArg Subtype.val he))
    (fun p q=>by rw [Subtype.ext_iff]; exact band_eq_hole_iff hr0 hstrip p q)

/-- The ACTUAL whole two-hole-plus-ribbon set is the complete long disk. -/
def filledBandCoordinates (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    filledBand hstrip≃ₜStandardJoiningCylinder.LongCylinder unitInterval :=
  (actualBandHomeomorph hr0 hstrip).symm.trans (bandHomeomorph hr0 hrpi)

theorem filledBandCoordinates_strip (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (p : SmallStrip r) :
    filledBandCoordinates hr0 hrpi hstrip ⟨strip hstrip p,Or.inl (mem_range_self p)⟩=
      StandardJoiningCylinder.tubeMap unitInterval (bandCoordinates hr0 p) := by
  have he : actualBandHomeomorph hr0 hstrip (adjunctionCell bandEnd (holeEnd hr0) p)=
      ⟨strip hstrip p,Or.inl (mem_range_self p)⟩ := rfl
  change bandHomeomorph hr0 hrpi ((actualBandHomeomorph hr0 hstrip).symm _)=_
  rw [←he,(actualBandHomeomorph hr0 hstrip).symm_apply_apply]
  rfl

theorem filledBandCoordinates_hole (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (p : HoleFeet) :
    filledBandCoordinates hr0 hrpi hstrip ⟨holeMap p,Or.inr (mem_range_self p)⟩=
      StandardJoiningCylinder.feetMap unitInterval (feetCoordinates hr0 hrpi p) := by
  have he : actualBandHomeomorph hr0 hstrip (adjunctionLower (i:=bandEnd) (holeEnd hr0) p)=
      ⟨holeMap p,Or.inr (mem_range_self p)⟩ := rfl
  change bandHomeomorph hr0 hrpi ((actualBandHomeomorph hr0 hstrip).symm _)=_
  rw [←he,(actualBandHomeomorph hr0 hstrip).symm_apply_apply]
  rfl
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideFilledBand
