import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideCutQuad

/-! Whole representative control for the ACTUAL outside remainder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideCutSource
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
variable {r : ℝ}

/-- A point of the complete local annulus lies in the outside piece only
on one of its two complete original ports. -/
theorem annulus_in_outside_end (negative : Bool) (p : Annulus)
    (hp : (annulusInclusion negative p:Space negative)∈range (outsideInclusion negative)) :
    (p.1:ℝ)=gap∨(p.1:ℝ)= -gap := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨a,ha,_⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
    (annulusMap negative p).val q).mp hq.symm
  have hreal := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)) ha
  rw [GlobalPlumbingCore.localPorts_realization,annulusMap_realization] at hreal
  have hn : ‖(a.2.1:Plane)‖=portRadius := mem_sphere_zero_iff_norm.mp a.2.1.property
  cases hb : a.1
  · have hfirst := congrArg (fun x : KinkyPlumbing.Ambient=>‖x.1‖) hreal
    simp only [hb,Bool.false_eq_true,↓reduceIte] at hfirst
    rw [hn,(norm_annulusPhysical negative p).1] at hfirst
    left
    change portRadius=normalRadius+max (p.1:ℝ) 0 at hfirst
    by_cases hs : 0≤(p.1:ℝ)
    · rw [max_eq_left hs] at hfirst
      dsimp [gap]
      linarith
    · rw [max_eq_right (le_of_not_ge hs)] at hfirst
      norm_num [portRadius,normalRadius] at hfirst
  · have hsecond := congrArg (fun x : KinkyPlumbing.Ambient=>‖x.2‖) hreal
    simp only [hb,↓reduceIte,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist] at hsecond
    rw [hn,(norm_annulusPhysical negative p).2] at hsecond
    right
    change portRadius=normalRadius+max (-(p.1:ℝ)) 0 at hsecond
    by_cases hs : (p.1:ℝ)≤0
    · rw [max_eq_left (neg_nonneg.mpr hs)] at hsecond
      dsimp [gap]
      linarith
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hs))] at hsecond
      norm_num [portRadius,normalRadius] at hsecond

/-- Actual local strip points can enter the outside only at t=0 or 1. -/
theorem localStrip_in_outside_time (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (q : unitInterval×closedBall (0:ℝ) r)
    (hq : (annulusInclusion negative (localStrip negative hr q):Space negative)∈range (outsideInclusion negative)) :
    q.1=0∨q.1=1 := by
  rcases annulus_in_outside_end negative _ hq with hs|hs
  · exact Or.inl ((localStrip_sigma_gap_iff negative hr q).mp hs)
  · exact Or.inr ((localStrip_sigma_neg_gap_iff negative hr q).mp hs)

def transverse (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (u : closedBall (0:ℝ) r) : BoundaryPeriodicFamily.Transverse :=
  (⟨(u:ℝ),abs_lt.mp (by
    have hu : |(u:ℝ)|≤r := by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp u.property
    exact hu.trans_lt (hr.trans (ExplicitProtectedTube.radius_lt_width negative)))⟩,0)

/-- Symmetric to the local-witness lemma: no unexamined local-return
portion contributes to the outside tube preimage. -/
theorem periodic_outside_witness (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (z : loopCircle) (u : closedBall (0:ℝ) r)
    (h : (BoundaryPeriodicFamily.periodicFamily negative (z,transverse negative hr u):Space negative)∈range (outsideInclusion negative)) :
    ∃t : unitInterval,BoundaryPeriodicFamily.outsideFamily negative (t,transverse negative hr u)=
      BoundaryPeriodicFamily.periodicFamily negative (z,transverse negative hr u) := by
  let a := transverse negative hr u
  change (BoundaryPeriodicFamily.periodicFamily negative (z,a):Space negative)∈range (outsideInclusion negative) at h
  change ∃t : unitInterval,BoundaryPeriodicFamily.outsideFamily negative (t,a)=BoundaryPeriodicFamily.periodicFamily negative (z,a)
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  by_cases ht : (t:ℝ)≤1/2
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_first negative t a ht] at h ⊢
    let s : unitInterval := ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
    have he : annulusInclusion negative (localStrip negative hr (s,u))=
        BoundaryPeriodicFamily.localFamily negative (s,a) := by
      rw [annulusInclusion_localStrip,ExplicitProtectedTube.tube_apply,BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
      rfl
    have hs : s=0∨s=1 := localStrip_in_outside_time negative hr (s,u)
      (by simpa only [he] using h)
    rcases hs with hs|hs
    · refine ⟨0,?_⟩
      change BoundaryPeriodicFamily.outsideFamily negative (0,a)=BoundaryPeriodicFamily.localFamily negative (s,a)
      rw [hs]
      exact (BoundaryPeriodicFamily.faces_zero negative a).symm
    · refine ⟨1,?_⟩
      change BoundaryPeriodicFamily.outsideFamily negative (1,a)=BoundaryPeriodicFamily.localFamily negative (s,a)
      rw [hs]
      exact (BoundaryPeriodicFamily.faces_one negative a).symm
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_second negative t a (lt_of_not_ge ht)]
    exact ⟨_,rfl⟩



/-- Complete outside graph preimage of the removed tube. This is the
actual old quotient, not a stipulated planar cut. -/
theorem outsideSurface_mem_openTube_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (z : outsideBase) :
    GeneratorOutsideSurface.outsideSurface negative z∈range (GeneratorCompression.openTube negative hr) ↔
      ∃q : GeneratorOutsideCutQuad.SmallStrip r, |(q.2:ℝ)|<r∧GeneratorOutsideCutQuad.strip hstrip q=(z:Plane) := by
  constructor
  · rintro ⟨⟨θ,w⟩,hw⟩
    let wc : closedBall (0:Plane) r := ⟨w,ball_subset_closedBall w.property⟩
    have hsf : GeneratorRadiusChange.restrictedTube negative hr (θ,wc)∈surfaceSet negative := by
      rw [show GeneratorRadiusChange.restrictedTube negative hr (θ,wc)=
        (GeneratorOutsideSurface.outsideSurface negative z:Space negative) from congrArg Subtype.val hw]
      rfl
    have him : (w:Plane).im=0 := (restrictedTube_mem_surfaceSet_iff negative hr hstrip (θ,wc)).mp hsf
    have hn := mem_ball_zero_iff.mp w.property
    have hre : |(w:Plane).re|<r := (Complex.abs_re_le_norm _).trans_lt hn
    let u : closedBall (0:ℝ) r := ⟨(w:Plane).re,mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hre.le)⟩
    have hwre : ((u:ℝ):Plane)=(w:Plane) := by apply Complex.ext <;> simp [u,him]
    have hactual : BoundaryPeriodicFamily.periodicFamily negative (θ,transverse negative hr u)=
        GeneratorOutsideSurface.outsideSurface negative z := by
      let wu : closedBall (0:Plane) (ExplicitProtectedTube.radius negative) :=
        ⟨((u:ℝ):Plane),mem_closedBall_zero_iff.mpr (by rw [hwre]; exact hn.le.trans hr.le)⟩
      have hwu : wu=⟨(w:Plane), mem_closedBall_zero_iff.mpr (hn.le.trans hr.le)⟩ := Subtype.ext hwre
      calc
        BoundaryPeriodicFamily.periodicFamily negative (θ,transverse negative hr u)=
            ExplicitProtectedTube.tube negative (θ,wu) := rfl
        _=ExplicitProtectedTube.tube negative (θ,⟨(w:Plane),mem_closedBall_zero_iff.mpr (hn.le.trans hr.le)⟩) := congrArg (fun v=>ExplicitProtectedTube.tube negative (θ,v)) hwu
        _=GeneratorOutsideSurface.outsideSurface negative z := hw
    have hout : (BoundaryPeriodicFamily.periodicFamily negative (θ,transverse negative hr u):Space negative)∈range (outsideInclusion negative) :=
      ⟨_,congrArg Subtype.val hactual.symm⟩
    obtain ⟨t,ht⟩ := periodic_outside_witness negative hr θ u hout
    have he := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val (ht.trans hactual))
    refine ⟨(t,u),hre,?_⟩
    exact congrArg (fun p : Outside=>(p.1:Plane)) he
  · rintro ⟨q,hq,he⟩
    let p : GeneratorOutsideRibbon.Source := (q.1,Set.inclusion (closedBall_subset_closedBall hstrip) q.2)
    let w : ball (0:Plane) r := ⟨((q.2:ℝ):Plane),mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hq)⟩
    refine ⟨((((1-(q.1:ℝ)/2:ℝ):loopCircle)),w),?_⟩
    have hz : GeneratorOutsideSurface.ribbonBase p=z := Subtype.ext he
    change BoundaryPeriodicFamily.periodicFamily negative (((1-(q.1:ℝ)/2:ℝ):loopCircle),transverse negative hr q.2)=_
    rw [BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time,←hz,GeneratorOutsideSurface.outsideSurface_ribbon]
    rfl

def outsideKeptSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : Set outsideBase :=
  (GeneratorOutsideSurface.outsideSurface negative) ⁻¹' (range (GeneratorCompression.openTube negative hr))ᶜ

instance compactOutsideKept (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    CompactSpace (outsideKeptSet negative hr) :=
  isCompact_iff_compactSpace.mp
    (((GeneratorCompression.isOpenEmbedding_openTube negative hr).isOpen_range.isClosed_compl.preimage
      (GeneratorOutsideSurface.outsideSurface negative).continuous).isCompact)

theorem mem_outsideKept_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (z : outsideBase) :
    z∈outsideKeptSet negative hr↔
      ¬∃q : GeneratorOutsideCutQuad.SmallStrip r, |(q.2:ℝ)|<r∧GeneratorOutsideCutQuad.strip hstrip q=(z:Plane) := by
  change ¬GeneratorOutsideSurface.outsideSurface negative z∈range (GeneratorCompression.openTube negative hr)↔_
  rw [outsideSurface_mem_openTube_iff negative hr hstrip]
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideCutSource
