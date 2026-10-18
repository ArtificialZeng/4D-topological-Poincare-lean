import Poincare4D.Freedman.Casson.FiniteCancellation.OuterNormalCoordinates

/-! Whole solid-torus coordinates in the SAME actual disk neighborhood.
The two transverse coordinates are independent of longitude. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorCompressionSphere GeneratorFiniteSpanningDisk GeneratorWholeCompressionDisk
open GeneratorCompressionOuterPieces GeneratorCompressionBoundary
open GeneratorOutsideSurface Round7FiniteOuterDiskRead Round7PageChartFromCoordinates CassonDiskExtension

private def outerBasePoint (z : OuterCircle) (t : ℝ) (ht : |t|<1/16) : ExpandedDisk :=
  ⟨((1-t/4)/3:ℝ) • (z:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,
      Real.norm_of_nonneg (by have h:=abs_lt.mp ht; linarith : (0:ℝ)≤(1-t/4)/3),
      mem_sphere_zero_iff_norm.mp z.property]
    norm_num [expandedRadius]
    linarith [(abs_lt.mp ht).1]⟩

private theorem outerBasePoint_interior (z : OuterCircle) (t : ℝ) (ht : |t|<1/16) :
    (outerBasePoint z t ht:Plane)∈ball (0:Plane) expandedRadius := by
  rw [mem_ball_zero_iff]
  change ‖((1-t/4)/3:ℝ) • (z:Plane)‖<expandedRadius
  rw [norm_smul,Real.norm_of_nonneg (by have h:=abs_lt.mp ht; linarith : (0:ℝ)≤(1-t/4)/3),
    mem_sphere_zero_iff_norm.mp z.property]
  norm_num [expandedRadius]
  linarith [(abs_lt.mp ht).1]

private def timeParameter {r : ℝ} (a : ℝ) (ha : a∈normalTimeRegion r) : ProductTime r :=
  ⟨⟨a,⟨by linarith [(abs_lt.mp ha.1).1],(abs_lt.mp ha.1).2.le⟩⟩,ha.2.le⟩

section Family
variable (sign : Fin 1→Bool) {S : ℝ}
  (hrS : 3*radius sign/2<S) (hSR : S<ExplicitProtectedTube.radius (sign 0))
  (hstrip : S≤GeneratorOutsideRibbon.radius)
  (H : Ioo (0:ℝ) S → BoundarySpace (sign 0) ≃ₜ BoundarySpace (sign 0))
  (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube (sign 0) p)=
    ExplicitProtectedTube.interiorTube (sign 0) (tubeRadiusHomeomorph (sign 0) (radius_pos sign) (by linarith [radius_pos sign]) hSR q p))
  (hfix : ∀q x,x∉ExplicitProtectedTube.interiorTube (sign 0) '' range (closedTubeSupport (sign 0) hSR)→H q x=x)
  (hc : Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace (sign 0) => H p.1 p.2))
  (hpage : ∀q x,((H q x:BoundarySpace (sign 0)):Space (sign 0))∈surfaceSet (sign 0) ↔
    (x:Space (sign 0))∈surfaceSet (sign 0))

include hH hfix hpage in
private theorem expandedStrip_outer (z : OuterCircle) (t : ℝ) (ht : |t|<1/16)
    (a : ProductTime (radius sign)) (p : OuterTorus) (hz : p.1=z)
    (hn : (p.2:Plane)=normalRadius • (outerMobius t (a.val:ℝ)*
      (surfacePhase (sign 0) (outerBase z):Plane))) :
    expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage a (outerBasePoint z t ht)=
      finiteOuter sign p := by
  by_cases ht0 : 0≤t
  · let q : NegativeSource := (z,⟨t,ht0,by linarith [(abs_lt.mp ht).2]⟩)
    let c := outerMap (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) q
    have hcoord : finiteCompressionHomeomorph sign c=oldAnnulusBase q := by
      apply Subtype.ext
      change (1/4:ℝ) • diskPlane (sign 0) (radius_pos sign) (smallRadius_lt_pi sign)
        (radius_protected sign) (radius_strip sign)
        (GeneratorCompressionDiskRecognition.originalPieces (sign 0) (radius_pos sign)
          (radius_protected sign) (radius_strip sign) (Sum.inr (Sum.inr q)))=_
      rw [diskPlane_originalPieces]
      change (1/4:ℝ) • (((4-t)/3) • (z:Plane))=_
      rw [smul_smul]
      congr 1
      ring
    have hd : expandedRepresentatives sign (Sum.inl c)=outerBasePoint z t ht := by
      change oldInclusion (finiteCompressionHomeomorph sign c)=_
      rw [hcoord]
      rfl
    rw [←hd,expandedCompressionStrip_pieces]
    apply Subtype.ext
    change (cancellationBall (sign 0) (radius_pos sign) _
      (compressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc a
        (compressionRepresentatives (sign 0) (radius_pos sign) hrS hSR hstrip (Sum.inr (Sum.inr q)))):StandardKirbyReference.E4)=_
    rw [compressionStrip_pieces]
    change (finiteOuter sign (z,_):StandardKirbyReference.E4)=(finiteOuter sign p:StandardKirbyReference.E4)
    apply congrArg (fun x : OuterTorus=>(finiteOuter sign x:StandardKirbyReference.E4))
    apply Prod.ext
    · exact hz.symm
    · apply Subtype.ext
      exact hn.symm
  · let q : NegativeSource := (z,⟨-8*t,by linarith,by linarith [(abs_lt.mp ht).1]⟩)
    have hd : expandedRepresentatives sign (Sum.inr q)=outerBasePoint z t ht := by
      apply Subtype.ext
      change ((1+(-8*t)/32)/3:ℝ) • (z:Plane)=((1-t/4)/3:ℝ) • (z:Plane)
      congr 1
      ring
    rw [←hd,expandedCompressionStrip_pieces]
    change negativeNormalStrip sign (a,q)=finiteOuter sign p
    apply congrArg (finiteOuter sign)
    apply Prod.ext
    · exact hz.symm
    · apply Subtype.ext
      change normalRadius • (outerMobius (-(-8*t)/8) (a.val:ℝ)*_)=_
      rw [show -(-8*t)/8=t by ring]
      exact hn.symm
end Family

/-- A WHOLE shrunken solid torus, with the disk page's exact framing,
has explicit longitude-independent transverse coordinates in the actual
normal neighborhood. The map N also preserves EVERY original disk point. -/
theorem exists_marked_normal_neighborhood (sign : Fin 1→Bool) :
    ∃N : C(normalOpenSource (radius sign),S3), IsOpenEmbedding N ∧
      (∀d : HandleDisk, ∃p : normalOpenSource (radius sign),
        p.val=CocoreBall.linearCoordinates (0,(d:Plane)) ∧ N p=finiteSpanningDisk sign d) ∧
      ∀V : Set Plane, IsOpen V → (0:Plane)∈V →
      ∃(k:ℝ), 0<k ∧ k≤1 ∧
      ∃C : C(closedBall (0:Plane) normalRadius,Plane),
      Function.Injective C ∧ C ⟨0,by norm_num [normalRadius]⟩=0 ∧
      (∀w,C w∈V) ∧
      (∀w, |(C w).re|<1/16 ∧ (C w).im∈normalTimeRegion (radius sign)) ∧
      ∃J : C(OuterTorus,normalOpenSource (radius sign)),
        (∀p, (J p).val=CocoreBall.linearCoordinates ((C p.2).im,
          ((1-(C p.2).re/4)/3:ℝ) • (p.1:Plane))) ∧
        (∀p, ∃w : closedBall (0:Plane) normalRadius,
          (w:Plane)=(surfacePhase (sign 0) (outerBase p.1):Plane)*(k • (p.2:Plane)) ∧
          N (J p)=finiteOuter sign (p.1,w)) := by
  let r := radius sign
  let S := 7*r/4
  have hr : 0<r := radius_pos sign
  have hrS : 3*r/2<S := by dsimp [S]; linarith
  have hsmall : 2*r≤min (FiniteSingleCancellation.tubeRadius sign) GeneratorOutsideRibbon.radius := by
    change 2*(min _ _/2)≤_
    linarith
  have hSR : S<ExplicitProtectedTube.radius (sign 0) := by
    have hb:=hsmall.trans (min_le_left _ _)
    have hp : FiniteSingleCancellation.tubeRadius sign<ExplicitProtectedTube.radius (sign 0) :=
      ExplicitFiniteGeneratorTubes.radius_lt sign 0
    dsimp [S]
    linarith
  have hstrip : S≤GeneratorOutsideRibbon.radius := by
    have hb:=hsmall.trans (min_le_right _ _)
    dsimp [S]
    linarith
  obtain ⟨H,hH,hfix,hc,_hci,hid,hpage⟩ :=
    exists_pagePreserving_boundaryRadiusFamily (sign 0) hr (show r<S by linarith) hSR hstrip
  let F : C(ProductTime r×ExpandedDisk,S3) :=
    ⟨fun p=>expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2,
      continuous_expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage⟩
  let N : C(normalOpenSource r,S3) := F.comp (normalSourceParameters r)
  have hN : Function.Injective N :=
    (injective_expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage).comp
      (injective_normalSourceParameters r)
  refine ⟨N,Round7PageChartFromCoordinates.openEmbedding (isOpen_normalOpenSource r) N hN,?_,?_⟩
  · intro d
    have ht0 : (0:ℝ)∈normalTimeRegion r := by
      change |(0:ℝ)|<1/2 ∧ |2*Real.arctan 0|<r/2
      simpa only [Real.arctan_zero,mul_zero,abs_zero] using And.intro (by norm_num : (0:ℝ)<1/2) (half_pos hr)
    let p : normalOpenSource r:=⟨CocoreBall.linearCoordinates (0,(d:Plane)),by
      change CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (0,(d:Plane)))∈(normalTimeRegion r ×ˢ ball (0:Plane) expandedRadius)
      rw [Homeomorph.symm_apply_apply]
      exact ⟨ht0,mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp d.property).trans_lt (by norm_num [expandedRadius]))⟩⟩
    refine ⟨p,rfl,?_⟩
    have hp : normalSourceParameters r p=(productTimeZero hr,oldInclusion d) := by
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (0,(d:Plane)))).1=0
        rw [Homeomorph.symm_apply_apply]
      · apply Subtype.ext
        change (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (0,(d:Plane)))).2=(d:Plane)
        rw [Homeomorph.symm_apply_apply]
    change F (normalSourceParameters r p)=_
    rw [hp]
    change expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage (productTimeZero hr) (oldInclusion d)=_
    rw [expandedCompressionStrip_zero sign hrS hSR hstrip H hH hfix hc hpage hid,expandedDisk_old]
  · intro V hV h0V
    obtain ⟨k,hk,hk1,C,hinj,hC0,hCV,hC⟩:=exists_outerNormalCoordinates_in hr V hV h0V
    let J : C(OuterTorus,normalOpenSource r) := ⟨fun p=>
      ⟨CocoreBall.linearCoordinates ((C p.2).im,(outerBasePoint p.1 (C p.2).re (hC p.2).1:Plane)),by
        change CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates ((C p.2).im,(outerBasePoint p.1 (C p.2).re (hC p.2).1:Plane)))∈(normalTimeRegion r ×ˢ ball (0:Plane) expandedRadius)
        rw [Homeomorph.symm_apply_apply]
        exact ⟨(hC p.2).2.1,outerBasePoint_interior p.1 (C p.2).re (hC p.2).1⟩⟩,by
          apply Continuous.subtype_mk
          apply CocoreBall.linearCoordinates.continuous.comp
          apply Continuous.prodMk
          · exact Complex.continuous_im.comp (C.continuous.comp continuous_snd)
          · change Continuous (fun p : OuterTorus=>((1-(C p.2).re/4)/3:ℝ) • (p.1:Plane))
            fun_prop⟩
    refine ⟨k,hk,hk1,C,hinj,hC0,hCV,(fun w=>⟨(hC w).1,(hC w).2.1⟩),J,(fun _=>rfl),?_⟩
    intro p
    let w : closedBall (0:Plane) normalRadius :=
      ⟨(surfacePhase (sign 0) (outerBase p.1):Plane)*(k • (p.2:Plane)),by
        rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul,norm_smul,Real.norm_of_nonneg hk.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property) hk.le).trans
          ((mul_le_iff_le_one_left (by norm_num : (0:ℝ)<normalRadius)).mpr hk1)⟩
    refine ⟨w,rfl,?_⟩
    have hp : normalSourceParameters r (J p)=
        (timeParameter (C p.2).im (hC p.2).2.1,outerBasePoint p.1 (C p.2).re (hC p.2).1) := by
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates ((C p.2).im,(outerBasePoint p.1 (C p.2).re (hC p.2).1:Plane)))).1=(C p.2).im
        rw [Homeomorph.symm_apply_apply]
      · apply Subtype.ext
        change (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates ((C p.2).im,(outerBasePoint p.1 (C p.2).re (hC p.2).1:Plane)))).2=(outerBasePoint p.1 (C p.2).re (hC p.2).1:Plane)
        rw [Homeomorph.symm_apply_apply]
    change F (normalSourceParameters r (J p))=_
    rw [hp]
    apply expandedStrip_outer sign hrS hSR hstrip H hH hfix hc hpage p.1 (C p.2).re (hC p.2).1 _ (p.1,w) rfl
    change _=normalRadius • (outerMobius (C p.2).re (C p.2).im*_)
    rw [(hC p.2).2.2,smul_mul_assoc,smul_smul]
    rw [mul_div_cancel₀ _ (by norm_num [normalRadius] : normalRadius≠0)]
    change (surfacePhase (sign 0) (outerBase p.1):Plane)*(k • (p.2:Plane))=k • ((p.2:Plane)*(surfacePhase (sign 0) (outerBase p.1):Plane))
    simp only [Complex.real_smul]
    ring

end Poincare4D.CassonNormalProduct
