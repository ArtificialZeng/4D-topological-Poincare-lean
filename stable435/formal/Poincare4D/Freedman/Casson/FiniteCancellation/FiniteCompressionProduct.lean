import Poincare4D.Freedman.Casson.FiniteCancellation.CompressionStripFibers

/-! Actual global closed normal product of the SAME finite spanning disk.
Every radius and all page hypotheses are derived from the original model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorCompressionOuterPieces GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round6ActualCapNeighborhood
variable {r S : ℝ}

def productTimeZero (hr : 0<r) : ProductTime r :=
  ⟨⟨0,by constructor <;> norm_num⟩,by
    change |2*Real.arctan 0|≤r/2
    simpa only [Real.arctan_zero,mul_zero,abs_zero] using (half_pos hr).le⟩

private theorem timeValue_zero (hr : 0<r) :
    productTimeValue (productTimeZero hr)=⟨0,by constructor <;> linarith⟩ := by
  apply Subtype.ext
  simp [productTimeValue,productTimeZero,outerAngle]

section Family
variable (negative : Bool) (hr : 0<r) (hrS : 3*r/2<S)
  (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius)
  (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
  (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
    ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hr (by linarith) hSR q p))
  (hfix : ∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x)
  (hc : Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => H p.1 p.2))
  (hid : H ⟨r,hr,by linarith⟩=Homeomorph.refl _)

include hH hfix hid in
theorem compressionStrip_zero
    (p : Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)) :
    compressionStrip negative hr hrS hSR hstrip H hH hfix hc (productTimeZero hr) p=
      compressionMap negative ((show r<S by linarith).trans hSR) hr ((show r<S by linarith).le.trans hstrip) p := by
  obtain ⟨p,rfl⟩:=surjective_compressionRepresentatives negative hr hrS hSR hstrip p
  rw [compressionStrip_pieces]
  have hq : chordParameter hr (show r<S by linarith) (productTimeValue (productTimeZero hr))=
      ⟨r,hr,by linarith⟩ := by
    apply Subtype.ext
    rw [timeValue_zero]
    change Real.sqrt (r*r-(0:ℝ)^2)=r
    rw [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,show r*r=r^2 by ring,Real.sqrt_sq hr.le]
  cases p with
  | inl p =>
    change capProduct negative _ hr (p.1,p.2,productTimeValue (productTimeZero hr))=capMap negative _ hr p
    rw [timeValue_zero]
    exact capProduct_middle negative _ hr p
  | inr p => cases p with
    | inl p =>
      change adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
        (parentAction negative ((productTimeValue (productTimeZero hr):ℝ),
          (H _ p.val.val).val))=keptMap negative _ p.val
      rw [hq,hid,timeValue_zero]
      change adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
        (parentAction negative (0,p.val.val.val))=_
      rw [parentAction_zero]
      rfl
    | inr p =>
      change adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
        (outerStrip negative ((productTimeZero hr).val,p)).val=_
      rw [show (productTimeZero hr).val=⟨0,by constructor <;> norm_num⟩ from rfl,outerStrip_zero]
      rfl
end Family

private abbrev actualRadius (sign : Fin 1→Bool) := Round6FiniteCapSeamConsumer.radius sign
private def supportRadius (sign : Fin 1→Bool) := 7*actualRadius sign/4
private theorem actualRadius_pos (sign : Fin 1→Bool) : 0<actualRadius sign :=
  smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
private theorem support_margin (sign : Fin 1→Bool) : 3*actualRadius sign/2<supportRadius sign := by
  unfold supportRadius
  linarith [actualRadius_pos sign]
private theorem support_protected (sign : Fin 1→Bool) :
    supportRadius sign<ExplicitProtectedTube.radius (sign 0) := by
  have hmin:=min_le_left (FiniteSingleCancellation.tubeRadius sign) GeneratorOutsideRibbon.radius
  have hb : 2*actualRadius sign≤FiniteSingleCancellation.tubeRadius sign := by
    change 2*(min _ _/2)≤_
    linarith
  have hh : FiniteSingleCancellation.tubeRadius sign<ExplicitProtectedTube.radius (sign 0) :=
    ExplicitFiniteGeneratorTubes.radius_lt sign 0
  unfold supportRadius
  linarith [actualRadius_pos sign]
private theorem support_strip (sign : Fin 1→Bool) : supportRadius sign≤GeneratorOutsideRibbon.radius := by
  have hmin:=min_le_right (FiniteSingleCancellation.tubeRadius sign) GeneratorOutsideRibbon.radius
  have hb : 2*actualRadius sign≤GeneratorOutsideRibbon.radius := by
    change 2*(min _ _/2)≤_
    linarith
  unfold supportRadius
  linarith [actualRadius_pos sign]

/-- A concrete closed normal product over EVERY point of the old disk.
The original disk is the entire zero slice, with unchanged disk parameter.
The unextended base edge is not asserted to be an ambient neighborhood. -/
theorem exists_finiteNormalProduct (sign : Fin 1→Bool) :
    ∃ N : C(ProductTime (actualRadius sign) × HandleDisk,sphere (0:StandardKirbyReference.E4) 1),
      IsClosedEmbedding N ∧ ∀d,N (productTimeZero (actualRadius_pos sign),d)=finiteSpanningDisk sign d := by
  let r := actualRadius sign
  let S := supportRadius sign
  have hr : 0<r := actualRadius_pos sign
  have hrS : 3*r/2<S := support_margin sign
  have hSR : S<ExplicitProtectedTube.radius (sign 0) := support_protected sign
  have hstrip : S≤GeneratorOutsideRibbon.radius := support_strip sign
  obtain ⟨H,hH,hfix,hc,_hci,hid,hpage⟩ :=
    exists_pagePreserving_boundaryRadiusFamily (sign 0) hr (show r<S by linarith) hSR hstrip
  let F := sphereCompressionStrip (sign 0) hr hrS hSR hstrip H hH hfix hc hpage
  let e : ProductTime r×HandleDisk ≃ₜ ProductTime r×FiniteCompression sign :=
    (Homeomorph.refl _).prodCongr (finiteCompressionHomeomorph sign).symm
  let N : C(ProductTime r×HandleDisk,sphere (0:StandardKirbyReference.E4) 1) :=
    F.comp ⟨e,e.continuous⟩
  refine ⟨N,(isClosedEmbedding_sphereCompressionStrip (sign 0) hr hrS hSR hstrip H hH hfix hc hpage).comp
    e.isClosedEmbedding,?_⟩
  intro d
  apply Subtype.ext
  change (cancellationBall (sign 0) hr _
    (compressionStrip (sign 0) hr hrS hSR hstrip H hH hfix hc (productTimeZero hr)
      ((finiteCompressionHomeomorph sign).symm d)):StandardKirbyReference.E4)=_
  rw [compressionStrip_zero (sign 0) hr hrS hSR hstrip H hH hfix hc hid]
  rfl

private theorem exists_productInterval (hr : 0<r) :
    ∃(η:ℝ), 0<η ∧ ∃j : C(Icc (-η) η,ProductTime r), Function.Injective j ∧
      ∀a,((j a).val:ℝ)=(a:ℝ) := by
  let U : Set ℝ := {a | |a|<1/2 ∧ |2*Real.arctan a|<r/2}
  have hU : IsOpen U := by
    have h1 : IsOpen {a : ℝ | |a|<1/2} := isOpen_lt continuous_abs continuous_const
    have h2 : IsOpen {a : ℝ | |2*Real.arctan a|<r/2} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have h0 : (0:ℝ)∈U := by
    change |(0:ℝ)|<1/2 ∧ |2*Real.arctan 0|<r/2
    simpa only [Real.arctan_zero,mul_zero,abs_zero] using And.intro (by norm_num : (0:ℝ)<1/2) (half_pos hr)
  obtain ⟨d,hd,hdU⟩:=Metric.isOpen_iff.mp hU 0 h0
  have hmem (a : Icc (-(d/2)) (d/2)) : (a:ℝ)∈U := by
    apply hdU
    rw [mem_ball_zero_iff,Real.norm_eq_abs]
    have ha : |(a:ℝ)|≤d/2 := abs_le.mpr ⟨by linarith [a.property.1],a.property.2⟩
    exact ha.trans_lt (by linarith)
  let j : C(Icc (-(d/2)) (d/2),ProductTime r) :=
    ⟨fun a=>⟨⟨a,⟨by linarith [(abs_lt.mp (hmem a).1).1],(abs_lt.mp (hmem a).1).2.le⟩⟩,(hmem a).2.le⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine ⟨d/2,half_pos hd,j,?_,fun _=>rfl⟩
  intro a b he
  exact Subtype.ext (congrArg (fun a : ProductTime r=>(a.val:ℝ)) he)

/-- Nondegenerate actual interval version: a positive normal radius is
constructed, not assumed, and the entire old disk marking is retained. -/
theorem exists_finiteIntervalProduct (sign : Fin 1→Bool) :
    ∃(η:ℝ), 0<η ∧∃N : C(Icc (-η) η×HandleDisk,sphere (0:StandardKirbyReference.E4) 1),
      IsClosedEmbedding N ∧ ∀a : Icc (-η) η,(a:ℝ)=0→∀d,N (a,d)=finiteSpanningDisk sign d := by
  obtain ⟨F,hF,hF0⟩:=exists_finiteNormalProduct sign
  obtain ⟨η,hη,j,hj,hjval⟩:=exists_productInterval (actualRadius_pos sign)
  let J : C(Icc (-η) η×HandleDisk,ProductTime (actualRadius sign)×HandleDisk) :=
    ⟨fun p=>(j p.1,p.2),(j.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨η,hη,F.comp J,hF.comp (J.continuous.isClosedEmbedding ?_),?_⟩
  · intro p q he
    apply Prod.ext
    · exact hj (congrArg (fun p : ProductTime (actualRadius sign)×HandleDisk=>p.1) he)
    · exact congrArg (fun p : ProductTime (actualRadius sign)×HandleDisk=>p.2) he
  · intro a ha d
    have hz : j a=productTimeZero (actualRadius_pos sign) := by
      apply Subtype.ext
      apply Subtype.ext
      exact (hjval a).trans ha
    change F (j a,d)=_
    rw [hz]
    exact hF0 d

end Poincare4D.CassonNormalProduct
