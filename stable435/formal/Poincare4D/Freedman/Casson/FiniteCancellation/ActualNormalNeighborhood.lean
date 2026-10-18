import Poincare4D.Freedman.Casson.FiniteCancellation.ExpandedCompressionStrip
import Poincare4D.CocoreBall

/-! The expanded BASE gives an actual open ambient S3 neighborhood of
EVERY point of the SAME old disk, including its original outer edge. -/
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
open GeneratorOutsideSurface Round7FiniteOuterDiskRead Round7PageChartFromCoordinates CassonDiskExtension

private theorem negativeNormalStrip_zero (sign : Fin 1→Bool) (p : NegativeSource) :
    negativeNormalStrip sign (productTimeZero (radius_pos sign),p)=negativeAnnulus sign p := by
  apply congrArg (finiteOuter sign)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (outerMobius (-(p.2:ℝ)/8) 0*(surfacePhase (sign 0) (outerBase p.1):Plane))=
      (-(p.2:ℝ)*depth) • (surfacePhase (sign 0) (outerBase p.1):Plane)
    rw [outerMobius_zero]
    simp only [depth,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg]
    ring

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
  (hid : H ⟨radius sign,radius_pos sign,by linarith [radius_pos sign]⟩=Homeomorph.refl _)

include hH hfix hpage hid in
theorem expandedCompressionStrip_zero (x : ExpandedDisk) :
    expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage (productTimeZero (radius_pos sign)) x=
      expandedDisk sign x := by
  obtain ⟨p,rfl⟩:=surjective_expandedRepresentatives sign x
  rw [expandedCompressionStrip_pieces]
  cases p with
  | inl c =>
    change sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage
      (productTimeZero (radius_pos sign),c)=expandedDisk sign (oldInclusion (finiteCompressionHomeomorph sign c))
    rw [expandedDisk_old]
    apply Subtype.ext
    change (cancellationBall (sign 0) (radius_pos sign) _
      (compressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc (productTimeZero (radius_pos sign)) c):StandardKirbyReference.E4)=_
    rw [compressionStrip_zero (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hid]
    change _=(finiteSphereCompression sign ((finiteCompressionHomeomorph sign).symm
      (finiteCompressionHomeomorph sign c)):StandardKirbyReference.E4)
    rw [Homeomorph.symm_apply_apply]
    rfl
  | inr p =>
    change negativeNormalStrip sign (productTimeZero (radius_pos sign),p)=expandedDisk sign (annulusBase p)
    rw [negativeNormalStrip_zero,expandedDisk_annulus]
end Family

/-- A genuinely open set of transverse parameters around zero. -/
def normalTimeRegion (r : ℝ) : Set ℝ := {a | |a|<1/2 ∧ |2*Real.arctan a|<r/2}

theorem isOpen_normalTimeRegion (r : ℝ) : IsOpen (normalTimeRegion r) := by
  have h1 : IsOpen {a : ℝ | |a|<1/2} := isOpen_lt continuous_abs continuous_const
  have h2 : IsOpen {a : ℝ | |2*Real.arctan a|<r/2} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

def normalOpenSource (r : ℝ) : Set E3 := CocoreBall.linearCoordinates.symm ⁻¹'
  (normalTimeRegion r ×ˢ ball (0:Plane) expandedRadius)

theorem isOpen_normalOpenSource (r : ℝ) : IsOpen (normalOpenSource r) :=
  ((isOpen_normalTimeRegion r).prod isOpen_ball).preimage CocoreBall.linearCoordinates.symm.continuous

def normalSourceParameters (r : ℝ) : C(normalOpenSource r,ProductTime r×ExpandedDisk) where
  toFun p :=
    let a := (CocoreBall.linearCoordinates.symm p.val).1
    let z := (CocoreBall.linearCoordinates.symm p.val).2
    (⟨⟨a,⟨by
      have h:=(abs_lt.mp p.property.1.1).1
      dsimp [a]
      linarith,(abs_lt.mp p.property.1.1).2.le⟩⟩,p.property.1.2.le⟩,
      ⟨z,ball_subset_closedBall p.property.2⟩)
  continuous_toFun := by
    have hcoord : Continuous (fun p : normalOpenSource r=>CocoreBall.linearCoordinates.symm p.val) :=
      CocoreBall.linearCoordinates.symm.continuous.comp continuous_subtype_val
    exact ((hcoord.fst.subtype_mk _).subtype_mk _).prodMk (hcoord.snd.subtype_mk _)

theorem injective_normalSourceParameters (r : ℝ) : Function.Injective (normalSourceParameters r) := by
  intro p q he
  apply Subtype.ext
  apply CocoreBall.linearCoordinates.symm.injective
  apply Prod.ext
  · exact congrArg (fun p : ProductTime r×ExpandedDisk=>(p.1.val:ℝ)) he
  · exact congrArg (fun p : ProductTime r×ExpandedDisk=>(p.2:Plane)) he

private theorem zero_mem_normalTimeRegion {r : ℝ} (hr : 0<r) : (0:ℝ)∈normalTimeRegion r := by
  change |(0:ℝ)|<1/2 ∧ |2*Real.arctan 0|<r/2
  simpa only [Real.arctan_zero,mul_zero,abs_zero] using And.intro (by norm_num : (0:ℝ)<1/2) (half_pos hr)

private theorem oldCoordinates_mem {r : ℝ} (hr : 0<r) (d : HandleDisk) :
    CocoreBall.linearCoordinates (0,(d:Plane))∈normalOpenSource r := by
  change CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (0,(d:Plane)))∈
    (normalTimeRegion r ×ˢ ball (0:Plane) expandedRadius)
  rw [Homeomorph.symm_apply_apply]
  exact ⟨zero_mem_normalTimeRegion hr,mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp d.property).trans_lt (by norm_num [expandedRadius]))⟩

/-- An actual OPEN ambient neighborhood map, preserving every original
disk parameter. Its image contains the entire old disk, including its edge. -/
theorem exists_actual_normal_neighborhood (sign : Fin 1→Bool) :
    ∃N : C(normalOpenSource (radius sign),S3), IsOpenEmbedding N ∧
      ∀d : HandleDisk, ∃p : normalOpenSource (radius sign),
        p.val=CocoreBall.linearCoordinates (0,(d:Plane)) ∧ N p=finiteSpanningDisk sign d := by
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
  refine ⟨N,Round7PageChartFromCoordinates.openEmbedding (isOpen_normalOpenSource r) N hN,?_⟩
  intro d
  let p : normalOpenSource r:=⟨CocoreBall.linearCoordinates (0,(d:Plane)),oldCoordinates_mem hr d⟩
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

end Poincare4D.CassonNormalProduct
