import Poincare4D.Freedman.Casson.FiniteCancellation.NegativeNormalStrip

/-! Pasting the actual normal strip over the ORIGINAL disk and its
actual negative outer annulus; the base is now strictly enlarged. -/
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

/-- A genuine compact quotient cover of the enlarged LITERAL source disk. -/
def expandedRepresentatives (sign : Fin 1→Bool) :
    C(FiniteCompression sign⊕NegativeSource,ExpandedDisk) :=
  ⟨Sum.elim (fun c=>oldInclusion (finiteCompressionHomeomorph sign c)) annulusBase,
    (((continuous_subtype_val.comp (finiteCompressionHomeomorph sign).continuous).subtype_mk _).sumElim (by
      unfold annulusBase
      apply Continuous.subtype_mk
      fun_prop))⟩

theorem surjective_expandedRepresentatives (sign : Fin 1→Bool) :
    Function.Surjective (expandedRepresentatives sign) := by
  intro x
  have hx : expandedDisk sign x∈range (finiteSpanningDisk sign)∪range (negativeAnnulus sign) := by
    rw [←range_expandedDisk]
    exact mem_range_self x
  rcases hx with ⟨d,hd⟩|⟨p,hp⟩
  · refine ⟨Sum.inl ((finiteCompressionHomeomorph sign).symm d),?_⟩
    apply (isClosedEmbedding_expandedDisk sign).injective
    change expandedDisk sign (oldInclusion (finiteCompressionHomeomorph sign
      ((finiteCompressionHomeomorph sign).symm d)))=expandedDisk sign x
    rw [Homeomorph.apply_symm_apply,expandedDisk_old,hd]
  · refine ⟨Sum.inr p,?_⟩
    apply (isClosedEmbedding_expandedDisk sign).injective
    change expandedDisk sign (annulusBase p)=expandedDisk sign x
    rw [expandedDisk_annulus,hp]

theorem expandedRepresentatives_cross_iff (sign : Fin 1→Bool) (c : FiniteCompression sign) (p : NegativeSource) :
    expandedRepresentatives sign (Sum.inl c)=expandedRepresentatives sign (Sum.inr p) ↔
      p.2=0 ∧ c=originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) p.1 := by
  have hboundary : finiteCompressionHomeomorph sign
      (originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) p.1)=
        originalCircleParameter p.1 :=
    compressionHomeomorph_originalOuterBoundary (sign 0) (radius_pos sign) (smallRadius_lt_pi sign)
      (radius_protected sign) (radius_strip sign) p.1
  constructor
  · intro he
    have hh:=congrArg (expandedDisk sign) he
    change expandedDisk sign (oldInclusion (finiteCompressionHomeomorph sign c))=
      expandedDisk sign (annulusBase p) at hh
    rw [expandedDisk_old,expandedDisk_annulus] at hh
    obtain ⟨ht,hd⟩:=(disk_eq_negativeAnnulus_iff sign _ p).mp hh
    exact ⟨ht,(finiteCompressionHomeomorph sign).injective (hd.trans hboundary.symm)⟩
  · rintro ⟨ht,rfl⟩
    apply (isClosedEmbedding_expandedDisk sign).injective
    change expandedDisk sign (oldInclusion (finiteCompressionHomeomorph sign _))=
      expandedDisk sign (annulusBase p)
    rw [expandedDisk_old,expandedDisk_annulus,hboundary,show p=(p.1,0) from Prod.ext rfl ht,
      negativeAnnulus_zero,disk_boundary_eq_outer]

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
theorem strip_boundary_match (a : ProductTime (radius sign)) (z : OuterCircle) :
    sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage
      (a,originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) z)=
        negativeNormalStrip sign (a,(z,0)) := by
  apply Subtype.ext
  change (cancellationBall (sign 0) (radius_pos sign) _
    (compressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc a
      (compressionRepresentatives (sign 0) (radius_pos sign) hrS hSR hstrip (Sum.inr (Sum.inr (z,0))))):StandardKirbyReference.E4)=_
  rw [compressionStrip_pieces]
  apply congrArg (fun x : Filled (sign 0) (radius_protected sign)=>
    (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign) x:StandardKirbyReference.E4))
  apply congrArg (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign)))
  apply congrArg (outerMark (sign 0))
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (outerMobius 0 (a.val:ℝ)*_)=
      normalRadius • (outerMobius (-(0:ℝ)/8) (a.val:ℝ)*_)
    rw [neg_zero,zero_div]

include hH hfix hpage in
def expandedStripPieces (a : ProductTime (radius sign)) :
    C(FiniteCompression sign⊕NegativeSource,S3) :=
  ⟨Sum.elim (fun c=>sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage (a,c))
      (fun p=>negativeNormalStrip sign (a,p)),
    (((sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage).continuous.comp
      (continuous_const.prodMk continuous_id)).sumElim
        ((negativeNormalStrip sign).continuous.comp (continuous_const.prodMk continuous_id)))⟩

include hH hfix hpage in
private theorem expandedStripPieces_factors (a : ProductTime (radius sign)) :
    Function.FactorsThrough (expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a)
      (expandedRepresentatives sign) := by
  intro p q he
  cases p with
  | inl p => cases q with
    | inl q =>
      have hval : (finiteCompressionHomeomorph sign p:Plane)=(finiteCompressionHomeomorph sign q:Plane) :=
        congrArg (fun x : ExpandedDisk=>(x:Plane)) he
      have h : p=q := (finiteCompressionHomeomorph sign).injective (Subtype.ext hval)
      exact congrArg (fun c=>expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a (Sum.inl c)) h
    | inr q =>
      obtain ⟨ht,rfl⟩:=(expandedRepresentatives_cross_iff sign p q).mp he
      change sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage
        (a,originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) q.1)=negativeNormalStrip sign (a,q)
      rw [show q=(q.1,0) from Prod.ext rfl ht]
      exact strip_boundary_match sign hrS hSR hstrip H hH hfix hc hpage a q.1
  | inr p => cases q with
    | inl q =>
      obtain ⟨ht,rfl⟩:=(expandedRepresentatives_cross_iff sign q p).mp he.symm
      change negativeNormalStrip sign (a,p)=sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage
        (a,originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) p.1)
      rw [show p=(p.1,0) from Prod.ext rfl ht]
      exact (strip_boundary_match sign hrS hSR hstrip H hH hfix hc hpage a p.1).symm
    | inr q =>
      have h : p=q := (isClosedEmbedding_negativeAnnulus sign).injective (by
        have hh:=congrArg (expandedDisk sign) he
        change expandedDisk sign (annulusBase p)=expandedDisk sign (annulusBase q) at hh
        rwa [expandedDisk_annulus,expandedDisk_annulus] at hh)
      exact congrArg (fun p=>expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a (Sum.inr p)) h

private theorem quotient_expandedRepresentatives : IsQuotientMap (expandedRepresentatives sign) :=
  (expandedRepresentatives sign).continuous.isClosedMap.isQuotientMap (expandedRepresentatives sign).continuous
    (surjective_expandedRepresentatives sign)

include hH hfix hpage in
def expandedCompressionStrip (a : ProductTime (radius sign)) : C(ExpandedDisk,S3) :=
  (quotient_expandedRepresentatives sign).lift
    (expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a)
    (expandedStripPieces_factors sign hrS hSR hstrip H hH hfix hc hpage a)

include hH hfix hpage in
theorem expandedCompressionStrip_pieces (a : ProductTime (radius sign)) (p : FiniteCompression sign⊕NegativeSource) :
    expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage a (expandedRepresentatives sign p)=
      expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a p :=
  congrArg (fun f : C(FiniteCompression sign⊕NegativeSource,S3)=>f p)
    ((quotient_expandedRepresentatives sign).lift_comp
      (expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage a)
      (expandedStripPieces_factors sign hrS hSR hstrip H hH hfix hc hpage a))

private theorem attach_injective : Function.Injective (handleAttach (radius sign)) := by
  intro p q h
  have hθ : p.1=q.1 := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    exact Subtype.ext (congrArg (fun p : HandleDisk×closedBall (0:Plane) (radius sign)=>(p.1:Plane)) h)
  exact Prod.ext hθ (congrArg (fun p : HandleDisk×closedBall (0:Plane) (radius sign)=>p.2) h)

private theorem protected_injective : Function.Injective (restrictedTube (sign 0) (radius_protected sign)) := by
  intro p q h
  have hh:=(ExplicitProtectedTube.isClosedEmbedding_tube (sign 0)).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus (sign 0)=>p.1) hh)
    (Subtype.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus (sign 0)=>(p.2:Plane)) hh))

include hH hfix hpage in
theorem old_negative_strip_fibers (a b : ProductTime (radius sign)) (c : FiniteCompression sign) (p : NegativeSource)
    (he : sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage (a,c)=
      negativeNormalStrip sign (b,p)) :
    a=b ∧ p.2=0 ∧ c=originalOuterBoundary (sign 0) (radius_pos sign) (radius_protected sign) (radius_strip sign) p.1 := by
  obtain ⟨q,rfl⟩:=surjective_compressionRepresentatives (sign 0) (radius_pos sign) hrS hSR hstrip c
  have hf : compressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc a
      (compressionRepresentatives (sign 0) (radius_pos sign) hrS hSR hstrip q)=
        adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
          (outerMark (sign 0) (p.1,negativeStripNormal (sign 0) b.val p)) := by
    apply (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign)).injective
    exact Subtype.ext (congrArg (fun x : S3=>(x:StandardKirbyReference.E4)) he)
  rw [compressionStrip_pieces] at hf
  cases q with
  | inl q =>
    obtain ⟨u,_,hu⟩ := (adjunction_cell_eq_lower_iff (handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
      (protected_injective sign) (q.2,Round6ActualCapNeighborhood.edge (radius_pos sign) q.1 (productTimeValue a))
        (outerMark (sign 0) (p.1,negativeStripNormal (sign 0) b.val p))).mp hf
    apply False.elim
    apply ExplicitProtectedTube.tube_avoids_collar (sign 0)
      (u.1,Set.inclusion (closedBall_subset_closedBall (radius_protected sign).le) u.2)
    rw [show (ExplicitProtectedTube.tube (sign 0)
      (u.1,Set.inclusion (closedBall_subset_closedBall (radius_protected sign).le) u.2):Space (sign 0))=_ from hu]
    exact ⟨(_,0),GlobalPlumbingCollar.collar_zero (sign 0) _⟩
  | inr q => cases q with
    | inl q =>
      have hh:=Manifold.Attachment.adjunctionLower_injective (handleAttach (radius sign))
        (restrictedTube (sign 0) (radius_protected sign)) (attach_injective sign) hf
      have hp:=action_page_outer_norm (sign 0) (productTimeValue a:ℝ)
        (H (chordParameter (radius_pos sign) (by linarith [radius_pos sign]) (productTimeValue a)) q.val.val)
        ((hpage _ _).mpr q.property) (p.1,negativeStripNormal (sign 0) b.val p) (Subtype.ext hh)
      exact (ne_of_lt (negativeStripNormal_norm_lt (sign 0) b.val p) hp).elim
    | inr q =>
      have hh:=Manifold.Attachment.adjunctionLower_injective (handleAttach (radius sign))
        (restrictedTube (sign 0) (radius_protected sign)) (attach_injective sign) hf
      have hm:=(isClosedEmbedding_outerMark (sign 0)).injective hh
      have hz : q.1=p.1 := congrArg (fun x : OuterTorus=>x.1) hm
      have hn:=congrArg (fun x : OuterTorus=>(x.2:Plane)) hm
      change normalRadius • (outerMobius (q.2:ℝ) (a.val:ℝ)*_)=
        normalRadius • (outerMobius (-(p.2:ℝ)/8) (b.val:ℝ)*_) at hn
      rw [hz] at hn
      have hphase : (surfacePhase (sign 0) (outerBase p.1):Plane)≠0 :=
        norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
      have hn':=mul_right_cancel₀ hphase ((smul_right_injective Plane
        (by norm_num [normalRadius] : normalRadius≠0)) hn)
      have habs (a : ProductTime (radius sign)) : |(a.val:ℝ)|<1 := by
        rw [abs_lt]; constructor <;> linarith [a.val.property.1,a.val.property.2]
      have ht:=outerMobius_injective (habs a) (habs b) hn'
      have hp0 : p.2=0 := by
        apply Subtype.ext
        change (p.2:ℝ)=0
        linarith [ht.1,q.2.property.1,p.2.property.1]
      have hq0 : q.2=0 := by
        apply Subtype.ext
        change (q.2:ℝ)=0
        linarith [ht.1,q.2.property.1,p.2.property.1]
      refine ⟨Subtype.ext (Subtype.ext ht.2),hp0,?_⟩
      rw [show q=(p.1,0) from Prod.ext hz hq0]
      rfl

include hH hfix hpage in
theorem continuous_expandedCompressionStrip : Continuous
    (fun p : ProductTime (radius sign)×ExpandedDisk=>
      expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2) := by
  apply (quotient_expandedRepresentatives sign).continuous_lift_prod_right
  have ho : Continuous (fun p : ProductTime (radius sign)×FiniteCompression sign=>
      sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage p) :=
    (sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage).continuous
  have hn : Continuous (fun p : ProductTime (radius sign)×NegativeSource=>negativeNormalStrip sign p) :=
    (negativeNormalStrip sign).continuous
  have he : Continuous (fun p : ProductTime (radius sign)×(FiniteCompression sign⊕NegativeSource)=>
      expandedStripPieces sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2) := by
    convert (ho.sumElim hn).comp Homeomorph.prodSumDistrib.continuous using 1
    ext p
    rcases p with ⟨a,p|p⟩ <;> rfl
  convert he using 1
  funext p
  exact expandedCompressionStrip_pieces sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2

include hH hfix hpage in
theorem injective_expandedCompressionStrip : Function.Injective
    (fun p : ProductTime (radius sign)×ExpandedDisk=>
      expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ he
  obtain ⟨p,rfl⟩:=surjective_expandedRepresentatives sign p
  obtain ⟨q,rfl⟩:=surjective_expandedRepresentatives sign q
  change expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage a (expandedRepresentatives sign p)=
    expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage b (expandedRepresentatives sign q) at he
  rw [expandedCompressionStrip_pieces,expandedCompressionStrip_pieces] at he
  cases p with
  | inl p => cases q with
    | inl q =>
      have hh:=(isClosedEmbedding_sphereCompressionStrip (sign 0) (radius_pos sign) hrS hSR hstrip H hH hfix hc hpage).injective he
      apply Prod.ext
      · exact congrArg (fun x : ProductTime (radius sign)×FiniteCompression sign=>x.1) hh
      · exact congrArg (fun x=>expandedRepresentatives sign (Sum.inl x)) (congrArg Prod.snd hh)
    | inr q =>
      have hh:=old_negative_strip_fibers sign hrS hSR hstrip H hH hfix hc hpage a b p q he
      exact Prod.ext hh.1 ((expandedRepresentatives_cross_iff sign p q).mpr hh.2)
  | inr p => cases q with
    | inl q =>
      have hh:=old_negative_strip_fibers sign hrS hSR hstrip H hH hfix hc hpage b a q p he.symm
      exact Prod.ext hh.1.symm ((expandedRepresentatives_cross_iff sign q p).mpr hh.2).symm
    | inr q =>
      have hh:=injective_negativeNormalStrip sign he
      apply Prod.ext
      · exact congrArg (fun x : ProductTime (radius sign)×NegativeSource=>x.1) hh
      · exact congrArg (fun x=>expandedRepresentatives sign (Sum.inr x)) (congrArg Prod.snd hh)

include hH hfix hpage in
theorem isClosedEmbedding_expandedCompressionStrip : IsClosedEmbedding
    (fun p : ProductTime (radius sign)×ExpandedDisk=>
      expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage p.1 p.2) :=
  (continuous_expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage).isClosedEmbedding
    (injective_expandedCompressionStrip sign hrS hSR hstrip H hH hfix hc hpage)

end Family
end Poincare4D.CassonNormalProduct
