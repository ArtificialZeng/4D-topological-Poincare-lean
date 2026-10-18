import Poincare4D.Freedman.Casson.FiniteCancellation.OuterMatchedStrip

/-! All original compression pieces, pasted at the ORIGINAL whole
attaching circles with a single common transverse parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorCompressionOuterPieces GeneratorCentralEmbedding GeneratorCompressionBoundary
open Round6ActualCapNeighborhood
variable {r S : ℝ}

abbrev ProductTime (r : ℝ) := {a : OuterTime | |outerAngle a|≤r/2}

instance compactProductTime : CompactSpace (ProductTime r) :=
  isCompact_iff_compactSpace.mp (isClosed_le (by unfold outerAngle; fun_prop) continuous_const).isCompact

def productTimeValue (a : ProductTime r) : Transverse r :=
  ⟨outerAngle a.val,by
    have h : |outerAngle a.val|≤r/2 := a.property
    exact ⟨by linarith [(abs_le.mp h).1],(abs_le.mp h).2⟩⟩

private theorem continuous_productTimeValue : Continuous (productTimeValue (r:=r)) := by
  apply Continuous.subtype_mk
  unfold outerAngle
  fun_prop

section Family
variable (negative : Bool) (hr : 0<r) (hrS : 3*r/2<S)
  (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius)
  (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
  (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
    ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hr (by linarith) hSR q p))
  (hfix : ∀q x,x∉ExplicitProtectedTube.interiorTube negative '' range (closedTubeSupport negative hSR)→H q x=x)
  (hc : Continuous (fun p : Ioo (0:ℝ) S × BoundarySpace negative => H p.1 p.2))
  (hpage : ∀q x,((H q x:BoundarySpace negative):Space negative)∈surfaceSet negative ↔
    (x:Space negative)∈surfaceSet negative)

abbrev StripPieces := CapSource ⊕ PageKept negative ((show r<S by linarith).trans hSR) ⊕
    GeneratorOutsideSurface.OuterCircle×unitInterval

def compressionRepresentatives :
    C(StripPieces negative hr hrS hSR,Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)) :=
  ⟨Sum.elim (adjunctionCell capAttach (keptAttach negative _ hr _))
      (Sum.elim (fun x=>adjunctionLower (i:=capAttach) (keptAttach negative _ hr _) x.val)
        (outerMap negative hr _ _)),
    (continuous_adjunctionCell _ _).sumElim
      (((continuous_adjunctionLower _ _).comp continuous_subtype_val).sumElim
        (outerMap negative hr _ _).continuous)⟩

theorem surjective_compressionRepresentatives :
    Function.Surjective (compressionRepresentatives negative hr hrS hSR hstrip) := by
  intro p
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p => exact ⟨Sum.inl p,rfl⟩
    | inr p =>
      rcases p.property.1 with h|⟨q,hq⟩
      · exact ⟨Sum.inr (Sum.inl ⟨p,h⟩),rfl⟩
      · refine ⟨Sum.inr (Sum.inr q),?_⟩
        apply congrArg (adjunctionLower (i:=capAttach) (keptAttach negative _ hr _))
        exact Subtype.ext (Subtype.ext hq)

def stripPieces (a : ProductTime r) :
    C(StripPieces negative hr hrS hSR,Filled negative ((show r<S by linarith).trans hSR)) :=
  ⟨Sum.elim (fun p=>capProduct negative _ hr (p.1,p.2,productTimeValue a))
    (Sum.elim (fun p=>pageStrip negative hr hrS hSR H hc (productTimeValue a,p))
      (fun p=>adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
        (outerStrip negative (a.val,p)).val)),
    ((capProduct negative _ hr).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).sumElim
      (((pageStrip negative hr hrS hSR H hc).continuous.comp
        (continuous_const.prodMk continuous_id)).sumElim
        ((continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp
          ((outerStrip negative).continuous.comp (continuous_const.prodMk continuous_id)))))⟩

private theorem capAttach_injective : Function.Injective capAttach := by
  intro a b h
  apply Prod.ext
  · exact congrArg (fun p : CapSource=>p.1) h
  · apply (AddCircle.homeomorphCircle one_ne_zero).injective
    exact Subtype.ext (congrArg (fun p : CapSource=>(p.2:Plane)) h)

include hH in
private theorem cap_page_compatible (a : ProductTime r) (p : CapSource)
    (q : PageKept negative ((show r<S by linarith).trans hSR))
    (he : compressionRepresentatives negative hr hrS hSR hstrip (Sum.inl p)=
      compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inl q))) :
    stripPieces negative hr hrS hSR H hc a (Sum.inl p)=
      stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inl q)) := by
  have hh:=congrArg (compressionMap negative ((show r<S by linarith).trans hSR) hr
    ((show r<S by linarith).le.trans hstrip)) he
  obtain ⟨s,hs,hq⟩:=(cap_eq_kept_iff negative _ hr _ p q.val).mp hh
  change adjunctionCell _ _ (p.2,edge hr p.1 (productTimeValue a))=
    adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
      (boundaryAction negative (_,H _ q.val.val)).val
  rw [←hq,rotatedRadius_keptAttach negative hr hrS hSR hstrip H hH]
  rw [←hs]
  exact adjunction_coherence (handleAttach r) (restrictedTube negative _)
    (s.2,edge hr s.1 (productTimeValue a))

include hfix in
private theorem page_outer_compatible (a : ProductTime r)
    (q : PageKept negative ((show r<S by linarith).trans hSR))
    (p : GeneratorOutsideSurface.OuterCircle×unitInterval)
    (he : compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inl q))=
      compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inr p))) :
    stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inl q))=
      stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inr p)) := by
  have hq:=Manifold.Attachment.adjunctionLower_injective capAttach (keptAttach negative _ hr _)
    capAttach_injective he
  have hp : (outerAnnulus negative p:Space negative)∈surfaceSet negative := by
    have h:=q.property
    change (q.val.val:Space negative)∈surfaceSet negative at h
    have hh:=congrArg (fun x : KeptSurface negative _=>(x.val:Space negative)) hq
    rwa [hh] at h
  have ht : p.2=1 := (outerAnnulus_mem_surfaceSet_iff negative p).mp hp
  have hb : q.val.val=outerAnnulus negative p := congrArg Subtype.val hq
  change adjunctionLower (i:=handleAttach r) (restrictedTube negative _)
    (boundaryAction negative (_,H _ q.val.val)).val=
      adjunctionLower (i:=handleAttach r) (restrictedTube negative _) (outerStrip negative (a.val,p)).val
  apply congrArg (adjunctionLower (i:=handleAttach r) (restrictedTube negative _))
  apply congrArg Subtype.val
  rw [hb,show p=(p.1,1) from Prod.ext rfl ht,outerStrip_one]
  have heq : outerAnnulus negative (p.1,1)=Round7ActualUncutBoundary.outerBoundary negative
    (p.1,⟨normalRadius • (GeneratorOutsideSurface.surfacePhase negative
      (GeneratorOutsideSurface.outerBase p.1):Plane),by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]⟩) := by
    apply Subtype.ext
    apply congrArg (outerMark negative)
    apply Prod.ext
    · rfl
    · apply Subtype.ext; exact one_smul _ _
  rw [heq,boundaryRadius_outer_fixed negative hSR H hfix]
  rfl

private theorem keptAttach_injective : Function.Injective
    (keptAttach negative ((show r<S by linarith).trans hSR) hr ((show r<S by linarith).le.trans hstrip)) := by
  intro a b he
  have hp := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (congrArg Subtype.val he)
  have hθ := congrArg Prod.fst hp
  have hw := congrArg (fun q=> (q.2:Plane).re) hp
  have hw' : (if a.1 then r else -r)=(if b.1 then r else -r) := by
    simpa only [endNormal,Set.inclusion,Complex.ofReal_re] using hw
  have hab : a.1=b.1 := by
    cases ha : a.1 <;> cases hb : b.1 <;> try rfl
    all_goals simp only [ha,hb,Bool.false_eq_true,↓reduceIte] at hw'; linarith
  exact Prod.ext hab hθ

include hH hfix in
private theorem stripPieces_factors (a : ProductTime r) :
    Function.FactorsThrough (stripPieces negative hr hrS hSR H hc a)
      (compressionRepresentatives negative hr hrS hSR hstrip) := by
  intro p q he
  cases p with
  | inl p => cases q with
    | inl q =>
      have h:=Manifold.Attachment.adjunctionCell_injective capAttach (keptAttach negative _ hr _)
        (keptAttach_injective negative hr hrS hSR hstrip) he
      exact congrArg (fun p=>stripPieces negative hr hrS hSR H hc a (Sum.inl p)) h
    | inr q => cases q with
      | inl q => exact cap_page_compatible negative hr hrS hSR hstrip H hH hc a p q he
      | inr q => exact ((caps_ne_outer negative hr _ _ p q) he).elim
  | inr p => cases p with
    | inl p => cases q with
      | inl q => exact (cap_page_compatible negative hr hrS hSR hstrip H hH hc a q p he.symm).symm
      | inr q => cases q with
        | inl q =>
          have h:=Manifold.Attachment.adjunctionLower_injective capAttach (keptAttach negative _ hr _)
            capAttach_injective he
          exact congrArg (fun x=>stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inl x))) (Subtype.ext h)
        | inr q => exact page_outer_compatible negative hr hrS hSR hstrip H hfix hc a p q he
    | inr p => cases q with
      | inl q => exact ((caps_ne_outer negative hr _ _ q p) he.symm).elim
      | inr q => cases q with
        | inl q => exact (page_outer_compatible negative hr hrS hSR hstrip H hfix hc a q p he.symm).symm
        | inr q =>
          have h:=injective_outerMap negative hr _ _ he
          exact congrArg (fun p=>stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inr p))) h

private theorem quotient_compressionRepresentatives :
    IsQuotientMap (compressionRepresentatives negative hr hrS hSR hstrip) :=
  (compressionRepresentatives negative hr hrS hSR hstrip).continuous.isClosedMap.isQuotientMap
    (compressionRepresentatives negative hr hrS hSR hstrip).continuous
    (surjective_compressionRepresentatives negative hr hrS hSR hstrip)

include hH hfix in
/-- The entire original compression source, not just individual page
patches, has a single well-defined normal strip. -/
def compressionStrip (a : ProductTime r) :
    C(Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip),Filled negative ((show r<S by linarith).trans hSR)) :=
  (quotient_compressionRepresentatives negative hr hrS hSR hstrip).lift
    (stripPieces negative hr hrS hSR H hc a)
    (stripPieces_factors negative hr hrS hSR hstrip H hH hfix hc a)

include hH hfix in
theorem compressionStrip_pieces (a : ProductTime r) (p : StripPieces negative hr hrS hSR) :
    compressionStrip negative hr hrS hSR hstrip H hH hfix hc a
      (compressionRepresentatives negative hr hrS hSR hstrip p)=
      stripPieces negative hr hrS hSR H hc a p :=
  congrArg (fun f : C(StripPieces negative hr hrS hSR,Filled negative _)=>f p)
    ((quotient_compressionRepresentatives negative hr hrS hSR hstrip).lift_comp
      (stripPieces negative hr hrS hSR H hc a)
      (stripPieces_factors negative hr hrS hSR hstrip H hH hfix hc a))

private theorem continuous_stripPieces : Continuous
    (fun p : ProductTime r × StripPieces negative hr hrS hSR=>
      stripPieces negative hr hrS hSR H hc p.1 p.2) := by
  let e : ProductTime r × StripPieces negative hr hrS hSR ≃ₜ
      (ProductTime r×CapSource) ⊕
        ((ProductTime r×PageKept negative ((show r<S by linarith).trans hSR)) ⊕
          (ProductTime r×GeneratorOutsideSurface.OuterCircle×unitInterval)) :=
    Homeomorph.prodSumDistrib.trans (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.prodSumDistrib)
  have hcap : Continuous (fun p : ProductTime r×CapSource=>
      capProduct negative ((show r<S by linarith).trans hSR) hr
        (p.2.1,p.2.2,productTimeValue p.1)) :=
    (capProduct negative _ hr).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk
          (continuous_productTimeValue.comp continuous_fst)))
  have hp : Continuous (fun p : ProductTime r×PageKept negative ((show r<S by linarith).trans hSR)=>
      pageStrip negative hr hrS hSR H hc (productTimeValue p.1,p.2)) :=
    (pageStrip negative hr hrS hSR H hc).continuous.comp
      ((continuous_productTimeValue.comp continuous_fst).prodMk continuous_snd)
  have ho : Continuous (fun p : ProductTime r×GeneratorOutsideSurface.OuterCircle×unitInterval=>
      adjunctionLower (i:=handleAttach r) (restrictedTube negative ((show r<S by linarith).trans hSR))
        (outerStrip negative (p.1.val,p.2)).val) :=
    (continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp
      ((outerStrip negative).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  convert (hcap.sumElim (hp.sumElim ho)).comp e.continuous using 1
  ext p
  rcases p with ⟨a,p|p|p⟩ <;> rfl

include hH hfix in
theorem continuous_compressionStrip : Continuous
    (fun p : ProductTime r × Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)=>
      compressionStrip negative hr hrS hSR hstrip H hH hfix hc p.1 p.2) := by
  apply (quotient_compressionRepresentatives negative hr hrS hSR hstrip).continuous_lift_prod_right
  convert continuous_stripPieces negative hr hrS hSR H hc using 1
  ext p
  exact compressionStrip_pieces negative hr hrS hSR hstrip H hH hfix hc p.1 p.2

include hH hfix hpage in
theorem compressionStrip_mem_sphere (a : ProductTime r)
    (p : Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)) :
    (GeneratorCompressionSphere.cancellationBall negative hr ((show r<S by linarith).trans hSR)
      (compressionStrip negative hr hrS hSR hstrip H hH hfix hc a p):StandardKirbyReference.E4)∈sphere 0 1 := by
  obtain ⟨p,rfl⟩:=surjective_compressionRepresentatives negative hr hrS hSR hstrip p
  rw [compressionStrip_pieces]
  cases p with
  | inl p => exact capProduct_mem_sphere negative _ hr (p.1,p.2,productTimeValue a)
  | inr p => cases p with
    | inl p => exact pageStrip_mem_sphere negative hr hrS hSR hstrip H hH hc hpage (productTimeValue a,p)
    | inr p =>
      apply parent_mem_sphere_of_not_openTube negative hr _
      rintro ⟨q,hq⟩
      apply ExplicitProtectedTube.tube_avoids_collar negative
        (q.1,⟨q.2,ball_subset_closedBall (ball_subset_ball ((show r<S by linarith).trans hSR).le q.2.property)⟩)
      have he:=congrArg (fun x : BoundarySpace negative=>(x:Space negative)) hq
      rw [show (ExplicitProtectedTube.tube negative
        (q.1,⟨q.2,ball_subset_closedBall (ball_subset_ball ((show r<S by linarith).trans hSR).le q.2.property)⟩):Space negative)=
          (outerStrip negative (a.val,p):Space negative) from he]
      exact ⟨(_,0),GlobalPlumbingCollar.collar_zero negative _⟩

end Family
end Poincare4D.CassonNormalProduct
