import Poincare4D.Freedman.Casson.FiniteCancellation.CompressionNormalStrip

/-! Whole-source fibers of the actual compression strip. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorCompressionOuterPieces GeneratorCompressionBoundary GeneratorOutsideSurface
open Round6ActualCapNeighborhood Round7ActualUncutBoundary
variable {r S : ℝ}

private theorem tube_injective (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (restrictedTube negative hr) := by
  intro p q h
  have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus negative=>p.1) he) (Subtype.ext
    (congrArg (fun p : ExplicitProtectedTube.SolidTorus negative=>(p.2:Plane)) he))

private theorem handle_injective : Function.Injective (handleAttach r) := by
  intro p q h
  have hθ : p.1=q.1 := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    exact Subtype.ext (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>(p.1:Plane)) h)
  exact Prod.ext hθ (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>p.2) h)

private theorem timeValue_injective : Function.Injective (productTimeValue (r:=r)) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply Real.arctan_injective
  have hh:=congrArg (fun v : Transverse r=>(v:ℝ)) h
  change 2*Real.arctan (a.val:ℝ)=2*Real.arctan (b.val:ℝ) at hh
  linarith

private theorem time_small (hr : 0<r) (hrS : 3*r/2<S)
    (hstrip : S≤GeneratorOutsideRibbon.radius) (a : ProductTime r) :
    |(productTimeValue a:ℝ)|<1 := by
  have hgap : BoundaryPeriodicLocal.gap<1 := by
    norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
  have hs1 : S<1 := hstrip.trans_lt
    ((GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local).trans hgap)
  have hv : |(productTimeValue a:ℝ)|≤r/2 := a.property
  linarith

/-- The imaginary normal coordinate of an actual closed-tube intersection
recovers the common page action parameter. -/
theorem action_page_tube_im (negative : Bool) (hr : 0<r) (hrS : 3*r/2<S)
    (hSR : S<ExplicitProtectedTube.radius negative) (hstrip : S≤GeneratorOutsideRibbon.radius)
    (v : Transverse r) (y : BoundarySpace negative) (hy : (y:Space negative)∈surfaceSet negative)
    (p : loopCircle×closedBall (0:Plane) r)
    (he : boundaryAction negative ((v:ℝ),y)=ExplicitProtectedTube.tube negative
      (p.1,Set.inclusion (closedBall_subset_closedBall ((show r<S by linarith).trans hSR).le) p.2)) :
    (p.2:Plane).im=(v:ℝ) := by
  let w : Plane := ⟨(p.2:Plane).re,(p.2:Plane).im-(v:ℝ)⟩
  have hpNorm := mem_closedBall_zero_iff.mp p.2.property
  have hvabs : |(v:ℝ)|≤r/2 := abs_le.mpr ⟨by linarith [v.property.1],v.property.2⟩
  have hwNorm : ‖w‖<S := by
    have hh : w=(p.2:Plane)-((v:ℝ):Plane)*Complex.I := by apply Complex.ext <;> simp [w]
    rw [hh]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith
  let wp : ball (0:Plane) (ExplicitProtectedTube.radius negative) :=
    ⟨w,mem_ball_zero_iff.mpr (hwNorm.trans hSR)⟩
  let pp : TubeDomain negative := (p.1,⟨p.2,mem_ball_zero_iff.mpr
    (hpNorm.trans_lt ((show r<S by linarith).trans hSR))⟩)
  have hact := boundaryAction_interiorTube negative (-(v:ℝ)) pp wp (by
    apply Complex.ext <;> simp [wp,w,pp,sub_eq_add_neg])
  have hyw : y=ExplicitProtectedTube.interiorTube negative (p.1,wp) := by
    have hh:=congrArg (fun z=>boundaryAction negative (-(v:ℝ),z)) he
    change _=boundaryAction negative (-(v:ℝ),ExplicitProtectedTube.interiorTube negative pp) at hh
    rw [hact] at hh
    apply Subtype.ext
    have hh':=congrArg (fun z : BoundarySpace negative=>(z:Space negative)) hh
    change parentAction negative (-(v:ℝ),parentAction negative ((v:ℝ),_))=_ at hh'
    rwa [parentAction_add,neg_add_cancel,parentAction_zero] at hh'
  have hwpage : (ExplicitProtectedTube.interiorTube negative (p.1,wp):Space negative)∈surfaceSet negative := hyw ▸ hy
  have hu : |w.re|≤GeneratorOutsideRibbon.radius := (Complex.abs_re_le_norm w).trans (hwNorm.le.trans hstrip)
  have hsmall : GeneratorOutsideRibbon.radius<1 := by
    have hgap : BoundaryPeriodicLocal.gap<1 := by norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
    exact (GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local).trans hgap
  have hv' : |w.im|<1 := (Complex.abs_im_le_norm w).trans_lt (hwNorm.trans_le (hstrip.trans hsmall.le))
  have him : w.im=0 := (periodicFamily_mem_surfaceSet_iff negative p.1 _ hu hv').mp hwpage
  simpa only [w,sub_eq_zero] using him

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

include hH hpage in
theorem cap_page_strip_fibers (a b : ProductTime r) (p : CapSource)
    (q : PageKept negative ((show r<S by linarith).trans hSR))
    (he : stripPieces negative hr hrS hSR H hc a (Sum.inl p)=
      stripPieces negative hr hrS hSR H hc b (Sum.inr (Sum.inl q))) :
    a=b ∧ compressionRepresentatives negative hr hrS hSR hstrip (Sum.inl p)=
      compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inl q)) := by
  obtain ⟨s,hs,hsq⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative _)
    (tube_injective negative _) (p.2,edge hr p.1 (productTimeValue a))
      (boundaryAction negative (_,H _ q.val.val)).val).mp he
  have hn : s.2=edge hr p.1 (productTimeValue a) := congrArg Prod.snd hs
  have heq : boundaryAction negative ((productTimeValue b:ℝ),H (chordParameter hr (by linarith) (productTimeValue b)) q.val.val)=
      ExplicitProtectedTube.tube negative (s.1,Set.inclusion (closedBall_subset_closedBall
        ((show r<S by linarith).trans hSR).le) (edge hr p.1 (productTimeValue a))) := by
    apply Subtype.ext
    change _=restrictedTube negative ((show r<S by linarith).trans hSR) (s.1,edge hr p.1 (productTimeValue a))
    rw [←hn]
    exact hsq.symm
  have hv := action_page_tube_im negative hr hrS hSR hstrip (productTimeValue b)
    (H _ q.val.val) ((hpage _ _).mpr q.property) (s.1,edge hr p.1 (productTimeValue a)) heq
  have hv' : productTimeValue a=productTimeValue b := by
    apply Subtype.ext
    exact hv
  have hab : a=b := timeValue_injective hv'
  subst b
  let c : Bool×loopCircle := (p.1,s.1)
  have hqa : keptAttach negative ((show r<S by linarith).trans hSR) hr
    ((show r<S by linarith).le.trans hstrip) c=q.val := by
    apply Subtype.ext
    apply (H (chordParameter hr (by linarith) (productTimeValue a))).injective
    apply Subtype.ext
    apply (parentActionHomeomorph negative (productTimeValue a:ℝ)).injective
    exact congrArg (fun z : BoundarySpace negative=>(z:Space negative))
      ((rotatedRadius_keptAttach negative hr hrS hSR hstrip H hH (productTimeValue a) c).trans heq.symm)
  have hpc : capAttach c=p := Prod.ext rfl (congrArg Prod.fst hs)
  refine ⟨rfl,?_⟩
  rw [←hpc]
  change adjunctionCell capAttach _ (capAttach c)=adjunctionLower (i:=capAttach) _ q.val
  rw [←hqa]
  exact adjunction_coherence capAttach (keptAttach negative _ hr _) c

private theorem cap_outer_strip_ne (a b : ProductTime r) (p : CapSource)
    (q : OuterCircle×unitInterval) :
    stripPieces negative hr hrS hSR H hc a (Sum.inl p)≠
      stripPieces negative hr hrS hSR H hc b (Sum.inr (Sum.inr q)) := by
  intro he
  obtain ⟨s,_,hsq⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative _)
    (tube_injective negative _) (p.2,edge hr p.1 (productTimeValue a))
      (outerStrip negative (b.val,q)).val).mp he
  apply ExplicitProtectedTube.tube_avoids_collar negative
    (s.1,Set.inclusion (closedBall_subset_closedBall ((show r<S by linarith).trans hSR).le) s.2)
  rw [show (ExplicitProtectedTube.tube negative
    (s.1,Set.inclusion (closedBall_subset_closedBall ((show r<S by linarith).trans hSR).le) s.2):Space negative)=
      (outerStrip negative (b.val,q):Space negative) from hsq]
  exact ⟨(_,0),GlobalPlumbingCollar.collar_zero negative _⟩

include hfix hpage in
theorem page_outer_strip_fibers (a b : ProductTime r)
    (q : PageKept negative ((show r<S by linarith).trans hSR)) (p : OuterCircle×unitInterval)
    (he : stripPieces negative hr hrS hSR H hc a (Sum.inr (Sum.inl q))=
      stripPieces negative hr hrS hSR H hc b (Sum.inr (Sum.inr p))) :
    a=b ∧ compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inl q))=
      compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inr p)) := by
  have hh := Manifold.Attachment.adjunctionLower_injective (handleAttach r)
    (restrictedTube negative _) handle_injective he
  let y : BoundarySpace negative:=H (chordParameter hr (by linarith) (productTimeValue a)) q.val.val
  have hy : (y:Space negative)∈surfaceSet negative := (hpage _ _).mpr q.property
  have hi:=congrArg (fun z=>parentAction negative (-(productTimeValue a:ℝ),z)) hh
  change parentAction negative (-_,parentAction negative (_,y.val))=_ at hi
  rw [parentAction_add,neg_add_cancel,parentAction_zero] at hi
  have hym : parentAction negative (-(productTimeValue a:ℝ),(outerStrip negative (b.val,p):Space negative))∈
      surfaceSet negative := hi ▸ hy
  have hphase : (Circle.exp (-(productTimeValue a:ℝ)):Plane)*
      (normalRadius • (outerMobius (p.2:ℝ) (b.val:ℝ)*(surfacePhase negative (outerBase p.1):Plane)))=
        normalRadius • (surfacePhase negative (outerBase p.1):Plane) := hym
  have hn:=congrArg norm hphase
  simp only [norm_mul,Circle.norm_coe,one_mul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),mul_one] at hn
  have hn' : ‖outerMobius (p.2:ℝ) (b.val:ℝ)‖=1 := by
    norm_num [normalRadius] at hn
    linarith
  have hb : |(b.val:ℝ)|<1 := by
    rw [abs_lt]; constructor <;> linarith [b.val.property.1,b.val.property.2]
  have ht : p.2=1 := Subtype.ext
    ((outerMobius_norm_eq_one_iff p.2.property.1 p.2.property.2 hb).mp hn')
  have hp : p=(p.1,1) := Prod.ext rfl ht
  have hh' : boundaryAction negative ((productTimeValue a:ℝ),y)=
      boundaryAction negative ((productTimeValue b:ℝ),outerAnnulus negative (p.1,1)) := by
    apply Subtype.ext
    rw [hp,show (outerStrip negative (b.val,(p.1,1)):Space negative)=
      (boundaryAction negative (outerAngle b.val,outerAnnulus negative (p.1,1)):Space negative)
      from congrArg Subtype.val (outerStrip_one negative b.val p.1)] at hh
    exact hh
  let z : surfaceSet negative:=⟨outerAnnulus negative (p.1,1),
    (outerAnnulus_mem_surfaceSet_iff negative (p.1,1)).mpr rfl⟩
  have hboth:=parentAction_page_injective negative ⟨y,hy⟩ z
    (time_small hr hrS hstrip a) (time_small hr hrS hstrip b)
    (congrArg (fun x : BoundarySpace negative=>(x:Space negative)) hh')
  have hab : a=b := timeValue_injective (Subtype.ext hboth.1)
  have hfixed : H (chordParameter hr (by linarith) (productTimeValue a))
      (outerAnnulus negative (p.1,1))=outerAnnulus negative (p.1,1) := by
    change H _ (outerBoundary negative (p.1,⟨_,_⟩))=outerBoundary negative (p.1,⟨_,_⟩)
    exact boundaryRadius_outer_fixed negative hSR H hfix _ _
  have hx : q.val.val=outerAnnulus negative (p.1,1) := by
    apply (H (chordParameter hr (by linarith) (productTimeValue a))).injective
    have hyz : y=outerAnnulus negative (p.1,1) :=
      Subtype.ext (congrArg (fun x : surfaceSet negative=>(x:Space negative)) hboth.2)
    exact hyz.trans hfixed.symm
  refine ⟨hab,?_⟩
  apply congrArg (adjunctionLower (i:=capAttach) (keptAttach negative _ hr _))
  apply Subtype.ext
  change q.val.val=outerAnnulus negative p
  rw [hp]
  exact hx

include hH hfix hpage in
theorem stripPieces_eq_iff (a b : ProductTime r) (p q : StripPieces negative hr hrS hSR) :
    stripPieces negative hr hrS hSR H hc a p=stripPieces negative hr hrS hSR H hc b q ↔
      a=b ∧ compressionRepresentatives negative hr hrS hSR hstrip p=
        compressionRepresentatives negative hr hrS hSR hstrip q := by
  constructor
  · intro he
    cases p with
    | inl p => cases q with
      | inl q =>
        have hh := (isClosedEmbedding_capProduct negative ((show r<S by linarith).trans hSR) hr).injective he
        have ht:=congrArg (fun p : Bool×HandleDisk×Transverse r=>p.2.2) hh
        have hp : p=q := by
          apply Prod.ext
          · exact congrArg (fun p : Bool×HandleDisk×Transverse r=>p.1) hh
          · exact congrArg (fun p : Bool×HandleDisk×Transverse r=>p.2.1) hh
        exact ⟨timeValue_injective ht,congrArg (fun p=>compressionRepresentatives negative hr hrS hSR hstrip (Sum.inl p)) hp⟩
      | inr q => cases q with
        | inl q => exact cap_page_strip_fibers negative hr hrS hSR hstrip H hH hc hpage a b p q he
        | inr q => exact (cap_outer_strip_ne negative hr hrS hSR H hc a b p q he).elim
    | inr p => cases p with
      | inl p => cases q with
        | inl q =>
          have hh:=cap_page_strip_fibers negative hr hrS hSR hstrip H hH hc hpage b a q p he.symm
          exact ⟨hh.1.symm,hh.2.symm⟩
        | inr q => cases q with
          | inl q =>
            have hh:=injective_pageStrip negative hr hrS hSR hstrip H hc hpage he
            exact ⟨timeValue_injective (congrArg Prod.fst hh),
              congrArg (fun p=>compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inl p)))
                (congrArg Prod.snd hh)⟩
          | inr q => exact page_outer_strip_fibers negative hr hrS hSR hstrip H hfix hc hpage a b p q he
      | inr p => cases q with
        | inl q => exact (cap_outer_strip_ne negative hr hrS hSR H hc b a q p he.symm).elim
        | inr q => cases q with
          | inl q =>
            have hh:=page_outer_strip_fibers negative hr hrS hSR hstrip H hfix hc hpage b a q p he.symm
            exact ⟨hh.1.symm,hh.2.symm⟩
          | inr q =>
            have hh:=Manifold.Attachment.adjunctionLower_injective (handleAttach r) (restrictedTube negative _)
              handle_injective he
            have hm:=injective_outerStrip negative (Subtype.ext hh)
            exact ⟨Subtype.ext (congrArg Prod.fst hm),
              congrArg (fun p=>compressionRepresentatives negative hr hrS hSR hstrip (Sum.inr (Sum.inr p)))
                (congrArg Prod.snd hm)⟩
  · rintro ⟨rfl,he⟩
    rw [←compressionStrip_pieces negative hr hrS hSR hstrip H hH hfix hc a p,
      ←compressionStrip_pieces negative hr hrS hSR hstrip H hH hfix hc a q,he]

include hH hfix hpage in
theorem injective_compressionStrip : Function.Injective
    (fun p : ProductTime r × Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)=>
      compressionStrip negative hr hrS hSR hstrip H hH hfix hc p.1 p.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ he
  obtain ⟨p,rfl⟩:=surjective_compressionRepresentatives negative hr hrS hSR hstrip p
  obtain ⟨q,rfl⟩:=surjective_compressionRepresentatives negative hr hrS hSR hstrip q
  change compressionStrip negative hr hrS hSR hstrip H hH hfix hc a
    (compressionRepresentatives negative hr hrS hSR hstrip p)=
      compressionStrip negative hr hrS hSR hstrip H hH hfix hc b
        (compressionRepresentatives negative hr hrS hSR hstrip q) at he
  rw [compressionStrip_pieces,compressionStrip_pieces] at he
  have hh:=(stripPieces_eq_iff negative hr hrS hSR hstrip H hH hfix hc hpage a b p q).mp he
  exact Prod.ext hh.1 hh.2

include hH hfix hpage in
theorem isClosedEmbedding_compressionStrip : IsClosedEmbedding
    (fun p : ProductTime r × Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip)=>
      compressionStrip negative hr hrS hSR hstrip H hH hfix hc p.1 p.2) :=
  (continuous_compressionStrip negative hr hrS hSR hstrip H hH hfix hc).isClosedEmbedding
    (injective_compressionStrip negative hr hrS hSR hstrip H hH hfix hc hpage)

include hH hfix hpage in
def sphereCompressionStrip : C(ProductTime r × Compression negative ((show r<S by linarith).trans hSR) hr
      ((show r<S by linarith).le.trans hstrip),sphere (0:StandardKirbyReference.E4) 1) where
  toFun p := ⟨GeneratorCompressionSphere.cancellationBall negative hr ((show r<S by linarith).trans hSR)
    (compressionStrip negative hr hrS hSR hstrip H hH hfix hc p.1 p.2),
      compressionStrip_mem_sphere negative hr hrS hSR hstrip H hH hfix hc hpage p.1 p.2⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((GeneratorCompressionSphere.cancellationBall negative hr _).continuous.comp
      (continuous_compressionStrip negative hr hrS hSR hstrip H hH hfix hc))).subtype_mk _

include hH hfix hpage in
theorem isClosedEmbedding_sphereCompressionStrip : IsClosedEmbedding
    (sphereCompressionStrip negative hr hrS hSR hstrip H hH hfix hc hpage) := by
  apply (sphereCompressionStrip negative hr hrS hSR hstrip H hH hfix hc hpage).continuous.isClosedEmbedding
  intro p q he
  apply injective_compressionStrip negative hr hrS hSR hstrip H hH hfix hc hpage
  apply (GeneratorCompressionSphere.cancellationBall negative hr ((show r<S by linarith).trans hSR)).injective
  exact Subtype.ext (congrArg (fun p : sphere (0:StandardKirbyReference.E4) 1=>(p:StandardKirbyReference.E4)) he)

end Family
end Poincare4D.CassonNormalProduct
