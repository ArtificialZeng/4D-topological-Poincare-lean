import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionPieceFibers

/-! The original outer annulus and the complete compact three-piece
cover of the original compression. No unrecorded portion of its source
is discarded by the disk recognition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionOuterPieces
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorAnnulusCut GeneratorCompressionDisk GeneratorCentralCompression GeneratorCentralEmbedding
open GeneratorOutsideCutSource GeneratorCompressionOutside GeneratorSeifertSurface GeneratorCompressionSphere
variable {r : ℝ}
abbrev OuterSource := GeneratorOutsideSurface.OuterCircle×unitInterval

private theorem originalCapAttach_injective : Function.Injective GeneratorCompression.capAttach := by
  intro a b he
  apply Prod.ext
  · exact congrArg (fun p : GeneratorCompression.CapSource=>p.1) he
  · apply (AddCircle.homeomorphCircle one_ne_zero).injective
    apply Subtype.ext
    exact congrArg (fun p : GeneratorCompression.CapSource=>(p.2:Plane)) he

def outerMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(OuterSource,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨fun p=>adjunctionLower (i:=GeneratorCompression.capAttach)
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) (outerKeptAnnulus negative hr p),
    (continuous_adjunctionLower _ _).comp (outerKeptAnnulus negative hr).continuous⟩

theorem injective_outerAnnulus (negative : Bool) : Function.Injective (outerAnnulus negative) := by
  intro p q he
  have h := (isClosedEmbedding_outerMark negative).injective (congrArg Subtype.val he)
  have hz : p.1=q.1 := congrArg (fun x : OuterTorus=>x.1) h
  have hn := congrArg (fun p : OuterTorus=>‖(p.2:Plane)‖) h
  simp only [norm_smul,Real.norm_of_nonneg p.2.property.1,Real.norm_of_nonneg q.2.property.1,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one] at hn
  have ht : p.2=q.2 := by apply Subtype.ext; norm_num [normalRadius] at hn; linarith
  exact Prod.ext hz ht

theorem injective_outerMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (outerMap negative hr0 hr hstrip) := by
  intro p q he
  exact injective_outerAnnulus negative (congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>x.val)
    (Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
      (GeneratorCompression.keptAttach negative hr hr0 hstrip) originalCapAttach_injective he))

theorem outside_eq_outer_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (q : outsideKeptSet negative hr) (p : OuterSource) :
    outsideMap negative hr0 hr hstrip q=outerMap negative hr0 hr hstrip p ↔
      q.val=GeneratorOutsideSurface.outerBase p.1 ∧ p.2=1 := by
  constructor
  · intro he
    have hk := Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
      (GeneratorCompression.keptAttach negative hr hr0 hstrip) originalCapAttach_injective he
    have h := (isClosedEmbedding_outsideInclusion negative).injective
      (congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>(x.val:Space negative)) hk)
    have hz : q.val=GeneratorOutsideSurface.outerBase p.1 :=
      Subtype.ext (congrArg (fun x : Outside=>(x.1:Plane)) h)
    have hn := congrArg (fun x : Outside=>‖(x.2:Plane)‖) h
    simp only [outerMarkOutside,norm_smul,Real.norm_of_nonneg p.2.property.1,
      Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one] at hn
    refine ⟨hz,?_⟩
    norm_num [normalRadius] at hn
    exact hn
  · rintro ⟨hz,ht⟩
    apply congrArg (adjunctionLower (i:=GeneratorCompression.capAttach)
      (GeneratorCompression.keptAttach negative hr hr0 hstrip))
    apply Subtype.ext
    change GeneratorOutsideSurface.outsideSurface negative q.val=outerAnnulus negative p
    rw [show p=(p.1,1) from Prod.ext rfl ht,outerAnnulus_one,←hz]

theorem local_ne_outer (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (q : LocalKept negative hr) (p : OuterSource) :
    localMap negative hr0 hr hstrip q≠outerMap negative hr0 hr hstrip p := by
  intro he
  have hk := Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) originalCapAttach_injective he
  have h := congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>(x.val:Space negative)) hk
  have hm : (outerAnnulus negative p:Space negative)∈range (outerMark negative) :=
    mem_range_self _
  have hl : (outerAnnulus negative p:Space negative)∈range (localInclusion negative) := ⟨_,h⟩
  exact (disjoint_left.mp (disjoint_outerMark_localInclusion negative)) hm hl

theorem caps_ne_outer (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (q : Caps) (p : OuterSource) :
    capsMap negative hr0 hr hstrip q≠outerMap negative hr0 hr hstrip p := by
  intro he
  obtain ⟨a,_,ha⟩ := (GeneratorCompression.cap_eq_kept_iff negative hr hr0 hstrip q
    (outerKeptAnnulus negative hr p)).mp
      (congrArg (GeneratorCompression.compressionMap negative hr hr0 hstrip) he)
  have hx : GeneratorRadiusChange.restrictedTube negative hr
      (a.2,GeneratorCompression.endNormal hr0 a.1)= (outerAnnulus negative p:Space negative) :=
    congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>(x.val:Space negative)) ha
  apply ExplicitProtectedTube.tube_avoids_collar negative
    (a.2,Set.inclusion (closedBall_subset_closedBall hr.le) (GeneratorCompression.endNormal hr0 a.1))
  rw [show (ExplicitProtectedTube.tube negative
      (a.2,Set.inclusion (closedBall_subset_closedBall hr.le) (GeneratorCompression.endNormal hr0 a.1)):Space negative)=_
      from hx]
  exact ⟨(_,0),GlobalPlumbingCollar.collar_zero negative _⟩

theorem central_ne_outer (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (q : Central negative hr0 hr) (p : OuterSource) :
    centralInclusion negative hr0 hr hstrip q≠outerMap negative hr0 hr hstrip p := by
  induction q using Quot.ind with
  | mk q => cases q with
    | inl q => exact local_ne_outer negative hr0 hr hstrip q p
    | inr q => exact caps_ne_outer negative hr0 hr hstrip q p

/-- All points of the original kept surface occur on one of its three
actual pieces. This is deduced from the original quotient condition. -/
theorem kept_cases (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : GeneratorCompression.KeptSurface negative hr) :
    (∃q : LocalKept negative hr,localKeptInclusion negative hr q=p) ∨
      (∃q : outsideKeptSet negative hr,outsideKeptInclusion negative hr q=p) ∨
      (∃q : OuterSource,outerKeptAnnulus negative hr q=p) := by
  have hm := p.property.1
  change (p.val:Space negative)∈surfaceSet negative ∪ range (fun q=>(outerAnnulus negative q:Space negative)) at hm
  rcases hm with hm|⟨q,hq⟩
  · rw [surfaceSet_eq_union] at hm
    rcases hm with ⟨q,hq,he⟩|⟨q,hq,he⟩
    · obtain ⟨a,ha⟩ := surjective_annulusMap negative ⟨q,hq⟩
      have he' : annulusInclusion negative a=p.val := by
        apply Subtype.ext
        exact (congrArg (fun x : {q : LocalPatch negative | localCondition negative q}=>
          localInclusion negative x.val) ha).trans he
      have hs : a∈localKeptSet negative hr := by
        change annulusInclusion negative a∉_
        rw [he']
        exact p.property.2
      exact Or.inl ⟨⟨a,hs⟩,Subtype.ext he'⟩
    · have he' : GeneratorOutsideSurface.outsideSurface negative q.1=p.val := by
        apply Subtype.ext
        have hqq : q=(q.1,⟨normalRadius • (GeneratorOutsideSurface.surfacePhase negative q.1:Plane),by
            rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
              Circle.norm_coe,mul_one]⟩) := Prod.ext rfl (Subtype.ext hq)
        exact (congrArg (outsideInclusion negative) hqq).symm.trans he
      have hs : q.1∈outsideKeptSet negative hr := by
        change GeneratorOutsideSurface.outsideSurface negative q.1∉_
        rw [he']
        exact p.property.2
      exact Or.inr (Or.inl ⟨⟨q.1,hs⟩,Subtype.ext he'⟩)
  · exact Or.inr (Or.inr ⟨q,Subtype.ext (Subtype.ext hq)⟩)

theorem compression_cases (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : GeneratorCompression.Compression negative hr hr0 hstrip) :
    p∈range (centralInclusion negative hr0 hr hstrip) ∨ p∈range (outsideMap negative hr0 hr hstrip) ∨
      p∈range (outerMap negative hr0 hr hstrip) := by
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p => exact Or.inl ⟨adjunctionLower (i:=localAttach negative hr0 hr) capAttach p,rfl⟩
    | inr p =>
      rcases kept_cases negative hr p with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
      · exact Or.inl ⟨adjunctionCell (localAttach negative hr0 hr) capAttach q,rfl⟩
      · exact Or.inr (Or.inl ⟨q,rfl⟩)
      · exact Or.inr (Or.inr ⟨q,rfl⟩)

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionOuterPieces
