import Poincare4D.Freedman.Casson.FiniteCancellation.AmbientCapCharts

/-! Immediate consumers: actual outside, local, and outer boundary charts
for the OLD spanning disk. The map below is the actual parent inclusion
restricted away from the WHOLE closed original attaching tube. Its disk
membership theorem is discharged from the complete old adjunction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7ActualUncutBoundary
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorCompressionSphere
open GeneratorFiniteSpanningDisk Round6ActualCapNeighborhood
variable {r : ℝ}

private theorem injective_handleAttach : Function.Injective (handleAttach r) := by
  intro a b h
  have hθ : a.1=b.1 := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    exact Subtype.ext (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>(p.1:Plane)) h)
  exact Prod.ext hθ (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>p.2) h)

private theorem injective_restrictedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (restrictedTube negative hr) := by
  intro a b h
  have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>c.1) he)
    (Subtype.ext (congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>(c.2:Plane)) he))

def closedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    C(loopCircle×closedBall (0:Plane) r,BoundarySpace negative) :=
  ⟨fun p=>ExplicitProtectedTube.tube negative
      (p.1,Set.inclusion (closedBall_subset_closedBall hr.le) p.2),
    (ExplicitProtectedTube.tube negative).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩

theorem isClosed_range_closedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsClosed (range (closedTube negative hr)) := (isCompact_range (closedTube negative hr).continuous).isClosed

def uncutSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : Set (BoundarySpace negative) :=
  (range (closedTube negative hr))ᶜ

abbrev Uncut (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) := uncutSet negative hr

theorem isOpen_uncutSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsOpen (uncutSet negative hr) := (isClosed_range_closedTube negative hr).isOpen_compl

private theorem uncut_not_openTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (x : Uncut negative hr) : x.val∉range (openTube negative hr) := by
  rintro ⟨p,hp⟩
  exact x.property ⟨(p.1,⟨p.2,ball_subset_closedBall p.2.property⟩),hp⟩

def parentMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    C(Uncut negative hr,Filled negative hr) :=
  ⟨fun x=>adjunctionLower (i:=handleAttach r) (restrictedTube negative hr) x.val.val,
    (continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp continuous_subtype_val)⟩

theorem isEmbedding_parentMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsEmbedding (parentMap negative hr) := by
  have hp : IsClosedEmbedding (adjunctionLower (i:=handleAttach r) (restrictedTube negative hr)) :=
    (continuous_adjunctionLower _ _).isClosedEmbedding
      (Manifold.Attachment.adjunctionLower_injective _ _ injective_handleAttach)
  exact hp.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

def sphereParent (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    C(Uncut negative hr,sphere (0:StandardKirbyReference.E4) 1) :=
  ⟨fun x=>⟨cancellationBall negative hr0 hr (parentMap negative hr x),
      parent_mem_sphere_of_not_openTube negative hr0 hr x.val (uncut_not_openTube negative hr x)⟩,
    (continuous_subtype_val.comp ((cancellationBall negative hr0 hr).continuous.comp
      (parentMap negative hr).continuous)).subtype_mk _⟩

theorem isEmbedding_sphereParent (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    IsEmbedding (sphereParent negative hr hr0) := by
  apply IsEmbedding.of_comp (sphereParent negative hr hr0).continuous continuous_subtype_val
  change IsEmbedding (fun x : Uncut negative hr => (cancellationBall negative hr0 hr (parentMap negative hr x):StandardKirbyReference.E4))
  exact IsEmbedding.subtypeVal.comp ((cancellationBall negative hr0 hr).isEmbedding.comp
    (isEmbedding_parentMap negative hr))

/-- Whole old compression membership, including every possible cap/parent
fiber. The closed-tube exclusion is geometric and will be proved for each
actual chart; no cleanliness certificate or disk chart is an input. -/
theorem parentMap_mem_compression_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (x : Uncut negative hr) :
    parentMap negative hr x∈range (compressionMap negative hr hr0 hstrip) ↔
      x.val.val∈GeneratorSeifertSurface.markedSurfaceSet negative := by
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quot.ind with
    | mk q => cases q with
      | inl q =>
        obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative hr)
          (injective_restrictedTube negative hr) (q.2,endNormal hr0 q.1) x.val.val).mp hq
        exact (x.property ⟨a,Subtype.ext ha⟩).elim
      | inr q =>
        have he := Manifold.Attachment.adjunctionLower_injective (handleAttach r)
          (restrictedTube negative hr) injective_handleAttach hq
        have hm := q.property.1
        change q.val.val∈GeneratorSeifertSurface.markedSurfaceSet negative at hm
        rwa [he] at hm
  · intro hm
    let q : KeptSurface negative hr := ⟨x.val,hm,uncut_not_openTube negative hr x⟩
    exact ⟨adjunctionLower (i:=capAttach) (keptAttach negative hr hr0 hstrip) q,rfl⟩

theorem sphereParent_mem_compression_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (x : Uncut negative hr) :
    sphereParent negative hr hr0 x∈range (sphereCompression negative hr0 hr hstrip) ↔
      x.val.val∈GeneratorSeifertSurface.markedSurfaceSet negative := by
  rw [←parentMap_mem_compression_iff negative hr hr0 hstrip x]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,(cancellationBall negative hr0 hr).injective ?_⟩
    exact Subtype.ext (congrArg (fun z : sphere (0:StandardKirbyReference.E4) 1=>(z:StandardKirbyReference.E4)) hq)
  · rintro ⟨q,hq⟩
    exact ⟨q,Subtype.ext (congrArg (fun y : Filled negative hr=>(cancellationBall negative hr0 hr y:StandardKirbyReference.E4)) hq)⟩

def outerBoundary (negative : Bool) : C(OuterTorus,BoundarySpace negative) where
  toFun p := ⟨outerMark negative p,by
    apply (outsideInclusion_mem_iff negative _).mpr
    intro h
    have hz := mem_sphere_zero_iff_norm.mp p.1.property
    have ht := h.1
    change ‖(p.1:Plane)‖<3 at ht
    rw [hz] at ht
    exact (lt_irrefl 3) ht⟩
  continuous_toFun := (isClosedEmbedding_outerMark negative).continuous.subtype_mk _

private theorem outerBoundary_uncut (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : OuterTorus) : outerBoundary negative p∉range (closedTube negative hr) := by
  rintro ⟨q,hq⟩
  apply ExplicitProtectedTube.tube_avoids_collar negative
    (q.1,Set.inclusion (closedBall_subset_closedBall hr.le) q.2)
  have he := congrArg (fun x : BoundarySpace negative=>(x:Space negative)) hq
  change (ExplicitProtectedTube.tube negative
    (q.1,Set.inclusion (closedBall_subset_closedBall hr.le) q.2):Space negative)=outerMark negative p at he
  rw [he]
  exact ⟨(p,0),GlobalPlumbingCollar.collar_zero negative p⟩

/-- Every point of the FULL closed outer marking avoids the tube, including
its closed normal-disk edge, by the actual protected-collar theorem. -/
def outerUncut (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : C(OuterTorus,Uncut negative hr) :=
  ⟨fun p=>⟨outerBoundary negative p,outerBoundary_uncut negative hr p⟩,
    (outerBoundary negative).continuous.subtype_mk _⟩

/-- Whole actual closed outer solid torus in the cancelled S3, available
without dropping its normal-disk edge. No standardness is asserted. -/
def sphereOuter (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    C(OuterTorus,sphere (0:StandardKirbyReference.E4) 1) :=
  (sphereParent negative hr hr0).comp (outerUncut negative hr)

theorem isEmbedding_outerUncut (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsEmbedding (outerUncut negative hr) := by
  apply IsEmbedding.of_comp (outerUncut negative hr).continuous
    (continuous_subtype_val.comp continuous_subtype_val)
  exact (isClosedEmbedding_outerMark negative).isEmbedding

/-- Exact whole-page read on the complete original outer solid torus. -/
theorem outerMark_mem_marked_iff (negative : Bool) (p : OuterTorus) :
    outerMark negative p∈GeneratorSeifertSurface.markedSurfaceSet negative ↔
      ∃t : unitInterval,(p.2:Plane)=(t:ℝ) •
        (normalRadius • (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase p.1):Plane)) := by
  constructor
  · rintro (h|⟨q,hq⟩)
    · have hn : (p.2:Plane)=normalRadius •
        (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase p.1):Plane) := h
      exact ⟨1,by simpa using hn⟩
    · have he := (isClosedEmbedding_outerMark negative).injective hq
      have hz := congrArg (fun a : OuterTorus=>a.1) he
      refine ⟨q.2,?_⟩
      have hw := congrArg (fun a : OuterTorus=>(a.2:Plane)) he
      change (q.2:ℝ) • (normalRadius •
        (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase q.1):Plane))=(p.2:Plane) at hw
      rw [hz] at hw
      exact hw.symm
  · rintro ⟨t,ht⟩
    right
    refine ⟨(p.1,t),?_⟩
    apply congrArg (outerMark negative)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact ht.symm

end Poincare4D.Round7ActualUncutBoundary
