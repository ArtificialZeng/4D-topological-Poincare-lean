import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionBoundary

/-! The complete capped compression is embedded in the actual cancelled
three-sphere, not merely in the interior of the cancelled four-ball.
Its source is still the explicit compact adjunction; recognition as a disk
is not an input or a claim of this file. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionSphere
open Set Metric Topology
open scoped Manifold
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorRadiusChange GeneratorCompression GeneratorCompressionBoundary

variable {r : ℝ}

def bidiskEuclidean : C(ReferenceCancellation.LargeDisk × ReferenceCancellation.NormalDisk r,E4) :=
  ⟨fun p => StandardKirbyReference.realCoordinates ((p.1:Plane),(p.2:Plane)),
    StandardKirbyReference.realCoordinates.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩

private theorem isEmbedding_bidiskEuclidean : IsEmbedding (bidiskEuclidean (r:=r)) :=
  (bidiskEuclidean (r:=r)).continuous.isClosedEmbedding (by
    intro p q h
    have he := StandardKirbyReference.realCoordinates.injective h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))) |>.isEmbedding

private theorem interior_bidiskEuclidean (hr0 : 0<r)
    (p : ReferenceCancellation.LargeDisk × ReferenceCancellation.NormalDisk r) :
    bidiskEuclidean p∈interior (range (bidiskEuclidean (r:=r))) ↔
      ‖(p.1:Plane)‖<2 ∧ ‖(p.2:Plane)‖<r := by
  have hrange : range (bidiskEuclidean (r:=r)) = StandardKirbyReference.realCoordinates ''
      (closedBall (0:Plane) 2 ×ˢ closedBall (0:Plane) r) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨((p.1:Plane),(p.2:Plane)),⟨p.1.property,p.2.property⟩,rfl⟩
    · rintro ⟨p,⟨hp,hq⟩,rfl⟩
      exact ⟨(⟨p.1,hp⟩,⟨p.2,hq⟩),rfl⟩
  rw [hrange,←StandardKirbyReference.realCoordinates.image_interior,
    interior_prod_eq,interior_closedBall (0:Plane) (by norm_num : (2:ℝ)≠0),
    interior_closedBall (0:Plane) hr0.ne']
  change StandardKirbyReference.realCoordinates ((p.1:Plane),(p.2:Plane))∈_ ↔ _
  rw [StandardKirbyReference.realCoordinates.injective.mem_set_image]
  simp only [Set.mem_prod,mem_ball_zero_iff]

/-- This boundary formula uses the actual bidisk-to-ball homeomorphism.
Its ambient straightening was not assumed to preserve a named boundary. -/
theorem bidiskBall_mem_sphere_iff (hr0 : 0<r)
    (p : ReferenceCancellation.LargeDisk × ReferenceCancellation.NormalDisk r) :
    (ReferenceCancellation.bidiskBall hr0 p:E4)∈sphere 0 1 ↔
      ‖(p.1:Plane)‖=2 ∨ ‖(p.2:Plane)‖=r := by
  let g : ReferenceCancellation.LargeDisk × ReferenceCancellation.NormalDisk r → E4 :=
    fun q => (ReferenceCancellation.bidiskBall hr0 q:E4)
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp
    (ReferenceCancellation.bidiskBall hr0).isEmbedding
  have hgi : range g=closedBall (0:E4) 1 := by
    change range (Subtype.val ∘ ReferenceCancellation.bidiskBall hr0)=_
    rw [range_comp,(ReferenceCancellation.bidiskBall hr0).surjective.range_eq,image_univ,
      Subtype.range_coe]
  have hi : bidiskEuclidean p∈interior (range (bidiskEuclidean (r:=r))) ↔
      g p∈interior (range g) := by
    constructor
    · intro h
      exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
        (𝓡 4) isEmbedding_bidiskEuclidean hg h BoundarylessManifold.isInteriorPoint
    · intro h
      exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
        (𝓡 4) hg isEmbedding_bidiskEuclidean h BoundarylessManifold.isInteriorPoint
  rw [interior_bidiskEuclidean hr0,hgi,
    interior_closedBall (0:E4) (by norm_num : (1:ℝ)≠0),mem_ball_zero_iff] at hi
  have hp := mem_closedBall_zero_iff.mp p.1.property
  have hq := mem_closedBall_zero_iff.mp p.2.property
  have hg1 := mem_closedBall_zero_iff.mp (ReferenceCancellation.bidiskBall hr0 p).property
  rw [mem_sphere_zero_iff_norm]
  change ‖g p‖=1 ↔ _
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hl := hi.mp ⟨lt_of_le_of_ne hp hn.1,lt_of_le_of_ne hq hn.2⟩
    rw [h] at hl
    exact (lt_irrefl (1:ℝ)) hl
  · intro h
    have hn : ¬‖g p‖<1 := by
      intro hl
      have he := hi.mpr hl
      rcases h with h|h
      · rw [h] at he
        exact (lt_irrefl (2:ℝ)) he.1
      · rw [h] at he
        exact (lt_irrefl r) he.2
    exact le_antisymm hg1 (le_of_not_gt hn)

def cancellation (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    Filled negative hr ≃ₜ ReferenceCancellation.LargeDisk × ReferenceCancellation.NormalDisk r :=
  SingleKinkCancellation.cancellation negative hr0
    (hr.trans (ExplicitProtectedTube.radius_lt negative)).le

def cancellationBall (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : Filled negative hr ≃ₜ closedBall (0:E4) 1 :=
  (cancellation negative hr0 hr).trans (ReferenceCancellation.bidiskBall hr0)

theorem cancellation_parent_value (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (x : Space negative) :
    (((cancellation negative hr0 hr (adjunctionLower (i:=handleAttach r)
        (restrictedTube negative hr) x)).1:Plane),
      ((cancellation negative hr0 hr (adjunctionLower (i:=handleAttach r)
        (restrictedTube negative hr) x)).2:Plane)) =
      annularValue (parentCoordinates negative hr0 hr x) := rfl

theorem cancellationBall_cap_mem_sphere (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : CapSource) :
    (cancellationBall negative hr0 hr (capMap negative hr hr0 p):E4)∈sphere 0 1 := by
  apply (bidiskBall_mem_sphere_iff hr0 _).mpr
  right
  change ‖(endNormal hr0 p.1:Plane)‖=r
  exact norm_endNormal hr0 p.1

theorem cancellationBall_kept_mem_sphere (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : KeptSurface negative hr) :
    (cancellationBall negative hr0 hr (keptMap negative hr p):E4)∈sphere 0 1 := by
  apply (bidiskBall_mem_sphere_iff hr0 _).mpr
  have hv := cancellation_parent_value negative hr0 hr p.val.val
  have hfirst := congrArg Prod.fst hv
  have hsecond := congrArg Prod.snd hv
  dsimp only at hfirst hsecond
  rcases parentCoordinates_kept_boundary negative hr0 hr p with h|h
  · left
    change ‖((cancellation negative hr0 hr (adjunctionLower (i:=handleAttach r)
      (restrictedTube negative hr) p.val.val)).1:Plane)‖=2
    rw [hfirst,annular_norm,h]
    norm_num
  · right
    change ‖((cancellation negative hr0 hr (adjunctionLower (i:=handleAttach r)
      (restrictedTube negative hr) p.val.val)).2:Plane)‖=r
    rw [hsecond]
    exact h

theorem compression_mem_sphere (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Compression negative hr hr0 hstrip) :
    (cancellationBall negative hr0 hr (compressionMap negative hr hr0 hstrip p):E4)∈sphere 0 1 := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p => exact cancellationBall_cap_mem_sphere negative hr0 hr p
    | inr p => exact cancellationBall_kept_mem_sphere negative hr0 hr p

/-- The actual complete capped surface in the actual boundary S3 of the
same cancelled filled space. No disk-recognition premise has been used. -/
def sphereCompression (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Compression negative hr hr0 hstrip,sphere (0:E4) 1) :=
  ⟨fun p => ⟨cancellationBall negative hr0 hr (compressionMap negative hr hr0 hstrip p),
      compression_mem_sphere negative hr0 hr hstrip p⟩,
    (continuous_subtype_val.comp ((cancellationBall negative hr0 hr).continuous.comp
      (compressionMap negative hr hr0 hstrip).continuous)).subtype_mk _⟩

theorem isClosedEmbedding_sphereCompression (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (sphereCompression negative hr0 hr hstrip) := by
  apply (sphereCompression negative hr0 hr hstrip).continuous.isClosedEmbedding
  intro p q h
  apply (isClosedEmbedding_compressionMap negative hr hr0 hstrip).injective
  apply (cancellationBall negative hr0 hr).injective
  exact Subtype.ext (congrArg (fun z : sphere (0:E4) 1 => (z:E4)) h)

/-- The complete original outer radial-normal annulus survives the cut.
This includes its zero-normal boundary, not just the computed phase curve. -/
def outerKeptAnnulus (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) :
    C(GeneratorOutsideSurface.OuterCircle × unitInterval,KeptSurface negative hr) where
  toFun p := ⟨GeneratorSeifertSurface.outerAnnulus negative p,
    Or.inr ⟨p,rfl⟩,by
      rintro ⟨q,hq⟩
      have hc : (GeneratorSeifertSurface.outerAnnulus negative p:Space negative)∈
          range (GlobalPlumbingCollar.collar negative) :=
        ⟨(_,0),GlobalPlumbingCollar.collar_zero negative _⟩
      rw [←hq] at hc
      exact ExplicitProtectedTube.tube_avoids_collar negative
        (q.1,⟨q.2,ball_subset_closedBall ((ball_subset_ball hr.le) q.2.property)⟩) hc⟩
  continuous_toFun := (GeneratorSeifertSurface.outerAnnulus negative).continuous.subtype_mk _

def originalOuterBoundary (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(GeneratorOutsideSurface.OuterCircle,Compression negative hr hr0 hstrip) :=
  ⟨fun z => adjunctionLower (i:=capAttach) (keptAttach negative hr hr0 hstrip)
      (outerKeptAnnulus negative hr (z,0)),
    (continuous_adjunctionLower _ _).comp ((outerKeptAnnulus negative hr).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

/-- Full pointwise marking of the original outer center in the SAME
filled space. This is the boundary parameter that disk recognition must
retain; it is not replaced by an abstract homologous loop. -/
theorem compressionMap_originalOuterBoundary (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (z : GeneratorOutsideSurface.OuterCircle) :
    compressionMap negative hr hr0 hstrip (originalOuterBoundary negative hr0 hr hstrip z) =
      adjunctionLower (i:=handleAttach r) (restrictedTube negative hr)
        (outerMark negative (z,GlobalPlumbingCore.normalZero)) := by
  change adjunctionLower (i:=handleAttach r) (restrictedTube negative hr)
    (GeneratorSeifertSurface.outerAnnulus negative (z,0):Space negative)=_
  rw [GeneratorSeifertSurface.outerAnnulus_zero]

theorem sphereCompression_originalOuterBoundary (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (z : GeneratorOutsideSurface.OuterCircle) :
    (sphereCompression negative hr0 hr hstrip (originalOuterBoundary negative hr0 hr hstrip z):E4) =
      (cancellationBall negative hr0 hr
        (adjunctionLower (i:=handleAttach r) (restrictedTube negative hr)
          (outerMark negative (z,GlobalPlumbingCore.normalZero))):E4) :=
  congrArg (fun x => (cancellationBall negative hr0 hr x:E4))
    (compressionMap_originalOuterBoundary negative hr0 hr hstrip z)

/-- The source for the actual finite one-kink filling, at the small radius
obtained by the proved relative ambient change fixing the entire outer mark. -/
abbrev FiniteCompression (sign : Fin 1→Bool) :=
  Compression (sign 0)
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le

def finiteSphereCompression (sign : Fin 1→Bool) : C(FiniteCompression sign,sphere (0:E4) 1) :=
  sphereCompression (sign 0)
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le

theorem isClosedEmbedding_finiteSphereCompression (sign : Fin 1→Bool) :
    IsClosedEmbedding (finiteSphereCompression sign) :=
  isClosedEmbedding_sphereCompression (sign 0)
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le

def finiteBallCoordinates (sign : Fin 1→Bool) :
    FiniteSingleCancellation.Filled sign ≃ₜ closedBall (0:E4) 1 :=
  (GeneratorFilledRadiusChange.finiteToSmallFilled sign).trans
    (cancellationBall (sign 0)
      (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
      ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
        (ExplicitFiniteGeneratorTubes.radius_lt sign 0)))

def finiteOriginalOuterBoundary (sign : Fin 1→Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) : FiniteCompression sign :=
  originalOuterBoundary (sign 0)
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le
    (FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)).1

/-- Every original outer-center parameter is on this very compact source
and has its original value under a homeomorphism of the actual finite
filled space to B4. There is still no assertion that the source is D2. -/
theorem finiteSphereCompression_originalOuterBoundary (sign : Fin 1→Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    (finiteSphereCompression sign (finiteOriginalOuterBoundary sign z):E4) =
      (finiteBallCoordinates sign (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero))):E4) := by
  rw [show finiteSphereCompression sign (finiteOriginalOuterBoundary sign z) =
      sphereCompression (sign 0) _ _ _ (originalOuterBoundary (sign 0) _ _ _ _) from rfl]
  rw [sphereCompression_originalOuterBoundary]
  change _ = (cancellationBall (sign 0) _ _
    (GeneratorFilledRadiusChange.finiteToSmallFilled sign
      (CoreFramedTubeBridge.parentInclusion sign _ _
        (FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero)))):E4)
  rw [GeneratorFilledRadiusChange.finiteToSmallFilled_outerMark]
  rfl

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionSphere
