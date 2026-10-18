import Poincare4D.Freedman.Casson.FiniteCancellation.CapProductAcrossSeams

/-! Immediate consumer: the SAME original `FiniteSingleCancellation.Filled`
and the already proved OLD `finiteSpanningDisk`. All radius conditions for
our concrete product are discharged from sign. This is a cap/seam portion
of the required ambient neighborhood, not the whole-disk or torus-pair theorem. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round6FiniteCapSeamConsumer
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere
open GeneratorFiniteSpanningDisk GeneratorFilledRadiusChange
open Round6ActualCapNeighborhood Round6CapProductAcrossSeams

abbrev radius (sign : Fin 1→Bool) : ℝ := smallRadius (FiniteSingleCancellation.tubeRadius sign)

private theorem radius_pos (sign : Fin 1→Bool) : 0<radius sign :=
  smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)

private theorem radius_protected (sign : Fin 1→Bool) : radius sign<ExplicitProtectedTube.radius (sign 0) :=
  (smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
    (ExplicitFiniteGeneratorTubes.radius_lt sign 0)

private theorem radius_strip (sign : Fin 1→Bool) : radius sign<GeneratorOutsideRibbon.radius :=
  smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)

/-- Genuine three-dimensional cap-and-seam product in the old actual S3. -/
def finiteSphereProduct (sign : Fin 1→Bool) :
    C(ProductSource (radius sign),sphere (0:StandardKirbyReference.E4) 1) :=
  sphereSeamProduct (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)

theorem isClosedEmbedding_finiteSphereProduct (sign : Fin 1→Bool) :
    IsClosedEmbedding (finiteSphereProduct sign) :=
  isClosedEmbedding_sphereSeamProduct (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)

private theorem range_finiteSpanningDisk (sign : Fin 1→Bool) :
    range (finiteSpanningDisk sign)=range (finiteSphereCompression sign) := by
  change range ((finiteSphereCompression sign) ∘ (finiteCompressionHomeomorph sign).symm)=_
  rw [range_comp,(finiteCompressionHomeomorph sign).symm.surjective.range_eq,image_univ]

/-- Clean intersection with the ENTIRE previously constructed finite disk,
not just a cap model or a core-circle calculation. -/
theorem finiteSphereProduct_mem_spanningDisk_iff (sign : Fin 1→Bool) (p : ProductSource (radius sign)) :
    finiteSphereProduct sign p∈range (finiteSpanningDisk sign) ↔ (p.2.2:ℝ)=0 := by
  rw [range_finiteSpanningDisk]
  exact sphereSeamProduct_mem_disk_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign) p

/-- The actual product transported back to the SAME original Filled space.
It is not a new chosen-tube filling or a relabelled interior child cap. -/
def finiteFilledProduct (sign : Fin 1→Bool) :
    C(ProductSource (radius sign),FiniteSingleCancellation.Filled sign) :=
  (⟨(finiteToSmallFilled sign).symm,(finiteToSmallFilled sign).symm.continuous⟩ :
    C(_,FiniteSingleCancellation.Filled sign)).comp
      (seamProduct (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign))

theorem isClosedEmbedding_finiteFilledProduct (sign : Fin 1→Bool) :
    IsClosedEmbedding (finiteFilledProduct sign) :=
  (finiteToSmallFilled sign).symm.isClosedEmbedding.comp
    (isClosedEmbedding_seamProduct (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign))

/-- Every product point has the exact same original Filled-domain ball
coordinate used by the OLD spanning disk. -/
theorem finiteBallCoordinates_finiteFilledProduct (sign : Fin 1→Bool) (p : ProductSource (radius sign)) :
    (finiteBallCoordinates sign (finiteFilledProduct sign p):StandardKirbyReference.E4)=
      (finiteSphereProduct sign p:StandardKirbyReference.E4) := by
  change (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign)
    (finiteToSmallFilled sign ((finiteToSmallFilled sign).symm _)):StandardKirbyReference.E4)=_
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Exact middle-slice membership in the old disk, expressed in the original
Filled domain and retaining the complete product parameter disk. -/
theorem finiteFilledProduct_mem_spanningDisk_iff (sign : Fin 1→Bool) (p : ProductSource (radius sign)) :
    (∃d : HandleDisk,(finiteBallCoordinates sign (finiteFilledProduct sign p):StandardKirbyReference.E4)=
      (finiteSpanningDisk sign d:StandardKirbyReference.E4)) ↔ (p.2.2:ℝ)=0 := by
  rw [finiteBallCoordinates_finiteFilledProduct]
  rw [←finiteSphereProduct_mem_spanningDisk_iff sign p]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,Subtype.ext hd.symm⟩
  · rintro ⟨d,hd⟩
    exact ⟨d,congrArg (fun z : sphere (0:StandardKirbyReference.E4) 1=>(z:StandardKirbyReference.E4)) hd.symm⟩

end Poincare4D.Round6FiniteCapSeamConsumer
