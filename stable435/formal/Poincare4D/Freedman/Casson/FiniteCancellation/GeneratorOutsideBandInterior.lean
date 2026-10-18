import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideFilledBand
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! Ambient plane interiors of the actual filled ribbon disk. Invariance
of domain is used with its proved Brouwer instance, never as a new input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideBandInterior
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GeneratorOutsideFilledBand GeneratorOutsideCutQuad GeneratorHoleSquare
abbrev E2 := Schoenflies.Plane
abbrev Rect (L : ℝ) := Icc (0:ℝ) L×unitInterval

def rectMap (L : ℝ) (p : Rect L) : E2 := GeneratorLocalCutBoundary.planeCoordinates (p.1,p.2)

theorem isClosedEmbedding_rectMap (L : ℝ) : IsClosedEmbedding (rectMap L) := by
  apply (GeneratorLocalCutBoundary.planeCoordinates.continuous.comp
    (continuous_subtype_val.prodMap continuous_subtype_val)).isClosedEmbedding
  intro p q he
  have hp := GeneratorLocalCutBoundary.planeCoordinates.injective he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))

theorem range_rectMap (L : ℝ) : range (rectMap L)=
    GeneratorLocalCutBoundary.planeCoordinates '' (Icc (0:ℝ) L×ˢIcc (0:ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨((p.1:ℝ),(p.2:ℝ)),⟨p.1.property,p.2.property⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(⟨p.1,hp.1⟩,⟨p.2,hp.2⟩),rfl⟩

theorem rectMap_interior_iff (L : ℝ) (p : Rect L) :
    rectMap L p∈interior (range (rectMap L))↔
      0<(p.1:ℝ)∧(p.1:ℝ)<L∧0<(p.2:ℝ)∧(p.2:ℝ)<1 := by
  rw [range_rectMap,←GeneratorLocalCutBoundary.planeCoordinates.image_interior,interior_prod_eq,interior_Icc,interior_Icc]
  constructor
  · rintro ⟨q,hq,he⟩
    have hp := GeneratorLocalCutBoundary.planeCoordinates.injective he
    change q=((p.1:ℝ),(p.2:ℝ)) at hp
    simpa only [hp,mem_prod,mem_Ioo,and_assoc] using hq
  · intro hp
    exact ⟨((p.1:ℝ),(p.2:ℝ)),⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,rfl⟩

variable {r : ℝ}

theorem isCompact_filledBand (hstrip : r≤GeneratorOutsideRibbon.radius) : IsCompact (filledBand hstrip) :=
  (isCompact_range (strip hstrip).continuous).union (isCompact_range holeMap.continuous)

def bandPlane (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Rect 3→E2 := fun p=>GeneratorOutsideCutQuad.repr ((filledBandCoordinates hr0 hrpi hstrip).symm p).val

theorem isClosedEmbedding_bandPlane (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) : IsClosedEmbedding (bandPlane hr0 hrpi hstrip) :=
  GeneratorOutsideCutQuad.repr.isClosedEmbedding.comp ((isCompact_filledBand hstrip).isClosed.isClosedEmbedding_subtypeVal.comp
    (filledBandCoordinates hr0 hrpi hstrip).symm.isClosedEmbedding)

theorem range_bandPlane (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (bandPlane hr0 hrpi hstrip)=GeneratorOutsideCutQuad.repr '' filledBand hstrip := by
  change range ((GeneratorOutsideCutQuad.repr∘Subtype.val)∘(filledBandCoordinates hr0 hrpi hstrip).symm)=_
  rw [range_comp,(filledBandCoordinates hr0 hrpi hstrip).symm.surjective.range_eq,image_univ,range_comp,Subtype.range_coe]

/-- Ambient interior is intrinsic under the two ACTUAL embeddings of the
same full rectangle; no boundary-preservation assumption is introduced. -/
theorem bandPlane_interior_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (p : Rect 3) :
    bandPlane hr0 hrpi hstrip p∈interior (range (bandPlane hr0 hrpi hstrip)) ↔
      0<(p.1:ℝ)∧(p.1:ℝ)<3∧0<(p.2:ℝ)∧(p.2:ℝ)<1 := by
  have hi : (modelWithCornersSelf ℝ E2).IsInteriorPoint (rectMap 3 p) := BoundarylessManifold.isInteriorPoint
  have hj : (modelWithCornersSelf ℝ E2).IsInteriorPoint (bandPlane hr0 hrpi hstrip p) := BoundarylessManifold.isInteriorPoint
  constructor
  · intro hp
    apply (rectMap_interior_iff 3 p).mp
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (modelWithCornersSelf ℝ E2) (isClosedEmbedding_bandPlane hr0 hrpi hstrip).isEmbedding
      (isClosedEmbedding_rectMap 3).isEmbedding hp hj
  · intro hp
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (modelWithCornersSelf ℝ E2) (isClosedEmbedding_rectMap 3).isEmbedding
      (isClosedEmbedding_bandPlane hr0 hrpi hstrip).isEmbedding ((rectMap_interior_iff 3 p).mpr hp) hi

theorem mem_interior_filledBand_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (x : filledBand hstrip) :
    (x:Plane)∈interior (filledBand hstrip)↔
      0<((filledBandCoordinates hr0 hrpi hstrip x).1:ℝ)∧
      ((filledBandCoordinates hr0 hrpi hstrip x).1:ℝ)<3∧
      0<((filledBandCoordinates hr0 hrpi hstrip x).2:ℝ)∧
      ((filledBandCoordinates hr0 hrpi hstrip x).2:ℝ)<1 := by
  have hm : GeneratorOutsideCutQuad.repr (x:Plane)∈interior (range (bandPlane hr0 hrpi hstrip))↔(x:Plane)∈interior (filledBand hstrip) := by
    rw [range_bandPlane,←GeneratorOutsideCutQuad.repr.image_interior]
    constructor
    · rintro ⟨y,hy,he⟩
      exact GeneratorOutsideCutQuad.repr.injective he ▸ hy
    · intro hx
      exact mem_image_of_mem GeneratorOutsideCutQuad.repr hx
  have hp := bandPlane_interior_iff hr0 hrpi hstrip (filledBandCoordinates hr0 hrpi hstrip x)
  have he : bandPlane hr0 hrpi hstrip (filledBandCoordinates hr0 hrpi hstrip x)=GeneratorOutsideCutQuad.repr (x:Plane) := by
    change GeneratorOutsideCutQuad.repr ((filledBandCoordinates hr0 hrpi hstrip).symm (filledBandCoordinates hr0 hrpi hstrip x)).val=_
    rw [Homeomorph.symm_apply_apply]
  rw [he] at hp
  exact hm.symm.trans hp

/-- Both endpoint short arcs belong to the interior of the full filled
band exactly when the transverse real parameter is strict. -/
theorem strip_interior_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (p : SmallStrip r) :
    strip hstrip p∈interior (filledBand hstrip)↔|(p.2:ℝ)|<r := by
  rw [mem_interior_filledBand_iff hr0 hrpi hstrip ⟨strip hstrip p,Or.inl (mem_range_self p)⟩,
    filledBandCoordinates_strip]
  change (0<1+(p.1:ℝ)∧1+(p.1:ℝ)<3∧0<((p.2:ℝ)+r)/(2*r)∧((p.2:ℝ)+r)/(2*r)<1)↔_
  have hr2 : 0<2*r := by positivity
  constructor
  · intro hp
    apply abs_lt.mpr
    have h0 := (lt_div_iff₀ hr2).mp hp.2.2.1
    have h1 := (div_lt_one hr2).mp hp.2.2.2
    constructor <;> linarith
  · intro hp
    obtain ⟨hp0,hp1⟩ := abs_lt.mp hp
    refine ⟨by linarith [p.1.property.1],by linarith [p.1.property.2],?_,?_⟩
    · exact div_pos (by linarith) hr2
    · apply (div_lt_one hr2).mpr
      linarith
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideBandInterior
