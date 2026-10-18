import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideBandInterior

/-! Actual exterior remainder = the large planar disk minus the interior
of the actual two-hole-plus-ribbon disk, with no annulus hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideKeptRegion
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorOutsideCutQuad GeneratorOutsideFilledBand GeneratorOutsideBandInterior GeneratorHoleSquare
abbrev E2 := Schoenflies.Plane
variable {r : ℝ}

def diskPlane : GeneratorRadiusChange.HandleDisk→E2 := fun d=>(GeneratorCapSquare.diskCoordinates d).val

theorem isClosedEmbedding_diskPlane : IsClosedEmbedding diskPlane :=
  isClosed_closedBall.isClosedEmbedding_subtypeVal.comp GeneratorCapSquare.diskCoordinates.isClosedEmbedding

theorem range_diskPlane : range diskPlane=closedBall (0:E2) 1 := by
  change range (Subtype.val∘GeneratorCapSquare.diskCoordinates)=_
  rw [range_comp,GeneratorCapSquare.diskCoordinates.surjective.range_eq,image_univ,Subtype.range_coe]

/-- For ANY actual square coordinates on the unit disk, an interior
square point is an interior disk point. The claim is proved via IOD. -/
theorem norm_lt_one_of_square_interior
    (e : GeneratorRadiusChange.HandleDisk≃ₜ(unitInterval×unitInterval))
    (p : GeneratorRadiusChange.HandleDisk)
    (hp : 0<((e p).1:ℝ)∧((e p).1:ℝ)<1∧0<((e p).2:ℝ)∧((e p).2:ℝ)<1) : ‖(p:Plane)‖<1 := by
  let f : GeneratorRadiusChange.HandleDisk→E2 := rectMap 1∘e
  have hf : IsClosedEmbedding f := (isClosedEmbedding_rectMap 1).comp e.isClosedEmbedding
  have hrange : range f=range (rectMap 1) := by
    rw [show f=rectMap 1∘e from rfl,range_comp,e.surjective.range_eq,image_univ]
  have hin : f p∈interior (range f) := by
    rw [hrange]
    exact (rectMap_interior_iff 1 (e p)).mpr hp
  have hout := mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
    (modelWithCornersSelf ℝ E2) hf.isEmbedding isClosedEmbedding_diskPlane.isEmbedding hin
    (show (modelWithCornersSelf ℝ E2).IsInteriorPoint (f p) from BoundarylessManifold.isInteriorPoint)
  rw [range_diskPlane,interior_closedBall (0:E2) (by norm_num : (1:ℝ)≠0),mem_ball_zero_iff] at hout
  change ‖Complex.orthonormalBasisOneI.repr (p:Plane)‖<1 at hout
  rw [Complex.orthonormalBasisOneI.repr.norm_map] at hout
  exact hout

/-- A point of an original hole disk which also belongs to outsideBase
is on its true circle, regardless of the chosen square coordinates. -/
theorem norm_hole_of_outside (b : Bool) (d : GeneratorRadiusChange.HandleDisk)
    (hz : holeMap (b,d)∈outsideBase) : ‖(d:Plane)‖=1 := by
  have hge := BoundaryPeriodicPortInverse.outsideBase_norm_sub_center hz b
  change portRadius≤‖GlobalSelfPlumbing.center b+portRadius • (d:Plane)-GlobalSelfPlumbing.center b‖ at hge
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤portRadius)] at hge
  have hle := mem_closedBall_zero_iff.mp d.property
  apply le_antisymm hle
  norm_num only [portRadius] at hge
  linarith

/-- The whole short arc, including both original t endpoints of Γ,
accounts for every outsideBase point of a hole which is interior to N. -/
theorem hole_interior_witness (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (d : GeneratorRadiusChange.HandleDisk)
    (hz : holeMap (b,d)∈outsideBase) (hint : holeMap (b,d)∈interior (filledBand hstrip)) :
    ∃q : SmallStrip r, |(q.2:ℝ)|<r∧strip hstrip q=holeMap (b,d) := by
  have hn := norm_hole_of_outside b d hz
  have h := (mem_interior_filledBand_iff hr0 hrpi hstrip ⟨holeMap (b,d),Or.inr (mem_range_self _)⟩).mp hint
  rw [filledBandCoordinates_hole] at h
  let s := (holeSquare hr0 hrpi b d).1
  let v := (holeSquare hr0 hrpi b d).2
  change 0<(if b then 3-(s:ℝ) else (s:ℝ))∧(if b then 3-(s:ℝ) else (s:ℝ))<3∧0<(v:ℝ)∧(v:ℝ)<1 at h
  have hs0 : 0<(s:ℝ) := by
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · exact h.1
    · linarith [h.2.1]
  have hs1 : s=1 := by
    apply Subtype.ext
    change (s:ℝ)=1
    by_contra hne
    have hslt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 hne
    have hnlt := norm_lt_one_of_square_interior (holeSquare hr0 hrpi b) d
      ⟨hs0,hslt,h.2.2.1,h.2.2.2⟩
    rw [hn] at hnlt
    exact (lt_irrefl 1) hnlt
  obtain ⟨t,hd⟩ := (holeSquare_face_iff hr0 hrpi b d).mp hs1
  have he := congrArg (holeSquare hr0 hrpi b) hd
  rw [holeSquare_arc] at he
  have hv : v=t := congrArg Prod.snd he
  have ht0 : 0<(t:ℝ) := hv ▸ h.2.2.1
  have ht1 : (t:ℝ)<1 := hv ▸ h.2.2.2
  let u := (normalCoordinates hr0).symm t
  have hu : |(u:ℝ)|<r := by
    change |r*(2*(t:ℝ)-1)|<r
    apply abs_lt.mpr
    constructor <;> nlinarith
  refine ⟨bandEnd (b,u),hu,?_⟩
  rw [band_hole_coherence hr0 hstrip]
  change holeMap (b,holeArc b r (normalCoordinates hr0 ((normalCoordinates hr0).symm t)))=holeMap (b,d)
  rw [Homeomorph.apply_symm_apply,←hd]

theorem interior_filledBand_on_outside_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (z : outsideBase) :
    (z:Plane)∈interior (filledBand hstrip)↔
      ∃q : SmallStrip r, |(q.2:ℝ)|<r∧strip hstrip q=(z:Plane) := by
  constructor
  · intro hz
    have hn : (z:Plane)∈filledBand hstrip := interior_subset hz
    rcases hn with ⟨p,hp⟩|⟨p,hp⟩
    · refine ⟨p,?_,hp⟩
      exact (strip_interior_iff hr0 hrpi hstrip p).mp (hp.symm ▸ hz)
    · obtain ⟨p,hup,hp'⟩ := hole_interior_witness hr0 hrpi hstrip p.1 p.2 (hp.symm ▸ z.property) (hp.symm ▸ hz)
      exact ⟨p,hup,hp'.trans hp⟩
  · rintro ⟨p,hu,he⟩
    rw [←he]
    exact (strip_interior_iff hr0 hrpi hstrip p).mpr hu
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideKeptRegion
