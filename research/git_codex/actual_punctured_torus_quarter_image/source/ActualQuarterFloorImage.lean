import ActualQuarterBandImage

/-! Exact image of the original quotient map onto the original full floor quadrant. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPuncturedTorusQuadrant
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

theorem quarter_lift_has_positive_floor (c : Bool) {w : ℂ} (hw : w ∈ quarterLift) :
    ∃ x ∈ floorSurf c, x ∈ quadrant false false ∧ surfChart c x = π w := by
  rcases quarterLift_subset_union hw with h | h
  · obtain ⟨q, hq, he⟩ := surjOn_quadLift h
    have hqf : q ∈ floorQ false false := pageQ_eq_floorQ ▸ hq
    have hx : (thF', q) ∈ pagePart := ⟨rfl, hqf.1⟩
    refine ⟨(thF', q), Or.inl hx, ?_, ?_⟩
    · change 0 ≤ sgn false * q.re ∧ 0 ≤ sgn false * q.im
      exact hqf.2
    · rw [surfChart_page hx c, floorChart_eq hqf, refl_ff, refl_ff, he]
  · obtain ⟨p, hp, hq, he⟩ := band_lift_has_positive_point c h
    exact ⟨bandPt c p, Or.inr ⟨p, hp, rfl⟩, hq, (surfChart_band c hp).trans he⟩

theorem positive_floor_has_quarter_lift (c : Bool) {x : ℝ × ℂ}
    (hx : x ∈ floorSurf c) (hq : x ∈ quadrant false false) :
    ∃ w ∈ quarterLift, surfChart c x = π w := by
  rcases hx with hp | hb
  · have hxf : x.2 ∈ floorQ false false := ⟨hp.2, hq⟩
    have hxp : x.2 ∈ pageQ := pageQ_eq_floorQ.symm ▸ hxf
    refine ⟨quadLift x.2, liftQ_subset_quarterLift (mapsTo_quadLift hxp), ?_⟩
    rw [surfChart_page hp c, floorChart_eq hxf, refl_ff, refl_ff]
  · obtain ⟨p, hp, rfl⟩ := hb
    obtain ⟨w, hw, he⟩ := band_positive_has_lift c hp hq
    exact ⟨w, bandHalf_subset_quarterLift hw, (surfChart_band c hp).trans he⟩

theorem image_positive_floor (c : Bool) :
    surfChart c '' (floorSurf c ∩ quadrant false false) = π '' quarterLift := by
  ext m
  constructor
  · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := positive_floor_has_quarter_lift c hx hq
    exact ⟨w, hw, he.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hq, he⟩ := quarter_lift_has_positive_floor c hw
    exact ⟨x, ⟨hx, hq⟩, he⟩

theorem quarterMap_mem_floorDomain (s : Bool) (w : quarterLift) :
    quarterMap w ∈ floorDomain s false false := by
  obtain ⟨x, hx, hq, he⟩ := quarter_lift_has_positive_floor (xor s true) w.property
  have hf : floorSurfHomeo (xor s true) ⟨x, hx⟩ = quarterMap w := by
    apply Subtype.ext
    exact he
  change (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) : ℝ × ℂ)
    ∈ quadrant false false
  rw [← hf, (floorSurfHomeo (xor s true)).symm_apply_apply]
  exact hq

theorem mem_floorDomain_iff_exists_quarter_lift (s : Bool) (m : torSurf) :
    m ∈ floorDomain s false false ↔ ∃ w ∈ quarterLift, π w = (m : Tor) := by
  constructor
  · intro hm
    let x := (floorSurfHomeo (xor s true)).symm m
    obtain ⟨w, hw, he⟩ := positive_floor_has_quarter_lift (xor s true) x.property hm
    refine ⟨w, hw, he.symm.trans ?_⟩
    exact congrArg Subtype.val ((floorSurfHomeo (xor s true)).apply_symm_apply m)
  · rintro ⟨w, hw, he⟩
    have hm : m = quarterMap ⟨w, hw⟩ := Subtype.ext he.symm
    rw [hm]
    exact quarterMap_mem_floorDomain s ⟨w, hw⟩

theorem range_quarterMap (s : Bool) : Set.range quarterMap = floorDomain s false false := by
  ext m
  constructor
  · rintro ⟨w, rfl⟩; exact quarterMap_mem_floorDomain s w
  · intro hm
    obtain ⟨w, hw, he⟩ := (mem_floorDomain_iff_exists_quarter_lift s m).mp hm
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩

/-- Restriction of the original quotient map; the codomain is the original full floor quadrant. -/
def quarterDomainMap (s : Bool) : C(quarterLift, floorDomain s false false) where
  toFun w := ⟨quarterMap w, quarterMap_mem_floorDomain s w⟩
  continuous_toFun := quarterMap.continuous.subtype_mk _

theorem quarterDomainMap_bijective (s : Bool) : Function.Bijective (quarterDomainMap s) := by
  constructor
  · intro w v h
    exact quarterMap_injective (congrArg Subtype.val h)
  · rintro ⟨m, hm⟩
    obtain ⟨w, hw⟩ := (range_quarterMap s).symm ▸ hm
    exact ⟨w, Subtype.ext hw⟩

/-- Actual homeomorphism, including the lateral band, with no image certificate input. -/
def quarterLiftHomeomorph (s : Bool) : quarterLift ≃ₜ floorDomain s false false := by
  have : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  exact (quarterDomainMap s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (quarterDomainMap s) (quarterDomainMap_bijective s))

theorem quarterLiftHomeomorph_val (s : Bool) (w : quarterLift) :
    ((quarterLiftHomeomorph s w : torSurf) : Tor) = π (w : ℂ) := rfl

end Poincare4D.ActualPuncturedTorusQuadrant
