import ActualParentPage

/-! The actual outer radial annulus joining the round-four page graph to
the original retained attaching core. All points remain in the SAME parent
boundary. Immediate consumer: attaching this annulus to the constructed page
before compression by the original-radius child caps. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CassonOuterAnnulus
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open Round4ActualOutsidePage Round4ActualLocalPage

abbrev OuterCircle := sphere (0 : Plane) 3
abbrev RadialAnnulus := OuterCircle × I

def outerBase (z : OuterCircle) : outsideBase :=
  ⟨z, outerCircle_mem_outsideBase z⟩

private theorem continuous_outerBase : Continuous outerBase :=
  continuous_subtype_val.subtype_mk _

private def normal (f : C(outsideBase,Circle)) (p : RadialAnnulus) :
    closedBall (0 : Plane) normalRadius :=
  ⟨(normalRadius * (1 - (p.2 : ℝ))) • (f (outerBase p.1) : Plane), by
    rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.property.2)),
      Circle.norm_coe, mul_one]
    have h := p.2.property.1
    norm_num [normalRadius] at *
    linarith⟩

private theorem normal_norm (f : C(outsideBase,Circle)) (p : RadialAnnulus) :
    ‖(normal f p : Plane)‖ = normalRadius * (1 - (p.2 : ℝ)) := by
  change ‖(normalRadius * (1 - (p.2 : ℝ))) • (f (outerBase p.1) : Plane)‖ = _
  rw [norm_smul,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.property.2)),
    Circle.norm_coe, mul_one]

private theorem continuous_normal (f : C(outsideBase,Circle)) : Continuous (normal f) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_const.sub
    (continuous_subtype_val.comp continuous_snd))).smul
    (continuous_subtype_val.comp (f.continuous.comp
      (continuous_outerBase.comp continuous_fst)))

def radialAnnulus (negative : Bool) (f : C(outsideBase,Circle)) :
    C(RadialAnnulus,BoundarySpace negative) :=
  ⟨fun p => ⟨outerMark negative (p.1,normal f p), by
    rw [outerMark, Function.comp_apply, outsideInclusion_mem_iff]
    intro h
    have hbase : ‖(p.1 : Plane)‖ < 3 := h.1
    rw [mem_sphere_zero_iff_norm.mp p.1.property] at hbase
    exact (lt_irrefl _ hbase)⟩,
    ((isClosedEmbedding_outerMark negative).continuous.comp
      (continuous_fst.prodMk (continuous_normal f))).subtype_mk _⟩

theorem radialAnnulus_isClosedEmbedding (negative : Bool) (f : C(outsideBase,Circle)) :
    IsClosedEmbedding (radialAnnulus negative f) := by
  apply (radialAnnulus negative f).continuous.isClosedEmbedding
  intro p q h
  have he := (isClosedEmbedding_outerMark negative).injective (congrArg Subtype.val h)
  have hz : p.1 = q.1 := congrArg (fun x : OuterTorus => x.1) he
  have hn := congrArg (fun x : OuterTorus => ‖(x.2 : Plane)‖) he
  change ‖(normal f p : Plane)‖ = ‖(normal f q : Plane)‖ at hn
  rw [normal_norm, normal_norm] at hn
  refine Prod.ext hz (Subtype.ext ?_)
  norm_num [normalRadius] at hn
  linarith

theorem radialAnnulus_zero (negative : Bool) (f : C(outsideBase,Circle)) (z : OuterCircle) :
    radialAnnulus negative f (z,0) = outsideGraph negative f (outerBase z) := by
  apply Subtype.ext
  change outsideInclusion negative (outerBase z,normal f (z,0)) = _
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [normal, unitInterval.coe_zero, sub_zero, mul_one]
  rfl

theorem radialAnnulus_one (negative : Bool) (f : C(outsideBase,Circle)) (z : OuterCircle) :
    (radialAnnulus negative f (z,1) : Space negative) =
      outerMark negative (z,⟨0,by simp [normalRadius]⟩) := by
  change outerMark negative (z,normal f (z,1)) = _
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [normal, unitInterval.coe_one, sub_self, mul_zero, zero_smul]

/-- Every annulus point lies in the retained outer collar, which the
supported tube normalization fixes pointwise. -/
theorem radialAnnulus_in_collar (negative : Bool) (f : C(outsideBase,Circle))
    (p : RadialAnnulus) :
    (radialAnnulus negative f p : Space negative) ∈ range (GlobalPlumbingCollar.collar negative) := by
  exact ⟨((p.1,normal f p),0),GlobalPlumbingCollar.collar_zero negative _⟩

theorem radialAnnulus_outsideGraph_iff (negative : Bool) (f : C(outsideBase,Circle))
    (p : RadialAnnulus) (z : outsideBase) :
    radialAnnulus negative f p = outsideGraph negative f z ↔
      p.2 = 0 ∧ outerBase p.1 = z := by
  constructor
  · intro h
    have he := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val h)
    have hz : outerBase p.1 = z := congrArg Prod.fst he
    have hn := congrArg (fun x : Outside => ‖(x.2 : Plane)‖) he
    change ‖(normal f p : Plane)‖ = ‖normalRadius • (f z : Plane)‖ at hn
    rw [normal_norm, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ normalRadius),
      Circle.norm_coe, mul_one] at hn
    refine ⟨Subtype.ext ?_, hz⟩
    change (p.2 : ℝ) = 0
    norm_num [normalRadius] at hn
    exact congrArg (fun t : I => (t:ℝ)) hn
  · rintro ⟨ht,hz⟩
    rw [← hz, show p = (p.1,0) from Prod.ext rfl ht, radialAnnulus_zero]

/-- The annulus is disjoint from the entire physical local plumbing piece;
in particular, it cannot introduce a hidden intersection with its page. -/
theorem radialAnnulus_ne_localPage (negative : Bool) (f : C(outsideBase,Circle))
    (p : RadialAnnulus) (q : Round4ActualLocalPage.Annulus) :
    radialAnnulus negative f p ≠ localPage negative q := by
  intro he
  apply disjoint_left.mp (disjoint_outerMark_localInclusion negative)
    (mem_range_self (f := outerMark negative) (p.1,normal f p))
  change (radialAnnulus negative f p : Space negative) ∈ range (localInclusion negative)
  rw [congrArg Subtype.val he]
  exact mem_range_self _

end Poincare4D.CassonOuterAnnulus
