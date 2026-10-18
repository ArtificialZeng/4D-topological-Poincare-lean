import Poincare4D.Freedman.Casson.FiniteCancellation.PortPhase

/-! Exact whole-page membership on the original closed-port seam chart.
The low side uses the signed Hopf product; the high side uses the actual
outside graph. The common port is included in both calculations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonPortCharts
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundarySeam GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorOutsideSurface GeneratorSeifertSurface
open GeneratorHopfBand BoundaryPeriodicLocal

theorem low_phase_product (negative b : Bool) (x : baseAnnulus)
    (hx : ‖(x : Plane)‖ ≤ portRadius) :
    (x : Plane) * KinkyPlumbing.planeTwist negative
      (normalRadius • (seamPhase negative b x : Plane)) =
      (‖(x : Plane)‖ * normalRadius) • (Circle.exp (phaseConstant negative) : Plane) := by
  let c := FramingInvariant.phase (x : Plane) (norm_ne_zero_iff.mp (annulus_norm_pos x).ne')
  have hxc : (x : Plane) = ‖(x : Plane)‖ • (c : Plane) := by
    change (x : Plane) = ‖(x : Plane)‖ • ((x : Plane) / (‖(x : Plane)‖ : Plane))
    rw [Complex.real_smul, mul_div_cancel₀ _ (by exact_mod_cast (annulus_norm_pos x).ne')]
  have ht : KinkyPlumbing.planeTwist negative (seamPhase negative b x : Plane) =
      (Circle.exp (phaseConstant negative) * c⁻¹ : Circle) := by
    rw [seamPhase_low negative b x hx]
    cases negative
    · rfl
    · simpa only [KinkyPlumbing.planeTwist, Complex.conjCLE_apply, phaseConstant,
        ite_true, Circle.exp_zero, one_mul] using (Circle.coe_inv_eq_conj c).symm
  calc
    (x : Plane) * KinkyPlumbing.planeTwist negative
        (normalRadius • (seamPhase negative b x : Plane)) =
        (‖(x : Plane)‖ • (c : Plane)) * KinkyPlumbing.planeTwist negative
          (normalRadius • (seamPhase negative b x : Plane)) := congrArg (fun z => z * _) hxc
    _ = _ := by
      rw [map_smul, ht]
      simp only [Complex.real_smul, Circle.coe_mul, Circle.coe_inv, Complex.ofReal_mul]
      field_simp

def annularPoint (x : baseAnnulus) (w : sphere (0 : Plane) normalRadius) : Source :=
  ⟨((x : Plane), (w : Plane)), x.property.1, x.property.2,
    mem_sphere_zero_iff_norm.mp w.property⟩

theorem seam_surface_iff (negative b : Bool) (x : baseAnnulus)
    (w : sphere (0 : Plane) normalRadius) :
    (boundarySeamChart negative b (x,w) : Space negative) ∈ surfaceSet negative ↔
      (w : Plane) = normalRadius • (seamPhase negative b x : Plane) := by
  change seamMap negative b (annularPoint x w) ∈ surfaceSet negative ↔ _
  by_cases hx : ‖(x : Plane)‖ ≤ portRadius
  · let p : lowPiece := ⟨annularPoint x w, hx⟩
    rw [seamMap_low negative b p, lowMap, localInclusion_mem_surfaceSet]
    have hb : tubeMap negative b (lowTube p) ∈ localBoundary negative := by
      apply (GlobalPlumbingBoundaryDefs.localInclusion_mem_iff negative _).mp
      have h := seamMap_mem_boundary negative b (annularPoint x w)
      rw [seamMap_low negative b p, lowMap] at h
      exact h
    have hp : hopfProduct negative (KinkyPlumbing.closedRealization negative
        (by norm_num : normalRadius ≤ portRadius) (tubeMap negative b (lowTube p))) =
        (x : Plane) * KinkyPlumbing.planeTwist negative (w : Plane) := by
      rw [tubeMap_realization]
      cases b
      · rfl
      · exact hopfProduct_swap negative _
    have hn : ‖(KinkyPlumbing.closedRealization negative
        (by norm_num : normalRadius ≤ portRadius) (tubeMap negative b (lowTube p))).1‖ *
        ‖(KinkyPlumbing.closedRealization negative
        (by norm_num : normalRadius ≤ portRadius) (tubeMap negative b (lowTube p))).2‖ =
        ‖(x : Plane)‖ * normalRadius := by
      rw [tubeMap_realization]
      have hw := mem_sphere_zero_iff_norm.mp w.property
      cases b <;> simp [p, lowTube, annularPoint, KinkyPlumbing.signedSwap_apply,
        KinkyPlumbing.norm_planeTwist, hw, mul_comm]
    simp only [localCondition, hb, true_and, hp, hn]
    constructor
    · intro h
      apply (KinkyPlumbing.planeTwist negative).injective
      apply mul_left_cancel₀ (norm_ne_zero_iff.mp (annulus_norm_pos x).ne')
      exact h.trans (low_phase_product negative b x hx).symm
    · intro h
      rw [h]
      exact low_phase_product negative b x hx
  · let p : highPiece := ⟨annularPoint x w, (lt_of_not_ge hx).le⟩
    rw [seamMap_high negative b p, highMap, outsideInclusion_mem_surfaceSet]
    have he := seamPhase_high negative b x (lt_of_not_ge hx).le (highOutside b p).1 rfl
    change (w : Plane) = normalRadius • (surfacePhase negative (highOutside b p).1 : Plane) ↔ _
    rw [← he]

theorem seam_not_outer_annulus (negative b : Bool) (x : baseAnnulus)
    (w : sphere (0 : Plane) normalRadius) :
    (boundarySeamChart negative b (x,w) : Space negative) ∉
      range (fun q => (outerAnnulus negative q : Space negative)) := by
  change seamMap negative b (annularPoint x w) ∉ _
  by_cases hx : ‖(x : Plane)‖ ≤ portRadius
  · let p : lowPiece := ⟨annularPoint x w, hx⟩
    rw [seamMap_low negative b p]
    rintro ⟨q, hq⟩
    have ho : (outerAnnulus negative q : Space negative) ∈ range (outerMark negative) :=
      mem_range_self _
    have hl : (outerAnnulus negative q : Space negative) ∈ range (localInclusion negative) :=
      ⟨tubeMap negative b (lowTube p), hq.symm⟩
    exact (disjoint_left.mp (disjoint_outerMark_localInclusion negative)) ho hl
  · let p : highPiece := ⟨annularPoint x w, (lt_of_not_ge hx).le⟩
    rw [seamMap_high negative b p]
    rintro ⟨q, hq⟩
    have he := (isClosedEmbedding_outsideInclusion negative).injective hq
    have hn := congrArg (fun z : Outside => ‖(z.1 : Plane)‖) he
    change ‖(q.1 : Plane)‖ = ‖center b + (x : Plane)‖ at hn
    rw [mem_sphere_zero_iff_norm.mp q.1.property] at hn
    have hbound := norm_add_le (center b) (x : Plane)
    rw [norm_center] at hbound
    have hxbound := x.property.2
    norm_num [portRadius, width] at hxbound
    linarith

/-- The equation tests the entire original marked page, including all its
other pieces, across both complete closed port circles. -/
theorem seam_marked_iff (negative b : Bool) (x : baseAnnulus)
    (w : sphere (0 : Plane) normalRadius) :
    (boundarySeamChart negative b (x,w) : Space negative) ∈ markedSurfaceSet negative ↔
      (w : Plane) = normalRadius • (seamPhase negative b x : Plane) := by
  change (_ ∈ surfaceSet negative ∨ _ ∈ range _) ↔ _
  rw [or_iff_left (seam_not_outer_annulus negative b x w)]
  exact seam_surface_iff negative b x w

end Poincare4D.CassonPortCharts
