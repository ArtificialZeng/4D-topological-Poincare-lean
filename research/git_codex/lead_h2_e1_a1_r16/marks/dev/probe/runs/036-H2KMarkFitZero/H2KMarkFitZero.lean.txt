import H2KMarkTouchingFootprints

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The recorded zero-index fit permits contact between the two away
footprints. Everything else can be held fixed, including the squeeze
scale and all three upper patches. -/
theorem zero_fit_allows_touching_away (O : AnchoredOutput seed) :
    ∃ D : SharpFittedPatches (canonicalWindows O) 0,
      ∃ E : H2L.CoordinateFootprint (P ⊕ U), D.bottomExtra = some E ∧
        (D.bottomResident.carrier ∩ E.carrier).Nonempty ∧
        Disjoint D.bottomResident.carrier (interior E.carrier) ∧
        (frontier E.carrier \ D.bottomResident.carrier).Nonempty := by
  let w := canonicalWindows O
  let D := designedFit O 0
  let G := interior (tail w (w.first 0)) \ tail w (w.middle 0)
  let V := endBases U (lowerSide w 0) ∩ foot U ⁻¹' G
  have hG : IsOpen G := isOpen_interior.sdiff (O.ends.raw.closed _)
  have hV : IsOpen V := (isOpen_endBases _).inter (hG.preimage (foot_continuous U))
  have hW : V.Nonempty := by
    obtain ⟨x,hside,hx⟩ := side_meets_open_shell O (lowerSide w 0) ((canonical_selection O).1.2.2.1 0).1
    rw [← foot_image_endBases (U := U)] at hside
    obtain ⟨p,hp,rfl⟩ := hside
    exact ⟨p,hp,hx⟩
  obtain ⟨A,E,hA,hE,ht,hd,hf⟩ := CoordinateFootprint.mark_touching_footprints hV hW
  have hAe := union_subset hA hE
  have hz : w.first 0 = 0 := first_zero_of_e1R2 (canonical_selection O)
  let D' : SharpFittedPatches w 0 :=
    { D with
      yAway := A.carrier ∪ E.carrier
      yAway_compact := A.compact.union E.compact
      yAway_resident := by
        have hh := (hA (interior_subset A.centre_in)).2
        exact ⟨A.centre,interior_mono subset_union_left A.centre_in,
          interior_subset hh.1, fun h => hh.2 (interior_subset h)⟩
      yAway_extends := fun h => False.elim ((Nat.ne_of_gt h) hz)
      yAway_side := hAe.trans inter_subset_left
      bottomResident := A
      bottomExtra := some E
      bottom_eq := rfl
      lower_clear := fun _ hp => Or.inl (hAe hp).2 }
  exact ⟨D',E,rfl,ht,hd,hf⟩

end Poincare4D.H2K
