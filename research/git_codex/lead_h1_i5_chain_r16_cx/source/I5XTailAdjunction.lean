import I5XDiskAdjunction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Glue the full trace homotopy to the identity on the actual smaller tail.
Here the overlap is contained in the fixed frontier. -/
theorem extend_retract_from_frontier {Z : Type} [TopologicalSpace Z] {A Y D : Set Z}
    (hA : IsClosed A) (hY : IsClosed Y) (hAY : A ⊆ Y)
    (hret : SetRetract (Y \ interior A) (frontier A ∪ D)) :
    SetRetract Y (A ∪ D) := by
  classical
  let T := Y \ interior A
  obtain ⟨hD, H, hzero, hone, hfix⟩ := hret
  let j := inc T Y sdiff_subset
  have hstay : A ∪ D ⊆ Y := union_subset hAY (subset_union_right.trans (hD.trans sdiff_subset))
  let Zl : Set (unitInterval × Y) := {z | z.2.val ∈ A}
  let Zr : Set (unitInterval × Y) := {z | z.2.val ∈ T}
  have hl : IsClosed Zl := hA.preimage (continuous_subtype_val.comp continuous_snd)
  have hr : IsClosed Zr :=
    (hY.inter isOpen_interior.isClosed_compl).preimage (continuous_subtype_val.comp continuous_snd)
  have hcover : Zl ∪ Zr = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.2.val ∈ A
    · exact Or.inl hz
    · exact Or.inr ⟨z.2.property, fun hi => hz (interior_subset hi)⟩
  let F : unitInterval × Y → Y := fun z =>
    if h : z.2.val ∈ A then z.2 else j (H (z.1, ⟨z.2.val, z.2.property, fun hi => h (interior_subset hi)⟩))
  have hFl (z : unitInterval × Y) (hz : z.2.val ∈ A) : F z = z.2 := by simp [F, hz]
  have hFr (z : unitInterval × Y) (hz : z.2.val ∈ T) : F z = j (H (z.1, ⟨z.2.val, hz⟩)) := by
    dsimp [F]
    split_ifs with ha
    · rw [hfix z.1 ⟨z.2.val, hz⟩ (Or.inl ⟨subset_closure ha, hz.2⟩)]
      rfl
    · rfl
  have hFlc : ContinuousOn F Zl := continuous_snd.continuousOn.congr hFl
  have hFrc : ContinuousOn F Zr := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun z : Zr => (z.val.1, (⟨z.val.2.val, z.property⟩ : T))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact (j.continuous.comp (H.continuous.comp hmap)).congr (fun z => (hFr z.val z.property).symm)
  have hFc : Continuous F := by
    have hc := hFlc.union_of_isClosed hFrc hl hr
    rwa [hcover, continuousOn_univ] at hc
  refine ⟨hstay, ⟨F, hFc⟩, ?_, ?_, ?_⟩
  · intro y
    by_cases ha : y.val ∈ A
    · exact hFl _ ha
    · have ht : y.val ∈ T := ⟨y.property, fun hi => ha (interior_subset hi)⟩
      change F (0, y) = y
      rw [hFr (0, y) ht, hzero]
      rfl
  · intro y
    by_cases ha : y.val ∈ A
    · exact Or.inl ((congrArg Subtype.val (hFl (1, y) ha)).symm ▸ ha)
    · have ht : y.val ∈ T := ⟨y.property, fun hi => ha (interior_subset hi)⟩
      change (F (1, y)).val ∈ A ∪ D
      rw [hFr (1, y) ht]
      rcases hone ⟨y.val, ht⟩ with hf | hd
      · exact Or.inl (hA.frontier_subset hf)
      · exact Or.inr hd
  · intro t y hy
    by_cases ha : y.val ∈ A
    · exact hFl _ ha
    · have ht : y.val ∈ T := ⟨y.property, fun hi => ha (interior_subset hi)⟩
      change F (t, y) = y
      rw [hFr (t, y) ht, hfix t ⟨y.val, ht⟩ (Or.inr (hy.resolve_left ha))]
      rfl

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem tailTradePi1Target_of_diskAdjunctions
    (h2 : twoDiskAdjunctionTarget) (h3 : threeDiskAdjunctionTarget) :
    tailTradePi1Target U := by
  intro B X N mode M Res
  cases mode with
  | attach =>
    let f := M.core.core
    let D := f '' closedBall 0 1
    have hX := neat_isClosed N
    have hinner : f '' ball 0 1 ⊆ Xᶜ := by
      rw [← closedBall_sdiff_sphere]
      exact M.core.side
    have hb : f '' sphere 0 1 ⊆ X := M.core.attaching.trans hX.frontier_subset
    have hd : (⋃ i, (M.sites i).disk) = D := by
      change (⋃ _ : Fin 1, D) = D
      exact iUnion_const _
    have hret : SetRetract (Res.tail \ interior X) (frontier X ∪ D) := by
      apply setRetract_of_stratRetract (U := U)
      simpa only [trace, ← hd] using Res.retract_core
    let hre := extend_retract_from_frontier hX Res.closed Res.nested hret
    have hπ := (h2 X hX f M.core.smooth.continuous M.core.injOn hb hinner).1
    exact ⟨Res.nested, pi1Surj_comp_iso subset_union_left hre.1 hπ (pi1Iso_of_setRetract hre)⟩
  | subtract =>
    let g : CocoreR2 Res.tail (X \ interior Res.tail) M.support .interior 2 := Res.cocore 0
    let D := g.map '' closedBall 0 1
    have hb : g.map '' sphere 0 1 ⊆ Res.tail := by
      rintro _ ⟨z, hz, rfl⟩
      exact Res.closed.frontier_subset (g.boundary (mem_image_of_mem _ ⟨hz, sphere_subset_closedBall hz⟩))
    have hinner : g.map '' ball 0 1 ⊆ Res.tailᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hy
      have hg := g.inside (mem_image_of_mem _ ⟨hz, ball_subset_closedBall hz⟩)
      exact hg.2 ⟨subset_closure hy, hg.1.2⟩
    have hd : (⋃ i, (Res.cocore i).set) = D := by
      ext w
      constructor
      · intro hw
        obtain ⟨i, hi⟩ := mem_iUnion.mp hw
        have he : i = 0 := Subsingleton.elim _ _
        subst i
        exact hi
      · intro hw
        exact mem_iUnion.mpr ⟨0, hw⟩
    have hret : SetRetract (X \ interior Res.tail) (frontier Res.tail ∪ D) := by
      apply setRetract_of_stratRetract (U := U)
      simpa only [trace, ← hd] using Res.retract_cocore
    let hre := extend_retract_from_frontier Res.closed (neat_isClosed N) Res.nested hret
    have hπ := h3 Res.tail Res.closed g.map g.continuous g.injOn hb hinner
    exact ⟨Res.nested, pi1Iso_comp subset_union_left hre.1 hπ (pi1Iso_of_setRetract hre)⟩

end Poincare4D.H1.Handle.I5X
