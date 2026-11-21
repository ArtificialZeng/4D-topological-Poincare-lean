import I3CInteriorSafeSide

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def ExchangeGeometry.observed {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) : Set (W U) := ⋃ i, (E.disk i).read '' cutDisk

/-- Choose the small support on the actual disjoint family. Every result
deletes exactly the chosen core's old frontier from the unchanged reads. -/
theorem isolated_exchange_of_actual_interior_cut {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) :
    ∃ M : InteriorExchange B N, M.site.disk = (E.disk i).read '' C.closedCut ∧
      (E.observed ∩ closure M.window ⊆ M.site.disk ∪ exchangeSafe M.mode X) ∧
      ∀ r : M.Result,
        E.observed ∩ frontier r.tail = E.observed ∩ (frontier X \ M.site.disk) := by
  classical
  let f := (E.disk i).read
  let D := f '' C.closedCut
  have hKC : C.closedCut ⊆ cutDisk := C.inside_in_disk.trans ball_subset_closedBall
  have hDB : D ⊆ B := (image_mono hKC).trans (E.disk i).band.image_subset
  obtain ⟨mode,Q,M,hm,_,hDisk,hSeed⟩ := interior_exchange_of_actual_circle_cut (E.disk i) hB
    (fun _ hx => (E.inV i hx).2) C hB hDB Subset.rfl
  have hMD : M.site.disk = D := hDisk.trans hSeed
  have hSide : MapsTo f
      (Schoenflies.inside {z | z ∈ C.window ∧ N.ρ (f z) = N.c}) (coreSide X M.mode) := by
    intro z hz
    have hF : f z ∉ frontier X := by
      rw [neat_frontier_eq N]
      exact C.inside_clear z hz
    have hD : f z ∈ M.site.disk := hMD.symm ▸ mem_image_of_mem _ (subset_closure hz)
    obtain ⟨v,hv,heq⟩ := hD
    exact M.site.side ⟨v,⟨hv,fun ha => hF (heq ▸ M.site.attaching ⟨v,ha,rfl⟩)⟩,heq⟩
  let Good := C.closedCut ∪ f ⁻¹' exchangeSafe M.mode X
  have hGood : C.closedCut ⊆ interior Good := actual_interior_cut_safe_neighborhood (E.disk i) C M.mode hSide
  let Bad₀ := cutDisk ∩ (interior Good)ᶜ
  have hBad₀ : IsCompact Bad₀ :=
    (isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset
      (isClosed_closedBall.inter isOpen_interior.isClosed_compl) inter_subset_left
  let Bad₁ : Set (W U) := ⋃ j : {j : Fin E.presentation.count // j ≠ i}, (E.disk j.val).read '' cutDisk
  have hBad₁ : IsCompact Bad₁ :=
    isCompact_iUnion (fun j => (isCompact_closedBall (0 : Disk 2) 1).image_of_continuousOn
      (E.disk j.val).smooth.continuousOn)
  let Bad := f '' Bad₀ ∪ Bad₁
  have hBad : IsCompact Bad :=
    (hBad₀.image_of_continuousOn ((E.disk i).smooth.continuousOn.mono inter_subset_left)).union hBad₁
  have hDBad : Disjoint D Bad := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ (⟨w,hw,h⟩ | h)
    · exact hw.2 ((E.disk i).injOn hw.1 (hKC hz) h ▸ hGood hz)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (E.disjoint j.property.symm) (mem_image_of_mem f (hKC hz)) hj
  have hSub : E.observed \ (D ∪ exchangeSafe M.mode X) ⊆ Bad := by
    rintro w ⟨hw,hNo⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    by_cases hi : j = i
    · subst j
      obtain ⟨z,hz,rfl⟩ := hj
      refine Or.inl ⟨z,⟨hz,?_⟩,rfl⟩
      intro h
      rcases interior_subset h with hd | hs
      · exact hNo (Or.inl (mem_image_of_mem f hd))
      · exact hNo (Or.inr hs)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hi⟩,hj⟩)
  have hSep : Disjoint D (closure (E.observed \ (D ∪ exchangeSafe M.mode X))) :=
    hDBad.mono_right (closure_minimal hSub hBad.isClosed)
  have hKD : IsCompact D := ((isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset
    isClosed_closure hKC).image_of_continuousOn ((E.disk i).smooth.continuousOn.mono hKC)
  obtain ⟨O,hO,hDO,hOB,hClear⟩ := exists_isolated_exchange_window hKD hB hDB hSep
  let M' : InteriorExchange B N := { M with
    window := O
    open_window := hO
    disk_in := hMD.symm ▸ hDO
    band_in := subset_closure.trans hOB }
  have hM' : E.observed ∩ closure M'.window ⊆ M'.site.disk ∪ exchangeSafe M'.mode X :=
    hMD.symm ▸ hClear
  exact ⟨M',hMD,hM',fun r => M'.frontier_on_isolated_disks r hM'⟩

end Poincare4D.H1.Handle.I3C
