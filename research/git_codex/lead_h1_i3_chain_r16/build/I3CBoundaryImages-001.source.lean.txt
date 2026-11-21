import I3CCollarSeparation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {γ δ : Path p q} {Δ : γ.Homotopy δ}

private abbrev diskIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

theorem ActualAdmittedCollar.seed_on_unit_circle
    {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) (z : ClosedDisk) (hz : diskRadius z = 1) :
    D.diskTwo.seed (diskIso z.val) = D.annulus.collar
      (diskInAnnulus z (D.annulus.r_lt_one.le.trans_eq hz.symm)) := by
  change DGP.diskTotal D.fill (diskIso.symm (diskIso z.val)) = _
  rw [diskIso.symm_apply_apply,DGP.diskTotal_val]
  exact D.exact_fill z (D.below_one.le.trans_eq hz.symm)

private theorem iso_diskRadius_mem_sphere (z : ClosedDisk) (hz : diskRadius z = 1) :
    diskIso z.val ∈ sphere (0 : Disk 2) 1 := by
  rw [mem_sphere_zero_iff_norm, diskIso.norm_map]
  exact hz

theorem ActualAdmittedCollar.boundary_image_eq_lower_union_upper
    {C : I3A.CollaredDisk R m b X N s γ δ Δ} (D : ActualAdmittedCollar C) :
    D.diskTwo.seed '' sphere 0 1 =
      range (longitudePath C.E.improved.lower : unitInterval → W U) ∪
      range (longitudePath D.upper.upper : unitInterval → W U) := by
  have hL (t : unitInterval) :
      D.diskTwo.seed (diskIso (lowerSemicircle t).val) = longitudePath C.E.improved.lower t :=
    (D.seed_on_unit_circle _ (lower_diskRadius t)).trans (D.annulus.lower_read C.E D.upper t)
  have hU (t : unitInterval) :
      D.diskTwo.seed (diskIso (upperSemicircle t).val) = longitudePath D.upper.upper t :=
    (D.seed_on_unit_circle _ (upper_diskRadius t)).trans (D.annulus.upper_read C.E D.upper t)
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hrad : ‖diskIso.symm z‖ = 1 := by rw [diskIso.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hz
    let x : ClosedDisk := ⟨diskIso.symm z,mem_closedBall_zero_iff.mpr hrad.le⟩
    have hx : diskIso x.val = z := diskIso.apply_symm_apply z
    rcases le_total (diskIso.symm z).im 0 with he | he
    · have hh : x ∈ range lowerSemicircle := range_lowerSemicircle.symm ▸ ⟨hrad,he⟩
      obtain ⟨t,ht⟩ := hh
      rw [← hx,← ht,hL]
      exact Or.inl (mem_range_self t)
    · have hh : x ∈ range upperSemicircle := range_upperSemicircle.symm ▸ ⟨hrad,he⟩
      obtain ⟨t,ht⟩ := hh
      rw [← hx,← ht,hU]
      exact Or.inr (mem_range_self t)
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact ⟨_,iso_diskRadius_mem_sphere _ (lower_diskRadius t),hL t⟩
    · exact ⟨_,iso_diskRadius_mem_sphere _ (upper_diskRadius t),hU t⟩

/-- Every actual marked boundary has a lower point strictly inside the old
tail. In particular the frontier-circle supplier cannot take this input. -/
theorem ActualAdmittedCollar.boundary_meets_old_interior
    {C : I3A.CollaredDisk R m b X N s γ δ Δ} (D : ActualAdmittedCollar C) :
    ((D.diskTwo.seed '' sphere 0 1) ∩ interior X).Nonempty := by
  let w := longitudePath C.E.improved.lower 0
  have hIn : w ∈ interior X := by
    rw [neat_interior_eq N]
    exact (C.E.improved.lower_in_strict_band (longitude 0)).1
  exact ⟨w,D.boundary_image_eq_lower_union_upper.symm ▸ Or.inl (mem_range_self 0),hIn⟩

theorem ActualAdmittedCollar.boundary_not_into_frontier
    {C : I3A.CollaredDisk R m b X N s γ δ Δ} (D : ActualAdmittedCollar C) :
    ¬ D.diskTwo.seed '' sphere 0 1 ⊆ frontier X := by
  intro h
  obtain ⟨w,hB,hI⟩ := D.boundary_meets_old_interior
  exact (h hB).2 hI

end Poincare4D.H1.Handle.I3C
