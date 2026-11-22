import I3CActualInteriorExchange
import I3CExchangeClearance

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Near the closed Jordan cut, points outside the removed region already
have the safe old sign. This includes every point of the attaching circle. -/
theorem actual_interior_cut_safe_neighborhood {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    (C : InteriorCutCircle N G.read) (mode : Mode)
    (hSide : MapsTo G.read
      (Schoenflies.inside {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c}) (coreSide X mode)) :
    C.closedCut ⊆ interior (C.closedCut ∪ G.read ⁻¹' exchangeSafe mode X) := by
  let L := {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c}
  let g := N.ρ ∘ G.read
  let j := fun z => g z - N.c
  have hTail (w : W U) : w ∈ X ↔ N.c ≤ N.ρ w := by
    have h := congrArg (fun S : Set (W U) => w ∈ S) N.eq
    exact ⟨Eq.mp h,Eq.mpr h⟩
  have hDiff : ContDiffOn ℝ ∞ g C.window := contMDiffOn_iff_contDiffOn.mp
    (N.smooth.comp_contMDiffOn (G.smooth.mono (fun _ h => ball_subset_closedBall (C.window_in_disk h))))
  have hj : ContDiffOn ℝ ∞ j C.window := hDiff.sub contDiffOn_const
  have hReg (z : Disk 2) (hz : z ∈ C.window) (h : g z = N.c) : fderiv ℝ g z ≠ 0 := by
    have hd := G.regular z (ball_subset_closedBall (C.window_in_disk hz)) h
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds (C.window_in_disk hz))
      ball_subset_closedBall)] at hd
  obtain ⟨a,ha,hR⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (E := Disk 2) (f := g) (U := C.window) (a := N.c) (by simp [Disk]) C.open_window
    hDiff C.compact_level C.connected_level hReg
  obtain ⟨e,he,_,_⟩ := smooth_schoenflies ha
  have hJL : Schoenflies.IsJordanCurve L := by
    have hEL : e '' sphere 0 1 = L := he.trans hR
    rw [← hEL]
    exact isJordanCurve_image_sphere e.toHomeomorph 0 zero_lt_one
  have hSeparating := Schoenflies.jordan_curve_theorem hJL
  have hClose : C.closedCut = Schoenflies.inside L ∪ L := (Schoenflies.IsRegionOf.inside L).closure_eq hSeparating
  have hL : L ⊆ C.closedCut := hClose.symm ▸ subset_union_right
  have hz (x : Disk 2) (hx : x ∈ C.window) : x ∈ L ↔ j x = 0 := by
    change (_ ∧ _) ↔ _
    exact ⟨fun h => sub_eq_zero.mpr h.2,fun h => ⟨hx,sub_eq_zero.mp h⟩⟩
  intro x hx
  rw [hClose] at hx
  rcases hx with hx | hx
  · have hw : Schoenflies.inside L ⊆ C.closedCut ∪ G.read ⁻¹' exchangeSafe mode X :=
      subset_closure.trans subset_union_left
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hSeparating.isOpen_inside.mem_nhds hx) hw)
  · have hJet : fderiv ℝ j x ≠ 0 := by
      have hd := ((hDiff.contDiffAt (C.open_window.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
      rw [(hd.sub_const N.c).fderiv]
      exact hReg x hx.1 hx.2
    obtain ⟨O,k,hOpen,hxO,hOW,hk,_,_,hZero,hInside⟩ :=
      exists_signed_regular_defining_function hSeparating C.open_window hx hx.1 hj hz hJet
    have hxClose : x ∈ closure (Schoenflies.inside L) := hL hx
    obtain ⟨y,hyO,hyIn⟩ := mem_closure_iff.mp hxClose O hOpen hxO
    have hySign : 0 < k y := (hInside y hyO).mp hyIn
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (hOpen.mem_nhds hxO) ?_)
    intro z hzO
    by_cases hzC : z ∈ C.closedCut
    · exact Or.inl hzC
    · refine Or.inr ?_
      have hzNotIn : z ∉ Schoenflies.inside L := fun h => hzC (subset_closure h)
      have hzNotZero : k z ≠ 0 := fun h => hzC (hL ((hZero z hzO).mpr h))
      have hzSign : k z < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hzNotIn ((hInside z hzO).mpr h))) hzNotZero
      have hySide := hSide hyIn
      cases mode with
      | attach =>
          change G.read y ∉ X at hySide
          have hyNeg : j y < 0 := by
            exact sub_neg.mpr (lt_of_not_ge (fun h => hySide ((hTail _).mpr h)))
          have hk' : k = -j := hk.resolve_left (fun h => (not_lt_of_ge hyNeg.le) (h ▸ hySign))
          change G.read z ∈ interior X
          rw [neat_interior_eq N]
          have hzp : 0 < j z := by simpa [hk'] using hzSign
          exact sub_pos.mp hzp
      | subtract =>
          change G.read y ∈ interior X at hySide
          have hyPos : 0 < j y := by
            rw [neat_interior_eq N] at hySide
            exact sub_pos.mpr hySide
          have hk' : k = j := hk.resolve_right (fun h => by
            have hh : 0 < -j y := by simpa [h] using hySign
            linarith)
          change G.read z ∉ X
          have hzn : j z < 0 := hk' ▸ hzSign
          exact fun h => (not_le_of_gt (sub_neg.mp hzn)) ((hTail _).mp h)

end Poincare4D.H1.Handle.I3C
