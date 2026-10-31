import ProtectedBoundarySeedTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedBoundaryNormalSeed
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

/-- An actual compactly supported smooth real cutoff; it is constructed
below from the primitive separated compact/open geometry, never assumed
by the final seed target. -/
structure BoundaryFootCutoff (Kfoot O : Set ℂ) where
  chi : ℂ → ℝ
  smooth : ContDiff ℝ ∞ chi
  range : ∀ z, chi z ∈ Icc (0 : ℝ) 1
  support_compact : IsCompact (tsupport chi)
  support_in : tsupport chi ⊆ (O ∩ Kfootᶜ) ∩ ball (0 : ℂ) 2
  boundary_one : EqOn chi (fun _ => 1) (sphere (0 : ℂ) 1)

/-- The existing smooth Urysohn theorem gives zero on a NEIGHBOURHOOD of
Osmall's complement, so the whole closed tsupport, not just support, is
inside Osmall. Its bounded closed support is genuinely compact. -/
theorem exists_boundary_foot_cutoff (Kfoot O : Set ℂ) (hK : IsCompact Kfoot)
    (hSep : Disjoint Kfoot (sphere (0 : ℂ) 1)) (hO : IsOpen O)
    (hCircle : sphere (0 : ℂ) 1 ⊆ O) : Nonempty (BoundaryFootCutoff Kfoot O) := by
  classical
  let Osmall := (O ∩ Kfootᶜ) ∩ ball (0 : ℂ) 2
  have hSmall : IsOpen Osmall := (hO.inter hK.isClosed.isOpen_compl).inter isOpen_ball
  have hCircleSmall : sphere (0 : ℂ) 1 ⊆ Osmall := by
    intro z hz
    refine ⟨⟨hCircle hz,fun hk => disjoint_left.mp hSep hk hz⟩,?_⟩
    apply mem_ball_zero_iff.mpr
    rw [mem_sphere_zero_iff_norm.mp hz]
    norm_num
  obtain ⟨b,hb0,hb1,hbRange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,ℂ)) hSmall.isClosed_compl (show IsClosed (sphere (0 : ℂ) 1) from isClosed_sphere)
      (disjoint_left.mpr (fun z hz hc => hz (hCircleSmall hc))) (n := (⊤ : ℕ∞))
  have hsupp : tsupport (b : ℂ → ℝ) ⊆ Osmall := by
    intro z hz
    by_contra hn
    have hzero : (b : ℂ → ℝ) =ᶠ[𝓝 z] 0 := hb0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hz
  have hCompact : IsCompact (tsupport (b : ℂ → ℝ)) :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport _)
      (fun z hz => ball_subset_closedBall (hsupp hz).2)
  exact ⟨{
    chi := b
    smooth := b.contMDiff.contDiff
    range := hbRange
    support_compact := hCompact
    support_in := hsupp
    boundary_one := fun z hz => hb1.self_of_nhdsSet z hz }⟩

theorem cutoff_foot_zero {Kfoot O : Set ℂ} (C : BoundaryFootCutoff Kfoot O) :
    EqOn C.chi (fun _ => 0) Kfoot := by
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact (C.support_in hs).1.2 hz

end Poincare4D.ActualProtectedBoundaryNormalSeed
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.exists_boundary_foot_cutoff
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.cutoff_foot_zero
