import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H_FiniteWallRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A finite family of wall charts on the punctured base gives the path and fiber
conditions used by Pass 2. The wall in each chart can be a proper subset of its
enclosing disk. A clear point inside that disk can still reach the outer annulus. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxAstraV3B_stagePaths_of_local_wall_charts
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {L wall : Set M} {b : FramedDiskBoundary M L}
    (st : SmoothModelSurfaceStage4D b)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ) (W : Fin n → Set (Euc 2))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hwall : ∀ i, W i ⊆ closedBall (c i) (d i))
    (hInner : ∀ i, ∀ u ∈ W i, ‖u‖ < (3 / 4 : ℝ))
    (hlocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
      JoinedIn (ball (c i) (D i) \ W i) x y)
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall)
    (hChart : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ wall ↔ u ∈ ⋃ i, W i) :
    CdxAstraV3BStagePaths st wall := by
  classical
  let zero : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  refine ⟨hTor, ?_, ?_, ?_⟩
  · intro u v hlo hhi hmem
    have hPunc : ∀ j, punctureRadius st.toThickened.genus ≤
        ‖u - punctureCenter st.toThickened.genus j‖ := by
      intro j
      by_contra! h
      have hq := punctureBall_norm_lt_quarter st.genus_pos j h.le
      linarith
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((hChart u hhi hPunc v).mp hmem)
    linarith [hInner i u hi]
  · exact fun u hu hp v => (hChart u hu hp v).trans (hChart u hu hp zero).symm
  · have hU : ∀ x ∈ cdxAstraV3BOpenBase st.toThickened.genus,
        ∀ y ∈ cdxAstraV3BOpenBase st.toThickened.genus, JoinedIn (cdxAstraV3BOpenBase st.toThickened.genus) x y := by
      intro x hx y hy
      have hp := punctureRadius_pos st.genus_pos
      obtain ⟨p,h₀,h₁,hs⟩ := s32c_puncturedDisk_path_avoiding_balls
        (fun _ => hp) (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
        (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij]) hx.1 hy.1 hx.2 hy.2
      exact ⟨⟨p,h₀,h₁⟩,hs⟩
    have hcore (u : Euc 2) (hu : u ∈ cdxAstraV3BOpenBase st.toThickened.genus) :
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ wall ↔ u ∈ ⋃ i, W i :=
      hChart u hu.1 (fun j => (hu.2 j).le) zero
    intro u v hu hv hfu hfv
    obtain ⟨p,hp⟩ := cdxAstraV3B_joinedIn_off_local_walls hU c d D W hd hD hRoom hsep hwall hlocal
      (x := u) (y := v) ⟨hu, fun h => hfu ((hcore u hu).mpr h)⟩
      ⟨hv, fun h => hfv ((hcore v hv).mpr h)⟩
    exact ⟨p.toContinuousMap, p.source, p.target,
      fun t => ⟨(hp t).1, fun h => (hp t).2 ((hcore _ (hp t).1).mp h)⟩⟩

#print axioms cdxAstraV3B_stagePaths_of_local_wall_charts

end Poincare4DModern.Core
