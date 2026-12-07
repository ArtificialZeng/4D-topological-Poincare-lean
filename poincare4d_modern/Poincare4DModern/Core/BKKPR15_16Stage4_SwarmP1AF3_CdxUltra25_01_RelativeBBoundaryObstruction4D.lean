import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D

/-!
The frozen open-body clearance is compatible with compulsory B-attaching
seams. Any actual hit outside those seams is a forbidden hit, and a
relative injective ambient deformation preserving the obstacle cannot
remove such a hit. These conclusions do not assert that every possible
Stage-2 construction has a forbidden hit.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RelativeB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The full B attaching region contains the entire B seam of the
parallel Stage-1 puncture. This is compulsory attachment, not a
violation of an open-body clearance requirement. -/
theorem cdxUltra25_parallel_basisB_subset_fullB
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hA hB)
    (_hk : S1.kind k j = .parallelTorus m sgn α ρ hα hρ0 hρ hA hB) :
    ∃ i : Fin (S1.T k).stage.toThickened.genus,
      Set.range ((S1.T k).stage.toThickened.basisB i).map ⊆
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  obtain ⟨hg, _, _, hb⟩ := S1.stage1_basis_props k
  refine ⟨j.cast hg.symm, ?_⟩
  rintro x ⟨p, rfl⟩
  have hB8 : |-(8 * α)| ≤ 1 / 2 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  rw [hb j p, hB p]
  rw [((Qv.capSmooth m (extra05_capBIdx Qv m)).swarmParSubCap sgn hB8 hρ0 hρ).disc.agrees_boundary p]
  exact ⟨swarmParAttachingCoord sgn hB8 hρ0 hρ p, rfl⟩

/-- With the unchanged V3 invariant, the full intersection of an
arbitrary B-body with the corresponding full B obstacle must be exactly
the attaching seam, provided that seam is contained in the obstacle. -/
theorem cdxUltra25_v3_Body_inter_fullB_eq_seam
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hsub : Set.range ((S1.T k).stage.toThickened.basisB j).map ⊆
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) :
    (S2.GB k j).bodyCarrier ∩
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map =
      Set.range ((S1.T k).stage.toThickened.basisB j).map := by
  apply subset_antisymm
  · rintro x ⟨h1, h2⟩
    by_contra hn
    exact Set.disjoint_left.mp (W.hGB_openBody_clear_bB k j m) ⟨h1, hn⟩ h2
  · intro x hx
    have hx' := hx
    rw [← S2.seamB k j] at hx'
    exact ⟨hx'.1, hsub hx⟩

/-- An exact, shape-independent obstruction criterion: an injective
ambient move that fixes the Stage-1 carrier pointwise and carries a
known forbidden hit into the fixed full B obstacle cannot produce a
V3-cleared B-body, irrespective of its topology or of the dimension
of the path implementing the move. -/
theorem cdxUltra25_no_v3_B_after_relative_ambient_move
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (f : M → M) (hf : Injective f)
    (hfix : ∀ x ∈ (S1.T k).stage.toThickened.thickening, f x = x)
    (A : Set M)
    (hHit : (A ∩ Set.range
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map).Nonempty)
    (hAway : Disjoint A (S1.T k).stage.toThickened.thickening)
    (hB : MapsTo f
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hBody : f '' A ⊆ (S2.GB k j).bodyCarrier) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) where
  false W := by
    obtain ⟨x, hxA, hxB⟩ := hHit
    have hxBody : f x ∈ (S2.GB k j).bodyCarrier := hBody ⟨x, hxA, rfl⟩
    have hxNot : f x ∉ Set.range ((S1.T k).stage.toThickened.basisB j).map := by
      intro h
      have ht := (S1.T k).stage.toThickened.basisB_subset j h
      have hEq : f (f x) = f x := hfix _ ht
      have hxEq : f x = x := hf hEq
      exact Set.disjoint_left.mp hAway hxA (hxEq ▸ ht)
    exact Set.disjoint_left.mp (W.hGB_openBody_clear_bB k j m) ⟨hxBody, hxNot⟩ (hB hxB)

/-- The same relative obstruction for an arbitrary A-branch. -/
theorem cdxUltra25_no_v3_A_after_relative_ambient_move
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (f : M → M) (hf : Injective f)
    (hfix : ∀ x ∈ (S1.T k).stage.toThickened.thickening, f x = x)
    (A : Set M)
    (hHit : (A ∩ Set.range
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map).Nonempty)
    (hAway : Disjoint A (S1.T k).stage.toThickened.thickening)
    (hB : MapsTo f
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hBody : f '' A ⊆ (S2.GA k j).bodyCarrier) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) where
  false W := by
    obtain ⟨x, hxA, hxB⟩ := hHit
    have hxBody : f x ∈ (S2.GA k j).bodyCarrier := hBody ⟨x, hxA, rfl⟩
    have hxNot : f x ∉ Set.range ((S1.T k).stage.toThickened.basisA j).map := by
      intro h
      have ht := (S1.T k).stage.toThickened.basisA_subset j h
      have hEq : f (f x) = f x := hfix _ ht
      have hxEq : f x = x := hf hEq
      exact Set.disjoint_left.mp hAway hxA (hxEq ▸ ht)
    exact Set.disjoint_left.mp (W.hGA_openBody_clear_bB k j m) ⟨hxBody, hxNot⟩ (hB hxB)

/-- A concrete instance of the shape-independent criterion. A shell containing
the Case-A far region cannot be made V3-clear by any relative ambient
injection that preserves the full B obstacle and fixes the lower stage, even
if the deformed shell is no longer given by a meridian-coordinate formula.
The collar margin in this theorem is existential, not uniform over all
admissible radii. -/
theorem cdxUltra25_no_v3_A_relative_move_of_caseA_shell
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_margin : ∃ ε_ext : ℝ, ε_s < ε_ext ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖v‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v)))
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (f : M → M) (hf : Injective f)
    (hfix : ∀ x ∈ (S1.T l).stage.toThickened.thickening, f x = x)
    (A : Set M)
    (hFar : ∀ z ∈ modelPuncturedTorus4D,
      1 < ‖torusThickInvTheta z-torusBaseE0‖^2 + ‖torusThickInvPhi z-torusBaseE0‖^2 →
      (S1.t k).torusMap j (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ A)
    (hAway : Disjoint A (S1.T l).stage.toThickened.thickening)
    (hBpres : MapsTo f
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hBody : f '' A ⊆ (S2.GA l i).bodyCarrier) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  apply cdxUltra25_no_v3_A_after_relative_ambient_move l m i f hf hfix A ?_ hAway hBpres hBody
  obtain ⟨u, w₀, t, z, hu, hw, _, ht, hz, hFarZ, hEq, _, _⟩ :=
    cdx25p1_caseA_shell_straddles_fixed_bFiber Qv hLift S1 hk hKind hp sgn hExt_margin
  refine ⟨_, hFar z hz hFarZ, ?_⟩
  rw [hEq]
  exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu hw ht

end RelativeB

#print axioms cdxUltra25_parallel_basisB_subset_fullB
#print axioms cdxUltra25_v3_Body_inter_fullB_eq_seam
#print axioms cdxUltra25_no_v3_B_after_relative_ambient_move
#print axioms cdxUltra25_no_v3_A_after_relative_ambient_move
#print axioms cdxUltra25_no_v3_A_relative_move_of_caseA_shell

end Poincare4DModern.Core
