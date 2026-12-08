import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

lemma cdx24P2_retainedFibre_clear_narrowStatic
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z)
    (hCr : extra05E_crescentUnion Qv ⊆ Z)
    (k : Qv.Q.S.κ) {u : Euc 2} (hu : ‖u‖ < 1)
    (hRet : ∀ j, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖)
    (v : ClosedD2)
    (hAvoid : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉
      sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉
      s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) := by
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
  have hy_ret : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,hRet,rfl⟩,rfl⟩
  rintro (((((hW|hCol)|hCap)|hNS)|hCresc)|hNar)
  · exact Set.disjoint_left.mp ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1 hy_ret hW
  · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hCol
    by_cases he : m = k
    · subst m
      exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p hu) hm
    · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 m (Ne.symm he) p)
        (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hCap with ⟨m,⟨pa,hpa⟩|⟨pa,hpa⟩⟩
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret (hCar
        (Set.mem_iUnion.mpr ⟨m,Or.inl ⟨pa.1,((oc.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩))
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret (hCar
        (Set.mem_iUnion.mpr ⟨m,Or.inr ⟨pa.1,((oc.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩))
  · exact hAvoid (Or.inr hNS)
  · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret (hCr hCresc)
  · exact hAvoid (Or.inl hNar)

lemma cdx24P2_retainedFibre_clear_localFill
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (k : Qv.Q.S.κ) {u : Euc 2} (hu : ‖u‖ < 1)
    (hRet : ∀ j, (S1.δ k).1 j < ‖u - (S1.C k).u j‖)
    (v : ClosedD2) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉ s24cLocalFillUnion S1 := by
  intro hh
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
  have hy_ret : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,fun j => (hRet j).le,rfl⟩,rfl⟩
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hh
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
  cases hk : S1.kind m j with
  | parallelTorus => simp [hk] at hj
  | localFill =>
    simp only [hk] at hj
    have hnot : ¬ S1.isParTorus m j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]
    by_cases he : m = k
    · subst m
      rcases hj with ⟨_,⟨q,hq,rfl⟩,hEq⟩
      by_cases hlt : ‖(q.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j
      · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret k j hnot)
          ⟨handleToEuc4 q,⟨q,hlt,rfl⟩,hEq⟩ hy_ret
      · have heq : ‖(q.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j := le_antisymm hq (not_lt.mp hlt)
        have hqret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(q.1 : Euc 2) - (S1.C k).u m‖ := by
          intro m
          by_cases hmj : m=j
          · rw [hmj,heq]
          · have htri := norm_sub_norm_le ((S1.C k).u j - (S1.C k).u m) ((S1.C k).u j-q.1.1)
            rw [show ((S1.C k).u j-(S1.C k).u m)-((S1.C k).u j-q.1.1)=q.1.1-(S1.C k).u m by abel,
              norm_sub_rev ((S1.C k).u j) q.1.1,heq] at htri
            linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hmj)]
        have hz := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
          ⟨q,hqret,rfl⟩ ⟨p,fun j => (hRet j).le,rfl⟩ hEq
        have hu_eq : (q.1 : Euc 2) = u := by
          simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,p] using
            congrArg (fun z => (euc4ToEuc2Prod z).1) hz
        rw [hu_eq] at heq
        linarith [hRet j]
    · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j k hnot (Ne.symm he)) hj
        (by rw [S1.stage1_thickening_eq k]; exact Or.inl hy_ret)

/-- Persistent static/local/retained-guard obstacle for a strict
retained-base meridian. The foreign retained blocks are included so a
meridian cannot create new retained contacts on any other label. -/
def cdx24P2GuardedMeridianObs (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (A : Qv.Q.S.κ → Set (Euc 2)) (k : Qv.Q.S.κ) : Set M :=
  s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ s24cLocalFillUnion S1 ∪
    (⋃ m, cdx24P2RetainedGuardAt S1 m (A m)) ∪
      ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, S1.B.swarmRetainedBase S1.ρ m.1

/-- Actual strict retained-base meridian cap along a selected guard-free
path, with the complete persistent obstacle union (including other
retained bases). Only the strict seam-fringe extension is separate. -/
theorem cdx24P2_guarded_meridian_cap_of_selected_path
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1) (hCL : V0Stage1ClosedLocalFillClear S1)
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z) (hCr : extra05E_crescentUnion Qv ⊆ Z)
    (A : Qv.Q.S.κ → Set (Euc 2)) (hA : ∀ k, IsClosed (A k))
    (k : Qv.Q.S.κ) (sph : S24CRound1SphereOne Qv hLift S1 k ∅)
    (hGuardSph : Disjoint (⋃ m, cdx24P2RetainedGuardAt S1 m (A m)) (Set.range sph.sphere.core))
    {U_shell : Set M} (hU : IsOpen U_shell)
    (hSph : Set.range sph.sphere.core ⊆ U_shell)
    (hRetShell : S1.B.swarmRetainedBase S1.ρ k ⊆ U_shell)
    (γ : C(unitInterval,Euc 2)) {u : Euc 2} (hγ0 : γ 0 = u)
    (hγ1 : γ 1 = sph.x_hit.1)
    (hγ : ∀ t : unitInterval, ‖γ t‖ < 1 ∧
      (∀ j, (S1.δ k).1 j < ‖γ t - (S1.C k).u j‖) ∧ γ t ∉ A k)
    (hOutside : ∀ x : Euc 2, ‖x‖ < 1 → (∀ j, (S1.δ k).1 j < ‖x - (S1.C k).u j‖) →
      x ∉ A k → ∀ v : ClosedD2,
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (x,v.1)) ∉
          sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e ≤ ε₀ →
      ∃ D : C(ClosedD2,M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,(1+e) • z.1))) ∧
        Disjoint (Set.range D) (cdx24P2GuardedMeridianObs S1 A k ∪ (S1.T k).stage.toThickened.thickening) ∧
        Set.range D ⊆ U_shell := by
  let K_ext := cdx24P2GuardedMeridianObs S1 A k
  have hRet_cl (m : Qv.Q.S.κ) : IsClosed (S1.B.swarmRetainedBase S1.ρ m) := by
    have heq : cdx24P2RetainedGuardAt S1 m Set.univ = S1.B.swarmRetainedBase S1.ρ m := by
      simp [cdx24P2RetainedGuardAt,P1ASeparatedBaseFamilies_piece_v5.swarmRetainedBase]
    rw [← heq]
    exact (cdx24P2_retainedGuard_compact S1 m isClosed_univ).isClosed
  have hForCl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ k},S1.B.swarmRetainedBase S1.ρ m.1) :=
    ((S1.B.N_lf.comp_injective Subtype.val_injective).subset fun m =>
      (S1.B.base_sub m.1 (S1.ρ m.1)).trans interior_subset).isClosed_iUnion fun m => hRet_cl m.1
  have hKcl : IsClosed K_ext :=
    (((s24cBaseObs_isClosed Qv hLift hFull
      (sub24_narrowClosedShellUnion_isClosed Qv hFull.cornerChart_lf)).union
      (s24cLocalFillUnion_isClosed S1)).union (cdx24P2_retainedGuardUnion_closed S1 A hA)).union hForCl
  have hSphK : Disjoint (Set.range sph.sphere.core) K_ext := by
    rw [Set.disjoint_left]
    rintro y hy (((((hV|hCr')|hPar)|hLoc)|hG)|hFor)
    · exact Set.disjoint_left.mp sph.clear_stage4Obs hy hV
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hCr'
      exact Set.disjoint_left.mp (sph.clear_crescent m) hy hm
    · obtain ⟨m,z,hz,he⟩ := Set.mem_iUnion.mp hPar
      exact Set.disjoint_left.mp (sph.clear_parTorusShell m) hy ⟨z,hz.1,he⟩
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hLoc
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp (sph.clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk])) hy hj
    · exact Set.disjoint_left.mp hGuardSph hG hy
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hFor
      exact Set.disjoint_left.mp (sph.clear_foreignRetBase m.1 m.2.symm) hy hm
  refine sub24_stage1_base_meridian_cap_of_path Qv hLift S1 k sph (hA k)
    hKcl hU hSphK hSph ?_ ?_ hRetShell γ hγ0 hγ1 hγ
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨x,v⟩,⟨⟨hx,hxa⟩,hv⟩,rfl⟩,rfl⟩ hs
    exact Set.disjoint_left.mp hGuardSph
      (Set.mem_iUnion.mpr ⟨k,⟨_,⟨(⟨x,mem_closedBall_zero_iff.mpr hx.1⟩,⟨v,hv⟩),⟨hxa,hx.2⟩,rfl⟩,rfl⟩⟩) hs
  · intro x hx hret hnot v
    rintro (((hStatic|hLoc)|hGuard)|hFor)
    · exact cdx24P2_retainedFibre_clear_narrowStatic oc S1 hClear hCar hCr k hx
        (fun j => (hret j).le) v (hOutside x hx hret hnot v) hStatic
    · exact cdx24P2_retainedFibre_clear_localFill S1 hCL k hx hret v hLoc
    · exact cdx24P2_retainedGuard_fibre_avoid S1 A k
        (⟨x,mem_closedBall_zero_iff.mpr hx.le⟩,v) (fun j => (hret j).le) hnot hGuard
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hFor
      exact Set.disjoint_left.mp (S1.B.N_separated m.2)
        (interior_subset (S1.B.base_sub m.1 (S1.ρ m.1) hm))
        (interior_subset (S1.B.base_sub k (S1.ρ k)
          ⟨_,⟨(⟨x,mem_closedBall_zero_iff.mpr hx.le⟩,v),fun j => (hret j).le,rfl⟩,rfl⟩))

end
#print axioms cdx24P2_retainedFibre_clear_narrowStatic
#print axioms cdx24P2_retainedFibre_clear_localFill
#print axioms cdx24P2_guarded_meridian_cap_of_selected_path
end Poincare4DModern.Core
