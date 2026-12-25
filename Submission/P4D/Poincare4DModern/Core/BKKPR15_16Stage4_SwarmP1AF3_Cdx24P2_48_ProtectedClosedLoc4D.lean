import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_47_ProtectedExactDual4D

set_option maxSynthPendingDepth 3

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private cdx24P2_exists_eps_ext_of_extEq
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- All actual Stage-1 tori avoid the fixed preselected sphere family. -/
theorem cdx24P2_stage1_exactClear_protected_withBounds
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1 ∧
      V0Stage1ExtClear S1 ∧
      V0Stage1NeckSplit516 Z_extra S1 ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j m, Disjoint (Set.range (sph m).sphere.core)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  classical
  have hBT (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    (A := Set.univ) isClosed_univ hZ_cl (by simpa only [Set.image_univ] using hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  have hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra :=
    fun l x _ _ => Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩
  let Sph : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hSphcl : IsClosed Sph :=
    sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph
  have hSphG : Disjoint Sph (sub24NarrowClosedShellUnion Qv) := by
    rw [Set.disjoint_left]
    rintro y hy hg
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
    obtain ⟨l,u,hu,rfl⟩ := Set.mem_iUnion.mp hg
    exact Set.disjoint_left.mp ((sph m).clear_parTorusShell l) hm ⟨u,hu.1,rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps, hClosedLoc,hδcap,hTorSph⟩ :=
    SwarmV5.cdx24P2_exists_stage1_protected_exactDual_raw Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      (fun k => max (a_min k) (a_req k)) (fun k => max_lt (ha_lt k) (ha_req k))
      (fun k => min (ρ_min_cap k) (ρ_req k)) (fun k => lt_min (hρ_pos k) (hρ_req k))
      (fun k => (sph k).x_hit) (fun k => (sph k).x_hit_radMax)
      (fun k => (sph k).x_hit_not_mem_narrowShell) δ_local_cap hδ_local
      Sph hSphcl hSphG
      (fun k x hx hm => hx ((cdx24P2_preSphere_core_contact_iff sph k x).1 hm))
      hZ_cl hZ_clear
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  refine ⟨S1, ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩, ?_, ?_, hClosedLoc,
    fun k => (le_max_right _ _).trans (ha_ge k),
    fun k => (hρ_le k).trans (min_le_right _ _),hδcap,
    fun k j m => (hTorSph k j).mono_left (fun _ hm => Set.mem_iUnion.mpr ⟨m,hm⟩)⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
          (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
          (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
          (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
          (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
        rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
      obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
      dsimp only
      rw [hαe, hρe, hcapA, hcapB]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill =>
      rw [h] at hk
      exact hk.2.mono_right
        (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans subset_union_left)
    | parallelTorus =>
      rw [h] at hk
      exact hk.2.2.2.2.2.2.1.mono_right
        (subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k)
  · intro k j
    have hk := hkind k j
    have hsub_u : Z_exact ∪ Z_caps ⊆ Z_extra ∪ Z_exact ∪ Z_caps :=
      union_subset (subset_union_right.trans subset_union_left) subset_union_right
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk
      exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
      exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => rw [h] at hk; exact hk
    | parallelTorus =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hsub, hKn_disj⟩
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha_ge k)) (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ_le k).trans (min_le_left _ _)) hρ1).mono_left hbase_sub
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      exact cdx24P2_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj, hKn_split⟩

/-- Selected V3 ClosedLoc handoff with arbitrary prescribed thinning bounds. -/
theorem cdx24P2_stage1_closedLoc_protected_withBounds
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j m, Disjoint (Set.range (sph m).sphere.core)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨S1, hClearU, hExt, hSplitU, hClosedLoc,ha,hρ,hδcap,hTorSph⟩ :=
    cdx24P2_stage1_exactClear_protected_withBounds Qv hLift hFull oc sph δ_local_cap hδ_local ε hε a_req ρ_req ha_req hρ_req
      (hZ_cl.union ownProbe.hZ_closed)
      (fun k => Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k))
      (fun k => Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k))
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨hClearU.1, hClearU.2.1, hClearU.2.2.1, ?_,
      fun k => (hClearU.2.2.2.2.1 k).mono_right Set.subset_union_left, hClearU.2.2.2.2.2⟩
    intro k j
    have hkj := hClearU.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hkj.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hkj
      obtain ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩ := hkj
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 :=
    v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplitU
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe :=
    fun m => (hClearU.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨S1, ⟨⟨hClear, hExt, hSplit, ownProbe, hOwn⟩, hClosedLoc⟩, ha,hρ,hδcap,hTorSph⟩

end
#print axioms cdx24P2_stage1_exactClear_protected_withBounds
#print axioms cdx24P2_stage1_closedLoc_protected_withBounds
end Poincare4DModern.Core
