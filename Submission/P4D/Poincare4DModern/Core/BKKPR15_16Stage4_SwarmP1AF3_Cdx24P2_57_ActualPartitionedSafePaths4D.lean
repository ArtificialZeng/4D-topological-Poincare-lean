import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_49_ProtectedSphereGuardSelection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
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
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Actual selected Stage-1 handoff using the full tangential radius
control and a convex closed guard selected before the handoff. All
retained parameters outside the enlarged guard and all punctures
can reach the fixed contraction hit by a path whose entire normal
fibres avoid the narrow shell. -/
theorem cdx24P2_exists_selected_partitioned_safePaths
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (a_req ρ_req : Qv.Q.S.κ → ℝ)
    (ha_req : ∀ k, a_req k < 1/2) (hρ_req : ∀ k, 0 < ρ_req k)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ)
      (U : Qv.Q.S.κ → Set (Euc 2)),
      (∀ k, 0 < d k) ∧
      (∀ k, U k = (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard) ∧
      (∀ k, IsOpen (U k)) ∧
      (∀ k, U k ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k, (sph k).x_hit.1 ∉ U k) ∧
      (∀ k, (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard) ∧
      ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
        Cdx24P2NarrowProjection S1 U ∧
        Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
        (∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core)) ∧
        (∀ k m, m ≠ k →
          Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
            (Set.range (sph m).sphere.core)) ∧
        (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
        (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
        (∀ k j, Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) ⊆
            (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ∨
          Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j))
            ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard)) ∧
        (∀ k (u : Euc 2), ‖u‖ < 1 →
          (∀ j, (S1.δ k).1 j < ‖u - (S1.C k).u j‖) →
          u ∉ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard →
          ∃ γ : C(unitInterval,Euc 2), γ 0 = u ∧ γ 1 = (sph k).x_hit.1 ∧
            ∀ t : unitInterval, ‖γ t‖ < 1 ∧
              (∀ j, (S1.δ k).1 j < ‖γ t - (S1.C k).u j‖) ∧
              (∀ v : ClosedD2, (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (γ t,v.1)) ∉
                sub24NarrowClosedShellUnion Qv)) ∧
        ∃ roundSphere : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅,
          ∀ m, (roundSphere m).sphere = (sph m).sphere ∧ (roundSphere m).x_hit = (sph m).x_hit := by
  classical
  choose D hDsmall _hDzero hDcover hDmap using hEx.body_quarter_chart
  have hContact (k : Qv.Q.S.κ) (x : ClosedD2) :
      (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift k (D k)
      (fun x hx => (hDcover k x hx).1) (hDmap k) x
  have hHit0 (k : Qv.Q.S.κ) : (sph k).x_hit.1 ∉ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    fun h => (sph k).x_hit_not_mem_narrowShell ((hContact k (sph k).x_hit).2 h)
  have hPart (k : Qv.Q.S.κ) :=
    cdx24P2_exists_convex_guard_puncture_caps (D k) (hDsmall k)
      (sph k).x_hit.1 (hHit0 k) (SwarmV5.swarmS1Choice Qv k).u
  choose d δPar hd _hd32 hSc hScv hSb hU _hGc hDU hUG hGsmall hHit hδPar using hPart
  let U (k : Qv.Q.S.κ) : Set (Euc 2) :=
    (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard
  have hUsmall (k : Qv.Q.S.κ) : U k ⊆ Metric.ball (0 : Euc 2) (7/16) :=
    (hUG k).trans (hGsmall k)
  have hUhit (k : Qv.Q.S.κ) : (sph k).x_hit.1 ∉ U k := fun h => hHit k (hUG k h)
  let G : Set M := sub24NarrowClosedShellUnion Qv
  let S : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hGcl : IsClosed G := sub24_narrowClosedShellUnion_isClosed Qv hEx.toFull.cornerChart_lf
  have hScl : IsClosed S :=
    sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull oc sph
  have hGS : Disjoint G S := by
    rw [Set.disjoint_left]
    rintro y hy hs
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hs
    obtain ⟨k,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp ((sph m).clear_parTorusShell k)
      hm ⟨z,hz.1,rfl⟩
  have hGcol (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) G := by
    refine ((disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  have hGcore (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.S.whitney k).core '' (Subtype.val ⁻¹' (U k)ᶜ)) G := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hg
    exact hx (hDU k ((hContact k x).1 hg))
  have hP (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    ((hU k).isClosed_compl.preimage continuous_subtype_val) hGcl (hGcore k) (hGcol k)
  have hF (k : Qv.Q.S.κ) :=
    cdx24P2_exists_thinning_separating_fibre_contacts Qv k hGcl hScl hGS (hGcol k)
  have hB (k : Qv.Q.S.κ) := cdx24P2_preSphere_selected_base_bounds hEx.toFull sph k
  choose aP ρP haP hρP hAvoid using hP
  choose aF ρF haF hρF hFibre using hF
  choose aB ρB haB hρB hBase using hB
  obtain ⟨S1,hClear,ha',hρ',hδcap,hTorSph⟩ :=
    cdx24P2_stage1_closedLoc_protected_withBounds η_fill Qv hLift hEx.toFull oc sph
      (fun k j => min (δ_local_cap k j) (δPar k j))
      (fun k j => lt_min (hδ_local k j) (hδPar k j).1) ε hε
    (fun k => max (max (max (aP k) (aF k)) (aB k)) (a_req k))
    (fun k => min (min (min (ρP k) (ρF k)) (ρB k)) (ρ_req k))
    (fun k => max_lt (max_lt (max_lt (haP k) (haF k)) (haB k)) (ha_req k))
    (fun k => lt_min (lt_min (lt_min (hρP k) (hρF k)) (hρB k)) (hρ_req k)) Z hZ hZw hZc
  have ha k : max (max (aP k) (aF k)) (aB k) ≤ S1.B.a k := (le_max_left _ _).trans (ha' k)
  have hρ k : (S1.ρ k).1 ≤ min (min (ρP k) (ρF k)) (ρB k) := (hρ' k).trans (min_le_left _ _)
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 :=
    (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  have hBases (k : Qv.Q.S.κ) := hBase k (S1.B.a k) (S1.ρ k).1
    ((le_max_right _ _).trans (ha k)) (S1.B.a_room k).2 (S1.ρ k).2.1
    ((hρ k).trans (min_le_right _ _)) (hρ1 k)
  have hBall (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (m : Qv.Q.S.κ) :
      Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hm
    exact (hBases k).1 p ⟨j,hp.trans ((S1.δ k).2 j).2⟩ (Set.mem_iUnion.mpr ⟨m,hm⟩)
  have hFor (k m : Qv.Q.S.κ) (hmk : m ≠ k) :
      Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
        (Set.range (sph m).sphere.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩ hm
    exact (hBases k).2 p m hmk hm
  let roundSphere (m : Qv.Q.S.κ) :=
    (sph m).toRound1SphereOne S1 (fun k j => hTorSph k j m)
      (fun k hmk => (hFor k m hmk).symm.mono_right (by
        rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
        exact ⟨_,⟨p,Set.mem_univ _,rfl⟩,rfl⟩))
      (fun k j _ => (hBall k j m).symm)
  have hProj : Cdx24P2NarrowProjection S1 U := by
    intro k p hp
    by_contra hnot
    exact Set.disjoint_left.mp
      (hAvoid k (S1.B.a k) (S1.ρ k).1
        ((le_max_left _ _).trans ((le_max_left _ _).trans (ha k)))
        (S1.B.a_room k).2 (S1.ρ k).2.1
        ((hρ k).trans ((min_le_left _ _).trans (min_le_left _ _))) (hρ1 k))
      ⟨_,⟨p,hnot,rfl⟩,rfl⟩ hp
  have hClass (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) ⊆
          (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ∨
        Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j))
          ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard) := by
    have hδle : (S1.δ k).1 j ≤ δPar k j := (hδcap k j).trans (min_le_right _ _)
    rcases (hδPar k j).2 with hI | hE
    · exact Or.inl ((Metric.closedBall_subset_closedBall hδle).trans (hI.trans (hUG k)))
    · exact Or.inr (hE.mono_left (Metric.closedBall_subset_closedBall hδle))
  refine ⟨D,d,U,hd,fun _ => rfl,hU,hUsmall,hUhit,
    hDU,hContact,S1,hClear,hProj,?_,hBall,hFor,(fun k j => (hδcap k j).trans (min_le_left _ _)),
    (fun k => (le_max_right _ _).trans (ha' k)),(fun k => (hρ' k).trans (min_le_right _ _)),
    hClass,?_,roundSphere,fun m => ⟨rfl,rfl⟩⟩
  · intro k p q he hp
    exact hFibre k (S1.B.a k) (S1.ρ k).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ha k)))
      (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ k).trans ((min_le_left _ _).trans (min_le_right _ _))) (hρ1 k) p q he hp
  · intro k u hu huP huG
    obtain ⟨γ,hγ0,hγ1,hγ⟩ := cdx24P2_path_avoiding_partitioned_guard
      (D k) (hDsmall k) (hSc k) (hScv k) (hSb k)
      (S1.C k).u (S1.δ k).1 ((S1.C k).size_pos (S1.δ k))
      ((S1.C k).size_in (S1.δ k)) ((S1.C k).size_gap (S1.δ k)) (hClass k)
      hu (mem_ball_zero_iff.mp (sph k).x_hit_open) huP
      (fun j => ((S1.δ k).2 j).2.trans_lt ((sph k).x_hit_radMax j)) huG (hHit k)
    refine ⟨γ,hγ0,hγ1,fun t => ⟨(hγ t).1,(hγ t).2.1,?_⟩⟩
    intro v h
    let p : StandardHandle := (⟨γ t,mem_closedBall_zero_iff.mpr (hγ t).1.le⟩,v)
    exact (hγ t).2.2 (hUG k (hProj k p h))

end
#print axioms cdx24P2_exists_selected_partitioned_safePaths
end Poincare4DModern.Core
