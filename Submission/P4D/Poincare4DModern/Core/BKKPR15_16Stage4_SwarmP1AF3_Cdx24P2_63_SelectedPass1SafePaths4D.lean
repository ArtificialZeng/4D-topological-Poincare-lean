import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_62_LocalRadialPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_57_ActualPartitionedSafePaths4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
theorem cdx24P2_pass1_rawFamily_localRadial
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j → Cdx24P2LocalRadialClass S1 outCaps.toF3S2.clean.carrierUnion l j)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    ∃ f₁ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁ i '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    exact cdx24P2_pass1_clear_localRadial Qv hLift hFull S1 hCL hClass
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
      (B.hf_raw_cont i) (B.hf_raw_bdry i)
      (sub24_stepB_bdry_subset_carrierUnion B i)
      (B.hf_raw_disj_bodyNeckSlab i)
      (B.hf_raw_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

end
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Simultaneous native selection of the local radial classifier and
partitioned convex-guard safe paths on exactly the same Stage-1 handoff. -/
theorem cdx24P2_exists_selected_radialPass1_safePaths
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (a_req ρ_req : Qv.Q.S.κ → ℝ)
    (ha_req : ∀ k, a_req k < 1/2) (hρ_req : ∀ k, 0 < ρ_req k)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z)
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
        (∀ k j, ¬ S1.isParTorus k j → Cdx24P2LocalRadialClass S1 oc.toF3S2.clean.carrierUnion k j) ∧
        ∃ roundSphere : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅,
          ∀ m, (roundSphere m).sphere = (sph m).sphere ∧ (roundSphere m).x_hit = (sph m).x_hit := by
  classical
  obtain ⟨O,hO,hCtr,hClass⟩ := cdx24P2_exists_radialClassifier_rooms hEx
    oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed
    (fun k => (hZw k).mono_right hCar)
  have hRoom (k : Qv.Q.S.κ) := cdx24P2_exists_localPuncture_open_room k
    (fun j => O ⟨k,j⟩) (fun j => hO ⟨k,j⟩) (fun j => hCtr ⟨k,j⟩)
  choose a ρ δ ha hρ hδ hAv using hRoom
  obtain ⟨D,d,U,hd,hUeq,hU,hUsmall,hUhit,hDU,hContact,S1,hClear,hProj,hFibre,
    hBall,hFor,hδcap,haS,hρS,hPartition,hPaths,roundSphere,hSphere⟩ :=
    cdx24P2_exists_selected_partitioned_safePaths hEx oc sph
      (fun k j => min (δ k j) (δ_local_cap k j))
      (fun k j => lt_min (hδ k j).1 (hδ_local k j))
      (fun k => max (a k) (a_req k)) (fun k => min (ρ k) (ρ_req k))
      (fun k => max_lt (ha k) (ha_req k)) (fun k => lt_min (hρ k) (hρ_req k))
      ε hε Z hZ hZw hZc
  have hRooms (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      s24cPunctureClosedBall S1 k j ⊆ O ⟨k,j⟩ := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact hAv k (S1.B.a k) (S1.ρ k).1
      ((le_max_left _ _).trans (haS k)) (S1.B.a_room k).2
      (S1.ρ k).2.1 ((hρS k).trans (min_le_left _ _)) j p
      (hp.trans ((hδcap k j).trans (min_le_left _ _)))
  exact ⟨D,d,U,hd,hUeq,hU,hUsmall,hUhit,hDU,hContact,S1,hClear,hProj,hFibre,
    hBall,hFor,fun k j => (hδcap k j).trans (min_le_right _ _),
    fun k => (le_max_right _ _).trans (haS k),
    fun k => (hρS k).trans (min_le_right _ _),hPartition,hPaths,
    hClass S1 (fun k j _ => hRooms k j),roundSphere,hSphere⟩

end
#print axioms cdx24P2_pass1_rawFamily_localRadial
#print axioms cdx24P2_exists_selected_radialPass1_safePaths
end Poincare4DModern.Core
