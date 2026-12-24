import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_77_CompactGuardPass01Family4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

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
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Unconditional construction (relative only to the prepared Stage-3
input) of the actual raw B-hit family, after fully realized Passes 0 and 1.
This theorem uses the native slab-fill pairing, the selected native
handoff, Stage 0 cleaning, and Step B construction in their true order. -/
theorem cdx24P2_exists_actual_selectedPass01
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift) :
    ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ),
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
        ∃ (boxSpec : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv oc.toF3S2.clean.carrierUnion k)
          (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ) (U : Qv.Q.S.κ → Set (Euc 2))
          (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅),
          Cdx24P2NarrowProjection S1 U ∧
          Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
          (∀ k, U k = (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard) ∧
          (∀ k (u : Euc 2), ‖u‖ < 1 →
            (∀ j, (S1.δ k).1 j < ‖u - (S1.C k).u j‖) →
            u ∉ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard →
            ∃ γ : C(unitInterval,Euc 2), γ 0 = u ∧ γ 1 = (sph k).x_hit.1 ∧
              ∀ t : unitInterval, ‖γ t‖ < 1 ∧
                (∀ j, (S1.δ k).1 j < ‖γ t - (S1.C k).u j‖) ∧
                (∀ v : ClosedD2, (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (γ t,v.1)) ∉
                  sub24NarrowClosedShellUnion Qv)) ∧
          (∀ k m, m ≠ k → Disjoint
            ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ)) (boxSpec m).B_out) ∧
          (∀ k u, u ∈ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard →
            ∀ v : Euc 2, ‖v‖ ≤ 2 →
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∈
              Qv.swarmClosedTorusCarrier k ∪ (boxSpec k).B_box ∧
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉
              ⋃ m, Set.range (sph m).sphere.core) ∧
          ∃ Z_slab : Set M, IsClosed Z_slab ∧ Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) ∧
            ∃ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
              (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
              (f : B.Idx → Euc 2 → M),
              (∀ i, ContinuousOn (f i) parabLens2D) ∧
              (∀ i p, p ∈ parabLensBdry2D → f i p = B.Φ_col i (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])) ∧
              (∀ i, Disjoint (f i '' parabLens2D)
                (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪ ⋃ m, (boxSpec m).B_box)) ∧
              (∀ i p, p ∈ parabLens2D →
                dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f i p)) <
                  (3/10:ℝ) * extra05_r1SlabClearRadius η_fill
                    (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) ∧
              (∀ i k, ∃ (U_pre : Set (Euc 2)) (e : ℝ), IsOpen U_pre ∧
                (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ⊆ U_pre ∧
                0 < e ∧ ∀ u ∈ U_pre, ∀ v : Euc 2, ‖v‖ ≤ 1+e →
                  (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ f i '' parabLens2D) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  obtain ⟨ε₀,hε₀,hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4 := fun ⟨k,c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k,Sum.inr j⟩
  have hεle : ∀ i, ε i ≤ ε₀ i := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun _ => min_le_right _ _
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ : IsClosed Z := (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
    (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCar : oc.toF3S2.clean.carrierUnion ⊆ Z := Set.subset_union_left.trans Set.subset_union_left
  have hZw (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)
  have hZc (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)
  obtain ⟨boxSpec,D,d,U,_hd,hUeq,_hU,_hUsmall,_hHit,_hDU,_hContact,hGc,S1,hClear,
    hProj,hFibre,_hBall,_hFor,_hδ,_ha,_hρ,_hPartition,hPaths,hClass,hForGuard,hGuardRoom,sph,hSphere⟩ :=
    cdx24P2_exists_selected_compactGuard_handoff hEx oc sph₀
      (fun _ _ => 1) (fun _ _ => zero_lt_one)
      (fun _ => 0) (fun _ => 1) (fun _ => by norm_num) (fun _ => zero_lt_one)
      ε (fun i => (hε i).1) Z hZ hCar hZw hZc
  have hClearCar := extra05E_stage1Clear_mono_Z hCar hClear.1.1
  let F := extra05E_combinedCapFamily hε S1
    (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hεle (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair,Z_slab,hZsl_cl,hZsl_disj,hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε hεA S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  obtain ⟨f,hf_cont,hf_bdry,hf_disj,hf_shell⟩ :=
    cdx24P2_pass01_rawFamily_preserve_compactGuards Qv hLift hFull oc S1 hClear.2 boxSpec hClass C0 B
  have heq : (⋃ m, Set.range (sph m).sphere.core) = ⋃ m, Set.range (sph₀ m).sphere.core := by
    congr 1; funext m; rw [(hSphere m).1]
  have hFibre' : Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) := by
    simpa only [heq] using hFibre
  refine ⟨ε,hε,hεA,S1,hClear,boxSpec,D,d,U,sph,hProj,hFibre',hUeq,
    (fun k u hu hp hg => by rw [(hSphere k).2]; exact hPaths k u hu hp hg),
    hForGuard,(fun k u hu v hv => by rw [heq]; exact hGuardRoom k u hu v hv),
    Z_slab,hZsl_cl,hZsl_disj,C0,B,f,hf_cont,hf_bdry,hf_disj,hf_shell,?_⟩
  intro i k
  exact cdx24P2_postPass01_guard_contact_margin S1 k boxSpec _ (hGc k)
    (fun u hu v hv => (hGuardRoom k u hu v (hv.trans (by norm_num))).1)
    (hf_cont i) (hf_disj i)


end
#print axioms cdx24P2_exists_actual_selectedPass01
end Poincare4DModern.Core
