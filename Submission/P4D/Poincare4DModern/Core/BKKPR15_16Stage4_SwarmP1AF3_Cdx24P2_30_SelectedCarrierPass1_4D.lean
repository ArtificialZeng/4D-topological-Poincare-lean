import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_29_ProjectedNarrowPillarBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical


section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

theorem cdx24P2_carrierUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hLF : LocallyFinite fun l : Qv.Q.S.κ => (Qv.Q.cornerChart l).chart.imgBall) :
    IsClosed (⋃ l, Qv.swarmClosedTorusCarrier l) := by
  refine (hLF.subset fun m => ?_).isClosed_iUnion
    (fun m => (Qv.swarm_closed_torus_carrier_compact m).isClosed)
  rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
  rintro _ ⟨z, hz, rfl⟩
  exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall
    (Qv.Q.cornerChart m).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩

/-- The same selected thinning argument preserves the full carrier outside
the embedded body-disc parameter neighborhood, not merely the narrow shell. -/
theorem cdx24P2_carrier_thinning_outside_bodyDisc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : Sub24ProtStage3Extra η P Qv hLift) (k : Qv.Q.S.κ) :
    ∃ D : EmbeddedDisc2D,
      D.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney k).core x ∈ Qv.swarmClosedTorusCarrier k → x.1 ∈ D.disc) ∧
      (∀ x : ClosedD2, x.1 ∈ D.disc →
        (Qv.Q.S.whitney k).core x ∈ (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ x y : ClosedD2, x.1 ∈ D.disc → y.1 ∈ D.disc →
        (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney k).core y → x = y) ∧
      ∀ U : Set (Euc 2), IsOpen U → D.disc ⊆ U →
        ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
          ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
            ∀ p : StandardHandle,
              (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈
                (⋃ l, Qv.swarmClosedTorusCarrier l) → (p.1 : Euc 2) ∈ U := by
  obtain ⟨D,hD,hcover,hModel,hInj⟩ := hFull.body_disc_core k
  refine ⟨D,hD,hcover,hModel,hInj,fun U hU hDU => ?_⟩
  let A : Set ClosedD2 := Subtype.val ⁻¹' Uᶜ
  have hA : IsClosed A := hU.isClosed_compl.preimage continuous_subtype_val
  have hW : Disjoint ((Qv.Q.S.whitney k).core '' A) ((⋃ l, Qv.swarmClosedTorusCarrier l)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hy
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hy
    by_cases hlk : l = k
    · subst l
      exact hu (hDU (hcover u hl))
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l k hlk)
        hl ⟨u,rfl⟩
  have hC : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      ((⋃ l, Qv.swarmClosedTorusCarrier l)) := by
    exact disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm
  obtain ⟨a_min,ρ_cap,ha,hρ,havoid⟩ := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k hA
    (cdx24P2_carrierUnion_isClosed Qv hLift hFull.toFull.cornerChart_lf) hW hC
  refine ⟨a_min,ρ_cap,ha,hρ,fun a ρ ha0 ha1 hρ0 hρcap hρ1 p hp => ?_⟩
  by_contra hnot
  exact Set.disjoint_left.mp (havoid a ρ ha0 ha1 hρ0 hρcap hρ1)
    ⟨_,⟨p,hnot,rfl⟩,rfl⟩ hp


end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The full Clifford-carrier contact projection of the entire thinned Whitney chart,
including closed local-fill balls and retained bases, is restricted to the
prespecified body-disc neighborhood. -/
def Cdx24P2CarrierProjection
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (U : Qv.Q.S.κ → Set (Euc 2)) : Prop :=
  ∀ k (p : StandardHandle),
    (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ (⋃ l, Qv.swarmClosedTorusCarrier l) →
      (p.1 : Euc 2) ∈ U k

/-- Native selected ClosedLoc handoff, with all of its original clearance
conditions, plus full-carrier projection control. The body-disc neighborhoods
are chosen before the handoff. No universal assertion about arbitrary S1 is made. -/
theorem cdx24P2_exists_selected_carrierProjection
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ D : Qv.Q.S.κ → EmbeddedDisc2D,
      (∀ k, (D k).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ Qv.swarmClosedTorusCarrier k → x.1 ∈ (D k).disc) ∧
      (∀ k (x : ClosedD2), x.1 ∈ (D k).disc →
        (Qv.Q.S.whitney k).core x ∈ (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ k (x y : ClosedD2), x.1 ∈ (D k).disc → y.1 ∈ (D k).disc →
        (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney k).core y → x = y) ∧
      ∀ U : Qv.Q.S.κ → Set (Euc 2),
        (∀ k, IsOpen (U k)) → (∀ k, (D k).disc ⊆ U k) →
        ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i) →
        ∀ Z_extra : Set M, IsClosed Z_extra →
          (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) →
          (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) →
          ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
            V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧ Cdx24P2CarrierProjection S1 U := by
  classical
  have hD (k : Qv.Q.S.κ) := cdx24P2_carrier_thinning_outside_bodyDisc Qv hLift hEx k
  choose D hDsmall hDcover hDmodel hDinj hDavoid using hD
  refine ⟨D,hDsmall,hDcover,hDmodel,hDinj,?_⟩
  intro U hU hDU ε hε Z hZ hZw hZc
  have hBounds (k : Qv.Q.S.κ) := hDavoid k (U k) (hU k) (hDU k)
  choose a_req ρ_req ha hρ hAv using hBounds
  obtain ⟨S1,hClear,haS,hρS⟩ :=
    cdx24P2_stage1_closedLoc_withBounds η_fill Qv hLift ε hε a_req ρ_req ha hρ Z hZ hZw hZc
  refine ⟨S1,hClear,?_⟩
  intro k p hp
  have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  exact hAv k (S1.B.a k) (S1.ρ k).1 (haS k) (S1.B.a_room k).2 (S1.ρ k).2.1
    (hρS k) hρ1 p hp


theorem cdx24P2_carrierProjection_imp_narrow
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {U : Qv.Q.S.κ → Set (Euc 2)} (h : Cdx24P2CarrierProjection S1 U) :
    Cdx24P2NarrowProjection S1 U :=
  fun k p hp => h k p (cdx24P2_narrowShell_sub_carrierUnion Qv hLift hp)

/-- Exterior branch of the body-preserving Pass-1 classifier: an entire
puncture parameter ball outside U avoids the full carrier and all the
other frozen body/neck/slab pieces. -/
theorem cdx24P2_localBall_bodyClear_of_carrierProjection
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {U : Qv.Q.S.κ → Set (Euc 2)} (hProj : Cdx24P2CarrierProjection S1 U)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hn : ¬ S1.isParTorus k j)
    (hBall : Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) (U k)) :
    Disjoint (s24cPunctureClosedBall S1 k j) (extra05_bodyAndNeckSlabObs Qv) := by
  have hb := sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCr S1 hClear k j hn
  rw [Set.disjoint_left]
  rintro y hy (((hW | hCol) | hCar) | hNS)
  · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW)))))
  · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol)))))
  · obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hy
    exact Set.disjoint_left.mp hBall (mem_closedBall.mpr (by simpa [dist_eq_norm] using hp))
      (hProj k p hCar)
  · exact Set.disjoint_left.mp hb hy (Or.inl (Or.inl (Or.inr hNS)))

/-- The existing body-preserving Pass 1 now runs from a simple lifted
parameter classification (exterior parameter ball or interior no-op).
No arbitrary boundary-box data is needed under this classification. -/
theorem cdx24P2_pass1_rawFamily_of_carrierProjection
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {U : Qv.Q.S.κ → Set (Euc 2)} (hProj : Cdx24P2CarrierProjection S1 U)
    (hClass : ∀ k (j : Fin (S1.C k).g), ¬ S1.isParTorus k j →
      Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) (U k) ∨
        s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k)
    {Z_slab : Set M} (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0) :
    ∃ f₁ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁ i '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) := by
  apply sub24_pass1_rawFamily_preserve_bodyNeckSlab Qv hLift hFull oc S1 hClear.2 _ C0 B
  intro k j hn
  rcases hClass k j hn with h | h
  · exact Or.inl (cdx24P2_localBall_bodyClear_of_carrierProjection S1 hCr hClear.1.1 hProj k j hn h)
  · exact Or.inr (Or.inl h)

end
#print axioms cdx24P2_carrierUnion_isClosed
#print axioms cdx24P2_carrier_thinning_outside_bodyDisc
#print axioms cdx24P2_exists_selected_carrierProjection
#print axioms cdx24P2_carrierProjection_imp_narrow
#print axioms cdx24P2_localBall_bodyClear_of_carrierProjection
#print axioms cdx24P2_pass1_rawFamily_of_carrierProjection
end Poincare4DModern.Core
