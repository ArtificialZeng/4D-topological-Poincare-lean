import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PipingEmbeddedCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D

/-! For an embedded, disjoint contraction family the two earlier sphere
pairing obligations have empty domains. This gives the protected chart
on the very same repaired Whitney disk used for embedded piping. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private sub24Prot_W'_carrier_norm_lt_716 sub24Prot_exists_fixedQuarterChart from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))}
  {fb : SwarmV5FinalBase η P A} {pre : SwarmV5FinalM1Pre fb}

theorem cdxAstra25_protected_prepared_piped_caps (nextM : SwarmV5FinalM2_A1 fb pre)
    (own : ∀ k b, Disjoint ((swarmW09CUDisc fb k b).framing '' {p : StandardHandle | ‖p.1.1‖ ≤ 1/2})
      (fb.B.S3.pkg.lift k).model.toThickened.thickening)
    (uu : Injective (fun i : fb.B.S3.S.κ × Bool × ClosedD2 => swarmV5FinalUCore fb i.1 i.2.1 i.2.2))
    (su : ∀ l k b u v, (nextM.sym l).sphere.core u ≠ swarmV5FinalUCore fb k b v)
    (ss : Injective (fun i : fb.B.S3.S.κ × SphereS2 => (nextM.sym i.1).sphere.core i.2)) :
    ∃ (Q : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Q),
      Sub24ProtStage3Extra η P Q hL ∧ (∀ i, (Q.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q.Q.S.G' i).core = (A.G i).core) ∧
      Injective (fun i : Q.Q.S.κ × Bool × ClosedD2 => (if i.2.1 then
        (Q.capSmooth i.1 (extra05_capBIdx Q i.1)).disc.core else
        (Q.capSmooth i.1 (extra05_capAIdx Q i.1)).disc.core) i.2.2) := by
  classical
  obtain ⟨caps,inject,clear⟩ := cdxAstra25_piping_preserves_embedded_caps nextM uu su ss
  let m2 : SwarmV5FinalM2 fb pre := { nextM with
    sym_pair_fill_U := by
      intro l k b
      refine ⟨id,fun _ => rfl,?_,?_,?_⟩ <;> intro p <;> exact (su l k b _ _ p.2).elim
    sym_pair_fill_sym := by
      intro k l
      refine ⟨id,fun _ => rfl,?_,?_,?_⟩ <;> intro p <;>
        exact (p.2.1 (ss (a₁ := (k,p.1.1)) (a₂ := (l,p.1.2)) p.2.2)).elim }
  let res := swarmV5_assemble_v5_canon m2.S3' caps
  have hFull := swarmP1AExtra_assemble_has_extraFull nextM.S3' caps (fun k b => clear k b (own k b))
  have hExProt : Sub24ProtStage3Extra η P res.1 res.2.2 := {
    toFull := hFull
    bandStart_eq := fun l => fb.bandStart_eq l
    body_disc_core := fun l => by
      obtain ⟨x_sym', hxsym_eq, _, _⟩ := m2.sym_hit_unique l
      obtain ⟨D_body, hDb_sub, hDb_cov, _, hDb_chart⟩ :=
        swarmV5Seal_exists_body_embeddedDisc_core fb pre m2.toM2Core l hxsym_eq
      refine ⟨D_body, hDb_sub, ?_, ?_, ?_⟩
      · intro x hxCar
        have hxlt : ‖(x : Euc 2)‖ < 7 / 16 :=
          sub24Prot_W'_carrier_norm_lt_716 fb pre m2 l x hxCar
        exact hDb_cov x hxlt hxCar
      · intro x hxD
        obtain ⟨hW_eq, z, hz4, hzEq⟩ := hDb_chart x hxD
        have hzQ : z ∈ DiffTop.ModelWhitneyQuarter := fb.Q.hQNF_own_sub l x z hz4 hzEq.symm
        exact ⟨z, ⟨hzQ, hz4⟩, hzEq.trans hW_eq.symm⟩
      · intro x y hxD hyD hEq
        obtain ⟨hWx, z, hz4, hzEq⟩ := hDb_chart x hxD
        obtain ⟨hWy, _, _, _⟩ := hDb_chart y hyD
        exact fb.hQNF_own_inj l x y z hz4 hzEq.symm (hWy.symm.trans (hEq.symm.trans (hWx.trans hzEq.symm)))
    body_own_core_inj := fun l x y hxCar hEq => by
      have hWx : (m2.W' l).core x = (fb.B.S3.S.whitney l).core x := m2.hW'_own_bodyPunc l x hxCar
      have hyCar : (m2.W' l).core y ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := hEq ▸ hxCar
      have hWy : (m2.W' l).core y = (fb.B.S3.S.whitney l).core y := m2.hW'_own_bodyPunc l y hyCar
      have hWx_car : (fb.B.S3.S.whitney l).core x ∈
          (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := hWx ▸ hxCar
      obtain ⟨z, hz4, hzEq⟩ : ∃ z ∈ Metric.closedBall (0 : Euc4) 4,
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed z = (fb.B.S3.S.whitney l).core x := by
        rcases hWx_car with hB | ⟨p, hpe⟩
        · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
          obtain ⟨z, hz, hze⟩ := hB
          exact ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (swarmModelStage_thickening_subset_ball2 hz)), hze⟩
        · rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
          exact ⟨swarmModelPuncture.framing p, swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩, hpe⟩
      exact fb.hQNF_own_inj l x y z hz4 hzEq.symm (hWy.symm.trans (hEq.symm.trans (hWx.trans hzEq.symm)))
    body_quarter_chart := fun l => sub24Prot_exists_fixedQuarterChart fb pre m2 l
  }
  refine ⟨res.1,res.2.2,hExProt,fb.B.hcoreF,?_,?_⟩
  · intro i
    change (fb.B.S3.S.G' i).core = _
    rw [fb.B.hG_eq]
  · rintro ⟨k,b,x⟩ ⟨l,c,y⟩ hit
    apply inject (a₁ := (k,b,x)) (a₂ := (l,c,y))
    cases b <;> cases c <;> exact hit

#print axioms cdxAstra25_protected_prepared_piped_caps
end Poincare4DModern.Core
