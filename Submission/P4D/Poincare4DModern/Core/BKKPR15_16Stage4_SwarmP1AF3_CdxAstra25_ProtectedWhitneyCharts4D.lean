import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_71A_ActualWhitneyKinkRepack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The protected body charts survive an annular Whitney replacement on their
original domains. The new band may extend past the protected radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The three geometric fields of the protected Stage-3 data. -/
structure CdxAstra25ProtectedWhitneyCharts (Qv : P1APreparedStage3Output_v5 η P) : Prop where
  body_disc_core : ∀ l : Qv.Q.S.κ,
    ∃ D_body : EmbeddedDisc2D,
      D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
        x.1 ∈ D_body.disc) ∧
      (∀ x : ClosedD2, x.1 ∈ D_body.disc →
        (Qv.Q.S.whitney l).core x ∈
          (Qv.Q.cornerChart l).chart.scaledEmbed ''
            (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ x y : ClosedD2, x.1 ∈ D_body.disc → y.1 ∈ D_body.disc →
        (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y → x = y)
  body_own_core_inj : ∀ (l : Qv.Q.S.κ) (x y : ClosedD2),
    (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
    (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y →
    x = y
  body_quarter_chart : ∀ l : Qv.Q.S.κ,
    ∃ D_q : EmbeddedDisc2D,
      D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (0 : Euc 2) ∉ D_q.openImg ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
        x.1 ∈ D_q.openImg ∧ ‖D_q.φ_inv x.1‖ ^ 2 ≤ 25 / 128) ∧
      (∀ u : Euc 2, u ∈ Metric.ball (0 : Euc 2) 2 →
        discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
          (Qv.Q.cornerChart l).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]))

private theorem core_agrees_on_carrier (R : CdxUltra25WhitneyReplacement Qv)
    (k l : Qv.Q.S.κ) (u : ClosedD2) (hu : (R.W k).core u ∈ Qv.swarmClosedTorusCarrier l) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  by_contra hn
  rcases hu with h | h
  · exact (R.changed_clear k u hn).1 l (Or.inl (Or.inl h))
  · exact (R.changed_clear k u hn).2.1 l h

private theorem core_agrees_on_inner (R : CdxUltra25WhitneyReplacement Qv)
    (old : Sub24ProtStage3Extra η P Qv hLift) (k : Qv.Q.S.κ) (u : ClosedD2)
    (hu : u.1 ∈ Metric.ball (0 : Euc2) (7/16)) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  have hb : ‖u.1‖ < Qv.Q.bandStart k := by
    rw [old.bandStart_eq]; exact mem_ball_zero_iff.mp hu
  have he := (R.inner_germ k u hb).self_of_nhds
  rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core] at he
  exact he.symm

/-- The old and new cores have exactly the same parameter trace on each
own closed torus carrier. -/
theorem cdxAstra25_replacement_own_carrier_trace (R : CdxUltra25WhitneyReplacement Qv)
    (old : Sub24ProtStage3Extra η P Qv hLift) (k : Qv.Q.S.κ) (u : ClosedD2) :
    (R.prepared.Q.S.whitney k).core u ∈ R.prepared.swarmClosedTorusCarrier k ↔
    (Qv.Q.S.whitney k).core u ∈ Qv.swarmClosedTorusCarrier k := by
  change (R.W k).core u ∈ Qv.swarmClosedTorusCarrier k ↔ _
  constructor
  · intro h; rwa [← core_agrees_on_carrier R k k u h]
  · intro h
    obtain ⟨D,hD,hmem,_,_⟩ := old.body_disc_core k
    rwa [core_agrees_on_inner R old k u (hD (hmem u h))]

/-- Transfer the protected body disk, own-carrier injectivity and literal
Clifford quarter chart on the same domains at radius seven sixteenths. -/
theorem cdxAstra25_replacement_protected_whitney_charts (R : CdxUltra25WhitneyReplacement Qv)
    (old : Sub24ProtStage3Extra η P Qv hLift) :
    CdxAstra25ProtectedWhitneyCharts R.prepared := by
  constructor
  · intro k
    obtain ⟨D,hD,hmem,hquarter,hinj⟩ := old.body_disc_core k
    refine ⟨D,hD,fun x hx => hmem x ((cdxAstra25_replacement_own_carrier_trace R old k x).mp hx),?_,?_⟩
    · intro x hx; change (R.W k).core x ∈ _
      rw [core_agrees_on_inner R old k x (hD hx)]
      exact hquarter x hx
    · intro x y hx hy he; change (R.W k).core x = (R.W k).core y at he
      rw [core_agrees_on_inner R old k x (hD hx),core_agrees_on_inner R old k y (hD hy)] at he
      exact hinj x y hx hy he
  · intro k x y hx he
    change (R.W k).core x ∈ Qv.swarmClosedTorusCarrier k at hx
    change (R.W k).core x = (R.W k).core y at he
    have h₁ := core_agrees_on_carrier R k k x hx
    have h₂ := core_agrees_on_carrier R k k y (he ▸ hx)
    exact old.body_own_core_inj k x y (h₁ ▸ hx) (h₁.symm.trans (he.trans h₂))
  · intro k
    obtain ⟨D,hD,hzero,hmem,hparam⟩ := old.body_quarter_chart k
    refine ⟨D,hD,hzero,fun x hx => hmem x ((cdxAstra25_replacement_own_carrier_trace R old k x).mp hx),?_⟩
    intro v hv
    have hi := hD (D.maps_to ▸ (show D.φ v ∈ D.φ '' ball (0:Euc2) 2 from ⟨v,hv,rfl⟩))
    let x : ClosedD2 := ⟨D.φ v,mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hi).le.trans (by norm_num))⟩
    exact (discCoreMap4D_eq_core (R.W k) x).trans
      ((core_agrees_on_inner R old k x hi).trans (((discCoreMap4D_eq_core (Qv.Q.S.whitney k) x).symm).trans (hparam v hv)))

/-- On the Euclidean two-disc input, choose protected upstream data and
replace the unique Whitney disk with a disk carrying an actual self-hit.
Its prepared output retains the three protected geometric fields. -/
theorem cdxAstra25_concrete_protected_whitney_hit (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (R : CdxUltra25WhitneyReplacement Qv) (k : Qv.Q.S.κ) (u v : ClosedD2),
      Sub24ProtStage3Extra η P Qv hLift ∧ Subsingleton Qv.Q.S.κ ∧
      SwarmP1AStage3ExtraFull η P R.prepared (R.lift hLift) ∧
      CdxAstra25ProtectedWhitneyCharts R.prepared ∧
      u ≠ v ∧ (R.prepared.Q.S.whitney k).core u = (R.prepared.Q.S.whitney k).core v ∧
      (R.prepared.Q.S.whitney k).core u ∉ ⋃ l, R.prepared.swarmClosedTorusCarrier l := by
  intro P
  let A := a4WitnessCassonData (p1aPieceInputRadius η) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨Qv,hF,_,hLift,hprot⟩ := sub24Prot_exists_v5_and_extraBodyDisc η P A
  change Sub24ProtStage3Extra η P Qv hLift at hprot
  obtain ⟨⟨k⟩,hu,_⟩ := cdxAstra25_two_disc_unique_Whitney_base Qv hF
  obtain ⟨R,u,v,hne,hHit⟩ := cdxUltra25_exists_actual_whitney_kink_replacement Qv hprot.toFull k
  have hc := cdxAstra25_replacement_protected_whitney_charts R hprot
  refine ⟨Qv,hLift,R,k,u,v,hprot,hu,R.full hprot.toFull,hc,hne,hHit,?_⟩
  intro h
  obtain ⟨l,hl⟩ := mem_iUnion.mp h
  obtain rfl := hu.allEq l k
  exact hne (hc.body_own_core_inj _ u v hl hHit)

#print axioms cdxAstra25_replacement_own_carrier_trace
#print axioms cdxAstra25_replacement_protected_whitney_charts
#print axioms cdxAstra25_concrete_protected_whitney_hit
end Poincare4DModern.Core
