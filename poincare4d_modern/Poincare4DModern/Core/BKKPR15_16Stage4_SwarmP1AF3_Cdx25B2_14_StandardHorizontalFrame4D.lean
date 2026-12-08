import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_10_HorizontalArrivalCap4D

/-! Orient the horizontal frame using the same two normal coordinates
as the retained-base annulus: transverse base coordinate `w₀`,
radial normal coordinate `w₁`. All core functions and carrier sets
stay identical under the boundary rotation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

omit [SecondCountableTopology M] in
lemma cdx25B2_rotated_cap_coreMap
    {Kobs : Set M} {b : FramedDiskBoundary M Kobs} (D : SmoothCap4D b) :
    discCoreMap4D D.rotNegPiDivTwo.disc = discCoreMap4D D.disc := by
  funext u
  change D.disc.extMap (collarRotMap (-(Real.pi/2)) (euc2ProdToEuc4 (u,0))) =
    D.disc.extMap (euc2ProdToEuc4 (u,0))
  unfold collarRotMap
  have hz : (WithLp.toLp 2 ![(0:ℝ),0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  simp [euc4ToEuc2Prod_euc2ProdToEuc4,rotAngle2D,hz]

lemma cdx25B2_rotated_att_coords (q : attachingRegion) :
    (rotNegPiDivTwoAttachingCoord q).1.1.1 = q.1.1.1 ∧
      (rotNegPiDivTwoAttachingCoord q).1.2.1 0 = q.1.2.1 1 ∧
      (rotNegPiDivTwoAttachingCoord q).1.2.1 1 = -q.1.2.1 0 := by
  refine ⟨rfl,?_,?_⟩
  · change (rotAngle2D (-(Real.pi/2)) q.1.2.1) 0 = _
    simp [rotAngle2D,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  · change (rotAngle2D (-(Real.pi/2)) q.1.2.1) 1 = _
    simp [rotAngle2D,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]

set_option maxHeartbeats 1000000 in
theorem cdx25B2_horizontal_arrival_cap_standard_frame
    {Z_body : Set M} (hBody : IsClosed Z_body) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (δ a R : ℝ) (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (D : SmoothCap4D b) (C_ball : Set M),
      0 < δ ∧ δ ≤ Sph.ρ_punc ∧ 0 < a ∧ 1 < R-δ ∧ R+δ < 1+Sph.ε_punc ∧
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (WithLp.toLp 2 ![Sph.x_hit.1 0-a,Sph.x_hit.1 1+δ*q.1.2.1 0],
          (R+δ*q.1.2.1 1) • q.1.1.1))) ∧
      D.disc.doublePoints.Finite ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) C_ball ∧
      (C_ball ∩ Set.range (sep.M_B1 k).disc.framing).Nonempty ∧
      Set.range D.disc.framing ⊆ C_ball ∪ Set.range (sep.M_B1 k).disc.framing ∧
      Disjoint (Set.range D.disc.framing) Z_body ∧
      (∀ l : Qv.Q.S.κ, Disjoint (Set.range D.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1/2 ∧ ‖(v : Euc 2)‖ < 1/2) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          D.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  intro Fstr
  obtain ⟨δ,a,R,b,D,C_ball,hδ,hδρ,ha,hRlo,hRhi,hb,hFin,hSmall,hMeet,hRange,hBodyD,hStage,hNeck,hHit,hTrans,hPair⟩ :=
    cdx25B2_horizontal_arrival_cap hBody Sph
  let D' := D.rotNegPiDivTwo.rotNegPiDivTwo.rotNegPiDivTwo
  let b' := b.rotNegPiDivTwo.rotNegPiDivTwo.rotNegPiDivTwo
  have hMap : discCoreMap4D D'.disc = discCoreMap4D D.disc := by
    dsimp only [D']
    rw [cdx25B2_rotated_cap_coreMap,cdx25B2_rotated_cap_coreMap,cdx25B2_rotated_cap_coreMap]
  have hCore : D'.disc.core = D.disc.core := by
    ext u
    rw [← discCoreMap4D_eq_core D'.disc u,← discCoreMap4D_eq_core D.disc u,hMap]
  have hFr : Set.range D'.disc.framing = Set.range D.disc.framing := by
    dsimp only [D']
    rw [SmoothCap4D.rotNegPiDivTwo_range_eq,SmoothCap4D.rotNegPiDivTwo_range_eq,
      SmoothCap4D.rotNegPiDivTwo_range_eq]
  have hFin' : D'.disc.doublePoints.Finite := by
    unfold CInfFramedDisc.doublePoints
    rw [hCore]
    exact hFin
  refine ⟨δ,a,R,b',D',C_ball,hδ,hδρ,ha,hRlo,hRhi,?_,hFin',hSmall,hMeet,
    by rw [hFr]; exact hRange,by rw [hFr]; exact hBodyD,
    fun l => by rw [hFr]; exact hStage l,
    fun m => by rw [hCore]; exact hNeck m,
    by rw [hCore]; exact hHit,by rw [hCore,hMap]; exact hTrans,
    by rw [hCore,hMap]; exact hPair⟩
  intro q
  let rot := rotNegPiDivTwoAttachingCoord
  change b.map (rot (rot (rot q))) = _
  rw [hb]
  obtain ⟨h₁,h₂,h₃⟩ := cdx25B2_rotated_att_coords q
  obtain ⟨h₄,h₅,h₆⟩ := cdx25B2_rotated_att_coords (rot q)
  obtain ⟨h₇,h₈,h₉⟩ := cdx25B2_rotated_att_coords (rot (rot q))
  change (rot q).1.1.1 = q.1.1.1 at h₁
  change (rot q).1.2.1 0 = q.1.2.1 1 at h₂
  change (rot q).1.2.1 1 = -q.1.2.1 0 at h₃
  change (rot (rot q)).1.1.1 = (rot q).1.1.1 at h₄
  change (rot (rot q)).1.2.1 0 = (rot q).1.2.1 1 at h₅
  change (rot (rot q)).1.2.1 1 = -(rot q).1.2.1 0 at h₆
  change (rot (rot (rot q))).1.1.1 = (rot (rot q)).1.1.1 at h₇
  change (rot (rot (rot q))).1.2.1 0 = (rot (rot q)).1.2.1 1 at h₈
  change (rot (rot (rot q))).1.2.1 1 = -(rot (rot q)).1.2.1 0 at h₉
  rw [h₇,h₄,h₁,h₈,h₆,h₂,h₉,h₅,h₃,neg_neg,mul_neg,sub_neg_eq_add]

#print axioms cdx25B2_rotated_cap_coreMap
#print axioms cdx25B2_rotated_att_coords
#print axioms cdx25B2_horizontal_arrival_cap_standard_frame
end Poincare4DModern.Core
