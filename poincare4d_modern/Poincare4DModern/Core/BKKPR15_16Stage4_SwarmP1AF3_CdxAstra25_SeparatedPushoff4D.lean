import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03A_FixedCompactHelpers

/-! A transverse intersection of a separated B meridian with a forbidden meridian
persists under small smooth normal graphs. The moving intersection stays in the
strict inner half. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Persistence in a prescribed open neighborhood of a transverse intersection,
for smooth normal graphs on both sheets. The compact complement of the requested
neighborhood in the local uniqueness box keeps the moving root in that neighborhood. -/
theorem cdxAstra25_normal_graph_hit_in_open
    (orient : SmoothOrientation4D M) {F G : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hG : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G)
    {a b : Euc 2}
    (he : F (euc2ProdToEuc4 (a,0)) = G (euc2ProdToEuc4 (b,0)))
    (ht : IsManifoldTransverseAt 4 (fun u => F (euc2ProdToEuc4 (u,0)))
      (fun v => G (euc2ProdToEuc4 (v,0))) a b)
    {W : Set (Euc 2 × Euc 2)} (hW : IsOpen W) (hab : (a,b) ∈ W) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧
      ∀ (φ ψ : Euc 2 → Euc 2), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
        (∀ u ∈ closedBall a (2*ρ), ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        (∀ v ∈ closedBall b (2*ρ), ‖ψ v‖ < ε ∧ ‖fderiv ℝ ψ v‖ < ε) →
        ∃ p ∈ W, F (euc2ProdToEuc4 (p.1, φ p.1)) = G (euc2ProdToEuc4 (p.2, ψ p.2)) := by
  obtain ⟨ρ, δ, hρ, hδ, hstab⟩ := local_manifold_transverse_stability_normal_pert
    orient orient.chartSign_locallyConstant hF hG he
    ((manifoldTransverseSign4D_ne_zero_iff_transverse orient he).mpr ht)
  let B := closedBall a ρ ×ˢ closedBall b ρ
  have huniq : ∀ p ∈ B, F (euc2ProdToEuc4 (p.1,0)) = G (euc2ProdToEuc4 (p.2,0)) →
      p = (a,b) := by
    obtain ⟨q, _, _, _, _, hh⟩ := hstab (fun _ => 0) (fun _ => 0)
      contDiff_const contDiff_const (fun _ _ => by simp [hδ]) (fun _ _ => by simp [hδ])
    intro p hp h
    exact (hh p hp.1 hp.2 h).trans
      (hh (a,b) (mem_closedBall_self hρ.le) (mem_closedBall_self hρ.le) he).symm
  obtain ⟨γ, hγ, hgap⟩ := swarmV5M2_compact_compl_disjoint_of_c0_small
    (hF.continuous.comp continuous_euc2ProdToEuc4) (hG.continuous.comp continuous_euc2ProdToEuc4)
    (((isCompact_closedBall a ρ).prod (isCompact_closedBall b ρ)).diff hW)
    (fun p hp e => hp.2 (huniq p hp.1 e ▸ hab))
  refine ⟨ρ,min δ γ,hρ,lt_min hδ hγ,?_⟩
  intro φ ψ hφ hψ hφbd hψbd
  have hweak {s t : ℝ} (h : s < min δ γ ∧ t < min δ γ) : s < δ ∧ t < δ :=
    ⟨lt_of_lt_of_le h.1 (min_le_left _ _),lt_of_lt_of_le h.2 (min_le_left _ _)⟩
  obtain ⟨p,hp,hq,eqn,_,_⟩ := hstab φ ψ hφ hψ
    (fun u hu => hweak (hφbd u hu)) (fun v hv => hweak (hψbd v hv))
  refine ⟨p,?_,eqn⟩
  by_contra hn
  have hb1 := ball_subset_closedBall hp
  have hb2 := ball_subset_closedBall hq
  exact hgap p ⟨⟨hb1,hb2⟩,hn⟩ _ _
    ((hφbd _ (closedBall_subset_closedBall (by linarith : ρ ≤ 2*ρ) hb1)).1.trans_le (min_le_right _ _))
    ((hψbd _ (closedBall_subset_closedBall (by linarith : ρ ≤ 2*ρ) hb2)).1.trans_le (min_le_right _ _)) eqn

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- At a nontrivial meridian hit, every sufficiently small smooth normal graph
of the B sheet meets the canonical core obstacle in the strict inner half. The
threshold only constrains the graph near the original B preimage. -/
theorem cdxAstra25_MB1_graph_hits_Zcore_of_meridian_hit
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {k m : Qv.Q.S.κ} {isB : Bool} {u v : ClosedD2}
    (hne : ((k,isB),u) ≠ ((m,true),v))
    (hEq : (if isB then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core) u =
      (sep.M_B1 m).disc.core v) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ φ : Euc 2 → Euc 2, ContDiff ℝ ∞ φ →
      (∀ z ∈ closedBall v.1 (2*ρ), ‖φ z‖ < ε ∧ ‖fderiv ℝ φ z‖ < ε) →
      ∃ t : ClosedD2, ‖t.1‖ < 1/2 ∧ ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        discOffsetCore4D (sep.M_B1 m).disc (φ t.1) t.1 ∈ extra05E_sub25_Zcore sep x := by
  have hin := sep.hM1_hit_inner k m isB u v hne hEq
  have htr := sep.hM1_hit_transv k m isB u v hne hEq
  let W : Set (Euc 2 × Euc 2) := ball 0 (1/2 : ℝ) ×ˢ ball 0 (1/2 : ℝ)
  have hW : IsOpen W := isOpen_ball.prod isOpen_ball
  have huv : (u.1,v.1) ∈ W := ⟨mem_ball_zero_iff.mpr hin.1,mem_ball_zero_iff.mpr hin.2⟩
  cases isB <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hEq htr
  all_goals
    have he := ((discCoreMap4D_eq_core _ u).trans hEq).trans (discCoreMap4D_eq_core _ v).symm
    obtain ⟨ρ,ε,hρ,hε,h⟩ := cdxAstra25_normal_graph_hit_in_open P.orient
      (G := (sep.M_B1 m).disc.extMap) (by first | exact (sep.M_A1 k).disc.contMDiff_extMap
                                                 | exact (sep.M_B1 k).disc.contMDiff_extMap)
      (sep.M_B1 m).disc.contMDiff_extMap he htr hW huv
    refine ⟨ρ,ε,hρ,hε,?_⟩
    intro φ hφ hb
    obtain ⟨p,hp,e⟩ := h (fun _ => 0) φ contDiff_const hφ (fun _ _ => by simp [hε]) hb
    have ha : ‖p.1‖ < 1/2 := mem_ball_zero_iff.mp hp.1
    have ht : ‖p.2‖ < 1/2 := mem_ball_zero_iff.mp hp.2
    let a : ClosedD2 := ⟨p.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let t : ClosedD2 := ⟨p.2, mem_closedBall_zero_iff.mpr (by linarith)⟩
    refine ⟨t,ht,fun x => Or.inr (mem_iUnion.mpr ⟨k,?_⟩)⟩
  · exact Or.inl ⟨a,((discCoreMap4D_eq_core _ a).symm.trans e)⟩
  · exact Or.inr (Or.inr ⟨a,((discCoreMap4D_eq_core _ a).symm.trans e)⟩)

/-- In the actual parallel subcap coordinates, shrinking the normal offset at a
meridian hit forces the subcap to violate strict-inner core avoidance. Both signs
and all admissible normal-fiber widths are covered. -/
theorem cdxAstra25_MB1_parallel_subcap_hits_Zcore
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {k m : Qv.Q.S.κ} {isB : Bool} {u v : ClosedD2}
    (hne : ((k,isB),u) ≠ ((m,true),v))
    (hEq : (if isB then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core) u =
      (sep.M_B1 m).disc.core v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (o : ℝ), |o| < ε → ∀ (ho : |o| ≤ 1/2)
      (s : Bool) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/32),
      ∃ a : ClosedD2, ‖a.1‖ < 1/2 ∧ ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        ((sep.M_B1 m).swarmParSubCap s ho hδ hδ').disc.core a ∈ extra05E_sub25_Zcore sep x := by
  obtain ⟨_,ε,_,hε,h⟩ := cdxAstra25_MB1_graph_hits_Zcore_of_meridian_hit sep hne hEq
  refine ⟨ε,hε,?_⟩
  intro o hoε ho s δ hδ hδ'
  obtain ⟨t,ht,hh⟩ := h (fun _ => SwarmV5.swarmCapOffset o) contDiff_const
    (fun _ _ => by simp [SwarmV5.swarmCapOffset_norm,hoε,hε])
  let e := swarmPuncDiskDiffeo2D.toEquiv
  have hnorm := norm_swarmPuncDiskDiffeo2D (e.symm t.1)
  change ‖e (e.symm t.1)‖ = ‖e.symm t.1‖ at hnorm
  rw [e.apply_symm_apply] at hnorm
  let a : ClosedD2 := ⟨e.symm t.1, mem_closedBall_zero_iff.mpr
    (hnorm.symm.trans_le (mem_closedBall_zero_iff.mp t.2))⟩
  refine ⟨a,hnorm.symm.trans_lt ht,fun x => ?_⟩
  rw [← discCoreMap4D_eq_core, (sep.M_B1 m).swarm_parallel_coreMap_eq_v5]
  change discOffsetCore4D _ _ (e (e.symm t.1)) ∈ _
  rw [e.apply_symm_apply]
  exact hh x

#print axioms cdxAstra25_normal_graph_hit_in_open
#print axioms cdxAstra25_MB1_graph_hits_Zcore_of_meridian_hit
#print axioms cdxAstra25_MB1_parallel_subcap_hits_Zcore
end Poincare4DModern.Core
