import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve transverse surface copies before choosing the separator.
The prepared attaching regions on these copies give an exact restriction
on using them as patches of a strict-inner cap. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Both framed basis attaching regions of a donor, including their central
circles, lie in the original open-cap obstacle. -/
theorem cdxAstra25_donor_seams_mem_Zopen
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1/16}
    {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) (p : attachingRegion) :
    T.torusMap (torusBasisAMap p) ∈ extra05E_sub25_Zopen Qv S1 ∧
    T.torusMap (torusBasisBMap p) ∈ extra05E_sub25_Zopen Qv S1 := by
  have h8 : |8 * α| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hn : |-(8 * α)| ≤ 1/2 := (abs_neg _).trans_le h8
  constructor
  · refine Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl ?_⟩))))
    rw [T.basisA_eq p, ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn h8 hρ0 hρ).disc.agrees_boundary p]
    exact ⟨swarmParAttachingCoord sgn h8 hρ0 hρ p,rfl⟩
  · refine Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr ?_⟩))))
    rw [T.basisB_eq p, ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hn hρ0 hρ).disc.agrees_boundary p]
    exact ⟨swarmParAttachingCoord sgn hn hρ0 hρ p,rfl⟩

/-- A patch carried unchanged into an obstacle-free open cap has to omit
every parameter in both attaching regions. -/
theorem cdxAstra25_retained_donor_excludes_seams
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1/16}
    {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {A : Set Euc4} {U : Set M} (hPatch : T.torusMap '' A ⊆ U)
    (hU : Disjoint U (extra05E_sub25_Zopen Qv S1)) :
    Disjoint A (Set.range torusBasisAMap ∪ Set.range torusBasisBMap) := by
  apply disjoint_left.mpr
  rintro z hz (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact disjoint_left.mp hU (hPatch ⟨_,hz,rfl⟩)
      (cdxAstra25_donor_seams_mem_Zopen (S1 := S1) T p).1
  · exact disjoint_left.mp hU (hPatch ⟨_,hz,rfl⟩)
      (cdxAstra25_donor_seams_mem_Zopen (S1 := S1) T p).2


/-- Every admissible donor copy avoids the exact dual of the *selected*
separator. The copy parameters may be fixed before the separator exists. -/
theorem cdxAstra25_donor_clear_selected_exact_dual
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1/16}
    {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    (ha : 0 < α) (ha200 : α ≤ 1/200) (hw8 : ρ ≤ α/8)
    {η_cap η_pre η_sep : ControlRadius} {oc : Sub24OutwardCapsGen η_cap η_pre Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre η_sep Qv hLift oc S1) (m : Qv.Q.S.κ) :
    Disjoint (T.torusMap '' swarmFullThickTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  rw [show T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
    from funext T.torusMap_eq]
  exact ((SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
      Qv hLift m l sgn ha ha200 hρ0 hw8 (1/16)).union_right
    (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab
      Qv hLift m l (sep.M_B1 m) (sep.validMB1.hCollar m) sgn ha ha200 hρ0 hw8)).union_right
    (sep.validMB1.hCoreDisjPar m l sgn ha ha200 hρ0 hw8).symm

/-- A fresh donor on a different band cannot be included unchanged even
in the *body* of a parallel B branch with frozen V3 clearance. Every
point on the donor's framed B attaching region is absent from that body. -/
theorem cdxAstra25_fresh_donor_B_seam_outside_V3_B_body
    {η_branch η_r1 η_body : ControlRadius} {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1/16}
    {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {m : Qv.Q.S.κ} {s : Bool} {a w : ℝ} {ha : |a| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}
    {hA hB}
    (_hk : S1.kind k j = .parallelTorus m s a w ha hw hw' hA hB)
    (hFresh : Disjoint (T.torusMap '' swarmFullThickTorus4D)
      ((SwarmV5.swarmLiftParTorus Qv hLift m s ha hw hw').torusMap '' swarmFullThickTorus4D))
    (p : attachingRegion) :
    T.torusMap (torusBasisBMap p) ∉ (S2.GB k (j.cast (S1.stage1_basis_props k).1.symm)).bodyCarrier := by
  let T₀ := SwarmV5.swarmLiftParTorus Qv hLift m s ha hw hw'
  let i := j.cast (S1.stage1_basis_props k).1.symm
  have basis_mem (q : attachingRegion) : torusBasisBMap q ∈ swarmFullThickTorus4D :=
    modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s2bCollarOutPt_mem_model true q)
  have off : T.torusMap (torusBasisBMap p) ∉ Set.range ((S1.T k).stage.toThickened.basisB i).map := by
    rintro ⟨q,hq⟩
    have he : ((S1.T k).stage.toThickened.basisB i).map q = T₀.torusMap (torusBasisBMap q) :=
      ((S1.stage1_basis_props k).2.2.2 j q).trans ((hB q).trans (T₀.basisB_eq q).symm)
    exact disjoint_left.mp hFresh ⟨_,basis_mem p,rfl⟩ ⟨_,basis_mem q,he.symm.trans hq⟩
  have hB8 : |-(8 * α)| ≤ 1/2 := extra05E_abs_neg_eight_le_half hα
  have wall : T.torusMap (torusBasisBMap p) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map := by
    rw [T.basisB_eq p, ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ).disc.agrees_boundary p]
    exact ⟨swarmParAttachingCoord sgn hB8 hρ0 hρ p,rfl⟩
  exact fun hin => disjoint_left.mp (W.hGB_openBody_clear_bB k i l) ⟨hin,off⟩ wall

#print axioms cdxAstra25_donor_seams_mem_Zopen
#print axioms cdxAstra25_retained_donor_excludes_seams
#print axioms cdxAstra25_donor_clear_selected_exact_dual
#print axioms cdxAstra25_fresh_donor_B_seam_outside_V3_B_body
end Poincare4DModern.Core
