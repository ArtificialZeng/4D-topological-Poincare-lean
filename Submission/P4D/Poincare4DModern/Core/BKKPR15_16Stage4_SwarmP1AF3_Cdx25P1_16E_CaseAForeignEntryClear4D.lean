import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16B_CaseAParentEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The compact attaching region of a literal Stage-2 body admits a
uniform entry collar avoiding every foreign Stage-2 body. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Uniform radius for a continuous collar germ avoiding a closed set
on the complete attaching region. -/
theorem cdx25p1_entry_near_boundary_clear_closed
    {M : Type} [MetricSpace M] (F : Euc4 → M) (U : Set Euc4)
    (hU : IsOpen U) (hF : ContinuousOn F U) (hAtt : s2bAttachingCompact ⊆ U)
    {Z : Set M} (hZ : IsClosed Z)
    (hBdy : ∀ q : attachingRegion, F (handleToEuc4 q.1) ∉ Z) :
    ∃ a : ℝ, 29/32 ≤ a ∧ a < 1 ∧ ∀ p : StandardHandle,
      a ≤ ‖(p.1 : Euc 2)‖ → F (handleToEuc4 p) ∉ Z := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Katt : Set StandardHandle := {p | ‖(p.1 : Euc 2)‖ = 1}
  let U' := handleToEuc4 ⁻¹' (U ∩ F ⁻¹' Zᶜ)
  have hU' : IsOpen U' := (hF.isOpen_inter_preimage hU hZ.isOpen_compl).preimage
    isEmbedding_handleToEuc4.continuous
  have hKatt : IsCompact Katt :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
  have hSub : Katt ⊆ U' := by
    intro p hp
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hp⟩
    refine ⟨hAtt ?_,hBdy q⟩
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hp,mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨δ,hδ,hδsub⟩ := hKatt.exists_thickening_subset_open hU' hSub
  let a := max (29/32 : ℝ) (1-δ/2)
  refine ⟨a,le_max_left _ _,max_lt (by norm_num) (by linarith),?_⟩
  intro p hp
  have hp0 : 0 < ‖(p.1 : Euc 2)‖ := by linarith [(le_max_left (29/32:ℝ) (1-δ/2)).trans hp]
  have hp1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  let u : ClosedD2 := ⟨‖(p.1 : Euc 2)‖⁻¹ • p.1.1,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), inv_mul_cancel₀ hp0.ne']⟩
  have hu : ‖(u : Euc 2)‖ = 1 := by
    change ‖‖(p.1 : Euc 2)‖⁻¹ • p.1.1‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp0.le),inv_mul_cancel₀ hp0.ne']
  have hmem : p ∈ U' := by
    apply hδsub
    refine Metric.mem_thickening_iff.mpr ⟨(u,p.2),hu,?_⟩
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    change dist (p.1 : Euc 2) (‖(p.1 : Euc 2)‖⁻¹ • p.1.1) < δ
    rw [dist_eq_norm,show p.1.1 - ‖(p.1 : Euc 2)‖⁻¹ • p.1.1 =
      (1-‖(p.1 : Euc 2)‖⁻¹) • p.1.1 by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    have hinv : 1 ≤ ‖(p.1 : Euc 2)‖⁻¹ := (one_le_inv₀ hp0).mpr hp1
    rw [abs_of_nonpos (by linarith)]
    have hmul : (‖(p.1 : Euc 2)‖⁻¹-1)*‖(p.1 : Euc 2)‖ = 1-‖(p.1 : Euc 2)‖ := by
      rw [sub_mul,inv_mul_cancel₀ hp0.ne',one_mul]
    rw [show -(1-‖(p.1 : Euc 2)‖⁻¹)*‖(p.1 : Euc 2)‖ = 1-‖(p.1 : Euc 2)‖ by linarith [hmul]]
    linarith [(le_max_right (29/32:ℝ) (1-δ/2)).trans hp]
  exact hmem.2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

theorem cdx25p1_body_bA_subset
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    Set.range (B.bA j).map ⊆ B.bodyEnv := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    rintro _ ⟨q,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,torusBasisAMap q,s2bCollarOutPt_mem_model false q,(Q.hbA_eq j q).symm⟩)

/-- The union of all foreign branch bodies is closed and disjoint from
the longitude of the chosen branch. It is not necessary to assume local
finiteness as a new body field. -/
theorem cdx25p1_body_foreign_union_clear
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let Z := ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x},
      (Body.branch y.1).bodyEnv
    IsClosed Z ∧ Disjoint (Set.range ((Body.branch x).bA j).map) Z := by
  dsimp only
  have hLf := r2b_bodyEnv_lf Body
  refine ⟨(hLf.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun y => (r2b_bodyBranch_isCompact Body y.1).isClosed),?_⟩
  exact disjoint_iUnion_right.mpr fun y =>
    (Body.bodies_pw y.2.symm).mono_left (cdx25p1_body_bA_subset (Body.branch x) j)

/-- Any matched smooth longitude entry, including the corrected entries
constructed here, admits one entire radial band free of every foreign
Stage-2 body. This is a uniform statement over the full D² framing. -/
theorem cdx25p1_body_entry_clear_foreign
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (F : Euc4 → M) (U : Set Euc4)
    (hU : IsOpen U) (hF : ContinuousOn F U) (hAtt : s2bAttachingCompact ⊆ U)
    (hBdy : ∀ q : attachingRegion, F (handleToEuc4 q.1) = ((Body.branch x).bA j).map q) :
    ∃ a : ℝ, 29/32 ≤ a ∧ a < 1 ∧ ∀ p : StandardHandle,
      a ≤ ‖(p.1 : Euc 2)‖ → ∀ y, y ≠ x → F (handleToEuc4 p) ∉ (Body.branch y).bodyEnv := by
  obtain ⟨hcl,hdisj⟩ := cdx25p1_body_foreign_union_clear Body x j
  obtain ⟨a,ha,ha1,h⟩ := cdx25p1_entry_near_boundary_clear_closed F U hU hF hAtt hcl
    (fun q hZ => Set.disjoint_left.mp hdisj ⟨q,(hBdy q).symm⟩ hZ)
  exact ⟨a,ha,ha1,fun p hp y hy hx => h p hp (mem_iUnion.mpr ⟨⟨y,hy⟩,hx⟩)⟩

#print axioms cdx25p1_entry_near_boundary_clear_closed
#print axioms cdx25p1_body_bA_subset
#print axioms cdx25p1_body_foreign_union_clear
#print axioms cdx25p1_body_entry_clear_foreign
end Poincare4DModern.Core
