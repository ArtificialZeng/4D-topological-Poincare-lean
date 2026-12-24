import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Audit the extra universal vertical slab in R2B's V2 certificate.
A retained opposite branch has a full attaching region and must enter
its generic cap immediately inside that region. Those points are outside
a positively expanded shell but inside the universal slab. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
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
  {G : Cdx25p1CorridorGenericFamily sep}

/-- Regardless of its genus, a body keeps an entire outer radial tail of
a cap with the original boundary and with framing inside the generic cap. -/
theorem cdx25p1_body_retains_outer_tail
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ (C : SmoothCap4D (s2bParBdry x)) (a : ℝ), a < 1 ∧
      Set.range C.disc.framing ⊆ Set.range (G.C x).disc.framing ∧
      ∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p ∈ (Body.branch x).bodyEnv := by
  classical
  cases h : Body.branch x with
  | embedded E =>
    exact ⟨E.C,0,zero_lt_one,E.hSub_G,fun p _ => ⟨p,rfl⟩⟩
  | punctured Q =>
    let S : Set ℝ := insert 0 (Set.range fun j : Fin Q.g => ‖Q.u j‖ + Q.δ j)
    have hS : IsCompact S := (Set.finite_range _).isCompact.insert 0
    obtain ⟨a,ha,hmax⟩ := hS.exists_isMaxOn ⟨0,mem_insert _ _⟩ continuous_id.continuousOn
    have ha1 : a < 1 := by
      rcases ha with ha | ⟨j,rfl⟩
      · simpa using ha ▸ (zero_lt_one : (0:ℝ)<1)
      · exact Q.hu_in j
    refine ⟨Q.C,a,ha1,Q.hSub_G,fun p hp => Or.inl ⟨p,?_,rfl⟩⟩
    intro j
    have hj : ‖Q.u j‖ + Q.δ j ≤ a := hmax (show ‖Q.u j‖ + Q.δ j ∈ S from mem_insert_of_mem _ ⟨j,rfl⟩)
    linarith [norm_sub_norm_le (p.1 : Euc 2) (Q.u j)]

omit [SecondCountableTopology M] in
/-- A carrier-subcap with the same full attaching map has interior
points in every open coordinate neighborhood of a fixed boundary
normal slice of the larger cap. The argument uses compactness and the
literal open-framing/attaching-region disjointness of both caps, not
a claim that their entire outer collar parametrizations coincide. -/
theorem cdx25p1_subcap_meets_interior_of_boundary_neighborhood
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C C' : SmoothCap4D b) (hSub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing)
    {a : ℝ} (ha : a < 1) (w : ClosedD2) (U : Set Euc4) (hU : IsOpen U)
    (hAtt : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 → p.2 = w → handleToEuc4 p ∈ U) :
    ∃ p q : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(q.1 : Euc 2)‖ < 1 ∧
      handleToEuc4 q ∈ U ∧ C.disc.framing q = C'.disc.framing p := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z : Set M := C.disc.framing '' {q : StandardHandle | handleToEuc4 q ∉ U}
  have hZ : IsClosed Z :=
    ((hU.isClosed_compl.preimage isEmbedding_handleToEuc4.continuous).isCompact.image
      C.disc.framing.continuous).isClosed
  have hWall : Disjoint (C'.disc.framing '' {p : StandardHandle |
      ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ ({w} : Set ClosedD2)}) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,⟨hp1,hpw⟩,rfl⟩ ⟨q,hqU,hEq⟩
    let pa : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hp1⟩
    have hb : C.disc.framing q ∈ Set.range b.map :=
      ⟨pa,(C'.disc.agrees_boundary pa).symm.trans hEq.symm⟩
    have hq1 : ‖(q.1 : Euc 2)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (le_of_not_gt fun ht => ?_)
      exact Set.disjoint_left.mp C.open_disj_bdy ⟨q,mem_ball_zero_iff.mpr ht,rfl⟩ hb
    let qa : attachingRegion := ⟨q,mem_sphere_zero_iff_norm.mpr hq1⟩
    have he : b.map qa = b.map pa :=
      (C.disc.agrees_boundary qa).symm.trans (hEq.trans (C'.disc.agrees_boundary pa))
    have hqp : q = p := congrArg Subtype.val (b.isEmbedding.injective he)
    exact hqU (hqp.symm ▸ hAtt p hp1 hpw)
  obtain ⟨a',haa',ha'1,hAvoid⟩ := cdx25p1_compact_normal_band_clear_closed
    C' {w} (isCompact_singleton) Z hZ hWall ha
  let t := (max a' 0 + 1)/2
  have ht0 : 0 < t := by dsimp [t]; linarith [le_max_right a' (0:ℝ)]
  have ht1 : t < 1 := by dsimp [t]; linarith [max_lt ha'1 zero_lt_one]
  have hta : a' ≤ t := by dsimp [t]; linarith [le_max_left a' (0:ℝ),max_lt ha'1 zero_lt_one]
  have htn : ‖t • torusBaseE0‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht0.le,norm_torusBaseE0,mul_one]
  let p : StandardHandle := (⟨t • torusBaseE0,mem_closedBall_zero_iff.mpr (by rw [htn]; exact ht1.le)⟩,w)
  have hp1 : ‖(p.1 : Euc 2)‖ = t := htn
  have hpZ : C'.disc.framing p ∉ Z := fun hz =>
    Set.disjoint_left.mp hAvoid ⟨p,⟨hp1 ▸ hta,rfl⟩,rfl⟩ hz
  obtain ⟨q,hEq⟩ := hSub (Set.mem_range_self p)
  have hqU : handleToEuc4 q ∈ U := by
    by_contra hnot
    exact hpZ ⟨q,hnot,hEq⟩
  have hq1 : ‖(q.1 : Euc 2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) ?_
    intro he
    let qa : attachingRegion := ⟨q,mem_sphere_zero_iff_norm.mpr he⟩
    exact Set.disjoint_left.mp C'.open_disj_bdy ⟨p,mem_ball_zero_iff.mpr (hp1 ▸ ht1),rfl⟩
      ⟨qa,(C.disc.agrees_boundary qa).symm.trans hEq⟩
  exact ⟨p,q,hp1 ▸ (haa'.trans hta),hq1,hqU,hEq⟩

private lemma cdx25p1_handle_coords (p : StandardHandle) :
    euc4FstCLM (handleToEuc4 p) = (p.1 : Euc 2) ∧
    euc4SndCLM (handleToEuc4 p) = (p.2 : Euc 2) := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1 = p.1.1 ∧
    (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).2 = p.2.1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨rfl,rfl⟩

/-- The universal V2 vertical-slab field is false on every literal Body
with a positive-genus branch. Its second alternative includes retained
opposite-branch points just inside the old attaching region. This is
independent of the chosen wide-shell geometry or the OutCor certificate. -/
theorem cdx25p1_childA_specV2_no_positive_genus
    (Body : Extra05ESub25BodyData G)
    (Spec : R2BSub25ChildAShellSpecV2 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) : False := by
  let S := Spec.toV1
  let y := (Body.branch x).target j
  let opp := s2bOppBranch y
  let tr := S.tr_opp y
  let τ := S.τ_star x j
  let Z := ⋃ z, (Body.branch z).bodyEnv
  let shell := s2bShellPinched y.2.1.isRight τ (S.φ_star x j) (S.s_star x j)
    (S.ε_s x j) (S.ε_t0 x j) (S.ε_t1 x j) (S.sgn x j) '' swarmFullThickTorus4D
  have hshcl : IsClosed shell :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      ((contDiffOn_s2bShellPinched _ _ _ _ _ _ _ _).continuousOn.mono
        swarmFullThickTorus4D_subset_openDom)).isClosed
  have hshmod : Disjoint shell modelPuncturedTorus4D := by
    dsimp only [shell]
    rw [s2bShellPinched_image_fullThick]
    exact s2bShellMid_disj_modelPuncturedTorus4D _ (S.hp_params x j) _
  have hτ0 : 0 < τ := S.hτ_pos x j
  have hτ1 : |τ| ≤ 1/32 := S.hτ_tight x j
  have hδ : 0 < Spec.δ_τ x j :=
    (mul_pos (by norm_num : (0:ℝ)<8) (S.hp_params x j).hεt1_pos).trans (Spec.hδτ_gt x j)
  let v : Euc 2 := WithLp.toLp 2 ![8*τ,0]
  have hv : ‖v‖ ≤ 1/4 := by
    have hsq : ‖v‖^2 = (8*τ)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [v,Real.norm_eq_abs,abs_of_pos hτ0]
    have ht : τ ≤ 1/32 := (le_abs_self τ).trans hτ1
    nlinarith only [hsq,ht,hτ0,norm_nonneg v, mul_nonneg (by norm_num : (0:ℝ)≤8) hτ0.le]
  let w : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr (hv.trans (by norm_num))⟩
  let U : Set Euc4 :=
    ((tr.W_col ∩ tr.H ⁻¹' shellᶜ) ∩
      {q | S.r_near x j < ‖euc4FstCLM q‖}) ∩
      ({q | ‖euc4SndCLM q‖ < 15/16} ∩
      {q | |(euc4SndCLM q) 0 - 8*τ| < Spec.δ_τ x j})
  have hU : IsOpen U := by
    refine ((tr.hH_cd.continuousOn.isOpen_inter_preimage tr.hW_open hshcl.isOpen_compl).inter
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm)).inter
      ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter ?_)
    exact isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      euc4SndCLM.continuous).sub continuous_const).abs continuous_const
  have hAtt : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 →
      p.2 = w → handleToEuc4 p ∈ U := by
    intro p hp hpw
    have hcoords := cdx25p1_handle_coords p
    let pa : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hp⟩
    have hpW : handleToEuc4 p ∈ tr.W_col :=
      tr.hAtt_sub ⟨hcoords.1 ▸ hp,hcoords.2 ▸ mem_closedBall_zero_iff.mp p.2.2⟩
    have hModel : tr.H (handleToEuc4 p) ∈ modelPuncturedTorus4D := by
      change tr.H (handleToEuc4 pa.1) ∈ _
      rw [tr.hH_att]
      split_ifs
      · exact (torusBasis_mem_and_not_bdry.2 pa).1
      · exact (torusBasis_mem_and_not_bdry.1 pa).1
    have hNear := (S.hr_near_bounds x j).2
    change ((handleToEuc4 p ∈ tr.W_col ∧ tr.H (handleToEuc4 p) ∉ shell) ∧
      S.r_near x j < ‖euc4FstCLM (handleToEuc4 p)‖) ∧
      (‖euc4SndCLM (handleToEuc4 p)‖ < 15/16 ∧
      |(euc4SndCLM (handleToEuc4 p)) 0 - 8*τ| < Spec.δ_τ x j)
    rw [hcoords.1,hcoords.2,hp,hpw]
    refine ⟨⟨⟨hpW,fun h => Set.disjoint_left.mp hshmod h hModel⟩,hNear⟩,hv.trans_lt (by norm_num),?_⟩
    change |v 0 - 8*τ| < Spec.δ_τ x j
    have hv0 : v 0 = 8*τ := rfl
    simpa only [hv0,sub_self,abs_zero] using hδ
  obtain ⟨C',a,ha,hSub,hKeep⟩ := cdx25p1_body_retains_outer_tail Body opp
  obtain ⟨p,q,hpa,hq1,hqU,hEq⟩ :=
    cdx25p1_subcap_meets_interior_of_boundary_neighborhood (G.C opp) C' hSub ha w U hU hAtt
  have hmem : (G.C opp).disc.extMap (handleToEuc4 q) ∈ Z := by
    rw [(G.C opp).disc.extMap_eq q,hEq]
    exact mem_iUnion.mpr ⟨opp,hKeep p hpa⟩
  have hqfst : ‖euc4FstCLM (handleToEuc4 q)‖ < 1 :=
    (cdx25p1_handle_coords q).1.symm ▸ hq1
  exact (Spec.hVerticalSlab_clear_body x j (handleToEuc4 q) hqU.1.2 hqfst hqU.2.1 hqU.2.2
    (Or.inr ⟨hqU.1.1.1,hqU.1.1.2⟩)) hmem

theorem cdx25p1_childA_specV2_forces_genus_zero
    (Body : Extra05ESub25BodyData G) (Spec : R2BSub25ChildAShellSpecV2 Body) :
    ∀ x, (Body.branch x).genus = 0 := by
  intro x
  by_contra h
  exact cdx25p1_childA_specV2_no_positive_genus Body Spec x ⟨0,Nat.pos_of_ne_zero h⟩

/-- In particular the real selected positive-genus wide Body cannot
be upgraded from its true OutCor certificate to the old V2 shell
certificate. This says nothing against a different, path-specific
ChildA constructor. -/
theorem cdx25p1_selectedWide_no_specV2
    {Sel : Extra05EPunctureSelection G} (D : CdxUltra25SelectedWideBodyData Sel)
    (p : S2BPuncIdx Sel) :
    ¬ Nonempty (R2BSub25ChildAShellSpecV2 D.Body) := by
  rintro ⟨Spec⟩
  let j := (D.f p.1).symm ((D.B.branch p.1).puncEquiv.symm p.2)
  exact cdx25p1_childA_specV2_no_positive_genus D.Body Spec p.1 j

theorem cdx25p1_selectedWide_no_OutCor_to_specV2
    {Sel : Extra05EPunctureSelection G} (D : CdxUltra25SelectedWideBodyData Sel)
    (p : S2BPuncIdx Sel) :
    ¬ (Sub25SealOutCorBodyCert D.Body → Nonempty (R2BSub25ChildAShellSpecV2 D.Body)) := by
  intro h
  obtain ⟨Cert⟩ := cdx25p1_selectedWide_OutCor_cert D
  exact cdx25p1_selectedWide_no_specV2 D p (h Cert)

#print axioms cdx25p1_body_retains_outer_tail
#print axioms cdx25p1_subcap_meets_interior_of_boundary_neighborhood
#print axioms cdx25p1_childA_specV2_no_positive_genus
#print axioms cdx25p1_childA_specV2_forces_genus_zero
#print axioms cdx25p1_selectedWide_no_specV2
#print axioms cdx25p1_selectedWide_no_OutCor_to_specV2
end Poincare4DModern.Core
