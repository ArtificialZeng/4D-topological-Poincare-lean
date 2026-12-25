import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuidingDonorChart4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact marked-point transfer from the receiving torus to a transverse
donor on the retained Whitney sheet. The flat slide has already removed
the marked cap-cap hit; this continuation fixes every other generic core. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private core_join_stage1 partner_stage_clear_room from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D

section Model

private theorem modelBasis_normal (side : Bool) (p : attachingRegion) :
    ‖torusThickInvV (if side then torusBasisBMap p else torusBasisAMap p)‖ = 1 := by
  have h1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    rw [(torusThickInv_leftInverse h1 hφ hv.le).2.2, hv]
  · simp only [↓reduceIte, torusBasisBMap]
    have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    rw [(torusThickInv_leftInverse hθ h1 hv.le).2.2, hv]

private theorem modelBasis_mem (side : Bool) (p : attachingRegion) :
    (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
  cases side
  · exact (torusBasis_mem_and_not_bdry.1 p).1
  · exact (torusBasis_mem_and_not_bdry.2 p).1

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {preserved : Set M}

omit [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- The entire unnormalized retained base misses the actual basis regions,
not merely the zero section and not merely their boundary circles. -/
theorem cdxUltra25B_originalBase_clear_modelBasis
    (T : Stage1PuncturedTubing b preserved) (j : Fin T.g) (side : Bool) :
    Disjoint (T.F '' (handleToEuc4 '' {p : StandardHandle | ∀ l, T.δ l ≤ ‖p.1.1 - T.u l‖}))
      (T.torusMap j '' Set.range (fun p : attachingRegion =>
        if side then torusBasisBMap p else torusBasisAMap p)) := by
  rw [Set.disjoint_left]
  rintro m hbase ⟨_,⟨p,rfl⟩,rfl⟩
  let w := if side then torusBasisBMap p else torusBasisAMap p
  have hw : w ∈ modelPuncturedTorus4D ∧ w ∉
      (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1,q.2.1) ∈ torusPuncturedBdry} := by
    cases side
    · exact torusBasis_mem_and_not_bdry.1 p
    · exact torusBasis_mem_and_not_bdry.2 p
  have hseam : T.torusMap j w ∈ T.F '' (handleToEuc4 ''
      {p : StandardHandle | ‖p.1.1 - T.u j‖ = T.δ j}) := by
    rw [← T.hbase_inter_torus j]
    exact ⟨hbase,⟨w,hw.1,rfl⟩⟩
  rcases hseam with ⟨_,⟨a,ha,rfl⟩,he⟩
  let u := (T.δ j)⁻¹ • (a.1.1 - T.u j)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (T.hδ0 j),ha,inv_mul_cancel₀ (T.hδ0 j).ne']
  let q : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,a.2),mem_sphere_zero_iff_norm.mpr hu⟩
  let sp := T.seamParam j ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let ws := torusThickMap sp.1.1.1 sp.1.2.1 a.2.1
  have hws : ws ∈ modelPuncturedTorus4D :=
    ⟨((sp.1.1,sp.1.2),a.2),⟨sp.2.ge,trivial⟩,rfl⟩
  have hsg := T.hseam_glue j q
  have hpa : T.u j + T.δ j • u = a.1.1 := by
    dsimp only [u]; rw [smul_smul,mul_inv_cancel₀ (T.hδ0 j).ne',one_smul,add_sub_cancel]
  have hqq : (⟨T.u j + T.δ j • q.1.1.1, by
      rw [hpa]; exact a.1.2⟩,q.1.2) = a := Prod.ext (Subtype.ext hpa) rfl
  rw [hqq] at hsg
  have hEq : T.torusMap j ws = T.torusMap j w := hsg.symm.trans he
  have hwEq := T.htor_inj j hws hw.1 hEq
  exact hw.2 ⟨(sp.1.1,sp.1.2,a.2),sp.2,hwEq⟩

end Model

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

private def safeTor (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  (S1.t k).torusMap j '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ < 1}

private def safeStage (k : Qv.Q.S.κ) : Set M :=
  S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, safeTor (S1 := S1) k j

private theorem safeStage_sub (k : Qv.Q.S.κ) :
    safeStage (S1 := S1) k ⊆ (S1.T k).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq]
  exact union_subset_union subset_rfl (iUnion_mono fun _ => image_mono (by exact fun _ h => h.1))

private theorem safeTor_int (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    (S1.t k).torusMap j '' modelPuncturedTorus4DInt ⊆ safeTor (S1 := S1) k j := by
  apply image_mono
  rintro _ ⟨⟨⟨θ,φ⟩,v⟩,⟨ht,hv⟩,rfl⟩
  have htl : (θ,φ) ∈ torusPunctured2D :=
    (show (1/16:ℝ) < ‖θ.1-torusBaseE0‖^2 + ‖φ.1-torusBaseE0‖^2 from ht).le
  exact ⟨⟨((θ,φ),v),⟨htl,trivial⟩,rfl⟩,by
    rw [(torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ)
      (mem_closedBall_zero_iff.mp v.2)).2.2]
    exact mem_ball_zero_iff.mp hv⟩

private theorem safeTor_core (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    (S1.t k).torusMap j '' modelPuncturedTorusCore ⊆ safeTor (S1 := S1) k j := by
  apply image_mono
  rintro _ ⟨⟨θ,φ⟩,ht,rfl⟩
  exact ⟨⟨((θ,φ),⟨0,mem_closedBall_self zero_le_one⟩),⟨ht,trivial⟩,rfl⟩,by
    rw [(torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ)
      (show ‖(0:Euc2)‖ ≤ 1 by simp)).2.2,norm_zero]
    exact zero_lt_one⟩

private theorem safeStage_bdy (k : Qv.Q.S.κ) (x : I) :
    Disjoint (safeStage (S1 := S1) k) (Set.range (s2bParBdry x).map) := by
  have hsub : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
    rcases x with ⟨l,⟨j|j,h⟩⟩
    · exact (S1.T l).stage.toThickened.basisA_subset j
    · exact (S1.T l).stage.toThickened.basisB_subset j
  by_cases hk : k = x.1
  · subst k
    let j := (s2bParBranchTorusIdx x).2.1
    let side := x.2.1.isRight
    have hb : Set.range (s2bParBdry x).map =
        (S1.t x.1).torusMap j '' Set.range (fun p : attachingRegion =>
          if side then torusBasisBMap p else torusBasisAMap p) := by
      rw [← image_univ, ← image_univ (f := fun p : attachingRegion =>
        if side then torusBasisBMap p else torusBasisAMap p),image_image]
      congr 1
      funext p
      rcases x with ⟨l,⟨i|i,h⟩⟩ <;> rfl
    rw [hb]
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun i => ?_)
    · exact cdxUltra25B_originalBase_clear_modelBasis (S1.T x.1) j side
    · rw [Set.disjoint_left]
      rintro _ ⟨w,hw,rfl⟩ ⟨v,⟨p,rfl⟩,he⟩
      let v := if side then torusBasisBMap p else torusBasisAMap p
      have hv : v ∈ modelPuncturedTorus4D := modelBasis_mem side p
      by_cases hji : i = j
      · subst i
        have hwv := (S1.t x.1).htor_inj j hw.1 hv he.symm
        have hn : ‖torusThickInvV v‖ = 1 := modelBasis_normal side p
        rw [← hwv] at hn
        exact (not_lt_of_ge hn.symm.le) hw.2
      · exact disjoint_left.mp ((S1.t x.1).htor_pw hji) ⟨w,hw.1,rfl⟩ ⟨v,hv,he⟩
  · exact (S1.stage1_pw hk).mono (safeStage_sub (S1 := S1) k) hsub

private theorem safeStage_core (k : Qv.Q.S.κ) (x : I) :
    Disjoint (safeStage (S1 := S1) k) (Set.range (G.C x).disc.core) := by
  rw [Set.disjoint_left]
  rintro _ hm ⟨p,rfl⟩
  by_cases hp : ‖p.1‖ < 1
  · exact G.open_disj x p (mem_ball_zero_iff.mpr hp)
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,safeStage_sub (S1 := S1) k hm⟩)))
  · let q : attachingRegion := ⟨(p,⟨0,mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp p.2).antisymm (le_of_not_gt hp))⟩
    exact disjoint_left.mp (safeStage_bdy (sep := sep) k x) hm
      ⟨q,((G.C x).disc.agrees_boundary q).symm⟩

private theorem interior_to_retained
    (y : I) {m : M}
    (hm : m ∈ (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt)
    (z : ClosedD2) (hr : ∀ i, (S1.δ y.1).1 i ≤ ‖z.1 - (S1.C y.1).u i‖)
    (hoff : (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1) :
    JoinedIn (safeStage (S1 := S1) y.1 \ (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
      m ((Qv.Q.S.whitney y.1).core z) := by
  let j := (s2bParBranchTorusIdx y).2.1
  let N := ⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k
  have htor (k : Qv.Q.S.κ) := (sep.hM1_clear_stage1Tor k y.1 j).mono_right
    ((extra05_neckSlab_sub_exactDualCore Qv k (sep.M_B1 k)
      (sep.validMB1.hCollar k)).trans subset_union_right)
  obtain ⟨_,⟨⟨⟨θ,φ⟩,v⟩,⟨hq,hv⟩,rfl⟩,rfl⟩ := hm
  have hq' : (θ,φ) ∈ torusPunctured2D :=
    (show (1/16:ℝ) < ‖θ.1-torusBaseE0‖^2 + ‖φ.1-torusBaseE0‖^2 from hq).le
  let f (s : unitInterval) := torusThickMap θ.1 φ.1 ((1-s.val) • (v:Euc2))
  have hf_mem (s : unitInterval) : f s ∈ modelPuncturedTorus4DInt := by
    have hn : ‖(1-s.val) • (v:Euc2)‖ < 1 := by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.2.1)).trans_lt
        (mem_ball_zero_iff.mp hv)
    exact ⟨((θ,φ),⟨_,mem_closedBall_zero_iff.mpr hn.le⟩),⟨hq,mem_ball_zero_iff.mpr hn⟩,rfl⟩
  have hf_full (s : unitInterval) : f s ∈ modelPuncturedTorus4D := by
    obtain ⟨⟨⟨a,b⟩,w⟩,h,he⟩ := hf_mem s
    exact ⟨((a,b),w),⟨(show (1/16:ℝ) < ‖a.1-torusBaseE0‖^2 + ‖b.1-torusBaseE0‖^2 from h.1).le,trivial⟩,he⟩
  have hf_cont : Continuous f := by
    unfold f torusThickMap
    apply continuous_euc2ProdToEuc4.comp
    fun_prop
  let a (s : unitInterval) := (S1.t y.1).torusMap j (f s)
  have ha : Continuous a := ((S1.t y.1).htor_cd j).continuousOn.comp_continuous hf_cont
    (fun s => (S1.t y.1).htor_dom j (hf_full s))
  let e := (S1.t y.1).torusMap j (torusThickMap θ.1 φ.1 0)
  have h₁ : JoinedIn (safeStage (S1 := S1) y.1 \ N)
      ((S1.t y.1).torusMap j (torusThickMap θ.1 φ.1 v.1)) e := by
    refine ⟨⟨⟨a,ha⟩,?_,?_⟩,fun s => ⟨Or.inr (mem_iUnion.mpr
      ⟨j,safeTor_int (S1 := S1) y.1 j ⟨f s,hf_mem s,rfl⟩⟩),?_⟩⟩
    · change a 0 = _
      simp [a,f]
    · change a 1 = e
      simp [a,f,e]
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (htor k) ⟨f s,hf_full s,rfl⟩ hk
  have he : e ∈ (S1.t y.1).torusMap j '' modelPuncturedTorusCore :=
    ⟨_,⟨(θ,φ),hq',rfl⟩,rfl⟩
  have h₂ := cdxAstra25_torus_core_join_exact_clear S1 y.1 j he z hr hoff htor
  exact h₁.trans (h₂.mono fun _ h => ⟨by
    rcases h.1 with h | h
    · exact Or.inr (mem_iUnion.mpr ⟨j,safeTor_core (S1 := S1) y.1 j h⟩)
    · obtain ⟨w,hw,rfl⟩ := h
      let p : StandardHandle := (w,⟨0,mem_closedBall_self zero_le_one⟩)
      exact Or.inl ⟨_,⟨p,hw,rfl⟩,(S1.B.swarmF_core_eq S1.ρ y.1 w)⟩,h.2⟩)

/-- Move the exact cap-cap crossing into a prescribed retained transverse
pole after removing only that marked crossing. The donor itself is not
yet glued: the result is a new cap meeting Stage 1 at the marked pole. -/
theorem cdxUltra25B_transfer_actual_distinct_hit_to_retained_point
    (Sel : Extra05EPunctureSelection G) (x : I) (u : Sel.P x)
    (hxy : x ≠ (Sel.partner x u).1)
    (z : ClosedD2)
    (hr : ∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤
      ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖)
    (hoff : (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1) :
    let y := (Sel.partner x u).1
    let e := (Qv.Q.S.whitney y.1).core z
    ∃ C' : SmoothCap4D (s2bParBdry x),
      C'.disc.core u.1 = e ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ w : I, w ≠ x → w ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C w).disc.core) ∧
      ∀ k, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
  intro y e
  obtain ⟨C',Φ,u_exit,hu_exit,hStage,hNot,_,hMarked,hBdy,hTarget,hOther,hMain⟩ :=
    cdxUltra25B_transfer_actual_distinct_hit_into_stage1_interior Sel x u hxy
  let a := (G.C y).zeroSheetPush u_exit
  have hPath := interior_to_retained (sep := sep) y hStage z hr hoff
  let Main := ⋃ k, Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)
  let Other := ⋃ w : {w : I // w ≠ x}, Set.range (G.C w.1).disc.core
  let Ffix := (Kobs ∪ Set.range (s2bParBdry x).map) ∪ (Main ∪ Other)
  have hOtherCl : IsClosed Other := ((G.lf.subset fun w => (G.C w).disc.range_core_subset).comp_injective
    Subtype.val_injective).isClosed_iUnion fun w => (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hFcl : IsClosed Ffix := (Qv.Q.S.isClosed_obstacleW.union
    (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      ((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOtherCl)
  have hStageMain (k : Qv.Q.S.κ) :
      Disjoint ((S1.T y.1).stage.toThickened.thickening)
        (Set.range (sep.M_A1 k).disc.core ∪ Set.range (sep.M_B1 k).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase k y.1).union_left
      (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor k y.1 j).mono_right
        (fun _ h => h.imp_right Or.inr))
  have hPathF : JoinedIn Ffixᶜ a e := hPath.mono fun m hm => by
    have hStage' := safeStage_sub (S1 := S1) y.1 hm.1
    rintro ((hK|hB)|h)
    · exact disjoint_left.mp (S1.T y.1).stage.toThickened.disjoint_K hStage' hK
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) y.1 x) hm.1 hB
    · rcases h with h|h
      · obtain ⟨k,hA|hExact⟩ := mem_iUnion.mp h
        · exact disjoint_left.mp (hStageMain k) hStage' (Or.inl hA)
        · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (sep.M_B1 k)
            (sep.validMB1.hCollar k)] at hExact
          rcases hExact with hN|⟨v,_,he⟩
          · exact hm.2 (mem_iUnion.mpr ⟨k,hN⟩)
          · exact disjoint_left.mp (hStageMain k) hStage' (Or.inr ⟨v,he⟩)
      · obtain ⟨w,hw⟩ := mem_iUnion.mp h
        exact disjoint_left.mp (safeStage_core (G := G) y.1 w.1) hm.1 hw
  by_cases hae : a = e
  · exact ⟨C',hMarked.trans hae,hBdy,hTarget,hOther,hMain⟩
  obtain ⟨γ,hγ⟩ := hPathF
  obtain ⟨φ,W,hWo,hWsub,hφout,hMove⟩ :=
    exists_guidingArcPushDiffeo (U := Ffixᶜ) (Z := ∅) (K := Ffix)
      hFcl.isOpen_compl isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left sdiff_subset) hae (notMem_empty _) (notMem_empty _) γ hγ
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m :=
    hφout m (fun hW => (hWsub hW).1 hm)
  have hφK : Disjoint (φ '' Set.range C'.disc.framing) Kobs := by
    rw [Set.disjoint_left]
    rintro _ ⟨m,hm,rfl⟩ hK
    have hFix := hφfix (φ m) (Or.inl (Or.inl hK))
    have he := φ.injective hFix
    exact disjoint_left.mp C'.disc.disjoint_K hm (he ▸ hK)
  have hφBdy (p : attachingRegion) : φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    hφfix _ (Or.inl (Or.inr ⟨p,rfl⟩))
  let C'' := C'.mapDiffeoRel φ hφK hφBdy
  have hCore : Set.range C''.disc.core = φ '' Set.range C'.disc.core :=
    (C'.mapDiffeoRel_image_eq φ hφK hφBdy).2
  have hInt (w : I) (hw : w ≠ x) :
      Set.range C''.disc.core ∩ Set.range (G.C w).disc.core =
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core := by
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : φ m = m :=
      hφfix m (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨w,hw⟩,hm⟩)))
    rw [hCore]
    ext m; constructor
    · rintro ⟨⟨q,hq,he⟩,hm⟩
      exact ⟨(φ.injective (he.trans (hfix m hm).symm)) ▸ hq,hm⟩
    · rintro ⟨hm,hw'⟩
      exact ⟨⟨m,hm,hfix m hw'⟩,hw'⟩
  refine ⟨C'',?_,fun p => (C''.disc.agrees_boundary p).trans ((G.C x).disc.agrees_boundary p).symm,
    (hInt y (Ne.symm hxy)).trans hTarget,
    fun w hw hwy => (hInt w hw).trans (hOther w hw hwy),?_⟩
  · change φ (C'.disc.core u.1) = e
    rw [hMarked]
    exact hMove
  · intro k
    rw [hCore,Set.disjoint_left]
    rintro m ⟨q,hq,he⟩ hm
    have hFix := hφfix m (Or.inr (Or.inl (mem_iUnion.mpr ⟨k,hm⟩)))
    exact disjoint_left.mp (hMain k) ((φ.injective (he.trans hFix.symm)) ▸ hq) hm

end Actual

#print axioms cdxUltra25B_originalBase_clear_modelBasis
#print axioms cdxUltra25B_transfer_actual_distinct_hit_to_retained_point
end Poincare4DModern.Core
