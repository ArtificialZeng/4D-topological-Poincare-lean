import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RetainedTransverseHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Parallel copies of the transverse surface at the base of a partner cap,
indexed by the actual selected crossings of stage-one caps. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  (Sel : Extra05EPunctureSelection G)

/-- The partner is attached to the stage-one base at this label. -/
abbrev cdxAstra25_partnerBase (p : S2BPuncIdx Sel) : Qv.Q.S.κ :=
  (Sel.partner p.1 p.2).1.1

private theorem partnerBase_finite (k : Qv.Q.S.κ) :
    {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = k}.Finite := by
  classical
  let J := {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
    S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))}
  let f : J → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun i => ⟨k,i⟩
  refine ((Set.finite_range f).biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_
  intro p hp
  have he : (Sel.partner p.1 p.2).1 ∈ Set.range f := by
    generalize h : (Sel.partner p.1 p.2).1 = y
    have hk : y.1 = k := h ▸ hp
    rcases y with ⟨l,i⟩
    change l = k at hk
    subst l
    exact ⟨i,rfl⟩
  exact mem_biUnion he rfl

/-- The must-separate pairs (old base caps versus a stage-one cap) are
already disjoint on every generic core, including at each selected hit. -/
theorem cdxAstra25_mustSeparate_cleared
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) :
    Disjoint (Set.range (G.C x).disc.core)
      (Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
  refine (G.core_disj x).mono_right ?_
  intro y hy
  exact Or.inr (mem_iUnion.mpr ⟨m,hy.imp_right Or.inr⟩)

/-- A transverse-surface chord on the old Whitney sheet has positive ambient
clearance from both separated base-cap families, the contraction necks and slabs. -/
theorem cdxAstra25_chord_clear_separator_room
    (k : Qv.Q.S.κ) {α ρ : ℝ} (hα₀ : 0 < α) (hα : α ≤ 1/200)
    (hρ₀ : 0 < ρ) (hρ : ρ ≤ α/8) (sgn : Bool)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv k sgn α ρ
      (extra05_abs_le_16_of_le hα₀ hα) hρ₀ (extra05_rho_le_32_of_le hα hρ))
    (z : ClosedD2) (hit : (Qv.Q.S.whitney k).core z = T.torusMap (torusChordMap 0)) :
    ∃ e > (0 : ℝ), Disjoint (Metric.ball (T.torusMap (torusChordMap 0)) e)
      (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    have hzero : euc2ProdToEuc4 ((0 : Euc 2),0) = 0 := euc2ProdToEuc4CLM.map_zero
    rw [← hzero]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have heq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift k sgn
      (extra05_abs_le_16_of_le hα₀ hα) hρ₀ (extra05_rho_le_32_of_le hα hρ)).torusMap :=
    funext T.torusMap_eq
  have hz : T.torusMap (torusChordMap 0) ∉
      ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
    intro h
    obtain ⟨m,hm | hm⟩ := mem_iUnion.mp h
    · exact Set.disjoint_left.mp (sep.hMA1_whitney m k) hm ⟨z,hit⟩
    · have hdual := SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m k
          (sep.M_B1 m) (sep.validMB1.hCollar m) sgn hα₀ hα hρ₀ hρ
          (sep.validMB1.hCoreDisjPar m k sgn hα₀ hα hρ₀ hρ).symm
      rw [heq] at hm
      exact Set.disjoint_left.mp hdual ⟨_,hmem,rfl⟩ hm
  obtain ⟨e,he,sub⟩ := Metric.mem_nhds_iff.mp ((s2b_isClosed_iUnion_MA1_exactDualCore sep).isOpen_compl.mem_nhds hz)
  exact ⟨e,he,Set.disjoint_left.mpr (fun _ h => sub h)⟩

/-- Reserve disjoint normal bands at every transverse surface before the separator
or the finite list of hits is chosen. Width at offset `a` is `a / 16`. -/
theorem cdxAstra25_reserve_transfer_bands
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1) (cutoff : Qv.Q.S.κ → ℝ)
    (hcut : ∀ k, 0 < cutoff k) :
    ∃ a : Qv.Q.S.κ → ℕ → ℝ, (∀ k i, 0 < a k i ∧ a k i ≤ 1/200 ∧ a k i ≤ cutoff k) ∧
      (∀ k i j, i < j → a k j + 2 * (a k j / 16) < a k i - 2 * (a k i / 16)) ∧
      ∀ (x : SwarmV5.SwarmStage1ParPunctureIdx S1) (i : ℕ),
        let k := S1.parTorusLabel x.1 x.2.1 x.2.2
        a k i + 2 * (a k i / 16) <
          S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2 := by
  classical
  let old (x : SwarmV5.SwarmStage1ParPunctureIdx S1) := S1.parTorusAlpha x.1 x.2.1 x.2.2
  let labels (k : Qv.Q.S.κ) := (S1.parTorus_finite_fiber k).toFinset
  let top (k : Qv.Q.S.κ) := if h : (labels k).Nonempty then
      min (1/200) ((labels k).inf' h old / 4) else (1/200 : ℝ)
  have htop (k) : 0 < top k ∧ top k ≤ 1/200 := by
    dsimp only [top]
    split_ifs with h
    · have hmin : 0 < (labels k).inf' h old := (Finset.lt_inf'_iff h).mpr
          (fun x _ => (hClear.1 x).1)
      exact ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩
    · norm_num
  let a (k) (i : ℕ) := min (top k) (cutoff k) * (1/2 : ℝ)^i
  have ha (k i) : 0 < a k i := mul_pos (lt_min (htop k).1 (hcut k)) (pow_pos (by norm_num) _)
  have hle (k i) : a k i ≤ min (top k) (cutoff k) := by
    exact mul_le_of_le_one_right (lt_min (htop k).1 (hcut k)).le (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨a,fun k i => ⟨ha k i,(hle k i).trans ((min_le_left _ _).trans (htop k).2),(hle k i).trans (min_le_right _ _)⟩,?_,?_⟩
  · intro k i j hij
    have hp := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      (show i+1 ≤ j by omega)
    rw [pow_succ] at hp
    have H := mul_le_mul_of_nonneg_left hp (lt_min (htop k).1 (hcut k)).le
    change a k j ≤ min (top k) (cutoff k) * ((1/2:ℝ)^i * (1/2)) at H
    have he : min (top k) (cutoff k) * ((1/2:ℝ)^i * (1/2)) = a k i / 2 := by dsimp only [a]; ring
    rw [he] at H
    linarith [ha k i]
  · intro x i
    dsimp only
    let k := S1.parTorusLabel x.1 x.2.1 x.2.2
    have hx : x ∈ labels k := (S1.parTorus_finite_fiber k).mem_toFinset.mpr rfl
    have hn : (labels k).Nonempty := ⟨x,hx⟩
    have ht : top k ≤ old x / 4 := by
      dsimp only [top]
      rw [dite_eq_left hn]
      exact (min_le_right _ _).trans (by linarith [Finset.inf'_le old hx])
    have hh := (hClear.1 x).2.2.1
    change S1.parTorusRho x.1 x.2.1 x.2.2 ≤ old x / 8 at hh
    change a k i + 2 * (a k i / 16) < old x - 2 * S1.parTorusRho x.1 x.2.1 x.2.2
    linarith [(hle k i).trans (min_le_left _ _), (show 0 < old x from (hClear.1 x).1)]

/-- Each selected cap-cap hit, including a self-hit or B–B hit, receives a different
embedded transverse-surface copy on its partner's base. The copy has its original
parametrized basis attachments, avoids all old inner cap framings and
separated exact dual cores, and misses the lifted model pieces of stage-one parallel tori. -/
theorem cdxAstra25_transfer_copies_at_partner_bases
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1) (cutoff : Qv.Q.S.κ → ℝ)
    (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel → ℝ)
      (ha : ∀ p, |α p| ≤ 1/16) (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p / 8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p, ∃ z : ClosedD2, ‖(z : Euc 2)‖ < Qv.Q.bandStart (cdxAstra25_partnerBase Sel p) ∧
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel p)).core z = (T p).torusMap (torusChordMap 0) ∧
        (∀ j : Fin (S1.C (cdxAstra25_partnerBase Sel p)).g,
          (S1.δ (cdxAstra25_partnerBase Sel p)).1 j < ‖z.1 - (S1.C (cdxAstra25_partnerBase Sel p)).u j‖) ∧
        (T p).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p) ∧
        IsManifoldTransverseAt 4
          (fun q : Euc 2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0))))
          (discCoreMap4D (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel p))) 0 z.1) ∧
      (∀ p k (j : PreparedCapIndex (Qv.Q.transverseSurface k)),
        Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
          (preparedCapFraming (Qv.Q.transverseSurface k) j ''
            {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1/2})) ∧
      (∀ p k, Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      ∀ p (x : SwarmV5.SwarmStage1ParPunctureIdx S1),
        let bds := S1.parTorus_bounds x.1 x.2.1 x.2.2
        Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
            (S1.parTorusSgn x.1 x.2.1 x.2.2) bds.1 bds.2.1 bds.2.2).torusMap ''
            swarmFullThickTorus4D) := by
  classical
  let lab := cdxAstra25_partnerBase Sel
  let F (k : Qv.Q.S.κ) := {p : S2BPuncIdx Sel // lab p = k}
  let (k : Qv.Q.S.κ) : Fintype (F k) := (partnerBase_finite Sel k).fintype
  let n (k : Qv.Q.S.κ) := Fintype.card (F k)
  let e (k : Qv.Q.S.κ) : F k ≃ Fin (n k) := Fintype.equivFin _
  let idx (p : S2BPuncIdx Sel) := e (lab p) ⟨p,rfl⟩
  let pack (p : S2BPuncIdx Sel) : Σ k, Fin (n k) := ⟨lab p,idx p⟩
  let unpack (a : Σ k, Fin (n k)) := ((e a.1).symm a.2).1
  have hpack : Injective pack := LeftInverse.injective (g := unpack)
    (fun p => by simp [unpack,pack,idx])
  choose x₀ aMax zOf hMax hMax200 hOrig hLo hBand hUnique hZero hHit using
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift
  choose exc hExc hExcAvoid using cdxAstra25_donor_hits_avoid_closed_excision S1
  obtain ⟨a,hnum,hsep,hold⟩ := cdxAstra25_reserve_transfer_bands hClear
    (fun k => min (cutoff k) (min (aMax k) (exc k)))
    (fun k => lt_min (hcut k) (lt_min (hMax k) (hExc k)))
  let α (k : Qv.Q.S.κ) (i : Fin (n k)) := a k i.val
  let w (k : Qv.Q.S.κ) (i : Fin (n k)) := α k i / 16
  have ha (k i) : |α k i| ≤ 1/16 := by
    rw [abs_of_pos (hnum k i.val).1]
    exact (hnum k i.val).2.1.trans (by norm_num)
  have hw (k i) : 0 < w k i := div_pos (hnum k i.val).1 (by norm_num)
  have hw' (k i) : w k i ≤ 1/32 := by dsimp [w,α]; linarith [(hnum k i.val).2.1]
  have hw8 (k i) : w k i ≤ α k i / 8 := by dsimp [w,α]; linarith [(hnum k i.val).1]
  let t (k i) := SwarmV5.swarmLiftParTorus Qv hLift k false (ha k i) (hw k i) (hw' k i)
  have hdesc (k) (i j : Fin (n k)) (hij : i < j) :
      Disjoint ((t k j).torusMap '' swarmFullThickTorus4D)
        ((t k i).torusMap '' swarmFullThickTorus4D) :=
    SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift k false false
      (hnum k j).1 (hnum k j).2.1 (hw k j) (hw8 k j)
      (hnum k i).1 (hnum k i).2.1 (hw k i) (hw8 k i) (hsep k i j hij)
  have hpw : Pairwise (fun u v : Σ k, Fin (n k) => Disjoint
      ((t u.1 u.2).torusMap '' swarmFullThickTorus4D) ((t v.1 v.2).torusMap '' swarmFullThickTorus4D)) := by
    rintro ⟨k,i⟩ ⟨l,j⟩ hne
    by_cases h : k = l
    · subst l
      have hij : i ≠ j := fun he => hne (he ▸ rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hdesc k i j hlt).symm
      · exact hdesc k j i hgt
    · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift h false false
        (ha k i) (hw k i) (hw' k i) (ha l j) (hw l j) (hw' l j)
  let T (p : S2BPuncIdx Sel) := t (lab p) (idx p)
  refine ⟨fun p => α (lab p) (idx p),fun p => w (lab p) (idx p),fun p => ha _ (idx p),
    fun p => hw _ (idx p),fun p => hw' _ (idx p),T,
    fun p => ⟨(hnum _ (idx p)).1,(hnum _ (idx p)).2.2.trans (min_le_left _ _),
      (hnum _ (idx p)).2.1,hw8 _ (idx p)⟩,
    fun _ _ h => hpw (hpack.ne h),?_,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨U,hU,hfin⟩ := hFull.cornerChart_lf z
    refine ⟨U,hU,(hfin.biUnion fun k _ => partnerBase_finite Sel k).subset ?_⟩
    rintro p ⟨_,⟨v,hv,rfl⟩,hUpt⟩
    refine mem_biUnion (x := lab p) ⟨_,?_,hUpt⟩ rfl
    rw [(T p).torusMap_eq]
    exact (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart (lab p)).scale_four.le
      ⟨_,Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (ha _ (idx p)) (hw _ (idx p)) (hw' _ (idx p)) hv),rfl⟩
  · intro p
    let k := lab p
    let i := idx p
    have hit := hHit k (α k i) ⟨(hnum k i).1,(hnum k i).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have transv := hit.2.2.2 (w k i) (hw k i) (hw' k i) (ha k i)
    have heq : (T p).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift k false
        (ha k i) (hw k i) (hw' k i)).torusMap := funext (T p).torusMap_eq
    have he : (Qv.Q.S.whitney k).core (zOf k (α k i)) = (T p).torusMap (torusChordMap 0) := by
      rw [heq]
      exact transv.1
    have hsmall : |α k i| ≤ exc k := (abs_of_pos (hnum k i).1).trans_le
      ((hnum k i).2.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hret := hExcAvoid k false (ha k i) (hw k i) (hw' k i) (T p) hsmall _ he
    refine ⟨zOf k (α k i),hit.1,he,hret,?_,?_⟩
    · let q : StandardHandle := (zOf k (α k i),⟨0,mem_closedBall_self zero_le_one⟩)
      exact ⟨handleToEuc4 q,⟨q,fun j => (hret j).le,rfl⟩,(S1.B.swarmF_core_eq S1.ρ k _).trans he⟩
    · rw [heq]
      exact transv.2
  · intro p k j
    have hbody : Disjoint (preparedCapFraming (Qv.Q.transverseSurface k) j ''
          {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1/2})
          (Qv.Q.transverseSurface (lab p)).body.thickening := by
      by_cases hk : k = lab p
      · subst k
        exact hFull.cap_inner_disj_own_body _ _
      · exact (Qv.cap_foreign_body_clear k _ hk j).mono_left (image_subset_range _ _)
    exact ((hbody.union_right ((Qv.cap_puncture_clear k (lab p) j).mono_left
      (image_subset_range _ _))).symm).mono_left (T p).subset_body_union_puncture
  · intro p k
    have heq : (T p).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift (lab p) false
        (ha _ (idx p)) (hw _ (idx p)) (hw' _ (idx p))).torusMap := funext (T p).torusMap_eq
    rw [heq]
    exact SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k (lab p)
      (sep.M_B1 k) (sep.validMB1.hCollar k) false
      (hnum _ (idx p)).1 (hnum _ (idx p)).2.1 (hw _ (idx p)) (hw8 _ (idx p))
      (sep.validMB1.hCoreDisjPar k (lab p) false (hnum _ (idx p)).1
        (hnum _ (idx p)).2.1 (hw _ (idx p)) (hw8 _ (idx p))).symm
  · intro p x
    let oldLab := S1.parTorusLabel x.1 x.2.1 x.2.2
    let sgn := S1.parTorusSgn x.1 x.2.1 x.2.2
    let bds := S1.parTorus_bounds x.1 x.2.1 x.2.2
    by_cases hk : oldLab = lab p
    · have H := hold x (idx p).val
      change a oldLab _ + 2*(a oldLab _/16) < _ at H
      rw [hk] at H
      have disj := SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift (lab p) false sgn
        (hnum _ (idx p)).1 (hnum _ (idx p)).2.1 (hw _ (idx p)) (hw8 _ (idx p))
        (hClear.1 x).1 (hClear.1 x).2.1 bds.2.1 (hClear.1 x).2.2.1 H
      dsimp only
      change Disjoint _ ((SwarmV5.swarmLiftParTorus Qv hLift oldLab sgn bds.1 bds.2.1 bds.2.2).torusMap '' _)
      rw [hk]
      exact disj
    · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift (Ne.symm hk) false sgn
        (ha _ (idx p)) (hw _ (idx p)) (hw' _ (idx p)) bds.1 bds.2.1 bds.2.2

#print axioms cdxAstra25_chord_clear_separator_room
#print axioms cdxAstra25_reserve_transfer_bands
#print axioms cdxAstra25_mustSeparate_cleared
#print axioms cdxAstra25_transfer_copies_at_partner_bases
end Poincare4DModern.Core
