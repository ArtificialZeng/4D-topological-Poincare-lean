import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_13_ActualWallCenterAndTwoFlanks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_14_KeptBaseFamily4D

/-! Thin the actual three-site transferred caps along with their original
generic family. The closed complement of all movement discs retains an embedded,
pairwise-disjoint framing family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private abbrev Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The base parameters outside the three open movement discs for each crossing. -/
def cdxAstraV3B_keptAfterTransfers (Sel : Extra05EPunctureSelection G)
    (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
    (x : Idx (sep := sep)) : Set ClosedD2 :=
  {z | ∀ (u : Sel.P x) (b : Option Bool), s ⟨x,u⟩ / 4 ≤ ‖z.1 - (w ⟨x,u⟩ b).1‖}

/-- Both donor-pole transfers and the prescribed wall value survive simultaneous
normal thinning. On the kept part the transferred frames are embedded, miss
the prepared obstacles, and are mutually disjoint. -/
theorem cdxAstraV3B_kept_frames_after_three_transfers
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ e₀ cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    let target (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (e₀ p) (WithLp.toLp 2 ![1,0,0,0])
    ∃ (C : ∀ x : Idx (sep := sep), SmoothCap4D (s2bParBdry x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2),
      let kept := cdxAstraV3B_keptAfterTransfers Sel s w
      let B (x : Idx (sep := sep)) := (C x).disc.framing '' {q : StandardHandle | q.1 ∈ kept x}
      let O (x : Idx (sep := sep)) := (C x).disc.framing ''
        {q : StandardHandle | q.1.1 ∈ OpenD2 ∧ q.1 ∈ kept x}
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = target p) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {q : StandardHandle | q.1 ∈ kept x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) ((S1.T x.1).stage.toThickened.thickening ∪ v0Stage4Obs Qv)) ∧
      (∀ x m, Disjoint (B x) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) ∪
        range (sep.M_A1 m).disc.core ∪ ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))) ∧
      (∀ x, Disjoint (B x) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) := by
  classical
  intro target
  obtain ⟨A,s,w,hs,hw,hwall,_,_,_,hpole,hagree,_,_,hDiam,hLF,_⟩ :=
    cdxSolV3B_actual_wallCenter_and_twoFlank_transfers hFull.cornerChart_imgBall_pairwise_disjoint
      D R θ₀ e₀ cut hcut
  let kept := cdxAstraV3B_keptAfterTransfers Sel s w
  have hClosed (x) : IsClosed (kept x) := by
    have he : kept x = ⋂ (u : Sel.P x) (b : Option Bool),
        {z : ClosedD2 | s ⟨x,u⟩ / 4 ≤ ‖z.1 - (w ⟨x,u⟩ b).1‖} := by
      ext z
      simp [kept,cdxAstraV3B_keptAfterTransfers]
    rw [he]
    exact isClosed_iInter fun u => isClosed_iInter fun b =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hOff (x) (u : ClosedD2) (hu : u ∈ kept x) : u ∉ Sel.P x := by
    intro hm
    let p : S2BPuncIdx Sel := ⟨x,u,hm⟩
    have h := hu ⟨u,hm⟩ none
    change s p / 4 ≤ ‖u.1 - (w p none).1‖ at h
    rw [(hw p).1,sub_self,norm_zero] at h
    linarith [(hs p).1]
  obtain ⟨U,hpw,hThin⟩ := cdxUltra25_thin_kept_base_family hFull probe hClear Sel hExt kept hClosed hOff
  choose t a ht ht' ha ha' hT using fun x => (hThin x).2
  let C x := (A x).thinNormal (ha x) (ha' x) (ht x) (ht' x)
  let E x := (G.C x).thinNormal (ha x) (ha' x) (ht x) (ht' x)
  have hOrig (x) := hT x (ha x) (ha' x) (ht x) (ht' x) le_rfl le_rfl
  have heq (x) (q : StandardHandle) (hq : q.1 ∈ kept x) :
      (C x).disc.framing q = (E x).disc.framing q := by
    let f := thinNormalScale (a x) (t x) ‖q.1.1‖
    have h0 : 0 ≤ f := (ha x).le.trans (thinNormalScale_bounds (ha' x) _).1
    have h1 : f ≤ 1 := (thinNormalScale_bounds (ha' x) _).2
    let v : ClosedD2 := ⟨f • q.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_right h0 (mem_closedBall_zero_iff.mp q.2.2)).trans h1)⟩
    exact hagree x (q.1,v) hq
  let B x := (C x).disc.framing '' {q : StandardHandle | q.1 ∈ kept x}
  let O x := (C x).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2 ∧ q.1 ∈ kept x}
  have hBeq (x) : B x = (E x).disc.framing '' {q : StandardHandle | q.1 ∈ kept x} :=
    image_congr (fun q hq => heq x q hq)
  have hOeq (x) : O x = (E x).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2 ∧ q.1 ∈ kept x} :=
    image_congr (fun q hq => heq x q hq.2)
  have hext (x) : EqOn (C x).disc.extMap (E x).disc.extMap
      (handleToEuc4 '' {q : StandardHandle | q.1 ∈ kept x}) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [(C x).disc.extMap_eq,(E x).disc.extMap_eq,heq x q hq]
  have hCore (x) := (A x).thinNormal_core_eq (ha x) (ha' x) (ht x) (ht' x)
  have hsub (x) := (A x).thinNormal_range_subset (ha x) (ha' x) (ht x) (ht' x)
  have hBLF : LocallyFinite B := G.lf.subset fun x => (hBeq x) ▸
    (image_subset_range _ _).trans (hOrig x).1
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  refine ⟨C,s,w,hs,hw,(fun p => (hCore p.1 p.2.1).trans (hwall p)),
    (fun p b => (hCore p.1 (w p (some b))).trans (hpole p b)),?_,?_,hBLF,
    hBLF.isClosed_iUnion (fun x => (((hClosed x).preimage continuous_fst).isCompact.image
      (C x).disc.framing.continuous).isClosed),?_,?_,?_,
    (fun x => (hDiam x).mono (hsub x)),hLF.subset hsub⟩
  · intro x y hy z hz he
    apply (hOrig x).2.1 hy hz
    exact ((hext x hy).symm.trans he).trans (hext x hz)
  · intro x y hxy
    change Disjoint (B x) (B y)
    rw [hBeq,hBeq]
    exact (hpw hxy).mono (hOrig x).2.2.1 (hOrig y).2.2.1
  · intro x
    change Disjoint (O x) _
    rw [hOeq]
    exact (hOrig x).2.2.2.1.union_right (hOrig x).2.2.2.2.1
  · intro x m
    change Disjoint (B x) _
    rw [hBeq]
    exact (((hOrig x).2.2.2.2.2.1 m).union_right ((hOrig x).2.2.2.2.2.2.1 m)).union_right
      ((hOrig x).2.2.2.2.2.2.2.1 m)
  · intro x
    change Disjoint (B x) _
    rw [hBeq]
    exact (hOrig x).2.2.2.2.2.2.2.2

#print axioms cdxAstraV3B_kept_frames_after_three_transfers
end Poincare4DModern.Core
