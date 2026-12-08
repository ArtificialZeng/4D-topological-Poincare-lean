import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_78_ActualDistinctDonorAssignment4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D

/-! A countable bank of donor copies is chosen *before* the Stage-1
surface, not after counting its cap intersections. On any actual
selector for the subsequently separated caps, each crossing is assigned
its own retained donor. Distinct-sheet deletion and pole transport are
realized on these very copies. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Reserve all donor copies before the Stage-1 output. For every legal
separator and actual generic puncture selection on that chosen Stage-1
output, assign the selected crossings distinct reserved slots, whose
thickened punctured tori genuinely clear the entire Stage-1 body and
the frozen exact B-dual core. The marked point of each distinct-sheet
crossing is then carried to its assigned donor's transverse pole, with
exact deletion and all other pairwise core intersections retained.

This constructs the point transfers individually; simultaneous global
surgery of the branch bodies and their top caps is still a separate step. -/
theorem cdxUltra25B_prestage_reserved_distinct_hit_transfers
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (α w : Qv.Q.S.κ → ℕ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1/16) (hw : ∀ l i, 0 < w l i)
      (hw' : ∀ l i, w l i ≤ 1/32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l i)
        (ha l i) (hw l i) (hw' l i))
      (E : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      let F := fun p : Qv.Q.S.κ × ℕ => (T p.1 p.2).torusMap ∘ torusNormalScale (1/2)
      let D := fun p => F p '' modelPuncturedTorus4D
      (∀ i, 0 < E i ∧ E i ≤ ε i) ∧
      V0Stage1ClearV3_ClosedLoc E (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1 ∧
      ∀ {oc : Sub24OutwardCaps Qv hLift} (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
        (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
        (Sel : Extra05EPunctureSelection G),
        ∃ slot : S2BPuncIdx Sel → ℕ,
          let lab := cdxAstra25_partnerBase Sel
          let key := fun p => (lab p,slot p)
          Injective key ∧
          Pairwise (Disjoint on fun p => D (key p)) ∧ LocallyFinite (fun p => D (key p)) ∧
          (∀ p k, Disjoint (D (key p)) (S1.T k).stage.toThickened.thickening ∧
            Disjoint (D (key p)) (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
          (∀ p, Disjoint (D (key p)) (v0AllCapBdy Qv) ∧
            HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D (key p)) ∧
            ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
              ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F (key p)) U ∧
              (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (key p) z) ∘ F (key p)) z)) ∧
              InjOn (F (key p)) modelPuncturedTorus4D) ∧
          ∀ p, let y := (Sel.partner p.1 p.2).1
            let e := (T (lab p) (slot p)).torusMap (torusChordMap 0)
            ∃ z : ClosedD2,
              (Qv.Q.S.whitney y.1).core z = e ∧ (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1 ∧
              (∀ j, (S1.δ y.1).1 j < ‖z.1 - (S1.C y.1).u j‖) ∧
              e ∈ S1.B.swarmRetainedBase S1.ρ y.1 ∧
              IsManifoldTransverseAt 4
                (fun q : Euc2 => (T (lab p) (slot p)).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
                (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1 ∧
              (p.1 ≠ y → ∃ C' : SmoothCap4D (s2bParBdry p.1),
                C'.disc.core p.2.1 = e ∧
                (∀ q : attachingRegion, C'.disc.framing q.1 = (G.C p.1).disc.framing q.1) ∧
                Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
                  (Set.range (G.C p.1).disc.core ∩ Set.range (G.C y).disc.core) \
                    {(G.C p.1).disc.core p.2.1} ∧
                (∀ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, w ≠ p.1 → w ≠ y →
                  Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
                    Set.range (G.C p.1).disc.core ∩ Set.range (G.C w).disc.core) ∧
                ∀ k, Disjoint (Set.range C'.disc.core)
                  (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  classical
  obtain ⟨α,w,ha,hw,hw',T,E,hE,_,_,_,hpw,_,hlf,hReg,⟨S1,hClear⟩,hLater⟩ :=
    cdxUltra25B_reserve_countable_before_stage1 hFull ε hε Z hZcl hZwhit hZcol
  obtain ⟨hStage,hPole,hDual⟩ := hLater S1 hClear
  refine ⟨α,w,ha,hw,hw',T,E,S1,hE,hClear,?_⟩
  intro oc sep G Sel
  let lab := cdxAstra25_partnerBase Sel
  let Fiber (k : Qv.Q.S.κ) := {p : S2BPuncIdx Sel // lab p = k}
  have hfin (k : Qv.Q.S.κ) : {p : S2BPuncIdx Sel | lab p = k}.Finite := partnerBase_finite Sel k
  let (k : Qv.Q.S.κ) : Fintype (Fiber k) := (hfin k).fintype
  let n (k : Qv.Q.S.κ) := Fintype.card (Fiber k)
  let equiv (k : Qv.Q.S.κ) : Fiber k ≃ Fin (n k) := Fintype.equivFin _
  let idx (p : S2BPuncIdx Sel) := equiv (lab p) ⟨p,rfl⟩
  let pack (p : S2BPuncIdx Sel) : Σ k, Fin (n k) := ⟨lab p,idx p⟩
  let unpack (a : Σ k, Fin (n k)) := ((equiv a.1).symm a.2).1
  have hpack : Injective pack := LeftInverse.injective (g := unpack)
    (fun p => by simp [unpack,pack,idx])
  let g (a : Σ k, Fin (n k)) : Qv.Q.S.κ × ℕ := (a.1,a.2.val)
  have hg : Injective g := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    have hk : k = l := congrArg Prod.fst h
    subst l
    exact congrArg (Sigma.mk k) (Fin.ext (congrArg Prod.snd h))
  let slot (p : S2BPuncIdx Sel) := (idx p).val
  have hinj : Injective (fun p => (lab p,slot p)) := hg.comp hpack
  refine ⟨slot,hinj,fun p q hne => hpw (hinj.ne hne),hlf lab slot hfin,
    fun p k => ⟨hStage (lab p,slot p) k,hDual sep (lab p,slot p) k⟩,
    fun p => hReg (lab p,slot p),?_⟩
  intro p y e
  obtain ⟨z,_,hr,hz,hoff,hret,htr⟩ := hPole (lab p,slot p)
  refine ⟨z,hz,hoff,hr,hret,htr,?_⟩
  intro hxy
  have hh := cdxUltra25B_transfer_actual_distinct_hit_to_retained_point Sel p.1 p.2 hxy z
    (fun i => (hr i).le) hoff
  change ∃ C' : SmoothCap4D (s2bParBdry p.1), C'.disc.core p.2.1 = (Qv.Q.S.whitney y.1).core z ∧ _ at hh
  rw [hz] at hh
  exact hh

#print axioms cdxUltra25B_prestage_reserved_distinct_hit_transfers
end Poincare4DModern.Core
