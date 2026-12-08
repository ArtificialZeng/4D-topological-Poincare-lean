import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02C_SimultaneousSourceFlankCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D

/-!
The actual two-flank source family and the two banks of fully framed
exterior donor annuli can now be chosen compatibly: all source collars
are mutually disjoint, all exterior annuli are mutually disjoint, and
every exterior annulus misses every source collar. Their joint closed
obstacle misses both parked M1 core families. The exterior endpoint
coordinates are the torus-side and donor-pole coordinates from the
compiled 04D theorem. This does not assert a connector between those
coordinates and the original source coordinate rims.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ActualSelection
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

/-- On the original selected family and fixed two donor banks choose the
closed full-framed exterior annuli with the entire pre-surgery source
bank as their actual obstacle. No extra avoidance hypothesis about
the source bank is imposed: both needed Stage-1 clearances follow
from the existing generic selection. -/
theorem cdxSolUltra_sourceFlankBank_framedExterior_tubes
    (A₀ A₁ : S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hLF : LocallyFinite (fun p => (A₀ p).F '' cdx25B_annulus ∪ (A₁ p).F '' cdx25B_annulus))
    (hOld : ∀ p, Disjoint ((A₀ p).F '' cdx25B_annulus ∪ (A₁ p).F '' cdx25B_annulus)
      (s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪ s2bZcore sep (Sel.partner p.1 p.2).1))
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i) :
    let B (p : S2BPuncIdx Sel) := (A₀ p).F '' cdx25B_annulus ∪ (A₁ p).F '' cdx25B_annulus
    let Z := ⋃ p, B p
    ∃ A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) ∧
      (∀ i p, Disjoint ((A i).F '' cdx25B_annulus) (B p)) ∧
      IsClosed (Z ∪ ⋃ i, (A i).F '' cdx25B_annulus) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core)
        (Z ∪ ⋃ i, (A i).F '' cdx25B_annulus) ∧
        Disjoint (range (sep.M_B1 k).disc.core)
          (Z ∪ ⋃ i, (A i).F '' cdx25B_annulus)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ Z) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) := by
  intro B Z
  have hClosed : IsClosed Z := hLF.isClosed_iUnion fun p =>
    ((cdx25B_regular_annulus_compact (A₀ p)).union
      (cdx25B_regular_annulus_compact (A₁ p))).isClosed
  have hSt (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening Z := by
    apply disjoint_iUnion_right.mpr
    intro p
    exact (hOld p).symm.mono_left (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,h⟩)))))
  have hM1 (k : Qv.Q.S.κ) :
      Disjoint (range (sep.M_A1 k).disc.core) Z ∧ Disjoint (range (sep.M_B1 k).disc.core) Z := by
    have hD : Disjoint Z
        (range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
      apply disjoint_iUnion_left.mpr
      intro p
      exact (hOld p).mono_right (fun _ h => Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨k,h⟩))))
    exact ⟨(hD.mono_right subset_union_left).symm,
      (hD.mono_right (subset_union_right.trans subset_union_right)).symm⟩
  have hB (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z := by
    apply (hSt k).mono_left
    rw [S1.stage1_thickening_eq]
    exact subset_union_left
  have hT (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (_ : S1.isParTorus k j) :
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z := by
    apply (hSt k).mono_left
    rw [S1.stage1_thickening_eq]
    exact (subset_iUnion (fun j => (S1.t k).torusMap j '' modelPuncturedTorus4D) j).trans subset_union_right
  obtain ⟨A,hPair,hALF,hBody,hAll⟩ :=
    sub24Prot_04D_assigned_framed_disjoint_exterior_tubes R hCar hClear H flipW ρ_cap hρcap
      hClosed hB hT
  have hD (i : Bool × S2BPuncIdx Sel) : Disjoint ((A i).F '' cdx25B_annulus)
      ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
       cdxAstraV3B_donorTubeObstacle sep ∪ Z) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := hAll i
    exact hD
  have hUnionCl : IsClosed (⋃ i, (A i).F '' cdx25B_annulus) :=
    hALF.isClosed_iUnion fun i => (cdx25B_regular_annulus_compact (A i)).isClosed
  refine ⟨A,hPair,hALF,hBody,?_,hClosed.union hUnionCl,?_,hAll⟩
  · intro i p
    exact (hD i).mono_right (fun _ h => Or.inr (mem_iUnion.mpr ⟨p,h⟩))
  · intro k
    have hM := hM1 k
    refine ⟨hM.1.union_right (disjoint_iUnion_right.mpr fun i => ?_),
      hM.2.union_right (disjoint_iUnion_right.mpr fun i => ?_)⟩
    · exact (hD i).symm.mono_left (fun _ h => Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨k,Or.inl h⟩))))
    · exact (hD i).symm.mono_left (fun _ h => Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨k,Or.inr h⟩))))

end ActualSelection
#print axioms cdxSolUltra_sourceFlankBank_framedExterior_tubes
end Poincare4DModern.Core
