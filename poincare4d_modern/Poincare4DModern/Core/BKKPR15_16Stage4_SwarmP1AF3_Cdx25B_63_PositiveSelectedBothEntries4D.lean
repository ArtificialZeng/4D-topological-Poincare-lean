import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_49_WideRegularExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-! Positive puncture witness on the actual selected wide family:
the longitude outer entry and full meridian departure are constructed
on the identical body, from a legal Case-A input with a specified
puncture. This does not assert the unconstructed inner longitude
taper or the complete meridian cap. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
theorem cdx25B_positive_wide_both_entries
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : V0Stage1ClearV3 ε Z S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ (lo : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN) (j : Fin (B.branch p.1).g),
      (B.branch p.1).puncEquiv j = p.2 ∧ 0 < (B.branch p.1).g ∧
      (∀ y, 3/4 ≤ lo y ∧ lo y < 1) ∧ OutCorTightShellBounds W.old ∧
      (let q : S2BPuncIdx Sel := ⟨p.1,(B.branch p.1).puncEquiv j⟩
       let y := (Sel.partner q.1 q.2).1
       let tr := cdxAstra25_oppositeTransition (G := G) V y
       let τ := W.old.τ_star q
       let φ := W.old.φ_star q
       let s := W.old.s_star q
       let e := W.old.ε_s q
       let u := W.old.ε_t0 q
       let v := W.old.ε_t1 q
       let sign := (GN.glued q).sgnV1
       ∃ E : R2BChildAEntryBundle (isB := y.2.1.isRight) tr τ φ s e u v sign
           (lo y) ((1 + lo y) / 2) 1,
         let F := r2b_09b_straightEntryMap tr τ φ s e u v sign E.c_Lam
         let f := (G.C (s2bOppBranch y)).disc.extMap ∘ F
         e + 3 * u < Classical.choose (cdxAstra25_exists_outer_entry_clear_threshold
           (isB := y.2.1.isRight) tr) ∧
         (∀ a : attachingRegion, f (handleToEuc4 a.1) = ((B.branch p.1).bA j).map a) ∧
         ∃ a : ℝ, 59/64 ≤ a ∧ a < 1 ∧
           ∀ z : Euc4, a ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
             f z ∉ ⋃ b, (B.branch b).bodyEnv) ∧
      (∃ A : Cdx25B2RegularAnnulus M,
        (∀ a : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • a.1.1.1,a.1.2.1)) =
          ((B.branch p.1).bB j).map a) ∧
        Disjoint (A.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B p.1) ∧
        Disjoint (A.F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (A.F '' cdx25B_annulus)) := by
  obtain ⟨lo,ρ,V,W,GN,B,hlo,hTight,hEntries⟩ :=
    cdxAstra25_exists_wideBody_with_clear_straight_tails hFull hCr hClear hCase
      (fun _ => (3/4:ℝ)) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
  let j := (B.branch p.1).puncEquiv.symm p.2
  have hj : (B.branch p.1).puncEquiv j = p.2 := Equiv.apply_symm_apply _ _
  refine ⟨lo,ρ,V,W,GN,B,j,hj,Nat.zero_lt_of_lt j.2,hlo,hTight,hEntries p.1 j,?_⟩
  obtain ⟨d,hd,hd',hU,hSub,hcd,hbij,hinj,hIn,hOut,hCar,hExact,hSmall⟩ :=
    cdx25B_wide_regular_exit B p.1 j
  let A : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := cdxUltra25_widePlanTEnd W.old ⟨p.1,(B.branch p.1).puncEquiv j⟩
      (GN.glued ⟨p.1,(B.branch p.1).puncEquiv j⟩).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU
    hSub := hSub
    hcd := hcd
    hbij := hbij
    hinj := hinj.mono hSub }
  exact ⟨A,hOut,hCar,hExact,hSmall⟩

end Pointwise
#print axioms cdx25B_positive_wide_both_entries
end Poincare4DModern.Core
