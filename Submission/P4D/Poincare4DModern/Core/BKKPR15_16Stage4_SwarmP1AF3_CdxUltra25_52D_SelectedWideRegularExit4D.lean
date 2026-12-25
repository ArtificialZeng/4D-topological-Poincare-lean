import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The continuous selected meridian exit is exactly the regular
four-dimensional annular exit. Consequently the entire positive-time
annulus (including its full incoming seam) clears the actual carrier
obstacle, not only the ideal closed shell. No closed local-fill ball
clearance is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private mer39Scale mer39PreApply from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D

/-- The raw annular model, on every framed annular slice, coincides
with the positive-time radial exit (not just at the two endpoints). -/
theorem cdxUltra25_regularExit_slice {d s : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/16)
    (hs : 1 ≤ s) (hs' : s ≤ 3/2) (q : attachingRegion) :
    cdxUltra25_meridianExitAnnulusModel d
      (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
    cdxUltra25_wideExitRawFramed d (⟨3-2*s,by constructor <;> linarith⟩,q) := by
  have hu := mem_sphere_zero_iff_norm.mp q.2
  unfold cdxUltra25_meridianExitAnnulusModel
  change extBasisModel4D true ((collarLinMap (3*d) ∘ mer39Scale (2/3))
    (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))) = _
  rw [mer39PreApply d s (by linarith) _ _ hu]
  unfold extBasisModel4D cdxUltra25_wideExitRawFramed
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only [Prod.fst,Prod.snd]
  simp only [↓reduceIte]
  let u := q.1.1.1
  let w := q.1.2.1
  let R := 1+d*(2*s-3)
  change torusThickMap (rotAngle2D (w 0/8) torusAntiE0)
    (‖R • u‖⁻¹ • (R • u))
    ((2-‖R • u‖) • rotAngle2D (w 1/8) torusAntiE0) =
    torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u
      ((1+(3-2*s)*d) • rotAngle2D ((1/8:ℝ)*w 1) torusAntiE0)
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [mul_nonneg hd (show 0 ≤ s-1 by linarith)]
  have hn : ‖R • u‖ = R := by
    rw [norm_smul,Real.norm_of_nonneg hR.le,show ‖u‖ = 1 from hu,mul_one]
  rw [hn,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  dsimp [R]
  congr 1 <;> congr 1 <;> ring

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
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- A regular full-framed exit on the actual wide body. The open annular
carrier avoids the entire literal direct-child obstacle and the full
annulus avoids the fixed obstacle bundle, with both native budgets.
The inner framed seam is in a specified open room for the next gluing. -/
theorem cdxUltra25_selected_regular_meridianExit
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    let Z := cdxUltra25_directChildCarrierObs B x
    ∃ (d : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1/16 ∧
      A.F = F ∘ cdxUltra25_meridianExitAnnulusModel d ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
      Disjoint (A.F '' cdx25B_openAnnulus) Z ∧
      Disjoint (A.F '' cdx25B_annulus)
        (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
          cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (A.F '' cdx25B_annulus) ∧
      ∃ U : Set M, IsOpen U ∧ Disjoint U Z ∧
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) ∈ U) := by
  intro p t F Z
  obtain ⟨d,hd,hd',H,hInj,hH,h0,hbody,hwall,hstage,hloc,hown,hfor,hcent,hcres,hsm,hsm'⟩ :=
    cdxUltra25_direct_wide_meridian_collar B x j
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOut,hIn,hOpen,hClear,hSmall,hSmall'⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let A : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU
    hSub := hSub
    hcd := hcd
    hbij := hbij
    hinj := hinj.mono hSub }
  have hAvoid : Disjoint (A.F '' cdx25B_openAnnulus) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hzbad
    let s := ‖(euc4ToEuc2Prod z).1‖
    have hs : 1 ≤ s := hz.1
    have hs' : s < 3/2 := hz.2.1
    obtain ⟨q,hq⟩ := cdx25B2_at_radius s (by linarith) (rfl : ‖(euc4ToEuc2Prod z).1‖ = s) hz.2.2
    let u : unitInterval × attachingRegion := (⟨3-2*s,by constructor <;> linarith⟩,q)
    have hu : 0 < (u.1 : ℝ) := by dsimp [u]; linarith
    have heq : A.F z = H u := by
      change F (cdxUltra25_meridianExitAnnulusModel d z) = H u
      rw [hH,hq,cdxUltra25_regularExit_slice hd.le hd' hs hs'.le]
    rw [heq] at hzbad
    change H u ∈ cdxUltra25_directChildCarrierObs B x at hzbad
    unfold cdxUltra25_directChildCarrierObs at hzbad
    rcases hzbad with ((((hb|ht)|hl)|hc)|hf)
    · exact hbody u hu hb
    · obtain ⟨l,hl⟩ := mem_iUnion.mp ht
      exact Set.disjoint_left.mp (hstage l) ⟨u,rfl⟩ hl
    · exact Set.disjoint_left.mp hloc ⟨u,rfl⟩ hl
    · exact Set.disjoint_left.mp hown ⟨u,rfl⟩ hc
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hf
      exact Set.disjoint_left.mp (hfor l.1 l.2) ⟨u,rfl⟩ hl
  refine ⟨d,A,hd,hd',rfl,hOut,hIn,hAvoid,hClear,hSmall,Zᶜ,?_,?_,?_⟩
  · exact (cdxUltra25_directChildCarrierObs_isClosed B x).isOpen_compl
  · exact Set.disjoint_left.mpr fun y hy => hy
  · intro q
    apply Set.disjoint_left.mp hAvoid
    refine ⟨handleToEuc4 q.1,?_,rfl⟩
    change 1 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ ∧
      ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ < 3/2 ∧
      ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ ≤ 1
    unfold handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
    exact ⟨le_rfl,by norm_num,mem_closedBall_zero_iff.mp q.1.2.2⟩

#print axioms cdxUltra25_regularExit_slice
#print axioms cdxUltra25_selected_regular_meridianExit
end Poincare4DModern.Core
