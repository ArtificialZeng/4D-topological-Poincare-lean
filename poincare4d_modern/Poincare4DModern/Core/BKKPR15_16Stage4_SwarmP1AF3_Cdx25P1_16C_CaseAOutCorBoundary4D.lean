import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16B_CaseAParentEntry4D

/-! The parent-entry threshold is chosen before the Stage-2 shell family.
It is indexed by Stage-1 tori, so it is compatible with the shared
global-plan expansion ceiling. The entire OutCor boundary-containment
field follows for a matching Case-A corrected body. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

theorem cdx25p1_targetLabel_eq_of_torusIdx_eq
    {y z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : s2bParBranchTorusIdx y = s2bParBranchTorusIdx z) :
    r2bChildATargetLabel sep y = r2bChildATargetLabel sep z := by
  exact congrArg (fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
    S1.parTorusLabel t.1 t.2.1 t.2.2) h

include G in
/-- All tori have a positive shell-expansion ceiling that implies
containment of both entire corrected longitude attaching maps in the
opposite cap, uniformly over admissible small angular parameters. -/
theorem cdx25p1_caseA_bA_parent_ceiling
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1) :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ t, 0 < a t) ∧
      ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, y.2.1.isRight = false →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
          S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
          |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 →
          ε_s < a (s2bParBranchTorusIdx y) → ∀ sgn : Bool,
          let t := s2bParBranchTorusIdx y
          let T := (S1.t t.1).torusMap t.2.1
          let Mopp := r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight
          (∀ q : attachingRegion,
            T (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) ∈
              Set.range Mopp.disc.framing) ∧
          (∀ q : attachingRegion,
            T (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) ∈
              Set.range Mopp.disc.framing) := by
  let z (t : SwarmV5.SwarmStage1ParPunctureIdx S1) := s2bBranchOfTor sep.hG_eq t true
  have hZ (t) : (z t).2.1.isRight = true := s2bBranchOfTor_isRight sep.hG_eq t true
  have hSpec (t) := cdx25p1_caseA_parent_entry (G := G) V (z t) (hZ t)
  choose a ha hEntry using hSpec
  refine ⟨a,ha,?_⟩
  intro y hy τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall sgn
  let t := s2bParBranchTorusIdx y
  have ht : s2bParBranchTorusIdx (z t) = t :=
    s2bParBranchTorusIdx_branchOfTor sep.hG_eq t true
  have hl : r2bChildATargetLabel sep (z t) = r2bChildATargetLabel sep y :=
    cdx25p1_targetLabel_eq_of_torusIdx_eq ht
  obtain ⟨E,_,_,hIn,hBdy,_⟩ := hEntry t hp hτ hφ hs hsmall sgn
  have hNorm (q : attachingRegion) :
      (29/32 : ℝ) ≤ ‖euc4FstCLM (handleToEuc4 q.1)‖ ∧
      ‖euc4FstCLM (handleToEuc4 q.1)‖ ≤ 1 ∧ ‖euc4SndCLM (handleToEuc4 q.1)‖ ≤ 1 := by
    change (29/32 : ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]
    exact ⟨by norm_num, le_rfl, mem_closedBall_zero_iff.mp q.1.2.2⟩
  dsimp only
  simp only [r2bChildAMOppCap_range_eq, hy, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro q
  · have h := hIn (handleToEuc4 q.1) (hNorm q)
    rw [(hBdy q).1, ht, hl] at h
    exact h
  · have h := hIn (handleToEuc4 q.1) (hNorm q)
    rw [(hBdy q).2, ht, hl] at h
    exact h

/-- Exact OutCor containment field for a matching selected Case-A
body. Either corrected shell variant is permitted at each puncture.
The boundary formula is on the full attaching region, not just its
core. -/
theorem cdx25p1_exists_caseA_OutCor_boundary_ceiling
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1) :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ t, 0 < a t) ∧
      ∀ Body : Extra05ESub25BodyData G,
      (∀ x (j : Fin (Body.branch x).genus),
        let y := (Body.branch x).target j
        let t := s2bParBranchTorusIdx y
        y.2.1.isRight = false ∧
        ∃ (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn wide : Bool),
          S2BShellParams τ φ s ε_s ε_t0 ε_t1 ∧
          |τ| ≤ 1/32 ∧ |φ| ≤ 1/64 ∧ |s| ≤ 1/64 ∧ ε_s < a t ∧
          ∀ q : attachingRegion,
            ((Body.branch x).bA j).map q =
              (S1.t t.1).torusMap t.2.1
                (if wide then cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)
                  else cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q))) →
      ∀ x (j : Fin (Body.branch x).genus),
        let y := (Body.branch x).target j
        Set.range ((Body.branch x).bA j).map ⊆
          Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing := by
  obtain ⟨a,ha,hA⟩ := cdx25p1_caseA_bA_parent_ceiling (G := G) V
  refine ⟨a,ha,?_⟩
  intro Body hBody x j
  obtain ⟨hy,τ,φ,s,ε_s,ε_t0,ε_t1,sgn,wide,hp,hτ,hφ,hs,hsmall,hBdy⟩ := hBody x j
  obtain ⟨hB,hW⟩ := hA ((Body.branch x).target j) hy hp hτ hφ hs hsmall sgn
  dsimp only
  rintro _ ⟨q,rfl⟩
  rw [hBdy q]
  cases wide
  · exact hB q
  · exact hW q

#print axioms cdx25p1_targetLabel_eq_of_torusIdx_eq
#print axioms cdx25p1_caseA_bA_parent_ceiling
#print axioms cdx25p1_exists_caseA_OutCor_boundary_ceiling
end Poincare4DModern.Core
