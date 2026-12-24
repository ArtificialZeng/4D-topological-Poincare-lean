import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_BumpedLongitudeEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer corrected Case-A collar entry to the actual opposite Round-1
cap via the generic B-side collar equality. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

theorem cdx25p1_generic_B_outer_in_parent
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    (z : Euc4) (hr : max (G.r_col y) (1/2 : ℝ) ≤ ‖euc4FstCLM z‖)
    (h₁ : ‖euc4FstCLM z‖ ≤ 1) (h₂ : ‖euc4SndCLM z‖ ≤ 1) :
    (G.C y).disc.extMap z ∈ Set.range (sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing := by
  let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h₁⟩,
    ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h₂⟩)
  have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  have hCol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G y p
    ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr)
  rw [← hp, (G.C y).disc.extMap_eq, hCol]
  simp only [hy, ↓reduceIte]
  exact (sep.M_B1 (r2bChildATargetLabel sep y)).swarmParSubCap_range_subset _ _ _ _ ⟨p,rfl⟩

/-- A single positive expansion ceiling for every longitude attachment on
the actual chosen Stage-1 B-side branch. Gives the exact parent-cap
containment of both corrected shell variants and the full entry itself. -/
theorem cdx25p1_caseA_parent_entry
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true) :
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    let Mopp := sep.M_B1 (r2bChildATargetLabel sep y)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 →
        ε_s < δ → ∀ sgn : Bool,
        ∃ E : Euc4 → Euc4,
          let K_ent : Set Euc4 :=
            {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U : Set Euc4, IsOpen U ∧ K_ent ⊆ U ∧ ContDiffOn ℝ ∞ E U) ∧
          (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
          (∀ z ∈ K_ent, (G.C y).disc.extMap (E z) ∈ Set.range Mopp.disc.framing) ∧
          (∀ q : attachingRegion,
            (G.C y).disc.extMap (E (handleToEuc4 q.1)) =
              T (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) ∧
            (G.C y).disc.extMap (E (handleToEuc4 q.1)) =
              T (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q))) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
            (G.C y).disc.extMap (E z) ∉ T '' (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn ''
              swarmFullThickTorus4D ∩ V.V_inj t) ∧
            (G.C y).disc.extMap (E z) ∉ T '' (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn ''
              swarmFullThickTorus4D ∩ V.V_inj t)) := by
  dsimp only
  let t := s2bParBranchTorusIdx y
  let T := (S1.t t.1).torusMap t.2.1
  let r_lo := max (G.r_col y) (1/2 : ℝ)
  have hrlo0 : 1/2 ≤ r_lo := le_max_right _ _
  have hrlo1 : r_lo < 1 := max_lt (G.hr_col y).2 (by norm_num)
  obtain ⟨tr0⟩ := s2b_exists_parBranch_collarTransition G V y
  let tr : S2BCollarTransition T (V.V_inj t) (G.C y) true := hy ▸ tr0
  obtain ⟨δ,c,hδ,_,_,_,hE⟩ := cdx25p1_exists_corrected_caseA_entry tr hrlo0 hrlo1
  refine ⟨δ/2, by positivity, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall sgn
  have hsmall' : ε_s + 3 * ε_t0 < δ := by
    linarith [hp.hεt0_le.trans hp.hεt1_le]
  let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c
  obtain ⟨hSmooth,hBdy,hBij,hIn,hOut⟩ := hE hp hτ hφ hs hsmall' sgn
  refine ⟨E,hSmooth,hBij,?_,hBdy,?_⟩
  · intro z hz
    obtain ⟨_,hr,h₁,h₂,_⟩ := hIn z hz
    exact cdx25p1_generic_B_outer_in_parent y hy (E z) hr.le h₁.le (h₂.le.trans (by norm_num))
  · intro z hz hz1
    have hW := (hIn z hz).1
    have hV := tr.hV_sub_inj (tr.hH_mapsTo hW)
    have hEq := tr.hGH (E z) hW
    constructor
    · rintro ⟨w,⟨hw,hVin⟩,he⟩
      have he' : w = tr.H (E z) := V.hVinj_inj t hVin hV (he.trans hEq.symm)
      exact (hOut z hz hz1).1 (he' ▸ hw)
    · rintro ⟨w,⟨hw,hVin⟩,he⟩
      have he' : w = tr.H (E z) := V.hVinj_inj t hVin hV (he.trans hEq.symm)
      exact (hOut z hz hz1).2 (he' ▸ hw)

#print axioms cdx25p1_generic_B_outer_in_parent
#print axioms cdx25p1_caseA_parent_entry
end Poincare4DModern.Core
