import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16J_NormalizedInjectiveEntry4D

/-! Final selected Case-A longitude entrance in the exact target parent,
with full standard-Annulus injectivity and all-body clearance. -/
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

theorem cdx25p1_caseA_parent_extMap_eq
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true) :
    (r2bChildAMOppCap sep (r2bChildATargetLabel sep (s2bOppBranch y))
      (s2bOppBranch y).2.1.isRight).disc.extMap =
      (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap := by
  rcases y with ⟨k,⟨j|j,h⟩⟩
  · simp at hy
  · rfl

/-- Exact selected Case-A standard longitude entry at a puncture of a
literal wide glued body, in the actual r2bChildAMOppCap coordinates.
The annulus is injective and regular in all four dimensions, matches
the entire framed attachment and clears every Stage-2 body at every
open radial parameter of the standard annulus. -/
theorem cdx25p1_selected_caseA_standard_longitude_entry
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    {r_lo : ℝ} (hrlo : max (G.r_col y) (3/4 : ℝ) ≤ r_lo) (hrlo1 : r_lo < 1) :
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 → ε_s < a →
        ∀ {Ψ F_start : Euc4 → M} {L R_cap ε_cap r_H : ℝ}
          (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start
            (fun sgn => T ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn)
            L R_cap ε_cap r_H)
          {ρ : ℝ}, 0 < ρ → ρ ≤ GN.ρ_max →
          ∀ (Body : Extra05ESub25BodyData G)
            (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
            (Q : Extra05ESub25PuncturedBody G x),
            Body.branch x = .punctured Q →
            ∀ j : Fin Q.g, Q.torusMap j = GN.torusMap ρ → Q.target j = s2bOppBranch y →
              let Mopp := r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j))
                (Q.target j).2.1.isRight
              ∃ F : Euc4 → Euc4,
                (∃ U : Set Euc4, IsOpen U ∧ cdx25p1_standardEntryAnnulus ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
                (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z)) ∧
                Set.InjOn F cdx25p1_standardEntryAnnulus ∧
                (∀ z ∈ cdx25p1_standardEntryAnnulus,
                  r_lo < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
                  ‖euc4SndCLM (F z)‖ ≤ 3/4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
                (∀ q : attachingRegion, Mopp.disc.extMap (F (handleToEuc4 q.1)) = (Q.bA j).map q) ∧
                (∀ p : StandardHandle, 29/32 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
                  ∀ z, Mopp.disc.extMap (F (handleToEuc4 p)) ∉ (Body.branch z).bodyEnv) := by
  obtain ⟨a,ha,hEntry⟩ := cdx25p1_selected_wide_glued_model_entry hClear V y hy hrlo hrlo1
  refine ⟨a,ha,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall Ψ F_start L R_cap ε_cap r_H GN ρ hρ hρm Body x Q hQ j hT hTarget
  obtain ⟨F,a_entry,ha_entry,ha_entry1,⟨U,hU,hKU,hFcd⟩,hBij,hBounds,hBdy,hOut⟩ :=
    hEntry hp hτ hφ hs hsmall GN hρ hρm Body x Q hQ j hT
  let Z := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  obtain ⟨E,hEcd,hEbij,hEinj,hEb,hEbdy,hEclear⟩ := cdx25p1_normalized_matched_entry
    (Q.bA j) F U hU hFcd hKU hBij hBdy hBounds ha_entry ha_entry1 Z
    (fun p hp hp1 hz => by
      obtain ⟨z,hz⟩ := mem_iUnion.mp hz
      exact hOut p hp hp1 z hz)
  dsimp only
  have hEq : (r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j))
      (Q.target j).2.1.isRight).disc.extMap =
      (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap := by
    rw [hTarget]
    exact cdx25p1_caseA_parent_extMap_eq y hy
  refine ⟨E,hEcd,hEbij,hEinj,hEb,?_,?_⟩
  · intro q
    rw [hEq]
    exact hEbdy q
  · intro p hp hp1 z
    rw [hEq]
    exact fun hz => hEclear p hp hp1 (mem_iUnion.mpr ⟨z,hz⟩)

#print axioms cdx25p1_caseA_parent_extMap_eq
#print axioms cdx25p1_selected_caseA_standard_longitude_entry
end Poincare4DModern.Core
