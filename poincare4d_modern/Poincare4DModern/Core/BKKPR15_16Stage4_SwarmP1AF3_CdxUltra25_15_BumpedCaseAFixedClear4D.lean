import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D

/-! Combine the actual Case-A angularly bumped regular embedding with the
uniform exterior clearance for closed fixed obstacles. This establishes a
thickened shell chart, not a glued puncture-and-arm assembly. -/
set_option autoImplicit false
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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

theorem cdxUltra25_exists_bumpedCaseA_fixed_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}
        (_hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        let S := cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        let G := (S1.t k).torusMap j ∘ S
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G swarmParTorusOpenDom ∧
        (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
        Set.InjOn G swarmParTorusOpenDom ∧
        Disjoint (G '' swarmParTorusOpenDom)
          (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ cdxUltra25_fixedShellObs sep k j) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) ∧
        HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (G '' swarmParTorusOpenDom) := by
  obtain ⟨a,ha,hA⟩ := cdxUltra25_exists_bumpedPinchedA_lift Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    S1 hClear.2.2.1 hExt k j hpar
  obtain ⟨b,hb,hB⟩ := cdxUltra25_exists_exterior_fixed_clear hFull hCr hClear sep k j hpar
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hsmall
  obtain ⟨hcd,hbij,hinj,hBb,hT,hη,hBranch⟩ := hA hp sgn hτ (hsmall.trans_le (min_le_left _ _))
  dsimp only at hcd hbij hinj hBb hT hη hBranch ⊢
  let S := cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
  let G := (S1.t k).torusMap j ∘ S
  have hFixed : Disjoint (G '' swarmParTorusOpenDom) (cdxUltra25_fixedShellObs sep k j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hObs
    obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ := cdxUltra25_bumpedPinchedA_repr hp sgn hτ hz
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hQ := cdxUltra25_bumpedAngle_exterior hδ Φ.1 v
    have hClear' := (hB Θ Φ v ε_s hp.hεs0.le
      (hsmall.trans_le (min_le_right _ _)) hQ.le hv.le).2
    change (S1.t k).torusMap j (S z) ∈ _ at hObs
    have hEq' : S z = torusThickMap Θ.1 Φ.1 v := hEq
    rw [hEq'] at hObs
    exact hClear' hObs
  have hAllT : Disjoint (G '' swarmParTorusOpenDom) (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = k
    · subst l
      rw [S1.stage1_thickening_eq k]
      refine Disjoint.union_right (hFixed.mono_right ?_) (disjoint_iUnion_right.mpr fun i => ?_)
      · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · by_cases hi : i = j
        · subst i; exact hT
        · refine hFixed.mono_right fun x hx => ?_
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)))))
    · refine hFixed.mono_right fun x hx => ?_
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,hl⟩,hx⟩)))))))
  exact ⟨hcd,hbij,hinj,Disjoint.union_right (Disjoint.union_right hBb hAllT) hFixed,hη,hBranch⟩

#print axioms cdxUltra25_exists_bumpedCaseA_fixed_clear

end Poincare4DModern.Core
