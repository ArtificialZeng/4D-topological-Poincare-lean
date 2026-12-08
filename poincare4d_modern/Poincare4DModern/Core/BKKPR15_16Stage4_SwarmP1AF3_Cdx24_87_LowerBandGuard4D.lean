import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_86_ReferenceArcCertificate4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

/-- An actual E.1 Whitney disc has a positive entire lower-arc band on
which *every* admissible guiding slope is guard clear. The proof uses
compactness of its actual contact set, not a hypothetical empty guard. -/
theorem cdx24_actualWhitney_lowerBand_guardClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (i : B.Idx) :
    ∃ a : ℝ, 0 < a ∧
      ∀ p ∈ parabLensInt2D, p 1 - (p 0^2 - 1) < a →
        ∀ c : ℝ, |p 0+c| < 1 →
          ∀ τ ∈ Icc (0 : ℝ) 1,
            (D.W i).wCore (parabGuidingArcDiffeo (p 0) (p 1) c
              (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv := by
  let height : Euc 2 → ℝ := fun p => p 1 - (p 0^2 - 1)
  have hheight : Continuous height :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
  obtain ⟨hc,hint⟩ := cdx24_whitneyGuardContacts_compact_interior hFull D i
  let V := height '' cdx24WhitneyGuardContacts D i
  have hVcl : IsClosed V := (hc.image hheight).isClosed
  have h0 : (0:ℝ) ∉ V := by
    rintro ⟨p,hp,he⟩
    have hh := (hint hp).1.2.1
    change p 1 - (p 0^2 - 1) = 0 at he
    linarith
  obtain ⟨a,ha,hBall⟩ := Metric.isOpen_iff.mp hVcl.isOpen_compl 0 h0
  refine ⟨a,ha,?_⟩
  intro p hp hpa c hc' τ ht hG
  let q := parabGuidingArcDiffeo (p 0) (p 1) c (WithLp.toLp 2 ![(0 : ℝ),τ])
  have hq := (cdx24_guidingSlope_geometry hp hc').1 τ ht
  have hV : height q ∈ V := ⟨q,⟨hq,hG⟩,rfl⟩
  have hqheight : height q = τ * height p := by
    simp [height,q,parabGuidingArcDiffeo]
  have hpos : 0 < height p := by
    change 0 < p 1 - (p 0^2 - 1)
    linarith [hp.2.1]
  change height p < a at hpa
  have hqpos : 0 ≤ height q := hqheight ▸ mul_nonneg ht.1 hpos.le
  have hqle : height q ≤ height p := by
    rw [hqheight]
    exact mul_le_of_le_one_left hpos.le ht.2
  have hm : height q ∈ Metric.ball 0 a := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg hqpos]
    exact hqle.trans_lt hpa
  exact hBall hm hV

end
#print axioms cdx24_actualWhitney_lowerBand_guardClear
end Poincare4DModern.Core
