import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_14_RetainedBasePath4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual Stage-1 retained inner disk admits the base-coordinate path
from any torus seam to the localized sphere's puncture center. -/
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
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}




/-- A base-coordinate path from a chosen seam to the sphere hit, confined
to the inner retained half. This is a genuine existence statement using
the Stage-1 puncture sizes, not an assumed path-connectedness interface. -/
theorem cdx25B_basePath_to_sphere_hit
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) :
    ∃ γ : Path ((S1.C k).u j + (S1.δ k).1 j • z.1) Sph.x_hit.1,
      ∀ t : unitInterval,
        ‖γ t‖ < 1 / 2 ∧
        ∀ l : Fin (S1.C k).g, (S1.δ k).1 l ≤ ‖γ t - (S1.C k).u l‖ := by
  let a := (S1.C k).u j + (S1.δ k).1 j • z.1
  have hz : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
  have hδ := (S1.C k).size_pos (S1.δ k)
  have hsize := (S1.C k).size_half (S1.δ k)
  have hgap := (S1.C k).size_gap (S1.δ k)
  have hdist : ‖a - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp only [a]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ j).le, hz, mul_one]
  have ha : ‖a‖ < 1/2 := by
    calc ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
        rw [norm_smul, Real.norm_of_nonneg (hδ j).le, hz, mul_one]
      _ < 1/2 := hsize j
  have hclear (l : Fin (S1.C k).g) : (S1.δ k).1 l ≤ ‖a - (S1.C k).u l‖ := by
    by_cases hl : l = j
    · subst l; exact hdist.ge
    · have ht : ‖(S1.C k).u j - (S1.C k).u l‖ ≤ (S1.δ k).1 j + ‖a - (S1.C k).u l‖ := by
        calc ‖(S1.C k).u j - (S1.C k).u l‖ =
          ‖((S1.C k).u j-a)+(a-(S1.C k).u l)‖ := by congr 1; abel
          _ ≤ ‖(S1.C k).u j-a‖ + ‖a-(S1.C k).u l‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev, hdist]
      linarith [hgap (Ne.symm hl)]
  exact cdx25B_exists_retainedBasePath (by norm_num : 0 < (1/2 : ℝ))
    hδ hsize hgap ha Sph.hx_inner hclear (fun l => (Sph.hx_ret l).le)

#print axioms cdx25B_basePath_to_sphere_hit
end Poincare4DModern.Core
