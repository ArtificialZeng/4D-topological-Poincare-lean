import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_33_CaseABodyClosedLoc4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FactoryDual_SeamHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Localize the wide Case-A clearance requirement to the compact unit-normal
limit locus of the bumped charts, instead of the entire exposed thick torus
and all the closed-local-fill bundle fields. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_wideLimitParams : Set (ℝ × Euc 2 × Euc 2) :=
  Set.Icc (-(1/16 : ℝ)) (1/16 : ℝ) ×ˢ
    (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1)

def cdxUltra25_wideLimitMap (p : ℝ × Euc 2 × Euc 2) : Euc4 :=
  cdxUltra25_wideBumpedShellCoord p.1 p.2.1 p.2.2

def cdxUltra25_wideBoundaryLimit : Set Euc4 :=
  cdxUltra25_wideLimitMap '' cdxUltra25_wideLimitParams

theorem cdxUltra25_wideLimitMap_continuous : Continuous cdxUltra25_wideLimitMap := by
  have hv : Continuous (fun p : ℝ × Euc 2 × Euc 2 => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hφ : Continuous (fun p : ℝ × Euc 2 × Euc 2 => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hb := cdxUltra25_wideAngleBump_smooth.continuous.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv)
  have hangle : Continuous (fun p : ℝ × Euc 2 × Euc 2 =>
      cdxUltra25_wideBumpedAngle p.1 p.2.2) :=
    (continuous_const.add (continuous_const.mul hb)).add continuous_fst
  have hθ := contDiff_rotAngle2D.continuous.comp (hangle.prodMk continuous_const (g := fun _ => torusBaseE0))
  exact fd_contDiff_torusThickMap.continuous.comp ((hθ.prodMk hφ).prodMk hv)

theorem cdxUltra25_wideLimitParams_compact : IsCompact cdxUltra25_wideLimitParams :=
  isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

theorem cdxUltra25_wideBoundaryLimit_compact : IsCompact cdxUltra25_wideBoundaryLimit :=
  cdxUltra25_wideLimitParams_compact.image cdxUltra25_wideLimitMap_continuous

theorem cdxUltra25_wideBoundaryLimit_subset_exposed :
    cdxUltra25_wideBoundaryLimit ⊆ cdxUltra25_exposedTorus := by
  rintro _ ⟨⟨δ,φ,v⟩,hp,rfl⟩
  rcases hp with ⟨hδ,hφ,hv⟩
  have hδ' : |δ| ≤ 1/16 := abs_le.mpr hδ
  let θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  let Φ : BoundaryS1 := ⟨φ,hφ⟩
  let w : ClosedD2 := ⟨v,sphere_subset_closedBall hv⟩
  exact cdxUltra25_thickMap_mem_exposedTorus θ Φ w
    (cdxUltra25_wideBumpedAngle_exterior hδ' φ v).le

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- For every closed obstacle, disjointness from only the compact boundary
limit of the bumped exterior shell suffices to choose a uniform positive
normal expansion. No assertion about the rest of the exposed torus is needed. -/
theorem cdxUltra25_wideCaseA_clear_limit_guard
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {Z : Set M} (hZ : IsClosed Z)
    (hDisj : Disjoint ((S1.t k).torusMap j '' cdxUltra25_wideBoundaryLimit) Z) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t k).torusMap j ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) Z := by
  let U := (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' Zᶜ
  have hU : IsOpen U :=
    ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hZ.isOpen_compl
  have hSub : cdxUltra25_wideLimitParams ⊆ cdxUltra25_wideLimitMap ⁻¹' U := by
    intro p hp
    have hw : cdxUltra25_wideLimitMap p ∈ cdxUltra25_wideBoundaryLimit := ⟨p,hp,rfl⟩
    exact ⟨(S1.t k).htor_dom j (cdxUltra25_wideBoundaryLimit_subset_exposed hw).1,
      fun h => Set.disjoint_left.mp hDisj ⟨_,hw,rfl⟩ h⟩
  obtain ⟨a,ha,hThick⟩ := cdxUltra25_wideLimitParams_compact.exists_thickening_subset_open
    (hU.preimage cdxUltra25_wideLimitMap_continuous) hSub
  refine ⟨a/2,by positivity,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn ht hs
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ hObs
  obtain ⟨δ,Φ,v,hδ,hv,hvlim,hEq⟩ := cdxUltra25_widePinchedA_repr hp sgn ht hz
  let v₀ : Euc 2 := ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by
    rw [show v₀ = ‖v‖⁻¹ • v from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),inv_mul_cancel₀ (by linarith)]
  have hdist : dist v v₀ = ‖v‖ - 1 := by
    rw [dist_eq_norm,show v - v₀ = (1 - ‖v‖⁻¹) • v by dsimp only [v₀]; module,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv.le)),
      sub_mul,one_mul,inv_mul_cancel₀ (by linarith)]
  have hP : (δ,Φ.1,v₀) ∈ cdxUltra25_wideLimitParams :=
    ⟨abs_le.mp hδ,Φ.2, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have hIn : (δ,Φ.1,v) ∈ Metric.thickening a cdxUltra25_wideLimitParams := by
    refine Metric.mem_thickening_iff.mpr ⟨_,hP,?_⟩
    have hlt : dist v v₀ < a := by rw [hdist]; linarith
    simpa [Prod.dist_eq, max_eq_right (dist_nonneg (x := v) (y := v₀))] using hlt
  have hClear := hThick hIn
  have hNot : (S1.t k).torusMap j (cdxUltra25_wideLimitMap (δ,Φ.1,v)) ∉ Z := hClear.2
  apply hNot
  change (S1.t k).torusMap j (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ Z at hObs
  rw [hEq] at hObs
  exact hObs

#print axioms cdxUltra25_wideLimitMap_continuous
#print axioms cdxUltra25_wideLimitParams_compact
#print axioms cdxUltra25_wideBoundaryLimit_compact
#print axioms cdxUltra25_wideBoundaryLimit_subset_exposed
#print axioms cdxUltra25_wideCaseA_clear_limit_guard
end Poincare4DModern.Core
