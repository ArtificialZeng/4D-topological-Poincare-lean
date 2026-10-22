import ProtectedCurveTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition

def curveDifference {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X) (c : ℝ → ℂ)
    (q : CurvePair) : Ambient := e (d (c q.1))-e (d q.2)

def curvePairIdentityChart : PartialDiffeomorph ICurvePair ICurvePair CurvePair CurvePair ∞ where
  toFun := id
  invFun := id
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

theorem curve_pair_linear_not_surjective (L : CurvePair →L[ℝ] Ambient) : ¬Surjective L := by
  intro h
  have hd := LinearMap.finrank_le_finrank_of_surjective (f:=L.toLinearMap) h
  norm_num [CurvePair,Ambient,Module.finrank_prod] at hd

/-- Genuine Sard on the ORIGINAL real3 source and real4 native chart.
Every regular value has empty preimage; the curve remains the original c. -/
theorem exists_small_avoiding_curve_difference
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X)
    (hd : ContMDiff IPlane JFour ∞ d) (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c)
    (W : Set CurvePair) (hW : IsOpen W)
    (hchart : ∀ q∈W,d (c q.1)∈e.source ∧ d q.2∈e.source)
    (ε : ℝ) (hε : 0<ε) :
    ∃ p : Ambient,‖p‖<ε ∧ ∀ q∈W,curveDifference e d c q≠p := by
  have hl : ContMDiff ICurvePair IPlane ∞ (fun q : CurvePair=>c q.1) :=
    (hc.comp contDiff_fst).contMDiff
  have hr : ContMDiff ICurvePair IPlane ∞ (fun q : CurvePair=>q.2) := contDiff_snd.contMDiff
  have hA : ContDiffOn ℝ ∞ (fun q : CurvePair=>e (d (c q.1))) W :=
    (e.contMDiffOn.comp (hd.comp hl).contMDiffOn (fun q hq=>(hchart q hq).1)).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun q : CurvePair=>e (d q.2)) W :=
    (e.contMDiffOn.comp (hd.comp hr).contMDiffOn (fun q hq=>(hchart q hq).2)).contDiffOn
  have hH : ContDiffOn ℝ ∞ (curveDifference e d c) W := hA.sub hB
  obtain ⟨p,hp,hreg⟩ := DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
    curvePairIdentityChart hH.contMDiffOn hW hε
  refine ⟨p,hp,?_⟩
  intro q hq heq
  exact curve_pair_linear_not_surjective (mfderiv ICurvePair ICoord (curveDifference e d c) q)
    (hreg q ⟨hq,mem_univ _⟩ heq)

end Poincare4D.ActualProtectedCurveAvoidance
