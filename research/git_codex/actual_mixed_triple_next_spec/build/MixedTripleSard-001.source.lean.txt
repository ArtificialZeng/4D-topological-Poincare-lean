import MixedTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualLocalTripleExclusion FiniteNativePatchFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def mixedTripleDifference (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X) (q : MixedTriple) : TripleParameters :=
  ![e (d q.1)-e (g q.2.2),e (d q.2.1)-e (g q.2.2)]

theorem mixed_triple_linear_not_surjective
    (L : MixedTripleVector →L[ℝ] TripleParameters) : ¬Surjective L := by
  intro h
  have hd := LinearMap.finrank_le_finrank_of_surjective (f:=L.toLinearMap) h
  norm_num [MixedTripleVector,TripleParameters,Parameters,Ambient,
    Module.finrank_prod,Module.finrank_pi_fintype] at hd

/-- Genuine six-to-eight dimensional Sard on a chart of the actual mixed
source. The fixed sphere, including its native smooth structure, is retained. -/
theorem exists_small_avoiding_mixed_triple_difference
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedTripleModel 𝓘(ℝ,MixedTripleVector)
      MixedTriple MixedTripleVector ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (W : Set MixedTriple) (hW : IsOpen W)
    (hchart : ∀ q∈W, d q.1∈e.source ∧ d q.2.1∈e.source ∧ g q.2.2∈e.source)
    (ε : ℝ) (hε : 0<ε) :
    ∃ p : TripleParameters, ‖p‖<ε ∧
      ∀ q∈W∩a.source, mixedTripleDifference e d g q≠p := by
  have h1 : ContMDiff MixedTripleModel IPlane ∞ (fun q : MixedTriple=>q.1) :=
    contMDiff_fst
  have h2 : ContMDiff MixedTripleModel IPlane ∞ (fun q : MixedTriple=>q.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have h3 : ContMDiff MixedTripleModel SphereModel ∞ (fun q : MixedTriple=>q.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hA : ContMDiffOn MixedTripleModel ICoord ∞ (fun q : MixedTriple=>e (d q.1)) W :=
    e.contMDiffOn.comp (hd.comp h1).contMDiffOn (fun q hq=>(hchart q hq).1)
  have hB : ContMDiffOn MixedTripleModel ICoord ∞ (fun q : MixedTriple=>e (d q.2.1)) W :=
    e.contMDiffOn.comp (hd.comp h2).contMDiffOn (fun q hq=>(hchart q hq).2.1)
  have hC : ContMDiffOn MixedTripleModel ICoord ∞ (fun q : MixedTriple=>e (g q.2.2)) W :=
    e.contMDiffOn.comp (hg.comp h3).contMDiffOn (fun q hq=>(hchart q hq).2.2)
  have hH : ContMDiffOn MixedTripleModel 𝓘(ℝ,TripleParameters) ∞
      (mixedTripleDifference e d g) W := by
    apply contMDiffOn_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hA.sub hC
    · exact hB.sub hC
  obtain ⟨p,hp,hreg⟩ :=
    DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
      a hH hW hε
  refine ⟨p,hp,?_⟩
  intro q hq he
  exact mixed_triple_linear_not_surjective
    (mfderiv MixedTripleModel 𝓘(ℝ,TripleParameters) (mixedTripleDifference e d g) q)
    (hreg q hq he)

#print axioms exists_small_avoiding_mixed_triple_difference
end Poincare4D.ActualMixedTripleExclusion
