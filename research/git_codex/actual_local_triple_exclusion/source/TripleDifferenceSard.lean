import ActualTripleBumps

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open FiniteNativePatchFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def tripleDifference (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ→X)
    (q : Triple) : TripleParameters :=
  ![e (d q.1)-e (d q.2.2),e (d q.2.1)-e (d q.2.2)]

def tripleIdentityChart : PartialDiffeomorph ITriple ITriple Triple Triple ∞ where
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

theorem triple_linear_not_surjective (L : Triple→L[ℝ] TripleParameters) : ¬Surjective L := by
  intro h
  have hd := LinearMap.finrank_le_finrank_of_surjective (f:=L.toLinearMap) h
  norm_num [Triple,TripleParameters,Parameters,Ambient,Module.finrank_prod,
    Module.finrank_pi_fintype] at hd

/-- Actual Sard on the SIX-dimensional original source and EIGHT-dimensional
parameter difference. Every regular value has empty preimage. -/
theorem exists_small_avoiding_triple_difference
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ→X)
    (hd : ContMDiff IPlane JFour ∞ d) (W : Set Triple) (hW : IsOpen W)
    (hchart : ∀q∈W,d q.1∈e.source ∧ d q.2.1∈e.source ∧ d q.2.2∈e.source)
    (ε : ℝ) (hε : 0<ε) :
    ∃p : TripleParameters,‖p‖<ε ∧ ∀q∈W,tripleDifference e d q≠p := by
  have h1 : ContMDiff ITriple IPlane ∞ (fun q : Triple=>q.1) := contDiff_fst.contMDiff
  have h2 : ContMDiff ITriple IPlane ∞ (fun q : Triple=>q.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff
  have h3 : ContMDiff ITriple IPlane ∞ (fun q : Triple=>q.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have hA : ContDiffOn ℝ ∞ (fun q : Triple=>e (d q.1)) W :=
    (e.contMDiffOn.comp (hd.comp h1).contMDiffOn (fun q hq=>(hchart q hq).1)).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun q : Triple=>e (d q.2.1)) W :=
    (e.contMDiffOn.comp (hd.comp h2).contMDiffOn (fun q hq=>(hchart q hq).2.1)).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun q : Triple=>e (d q.2.2)) W :=
    (e.contMDiffOn.comp (hd.comp h3).contMDiffOn (fun q hq=>(hchart q hq).2.2)).contDiffOn
  have hH : ContDiffOn ℝ ∞ (tripleDifference e d) W := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hA.sub hC
    · exact hB.sub hC
  obtain ⟨p,hp,hreg⟩ := DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
    tripleIdentityChart hH.contMDiffOn hW hε
  refine ⟨p,hp,?_⟩
  intro q hq he
  exact triple_linear_not_surjective (mfderiv ITriple 𝓘(ℝ,TripleParameters) (tripleDifference e d) q)
    (hreg q ⟨hq,mem_univ _⟩ he)
end Poincare4D.ActualLocalTripleExclusion
