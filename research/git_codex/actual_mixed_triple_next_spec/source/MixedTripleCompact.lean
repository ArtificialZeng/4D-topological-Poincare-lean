import MixedTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleExclusion
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology ActualLocalTripleExclusion FiniteNativePatchFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A compact already mixed-triple-free region stays free in an actual open
parameter neighbourhood. The third component is the unchanged sphere map. -/
theorem exists_old_no_mixed_triples_parameter_neighborhood
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X) (hg : Continuous g)
    (ρ η : ℂ → ℝ) (L : Set MixedTriple) (hL : IsCompact L)
    (hold : NoMixedTriplesOn d g L) (δ : ℝ) (hδ : 0<δ)
    (hjoint : ContMDiffOn (JointModel 2) JFour ∞
      (fun q : TripleParameters × ℂ => triplePatch e d ρ η q.1 q.2)
      (ball 0 δ ×ˢ univ)) :
    ∃ V : Set TripleParameters, IsOpen V ∧ (0:TripleParameters)∈V ∧
      ∀ p∈V, NoMixedTriplesOn (triplePatch e d ρ η p) g L := by
  let F : TripleParameters × MixedTriple → X × X × X := fun q=>
    (triplePatch e d ρ η q.1 q.2.1,
      triplePatch e d ρ η q.1 q.2.2.1,g q.2.2.2)
  let O : Set (X × X × X) := {r | ¬(r.1=r.2.1 ∧ r.1=r.2.2)}
  have hclosed : IsClosed {r : X × X × X | r.1=r.2.1 ∧ r.1=r.2.2} :=
    (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isClosed_eq continuous_fst (continuous_snd.comp continuous_snd))
  have hO : IsOpen O := hclosed.isOpen_compl
  have hAt (t : ℂ) : ContinuousAt
      (fun q : TripleParameters × ℂ => triplePatch e d ρ η q.1 q.2) (0,t) :=
    (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hδ,mem_univ t⟩)).continuousAt
  have hF (q : MixedTriple) : ContinuousAt F (0,q) := by
    have hp1 : Continuous (fun r : TripleParameters × MixedTriple=>(r.1,r.2.1)) := by fun_prop
    have hp2 : Continuous (fun r : TripleParameters × MixedTriple=>(r.1,r.2.2.1)) := by fun_prop
    have hp3 : Continuous (fun r : TripleParameters × MixedTriple=>g r.2.2.2) :=
      hg.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact ((hAt q.1).comp_of_eq (hp1.continuousAt (x:=(0,q))) rfl).prodMk
      (((hAt q.2.1).comp_of_eq (hp2.continuousAt (x:=(0,q))) rfl).prodMk
        hp3.continuousAt)
  have hzero (t : ℂ) : triplePatch e d ρ η 0 t=d t := by
    apply e.patchMap_eq_self
    simp only [Pi.zero_apply,smul_zero,sub_zero]
  obtain ⟨V,hV,h0V,hVgood⟩ := compact_parameter_open_tube F L hL O hO
    (fun q _=>hF q) (by
      intro q hq
      change ¬(triplePatch e d ρ η 0 q.1=triplePatch e d ρ η 0 q.2.1 ∧
        triplePatch e d ρ η 0 q.1=g q.2.2)
      simpa only [hzero] using hold q hq)
  exact ⟨V,hV,h0V,fun p hp q hq=>hVgood p hp q hq⟩

#print axioms exists_old_no_mixed_triples_parameter_neighborhood
end Poincare4D.ActualMixedTripleExclusion
