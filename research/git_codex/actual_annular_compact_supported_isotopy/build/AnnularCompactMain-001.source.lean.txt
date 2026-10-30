import AnnularReflectingChartCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularCompactSupportedIsotopy
open Set Function Metric Topology
open scoped ContDiff Manifold
open ActualAnnularNormalJetIsotopy ActualUniformZeroFamilyRoom

/-- Actual two-room reflection and native spacetime chart feed the existing
fixed-set compact isotopy theorem, retaining the nonidentity initial fibre jet. -/
theorem annularCompactSupportedTarget_holds : annularCompactSupportedTarget := by
  intro f O rho S V hO hr hf hzero hInv hS hSO hV hAxis
  obtain ⟨D⟩ := reflecting_annular_chart f O rho S V hO hr hf hzero hInv hS hSO hV hAxis
  have htime : ∀ q∈D.chart.source,(D.chart q).1=q.1 := by
    intro q _
    rw [D.chart_map]
    rfl
  obtain ⟨N,hN,hKN,hNT,Phi,hPhi,hPhiI,hPhi0,htrack,hfixed,K,hK,hKV,hOutside⟩ :=
    D.chart.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed htime
      D.fixed_axis D.reflects_axis (hS.prod (isCompact_closedBall (0:ℂ) D.sigma))
      D.core_in_source hV D.trace_in_V
  have hTrack : ∀ t∈Icc (0:ℝ) 1,∀ p∈N,
      Phi t (fibreNormalJet f p)=annularJetFamily f (t,p) := by
    intro t ht p hp
    have hh := htrack t ht p hp
    rw [D.chart_map] at hh
    change Phi t (annularJetFamily f (0,p))=annularJetFamily f (t,p) at hh
    rw [annular_initial] at hh
    exact hh
  refine ⟨{
    sigma := D.sigma
    sigma_pos := D.sigma_pos
    sigma_lt := D.sigma_lt
    source := N
    source_open := hN
    core_in_source := hKN
    source_old := ?_
    Phi := Phi
    joint_forward := hPhi
    joint_inverse := hPhiI
    initial := hPhi0
    tracking := hTrack
    endpoint := ?_
    fixed_zero := ?_
    inverse_fixed_zero := ?_
    support := K
    support_compact := hK
    support_in_V := hKV
    outside_support := hOutside
  }⟩
  · intro p hp
    exact (D.source_old (hNT (show (0,p)∈Icc (0:ℝ) 1 ×ˢ N from
      ⟨⟨le_rfl,zero_le_one⟩,hp⟩))).2
  · intro p hp
    have hh := hTrack 1 ⟨zero_le_one,le_rfl⟩ p (hKN hp)
    rw [annular_terminal] at hh
    exact hh
  · intro t z
    exact (hfixed t).1 ⟨mem_univ _,mem_singleton 0⟩
  · intro t z
    exact (hfixed t).2 ⟨mem_univ _,mem_singleton 0⟩

end Poincare4D.ActualAnnularCompactSupportedIsotopy
#print axioms Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds
