import Poincare4DModern.Core.OAITowerWhitneyBridge4D
import OAIBridge.CornerDomainObstruction

/-! An open chart containing the original thick seam necessarily crosses
the excluded outer collar. Inward-parallel attaching circles are essential
if the whole chart is to lie in the separated inner support. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open OAI.DifferentialTopology.Handles

theorem outerWhitneySeam_mem_closure
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b : FramedDiskBoundary M K'} {bfull : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bfull) (p : attachingRegion) :
    b.map p ∈ closure (C.collarMap '' outerCollarOuterHalf) := by
  let s := Set.Icc (1/2 : ℝ) 1
  have hp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  let f (t : s) : outerCollarAnnulus :=
    ⟨(⟨t.1 • p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        have ht := t.2.1; linarith), hp, mul_one]
      exact t.2.2⟩, p.1.2), by
      change (1/4 : ℝ) ≤ ‖t.1 • p.1.1.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have ht := t.2.1; linarith),
        hp, mul_one]
      have ht := t.2.1
      linarith⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.smul continuous_const
    · exact continuous_const
  let a : s := ⟨1/2, by constructor <;> norm_num⟩
  let tset : Set s := {t | (1/2 : ℝ) < t.1}
  have hcl : a ∈ closure tset := by
    rw [closure_subtype]
    have heq : Subtype.val '' tset = Set.Ioc (1/2 : ℝ) 1 := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨hu,u.2.2⟩
      · intro hz
        exact ⟨⟨z, hz.1.le, hz.2⟩,hz.1,rfl⟩
    rw [heq,closure_Ioc (by norm_num : (1/2 : ℝ) ≠ 1)]
    exact a.2
  have heq : C.collarMap (f a) = b.map p := C.seam_eq p
  rw [← heq]
  apply (closure_mono (show (C.collarMap ∘ f) '' tset ⊆
      C.collarMap '' outerCollarOuterHalf from ?_))
  · exact mem_closure_image (C.isEmbedding.continuous.comp hf).continuousAt hcl
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨f t, ?_,rfl⟩
    change (1/2 : ℝ) < ‖t.1 • p.1.1.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have ht' := t.2.1; linarith), hp, mul_one]
    exact ht

theorem no_open_inner_chart_through_old_seam
    {M : Type} [MetricSpace M] {K K' V N : Set M}
    {b : FramedDiskBoundary M K'} {bfull : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bfull) (hv : IsOpen V) (hVN : V ⊆ N)
    (hN : Disjoint N (C.collarMap '' outerCollarOuterHalf)) :
    Disjoint V (range b.map) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨p,rfl⟩
  have hp := outerWhitneySeam_mem_closure C p
  obtain ⟨y,hy,hys⟩ := mem_closure_iff_nhds.mp hp V (hv.mem_nhds hx)
  exact Set.disjoint_left.mp hN (hVN hy) hys

/-- When a genuinely open-ended OAI ambient corner domain has been supplied,
use its own tower producer rather than building or extending tower stages
in the main project. This is an alternative input to the chart model. -/
theorem OAIInwardTowerChart.exists_ofAmbientTowerDomain
    {M : Type} [TopologicalSpace M] {V : Set M} {W : Set complexTwoSpace}
    (φ : V ≃ₜ W) (hv : IsOpen V) (a : Unit → Collar W)
    (p : AmbientTowerDomain a) :
    ∃ C : OAIInwardTowerChart M, C.V = V ∧ C.W = W ∧
      SameBoundaryGerm C.tower.attachingBoundary.chart (a ()).boundary.chart := by
  obtain ⟨R,hc,_,hl⟩ := p.exists_tower_family Tower.cappingPattern
  obtain ⟨C,hV,hW,ht⟩ := OAIInwardTowerChart.exists_ofCollaredTower φ hv p.openDomain
    (R ()) (hl ())
  refine ⟨C,hV,hW,?_⟩
  rw [ht, ← hc ()]
  exact (R ()).sameBoundary

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.outerWhitneySeam_mem_closure
#print axioms Poincare4DModern.Core.no_open_inner_chart_through_old_seam
#print axioms Poincare4DModern.Core.OAIInwardTowerChart.exists_ofAmbientTowerDomain
