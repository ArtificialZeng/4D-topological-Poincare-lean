import SmoothLevelLocal
import DifferentialGeometry.Topology.Manifold.Path.Reparametrization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.SmoothLevelReach
open SmoothLevelTargets SmoothLevelLocal
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable {V : Set N} {x y z : N}

theorem reach_refl (hx : x∈V) : SmoothReach I V x x := by
  refine ⟨Path.refl x,Path.IsContMDiffWithSittingInstants.refl x,?_⟩
  rintro y ⟨t,rfl⟩
  exact hx

theorem reach_symm (h : SmoothReach I V x y) : SmoothReach I V y x := by
  obtain ⟨p,hs,hp⟩ := h
  exact ⟨p.symm,hs.symm,by rwa [Path.symm_range]⟩

theorem reach_trans (hxy : SmoothReach I V x y) (hyz : SmoothReach I V y z) :
    SmoothReach I V x z := by
  obtain ⟨p,hp,hrp⟩ := hxy
  obtain ⟨q,hq,hrq⟩ := hyz
  exact ⟨p.trans q,hp.trans hq,by rw [Path.trans_range];exact union_subset hrp hrq⟩

theorem reach_target (h : SmoothReach I V x y) : y∈V := by
  obtain ⟨p,_,hp⟩ := h
  exact hp p.target_mem_range

/-- The class and its relative complement are genuinely open; the local
chart result supplies witnesses rather than assuming a finite chain. -/
theorem reach_open (V : Opens N) (hi : ∀z∈V,I.IsInteriorPoint z) (x : N) :
    IsOpen {y | SmoothReach I V x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  filter_upwards [local_reach I V hi (reach_target I hy)] with z hz
  exact reach_trans I hy hz

theorem reach_complement_open (V : Opens N) (hi : ∀z∈V,I.IsInteriorPoint z) (x : N) :
    IsOpen ((V:Set N) \ {y | SmoothReach I V x y}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  filter_upwards [V.isOpen.mem_nhds hy.1,local_reach I V hi hy.1] with z hz hzreach
  refine ⟨hz,?_⟩
  intro hr
  exact hy.2 (reach_trans I hr (reach_symm I hzreach))

/-- Connectedness of the ACTUAL continuous path image closes reachability.
There is no successful subdivision or smooth approximation premise. -/
theorem reach_of_continuous_path (V : Opens N) (hi : ∀z∈V,I.IsInteriorPoint z)
    (x y : N) (p : Path x y) (hp : range p⊆V) : SmoothReach I V x y := by
  let S : Set N := {z | SmoothReach I V x z}
  let T : Set N := (V:Set N) \ S
  have hS : IsOpen S := reach_open I V hi x
  have hT : IsOpen T := reach_complement_open I V hi x
  have hdis : Disjoint S T := disjoint_left.mpr (fun z hz hzt=>hzt.2 hz)
  have hsub : range p⊆S∪T := by
    intro z hz
    by_cases h : z∈S
    · exact Or.inl h
    · exact Or.inr ⟨hp hz,h⟩
  have hnonempty : (range p∩S).Nonempty :=
    ⟨x,p.source_mem_range,reach_refl I (hp p.source_mem_range)⟩
  have hpre : IsPreconnected (range p) := isPreconnected_range p.continuous
  exact (hpre.subset_left_of_subset_union hS hT hdis hsub hnonempty) p.target_mem_range

/-- Reparameterize the obtained witness with the existing genuine smooth
step. This gives uniform OPEN plateaus around BOTH complete endpoint half-lines. -/
theorem stationary_of_reach (h : SmoothReach I V x y) :
    ∃ alpha : ℝ→N,StationaryCurve I V x y alpha := by
  obtain ⟨p,hs,hp⟩ := h
  have hnew := p.isContMDiffWithSittingInstants_withSittingInstants (n:=⊤) hs.contMDiff.contMDiffOn
  refine ⟨p.withSittingInstants.extend,{
    smooth := hnew.contMDiff
    range := ?_
    stationary := ⟨1/3,by norm_num,?_,?_⟩ }⟩
  · rwa [Path.extend_range,Path.range_withSittingInstants]
  · intro t ht
    rw [Path.extend_withSittingInstants]
    simp only [Function.comp_apply,Real.smoothTransition.zero_of_nonpos
      (show 3*t-1≤0 by linarith),Path.extend_zero]
  · intro t ht
    rw [Path.extend_withSittingInstants]
    simp only [Function.comp_apply,Real.smoothTransition.one_of_one_le
      (show 1≤3*t-1 by linarith),Path.extend_one]

theorem stationarySmoothPathTarget_holds : stationarySmoothPathTarget := by
  intro E H N _ _ _ _ I _ _ _ V hi x y p hp
  exact stationary_of_reach I (reach_of_continuous_path I V hi x y p hp)

#print axioms stationarySmoothPathTarget_holds
end Poincare4D.SmoothLevelReach
