import ClusterFiniteAdjunction
import ClusterOriginalUpper

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteClusterFlow
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeFiniteCluster NativeCriticalAttachment ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
  {T : ClusterScales U F c} {C : ClusterSuspension U T}
namespace ClusterDynamics
variable (G : ClusterDynamics U C) (hg : Continuous g)
  (hcompact : IsCompact {x | g x≤c-T.b/4})

/-- A finite cluster of arbitrary varying Morse indices at the SAME original
value: the original lower/full-handle sigma quotient maps onto the ENTIRE
original upper sublevel, by the two actually constructed homeomorphisms. -/
def finiteEntireUpperAttachment : T.adjunction ≃ₜ SublevelSpace g (c+T.b/4) :=
  (T.finiteAttachment hg hcompact).trans G.roundedToOriginalUpper

theorem finiteEntireUpperAttachment_point (z : T.adjunction) :
    (G.finiteEntireUpperAttachment hg hcompact z).val=
      (G.flow ((T.finiteAttachment hg hcompact z).val,0) 1).1 := rfl

theorem finiteEntireUpperAttachment_inverse (z : SublevelSpace g (c+T.b/4)) :
    (G.finiteEntireUpperAttachment hg hcompact).symm z=
      (T.finiteAttachment hg hcompact).symm (G.roundedToOriginalUpper.symm z) := rfl

theorem finiteEntireUpperAttachment_lower (x : T.lowerSpace) :
    (G.finiteEntireUpperAttachment hg hcompact (T.lowerCopy x)).val=
      (G.flow (T.simultaneousLower hg x,0) 1).1 := rfl

theorem finiteEntireUpperAttachment_cell (i : T.index) (d : T.cellSpace i) :
    (G.finiteEntireUpperAttachment hg hcompact (T.cellCopy ⟨i,d⟩)).val=
      (G.flow (handleRoundEmbedding (F.interior.hk i.val) c (T.q i).ε (T.q i).r
        (T.q i).δ (T.q i).θ (T.chart i) d,0) 1).1 := by
  rw [G.finiteEntireUpperAttachment_point hg hcompact,T.finiteAttachment_cell hg hcompact]

theorem finiteEntireUpperAttachment_ends (z : T.adjunction) :
    ((G.finiteEntireUpperAttachment hg hcompact z).val∈range (bottom (U:Set P)) ↔
      ∃x : T.lowerSpace,x.val∈range (bottom (U:Set P)) ∧ z=T.lowerCopy x) ∧
    ((G.finiteEntireUpperAttachment hg hcompact z).val∈range (top (U:Set P)) ↔
      ∃x : T.lowerSpace,x.val∈range (top (U:Set P)) ∧ z=T.lowerCopy x) := by
  have he := G.roundedToOriginalUpper_ends (T.finiteAttachment hg hcompact z)
  exact ⟨he.1.trans (T.finiteAttachment_protected hg hcompact _
      (fun _ hx=>Or.inl (Or.inl hx)) z),
    he.2.trans (T.finiteAttachment_protected hg hcompact _
      (fun _ hx=>Or.inl (Or.inr hx)) z)⟩

theorem finiteEntireUpperAttachment_inverse_ends (z : SublevelSpace g (c+T.b/4)) :
    (z.val∈range (bottom (U:Set P)) ↔ ∃x : T.lowerSpace,x.val∈range (bottom (U:Set P)) ∧
      (G.finiteEntireUpperAttachment hg hcompact).symm z=T.lowerCopy x) ∧
    (z.val∈range (top (U:Set P)) ↔ ∃x : T.lowerSpace,x.val∈range (top (U:Set P)) ∧
      (G.finiteEntireUpperAttachment hg hcompact).symm z=T.lowerCopy x) := by
  have he := G.finiteEntireUpperAttachment_ends hg hcompact
    ((G.finiteEntireUpperAttachment hg hcompact).symm z)
  simpa only [Homeomorph.apply_symm_apply] using he

theorem finiteEntireUpperAttachment_deep (x : T.lowerSpace)
    (hx : g x.val≤c-T.b/4-((Real.sqrt T.b/2)^2+T.b/20)/2) :
    (G.finiteEntireUpperAttachment hg hcompact (T.lowerCopy x)).val=x.val := by
  change (G.roundedToOriginalUpper (T.finiteAttachment hg hcompact (T.lowerCopy x))).val=x.val
  have hlow : (T.finiteAttachment hg hcompact (T.lowerCopy x)).val=x.val :=
    (T.finiteAttachment_lower hg hcompact x).trans (T.simultaneousLower_deep hg x hx)
  rw [G.roundedToOriginalUpper_deep _ (by rwa [hlow]),hlow]

theorem finiteEntireUpperAttachment_inverse_deep (z : SublevelSpace g (c+T.b/4))
    (hz : g z.val≤c-T.b/4-((Real.sqrt T.b/2)^2+T.b/20)/2) :
    ∃h : g z.val≤c-T.b/4,
      (G.finiteEntireUpperAttachment hg hcompact).symm z=T.lowerCopy ⟨z.val,h⟩ := by
  have h : g z.val≤c-T.b/4 := by
    have hb := T.b_pos
    nlinarith [sq_nonneg (Real.sqrt T.b/2)]
  refine ⟨h,?_⟩
  apply (G.finiteEntireUpperAttachment hg hcompact).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (G.finiteEntireUpperAttachment_deep hg hcompact ⟨z.val,h⟩ hz).symm

include G hg hcompact in
theorem finiteEntireUpperAttachment_nonempty (p : T.index) :
    Nonempty T.adjunction ∧ Nonempty (SublevelSpace g (c+T.b/4)) := by
  obtain ⟨z⟩ := cluster_originalUpper_nonempty T p
  exact ⟨⟨(G.finiteEntireUpperAttachment hg hcompact).symm z⟩,⟨z⟩⟩

end ClusterDynamics
end Poincare4D.NativeFiniteClusterFlow
