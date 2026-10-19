import ActualTwoCommonCriticalAttachments

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a t : ℝ)

/-- A realized stage with independently constructed endpoint provenance sets.
The trace sets will be built from original lower/cell copies, never defined
as the preimage of the desired realization. -/
structure CommonStage where
  carrier : Type
  topology : TopologicalSpace carrier
  homeo : @Homeomorph carrier (SublevelSpace g t) topology inferInstance
  base : SublevelSpace g a→carrier
  base_continuous : @Continuous _ _ inferInstance topology base
  bottomTrace : Set carrier
  topTrace : Set carrier
  ends : ∀z, ((homeo z).val∈range (bottom (U:Set P)) ↔ z∈bottomTrace) ∧
    ((homeo z).val∈range (top (U:Set P)) ↔ z∈topTrace)
  depth : ℝ
  depth_lt : depth<a
  deep_fixed : ∀x : SublevelSpace g a, g x.val≤depth → (homeo (base x)).val=x.val
attribute [instance] CommonStage.topology

namespace CommonStage
variable {U g a t}

def initial (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a : ℝ) : CommonStage U g a a where
  carrier := SublevelSpace g a
  topology := inferInstance
  homeo := Homeomorph.refl _
  base := id
  base_continuous := continuous_id
  bottomTrace := {x | x.val∈range (bottom (U:Set P))}
  topTrace := {x | x.val∈range (top (U:Set P))}
  ends := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  depth := a-1
  depth_lt := by linarith
  deep_fixed := fun _ _ => rfl

def recast {t' : ℝ} (S : CommonStage U g a t) (h : t=t') : CommonStage U g a t' where
  carrier := S.carrier
  topology := S.topology
  homeo := S.homeo.trans (Homeomorph.setCongr (by rw [h]))
  base := S.base
  base_continuous := S.base_continuous
  bottomTrace := S.bottomTrace
  topTrace := S.topTrace
  ends := S.ends
  depth := S.depth
  depth_lt := S.depth_lt
  deep_fixed := S.deep_fixed

/-- A real regular gap changes the realization and relative cut, while every
already attached cell and its two independent provenance sets are retained. -/
def transport {b : ℝ} (S : CommonStage U g a t) (R : RegularTransport U g t b) :
    CommonStage U g a b where
  carrier := S.carrier
  topology := S.topology
  homeo := S.homeo.trans R.map
  base := S.base
  base_continuous := S.base_continuous
  bottomTrace := S.bottomTrace
  topTrace := S.topTrace
  ends := fun z => ⟨(R.map_ends (S.homeo z)).1.trans (S.ends z).1,
    (R.map_ends (S.homeo z)).2.trans (S.ends z).2⟩
  depth := min S.depth R.depth
  depth_lt := (min_le_left _ _).trans_lt S.depth_lt
  deep_fixed := by
    intro x hx
    have hs := S.deep_fixed x (hx.trans (min_le_left _ _))
    change (R.map (S.homeo (S.base x))).val=x.val
    rw [R.map_deep _ (by rw [hs]; exact hx.trans (min_le_right _ _)),hs]

omit [ChartedSpace Euclidean4 P] in
/-- Nonemptiness is transported from the actual target, not an extra premise
silently inserted into the construction. -/
theorem nonempty_iff (S : CommonStage U g a t) :
    Nonempty S.carrier ↔ Nonempty (SublevelSpace g t) :=
  ⟨fun ⟨x⟩ => ⟨S.homeo x⟩,fun ⟨x⟩ => ⟨S.homeo.symm x⟩⟩

end CommonStage
end Poincare4D.FiniteCommonCriticalAttachments
