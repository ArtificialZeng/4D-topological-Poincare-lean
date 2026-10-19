import RegularCollarGluing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.RegularCollarAttachment
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open ActualNativeRegularSlabProducts
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) (hab : a≤b)

/-- The actual whole original product collar is part of the source, including
both original end traces. The quotient lower inclusion is literal. -/
structure NativeCollarData where
  product : ProductCollar g a b hab
  realization : CollarAttachment g a b hab product
  bottom_collar : ∀q, (product.homeo q).val∈range (bottom (U:Set P)) ↔
    q.1.val∈range (bottom (U:Set P))
  top_collar : ∀q, (product.homeo q).val∈range (top (U:Set P)) ↔
    q.1.val∈range (top (U:Set P))

namespace NativeCollarData
variable {U g a b hab} (D : NativeCollarData U g a b hab)

omit [ChartedSpace Euclidean4 P] in
theorem ends (z : source g a b hab) :
    ((D.realization.homeo z).val∈range (bottom (U:Set P)) ↔
      z∈sourceTrace g a b hab (range (bottom (U:Set P)))) ∧
    ((D.realization.homeo z).val∈range (top (U:Set P)) ↔
      z∈sourceTrace g a b hab (range (top (U:Set P)))) :=
  ⟨D.realization.trace_iff _ D.bottom_collar z,D.realization.trace_iff _ D.top_collar z⟩

omit [ChartedSpace Euclidean4 P] in
theorem new_point (hlt : a<b) (q : level g a) :
    ∃z : source g a b hab,
      z∉range (adjunctionLower (i:=face g a b hab) (attaching g a)) ∧
      g (D.realization.homeo z).val=b := by
  refine ⟨adjunctionCell (face g a b hab) (attaching g a) (q,⟨b,hab,le_rfl⟩),
    D.realization.upper_face_outside_lower hlt q,?_⟩
  exact D.realization.collar_level _

end NativeCollarData

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- Actual regular-collar attachment from the ORIGINAL g and both original
end functions. The actual whole slab product and complete-flow face formula
are internally produced; no desired product, collar map, flow, full-level atlas
or boundaryless structure on W is a premise. ALL old lower points are fixed. -/
theorem exists_actual_regular_collar_attachment
    (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hlt : a<b)
    (hreg : ∀x, g x∈Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (NativeCollarData U g a b hlt.le) := by
  obtain ⟨_V,_hV,_hcompact,_hrate,_hbounds,_htan,_hnonzero,_hlocal,_hcomplete,
    Φ,hzero,_hcurve,_hadd,_hcont,_hends,_hstationary,H,hpoint,_hipoint,_htime,hlevel,hB,hT⟩ :=
    has_actual_native_regular_slab_product U g f₀ f₁ hg hsub hbottom htop
      a b hlt hreg hBreg hTreg
  let C : ProductCollar g a b hlt.le := {
    homeo := H
    face_value := by
      intro q
      change (H (q,⟨a,le_rfl,hlt.le⟩)).val=q.val
      rw [hpoint,sub_self,hzero]
    level_value := hlevel }
  obtain ⟨E⟩ := exists_collar_attachment g a b hlt.le C hg.continuous (hsub b)
  exact ⟨⟨C,E,hB,hT⟩⟩

end Poincare4D.RegularCollarAttachment
