import LevelSlices

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelTransport
open ProperCobordism RegularCollarAttachment NativeComparisonTransport
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ} {hab : a≤b}

/-- Every slice retains the literal two physical ends of the SAME W. -/
theorem slice_ends (D : NativeCollarData U g a b hab)
    (t : ℝ) (ht : t∈Icc a b) (x : level g a) :
    ((sliceHomeomorph D.product t ht x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((sliceHomeomorph D.product t ht x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  ⟨D.bottom_collar (x,⟨t,ht⟩),D.top_collar (x,⟨t,ht⟩)⟩

theorem between_ends (D : NativeCollarData U g a b hab)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b) (x : level g s) :
    ((between D.product s hs t ht x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((between D.product s hs t ht x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) := by
  let q := (sliceHomeomorph D.product s hs).symm x
  have hS := slice_ends D s hs q
  have hT := slice_ends D t ht q
  have hpoint : sliceHomeomorph D.product s hs q=x := Homeomorph.apply_symm_apply _ _
  rw [hpoint] at hS
  exact ⟨hT.1.trans hS.1.symm,hT.2.trans hS.2.symm⟩

/-- Jointly continuous motion in the original W retains end membership
throughout the whole time band, not only at its endpoints. -/
theorem sweep_ends (D : NativeCollarData U g a b hab)
    (s : ℝ) (hs : s∈Icc a b) (q : level g s × times a b) :
    (sweep D.product s hs q∈range (bottom (U:Set P)) ↔
      q.1.val∈range (bottom (U:Set P))) ∧
    (sweep D.product s hs q∈range (top (U:Set P)) ↔
      q.1.val∈range (top (U:Set P))) :=
  between_ends D s hs q.2.val q.2.property q.1

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- ORIGINAL-g producer of one actual simultaneous regular-level transport
family, joint continuous sweep, physical-end preservation and exact cocycle.
No desired product, transport, flow, boundary certificate or level atlas is an
input. This is topological transport, not an asserted smooth flow or isotopy. -/
theorem exists_actual_regular_level_transport
    (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hlt : a<b)
    (hreg : ∀x, g x∈Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃D : NativeCollarData U g a b hlt.le,
      (∀s hs t ht x,
        ((between D.product s hs t ht x).val∈range (bottom (U:Set P)) ↔
          x.val∈range (bottom (U:Set P))) ∧
        ((between D.product s hs t ht x).val∈range (top (U:Set P)) ↔
          x.val∈range (top (U:Set P)))) ∧
      (∀r hr s hs t ht x,
        between D.product s hs t ht (between D.product r hr s hs x)=
          between D.product r hr t ht x) ∧
      (∀s hs, Continuous (sweep D.product s hs)) ∧
      (∀s hs q, g (sweep D.product s hs q)=q.2.val) ∧
      ∀s hs q,
        (sweep D.product s hs q∈range (bottom (U:Set P)) ↔
          q.1.val∈range (bottom (U:Set P))) ∧
        (sweep D.product s hs q∈range (top (U:Set P)) ↔
          q.1.val∈range (top (U:Set P))) := by
  obtain ⟨D⟩ := exists_actual_regular_collar_attachment U g a b
    f₀ f₁ hg hsub hbottom htop hlt hreg hBreg hTreg
  exact ⟨D,between_ends D,between_comp D.product,continuous_sweep D.product,
    sweep_level D.product,sweep_ends D⟩

end Poincare4D.RegularLevelTransport
