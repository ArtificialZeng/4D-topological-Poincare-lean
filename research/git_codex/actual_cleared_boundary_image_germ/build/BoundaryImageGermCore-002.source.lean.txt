import BoundaryImageGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
namespace Poincare4D.ActualClearedBoundaryImageGerm
open ManifoldArcRealization.FiniteFamilyDiskClearing

variable {N M : Type*} [TopologicalSpace N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M]

/-- One ambient open neighborhood preserves all fibers, not just the boundary
fibers. Compactness excludes both maps' remote source branches. -/
theorem compact_boundary_image_germ (f g : C(N,M)) (C : Set M)
    (hfib : ∀ x y, y ∈ C → (g x = y ↔ f x = y))
    (hgerm : ∀ x, f x ∈ C → g =ᶠ[𝓝 x] f) :
    ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f)) := by
  classical
  let U : Set N := interior {x | g x = f x}
  have hU : IsOpen U := isOpen_interior
  have hC : ∀ x, f x ∈ C → x ∈ U := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (hgerm x hx)
  have hcompact : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  let V : Set M := (f '' Uᶜ ∪ g '' Uᶜ)ᶜ
  have hV : IsOpen V :=
    ((hcompact.image f.continuous).isClosed.union
      (hcompact.image g.continuous).isClosed).isOpen_compl
  have hCV : C ⊆ V := by
    intro y hy hbad
    rcases hbad with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · exact hx (hC x (hxy.symm ▸ hy))
    · have hfx : f x = y := (hfib x y hy).mp hxy
      exact hx (hC x (hfx.symm ▸ hy))
  have hfibV : ∀ y ∈ V, ∀ x, g x = y ↔ f x = y := by
    intro y hy x
    constructor
    · intro hgy
      have hxU : x ∈ U := by
        by_contra hxn
        exact hy (Or.inr ⟨x, hxn, hgy⟩)
      have hEq : g x = f x := interior_subset (s := {x : N | g x = f x}) hxU
      exact hEq.symm.trans hgy
    · intro hfy
      have hxU : x ∈ U := by
        by_contra hxn
        exact hy (Or.inl ⟨x, hxn, hfy⟩)
      have hEq : g x = f x := interior_subset (s := {x : N | g x = f x}) hxU
      exact hEq.trans hfy
  refine ⟨V, hV, hCV, hfibV, ?_⟩
  intro y hy
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (hfibV y hy x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (hfibV y hy x).mpr hx⟩

/-- No compactness or closedness assumption on the boundary image is needed. -/
theorem boundaryAgreement_ambient_germ {ι : Type*} (f g : C(N,M))
    (δ : ι → ℂ → M) (h : BoundaryAgreement f g δ) :
    ∃ V : Set M, IsOpen V ∧ boundaries δ ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f)) :=
  compact_boundary_image_germ f g (boundaries δ) h.1 h.2

end Poincare4D.ActualClearedBoundaryImageGerm
