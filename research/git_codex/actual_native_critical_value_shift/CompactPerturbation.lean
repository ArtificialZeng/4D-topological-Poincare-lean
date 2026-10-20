import LocalBumpShift
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

/-- Compactly supported change preserves properness to the real line. -/
theorem proper_of_eqOn_compl_compact {M : Type*} [TopologicalSpace M]
    {f g : M→ℝ} (hf : IsProperMap f) (hg : Continuous g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn g f Kᶜ) : IsProperMap g := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hg,?_⟩
  intro L hL
  apply ((hf.isCompact_preimage hL).union hK).of_isClosed_subset (hL.isClosed.preimage hg)
  intro x hx
  by_cases hxK : x∈K
  · exact Or.inr hxK
  · exact Or.inl (by change f x∈L; rwa [←heq hxK])

theorem compact_sublevels_of_eqOn_compl_compact {M : Type*} [TopologicalSpace M]
    {f g : M→ℝ} (hf : ∀a:ℝ, IsCompact {x | f x≤a}) (hg : Continuous g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn g f Kᶜ) :
    ∀a:ℝ, IsCompact {x | g x≤a} := by
  intro a
  apply ((hf a).union hK).of_isClosed_subset (isClosed_Iic.preimage hg)
  intro x hx
  by_cases hxK : x∈K
  · exact Or.inr hxK
  · exact Or.inl (by change f x≤a; rwa [←heq hxK])

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] in
/-- The actual finite-on-compact critical-set hypothesis produces local
isolation; it is not left as a desired input in the native producer. -/
theorem exists_isolating_neighborhood {f : M→ℝ}
    (hfinite : ∀K:Set M,IsCompact K → {x | x∈K ∧ IsCriticalPointAt I f x}.Finite)
    {p : M} (O : Set M) (hO : IsOpen O) (hp : p∈O) :
    ∃V:Set M,IsOpen V ∧ p∈V ∧ V⊆O ∧
      ∀x∈V,IsCriticalPointAt I f x → x=p := by
  obtain ⟨β,_,hβO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I) p).mem_iff.mp
    (hO.mem_nhds hp)
  let C : Set M := {x | x∈tsupport β ∧ IsCriticalPointAt I f x}
  have hC : C.Finite := hfinite _ β.hasCompactSupport
  have hminus : (C \ {p}).Finite := hC.subset sdiff_subset
  refine ⟨interior (tsupport β) \ (C \ {p}),
    isOpen_interior.inter hminus.isClosed.isOpen_compl,?_,?_,?_⟩
  · exact ⟨mem_interior_iff_mem_nhds.mpr β.tsupport_mem_nhds,
      fun h=>h.2 (mem_singleton p)⟩
  · intro x hx
    exact hβO (interior_subset hx.1)
  · intro x hx hc
    by_contra hxp
    exact hx.2 ⟨⟨interior_subset hx.1,hc⟩,hxp⟩

end Poincare4D.ActualNativeCriticalValueShift
