import KinkyBlockCylinderTarget
import ActualKinkyCornerCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualReembeddingContract ActualKinkyBlockCorner
variable {n : ℕ}

theorem local_mem_positive_iff (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.localInclusion sign k p ∈ positiveBoundary sign ↔
      p ∈ GlobalPlumbingBoundaryDefs.localBoundary (sign k) := by
  constructor
  · intro h
    exact (FiniteKinkBoundary.localInclusion_mem_iff sign k p).mp
      (positiveBoundary_subset_boundary sign h)
  · intro h
    apply subset_closure
    refine ⟨(FiniteKinkBoundary.localInclusion_mem_iff sign k p).mpr h, ?_⟩
    rw [negativeFace_eq_raw]
    intro hp
    exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign)
      hp ⟨⟨k,p⟩,rfl⟩

theorem outside_mem_positive_iff (sign : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign p ∈ positiveBoundary sign ↔
      ‖(p.2 : Plane)‖ = normalRadius := by
  constructor
  · intro h
    have hb := (FiniteKinkBoundary.outsideInclusion_mem_iff sign p).mp
      (positiveBoundary_subset_boundary sign h)
    rcases (FiniteKinkBoundary.outsideBoundary_iff p).mp hb with hb | hn
    · let q : FiniteKinkPorts.OuterTorus n :=
        (⟨(p.1 : Plane),mem_sphere_zero_iff_norm.mpr hb⟩,p.2)
      have he : FiniteKinkPlumbing.outerMark sign q =
          FiniteKinkPlumbing.outsideInclusion sign p := by
        apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
        exact Prod.ext (Subtype.ext rfl) rfl
      exact positive_at_outerMark_normal_eq sign q (he.symm ▸ h)
    · exact hn
  · intro hn
    by_cases hb : ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n
    · let q : FiniteKinkPorts.OuterTorus n :=
        (⟨(p.1 : Plane),mem_sphere_zero_iff_norm.mpr hb⟩,p.2)
      have he : FiniteKinkPlumbing.outerMark sign q =
          FiniteKinkPlumbing.outsideInclusion sign p := by
        apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
        exact Prod.ext (Subtype.ext rfl) rfl
      rw [←he]
      exact outer_rim_mem_positiveBoundary sign q hn
    · apply subset_closure
      refine ⟨(FiniteKinkBoundary.outsideInclusion_mem_iff sign p).mpr
        ((FiniteKinkBoundary.outsideBoundary_iff p).mpr (Or.inr hn)), ?_⟩
      exact fun h => hb ((outside_mem_negativeFace_iff sign p).mp h)

theorem positive_cases (sign : Fin n → Bool) (a : PositiveBoundary sign) :
    (∃ k, ∃ p : GlobalPlumbingBoundaryDefs.localBoundary (sign k),
      FiniteKinkPlumbing.localInclusion sign k p.val = a.val) ∨
    (∃ p : FiniteKinkPorts.Outside n,
      ‖(p.2 : Plane)‖ = normalRadius ∧ FiniteKinkPlumbing.outsideInclusion sign p = a.val) := by
  have hcover := FiniteKinkPlumbing.inclusions_cover sign
  have h : a.val ∈ range (FiniteKinkPlumbing.localsInclusion sign) ∪
      range (FiniteKinkPlumbing.outsideInclusion sign) := hcover ▸ mem_univ a.val
  rcases h with ⟨⟨k,p⟩,he⟩ | ⟨p,he⟩
  · change FiniteKinkPlumbing.localInclusion sign k p = a.val at he
    exact Or.inl ⟨k,⟨p,(local_mem_positive_iff sign k p).mp (he.symm ▸ a.property)⟩,he⟩
  · exact Or.inr ⟨p,(outside_mem_positive_iff sign p).mp (he.symm ▸ a.property),he⟩

instance compactPositive (sign : Fin n → Bool) : CompactSpace (PositiveBoundary sign) :=
  isCompact_iff_compactSpace.mp (isCompact_positiveBoundary sign)

instance compactCore (sign : Fin n → Bool) : CompactSpace (ActualCore sign) :=
  isCompact_iff_compactSpace.mp (isCompact_range (FiniteKinkCore.coreDisk sign).continuous)

end Poincare4D.ActualKinkyBlockMappingCylinder
