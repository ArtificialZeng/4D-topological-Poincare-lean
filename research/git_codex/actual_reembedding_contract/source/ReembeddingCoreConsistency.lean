import ReembeddingCoreTarget

/-! Checks that the frozen target keeps the original physical block and
boundary. These are actual elementary identities, not a construction of
the mapping-cylinder homeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualReembeddingContract
open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius)
variable {n : ℕ}

theorem negativeFace_eq_raw (sign : Fin n → Bool) :
    negativeFace sign = range (FiniteKinkPlumbing.outerMark sign) :=
  FiniteCorrectedOuterMark.range_correctedMark sign

theorem negativeFace_subset_boundary (sign : Fin n → Bool) :
    negativeFace sign ⊆ FiniteKinkBoundary.boundarySet sign := by
  rw [negativeFace_eq_raw]
  rintro _ ⟨p,rfl⟩
  apply (FiniteKinkBoundary.outsideInclusion_mem_iff sign _).mpr
  apply (FiniteKinkBoundary.outsideBoundary_iff _).mpr
  exact Or.inl (mem_sphere_zero_iff_norm.mp p.1.property)

theorem positiveBoundary_subset_boundary (sign : Fin n → Bool) :
    positiveBoundary sign ⊆ FiniteKinkBoundary.boundarySet sign := by
  exact closure_minimal sdiff_subset (FiniteKinkBoundary.isClosed_boundarySet sign)

theorem coreBoundary_subset_core (sign : Fin n → Bool) :
    coreBoundary sign ⊆ range (FiniteKinkCore.coreDisk sign) := by
  rintro _ ⟨z,rfl⟩
  refine ⟨⟨(z : Plane), mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp z.property).le⟩,?_⟩
  exact (FiniteKinkCore.core_outerCircle sign z).trans
    (FiniteCorrectedOuterMark.correctedMark_center sign z).symm

theorem isCompact_negativeFace (sign : Fin n → Bool) : IsCompact (negativeFace sign) :=
  isCompact_range (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).continuous

theorem isCompact_positiveBoundary (sign : Fin n → Bool) : IsCompact (positiveBoundary sign) :=
  isClosed_closure.isCompact

end Poincare4D.ActualReembeddingContract
