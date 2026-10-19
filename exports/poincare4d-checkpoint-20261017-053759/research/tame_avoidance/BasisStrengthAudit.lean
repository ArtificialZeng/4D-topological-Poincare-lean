import Poincare4D.TameAvoidance

open Set Topology
open scoped Topology

namespace Poincare4D.TameAvoidance.BasisStrengthAudit

/-- The whole-set basis hypothesis implies local compactness of the obstacle
subspace. This documents its strength for nonclosed sigma-compact obstacles. -/
theorem weaklyLocallyCompactSpace_of_hasClopenCellBasis
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : HasClopenCellBasis A) : WeaklyLocallyCompactSpace A where
  exists_compact_mem_nhds x := by
    obtain ⟨φ, hφ, hxφ, -, hcompact⟩ :=
      hA x x.property univ isOpen_univ (mem_univ x)
    let V : Set A := Subtype.val ⁻¹' range φ
    have hVcompact : IsCompact V := by
      rw [Subtype.isCompact_iff]
      have himage : Subtype.val '' V = A ∩ range φ := by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.property, ha⟩
        · intro hz
          exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      rw [himage]
      exact hcompact
    exact ⟨V, hVcompact,
      (hφ.isOpen_range.preimage continuous_subtype_val).mem_nhds hxφ⟩

theorem locallyCompactSpace_of_hasClopenCellBasis
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : HasClopenCellBasis A) : LocallyCompactSpace A := by
  let : WeaklyLocallyCompactSpace A := weaklyLocallyCompactSpace_of_hasClopenCellBasis hA
  infer_instance

#print axioms weaklyLocallyCompactSpace_of_hasClopenCellBasis
#print axioms locallyCompactSpace_of_hasClopenCellBasis

end Poincare4D.TameAvoidance.BasisStrengthAudit
