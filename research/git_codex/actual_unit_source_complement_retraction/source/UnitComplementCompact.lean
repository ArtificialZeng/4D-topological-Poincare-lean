import UnitComplementCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourceComplementRetraction
open Set Function Filter Metric Topology
variable (P : OpenPartialHomeomorph Plane ℂ)
  (hrect : rectangle⊆P.source)
  (hside : ∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2)
include hrect hside in
lemma unchanged_compact : IsCompact (unchanged P) := by
  obtain ⟨R,hR,hfix⟩ := unitSourceComplementRetractionTarget_holds P hrect hside
  let : CompactSpace UnitDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let r : UnitDisk → ℂ := fun z=>(R z).val.val
  have hr : Continuous r := continuous_subtype_val.comp (continuous_subtype_val.comp hR)
  have hEq : Set.range r=unchanged P := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨(R w).val.property,(R w).property⟩
    · intro hz
      refine ⟨⟨z,hz.1⟩,?_⟩
      exact congrArg (fun q : UnitComplement P=>q.val.val) (hfix ⟨⟨z,hz.1⟩,hz.2⟩)
  rw [←hEq]
  exact isCompact_range hr
include hrect hside in
lemma unchanged_closed : IsClosed (unchanged P) := (unchanged_compact P hrect hside).isClosed
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.unchanged_compact
