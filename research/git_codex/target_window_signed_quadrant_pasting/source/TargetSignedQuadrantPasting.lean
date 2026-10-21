import TargetSignedQuadrantBranches

/-! Pasting the four original signed products along the actual closed cuts.
The global map is continuous and bijective, rather than just a collection
of independently chosen quadrant maps. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

def pastedFunction (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : (torSurf × unitInterval) → targetWindowCoord s :=
  Set.liftCover (sourceSlab s) (fun i => branch s H i) (branch_overlap s H laws) (sourceSlabs_cover s)

theorem pastedFunction_branch (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (i : Signs) (p : sourceSlab s i) :
    pastedFunction s H laws p.val = branch s H i p := Set.liftCover_coe p

theorem continuous_pastedFunction (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : Continuous (pastedFunction s H laws) := by
  apply (locallyFinite_of_finite (sourceSlab s)).continuous (sourceSlabs_cover s) (sourceSlab_isClosed s)
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : sourceSlab s i => pastedFunction s H laws p.val)
  have he : (fun p : sourceSlab s i => pastedFunction s H laws p.val) = branch s H i :=
    funext (pastedFunction_branch s H laws i)
  rw [he]
  exact (branch s H i).continuous

theorem pastedFunction_surjective (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : Function.Surjective (pastedFunction s H laws) := by
  intro z
  obtain ⟨a,b,hq⟩ := quadrant_exists z.val
  let zz : cell s a b := ⟨z.val,z.property,hq⟩
  obtain ⟨⟨m,t⟩,hm⟩ := (signedProduct s H (a,b)).surjective zz
  refine ⟨(m.val,t),?_⟩
  rw [pastedFunction_branch s H laws (a,b) ⟨(m.val,t),m.property⟩]
  apply Subtype.ext
  change (signedProduct s H (a,b) (m,t)).val = z.val
  exact congrArg Subtype.val hm

theorem pastedFunction_injective (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : Function.Injective (pastedFunction s H laws) := by
  intro p q he
  obtain ⟨a,b,hp⟩ := quadrant_exists (floorValue s p.1)
  obtain ⟨u,v,hq⟩ := quadrant_exists (floorValue s q.1)
  let i : Signs := (a,b)
  let j : Signs := (u,v)
  let P : sourceSlab s i := ⟨p,hp⟩
  let Q : sourceSlab s j := ⟨q,hq⟩
  have hb : branch s H i P = branch s H j Q := by
    rw [← pastedFunction_branch s H laws i P,← pastedFunction_branch s H laws j Q]
    exact he
  have hnormal : H (positiveSource s i P) = H (positiveSource s j Q) := by
    apply Subtype.ext
    have hz1 := branch_quadrant s H i P
    have hz2 : (branch s H i P).val ∈ quadrant j.1 j.2 := by
      rw [hb]
      exact branch_quadrant s H j Q
    have hn := physicalReflect_overlap i.1 i.2 j.1 j.2
      (branch s H i P).val (branch s H i P).val hz1 hz2 (fun h => h) (fun h => h)
    have hi : physicalReflect i.1 i.2 (branch s H i P).val =
        (H (positiveSource s i P)).val := by
      rw [branch_val,physicalReflect_involutive]
    have hj : physicalReflect j.1 j.2 (branch s H i P).val =
        (H (positiveSource s j Q)).val := by
      rw [hb,branch_val,physicalReflect_involutive]
    exact hi.symm.trans (hn.trans hj)
  have hsource := H.injective hnormal
  have htime : p.2 = q.2 := by
    exact congrArg (fun z : floorDomain s false false × unitInterval => z.2) hsource
  have hfirst := congrArg Prod.fst hsource
  have hvalue : floorValue s (positiveSource s i P).1.val =
      floorValue s (positiveSource s j Q).1.val := congrArg (fun m => floorValue s m.val) hfirst
  have hrefl : physicalReflect i.1 i.2 (H (positiveSource s i P)).val =
      physicalReflect j.1 j.2 (H (positiveSource s i P)).val := by
    have hh := congrArg Subtype.val hb
    rw [branch_val,branch_val,← hnormal] at hh
    exact hh
  have hback := physicalReflect_zero_transfer i.1 i.2 j.1 j.2
    (floorValue s (positiveSource s i P).1.val) (H (positiveSource s i P)).val
    (fun h => (laws.real_cut _ _).mp h) (fun h => (laws.imag_cut _ _).mp h) hrefl
  apply Prod.ext
  · apply floorValue_injective s
    calc floorValue s p.1 = physicalReflect i.1 i.2
          (floorValue s (positiveSource s i P).1.val) := by
            rw [positiveSource_floor,physicalReflect_involutive]
       _ = physicalReflect j.1 j.2 (floorValue s (positiveSource s i P).1.val) := hback
       _ = physicalReflect j.1 j.2 (floorValue s (positiveSource s j Q).1.val) := by rw [hvalue]
       _ = floorValue s q.1 := by rw [positiveSource_floor,physicalReflect_involutive]
  · exact htime

/-- A single actual global homeomorphism obtained from the positive-cell data. -/
def pastedHomeomorph (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : (torSurf × unitInterval) ≃ₜ targetWindowCoord s := by
  have : CompactSpace (floorSurf (xor s true)) :=
    isCompact_iff_compactSpace.mp (isCompact_floorSurf (xor s true))
  have : CompactSpace torSurf := (floorSurfHomeo (xor s true)).compactSpace
  exact (continuous_pastedFunction s H laws).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (pastedFunction s H laws)
      ⟨pastedFunction_injective s H laws,pastedFunction_surjective s H laws⟩)

theorem pastedHomeomorph_apply (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (p : torSurf × unitInterval) :
    pastedHomeomorph s H laws p = pastedFunction s H laws p := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
