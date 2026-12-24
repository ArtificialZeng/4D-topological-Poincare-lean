import Submission.P4D.Port436
import Submission.P4D.RegularClosedSSet
import Submission.P4D.FormalClosedSSet
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory
open LashofFormalSpatialGerms

namespace LashofDifferentialClosedGluing
variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {X Y : Set M}

section Germs
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

theorem differential_overlap
    (f : LashofRegularGerms.Germ P M Q X) (g : LashofRegularGerms.Germ P M Q Y)
    (hfg : LashofLocalGermRestriction.restrict inter_subset_left f =
      LashofLocalGermRestriction.restrict inter_subset_right g) :
    restrict inter_subset_left (regularDifferential (E := E) f) =
      restrict inter_subset_right (regularDifferential (E := E) g) := by
  rw [← regularDifferential_restrict, ← regularDifferential_restrict, hfg]

/-- Differentiating the original glued germ equals the unique formal gluing
of the actual two differentials, with no realization or compatibility premise. -/
theorem differential_gluedGerm (hX : IsClosed X) (hY : IsClosed Y)
    (f : LashofRegularGerms.Germ P M Q X) (g : LashofRegularGerms.Germ P M Q Y)
    (hfg : LashofLocalGermRestriction.restrict inter_subset_left f =
      LashofLocalGermRestriction.restrict inter_subset_right g) :
    regularDifferential (E := E) (LashofRegularClosedSSet.gluedGerm hX hY f g hfg) =
      LashofFormalClosedSSet.gluedGerm hX hY
        (regularDifferential (E := E) f) (regularDifferential (E := E) g)
        (differential_overlap f g hfg) := by
  apply LashofFormalSeparatedGerms.union_germ_ext
  · rw [← regularDifferential_restrict,
      (LashofRegularClosedSSet.gluedGerm_restrict hX hY f g hfg).1,
      (LashofFormalClosedSSet.gluedGerm_restrict hX hY _ _ _).1]
  · rw [← regularDifferential_restrict,
      (LashofRegularClosedSSet.gluedGerm_restrict hX hY f g hfg).2,
      (LashofFormalClosedSSet.gluedGerm_restrict hX hY _ _ _).2]
end Germs

open LashofFormalGermSSet (formal differential)
open LashofRegularGermSSet (regular)

/-- Original compatible regular maps and their actual differentials paste
simultaneously; the resulting full simplicial maps commute with differential. -/
theorem exists_compatible_union_maps (hX : IsClosed X) (hY : IsClosed Y) {K : SSet}
    (f : K ⟶ regular M Q X) (g : K ⟶ regular M Q Y)
    (hfg : f ≫ LashofRegularGermSSet.restriction inter_subset_left =
      g ≫ LashofRegularGermSSet.restriction inter_subset_right) :
    ∃ G : K ⟶ regular M Q (X ∪ Y),
      G ≫ LashofRegularGermSSet.restriction subset_union_left = f ∧
      G ≫ LashofRegularGermSSet.restriction subset_union_right = g ∧
      ∃ H : K ⟶ formal (E := E) M Q (X ∪ Y),
        H ≫ LashofFormalGermSSet.restriction subset_union_left = f ≫ differential M Q X ∧
        H ≫ LashofFormalGermSSet.restriction subset_union_right = g ≫ differential M Q Y ∧
        G ≫ differential M Q (X ∪ Y) = H := by
  have hc : (f ≫ differential (E := E) M Q X) ≫
      LashofFormalGermSSet.restriction inter_subset_left =
      (g ≫ differential (E := E) M Q Y) ≫
      LashofFormalGermSSet.restriction inter_subset_right := by
    rw [Category.assoc, ← LashofFormalGermSSet.differential_restriction,
      ← Category.assoc, hfg, Category.assoc,
      LashofFormalGermSSet.differential_restriction, ← Category.assoc]
  obtain ⟨G,⟨hGX,hGY⟩,_⟩ := LashofRegularClosedSSet.exists_unique_union_map hX hY f g hfg
  obtain ⟨H,⟨hHX,hHY⟩,_⟩ := LashofFormalClosedSSet.exists_unique_union_map hX hY
    (f ≫ differential M Q X) (g ≫ differential M Q Y) hc
  refine ⟨G,hGX,hGY,H,hHX,hHY,?_⟩
  apply LashofFormalSeparatedSSet.union_map_ext
  · rw [Category.assoc, ← LashofFormalGermSSet.differential_restriction,
      ← Category.assoc,hGX,hHX]
  · rw [Category.assoc, ← LashofFormalGermSSet.differential_restriction,
      ← Category.assoc,hGY,hHY]

/-- The entire pasted regular homotopy differentiates to the pasted formal
homotopy. The identities retain the whole cylinder maps, not only endpoints. -/
theorem exists_compatible_union_homotopies (hX : IsClosed X) (hY : IsClosed Y) {K : SSet}
    (F0 F1 : K ⟶ regular M Q (X ∪ Y))
    (HX : SSet.Homotopy
      (F0 ≫ LashofRegularGermSSet.restriction subset_union_left)
      (F1 ≫ LashofRegularGermSSet.restriction subset_union_left))
    (HY : SSet.Homotopy
      (F0 ≫ LashofRegularGermSSet.restriction subset_union_right)
      (F1 ≫ LashofRegularGermSSet.restriction subset_union_right))
    (hXY : HX.h ≫ LashofRegularGermSSet.restriction inter_subset_left =
      HY.h ≫ LashofRegularGermSSet.restriction inter_subset_right) :
    ∃ H : SSet.Homotopy F0 F1,
      H.h ≫ LashofRegularGermSSet.restriction subset_union_left = HX.h ∧
      H.h ≫ LashofRegularGermSSet.restriction subset_union_right = HY.h ∧
      ∃ D : SSet.Homotopy
        (F0 ≫ differential (E := E) M Q (X ∪ Y))
        (F1 ≫ differential (E := E) M Q (X ∪ Y)),
        D.h = H.h ≫ differential M Q (X ∪ Y) ∧
        D.h ≫ LashofFormalGermSSet.restriction subset_union_left =
          HX.h ≫ differential M Q X ∧
        D.h ≫ LashofFormalGermSSet.restriction subset_union_right =
          HY.h ≫ differential M Q Y := by
  obtain ⟨H,hHX,hHY⟩ := LashofRegularClosedSSet.exists_union_homotopy hX hY F0 F1 HX HY hXY
  let D : SSet.Homotopy
      (F0 ≫ differential (E := E) M Q (X ∪ Y))
      (F1 ≫ differential (E := E) M Q (X ∪ Y)) := {
    h := H.h ≫ differential M Q (X ∪ Y)
    h₀ := by rw [← Category.assoc,H.h₀]; rfl
    h₁ := by rw [← Category.assoc,H.h₁]; rfl
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  refine ⟨H,hHX,hHY,D,rfl,?_,?_⟩
  · change (H.h ≫ differential M Q (X ∪ Y)) ≫ _ = _
    rw [Category.assoc, ← LashofFormalGermSSet.differential_restriction,
      ← Category.assoc,hHX]
  · change (H.h ≫ differential M Q (X ∪ Y)) ≫ _ = _
    rw [Category.assoc, ← LashofFormalGermSSet.differential_restriction,
      ← Category.assoc,hHY]

end LashofDifferentialClosedGluing
#print axioms LashofDifferentialClosedGluing.differential_overlap
#print axioms LashofDifferentialClosedGluing.differential_gluedGerm
#print axioms LashofDifferentialClosedGluing.exists_compatible_union_maps
#print axioms LashofDifferentialClosedGluing.exists_compatible_union_homotopies
