import Submission.P4D.Port436
import Submission.P4D.FormalSeparatedGerms
import Submission.P4D.FormalGermSSet
import Submission.P4D.SSetIsoHomotopyTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact spatial union assembly of the original formal-germ simplicial sets.
No finite or infinite common parameter-neighborhood is presumed: the uniform
germ construction is performed on each original coordinate simplex, and its
uniqueness proves every simplicial naturality equation. -/

noncomputable section
open CategoryTheory Set
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofFormalGermSSet
open LashofRegularGermSSet (parameterMap)

namespace LashofFormalSeparatedSSet
variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q]
  {X Y : Set M}

/-- The actual two restrictions determine the original whole-union map. -/
theorem union_map_ext {K : SSet} (F G : K ⟶ formal (E := E) M Q (X ∪ Y))
    (hX : F ≫ restriction subset_union_left = G ≫ restriction subset_union_left)
    (hY : F ≫ restriction subset_union_right = G ≫ restriction subset_union_right) :
    F = G := by
  ext n x
  apply LashofFormalSeparatedGerms.union_germ_ext
  · exact congrArg (fun k => k.app n x) hX
  · exact congrArg (fun k => k.app n x) hY

/-- The uniquely pasted actual uniform germ. -/
def gluedGerm {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y) : FormalGerm (E := E) P M Q (X ∪ Y) :=
  Classical.choose (LashofFormalSeparatedGerms.exists_unique_union_germ hX hY hXY f g)

theorem gluedGerm_restrict {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y) :
    restrict subset_union_left (gluedGerm hX hY hXY f g) = f ∧
    restrict subset_union_right (gluedGerm hX hY hXY f g) = g :=
  (Classical.choose_spec
    (LashofFormalSeparatedGerms.exists_unique_union_germ hX hY hXY f g)).1

/-- Uniqueness gives all parameter reindexing equations, without choosing
representatives uniformly over an infinite simplicial set. -/
theorem gluedGerm_reparam {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [NormalSpace M] (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y) (r : C(P',P)) :
    reparam (gluedGerm hX hY hXY f g) r =
      gluedGerm hX hY hXY (reparam f r) (reparam g r) := by
  apply LashofFormalSeparatedGerms.union_germ_ext
  · rw [LashofFormalSpatialGerms.restrict_reparam,
      (gluedGerm_restrict hX hY hXY f g).1,
      (gluedGerm_restrict hX hY hXY (reparam f r) (reparam g r)).1]
  · rw [LashofFormalSpatialGerms.restrict_reparam,
      (gluedGerm_restrict hX hY hXY f g).2,
      (gluedGerm_restrict hX hY hXY (reparam f r) (reparam g r)).2]

/-- Arbitrary original simplicial parameter data on the two closed disjoint
components extend uniquely to the whole original union. -/
theorem exists_unique_union_map [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    {K : SSet} (f : K ⟶ formal (E := E) M Q X) (g : K ⟶ formal (E := E) M Q Y) :
    ∃! G : K ⟶ formal (E := E) M Q (X ∪ Y),
      G ≫ restriction subset_union_left = f ∧
      G ≫ restriction subset_union_right = g := by
  let G : K ⟶ formal (E := E) M Q (X ∪ Y) := {
    app := fun n => ↾fun x => gluedGerm hX hY hXY (f.app n x) (g.app n x)
    naturality := by
      intro n m a
      ext x
      change gluedGerm hX hY hXY (f.app m (K.map a x)) (g.app m (K.map a x)) =
        reparam (gluedGerm hX hY hXY (f.app n x) (g.app n x)) (parameterMap a.unop)
      have hf : f.app m (K.map a x) = reparam (f.app n x) (parameterMap a.unop) :=
        congrArg (fun k => k x) (f.naturality a)
      have hg : g.app m (K.map a x) = reparam (g.app n x) (parameterMap a.unop) :=
        congrArg (fun k => k x) (g.naturality a)
      exact (congrArg₂ (gluedGerm hX hY hXY) hf hg).trans
        (gluedGerm_reparam hX hY hXY (f.app n x) (g.app n x) (parameterMap a.unop)).symm }
  have hGf : G ≫ restriction subset_union_left = f := by
    ext n x
    exact (gluedGerm_restrict hX hY hXY (f.app n x) (g.app n x)).1
  have hGg : G ≫ restriction subset_union_right = g := by
    ext n x
    exact (gluedGerm_restrict hX hY hXY (f.app n x) (g.app n x)).2
  refine ⟨G,⟨hGf,hGg⟩,?_⟩
  intro G' hG'
  exact union_map_ext G' G (hG'.1.trans hGf.symm) (hG'.2.trans hGg.symm)

/-- The complete maps of both prescribed simplicial homotopies are retained,
not just their endpoints or homotopy classes. -/
theorem exists_union_homotopy [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    {K : SSet} (F0 F1 : K ⟶ formal (E := E) M Q (X ∪ Y))
    (HX : SSet.Homotopy (F0 ≫ restriction subset_union_left)
      (F1 ≫ restriction subset_union_left))
    (HY : SSet.Homotopy (F0 ≫ restriction subset_union_right)
      (F1 ≫ restriction subset_union_right)) :
    ∃ H : SSet.Homotopy F0 F1,
      H.h ≫ restriction subset_union_left = HX.h ∧
      H.h ≫ restriction subset_union_right = HY.h := by
  obtain ⟨G,⟨hGX,hGY⟩,_⟩ := exists_unique_union_map hX hY hXY HX.h HY.h
  let H : SSet.Homotopy F0 F1 := {
    h := G
    h₀ := by
      apply union_map_ext
      · rw [Category.assoc,hGX]
        exact HX.h₀
      · rw [Category.assoc,hGY]
        exact HY.h₀
    h₁ := by
      apply union_map_ext
      · rw [Category.assoc,hGX]
        exact HX.h₁
      · rw [Category.assoc,hGY]
        exact HY.h₁
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  exact ⟨H,hGX,hGY⟩

/-- Transport along a proved literal cover equation, so original inputs stay
on their original named carrier Z. -/
theorem exists_unique_cover_map [NormalSpace M] {Z : Set M}
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (hXZ : X ⊆ Z) (hYZ : Y ⊆ Z) (hcover : X ∪ Y = Z)
    {K : SSet} (f : K ⟶ formal (E := E) M Q X) (g : K ⟶ formal (E := E) M Q Y) :
    ∃! G : K ⟶ formal (E := E) M Q Z,
      G ≫ restriction hXZ = f ∧ G ≫ restriction hYZ = g := by
  subst Z
  exact exists_unique_union_map hX hY hXY f g

/-- Prescribed homotopies on the two pieces lift to the original whole named
carrier, with the original whole-carrier endpoints and both full maps fixed. -/
theorem exists_cover_homotopy [NormalSpace M] {Z : Set M}
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (hXZ : X ⊆ Z) (hYZ : Y ⊆ Z) (hcover : X ∪ Y = Z)
    {K : SSet} (F0 F1 : K ⟶ formal (E := E) M Q Z)
    (HX : SSet.Homotopy (F0 ≫ restriction hXZ) (F1 ≫ restriction hXZ))
    (HY : SSet.Homotopy (F0 ≫ restriction hYZ) (F1 ≫ restriction hYZ)) :
    ∃ H : SSet.Homotopy F0 F1,
      H.h ≫ restriction hXZ = HX.h ∧ H.h ≫ restriction hYZ = HY.h := by
  subst Z
  exact exists_union_homotopy hX hY hXY F0 F1 HX HY

end LashofFormalSeparatedSSet
#print axioms LashofFormalSeparatedSSet.union_map_ext
#print axioms LashofFormalSeparatedSSet.gluedGerm
#print axioms LashofFormalSeparatedSSet.gluedGerm_restrict
#print axioms LashofFormalSeparatedSSet.gluedGerm_reparam
#print axioms LashofFormalSeparatedSSet.exists_unique_union_map
#print axioms LashofFormalSeparatedSSet.exists_union_homotopy
#print axioms LashofFormalSeparatedSSet.exists_unique_cover_map
#print axioms LashofFormalSeparatedSSet.exists_cover_homotopy
