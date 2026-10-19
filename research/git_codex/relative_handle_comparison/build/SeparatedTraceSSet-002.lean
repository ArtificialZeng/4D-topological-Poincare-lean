import SeparatedTraceGerms
import RegularGermSSet
import SSetIsoHomotopyTransport

/-! Exact spatial union assembly of the original regular-germ simplicial sets.
No finite or infinite common parameter-neighborhood is presumed: the uniform
germ construction is performed on each original coordinate simplex, and its
uniqueness proves every simplicial naturality equation. -/

noncomputable section
open CategoryTheory Set
open scoped ContinuousMap
open LashofRegularGerms LashofLocalGermRestriction LashofRegularGermSSet

namespace LashofSeparatedTraceSSet
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {X Y : Set M}

/-- The actual two restrictions determine the original whole-union map. -/
theorem union_map_ext {K : SSet} (F G : K ⟶ regular M Q (X ∪ Y))
    (hX : F ≫ restriction subset_union_left = G ≫ restriction subset_union_left)
    (hY : F ≫ restriction subset_union_right = G ≫ restriction subset_union_right) :
    F = G := by
  ext n x
  apply LashofSeparatedTraceGerms.union_germ_ext
  · exact congrArg (fun k => k.app n x) hX
  · exact congrArg (fun k => k.app n x) hY

/-- The uniquely pasted actual uniform germ. -/
def gluedGerm {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : Germ P M Q X) (g : Germ P M Q Y) : Germ P M Q (X ∪ Y) :=
  Classical.choose (LashofSeparatedTraceGerms.exists_unique_union_germ hX hY hXY f g)

theorem gluedGerm_restrict {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : Germ P M Q X) (g : Germ P M Q Y) :
    restrict subset_union_left (gluedGerm hX hY hXY f g) = f ∧
    restrict subset_union_right (gluedGerm hX hY hXY f g) = g :=
  (Classical.choose_spec
    (LashofSeparatedTraceGerms.exists_unique_union_germ hX hY hXY f g)).1

/-- Uniqueness gives all parameter reindexing equations, without choosing
representatives uniformly over an infinite simplicial set. -/
theorem gluedGerm_reparam {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [NormalSpace M] (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : Germ P M Q X) (g : Germ P M Q Y) (r : C(P',P)) :
    reparam (gluedGerm hX hY hXY f g) r =
      gluedGerm hX hY hXY (reparam f r) (reparam g r) := by
  apply LashofSeparatedTraceGerms.union_germ_ext
  · rw [LashofLocalStandardFaces.restrict_reparam,
      (gluedGerm_restrict hX hY hXY f g).1,
      (gluedGerm_restrict hX hY hXY (reparam f r) (reparam g r)).1]
  · rw [LashofLocalStandardFaces.restrict_reparam,
      (gluedGerm_restrict hX hY hXY f g).2,
      (gluedGerm_restrict hX hY hXY (reparam f r) (reparam g r)).2]

/-- Arbitrary original simplicial parameter data on the two closed disjoint
components extend uniquely to the whole original union. -/
theorem exists_unique_union_map [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    {K : SSet} (f : K ⟶ regular M Q X) (g : K ⟶ regular M Q Y) :
    ∃! G : K ⟶ regular M Q (X ∪ Y),
      G ≫ restriction subset_union_left = f ∧
      G ≫ restriction subset_union_right = g := by
  let G : K ⟶ regular M Q (X ∪ Y) := {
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

end LashofSeparatedTraceSSet
#print axioms LashofSeparatedTraceSSet.union_map_ext
#print axioms LashofSeparatedTraceSSet.gluedGerm
#print axioms LashofSeparatedTraceSSet.gluedGerm_restrict
#print axioms LashofSeparatedTraceSSet.gluedGerm_reparam
#print axioms LashofSeparatedTraceSSet.exists_unique_union_map
