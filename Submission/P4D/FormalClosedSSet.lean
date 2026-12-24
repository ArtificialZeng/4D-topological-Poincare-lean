import Submission.P4D.Port436
import Submission.P4D.FormalClosedGluing
import Submission.P4D.FormalSeparatedSSet
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofFormalGermSSet
open LashofRegularGermSSet (parameterMap)

namespace LashofFormalClosedSSet
variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {X Y : Set M}

/-- The literal restriction maps compose, including all original simplices. -/
theorem restriction_comp {A B C : Set M} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    restriction (E := E) (Q := Q) hBC ≫ restriction hAB = restriction (hAB.trans hBC) := by
  ext n F
  obtain ⟨R,rfl⟩ := exists_representative F
  rfl

def gluedGerm {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y)
    (hfg : restrict inter_subset_left f = restrict inter_subset_right g) :
    FormalGerm (E := E) P M Q (X ∪ Y) :=
  Classical.choose (LashofFormalClosedGluing.exists_unique_union_germ hX hY f g hfg)

theorem gluedGerm_restrict {P : Type*} [TopologicalSpace P] [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y)
    (hfg : restrict inter_subset_left f = restrict inter_subset_right g) :
    restrict subset_union_left (gluedGerm hX hY f g hfg) = f ∧
    restrict subset_union_right (gluedGerm hX hY f g hfg) = g :=
  (Classical.choose_spec
    (LashofFormalClosedGluing.exists_unique_union_germ hX hY f g hfg)).1

/-- Actual original simplicial maps paste from strict equality only on the
closed overlap; naturality follows from uniqueness of genuine uniform germs. -/
theorem exists_unique_union_map [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) {K : SSet}
    (f : K ⟶ formal (E := E) M Q X) (g : K ⟶ formal (E := E) M Q Y)
    (hfg : f ≫ restriction inter_subset_left = g ≫ restriction inter_subset_right) :
    ∃! G : K ⟶ formal (E := E) M Q (X ∪ Y),
      G ≫ restriction subset_union_left = f ∧ G ≫ restriction subset_union_right = g := by
  have hc n x : restrict inter_subset_left (f.app n x) =
      restrict inter_subset_right (g.app n x) := congrArg (fun k => k.app n x) hfg
  let G : K ⟶ formal (E := E) M Q (X ∪ Y) := {
    app := fun n => ↾fun x => gluedGerm hX hY (f.app n x) (g.app n x) (hc n x)
    naturality := by
      intro n m a
      ext x
      change gluedGerm hX hY (f.app m (K.map a x)) (g.app m (K.map a x)) (hc m (K.map a x)) =
        reparam (gluedGerm hX hY (f.app n x) (g.app n x) (hc n x)) (parameterMap a.unop)
      apply LashofFormalSeparatedGerms.union_germ_ext
      · exact (gluedGerm_restrict hX hY (f.app m (K.map a x))
          (g.app m (K.map a x)) (hc m (K.map a x))).1.trans
          ((congrArg (fun k => k x) (f.naturality a)).trans
            ((LashofFormalSpatialGerms.restrict_reparam subset_union_left _ (parameterMap a.unop)).trans
              (congrArg (fun F => reparam F (parameterMap a.unop))
                (gluedGerm_restrict hX hY (f.app n x) (g.app n x) (hc n x)).1)).symm)
      · exact (gluedGerm_restrict hX hY (f.app m (K.map a x))
          (g.app m (K.map a x)) (hc m (K.map a x))).2.trans
          ((congrArg (fun k => k x) (g.naturality a)).trans
            ((LashofFormalSpatialGerms.restrict_reparam subset_union_right _ (parameterMap a.unop)).trans
              (congrArg (fun F => reparam F (parameterMap a.unop))
                (gluedGerm_restrict hX hY (f.app n x) (g.app n x) (hc n x)).2)).symm) }
  have hGf : G ≫ restriction subset_union_left = f := by
    ext n x
    exact (gluedGerm_restrict hX hY (f.app n x) (g.app n x) (hc n x)).1
  have hGg : G ≫ restriction subset_union_right = g := by
    ext n x
    exact (gluedGerm_restrict hX hY (f.app n x) (g.app n x) (hc n x)).2
  refine ⟨G,⟨hGf,hGg⟩,?_⟩
  intro G' hG'
  exact LashofFormalSeparatedSSet.union_map_ext G' G
    (hG'.1.trans hGf.symm) (hG'.2.trans hGg.symm)

/-- The actual restriction square is a strict categorical pullback. -/
theorem restriction_isPullback [NormalSpace M] (hX : IsClosed X) (hY : IsClosed Y) :
    IsPullback
      (restriction (E := E) (Q := Q) (show X ⊆ X ∪ Y from subset_union_left))
      (restriction (E := E) (Q := Q) (show Y ⊆ X ∪ Y from subset_union_right))
      (restriction (E := E) (Q := Q) (show X ∩ Y ⊆ X from inter_subset_left))
      (restriction (E := E) (Q := Q) (show X ∩ Y ⊆ Y from inter_subset_right)) := by
  have square : restriction (E := E) (Q := Q) (show X ⊆ X ∪ Y from subset_union_left) ≫
      restriction inter_subset_left =
      restriction (E := E) (Q := Q) (show Y ⊆ X ∪ Y from subset_union_right) ≫
      restriction inter_subset_right := by rw [restriction_comp,restriction_comp]
  let lift := fun s : PullbackCone
      (restriction (E := E) (Q := Q) (show X ∩ Y ⊆ X from inter_subset_left))
      (restriction (E := E) (Q := Q) (show X ∩ Y ⊆ Y from inter_subset_right)) =>
    Classical.choose (exists_unique_union_map hX hY s.fst s.snd s.condition)
  apply IsPullback.of_isLimit (PullbackCone.IsLimit.mk square lift ?_ ?_ ?_)
  · intro s
    exact (Classical.choose_spec (exists_unique_union_map hX hY s.fst s.snd s.condition)).1.1
  · intro s
    exact (Classical.choose_spec (exists_unique_union_map hX hY s.fst s.snd s.condition)).1.2
  · intro s m hm₁ hm₂
    exact (Classical.choose_spec (exists_unique_union_map hX hY s.fst s.snd s.condition)).2
      m ⟨hm₁,hm₂⟩

/-- Original whole homotopies paste when their full maps agree on the overlap. -/
theorem exists_union_homotopy [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) {K : SSet}
    (F0 F1 : K ⟶ formal (E := E) M Q (X ∪ Y))
    (HX : SSet.Homotopy (F0 ≫ restriction subset_union_left) (F1 ≫ restriction subset_union_left))
    (HY : SSet.Homotopy (F0 ≫ restriction subset_union_right) (F1 ≫ restriction subset_union_right))
    (hXY : HX.h ≫ restriction inter_subset_left = HY.h ≫ restriction inter_subset_right) :
    ∃ H : SSet.Homotopy F0 F1,
      H.h ≫ restriction subset_union_left = HX.h ∧
      H.h ≫ restriction subset_union_right = HY.h := by
  obtain ⟨G,⟨hGX,hGY⟩,_⟩ := exists_unique_union_map hX hY HX.h HY.h hXY
  let H : SSet.Homotopy F0 F1 := {
    h := G
    h₀ := by
      apply LashofFormalSeparatedSSet.union_map_ext
      · rw [Category.assoc,hGX]; exact HX.h₀
      · rw [Category.assoc,hGY]; exact HY.h₀
    h₁ := by
      apply LashofFormalSeparatedSSet.union_map_ext
      · rw [Category.assoc,hGX]; exact HX.h₁
      · rw [Category.assoc,hGY]; exact HY.h₁
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  exact ⟨H,hGX,hGY⟩

end LashofFormalClosedSSet
#print axioms LashofFormalClosedSSet.restriction_comp
#print axioms LashofFormalClosedSSet.gluedGerm
#print axioms LashofFormalClosedSSet.gluedGerm_restrict
#print axioms LashofFormalClosedSSet.exists_unique_union_map
#print axioms LashofFormalClosedSSet.restriction_isPullback
#print axioms LashofFormalClosedSSet.exists_union_homotopy
