import ActualIntersectionLabelTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney

theorem actual_label_eq_any_choices {V : Type u} [TopologicalSpace V]
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (W : SheetWhiskers f g) (x : ActualIntersection f g) (a b : SphereTwo)
    (ha : f a = x.val) (hb : g b = x.val)
    (p : Path W.leftAnchor a) (q : Path W.rightAnchor b) :
    actualIntersectionLabel W x = whiskeredIntersectionLabel W (ha.trans hb.symm) p q := by
  let _ : SimplyConnectedSpace SphereTwo := sphereTwo_source_simplyConnected
  have hau : a = (leftPreimage f g x).val :=
    hf (ha.trans (leftPreimage f g x).property.symm)
  have hbu : b = (rightPreimage f g x).val :=
    hg (hb.trans (rightPreimage f g x).property.symm)
  subst a
  subst b
  exact whiskered_label_source_choice W _ _ p _ q

theorem canonicalLabelChoiceTarget_holds : canonicalLabelChoiceTarget.{u} := by
  intro V _ _ f g hf hg W x a b ha hb p q
  exact actual_label_eq_any_choices f g hf hg W x a b ha hb p q

end Poincare4D.SignedWhitneyFillings
