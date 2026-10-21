import WhiskeredWhitneyConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney

/-- The actual ENTIRE common-image subtype of the original maps. -/
abbrev ActualIntersection {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V)) :=
  {x : V // x ∈ range f ∩ range g}

def leftPreimage {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V))
    (x : ActualIntersection f g) : {a : SphereTwo // f a = x.val} :=
  ⟨Classical.choose x.property.1,Classical.choose_spec x.property.1⟩

def rightPreimage {V : Type u} [TopologicalSpace V] (f g : C(SphereTwo,V))
    (x : ActualIntersection f g) : {b : SphereTwo // g b = x.val} :=
  ⟨Classical.choose x.property.2,Classical.choose_spec x.property.2⟩

/-- Internally choose source paths on the genuine S², using its existing
proved simple connectivity. No ambient path/nullhomotopy is chosen here. -/
def canonicalLeftSourcePath {V : Type u} [TopologicalSpace V]
    {f g : C(SphereTwo,V)} (W : SheetWhiskers f g) (x : ActualIntersection f g) :
    Path W.leftAnchor (leftPreimage f g x).val :=
  let _ : SimplyConnectedSpace SphereTwo := sphereTwo_source_simplyConnected
  PathConnectedSpace.somePath _ _

def canonicalRightSourcePath {V : Type u} [TopologicalSpace V]
    {f g : C(SphereTwo,V)} (W : SheetWhiskers f g) (x : ActualIntersection f g) :
    Path W.rightAnchor (rightPreimage f g x).val :=
  let _ : SimplyConnectedSpace SphereTwo := sphereTwo_source_simplyConnected
  PathConnectedSpace.somePath _ _

/-- Canonical choice of the previous ACTUAL label at one original common
image. It depends on fixed whiskers and x, never on a partner or a circle. -/
def actualIntersectionLabel {V : Type u} [TopologicalSpace V]
    {f g : C(SphereTwo,V)} (W : SheetWhiskers f g) (x : ActualIntersection f g) :
    FundamentalGroup V W.base :=
  whiskeredIntersectionLabel W
    ((leftPreimage f g x).property.trans (rightPreimage f g x).property.symm)
    (canonicalLeftSourcePath W x) (canonicalRightSourcePath W x)

/-- Raw CP1: equality with labels from ANY actual original preimages/source
paths. Injectivity identifies preimages; the old source-choice theorem handles
the paths. This stronger statement does not need intersection finiteness. -/
def canonicalLabelChoiceTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V)),
    Injective f → Injective g → ∀ (W : SheetWhiskers f g) (x : ActualIntersection f g)
      (a b : SphereTwo) (ha : f a = x.val) (hb : g b = x.val)
      (p : Path W.leftAnchor a) (q : Path W.rightAnchor b),
    actualIntersectionLabel W x = whiskeredIntersectionLabel W (ha.trans hb.symm) p q

end Poincare4D.SignedWhitneyFillings
