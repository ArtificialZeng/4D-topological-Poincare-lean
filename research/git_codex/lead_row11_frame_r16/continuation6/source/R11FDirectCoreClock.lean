import R11FCanonicalExitR3
import R11FOnCoreTransport

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed}

private def canonicalDirectFlowAt (C : CanonicalReturns seed) (i : ℕ) :
    DirectFlowR3 C.joint.flowExport.flow C.h3.toR3.a i :=
  (C.h3.toR3.prov.1.2.2.2.1 i).some

def minusCoreEnd (C : CanonicalReturns seed) (i : ℕ) :
    C((C.h3.toR3.a.ksrc (i+1)).minusCore,W U) :=
  ⟨fun x => ((C.h3.toR3.T.Xsystem i).pushMinus
      ((C.h3.toR3.a.ksrc (i+1)).minusIso x)).val,
    continuous_subtype_val.comp (((C.h3.toR3.T.Xsystem i).pushMinus).continuous.comp
      (C.h3.toR3.a.ksrc (i+1)).minusIso.continuous)⟩

theorem minusCoreEnd_level (C : CanonicalReturns seed) (i : ℕ)
    (x : (C.h3.toR3.a.ksrc (i+1)).minusCore) :
    minusCoreEnd C i x ∈ C.h3.toR3.T.M2 i :=
  C.h3.toR3.T.M1inM2 i ((C.h3.toR3.T.Xsystem i).pushMinus
    ((C.h3.toR3.a.ksrc (i+1)).minusIso x)).property

private def coreInclusion (b : CanonicalBAction C) (i : ℕ) (c : (canonicalR3World C).M i)
    {V : Type} [TopologicalSpace V] (p : C(V,Sphere2))
    (h : ∀ s, minusSource (canonicalR3World C) b i c (p s) ∈ (C.h3.toR3.a.ksrc (i+1)).minusCore) :
    C(V,(C.h3.toR3.a.ksrc (i+1)).minusCore) :=
  ⟨fun s => ⟨minusSource (canonicalR3World C) b i c (p s),h s⟩,
    ((((b.Bmove (i+1)).map 1).continuous.comp
      ((canonicalR3World C).rawD i c).continuous).comp p.continuous).subtype_mk h⟩

/-- The supplied H3 clock is continuous on any part of the moved minus
sphere already in the literal surgered core. -/
theorem canonical_minus_transport_on_core (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).M i)
    {V : Type} [TopologicalSpace V] (p : C(V,Sphere2))
    (h : ∀ s, minusSource (canonicalR3World C) b i c (p s) ∈ (C.h3.toR3.a.ksrc (i+1)).minusCore) :
    ∃ a : C(V,W U), Nonempty (TransportSegment (canonicalR3World C).flow
      (minusSource (canonicalR3World C) b i c ∘ p) a) ∧ range a ⊆ C.h3.toR3.T.M2 i := by
  let q := coreInclusion b i c p h
  let D := canonicalDirectFlowAt C i
  refine ⟨(minusCoreEnd C i).comp q,⟨⟨D.minus.time.comp q,fun t s => D.minus.segment t (q s),
    fun s => D.minus.arrive (q s)⟩⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact minusCoreEnd_level C i (q s)

/-- A whole-core comparison would discharge the minus transport directly. -/
theorem canonicalMinusTransport_of_core {b : CanonicalBAction C}
    (h : ∀ i c s, minusSource (canonicalR3World C) b i c s ∈ (C.h3.toR3.a.ksrc (i+1)).minusCore) :
    Nonempty (CanonicalMinusTransport b) := by
  have hdata := fun i c => canonical_minus_transport_on_core b i c (ContinuousMap.id _) (h i c)
  choose a ha hb using hdata
  exact ⟨⟨a,fun i c => (ha i c).some,hb⟩⟩

end Poincare4D.R11F.R3
