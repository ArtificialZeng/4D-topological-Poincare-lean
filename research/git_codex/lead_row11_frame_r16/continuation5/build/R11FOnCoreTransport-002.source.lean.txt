import R11FActualBracket
import R11FCanonicalR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed}

/-- The delivered H3 trajectory applies to a repaired source point that
belongs to the literal surgered core. The entire sphere need not be in it. -/
theorem canonical_plus_source_reaches_on_core (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).P i) (s : Sphere2)
    (hs : plusSource (canonicalR3World C) b i c s ∈ (C.h3.toR3.a.ksrc i).plusCore) :
    ∃ t : ℝ, (∀ u : unitInterval,
      (u.val*t,plusSource (canonicalR3World C) b i c s) ∈ C.joint.flowExport.flow.domain) ∧
      C.joint.flowExport.flow.map t (plusSource (canonicalR3World C) b i c s) ∈ C.h3.toR3.T.M2 i := by
  obtain ⟨D⟩ := C.h3.toR3.prov.1.2.2.2.1 i
  let p : (C.h3.toR3.a.ksrc i).plusCore := ⟨_,hs⟩
  refine ⟨D.plus.time p,fun u => D.plus.segment u p,?_⟩
  change C.joint.flowExport.flow.map (D.plus.time p) p.val ∈ C.h3.toR3.T.M2 i
  rw [← D.plus.arrive p]
  exact C.h3.toR3.T.M1inM2 i ((C.h3.toR3.T.Xsystem i).pushPlus
    ((C.h3.toR3.a.ksrc i).plusIso p)).property

theorem canonical_minus_source_reaches_on_core (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).M i) (s : Sphere2)
    (hs : minusSource (canonicalR3World C) b i c s ∈ (C.h3.toR3.a.ksrc (i+1)).minusCore) :
    ∃ t : ℝ, (∀ u : unitInterval,
      (u.val*t,minusSource (canonicalR3World C) b i c s) ∈ C.joint.flowExport.flow.domain) ∧
      C.joint.flowExport.flow.map t (minusSource (canonicalR3World C) b i c s) ∈ C.h3.toR3.T.M2 i := by
  obtain ⟨D⟩ := C.h3.toR3.prov.1.2.2.2.1 i
  let p : (C.h3.toR3.a.ksrc (i+1)).minusCore := ⟨_,hs⟩
  refine ⟨D.minus.time p,fun u => D.minus.segment u p,?_⟩
  change C.joint.flowExport.flow.map (D.minus.time p) p.val ∈ C.h3.toR3.T.M2 i
  rw [← D.minus.arrive p]
  exact C.h3.toR3.T.M1inM2 i ((C.h3.toR3.T.Xsystem i).pushMinus
    ((C.h3.toR3.a.ksrc (i+1)).minusIso p)).property

/-- The fixed part of the plus sphere outside the descending tubes is
already in the transported surgered core. -/
theorem canonical_plusSource_in_core_off_support_and_tubes (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).P i) (s : Sphere2)
    (hf : (canonicalR3World C).rawA i c s ∉ (b.Bmove i).support)
    (ht : (canonicalR3World C).rawA i c s ∉ (C.h3.toR3.a.bsys i).dTubes) :
    plusSource (canonicalR3World C) b i c s ∈ (C.h3.toR3.a.ksrc i).plusCore := by
  let p := (canonicalR3World C).rawA i c s
  let e := (b.Bmove i).map 1
  have idp : e p = p := (b.Bmove i).fixed_outside 1 p hf
  have hsource : plusSource (canonicalR3World C) b i c s = p := by
    change e.symm p = p
    exact (congrArg e.symm idp.symm).trans (e.symm_apply_apply p)
  rw [hsource]
  exact (C.h3.toR3.prov.1.1 i).plus_keeps_a _ _ ht

/-- On the minus side use the post-Casson sphere and the Whitney support,
as dictated by the literal second-half equation. -/
theorem canonical_minusSource_in_core_off_whitney_and_tubes (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).M i) (s : Sphere2)
    (h : let p := ((C.h3.toR3.a.bsys (i+1)).d
      ((C.h3.toR3.a.ksrc (i+1)).minusIndex c) s).val
      p ∉ (b.whitney (i+1)).support ∧ p ∉ (C.h3.toR3.a.bsys (i+1)).aTubes) :
    minusSource (canonicalR3World C) b i c s ∈ (C.h3.toR3.a.ksrc (i+1)).minusCore := by
  let j := (C.h3.toR3.a.ksrc (i+1)).minusIndex c
  let z := (((C.blueprint.core.raw.Bhandles (i+1)).descending j) s).val
  let p := ((C.h3.toR3.a.bsys (i+1)).d j s).val
  have htime : secondHalf (1 : unitInterval) = 1 := by
    apply Subtype.ext
    norm_num [secondHalf]
  have hp : p = ((C.h3.toR3.a.bsys (i+1)).casson.map 1) z :=
    (C.h3.toR3.a.bsys (i+1)).d_eq j s
  have hn : minusSource (canonicalR3World C) b i c s = p := by
    change ((b.Bmove (i+1)).map 1) z = p
    calc
      _ = ((b.Bmove (i+1)).map (secondHalf 1)) z := by rw [htime]
      _ = ((b.whitney (i+1)).map 1) (((C.h3.toR3.a.bsys (i+1)).casson.map 1) z) :=
        b.half_whitney (i+1) 1 z
      _ = p := by
        rw [← hp]
        exact (b.whitney (i+1)).fixed_outside 1 p h.1
  rw [hn]
  exact (C.h3.toR3.prov.1.1 (i+1)).minus_keeps_d j s h.2

end Poincare4D.R11F.R3
