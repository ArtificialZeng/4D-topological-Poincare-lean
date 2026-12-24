import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionPullback

noncomputable section

/-! The reverse formal-input bridge for Lees' theorem. A genuine equivalence
to the target pullback gives a microbundle-map representative over the original
base map. This constructs no immersion of the original base. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open Set
open scoped ContinuousMap

variable {E B B' T T' : Type*}
  [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace T] [TopologicalSpace T']

/-- Forget the base coordinate of the actual pullback. Its projection is
injective on each fibre even when the original base map is noninjective. -/
def pullbackProjectionRepresentative (η : Microbundle E B' T') (f : C(B, B')) :
    BundleMapRepresentative (Microbundle.pullback η f) η f where
  source := univ
  open_source := isOpen_univ
  section_mem_source _ := mem_univ _
  toFun := fun z ↦ z.val.2
  continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
  map_section _ := rfl
  projection_eq z _ := z.property.symm
  fibre_injective b := by
    intro x hx y hy hxy
    apply Subtype.ext
    exact Prod.ext (hx.2.trans hy.2.symm) hxy

/-- The full original representative source and its actual pointwise formula
are retained; no local-homeomorphism realization is supplied as an input. -/
def GermEquiv.fromPullbackRepresentative {ξ : Microbundle E B T}
    {η : Microbundle E B' T'} {f : C(B, B')}
    (e : GermEquiv ξ (Microbundle.pullback η f)) : BundleMapRepresentative ξ η f where
  source := e.chart.source
  open_source := e.chart.open_source
  section_mem_source := e.section_mem_source
  toFun := fun z ↦ (e.chart z).val.2
  continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn.comp
    e.chart.continuousOn (fun _ _ ↦ mem_univ _)
  map_section b := congrArg (fun z : PullbackTotal η f ↦ z.val.2) (e.map_section b)
  projection_eq z hz := by
    have hb := e.projection_eq z hz
    exact (e.chart z).property.symm.trans (congrArg f hb)
  fibre_injective b := by
    intro x hx y hy hxy
    apply e.chart.injOn hx.1 hy.1
    apply Subtype.ext
    exact Prod.ext (((e.projection_eq x hx.1).trans hx.2).trans
      ((e.projection_eq y hy.1).trans hy.2).symm) hxy

@[simp] theorem GermEquiv.fromPullbackRepresentative_source
    {ξ : Microbundle E B T} {η : Microbundle E B' T'} {f : C(B, B')}
    (e : GermEquiv ξ (Microbundle.pullback η f)) :
    e.fromPullbackRepresentative.source = e.chart.source := rfl

@[simp] theorem GermEquiv.fromPullbackRepresentative_apply
    {ξ : Microbundle E B T} {η : Microbundle E B' T'} {f : C(B, B')}
    (e : GermEquiv ξ (Microbundle.pullback η f)) (z : T) :
    e.fromPullbackRepresentative.toFun z = (e.chart z).val.2 := rfl

end PunctureSmoothing.Microbundle

namespace PunctureSmoothing.Microbundle
open scoped ContinuousMap

variable {E B B' T T' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace T] [TopologicalSpace T']

/-- Existence of the two exact formal inputs is equivalent for Euclidean
microbundles. Neither side asserts an immersion of the base. -/
theorem nonempty_bundleMap_iff_pullbackGermEquiv
    (ξ : Microbundle E B T) (η : Microbundle E B' T') (f : C(B, B')) :
    Nonempty (BundleMapRepresentative ξ η f) ↔
      Nonempty (GermEquiv ξ (Microbundle.pullback η f)) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.toPullbackGermEquiv⟩
  · rintro ⟨e⟩
    exact ⟨e.fromPullbackRepresentative⟩

end PunctureSmoothing.Microbundle
