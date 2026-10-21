import ChartCoincidenceIsolation
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.TransverseSphereFiniteness
universe u
open CleanSphereArcs

theorem coincidencePairs_isClosed {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)) : IsClosed (coincidencePairs f g) :=
  isClosed_eq (f.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)

theorem finite_coincidence_of_isolation {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V))
    (hi : ∀ p ∈ coincidencePairs f g,
      ∃ U : Set (SphereTwo × SphereTwo), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, q ∈ coincidencePairs f g → q = p) : (coincidencePairs f g).Finite := by
  apply (coincidencePairs_isClosed f g).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨U,hU,hpU,hiso⟩ := hi p hp
  refine ⟨U,hU,?_⟩
  ext q
  constructor
  · intro hq
    exact Set.mem_singleton_iff.mpr (hiso q hq.1 hq.2)
  · intro hq
    have hqp : q = p := Set.mem_singleton_iff.mp hq
    subst q
    exact ⟨hpU,hp⟩

theorem coincidencePairs_finite {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(SphereTwo,V)) (ht : ChartTransverse f g) : (coincidencePairs f g).Finite :=
  finite_coincidence_of_isolation f g (chart_transverse_isolates f g ht)

theorem extended_coincidencePairs_finite {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V] [T2Space V]
    [ChartedSpace H V] (f g : C(SphereTwo,V)) (ht : ExtendedChartTransverse J f g) :
    (coincidencePairs f g).Finite :=
  finite_coincidence_of_isolation f g (extended_chart_transverse_isolates J f g ht)

/-- Finite coincidence pairs imply finiteness of the ENTIRE original image
intersection. No sheet injectivity is needed for this implication. -/
theorem image_intersection_finite {V : Type u} [TopologicalSpace V]
    (f g : C(SphereTwo,V)) (hp : (coincidencePairs f g).Finite) :
    (range f ∩ range g).Finite := by
  have he : range f ∩ range g = (fun p : SphereTwo × SphereTwo => f p.1) ''
      coincidencePairs f g := by
    ext z
    constructor
    · rintro ⟨⟨a,rfl⟩,b,hb⟩
      exact ⟨(a,b),hb.symm,rfl⟩
    · rintro ⟨⟨a,b⟩,hab,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,hab.symm⟩⟩
  rw [he]
  exact hp.image _

theorem chartTransverseSphereTarget_holds : chartTransverseSphereTarget.{u} := by
  intro V _ _ f g ht
  have hp := coincidencePairs_finite f g ht
  exact ⟨hp,image_intersection_finite f g hp⟩

end Poincare4D.TransverseSphereFiniteness
