import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.MicrobundleGerms

noncomputable section

/-! Actual pullbacks of microbundles, with the inherited subtype topology. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology
open scoped ContinuousMap

universe u v w u' w'

variable {E : Type v} [TopologicalSpace E] [Zero E]
  {B : Type u} [TopologicalSpace B] {A : Type u'} [TopologicalSpace A]
  {T : Type w} [TopologicalSpace T] {T' : Type w'} [TopologicalSpace T']

/-- The actual topological pullback, not a new topology on an isomorphic type. -/
def PullbackTotal (ξ : Microbundle E B T) (f : C(A, B)) :=
  {z : A × T | f z.1 = ξ.projection z.2}

private def liftPartialMap (ξ : Microbundle E B T) (η : Microbundle E B T')
    (f : C(A, B)) (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z) :
    PullbackTotal ξ f → PullbackTotal η f := fun z ↦ by
  classical
  exact if hz : z.val.2 ∈ e.source then
    ⟨(z.val.1, e z.val.2), z.property.trans (he _ hz).symm⟩
  else ⟨(z.val.1, η.sectionMap (f z.val.1)), (η.projection_section _).symm⟩

private theorem inverse_projection (ξ : Microbundle E B T) (η : Microbundle E B T')
    (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z)
    (z : T') (hz : z ∈ e.target) : ξ.projection (e.symm z) = η.projection z :=
  (he _ (e.map_target hz)).symm.trans (congrArg η.projection (e.right_inv hz))

private theorem continuousOn_liftPartialMap (ξ : Microbundle E B T)
    (η : Microbundle E B T') (f : C(A, B)) (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z) :
    ContinuousOn (liftPartialMap ξ η f e he) {z | z.val.2 ∈ e.source} := by
  classical
  rw [IsInducing.subtypeVal'.continuousOn_iff]
  have hc : ContinuousOn (fun z : PullbackTotal ξ f ↦ (z.val.1, e z.val.2))
      {z | z.val.2 ∈ e.source} :=
    (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (e.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun _ hz ↦ hz))
  exact hc.congr (fun z hz ↦ by
    change z.val.2 ∈ e.source at hz
    simp only [Function.comp_apply, liftPartialMap, dite_eq_left hz])

/-- Pull back a genuine fibre-preserving partial homeomorphism. Its source and target
are the actual inverse images of the original chart domains. -/
def pullbackChart (ξ : Microbundle E B T) (η : Microbundle E B T')
    (f : C(A, B)) (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z) :
    OpenPartialHomeomorph (PullbackTotal ξ f) (PullbackTotal η f) where
  toFun := liftPartialMap ξ η f e he
  invFun := liftPartialMap η ξ f e.symm (inverse_projection ξ η e he)
  source := {z | z.val.2 ∈ e.source}
  target := {z | z.val.2 ∈ e.target}
  map_source' z hz := by
    classical
    change z.val.2 ∈ e.source at hz
    change (liftPartialMap ξ η f e he z).val.2 ∈ e.target
    simpa only [liftPartialMap, dite_eq_left hz] using e.map_source hz
  map_target' z hz := by
    classical
    change z.val.2 ∈ e.target at hz
    change (liftPartialMap η ξ f e.symm (inverse_projection ξ η e he) z).val.2 ∈ e.source
    have hz' : z.val.2 ∈ e.symm.source := hz
    simpa only [liftPartialMap, dite_eq_left hz'] using e.map_target hz
  left_inv' z hz := by
    classical
    change z.val.2 ∈ e.source at hz
    apply Subtype.ext
    have hmap : e z.val.2 ∈ e.symm.source := e.map_source hz
    simp only [liftPartialMap, dite_eq_left hz, dite_eq_left hmap]
    exact Prod.ext rfl (e.left_inv hz)
  right_inv' z hz := by
    classical
    change z.val.2 ∈ e.target at hz
    apply Subtype.ext
    have hz' : z.val.2 ∈ e.symm.source := hz
    simp only [liftPartialMap, dite_eq_left hz', dite_eq_left (e.map_target hz)]
    exact Prod.ext rfl (e.right_inv hz)
  open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := e.open_target.preimage (continuous_snd.comp continuous_subtype_val)
  continuousOn_toFun := continuousOn_liftPartialMap ξ η f e he
  continuousOn_invFun := continuousOn_liftPartialMap η ξ f e.symm (inverse_projection ξ η e he)

@[simp] theorem pullbackChart_first (ξ : Microbundle E B T) (η : Microbundle E B T')
    (f : C(A, B)) (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z)
    (z : PullbackTotal ξ f) : (pullbackChart ξ η f e he z).val.1 = z.val.1 := by
  classical
  change (liftPartialMap ξ η f e he z).val.1 = _
  by_cases hz : z.val.2 ∈ e.source <;> simp only [liftPartialMap, hz, reduceDIte]

theorem pullbackChart_second (ξ : Microbundle E B T) (η : Microbundle E B T')
    (f : C(A, B)) (e : OpenPartialHomeomorph T T')
    (he : ∀ z ∈ e.source, η.projection (e z) = ξ.projection z)
    (z : PullbackTotal ξ f) (hz : z.val.2 ∈ e.source) :
    (pullbackChart ξ η f e he z).val.2 = e z.val.2 := by
  classical
  change (liftPartialMap ξ η f e he z).val.2 = _
  simp only [liftPartialMap, dite_eq_left hz]

/-- Pulling back a trivial microbundle has an actual global product homeomorphism. -/
def pullbackTrivialHomeomorph (f : C(A, B)) : PullbackTotal (trivial E B) f ≃ₜ A × E where
  toFun z := (z.val.1, z.val.2.2)
  invFun z := ⟨(z.1, (f z.1, z.2)), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext z.property rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := (continuous_fst.prodMk
    ((f.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

private def localPullbackChart (ξ : Microbundle E B T) (f : C(A, B))
    (e : OpenPartialHomeomorph T (B × E))
    (he : ∀ z ∈ e.source, (e z).1 = ξ.projection z) :
    OpenPartialHomeomorph (PullbackTotal ξ f) (A × E) :=
  (pullbackChart ξ (trivial E B) f e he).trans (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph

private theorem localPullbackChart_source (ξ : Microbundle E B T) (f : C(A, B))
    (e : OpenPartialHomeomorph T (B × E))
    (he : ∀ z ∈ e.source, (e z).1 = ξ.projection z) :
    (localPullbackChart ξ f e he).source = {z | z.val.2 ∈ e.source} := by
  simp only [localPullbackChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  rfl

private theorem localPullbackChart_first (ξ : Microbundle E B T) (f : C(A, B))
    (e : OpenPartialHomeomorph T (B × E))
    (he : ∀ z ∈ e.source, (e z).1 = ξ.projection z)
    (z : PullbackTotal ξ f) : (localPullbackChart ξ f e he z).1 = z.val.1 :=
  pullbackChart_first ξ (trivial E B) f e he z

private theorem localPullbackChart_apply (ξ : Microbundle E B T) (f : C(A, B))
    (e : OpenPartialHomeomorph T (B × E))
    (he : ∀ z ∈ e.source, (e z).1 = ξ.projection z)
    (z : PullbackTotal ξ f) (hz : z.val.2 ∈ e.source) :
    localPullbackChart ξ f e he z = (z.val.1, (e z.val.2).2) := by
  apply Prod.ext (localPullbackChart_first ξ f e he z)
  change (pullbackChart ξ (trivial E B) f e he z).val.2.2 = (e z.val.2).2
  exact congrArg (fun p : B × E ↦ p.2)
    (pullbackChart_second ξ (trivial E B) f e he z hz)

/-- Pull back the microbundle along a continuous map, using its genuine local charts. -/
def pullback (ξ : Microbundle E B T) (f : C(A, B)) :
    Microbundle E A (PullbackTotal ξ f) where
  sectionMap := ⟨fun a ↦ ⟨(a, ξ.sectionMap (f a)), (ξ.projection_section _).symm⟩,
    (continuous_id.prodMk (ξ.sectionMap.continuous.comp f.continuous)).subtype_mk _⟩
  projection := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
  projection_section _ := rfl
  localChart a := by
    obtain ⟨U, e, ha, hs, hb, hp, hz, _⟩ := ξ.localChart (f a)
    let c := localPullbackChart ξ f e hp
    have hc (z : PullbackTotal ξ f) (hz : z ∈ c.source) : f z.val.1 ∈ U := by
      rw [localPullbackChart_source] at hz
      exact z.property ▸ hb z.val.2 hz
    refine ⟨⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩, c, ha, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [localPullbackChart_source]
      exact hs (f a) ha
    · intro z hz
      exact hc z hz
    · intro z _
      exact localPullbackChart_first ξ f e hp z
    · intro a ha
      rw [localPullbackChart_apply ξ f e hp _ (hs (f a) ha)]
      change (a, (e (ξ.sectionMap (f a))).2) = (a, 0)
      rw [hz (f a) ha]
    · intro z hz
      have h := hc (c.symm z) (c.map_target hz)
      have hfirst : (c.symm z).val.1 = z.1 :=
        (localPullbackChart_first ξ f e hp _).symm.trans (congrArg Prod.fst (c.right_inv hz))
      rwa [hfirst] at h

@[simp] theorem pullback_section (ξ : Microbundle E B T) (f : C(A, B)) (a : A) :
    ((pullback ξ f).sectionMap a).val = (a, ξ.sectionMap (f a)) := rfl

@[simp] theorem pullback_projection (ξ : Microbundle E B T) (f : C(A, B))
    (z : PullbackTotal ξ f) : (pullback ξ f).projection z = z.val.1 := rfl

/-- Germ equivalences pull back on the same actual topological pullback spaces. -/
def GermEquiv.pullback {ξ : Microbundle E B T} {η : Microbundle E B T'}
    (g : GermEquiv ξ η) (f : C(A, B)) : GermEquiv (pullback ξ f) (pullback η f) where
  chart := pullbackChart ξ η f g.chart g.projection_eq
  section_mem_source a := g.section_mem_source (f a)
  map_section a := by
    apply Subtype.ext
    exact Prod.ext (pullbackChart_first ξ η f g.chart g.projection_eq _)
      ((pullbackChart_second ξ η f g.chart g.projection_eq _
        (g.section_mem_source (f a))).trans (g.map_section (f a)))
  projection_eq z _ := pullbackChart_first ξ η f g.chart g.projection_eq z

/-- Identity pullback is homeomorphic to the same original representative total space. -/
def pullbackIdentityHomeomorph (ξ : Microbundle E B T) :
    PullbackTotal ξ (ContinuousMap.id B) ≃ₜ T where
  toFun z := z.val.2
  invFun z := ⟨(ξ.projection z, z), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (ξ.projection.continuous.prodMk continuous_id).subtype_mk _

/-- The identity endpoint preserves the actual section and projection. -/
def pullbackIdentityGermEquiv (ξ : Microbundle E B T) :
    GermEquiv (pullback ξ (ContinuousMap.id B)) ξ where
  chart := (pullbackIdentityHomeomorph ξ).toOpenPartialHomeomorph
  section_mem_source _ := Set.mem_univ _
  map_section _ := rfl
  projection_eq z _ := z.property.symm

/-- The two actual subtype pullbacks are related by reassociating their pairs. -/
def pullbackCompositionHomeomorph {A' : Type*} [TopologicalSpace A']
    (ξ : Microbundle E B T) (f : C(A, B)) (g : C(A', A)) :
    PullbackTotal (pullback ξ f) g ≃ₜ PullbackTotal ξ (f.comp g) where
  toFun z := ⟨(z.val.1, z.val.2.val.2),
    (congrArg f z.property).trans z.val.2.property⟩
  invFun z := ⟨(z.val.1, ⟨(g z.val.1, z.val.2), z.property⟩), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl))
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (((g.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _

/-- Composition identification preserves the original section and base projection. -/
def pullbackCompositionGermEquiv {A' : Type*} [TopologicalSpace A']
    (ξ : Microbundle E B T) (f : C(A, B)) (g : C(A', A)) :
    GermEquiv (pullback (pullback ξ f) g) (pullback ξ (f.comp g)) where
  chart := (pullbackCompositionHomeomorph ξ f g).toOpenPartialHomeomorph
  section_mem_source _ := Set.mem_univ _
  map_section _ := rfl
  projection_eq _ _ := rfl

/-- Constant pullback is genuinely trivial using one of the original local charts at the
constant value. No ordinary-bundle representation or global trivialization is assumed. -/
def pullbackConstantGermEquiv (ξ : Microbundle E B T) (b : B) :
    GermEquiv (pullback ξ (ContinuousMap.const A b)) (trivial E A) := by
  let U := (ξ.localChart b).choose
  let e := (ξ.localChart b).choose_spec.choose
  have he := (ξ.localChart b).choose_spec.choose_spec
  obtain ⟨hb, hs, _, hp, hz, _⟩ := he
  refine { chart := localPullbackChart ξ (ContinuousMap.const A b) e hp
           section_mem_source := ?_
           map_section := ?_
           projection_eq := ?_ }
  · intro a
    rw [localPullbackChart_source]
    exact hs b hb
  · intro a
    rw [localPullbackChart_apply ξ (ContinuousMap.const A b) e hp _ (hs b hb)]
    change (a, (e (ξ.sectionMap b)).2) = (a, 0)
    rw [hz b hb]
  · intro z _
    exact localPullbackChart_first ξ (ContinuousMap.const A b) e hp z

theorem pullback_constant_isTrivial (ξ : Microbundle E B T) (b : B) :
    (pullback ξ (ContinuousMap.const A b)).IsTrivial :=
  ⟨pullbackConstantGermEquiv ξ b⟩

end PunctureSmoothing.Microbundle
