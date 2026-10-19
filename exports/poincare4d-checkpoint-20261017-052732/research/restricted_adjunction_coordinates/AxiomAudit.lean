import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

/-! Localization of an ordinary adjunction to actual matching open pieces.
Trace lifting is an explicit equation about the original attaching maps;
openness, saturation, injectivity, and the inverse are conclusions. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.RestrictedAdjunctionCoordinates

open Set Topology Function
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment

variable {A A₀ B X C P : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace C] [TopologicalSpace P]
variable (i : A → B) (f : A → X) (j : A₀ → C) (g : A₀ → P) (α : A₀ → A)
  (c : C → B) (p : P → X)
  (hc : IsOpenEmbedding c) (hp : IsOpenEmbedding p)
  (hci : ∀ a, c (j a) = i (α a)) (hpf : ∀ a, p (g a) = f (α a))

def mapRep : C ⊕ P → AdjunctionSpace i f :=
  Sum.elim (adjunctionCell i f ∘ c) (adjunctionLower (i := i) f ∘ p)

include hci hpf in
omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
theorem mapRep_rel (u v : C ⊕ P) (h : adjunctionRel j g u v) :
    mapRep i f c p u = mapRep i f c p v := by
  have hs (a : A₀) : mapRep i f c p (Sum.inl (j a)) =
      mapRep i f c p (Sum.inr (g a)) := by
    change adjunctionCell i f (c (j a)) = adjunctionLower (i := i) f (p (g a))
    rw [hci,hpf]
    exact adjunction_coherence i f (α a)
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hs a
  · exact (hs a).symm

def map : AdjunctionSpace j g → AdjunctionSpace i f :=
  Quot.lift (mapRep i f c p) (mapRep_rel i f j g α c p hci hpf)

include hc hp in
theorem continuous_map : Continuous (map i f j g α c p hci hpf) :=
  continuous_adjunction_lift j g _
    (((continuous_adjunctionCell i f).comp hc.continuous).sumElim
      ((continuous_adjunctionLower i f).comp hp.continuous))

variable (hi : Injective i) (hf : Injective f)
  (htraceC : ∀ a x, i a = c x → ∃ a₀, j a₀ = x ∧ α a₀ = a)
  (htraceP : ∀ a x, f a = p x → ∃ a₀, g a₀ = x ∧ α a₀ = a)

include hc hp hi hf htraceC in
theorem injective_map : Injective (map i f j g α c p hci hpf) := by
  intro q r
  induction q using Quot.ind with
  | mk q =>
    induction r using Quot.ind with
    | mk r =>
      cases q with
      | inl a =>
        cases r with
        | inl b =>
          intro h
          exact congrArg (adjunctionCell j g) (hc.injective (adjunctionCell_injective i f hf h))
        | inr b =>
          intro h
          obtain ⟨a',ha,hb⟩ := (adjunctionCell_eq_lower_iff i f hi (c a) (p b)).mp h
          obtain ⟨a₀,hj,hα⟩ := htraceC a' a ha
          have hg : g a₀ = b := hp.injective ((hpf a₀).trans (hα ▸ hb))
          rw [← hj,← hg]
          exact adjunction_coherence j g a₀
      | inr a =>
        cases r with
        | inl b =>
          intro h
          obtain ⟨a',hb,ha⟩ := (adjunctionCell_eq_lower_iff i f hi (c b) (p a)).mp h.symm
          obtain ⟨a₀,hj,hα⟩ := htraceC a' b hb
          have hg : g a₀ = a := hp.injective ((hpf a₀).trans (hα ▸ ha))
          rw [← hj,← hg]
          exact (adjunction_coherence j g a₀).symm
        | inr b =>
          intro h
          exact congrArg (adjunctionLower (i := j) g)
            (hp.injective (adjunctionLower_injective i f hi h))

include hi hf htraceC htraceP in
omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
theorem lift_representative (z : B ⊕ X) (q : AdjunctionSpace j g)
    (h : adjunctionMk i f z = map i f j g α c p hci hpf q) :
    ∃ y : C ⊕ P, Sum.map c p y = z ∧ adjunctionMk j g y = q := by
  induction q using Quot.ind with
  | mk q =>
    cases z with
    | inl b =>
      cases q with
      | inl a =>
        exact ⟨Sum.inl a,congrArg Sum.inl (adjunctionCell_injective i f hf h).symm,rfl⟩
      | inr a =>
        obtain ⟨a',hb,ha⟩ := (adjunctionCell_eq_lower_iff i f hi b (p a)).mp h
        obtain ⟨a₀,hg,hα⟩ := htraceP a' a ha
        refine ⟨Sum.inl (j a₀),congrArg Sum.inl ((hci a₀).trans (hα ▸ hb)),?_⟩
        change adjunctionCell j g (j a₀) = adjunctionLower (i := j) g a
        rw [← hg]
        exact adjunction_coherence j g a₀
    | inr b =>
      cases q with
      | inl a =>
        obtain ⟨a',ha,hb⟩ := (adjunctionCell_eq_lower_iff i f hi (c a) b).mp h.symm
        obtain ⟨a₀,hj,hα⟩ := htraceC a' a ha
        refine ⟨Sum.inr (g a₀),congrArg Sum.inr ((hpf a₀).trans (hα ▸ hb)),?_⟩
        change adjunctionLower (i := j) g (g a₀) = adjunctionCell j g a
        rw [← hj]
        exact (adjunction_coherence j g a₀).symm
      | inr a =>
        exact ⟨Sum.inr a,congrArg Sum.inr (adjunctionLower_injective i f hi h).symm,rfl⟩

include hi hf htraceC htraceP in
omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
theorem preimage_image (S : Set (AdjunctionSpace j g)) :
    adjunctionMk i f ⁻¹' (map i f j g α c p hci hpf '' S) =
      Sum.map c p '' (adjunctionMk j g ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨q,hq,hqz⟩
    obtain ⟨y,hy,hyq⟩ := lift_representative i f j g α c p hci hpf hi hf htraceC htraceP z q hqz.symm
    exact ⟨y,by change adjunctionMk j g y ∈ S; rw [hyq]; exact hq,hy⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨adjunctionMk j g y,hy,?_⟩
    cases y <;> rfl

include hc hp hi hf htraceC htraceP in
theorem isOpenMap_map : IsOpenMap (map i f j g α c p hci hpf) := by
  intro S hS
  rw [← (isQuotientMap_adjunctionMk i f).isCoinducing.isOpen_preimage]
  rw [preimage_image i f j g α c p hci hpf hi hf htraceC htraceP S]
  exact (hc.isOpenMap.sumMap hp.isOpenMap) _ (hS.preimage (continuous_adjunctionMk j g))

include hc hp hi hf htraceC htraceP in
theorem isOpenEmbedding_map : IsOpenEmbedding (map i f j g α c p hci hpf) :=
  .of_continuous_injective_isOpenMap (continuous_map i f j g α c p hc hp hci hpf)
    (injective_map i f j g α c p hc hp hci hpf hi hf htraceC)
    (isOpenMap_map i f j g α c p hc hp hci hpf hi hf htraceC htraceP)

include hc hci in
/-- The source-coordinate equation follows from injectivity and an actual
lift of each original trace point in the coordinate range. -/
theorem traceC_of_range_lift
    (hlift : ∀ a, i a ∈ range c → ∃ a₀, α a₀ = a) :
    ∀ a x, i a = c x → ∃ a₀, j a₀ = x ∧ α a₀ = a := by
  intro a x hx
  obtain ⟨a₀, ha₀⟩ := hlift a ⟨x, hx.symm⟩
  exact ⟨a₀, hc.injective ((hci a₀).trans ((congrArg i ha₀).trans hx)), ha₀⟩

include hp hpf in
theorem traceP_of_range_lift
    (hlift : ∀ a, f a ∈ range p → ∃ a₀, α a₀ = a) :
    ∀ a x, f a = p x → ∃ a₀, g a₀ = x ∧ α a₀ = a := by
  intro a x hx
  obtain ⟨a₀, ha₀⟩ := hlift a ⟨x, hx.symm⟩
  exact ⟨a₀, hp.injective ((hpf a₀).trans ((congrArg f ha₀).trans hx)), ha₀⟩

include hc hp hi hf in
theorem isOpenEmbedding_map_of_range_lifts
    (hleft : ∀ a, i a ∈ range c → ∃ a₀, α a₀ = a)
    (hright : ∀ a, f a ∈ range p → ∃ a₀, α a₀ = a) :
    IsOpenEmbedding (map i f j g α c p hci hpf) :=
  isOpenEmbedding_map i f j g α c p hc hp hci hpf hi hf
    (traceC_of_range_lift i j α c hc hci hleft)
    (traceP_of_range_lift f g α p hp hpf hright)

include hc hp hi hf htraceC htraceP in
def rangeHomeomorph : AdjunctionSpace j g ≃ₜ range (map i f j g α c p hci hpf) :=
  (isOpenEmbedding_map i f j g α c p hc hp hci hpf hi hf htraceC htraceP).isEmbedding.toHomeomorph

omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
@[simp] theorem map_child (x : C) :
    map i f j g α c p hci hpf (adjunctionCell j g x) = adjunctionCell i f (c x) := rfl

omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
@[simp] theorem map_parent (x : P) :
    map i f j g α c p hci hpf (adjunctionLower (i := j) g x) =
      adjunctionLower (i := i) f (p x) := rfl

end Poincare4D.RestrictedAdjunctionCoordinates

#print axioms Poincare4D.RestrictedAdjunctionCoordinates.mapRep
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.mapRep_rel
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.map
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.continuous_map
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.injective_map
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.lift_representative
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.preimage_image
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.isOpenMap_map
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.isOpenEmbedding_map
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.traceC_of_range_lift
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.traceP_of_range_lift
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.isOpenEmbedding_map_of_range_lifts
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.rangeHomeomorph
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.map_child
#print axioms Poincare4D.RestrictedAdjunctionCoordinates.map_parent
