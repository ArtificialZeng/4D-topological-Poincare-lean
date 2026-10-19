import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

/-! Open ordinary-adjunction coordinates, proved from actual open maps and
pointwise seam equations. No chart or manifold of the adjunction is assumed. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.OpenAdjunctionCoordinates

open Set Topology Function
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment

variable {A B X C P : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace C] [TopologicalSpace P]

variable (i : A → B) (f : A → X) (j : A → C) (g : A → P)
  (c : C → B) (p : P → X)
  (hc : IsOpenEmbedding c) (hp : IsOpenEmbedding p)
  (hci : ∀ a, c (j a) = i a) (hpf : ∀ a, p (g a) = f a)

def mapRep : C ⊕ P → AdjunctionSpace i f :=
  Sum.elim (adjunctionCell i f ∘ c) (adjunctionLower (i := i) f ∘ p)

include hci hpf in
omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace P] in
theorem mapRep_rel (u v : C ⊕ P) (h : adjunctionRel j g u v) :
    mapRep i f c p u = mapRep i f c p v := by
  have hs (a : A) : mapRep i f c p (Sum.inl (j a)) = mapRep i f c p (Sum.inr (g a)) := by
    change adjunctionCell i f (c (j a)) = adjunctionLower (i := i) f (p (g a))
    rw [hci,hpf]
    exact adjunction_coherence i f a
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hs a
  · exact (hs a).symm

def map : AdjunctionSpace j g → AdjunctionSpace i f :=
  Quot.lift (mapRep i f c p) (mapRep_rel i f j g c p hci hpf)

include hc hp in
theorem continuous_map : Continuous (map i f j g c p hci hpf) :=
  continuous_adjunction_lift j g _
    (((continuous_adjunctionCell i f).comp hc.continuous).sumElim
      ((continuous_adjunctionLower i f).comp hp.continuous))

variable (hi : Injective i) (hf : Injective f)

include hc hp hi hf in
theorem injective_map : Injective (map i f j g c p hci hpf) := by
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
          have haj : j a' = a := hc.injective ((hci a').trans ha)
          have hbg : g a' = b := hp.injective ((hpf a').trans hb)
          rw [← haj,← hbg]
          exact adjunction_coherence j g a'
      | inr a =>
        cases r with
        | inl b =>
          intro h
          obtain ⟨a',hb,ha⟩ := (adjunctionCell_eq_lower_iff i f hi (c b) (p a)).mp h.symm
          have hbj : j a' = b := hc.injective ((hci a').trans hb)
          have hag : g a' = a := hp.injective ((hpf a').trans ha)
          rw [← hbj,← hag]
          exact (adjunction_coherence j g a').symm
        | inr b =>
          intro h
          exact congrArg (adjunctionLower (i := j) g)
            (hp.injective (adjunctionLower_injective i f hi h))

include hc hp hi hf in
/-- Every actual representative over the coordinate image has an actual
coordinate representative. Cross-branch representatives use the proved
seam equations, rather than an assumed saturation property. -/
theorem lift_representative (z : B ⊕ X) (q : AdjunctionSpace j g)
    (h : adjunctionMk i f z = map i f j g c p hci hpf q) :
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
        have hag : g a' = a := hp.injective ((hpf a').trans ha)
        refine ⟨Sum.inl (j a'),congrArg Sum.inl ((hci a').trans hb),?_⟩
        change adjunctionCell j g (j a') = adjunctionLower (i := j) g a
        rw [← hag]
        exact adjunction_coherence j g a'
    | inr b =>
      cases q with
      | inl a =>
        obtain ⟨a',ha,hb⟩ := (adjunctionCell_eq_lower_iff i f hi (c a) b).mp h.symm
        have haj : j a' = a := hc.injective ((hci a').trans ha)
        refine ⟨Sum.inr (g a'),congrArg Sum.inr ((hpf a').trans hb),?_⟩
        change adjunctionLower (i := j) g (g a') = adjunctionCell j g a
        rw [← haj]
        exact (adjunction_coherence j g a').symm
      | inr a =>
        exact ⟨Sum.inr a,congrArg Sum.inr (adjunctionLower_injective i f hi h).symm,rfl⟩

include hc hp hi hf in
theorem preimage_image (S : Set (AdjunctionSpace j g)) :
    adjunctionMk i f ⁻¹' (map i f j g c p hci hpf '' S) =
      Sum.map c p '' (adjunctionMk j g ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨q,hq,hqz⟩
    obtain ⟨y,hy,hyq⟩ := lift_representative i f j g c p hc hp hci hpf hi hf z q hqz.symm
    exact ⟨y,by change adjunctionMk j g y ∈ S; rw [hyq]; exact hq,hy⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨adjunctionMk j g y,hy,?_⟩
    cases y <;> rfl

include hc hp hi hf in
theorem isOpenMap_map : IsOpenMap (map i f j g c p hci hpf) := by
  intro S hS
  rw [← (isQuotientMap_adjunctionMk i f).isCoinducing.isOpen_preimage]
  rw [preimage_image i f j g c p hc hp hci hpf hi hf S]
  exact (hc.isOpenMap.sumMap hp.isOpenMap) _
    (hS.preimage (continuous_adjunctionMk j g))

include hc hp hi hf in
theorem isOpenEmbedding_map : IsOpenEmbedding (map i f j g c p hci hpf) :=
  .of_continuous_injective_isOpenMap (continuous_map i f j g c p hc hp hci hpf)
    (injective_map i f j g c p hc hp hci hpf hi hf)
    (isOpenMap_map i f j g c p hc hp hci hpf hi hf)

def rangeHomeomorph : AdjunctionSpace j g ≃ₜ range (map i f j g c p hci hpf) :=
  (isOpenEmbedding_map i f j g c p hc hp hci hpf hi hf).isEmbedding.toHomeomorph

end Poincare4D.OpenAdjunctionCoordinates
