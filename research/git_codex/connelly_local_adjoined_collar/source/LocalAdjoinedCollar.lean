import AdjoinedCollarMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ConnellyLocalAdjoinedCollar
open DifferentialGeometry.Topology

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {K : Set B}

theorem injective_adjoinedMap (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val)
    (he : IsEmbedding e) (hh : Injective h)
    (hboundary : ∀ q : K×unitInterval,h q∈range e ↔ q.2=0) :
    Injective (adjoinedMap e h) := by
  have hcross (q : K×SignedInterval) (hq : 0<(q.2:ℝ)) (p : B×unitInterval) :
      mappingCylinderProduct e p≠mappingCylinderOriginal e (h (q.1,positiveClock q.2)) := by
    intro hp
    have hc := ((mappingCylinder_product_eq_original_iff e p _).mp hp).2
    have hb : h (q.1,positiveClock q.2)∈range e := ⟨p.1,hc⟩
    have ht := (hboundary (q.1,positiveClock q.2)).mp hb
    have ht' : (positiveClock q.2:ℝ)=0 := congrArg Subtype.val ht
    rw [positiveClock_val hq.le] at ht'
    exact (ne_of_gt hq) ht'
  intro q q' hq
  by_cases ht : (q.2:ℝ)≤0
  · rw [adjoinedMap_nonpos e h ht] at hq
    by_cases ht' : (q'.2:ℝ)≤0
    · rw [adjoinedMap_nonpos e h ht'] at hq
      have hp := (isEmbedding_mappingCylinderProduct e he).injective hq
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst hp)
      · apply Subtype.ext
        have hc := congrArg (fun p : B×unitInterval=>(p.2:ℝ)) hp
        change (negativeClock q.2:ℝ)=(negativeClock q'.2:ℝ) at hc
        rw [negativeClock_val ht,negativeClock_val ht'] at hc
        linarith
    · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht')] at hq
      exact False.elim (hcross q' (lt_of_not_ge ht') _ hq)
  · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht)] at hq
    by_cases ht' : (q'.2:ℝ)≤0
    · rw [adjoinedMap_nonpos e h ht'] at hq
      exact False.elim (hcross q (lt_of_not_ge ht) _ hq.symm)
    · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht')] at hq
      have hp := hh ((isEmbedding_mappingCylinderOriginal e).injective hq)
      apply Prod.ext
      · exact congrArg (fun p : K×unitInterval=>p.1) hp
      · apply Subtype.ext
        have hc := congrArg (fun p : K×unitInterval=>(p.2:ℝ)) hp
        change (positiveClock q.2:ℝ)=(positiveClock q'.2:ℝ) at hc
        rwa [positiveClock_val (le_of_not_ge ht),positiveClock_val (le_of_not_ge ht')] at hc

/-- Negative and positive half-intervals are the two actual closed branches
of the SAME map in the pre-existing mapping cylinder. -/
theorem image_adjoinedMap (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) (S : Set (K×SignedInterval)) :
    adjoinedMap e h '' S =
      (fun q : K×unitInterval=>mappingCylinderProduct e (q.1.val,q.2)) '' (negativePoint ⁻¹' S) ∪
      (fun q : K×unitInterval=>mappingCylinderOriginal e (h q)) '' (positivePoint ⁻¹' S) := by
  ext w
  constructor
  · rintro ⟨q,hq,rfl⟩
    by_cases ht : (q.2:ℝ)≤0
    · refine Or.inl ⟨(q.1,negativeClock q.2),?_,?_⟩
      · change negativePoint (q.1,negativeClock q.2)∈S
        rwa [negativePoint_return ht]
      · exact (adjoinedMap_nonpos e h ht).symm
    · refine Or.inr ⟨(q.1,positiveClock q.2),?_,?_⟩
      · change positivePoint (q.1,positiveClock q.2)∈S
        rwa [positivePoint_return (le_of_not_ge ht)]
      · exact (adjoinedMap_nonneg e h hzero (le_of_not_ge ht)).symm
  · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
    · exact ⟨negativePoint q,hq,adjoinedMap_negativePoint e h q⟩
    · exact ⟨positivePoint q,hq,adjoinedMap_positivePoint e h hzero q⟩

theorem isClosedMap_adjoinedMap (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val)
    (he : IsClosedEmbedding e) (hK : IsClosed K) (hh : IsClosedEmbedding h) :
    IsClosedMap (adjoinedMap e h) := by
  have hn : IsClosedEmbedding (fun q : K×unitInterval=>mappingCylinderProduct e (q.1.val,q.2)) :=
    (isClosedEmbedding_mappingCylinderProduct e he).comp
      ((IsClosedEmbedding.subtypeVal hK).prodMap IsClosedEmbedding.id)
  have hp : IsClosedEmbedding (fun q : K×unitInterval=>mappingCylinderOriginal e (h q)) :=
    (isClosedEmbedding_mappingCylinderOriginal e).comp hh
  intro S hS
  rw [image_adjoinedMap e h hzero S]
  exact (hn.isClosedMap _ (hS.preimage negativePoint.continuous)).union
    (hp.isClosedMap _ (hS.preimage positivePoint.continuous))

/-- Literal Connelly local H is a genuine closed embedding, with no
Hausdorffness certificate for the mapping cylinder and no compact-K input. -/
theorem isClosedEmbedding_adjoinedCollar (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val)
    (he : IsClosedEmbedding e) (hK : IsClosed K) (hh : IsClosedEmbedding h)
    (hboundary : ∀ q : K×unitInterval,h q∈range e ↔ q.2=0) :
    IsClosedEmbedding (adjoinedCollar e h hzero) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (adjoinedCollar e h hzero).continuous
    (injective_adjoinedMap e h hzero he.isEmbedding hh.injective hboundary)
    (isClosedMap_adjoinedMap e h hzero he hK hh)

theorem height_adjoinedCollar (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) (q : K×SignedInterval) :
    (mappingCylinderHeight e (adjoinedCollar e h hzero q):ℝ)=max (-(q.2:ℝ)) 0 := by
  change (mappingCylinderHeight e (adjoinedMap e h q):ℝ)=max (-(q.2:ℝ)) 0
  by_cases ht : (q.2:ℝ)≤0
  · rw [adjoinedMap_nonpos e h ht,mappingCylinderHeight_product]
    rfl
  · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht),mappingCylinderHeight_original]
    exact (max_eq_right (by linarith : -(q.2:ℝ)≤0)).symm

/-- Every marker which is constant along the supplied local-collar fibers
is preserved literally after adjoining the negative collar. -/
theorem marker_adjoinedCollar (e : C(B,X)) (h : C(K×unitInterval,X))
    (hzero : ∀ b : K,h (b,0)=e b.val) (E : Set X)
    (hE : ∀ q : K×unitInterval,h q∈E ↔ e q.1.val∈E)
    (q : K×SignedInterval) :
    adjoinedCollar e h hzero q∈(mappingCylinderRetract e) ⁻¹' E ↔ e q.1.val∈E := by
  change mappingCylinderRetract e (adjoinedMap e h q)∈E ↔ _
  by_cases ht : (q.2:ℝ)≤0
  · rw [adjoinedMap_nonpos e h ht,mappingCylinderRetract_product]
  · rw [adjoinedMap_nonneg e h hzero (le_of_not_ge ht),mappingCylinderRetract_original]
    exact hE _

end Poincare4D.ConnellyLocalAdjoinedCollar
