import Poincare4D.ExplicitFiniteTubeBoundary
import Poincare4D.FiniteKinkMarkedAttachment
import Poincare4D.FiniteCorrectedOuterMark

/-! A concrete replacement for the old under-specified framed attachment.
The parent leg is the literal periodic tube and the child leg is its actual
corrected whole outer marking. Reparameterization of the entire trace gives
a homeomorphism to an ordinary raw-child adjunction with the INVERSE twist
on the parent leg. Both entire pieces are fixed pointwise by this comparison.
No Kirby zero-framing or old/new tube equivalence is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.CoreFramedTubeBridge
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n : ℕ}

def explicitAttachMap (parentSign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    C(FiniteKinkPorts.OuterTorus (count k),FiniteKinkPlumbing.Space parentSign) :=
  (ExplicitFiniteGeneratorTubes.tube parentSign k).comp
    (FiniteOuterCoordinates.torusCoordinates (count k)
      (ExplicitFiniteGeneratorTubes.radius parentSign k)
      (ExplicitFiniteGeneratorTubes.radius_pos parentSign k))

theorem isClosedEmbedding_explicitAttachMap (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) : IsClosedEmbedding (explicitAttachMap parentSign count k) :=
  (ExplicitFiniteGeneratorTubes.isClosedEmbedding_tube parentSign k).comp
    (FiniteOuterCoordinates.torusCoordinates (count k)
      (ExplicitFiniteGeneratorTubes.radius parentSign k)
      (ExplicitFiniteGeneratorTubes.radius_pos parentSign k)).isClosedEmbedding

theorem disjoint_explicitAttachMaps (parentSign : Fin n → Bool) (count : Fin n → ℕ) :
    Pairwise (fun k l => Disjoint (range (explicitAttachMap parentSign count k))
      (range (explicitAttachMap parentSign count l))) := by
  intro k l hkl
  apply (ExplicitFiniteGeneratorTubes.disjoint_tubes parentSign hkl).mono
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem explicitAttachMap_mem_boundary (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)) :
    explicitAttachMap parentSign count k a ∈ FiniteKinkBoundary.boundarySet parentSign :=
  ExplicitFiniteGeneratorTubes.tube_mem_boundary parentSign k _

/-- The full literal old-space periodic coordinates of this actual parent map. -/
theorem explicitAttachMap_periodic_coordinates (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)) :
    FiniteKinkGeneratorTubes.oldMap parentSign
      (ExplicitFiniteGeneratorTubes.coordinateLift parentSign k
        (FiniteOuterCoordinates.torusCoordinates (count k)
          (ExplicitFiniteGeneratorTubes.radius parentSign k)
          (ExplicitFiniteGeneratorTubes.radius_pos parentSign k) a)) =
      ⟨k,(BoundaryPeriodicFamily.periodicFamily (parentSign k)
        ((FiniteOuterCoordinates.torusCoordinates (count k)
          (ExplicitFiniteGeneratorTubes.radius parentSign k)
          (ExplicitFiniteGeneratorTubes.radius_pos parentSign k) a).1,
         ExplicitFiniteGeneratorTubes.transverseCoordinates parentSign k
          (FiniteOuterCoordinates.torusCoordinates (count k)
            (ExplicitFiniteGeneratorTubes.radius parentSign k)
            (ExplicitFiniteGeneratorTubes.radius_pos parentSign k) a).2) : Space (parentSign k))⟩ :=
  ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily parentSign k _

def correctedChildMark {count : Fin n → ℕ} (childSign : ∀ k, Fin (count k) → Bool) :
    FiniteKinkMarkedAttachment.Trace count → FiniteKinkMarkedAttachment.Children childSign :=
  fun a => ⟨a.1,FiniteCorrectedOuterMark.correctedMark (childSign a.1) a.2⟩

theorem continuous_correctedChildMark {count : Fin n → ℕ}
    (childSign : ∀ k, Fin (count k) → Bool) : Continuous (correctedChildMark childSign) :=
  continuous_sigma (fun k => continuous_sigmaMk.comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (childSign k)).continuous)

theorem injective_correctedChildMark {count : Fin n → ℕ}
    (childSign : ∀ k, Fin (count k) → Bool) : Injective (correctedChildMark childSign) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ h
  have hkl : k = l := congrArg Sigma.fst h
  subst l
  exact congrArg (Sigma.mk k)
    ((FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (childSign k)).injective
      (eq_of_heq (Sigma.mk.inj h).2))

def inverseTwistedAttachMap (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n) :
    C(FiniteKinkPorts.OuterTorus (count k),FiniteKinkPlumbing.Space parentSign) :=
  (explicitAttachMap parentSign count k).comp
    (FiniteCorrectedOuterMark.markingTwist (childSign k)).symm

/-- The actual corrected attachment, not a structure with a desired conclusion. -/
abbrev CorrectedNext (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :=
  AdjunctionSpace (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count))

instance instCompactCorrectedNext (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    CompactSpace (CorrectedNext parentSign count childSign) :=
  (isQuotientMap_adjunctionMk (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count))).surjective.compactSpace
      (continuous_adjunctionMk _ _)

instance instT2CorrectedNext (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) : T2Space (CorrectedNext parentSign count childSign) :=
  Manifold.Attachment.adjunction_t2Space (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count))
    (injective_correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.injective_parentMark _
      (fun k => (isClosedEmbedding_explicitAttachMap parentSign count k).injective)
      (disjoint_explicitAttachMaps parentSign count))
    (continuous_correctedChildMark childSign) (FiniteKinkMarkedAttachment.continuous_parentMark _)

def parentInclusion (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    C(FiniteKinkPlumbing.Space parentSign,CorrectedNext parentSign count childSign) :=
  ⟨adjunctionLower (i := correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)),
    continuous_adjunctionLower _ _⟩

def childrenInclusion (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    C(FiniteKinkMarkedAttachment.Children childSign,CorrectedNext parentSign count childSign) :=
  ⟨adjunctionCell (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)),
    continuous_adjunctionCell _ _⟩

theorem isClosedEmbedding_parentInclusion (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    IsClosedEmbedding (parentInclusion parentSign count childSign) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower _ _
    (injective_correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.injective_parentMark _
      (fun k => (isClosedEmbedding_explicitAttachMap parentSign count k).injective)
      (disjoint_explicitAttachMaps parentSign count))
    (continuous_correctedChildMark childSign) (FiniteKinkMarkedAttachment.continuous_parentMark _)

theorem isClosedEmbedding_childrenInclusion (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    IsClosedEmbedding (childrenInclusion parentSign count childSign) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell _ _
    (injective_correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.injective_parentMark _
      (fun k => (isClosedEmbedding_explicitAttachMap parentSign count k).injective)
      (disjoint_explicitAttachMaps parentSign count))
    (continuous_correctedChildMark childSign) (FiniteKinkMarkedAttachment.continuous_parentMark _)

theorem corrected_coherence (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    childrenInclusion parentSign count childSign
      ⟨k,FiniteCorrectedOuterMark.correctedMark (childSign k) a⟩ =
      parentInclusion parentSign count childSign (explicitAttachMap parentSign count k a) :=
  adjunction_coherence (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)) ⟨k,a⟩

variable (parentSign : Fin n → Bool) (count : Fin n → ℕ)
  (childSign : ∀ k, Fin (count k) → Bool)

private theorem forward_coherence (a : FiniteKinkMarkedAttachment.Trace count) :
    adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign))
      (correctedChildMark childSign a) =
    adjunctionLower (i := FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign))
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count) a) := by
  rcases a with ⟨k,a⟩
  have h := adjunction_coherence (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign))
    ⟨k,FiniteCorrectedOuterMark.markingTwist (childSign k) a⟩
  change _ = adjunctionLower _ (explicitAttachMap parentSign count k
    ((FiniteCorrectedOuterMark.markingTwist (childSign k)).symm
      (FiniteCorrectedOuterMark.markingTwist (childSign k) a))) at h
  rw [Homeomorph.symm_apply_apply] at h
  exact h

private theorem backward_coherence (a : FiniteKinkMarkedAttachment.Trace count) :
    childrenInclusion parentSign count childSign (FiniteKinkMarkedAttachment.childMark childSign a) =
      parentInclusion parentSign count childSign
        (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign) a) := by
  rcases a with ⟨k,a⟩
  have h := corrected_coherence parentSign count childSign k
    ((FiniteCorrectedOuterMark.markingTwist (childSign k)).symm a)
  change childrenInclusion parentSign count childSign
    ⟨k,FiniteKinkPlumbing.outerMark (childSign k)
      (FiniteCorrectedOuterMark.markingTwist (childSign k)
        ((FiniteCorrectedOuterMark.markingTwist (childSign k)).symm a))⟩ = _ at h
  rw [Homeomorph.apply_symm_apply] at h
  exact h

private theorem forward_rel (u v : FiniteKinkMarkedAttachment.Children childSign ⊕
    FiniteKinkPlumbing.Space parentSign)
    (h : adjunctionRel (correctedChildMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)) u v) :
    adjunctionMk (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign)) u =
    adjunctionMk (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign)) v := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact forward_coherence parentSign count childSign a
  · exact (forward_coherence parentSign count childSign a).symm

private theorem backward_rel (u v : FiniteKinkMarkedAttachment.Children childSign ⊕
    FiniteKinkPlumbing.Space parentSign)
    (h : adjunctionRel (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (inverseTwistedAttachMap parentSign count childSign)) u v) :
    adjunctionMk (correctedChildMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)) u =
    adjunctionMk (correctedChildMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap parentSign count)) v := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact backward_coherence parentSign count childSign a
  · exact (backward_coherence parentSign count childSign a).symm

/-- Both maps are the identity on the entire parent and every entire child.
Only the full trace parameter is changed; the normal inverse twist is exact. -/
def reparamHomeomorph : CorrectedNext parentSign count childSign ≃ₜ
    FiniteKinkMarkedAttachment.Space childSign (inverseTwistedAttachMap parentSign count childSign) where
  toFun := Quot.lift (adjunctionMk _ _) (forward_rel parentSign count childSign)
  invFun := Quot.lift (adjunctionMk _ _) (backward_rel parentSign count childSign)
  left_inv := by intro x; induction x using Quot.ind; rfl
  right_inv := by intro x; induction x using Quot.ind; rfl
  continuous_toFun := continuous_adjunction_lift _ _ _ (continuous_adjunctionMk _ _)
  continuous_invFun := continuous_adjunction_lift _ _ _ (continuous_adjunctionMk _ _)

@[simp] theorem reparamHomeomorph_parent (p : FiniteKinkPlumbing.Space parentSign) :
    reparamHomeomorph parentSign count childSign (parentInclusion parentSign count childSign p) =
      FiniteKinkMarkedAttachment.parentInclusion childSign
        (inverseTwistedAttachMap parentSign count childSign) p := rfl

@[simp] theorem reparamHomeomorph_children (p : FiniteKinkMarkedAttachment.Children childSign) :
    reparamHomeomorph parentSign count childSign (childrenInclusion parentSign count childSign p) =
      FiniteKinkMarkedAttachment.childrenInclusion childSign
        (inverseTwistedAttachMap parentSign count childSign) p := rfl

@[simp] theorem reparamHomeomorph_symm_parent (p : FiniteKinkPlumbing.Space parentSign) :
    (reparamHomeomorph parentSign count childSign).symm
      (FiniteKinkMarkedAttachment.parentInclusion childSign
        (inverseTwistedAttachMap parentSign count childSign) p) =
      parentInclusion parentSign count childSign p := rfl

@[simp] theorem reparamHomeomorph_symm_children (p : FiniteKinkMarkedAttachment.Children childSign) :
    (reparamHomeomorph parentSign count childSign).symm
      (FiniteKinkMarkedAttachment.childrenInclusion childSign
        (inverseTwistedAttachMap parentSign count childSign) p) =
      childrenInclusion parentSign count childSign p := rfl

end Poincare4D.CoreFramedTubeBridge
