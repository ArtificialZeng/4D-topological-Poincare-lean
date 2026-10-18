import Poincare4D.Freedman.Casson.TreeRealization.ArbitraryChildReplacement
import Poincare4D.BranchingData

/-! Actual caps of an arbitrary finite signed parent. Every edge is a range of
an original zero-child inclusion, transported by the proved marked pair.
Neither a cap embedding nor a decomposition certificate is an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge
open ArbitraryFinite (CompactHandle finitePair finitePair_outer parentIn zeroParentCoordinates zeroParentCoordinates_outer)
open CassonMarkedFamily.Arbitrary (baseRescale traceRescale baseRescale_boundary)
variable {n : ℕ}

/-- The entire actual zero-kink child, with only its base radius changed. -/
def capCoordinates (q : ℕ) : CompactHandle q ≃ₜ
    FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool) :=
  (baseRescale q).trans (zeroParentCoordinates Fin.elim0).symm

/-- The actual child cap in the same parent handle coordinates. -/
def cap (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    C(CompactHandle q,CompactHandle n) :=
  (⟨finitePair sign,(finitePair sign).continuous⟩ : C(_, _)).comp
    ((childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).comp
      (⟨fun x => ⟨k,capCoordinates q x⟩,
        continuous_sigmaMk.comp (capCoordinates q).continuous⟩))

/-- The whole original parent piece, in the same coordinates as its caps. -/
def block (sign : Fin n → Bool) : C(FiniteKinkPlumbing.Space sign,CompactHandle n) :=
  (⟨finitePair sign,(finitePair sign).continuous⟩ : C(_, _)).comp (parentIn sign)

theorem isClosedEmbedding_cap (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    IsClosedEmbedding (cap sign k q) :=
  (finitePair sign).isClosedEmbedding.comp
    ((isClosedEmbedding_childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).comp
      ((@IsClosedEmbedding.sigmaMk (Fin n)
        (fun _ => FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool))
        (fun _ => inferInstance) k).comp (capCoordinates q).isClosedEmbedding))

theorem isClosedEmbedding_block (sign : Fin n → Bool) :
    IsClosedEmbedding (block sign) :=
  (finitePair sign).isClosedEmbedding.comp
    (isClosedEmbedding_parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0))

theorem disjoint_caps (sign : Fin n → Bool) {k l : Fin n} (hkl : k ≠ l)
    (q r : ℕ) : Disjoint (range (cap sign k q)) (range (cap sign l r)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have he := (isClosedEmbedding_childrenInclusion sign (fun _ => 0)
    (fun _ => Fin.elim0)).injective ((finitePair sign).injective hy)
  exact hkl (congrArg Sigma.fst he).symm

/-- Every original closed normal parameter is retained on a complete cap trace. -/
theorem cap_trace (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
    (a : FiniteKinkPorts.OuterTorus q) :
    cap sign k q (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) =
      block sign (explicitAttachMap sign (fun _ => q) k a) := by
  have hc : capCoordinates q (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 (traceRescale q a) := by
    apply (zeroParentCoordinates Fin.elim0).injective
    change zeroParentCoordinates Fin.elim0 ((zeroParentCoordinates Fin.elim0).symm
      (baseRescale q (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2))) = _
    rw [Homeomorph.apply_symm_apply,zeroParentCoordinates_outer,baseRescale_boundary]
  change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k,capCoordinates q _⟩) = _
  rw [hc,corrected_coherence]
  exact congrArg (fun p => finitePair sign (parentIn sign p))
    (CassonMarkedFamily.Arbitrary.explicitAttachMap_rescale sign (fun _ => q) k a).symm

/-- The actual parent and all actual caps cover the whole compact handle. -/
theorem block_caps_cover (sign : Fin n → Bool) (count : Fin n → ℕ) :
    range (block sign) ∪ ⋃ k,range (cap sign k (count k)) = univ := by
  apply eq_univ_of_forall
  intro x
  have hc := Manifold.Attachment.adjunction_inclusions_cover
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
  have hm : (finitePair sign).symm x ∈
      range (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)) ∪
      range (parentIn sign) := by
    change _ ∈ range (adjunctionCell (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))) ∪
      range (adjunctionLower (i := correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
        (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0))))
    rw [hc]; trivial
  rcases hm with ⟨⟨k,p⟩,hp⟩ | ⟨p,hp⟩
  · right
    exact mem_iUnion.mpr ⟨k,⟨(capCoordinates (count k)).symm p,by
      change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
        ⟨k,capCoordinates (count k) ((capCoordinates (count k)).symm p)⟩) = x
      rw [Homeomorph.apply_symm_apply,hp,Homeomorph.apply_symm_apply]⟩⟩
  · left
    exact ⟨p,(congrArg (finitePair sign) hp).trans ((finitePair sign).apply_symm_apply x)⟩

/-- Complete parent/cap intersection, including the closed normal rim. -/
theorem block_mem_cap_iff (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
    (p : FiniteKinkPlumbing.Space sign) :
    block sign p ∈ range (cap sign k q) ↔
      p ∈ range (explicitAttachMap sign (fun _ => q) k) := by
  constructor
  · rintro ⟨x,hx⟩
    have he := (finitePair sign).injective hx
    obtain ⟨⟨l,a⟩,hl,hp⟩ :=
      (Manifold.Attachment.adjunctionCell_eq_lower_iff
        (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
        (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
        (injective_correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
        ⟨k,capCoordinates q x⟩ p).mp he
    have hlk : l=k := congrArg Sigma.fst hl
    subst l
    refine ⟨(traceRescale q).symm a,?_⟩
    exact (CassonMarkedFamily.Arbitrary.explicitAttachMap_rescale sign (fun _ => q) k _).trans
      (by rw [Homeomorph.apply_symm_apply]; exact hp)
  · rintro ⟨a,rfl⟩
    exact ⟨(⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2),cap_trace sign k q a⟩

theorem block_outer (sign : Fin n → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    block sign (FiniteCorrectedOuterMark.correctedMark sign a) =
      (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) := finitePair_outer sign a


/-- The retained whole outer torus is disjoint from every actual child cap. -/
theorem outer_not_mem_cap (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
    (a : FiniteKinkPorts.OuterTorus n) :
    (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) ∉ range (cap sign k q) := by
  rw [←block_outer sign a,block_mem_cap_iff]
  rintro ⟨b,hb⟩
  exact FiniteBranchingPlumbingTower.actualCommon_ne_outerMark sign
    (ExplicitFiniteGeneratorTubes.coordinateLift sign k
      (FiniteOuterCoordinates.torusCoordinates q
        (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) b))
    (FiniteCorrectedOuterMark.markingTwist sign a) hb

end Poincare4D.CassonDesignRealization.ArbitraryTree
