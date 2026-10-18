import Poincare4D.Freedman.Casson.FiniteCancellation.ParentBlockDecomposition
import Poincare4D.Freedman.Casson.FiniteCancellation.ArbitraryRadiusMarkedPair

/-! Each complete actual restricted single-kink filling, at the SAME radius
chosen by the finite generator, maps to the original finite filled quotient.
The child map is the actual zero-kink coordinate homeomorphism, not a ball
recognition field. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge ReferenceCancellation
variable {n : ℕ}

abbrev LocalFilled (sign : Fin n → Bool) (k : Fin n) :=
  SingleKinkCancellation.RestrictedFilled (sign k)
    (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
      (ExplicitProtectedTube.radius_lt (sign k))).le)

def localChildCoordinates (sign : Fin n → Bool) (k : Fin n) :
    FiniteKinkPlumbing.Space (fun x : Fin 0 => Fin.elim0 x) ≃ₜ
      Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k) :=
  FiniteSingleCancellation.zeroChildCoordinates (fun x => Fin.elim0 x)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k)

def localTraceCoordinates (sign : Fin n → Bool) (k : Fin n) :
    FiniteKinkPorts.OuterTorus 0 ≃ₜ ExplicitFiniteGeneratorTubes.SolidTorus sign k :=
  FiniteOuterCoordinates.torusCoordinates 0 (ExplicitFiniteGeneratorTubes.radius sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k)

def filledChild (sign : Fin n → Bool) (k : Fin n) :
    C(Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k), Filled sign) :=
  ⟨fun p => childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
      ⟨k, (localChildCoordinates sign k).symm p⟩,
    (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).continuous.comp
      (continuous_sigmaMk.comp (localChildCoordinates sign k).symm.continuous)⟩

def filledParent (sign : Fin n → Bool) (k : Fin n) : C(Space (sign k), Filled sign) :=
  (parentIn sign).comp (block sign k)

private theorem childCoordinates_mark (sign : Fin n → Bool) (k : Fin n)
    (t : FiniteKinkPorts.OuterTorus 0) :
    localChildCoordinates sign k (FiniteCorrectedOuterMark.correctedMark (fun x => Fin.elim0 x) t) =
      attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k) (localTraceCoordinates sign k t) :=
  FiniteSingleCancellation.zeroChildCoordinates_correctedMark (fun x => Fin.elim0 x)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) t

private theorem block_restrictedTube (sign : Fin n → Bool) (k : Fin n)
    (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    block sign k (SingleKinkCancellation.restrictedTube (sign k)
      (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
        (ExplicitProtectedTube.radius_lt (sign k))).le) p) =
      ExplicitFiniteGeneratorTubes.tube sign k p := block_tube sign k p

private theorem filling_coherence (sign : Fin n → Bool) (k : Fin n)
    (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    filledChild sign k (attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k) p) =
      filledParent sign k (SingleKinkCancellation.restrictedTube (sign k)
        (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
          (ExplicitProtectedTube.radius_lt (sign k))).le) p) := by
  let t := (localTraceCoordinates sign k).symm p
  have ht : localTraceCoordinates sign k t = p := (localTraceCoordinates sign k).apply_symm_apply p
  have hc : (localChildCoordinates sign k).symm
      (attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k) p) =
      FiniteCorrectedOuterMark.correctedMark (fun x => Fin.elim0 x) t := by
    apply (localChildCoordinates sign k).injective
    rw [Homeomorph.apply_symm_apply, childCoordinates_mark, ht]
  change childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, (localChildCoordinates sign k).symm (attachingInclusion _ p)⟩ =
      parentIn sign (block sign k _)
  rw [hc, block_restrictedTube]
  have h := corrected_coherence sign (fun _ => 0) (fun _ => Fin.elim0) k t
  change _ = parentIn sign (ExplicitFiniteGeneratorTubes.tube sign k
    (localTraceCoordinates sign k t)) at h
  rw [ht] at h
  exact h

private def filledRepresentative (sign : Fin n → Bool) (k : Fin n) :
    (Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k)) ⊕ Space (sign k) → Filled sign :=
  Sum.elim (filledChild sign k) (filledParent sign k)

private theorem filled_rel (sign : Fin n → Bool) (k : Fin n) (u v)
    (h : adjunctionRel (attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
      (SingleKinkCancellation.restrictedTube (sign k)
        (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
          (ExplicitProtectedTube.radius_lt (sign k))).le)) u v) :
    filledRepresentative sign k u = filledRepresentative sign k v := by
  rcases h with ⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact filling_coherence sign k p
  · exact (filling_coherence sign k p).symm

/-- The map is defined on every point of the actual filled block. -/
def filledBlock (sign : Fin n → Bool) (k : Fin n) : C(LocalFilled sign k, Filled sign) :=
  ⟨Quot.lift (filledRepresentative sign k) (filled_rel sign k),
    continuous_adjunction_lift _ _ _ (continuous_sum_dom.mpr
      ⟨(filledChild sign k).continuous, (filledParent sign k).continuous⟩)⟩

@[simp] theorem filledBlock_child (sign : Fin n → Bool) (k : Fin n)
    (p : Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k)) :
    filledBlock sign k (adjunctionCell _ _ p) = filledChild sign k p := rfl

@[simp] theorem filledBlock_parent (sign : Fin n → Bool) (k : Fin n) (p : Space (sign k)) :
    filledBlock sign k (adjunctionLower _ p) = parentIn sign (block sign k p) := rfl

private theorem parentMark_injective (sign : Fin n → Bool) : Injective
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0))) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun k => (isClosedEmbedding_explicitAttachMap sign (fun _ => 0) k).injective)
    (disjoint_explicitAttachMaps sign (fun _ => 0))

private theorem filled_reflect_mixed (sign : Fin n → Bool) (k : Fin n)
    (x : Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k))
    (p : Space (sign k)) (h : filledChild sign k x = filledParent sign k p) :
    adjunctionCell (attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
      (SingleKinkCancellation.restrictedTube (sign k)
        (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
          (ExplicitProtectedTube.radius_lt (sign k))).le)) x = adjunctionLower _ p := by
  obtain ⟨⟨j,t⟩,hc,hp⟩ :=
    (adjunction_cell_eq_lower_iff (correctedChildMark (fun _ => Fin.elim0))
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
      (parentMark_injective sign) ⟨k,(localChildCoordinates sign k).symm x⟩ (block sign k p)).mp h
  have hj : j = k := congrArg Sigma.fst hc
  subst j
  have hchild : FiniteCorrectedOuterMark.correctedMark (fun x => Fin.elim0 x) t =
      (localChildCoordinates sign k).symm x := eq_of_heq (Sigma.mk.inj hc).2
  have hx : attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k)
      (localTraceCoordinates sign k t) = x := by
    rw [← childCoordinates_mark, hchild, Homeomorph.apply_symm_apply]
  have hparent : SingleKinkCancellation.restrictedTube (sign k)
      (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
        (ExplicitProtectedTube.radius_lt (sign k))).le) (localTraceCoordinates sign k t) = p := by
    apply injective_block sign k
    rw [block_restrictedTube]
    exact hp
  rw [← hx, ← hparent]
  exact adjunction_coherence _ _ _

theorem injective_filledBlock (sign : Fin n → Bool) (k : Fin n) : Injective (filledBlock sign k) := by
  intro u v
  refine Quot.inductionOn u ?_
  intro u
  refine Quot.inductionOn v ?_
  intro v h
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      have he : (localChildCoordinates sign k).symm x = (localChildCoordinates sign k).symm y :=
        eq_of_heq (Sigma.mk.inj ((isClosedEmbedding_childrenInclusion sign (fun _ => 0)
          (fun _ => Fin.elim0)).injective h)).2
      exact congrArg (adjunctionCell _ _) ((localChildCoordinates sign k).symm.injective he)
    | inr p => exact filled_reflect_mixed sign k x p h
  | inr p =>
    cases v with
    | inl x => exact (filled_reflect_mixed sign k x p h.symm).symm
    | inr q =>
      have he := (isClosedEmbedding_parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).injective h
      exact congrArg (adjunctionLower _) (injective_block sign k he)

theorem isClosedEmbedding_filledBlock (sign : Fin n → Bool) (k : Fin n) :
    IsClosedEmbedding (filledBlock sign k) := by
  let : CompactSpace (LocalFilled sign k) :=
    (arbitraryRadiusMarkedPair (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
      (ExplicitFiniteGeneratorTubes.radius_lt sign k)).symm.compactSpace
  exact (filledBlock sign k).continuous.isClosedEmbedding (injective_filledBlock sign k)

/-- Actual arbitrary-n filling coverage: every child point and every parent
point lies in one localized filled block or in the retained host. -/
theorem filledHost_blocks_cover (sign : Fin n → Bool) :
    range ((parentIn sign).comp (hostIn sign)) ∪ ⋃ k, range (filledBlock sign k) = univ := by
  apply eq_univ_of_forall
  intro x
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      rcases q with ⟨k,q⟩
      refine Or.inr (mem_iUnion.mpr ⟨k,⟨adjunctionCell _ _ (localChildCoordinates sign k q),?_⟩⟩)
      change filledChild sign k (localChildCoordinates sign k q) = _
      simp only [filledChild, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
      rfl
    | inr p =>
      have hh := (Set.eq_univ_iff_forall.mp (host_blocks_cover sign)) p
      rcases hh with ⟨q,rfl⟩ | hp
      · exact Or.inl ⟨q,rfl⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
        obtain ⟨q,rfl⟩ := hk
        exact Or.inr (mem_iUnion.mpr ⟨k,⟨adjunctionLower _ q,rfl⟩⟩)

end Poincare4D.CassonDesignRealization.ArbitraryFinite
