import Poincare4D.Freedman.Casson.FiniteCancellation.LocalizedFilledBlocks

/-! Complete quotient collision classification for the actual arbitrary-finite
filling. The only host/filled-block collisions are on the exact full raw outer
solid-torus interface. No intersection or splitting hypotheses are assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge ReferenceCancellation
variable {n : ℕ}

private theorem parentMark_injective' (sign : Fin n → Bool) : Injective
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0))) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun k => (isClosedEmbedding_explicitAttachMap sign (fun _ => 0) k).injective)
    (disjoint_explicitAttachMaps sign (fun _ => 0))

private theorem child_parent_trace (sign : Fin n → Bool) (k : Fin n)
    (x : Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k))
    (y : FiniteKinkPlumbing.Space sign) (h : filledChild sign k x = parentIn sign y) :
    ∃ t : FiniteKinkPorts.OuterTorus 0,
      explicitAttachMap sign (fun _ => 0) k t = y := by
  obtain ⟨⟨j,t⟩,hc,hp⟩ :=
    (adjunction_cell_eq_lower_iff (correctedChildMark (fun _ => Fin.elim0))
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
      (parentMark_injective' sign) ⟨k,(localChildCoordinates sign k).symm x⟩ y).mp h
  have hj : j = k := congrArg Sigma.fst hc
  subst j
  exact ⟨t,hp⟩

private theorem attachment_mem_block (sign : Fin n → Bool) (k : Fin n)
    (t : FiniteKinkPorts.OuterTorus 0) :
    explicitAttachMap sign (fun _ => 0) k t ∈ range (block sign k) := by
  exact ⟨SingleKinkCancellation.restrictedTube (sign k)
    (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
      (ExplicitProtectedTube.radius_lt (sign k))).le) (localTraceCoordinates sign k t),
    block_tube sign k _⟩

/-- Pairwise disjointness of the entire filled blocks in the ORIGINAL filling,
including all parent/child collisions in its second adjunction. -/
theorem disjoint_filledBlocks (sign : Fin n → Bool) : Pairwise (fun k j =>
    Disjoint (range (filledBlock sign k)) (range (filledBlock sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro y ⟨u,rfl⟩ ⟨v,he⟩
  revert he
  refine Quot.inductionOn u ?_
  intro u
  refine Quot.inductionOn v ?_
  intro v he
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      exact hkj (congrArg Sigma.fst
        ((isClosedEmbedding_childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).injective he.symm))
    | inr p =>
      obtain ⟨t,ht⟩ := child_parent_trace sign k x (block sign j p) he.symm
      exact disjoint_left.mp (disjoint_blocks sign hkj)
        (ht ▸ attachment_mem_block sign k t) ⟨p,rfl⟩
  | inr p =>
    cases v with
    | inl y =>
      obtain ⟨t,ht⟩ := child_parent_trace sign j y (block sign k p) he
      exact disjoint_left.mp (disjoint_blocks sign hkj) ⟨p,rfl⟩
        (ht ▸ attachment_mem_block sign j t)
    | inr q =>
      have hh := (isClosedEmbedding_parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).injective he
      exact disjoint_left.mp (disjoint_blocks sign hkj) ⟨p,rfl⟩ ⟨q,hh⟩

/-- The host misses the ENTIRE original common generator chart, including
all local plumbing points and all normal parameters of the outside corridor. -/
theorem hostIn_ne_common (sign : Fin n → Bool) (p : hostSet n)
    (x : FiniteKinkGeneratorTubes.CommonSpace sign) :
    hostIn sign p ≠ FiniteKinkGeneratorTubes.actualMap sign x := by
  revert p
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      rcases q with ⟨k,q⟩
      intro p he
      obtain ⟨⟨⟨j,b⟩,a⟩,_,hp⟩ :=
        (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
          FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
          ⟨k,q⟩ p.val).mp he.symm
      have hdist := p.property j
      rw [← hp] at hdist
      change 7 / 4 ≤ dist (FiniteKinkPorts.center (j,b) + (a.1 : Plane))
        (FiniteKinkGeneratorTubes.blockCenter j) at hdist
      rw [← FiniteKinkGeneratorTubes.center_formula] at hdist
      simp only [dist_eq_norm, add_assoc, add_sub_cancel_left] at hdist
      have hn := norm_add_le (center b) (a.1 : Plane)
      rw [norm_center,mem_sphere_zero_iff_norm.mp a.1.property] at hn
      norm_num [portRadius] at hn
      linarith
    | inr q =>
      rcases q with ⟨k,q⟩
      intro p he
      have hp : p.val = FiniteKinkGeneratorTubes.translatedOutside k q :=
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      have hdist := p.property k
      rw [hp] at hdist
      change 7 / 4 ≤ dist (FiniteKinkGeneratorTubes.blockCenter k + (q.1.val : Plane))
        (FiniteKinkGeneratorTubes.blockCenter k) at hdist
      rw [dist_eq_norm, add_sub_cancel_left] at hdist
      linarith [corridor_norm_lt q.1.property]

theorem hostIn_ne_tube (sign : Fin n → Bool) (p : hostSet n) (k : Fin n)
    (t : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    hostIn sign p ≠ ExplicitFiniteGeneratorTubes.tube sign k t :=
  hostIn_ne_common sign p (ExplicitFiniteGeneratorTubes.coordinateLift sign k t)

def localOuterIn (sign : Fin n → Bool) (k : Fin n) (a : OuterTorus) : LocalFilled sign k :=
  adjunctionLower (i := attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
    (SingleKinkCancellation.restrictedTube (sign k)
      (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
        (ExplicitProtectedTube.radius_lt (sign k))).le)) (outerMark (sign k) a)

private theorem parent_interface (sign : Fin n → Bool) (k : Fin n) (p : hostSet n)
    (x : Space (sign k)) (he : hostIn sign p = block sign k x) :
    ∃ a : OuterTorus, x = outerMark (sign k) a ∧ p.val = blockOutside k (outerMarkOutside a) := by
  revert p
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      intro p he
      exact (hostIn_ne_common sign p
        (adjunctionCell (FiniteKinkPlumbing.localPorts sign)
          FiniteKinkGeneratorTubes.commonPort ⟨k,q⟩) he).elim
    | inr q =>
      intro p he
      have hp : p.val = blockOutside k q :=
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      have hd := p.property k
      rw [hp] at hd
      change 7 / 4 ≤ dist (FiniteKinkGeneratorTubes.blockCenter k + smallRadial q.1)
        (FiniteKinkGeneratorTubes.blockCenter k) at hd
      rw [dist_eq_norm,add_sub_cancel_left] at hd
      have hn : ‖(q.1 : Plane)‖ = 3 := by
        have hq : ‖(q.1 : Plane)‖ ≤ 3 := mem_closedBall_zero_iff.mp q.1.property.1
        by_cases hi : ‖(q.1 : Plane)‖ ≤ 3 / 2
        · rw [smallRadial_fixed hi] at hd
          linarith
        · rw [smallRadial_norm_outer (lt_of_not_ge hi).le] at hd
          linarith
      let a : OuterTorus := (⟨q.1,mem_sphere_zero_iff_norm.mpr hn⟩,q.2)
      exact ⟨a,rfl,hp⟩

/-- Exact classification of ALL host/block collisions in the filled quotient.
In particular no child disk or inner plumbing face is an extra interface. -/
theorem filledHost_interface (sign : Fin n → Bool) (k : Fin n) (p : hostSet n)
    (x : LocalFilled sign k) :
    parentIn sign (hostIn sign p) = filledBlock sign k x ↔
      ∃ a : OuterTorus, x = localOuterIn sign k a ∧
        p.val = blockOutside k (outerMarkOutside a) := by
  constructor
  · intro he
    revert p
    refine Quot.inductionOn x ?_
    intro x p he
    cases x with
    | inl q =>
      obtain ⟨t,ht⟩ := child_parent_trace sign k q (hostIn sign p) he.symm
      exact (hostIn_ne_tube sign p k (localTraceCoordinates sign k t) ht.symm).elim
    | inr q =>
      have hp : hostIn sign p = block sign k q :=
        (isClosedEmbedding_parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).injective he
      obtain ⟨a,ha,hp⟩ := parent_interface sign k p q hp
      refine ⟨a,?_,hp⟩
      exact congrArg (adjunctionLower _) ha
  · rintro ⟨a,rfl,hp⟩
    change parentIn sign (FiniteKinkPlumbing.outsideInclusion sign p.val) =
      parentIn sign (FiniteKinkPlumbing.outsideInclusion sign (blockOutside k (outerMarkOutside a)))
    rw [hp]

end Poincare4D.CassonDesignRealization.ArbitraryFinite
