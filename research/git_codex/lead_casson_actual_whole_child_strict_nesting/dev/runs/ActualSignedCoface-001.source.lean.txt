import ActualCofaceNonvacuity
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionSphere

/-!
# The actual signed coface: boundary location (CL-ACTUAL-SIGNED-COFACE, CP0/CP1)

The packet contract `ActualSignedCofaceContract` (`3a9f383b`) and the nonvacuity gate (`7dd975b8`) are imported unchanged.

**CP1** (`coface_boundary_checkpoint : CofaceBoundaryCheckpoint`). For both signs, every point of the literal child
coattaching face `actualCoface s` lies on the parent's product boundary `boundarySet 1` and avoids the whole parent
attaching torus. No boundary certificate is assumed and the opaque `finitePair` witness is never evaluated:

* By `cap_trace`'s own computation, a child point is glued to the parent ONLY on its base sphere
  (`norm_base_of_capCoordinates_eq_mark`).
* So the unglued child region `{‖x.1‖ < outerRadius}` has an OPEN image in the actual adjunction space
  (`isOpen_adjunctionCell_image`).
* On that region, the child bidisk coordinates and `finitePair` give two embeddings into `E4`. By invariance of domain
  (`mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint`, as in `bidiskBall_mem_sphere_iff`), a point on
  the child's NORMAL boundary `‖w‖ = normalRadius`, which is the literal coattaching face, cannot go to the open
  parent bidisk (`finitePair_childPoint_mem_boundary`).
* The corner points follow by closure. The avoidance is `outer_not_mem_cap`.

**CP0** (`actualCore_zero_mem_boundary`): the literal core point `actualCoface s (0, 0)` is a special case.

Not claimed here: CP2 (the framed signed Whitehead identification), multi-child extensions, Casson standardness, DET,
the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualSignedRamifiedDesignBridge

open Set Metric Topology
open scoped Manifold
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite (CompactHandle finitePair)
open CassonDesignRealization.ArbitraryTree (cap capCoordinates)
open FiniteKinkPorts (outerRadius outerRadius_pos)

/-! ### A general fact about adjunction spaces -/

/-- In an adjunction space, an open set of cells avoiding the attaching image has open image. -/
theorem isOpen_adjunctionCell_image {A B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (i : A → B) (φ : A → X)
    {T : Set B} (hT : IsOpen T) (hTi : Disjoint T (range i)) : IsOpen (adjunctionCell i φ '' T) := by
  rw [← (isQuotientMap_adjunctionMk i φ).isOpen_preimage]
  have hsat : ∀ a b, adjunctionRel i φ a b → a ∉ Sum.inl '' T ∧ b ∉ Sum.inl '' T := by
    rintro a b ⟨x, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, he⟩
        exact Set.disjoint_left.1 hTi ht ⟨x, (Sum.inl_injective he).symm⟩
      · rintro ⟨t, ht, he⟩
        exact Sum.inl_ne_inr he
    · refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, he⟩
        exact Sum.inl_ne_inr he
      · rintro ⟨t, ht, he⟩
        exact Set.disjoint_left.1 hTi ht ⟨x, (Sum.inl_injective he).symm⟩
  have key : ∀ a b, Relation.EqvGen (adjunctionRel i φ) a b → (a ∈ Sum.inl '' T ↔ b ∈ Sum.inl '' T) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨fun ha => absurd ha (hsat a b h).1, fun hb => absurd hb (hsat a b h).2⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hpre : adjunctionMk i φ ⁻¹' (adjunctionCell i φ '' T) = Sum.inl '' T := by
    ext z
    constructor
    · rintro ⟨t, ht, he⟩
      have he' : Quot.mk (adjunctionRel i φ) (Sum.inl t) = Quot.mk (adjunctionRel i φ) z := he
      exact (key _ _ (Quot.eqvGen_exact he')).1 ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [hpre]
  exact isOpenMap_inl _ hT

/-! ### The child is glued only on its base sphere -/

theorem capCoordinates_outer (q : ℕ) (a : FiniteKinkPorts.OuterTorus q) :
    capCoordinates q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 (CassonMarkedFamily.Arbitrary.traceRescale q a) := by
  apply (CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).injective
  change CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0
    ((CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).symm
      (CassonMarkedFamily.Arbitrary.baseRescale q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2))) = _
  rw [Homeomorph.apply_symm_apply, CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates_outer,
    CassonMarkedFamily.Arbitrary.baseRescale_boundary]

/-- A child point carried to the child's corrected attaching mark lies on the child's base sphere. -/
theorem norm_base_of_capCoordinates_eq_mark {q : ℕ} {x : CompactHandle q} {b : FiniteKinkPorts.OuterTorus 0}
    (h : capCoordinates q x = FiniteCorrectedOuterMark.correctedMark Fin.elim0 b) :
    ‖(x.1 : ℂ)‖ = outerRadius q := by
  set a := (CassonMarkedFamily.Arbitrary.traceRescale q).symm b with hadef
  have h2 : capCoordinates q x = capCoordinates q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) := by
    rw [h, capCoordinates_outer, hadef, Homeomorph.apply_symm_apply]
  have h3 := (capCoordinates q).injective h2
  rw [h3]
  exact mem_sphere_zero_iff_norm.1 a.1.property

/-! ### The unglued child region is open in the actual filled parent -/

variable {n : ℕ}

/-- The child's actual point in the filled parent, before the marked pair. -/
def childPoint (sign : Fin n → Bool) (k : Fin n) (x : CompactHandle 0) :
    CassonDesignRealization.ArbitraryFinite.Filled sign :=
  CoreFramedTubeBridge.childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) ⟨k, capCoordinates 0 x⟩

theorem cap_eq_finitePair_childPoint (sign : Fin n → Bool) (k : Fin n) (x : CompactHandle 0) :
    cap sign k 0 x = finitePair sign (childPoint sign k x) := rfl

theorem isEmbedding_childPoint (sign : Fin n → Bool) (k : Fin n) : IsEmbedding (childPoint sign k) :=
  (CoreFramedTubeBridge.isClosedEmbedding_childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)).isEmbedding.comp
    ((@IsEmbedding.sigmaMk (Fin n) (fun _ => FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool))
      (fun _ => inferInstance) k).comp (capCoordinates 0).isEmbedding)

/-- The unglued part of a child handle: base radius strictly inside. -/
def unglued (q : ℕ) : Set (CompactHandle q) := {x | ‖(x.1 : ℂ)‖ < outerRadius q}

theorem isOpen_unglued (q : ℕ) : IsOpen (unglued q) :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

theorem isOpen_childPoint_image (sign : Fin n → Bool) (k : Fin n) : IsOpen (childPoint sign k '' unglued 0) := by
  have hT : IsOpen (Sigma.mk k '' (capCoordinates 0 '' unglued 0) :
      Set (FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))) :=
    isOpenMap_sigmaMk _ ((capCoordinates 0).isOpenMap _ (isOpen_unglued 0))
  have hTi : Disjoint (Sigma.mk k '' (capCoordinates 0 '' unglued 0) :
      Set (FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))))
      (range (CoreFramedTubeBridge.correctedChildMark (count := fun _ : Fin n => 0)
        (fun _ => (Fin.elim0 : Fin 0 → Bool)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨⟨l, b⟩, hb⟩
    have hl : l = k := congrArg Sigma.fst hb
    subst hl
    have hb2 : FiniteCorrectedOuterMark.correctedMark Fin.elim0 b = capCoordinates 0 y :=
      eq_of_heq (Sigma.mk.inj hb).2
    have hn := norm_base_of_capCoordinates_eq_mark hb2.symm
    have hy' : ‖(y.1 : ℂ)‖ < outerRadius 0 := hy
    rw [hn] at hy'
    exact lt_irrefl _ hy'
  have himg : childPoint sign k '' unglued 0 =
      adjunctionCell (CoreFramedTubeBridge.correctedChildMark (count := fun _ : Fin n => 0)
          (fun _ => (Fin.elim0 : Fin 0 → Bool)))
        (FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))) ''
        (Sigma.mk k '' (capCoordinates 0 '' unglued 0)) := by
    rw [image_image, image_image]
    rfl
  rw [himg]
  exact isOpen_adjunctionCell_image _ _ hT hTi


/-! ### Invariance of domain in the literal product coordinates -/

/-- The literal product coordinates of a compact handle. -/
def handleCoords (q : ℕ) (y : CompactHandle q) : ℂ × ℂ := ((y.1 : ℂ), (y.2 : ℂ))

theorem isEmbedding_handleCoords (q : ℕ) : IsEmbedding (handleCoords q) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem norm_lt_of_mem_interior_image {q : ℕ} {S : Set (CompactHandle q)} {y : CompactHandle q}
    (h : handleCoords q y ∈ interior (handleCoords q '' S)) :
    ‖(y.1 : ℂ)‖ < outerRadius q ∧ ‖(y.2 : ℂ)‖ < normalRadius := by
  have hsub : handleCoords q '' S ⊆
      closedBall (0 : ℂ) (outerRadius q) ×ˢ closedBall (0 : ℂ) normalRadius := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z.1.2, z.2.2⟩
  have h2 := interior_mono hsub h
  rw [interior_prod_eq, interior_closedBall _ (outerRadius_pos q).ne',
    interior_closedBall _ (by norm_num [normalRadius] : normalRadius ≠ 0)] at h2
  exact ⟨mem_ball_zero_iff.1 h2.1, mem_ball_zero_iff.1 h2.2⟩

theorem mem_interior_image_handleCoords {q : ℕ} {V : Set (CompactHandle q)} (hV : IsOpen V)
    {y : CompactHandle q} (hy : y ∈ V) (h1 : ‖(y.1 : ℂ)‖ < outerRadius q)
    (h2 : ‖(y.2 : ℂ)‖ < normalRadius) : handleCoords q y ∈ interior (handleCoords q '' V) := by
  obtain ⟨W, hW, hWV⟩ := (isEmbedding_handleCoords q).isInducing.isOpen_iff.1 hV
  rw [mem_interior]
  refine ⟨W ∩ ball (0 : ℂ) (outerRadius q) ×ˢ ball (0 : ℂ) normalRadius, ?_,
    hW.inter (isOpen_ball.prod isOpen_ball), ?_⟩
  · rintro z ⟨hzW, hz1, hz2⟩
    refine ⟨(⟨z.1, ball_subset_closedBall hz1⟩, ⟨z.2, ball_subset_closedBall hz2⟩), ?_, rfl⟩
    rw [← hWV]
    exact hzW
  · refine ⟨?_, mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
    show y ∈ handleCoords q ⁻¹' W
    rw [hWV]
    exact hy

/-- Invariance of domain, transported to `ℂ × ℂ` by the existing real coordinates. -/
theorem mem_interior_range_transfer {X : Type*} [TopologicalSpace X] {f g : X → ℂ × ℂ}
    (hf : IsEmbedding f) (hg : IsEmbedding g) {x : X} (hx : f x ∈ interior (range f)) :
    g x ∈ interior (range g) := by
  have hf' : IsEmbedding (StandardKirbyReference.realCoordinates ∘ f) :=
    StandardKirbyReference.realCoordinates.isEmbedding.comp hf
  have hg' : IsEmbedding (StandardKirbyReference.realCoordinates ∘ g) :=
    StandardKirbyReference.realCoordinates.isEmbedding.comp hg
  have hx' : (StandardKirbyReference.realCoordinates ∘ f) x ∈
      interior (range (StandardKirbyReference.realCoordinates ∘ f)) := by
    rw [range_comp, ← StandardKirbyReference.realCoordinates.image_interior]
    exact mem_image_of_mem _ hx
  have h := mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint (𝓡 4) hf' hg' hx'
    BoundarylessManifold.isInteriorPoint
  rw [range_comp, ← StandardKirbyReference.realCoordinates.image_interior] at h
  exact StandardKirbyReference.realCoordinates.injective.mem_set_image.1 h

/-! ### The literal child normal boundary goes to the parent product boundary -/

/-- **Intrinsic boundary step.** An unglued child point on the child's literal normal sphere
`‖w‖ = normalRadius` is carried by the actual `finitePair` to the parent's product boundary. -/
theorem finitePair_childPoint_mem_boundary (sign : Fin n → Bool) (k : Fin n) {x : CompactHandle 0}
    (hx : ‖(x.1 : ℂ)‖ < outerRadius 0) (hw : ‖(x.2 : ℂ)‖ = normalRadius) :
    finitePair sign (childPoint sign k x) ∈ boundarySet n := by
  by_contra hnot
  have hb : ¬ (‖((finitePair sign (childPoint sign k x)).1 : ℂ)‖ = outerRadius n ∨
      ‖((finitePair sign (childPoint sign k x)).2 : ℂ)‖ = normalRadius) := hnot
  have hy1 : ‖((finitePair sign (childPoint sign k x)).1 : ℂ)‖ < outerRadius n :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 (finitePair sign (childPoint sign k x)).1.2)
      (fun h => hb (Or.inl h))
  have hy2 : ‖((finitePair sign (childPoint sign k x)).2 : ℂ)‖ < normalRadius :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 (finitePair sign (childPoint sign k x)).2.2)
      (fun h => hb (Or.inr h))
  let F : unglued 0 → ℂ × ℂ := fun u => handleCoords n (finitePair sign (childPoint sign k u.1))
  let G : unglued 0 → ℂ × ℂ := fun u => handleCoords 0 u.1
  have hF : IsEmbedding F :=
    (isEmbedding_handleCoords n).comp ((finitePair sign).isEmbedding.comp
      ((isEmbedding_childPoint sign k).comp IsEmbedding.subtypeVal))
  have hG : IsEmbedding G := (isEmbedding_handleCoords 0).comp IsEmbedding.subtypeVal
  have hrange : range F =
      handleCoords n '' (finitePair sign '' (childPoint sign k '' unglued 0)) := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, ⟨u.1, u.2, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hFu : F ⟨x, hx⟩ ∈ interior (range F) := by
    rw [hrange]
    exact mem_interior_image_handleCoords
      ((finitePair sign).isOpenMap _ (isOpen_childPoint_image sign k)) ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hy1 hy2
  have hGu := mem_interior_range_transfer hF hG hFu
  have hrangeG : range G = handleCoords 0 '' unglued 0 := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [hrangeG] at hGu
  have hlt := (norm_lt_of_mem_interior_image hGu).2
  rw [hw] at hlt
  exact lt_irrefl _ hlt

/-! ### The whole closed coface -/

theorem cofaceParam_base_norm_lt {a : Parameters} (ha : ‖(a.2 : ℂ)‖ < 2) :
    ‖((cofaceParam 0 a).1 : ℂ)‖ < outerRadius 0 := by
  change ‖(outerRadius 0 / 2) • (a.2 : ℂ)‖ < outerRadius 0
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (outerRadius_pos 0).le (by norm_num))]
  have h0 := outerRadius_pos 0
  nlinarith

theorem cofaceParam_normal_norm (q : ℕ) (a : Parameters) :
    ‖((cofaceParam q a).2 : ℂ)‖ = normalRadius := by
  change ‖normalRadius • (a.1.toCircle : ℂ)‖ = normalRadius
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [normalRadius]), Circle.norm_coe, mul_one]

theorem isClosed_boundarySet (q : ℕ) : IsClosed (boundarySet q) := by
  have h1 : IsClosed {x : CompactHandle q | ‖(x.1 : ℂ)‖ = outerRadius q} :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  have h2 : IsClosed {x : CompactHandle q | ‖(x.2 : ℂ)‖ = normalRadius} :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  exact h1.union h2

/-- The non-corner coface parameters are dense; the corners `‖z‖ = 2` are reached by closure. -/
theorem dense_noncorner : Dense {a : Parameters | ‖(a.2 : ℂ)‖ < 2} := by
  have hball : Dense {z : closedBall (0 : ℂ) 2 | ‖(z : ℂ)‖ < 2} := by
    rw [dense_iff_closure_eq, IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : Subtype.val '' {z : closedBall (0 : ℂ) 2 | ‖(z : ℂ)‖ < 2} = ball (0 : ℂ) 2 := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact mem_ball_zero_iff.2 hz
      · intro hw
        exact ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩
    rw [himg, closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
    ext z
    exact iff_of_true z.2 (mem_univ z)
  have hset : {a : Parameters | ‖(a.2 : ℂ)‖ < 2} =
      (univ : Set Real.Angle) ×ˢ {z : closedBall (0 : ℂ) 2 | ‖(z : ℂ)‖ < 2} := by
    ext a
    simp
  rw [hset]
  exact dense_univ.prod hball

/-- **CP1.** For both signs, the entire literal closed coattaching face of the actual one-child cap
lies on the parent's product boundary and misses the whole parent attaching torus. -/
theorem coface_boundary_checkpoint : CofaceBoundaryCheckpoint := by
  intro s a
  refine ⟨?_, ?_⟩
  · have hP : IsClosed (actualCoface s ⁻¹' boundarySet 1) :=
      (isClosed_boundarySet 1).preimage (continuous_actualCoface s)
    have hD : {a : Parameters | ‖(a.2 : ℂ)‖ < 2} ⊆ actualCoface s ⁻¹' boundarySet 1 := by
      intro b hb
      exact finitePair_childPoint_mem_boundary (fun _ : Fin 1 => s) 0
        (cofaceParam_base_norm_lt hb) (cofaceParam_normal_norm 0 b)
    have hcl := hP.closure_subset_iff.2 hD
    rw [dense_noncorner.closure_eq] at hcl
    exact hcl (mem_univ a)
  · rintro ⟨b, hb⟩
    exact CassonDesignRealization.ArbitraryTree.outer_not_mem_cap (fun _ : Fin 1 => s) 0 0 b
      ⟨cofaceParam 0 a, hb.symm⟩

/-- **CP0.** The literal core point `actualCoface s (0, 0)`, for both signs, directly from the
intrinsic boundary step: its child input has base `0` and normal `normalRadius * 1`. -/
theorem actualCore_zero_mem_boundary (s : Bool) :
    actualCoface s (0, ⟨0, by simp⟩) ∈ boundarySet 1 ∧
      actualCoface s (0, ⟨0, by simp⟩) ∉ Set.range (fun b => (parentOuter b).val) := by
  refine ⟨?_, (coface_boundary_checkpoint s _).2⟩
  refine finitePair_childPoint_mem_boundary (fun _ : Fin 1 => s) 0 ?_ (cofaceParam_normal_norm 0 _)
  change ‖(outerRadius 0 / 2) • (0 : ℂ)‖ < outerRadius 0
  rw [smul_zero, norm_zero]
  exact outerRadius_pos 0

/-! ### CP2 infrastructure (target-independent): boundary restriction and witness independence

The actual `finitePair` is pinned down only on the parent attaching torus. The reduction
`framedFaceStatement_witness_iff` shows that the CP2 shape is the same statement for every homeomorphism with that
outer specification. No target is asserted here. -/

theorem mem_interior_range_handleCoords_iff {q : ℕ} (y : CompactHandle q) :
    handleCoords q y ∈ interior (range (handleCoords q)) ↔ y ∉ boundarySet q := by
  have hrange : range (handleCoords q) =
      closedBall (0 : ℂ) (outerRadius q) ×ˢ closedBall (0 : ℂ) normalRadius := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.2, x.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(⟨z.1, h1⟩, ⟨z.2, h2⟩), rfl⟩
  rw [hrange, interior_prod_eq, interior_closedBall _ (outerRadius_pos q).ne',
    interior_closedBall _ (by norm_num [normalRadius] : normalRadius ≠ 0)]
  have h1 := mem_closedBall_zero_iff.1 y.1.2
  have h2 := mem_closedBall_zero_iff.1 y.2.2
  simp only [Set.mem_prod, mem_ball_zero_iff, handleCoords, boundarySet, Set.mem_ofPred_eq, not_or]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a.ne, b.ne⟩
  · rintro ⟨a, b⟩
    exact ⟨lt_of_le_of_ne h1 a, lt_of_le_of_ne h2 b⟩

/-- Every homeomorphism between compact handles preserves the literal product boundary (invariance of domain). -/
theorem homeomorph_mem_boundarySet_iff {q q' : ℕ} (h : CompactHandle q ≃ₜ CompactHandle q')
    (y : CompactHandle q) : h y ∈ boundarySet q' ↔ y ∈ boundarySet q := by
  have key : ∀ {q q' : ℕ} (h : CompactHandle q ≃ₜ CompactHandle q') (y : CompactHandle q),
      y ∉ boundarySet q → h y ∉ boundarySet q' := by
    intro q q' h y hy
    rw [← mem_interior_range_handleCoords_iff] at hy ⊢
    have hg : IsEmbedding (handleCoords q' ∘ h) := (isEmbedding_handleCoords q').comp h.isEmbedding
    have ht := mem_interior_range_transfer (isEmbedding_handleCoords q) hg hy
    rw [range_comp, h.surjective.range_eq, image_univ] at ht
    exact ht
  constructor
  · intro hb
    by_contra hy
    exact key h y hy hb
  · intro hb
    by_contra hy
    have ht := key h.symm (h y) hy
    rw [Homeomorph.symm_apply_apply] at ht
    exact ht hb

/-- The restriction of a compact-handle homeomorphism to the literal boundary spheres. -/
def boundaryRestrict {q q' : ℕ} (h : CompactHandle q ≃ₜ CompactHandle q') :
    BoundarySphere q ≃ₜ BoundarySphere q' :=
  h.subtype (fun y => (homeomorph_mem_boundarySet_iff h y).symm)

theorem boundaryRestrict_val {q q' : ℕ} (h : CompactHandle q ≃ₜ CompactHandle q') (y : BoundarySphere q) :
    (boundaryRestrict h y).val = h y.val := rfl

/-- The CP2 shape for an arbitrary face map `Φ` and an arbitrary target `T`. -/
def FramedFaceStatement (Φ T : Parameters → CompactHandle 1) : Prop :=
  ∃ H : BoundarySphere 1 ≃ₜ BoundarySphere 1,
    (∀ a : FiniteKinkPorts.OuterTorus 1, H (parentOuter a) = parentOuter a) ∧
    ∀ a : Parameters, ∃ ha : Φ a ∈ boundarySet 1, (H ⟨Φ a, ha⟩).val = T a

theorem signedFramedWhiteheadCheckpoint_iff :
    SignedFramedWhiteheadCheckpoint ↔ ∀ s : Bool, ∃ reverseLongitude reverseNormal : Bool,
      FramedFaceStatement (actualCoface s)
        (fun a => cofaceParam 1 (signedTubeParam s (parameterGauge reverseLongitude reverseNormal a))) := by
  constructor
  · intro h s
    obtain ⟨rL, rN, H, hH, hface⟩ := h s
    exact ⟨rL, rN, H, hH, hface⟩
  · intro h s
    obtain ⟨rL, rN, H, hH, hface⟩ := h s
    exact ⟨rL, rN, H, hH, hface⟩

/-- Composing the face with a handle homeomorphism that fixes the whole parent attaching torus does not change the
CP2 shape. -/
theorem framedFaceStatement_comp_iff (K : CompactHandle 1 ≃ₜ CompactHandle 1)
    (hK : ∀ a : FiniteKinkPorts.OuterTorus 1, K (parentOuter a).val = (parentOuter a).val)
    (Φ T : Parameters → CompactHandle 1) :
    FramedFaceStatement (fun a => K (Φ a)) T ↔ FramedFaceStatement Φ T := by
  have hfix : ∀ a : FiniteKinkPorts.OuterTorus 1, boundaryRestrict K (parentOuter a) = parentOuter a :=
    fun a => Subtype.ext (hK a)
  constructor
  · rintro ⟨H, hH, hface⟩
    refine ⟨(boundaryRestrict K).trans H, fun a => ?_, fun a => ?_⟩
    · change H (boundaryRestrict K (parentOuter a)) = parentOuter a
      rw [hfix, hH]
    · obtain ⟨ha, he⟩ := hface a
      refine ⟨(homeomorph_mem_boundarySet_iff K (Φ a)).1 ha, ?_⟩
      exact he
  · rintro ⟨H, hH, hface⟩
    refine ⟨(boundaryRestrict K).symm.trans H, fun a => ?_, fun a => ?_⟩
    · have hs : (boundaryRestrict K).symm (parentOuter a) = parentOuter a := by
        apply (boundaryRestrict K).injective
        rw [Homeomorph.apply_symm_apply, hfix]
      change H ((boundaryRestrict K).symm (parentOuter a)) = parentOuter a
      rw [hs, hH]
    · obtain ⟨ha, he⟩ := hface a
      refine ⟨(homeomorph_mem_boundarySet_iff K (Φ a)).2 ha, ?_⟩
      have hs : (boundaryRestrict K).symm ⟨K (Φ a), (homeomorph_mem_boundarySet_iff K (Φ a)).2 ha⟩ =
          ⟨Φ a, ha⟩ := by
        apply (boundaryRestrict K).injective
        rw [Homeomorph.apply_symm_apply]
        rfl
      change (H ((boundaryRestrict K).symm ⟨K (Φ a), _⟩)).val = T a
      rw [hs]
      exact he

/-- **Witness independence.** For ANY homeomorphism `Q` with the actual parent outer specification of `finitePair`,
the CP2 shape of the actual coface is equivalent to the same statement for `Q`. -/
theorem framedFaceStatement_witness_iff (s : Bool)
    (Q : CassonDesignRealization.ArbitraryFinite.Filled (fun _ : Fin 1 => s) ≃ₜ CompactHandle 1)
    (hQ : ∀ a : FiniteKinkPorts.OuterTorus 1,
      Q (CassonDesignRealization.ArbitraryFinite.outerIn (fun _ : Fin 1 => s) a) =
        (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2))
    (T : Parameters → CompactHandle 1) :
    FramedFaceStatement (actualCoface s) T ↔
      FramedFaceStatement (fun a => Q (childPoint (fun _ : Fin 1 => s) 0 (cofaceParam 0 a))) T := by
  let K : CompactHandle 1 ≃ₜ CompactHandle 1 := (finitePair (fun _ : Fin 1 => s)).symm.trans Q
  have hK : ∀ a : FiniteKinkPorts.OuterTorus 1, K (parentOuter a).val = (parentOuter a).val := by
    intro a
    change Q ((finitePair (fun _ : Fin 1 => s)).symm (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2)) =
      (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2)
    rw [← CassonDesignRealization.ArbitraryFinite.finitePair_outer (fun _ : Fin 1 => s) a,
      Homeomorph.symm_apply_apply, hQ]
    exact (CassonDesignRealization.ArbitraryFinite.finitePair_outer (fun _ : Fin 1 => s) a).symm
  rw [← framedFaceStatement_comp_iff K hK (actualCoface s) T]
  have hfun : (fun a => K (actualCoface s a)) =
      (fun a => Q (childPoint (fun _ : Fin 1 => s) 0 (cofaceParam 0 a))) := by
    funext a
    change Q ((finitePair (fun _ : Fin 1 => s)).symm
      (finitePair (fun _ : Fin 1 => s) (childPoint (fun _ : Fin 1 => s) 0 (cofaceParam 0 a)))) = _
    rw [Homeomorph.symm_apply_apply]
  rw [hfun]

/-! ### The child part of the intrinsic boundary, both directions -/

/-- An unglued actual child point lies on the parent's product boundary exactly when it lies on the child's literal
normal sphere. -/
theorem finitePair_childPoint_mem_boundary_iff (sign : Fin n → Bool) (k : Fin n) {x : CompactHandle 0}
    (hx : ‖(x.1 : ℂ)‖ < outerRadius 0) :
    finitePair sign (childPoint sign k x) ∈ boundarySet n ↔ ‖(x.2 : ℂ)‖ = normalRadius := by
  refine ⟨fun hb => ?_, finitePair_childPoint_mem_boundary sign k hx⟩
  by_contra hw
  have hw' : ‖(x.2 : ℂ)‖ < normalRadius := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2.2) hw
  let F : unglued 0 → ℂ × ℂ := fun u => handleCoords n (finitePair sign (childPoint sign k u.1))
  let G : unglued 0 → ℂ × ℂ := fun u => handleCoords 0 u.1
  have hF : IsEmbedding F :=
    (isEmbedding_handleCoords n).comp ((finitePair sign).isEmbedding.comp
      ((isEmbedding_childPoint sign k).comp IsEmbedding.subtypeVal))
  have hG : IsEmbedding G := (isEmbedding_handleCoords 0).comp IsEmbedding.subtypeVal
  have hrangeG : range G = handleCoords 0 '' unglued 0 := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hGu : G ⟨x, hx⟩ ∈ interior (range G) := by
    rw [hrangeG]
    exact mem_interior_image_handleCoords (isOpen_unglued 0) hx hx hw'
  have hFu := mem_interior_range_transfer hG hF hGu
  have hsub : range F ⊆ range (handleCoords n) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  have hint := interior_mono hsub hFu
  exact ((mem_interior_range_handleCoords_iff _).1 hint) hb

/-! ### The actual child product chart: proper, locally flat product disks (actual side of the framing question)

Codex's review (`actual_signed_coface_framing_review`) proves that the actual fibres `cap s 0 0 (b, ·)` are closed
embeddings, pairwise disjoint, and bound the coface circles. What remains for those disks, before any linking
statement, is proved here:
* properness: a fibre with `‖b‖ < outerRadius 0` meets the parent sphere EXACTLY in its normal circle, and its open
  disk lies in the open 4-ball;
* local flatness including the boundary collar: one open embedding of the whole unglued child region onto an OPEN subset
  of the parent handle carries every such fibre to a flat product slice.

The classical linking/intersection theorem is not proved or assumed. -/

/-- The actual child chart on the unglued child region. -/
def childChart (s : Bool) (x : unglued 0) : CompactHandle 1 :=
  finitePair (fun _ : Fin 1 => s) (childPoint (fun _ : Fin 1 => s) 0 x.1)

theorem childChart_eq_cap (s : Bool) (x : unglued 0) :
    childChart s x = cap (fun _ : Fin 1 => s) 0 0 x.1 := rfl

/-- **Local flatness with collar.** The actual child chart is an open embedding into the parent handle. -/
theorem isOpenEmbedding_childChart (s : Bool) : IsOpenEmbedding (childChart s) := by
  have hemb : IsEmbedding (childChart s) :=
    (finitePair (fun _ : Fin 1 => s)).isEmbedding.comp
      ((isEmbedding_childPoint (fun _ : Fin 1 => s) 0).comp IsEmbedding.subtypeVal)
  refine ⟨hemb, ?_⟩
  have hr : range (childChart s) =
      finitePair (fun _ : Fin 1 => s) '' (childPoint (fun _ : Fin 1 => s) 0 '' unglued 0) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x.1, x.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [hr]
  exact (finitePair (fun _ : Fin 1 => s)).isOpenMap _ (isOpen_childPoint_image (fun _ : Fin 1 => s) 0)

/-- **Properness.** An actual product disk over a base point inside the child base disk meets the parent product
boundary exactly in its normal circle. -/
theorem cap_fiber_mem_boundary_iff (s : Bool) {b : closedBall (0 : ℂ) (outerRadius 0)}
    (hb : ‖(b : ℂ)‖ < outerRadius 0) (w : closedBall (0 : ℂ) normalRadius) :
    cap (fun _ : Fin 1 => s) 0 0 (b, w) ∈ boundarySet 1 ↔ ‖(w : ℂ)‖ = normalRadius :=
  finitePair_childPoint_mem_boundary_iff (fun _ : Fin 1 => s) 0 (x := (b, w)) hb

/-- The coface circles are the boundaries of these product disks: for `‖z‖ < 2` the base point is inside the child
base disk, so `cap_fiber_mem_boundary_iff` applies to every coface longitude and to the core. -/
theorem cofaceParam_base_mem_unglued {a : Parameters} (ha : ‖(a.2 : ℂ)‖ < 2) :
    cofaceParam 0 a ∈ unglued 0 :=
  cofaceParam_base_norm_lt ha

/-! ### Proposed corrected CP2 target (a PROPOSAL for root; the fixed contract is unchanged)

The contract's `signedTubeParam` uses `tubeChart`, whose longitude has linking number ±2 with its core
(`CP2-FRAMING-OBSTRUCTION.md`). The source twist `z ↦ u.toCircle² · z` gives the zero-framed chart. A single global
sign constant `c` records the orientation convention, which the explicit construction must fix; the two signs must
still give mirror tubes. -/

theorem norm_twist (u : Real.Angle) (z : ℂ) : ‖(u.toCircle : ℂ) ^ 2 * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

/-- The zero-framed signed tube in coface coordinates (proposal). -/
def signedTubeParam₀ (s : Bool) (a : Parameters) : Parameters :=
  let y := BingShrinking.Whitehead.tubeChart (a.1, (a.1.toCircle : ℂ) ^ 2 * (a.2 : ℂ))
  (y.1, ⟨if s then (starRingEnd ℂ) y.2 else y.2, by
    rw [mem_closedBall_zero_iff]
    have hy : ‖y.2‖ ≤ 2 := BingShrinking.Whitehead.norm_tubeChart_le (u := a.1)
      (by rw [norm_twist]; exact mem_closedBall_zero_iff.1 a.2.property)
    cases s
    · change ‖y.2‖ ≤ 2
      exact hy
    · change ‖(starRingEnd ℂ) y.2‖ ≤ 2
      simpa only [Complex.norm_conj] using hy⟩)

/-- The corrected CP2 shape (proposal). The derived convention (report addendum 2) is `c = true`. -/
def CorrectedSignedFramedCheckpoint (c : Bool) : Prop :=
  ∀ s : Bool, ∃ reverseLongitude reverseNormal : Bool,
    FramedFaceStatement (actualCoface s)
      (fun a => cofaceParam 1 (signedTubeParam₀ (xor s c) (parameterGauge reverseLongitude reverseNormal a)))

end Poincare4D.ActualSignedRamifiedDesignBridge

#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.actualCore_zero_mem_boundary
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.coface_boundary_checkpoint
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.framedFaceStatement_witness_iff
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.finitePair_childPoint_mem_boundary_iff
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.isOpenEmbedding_childChart
#print axioms Poincare4D.ActualSignedRamifiedDesignBridge.cap_fiber_mem_boundary_iff
