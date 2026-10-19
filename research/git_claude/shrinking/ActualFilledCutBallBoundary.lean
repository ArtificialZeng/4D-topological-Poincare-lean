import ActualCutGeneratorBallTube
import ActualSignedCoface

/-!
# The actual filled cut-ball boundary (CL-ACTUAL-FILLED-CUT-BALL-BOUNDARY)

Dispatch `0ac2fa616`; ACK `b25633823`. Continues the positive cut-ball route after `c0b93cde3` (receipt 43).

The FIXED actual filled boundary is the preimage of the literal bidisk boundary `{‖u‖ = 2 ∨ ‖v‖ = r}` under the
existing `SingleKinkCancellation.cancellation negative hr hle : RestrictedFilled negative hle ≃ₜ LargeDisk × NormalDisk r`.
No model replacement and no assumed classification.

* Invariance (`homeomorph_mem_bidiskBoundary_iff`): every homeomorphism between closed bidisks of any radii preserves
  their literal boundaries (invariance of domain, by the existing `mem_interior_range_transfer`). Hence
  `finitePair_mem_boundary_iff` LINKS the fixed `finitePair` boundary and the fixed `filledToSingle`/`cancellation`
  boundary by a proved equality; their restrictions are not assumed to agree.
* CP3 bridge (`framedFaceStatement_of_filledBoundary`): a homeomorphism `ψ` of this fixed filled boundary onto
  `BoundarySphere 1`, preserving the whole parent outer torus and taking the whole child coface to `T`, gives
  `FramedFaceStatement (actualCoface s) T`. `ψ` remains a named later input.
* CP1 (`cell_mem_filledBoundary_iff`): EVERY closed child point `(z, w)`, seam and corner included, is in the fixed
  boundary iff `‖w‖ = r`. On the fixed cancellation this is the existing `rfl` cell formula (`‖diskShift z‖ ≤ 1 < 2`).
  The `finitePair` corollary `childPoint_mem_boundary_iff` extends the old unglued-only
  `finitePair_childPoint_mem_boundary_iff` to the whole closed handle.
* CP2 (`lower_mem_filledBoundary_iff`): the brief's three-condition law for every cut-ball point.

Not claimed: the S³ identification `ψ`, framed CP2, cancellation standardness, DET.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFilledCutBallBoundary

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology

/-! ### Literal boundaries of closed bidisks, and their invariance -/

/-- A closed bidisk in `ℂ × ℂ`. -/
abbrev Bidisk (a b : ℝ) := closedBall (0 : ℂ) a × closedBall (0 : ℂ) b

def bidiskCoords {a b : ℝ} (y : Bidisk a b) : ℂ × ℂ := ((y.1 : ℂ), (y.2 : ℂ))

theorem isEmbedding_bidiskCoords (a b : ℝ) : IsEmbedding (bidiskCoords (a := a) (b := b)) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

/-- The literal bidisk boundary. -/
def bidiskBoundary (a b : ℝ) : Set (Bidisk a b) := {y | ‖(y.1 : ℂ)‖ = a ∨ ‖(y.2 : ℂ)‖ = b}

theorem isClosed_bidiskBoundary (a b : ℝ) : IsClosed (bidiskBoundary a b) :=
  (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).union
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const)

theorem range_bidiskCoords (a b : ℝ) :
    range (bidiskCoords (a := a) (b := b)) = closedBall (0 : ℂ) a ×ˢ closedBall (0 : ℂ) b := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.2, x.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨z.1, h1⟩, ⟨z.2, h2⟩), rfl⟩

theorem not_mem_bidiskBoundary_iff {a b : ℝ} (y : Bidisk a b) :
    y ∉ bidiskBoundary a b ↔ ‖(y.1 : ℂ)‖ < a ∧ ‖(y.2 : ℂ)‖ < b := by
  have h1 := mem_closedBall_zero_iff.1 y.1.2
  have h2 := mem_closedBall_zero_iff.1 y.2.2
  simp only [bidiskBoundary, Set.mem_ofPred_eq, not_or]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨lt_of_le_of_ne h1 hx, lt_of_le_of_ne h2 hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx.ne, hy.ne⟩

theorem mem_interior_range_bidiskCoords_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : Bidisk a b) :
    bidiskCoords y ∈ interior (range (bidiskCoords (a := a) (b := b))) ↔ y ∉ bidiskBoundary a b := by
  rw [range_bidiskCoords, interior_prod_eq, interior_closedBall _ ha.ne', interior_closedBall _ hb.ne',
    not_mem_bidiskBoundary_iff]
  simp only [Set.mem_prod, mem_ball_zero_iff, bidiskCoords]

/-- Interior points of the image of an open set are exactly its non-boundary points. -/
theorem mem_interior_image_bidiskCoords_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {V : Set (Bidisk a b)}
    (hV : IsOpen V) {y : Bidisk a b} (hy : y ∈ V) :
    bidiskCoords y ∈ interior (bidiskCoords '' V) ↔ y ∉ bidiskBoundary a b := by
  constructor
  · intro h
    rw [← mem_interior_range_bidiskCoords_iff ha hb]
    exact interior_mono (image_subset_range _ _) h
  · intro h
    rw [not_mem_bidiskBoundary_iff] at h
    obtain ⟨W, hW, hWV⟩ := (isEmbedding_bidiskCoords a b).isInducing.isOpen_iff.1 hV
    rw [mem_interior]
    refine ⟨W ∩ ball (0 : ℂ) a ×ˢ ball (0 : ℂ) b, ?_, hW.inter (isOpen_ball.prod isOpen_ball), ?_⟩
    · rintro z ⟨hzW, hz1, hz2⟩
      refine ⟨(⟨z.1, ball_subset_closedBall hz1⟩, ⟨z.2, ball_subset_closedBall hz2⟩), ?_, rfl⟩
      rw [← hWV]
      exact hzW
    · refine ⟨?_, mem_ball_zero_iff.2 h.1, mem_ball_zero_iff.2 h.2⟩
      show y ∈ bidiskCoords ⁻¹' W
      rw [hWV]
      exact hy

/-- **Invariance.** A homeomorphism between closed bidisks preserves the literal boundaries. -/
theorem homeomorph_mem_bidiskBoundary_iff {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : Bidisk a b ≃ₜ Bidisk a' b') (y : Bidisk a b) :
    h y ∈ bidiskBoundary a' b' ↔ y ∈ bidiskBoundary a b := by
  have key : ∀ {a b a' b' : ℝ}, 0 < a → 0 < b → 0 < a' → 0 < b' → ∀ (h : Bidisk a b ≃ₜ Bidisk a' b')
      (y : Bidisk a b), y ∉ bidiskBoundary a b → h y ∉ bidiskBoundary a' b' := by
    intro a b a' b' ha hb ha' hb' h y hy
    rw [← mem_interior_range_bidiskCoords_iff ha hb] at hy
    rw [← mem_interior_range_bidiskCoords_iff ha' hb']
    have hg : IsEmbedding (bidiskCoords ∘ h) := (isEmbedding_bidiskCoords a' b').comp h.isEmbedding
    have ht := ActualSignedRamifiedDesignBridge.mem_interior_range_transfer (isEmbedding_bidiskCoords a b) hg hy
    rw [range_comp, h.surjective.range_eq, image_univ] at ht
    exact ht
  constructor
  · intro hb1
    by_contra hy
    exact key ha hb ha' hb' h y hy hb1
  · intro hb1
    by_contra hy
    have ht := key ha' hb' ha hb h.symm (h y) hy
    rw [Homeomorph.symm_apply_apply] at ht
    exact ht hb1

/-! ### Adjunction spaces: lower points off the attaching image -/

section Adjunction

variable {A B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (i : A → B) (φ : A → X)

omit [TopologicalSpace B] [TopologicalSpace X] in
theorem adjunctionMk_preimage_lower_image {S : Set X} (hS : Disjoint S (range φ)) :
    adjunctionMk i φ ⁻¹' (adjunctionLower (i := i) φ '' S) = Sum.inr '' S := by
  have hsat : ∀ a b, adjunctionRel i φ a b → a ∉ Sum.inr '' S ∧ b ∉ Sum.inr '' S := by
    rintro a b ⟨x, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨t, -, he⟩
        exact Sum.inr_ne_inl he
      · rintro ⟨t, ht, he⟩
        exact Set.disjoint_left.1 hS ht ⟨x, (Sum.inr_injective he).symm⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, he⟩
        exact Set.disjoint_left.1 hS ht ⟨x, (Sum.inr_injective he).symm⟩
      · rintro ⟨t, -, he⟩
        exact Sum.inr_ne_inl he
  have key : ∀ a b, Relation.EqvGen (adjunctionRel i φ) a b → (a ∈ Sum.inr '' S ↔ b ∈ Sum.inr '' S) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨fun ha => absurd ha (hsat a b h).1, fun hb => absurd hb (hsat a b h).2⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  ext z
  constructor
  · rintro ⟨t, ht, he⟩
    have he' : Quot.mk (adjunctionRel i φ) (Sum.inr t) = Quot.mk (adjunctionRel i φ) z := he
    exact (key _ _ (Quot.eqvGen_exact he')).1 ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

/-- An open set of lower points avoiding the attaching image has open image. -/
theorem isOpen_adjunctionLower_image {V : Set X} (hV : IsOpen V) (hVi : Disjoint V (range φ)) :
    IsOpen (adjunctionLower (i := i) φ '' V) := by
  rw [← (isQuotientMap_adjunctionMk i φ).isOpen_preimage, adjunctionMk_preimage_lower_image i φ hVi]
  exact isOpenMap_inr _ hV

omit [TopologicalSpace B] [TopologicalSpace X] in
/-- A lower point off the attaching image is identified with no other lower point. -/
theorem adjunctionLower_eq_of_not_mem {u u' : X} (hu : u ∉ range φ)
    (h : adjunctionLower (i := i) φ u = adjunctionLower (i := i) φ u') : u = u' := by
  have hS : Disjoint ({u} : Set X) (range φ) := Set.disjoint_singleton_left.2 hu
  have hmem : Sum.inr u' ∈ adjunctionMk i φ ⁻¹' (adjunctionLower (i := i) φ '' {u}) := ⟨u, rfl, h⟩
  rw [adjunctionMk_preimage_lower_image i φ hS] at hmem
  obtain ⟨t, ht, he⟩ := hmem
  rw [mem_singleton_iff] at ht
  rw [← ht]
  exact Sum.inr_injective he

end Adjunction

/-! ### The fixed actual filled boundary -/

section Fixed

variable (negative : Bool) {r : ℝ} (hr : 0 < r) (hle : r ≤ ExplicitPeriodicTube.radius negative)

/-- The FIXED actual filled boundary: the literal bidisk boundary pulled back by the existing cancellation. -/
def filledBoundary : Set (SingleKinkCancellation.RestrictedFilled negative hle) :=
  (SingleKinkCancellation.cancellation negative hr hle) ⁻¹' bidiskBoundary 2 r

theorem isClosed_filledBoundary : IsClosed (filledBoundary negative hr hle) :=
  (isClosed_bidiskBoundary 2 r).preimage (SingleKinkCancellation.cancellation negative hr hle).continuous

/-- **CP1 (whole closed child handle).** Seam and corner included, a child point is on the fixed boundary
exactly on the normal sphere. -/
theorem cell_mem_filledBoundary_iff (z : ReferenceCancellation.Disk) (w : ReferenceCancellation.NormalDisk r) :
    adjunctionCell (ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle)
        (z, w) ∈ filledBoundary negative hr hle ↔ ‖(w : ℂ)‖ = r := by
  change ‖((SingleKinkCancellation.cancellation negative hr hle (adjunctionCell
      (ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle)
        (z, w))).1 : ℂ)‖ = 2 ∨
    ‖((SingleKinkCancellation.cancellation negative hr hle (adjunctionCell
      (ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle)
        (z, w))).2 : ℂ)‖ = r ↔ _
  rw [SingleKinkCancellation.cancellation_cell, SingleKinkCancellation.cancellation_cell_normal]
  have hz : ‖((SingleKinkCancellation.diskShift z : ReferenceCancellation.Disk) : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (SingleKinkCancellation.diskShift z).2
  constructor
  · rintro (h | h)
    · linarith
    · exact h
  · exact Or.inr

end Fixed

/-! ### The link with the fixed marked pair, and the CP3 bridge -/

section Link

open ActualSignedRamifiedDesignBridge
open CassonDesignRealization.ArbitraryFinite (CompactHandle finitePair)
open CassonDesignRealization.ArbitraryTree (capCoordinates)

variable (s : Bool)

/-- The one-kink sign function. -/
abbrev sgn : Fin 1 → Bool := fun _ => s

/-- The fixed actual filled boundary at the original radius `tubeRadius`. -/
abbrev actualBoundary : Set (SingleKinkCancellation.RestrictedFilled s (FiniteSingleCancellation.tubeRadius_le (sgn s))) :=
  filledBoundary s (FiniteSingleCancellation.tubeRadius_pos (sgn s)) (FiniteSingleCancellation.tubeRadius_le (sgn s))

/-- **The two fixed boundaries agree**, by invariance of domain (`homeomorph_mem_bidiskBoundary_iff`). -/
theorem finitePair_mem_boundary_iff (x : CassonDesignRealization.ArbitraryFinite.Filled (sgn s)) :
    finitePair (sgn s) x ∈ boundarySet 1 ↔ FiniteSingleCancellation.filledToSingle (sgn s) x ∈ actualBoundary s := by
  let h : Bidisk (FiniteKinkPorts.outerRadius 1) GlobalSelfPlumbing.normalRadius ≃ₜ
      Bidisk 2 (FiniteSingleCancellation.tubeRadius (sgn s)) :=
    (finitePair (sgn s)).symm.trans ((FiniteSingleCancellation.filledToSingle (sgn s)).trans
      (SingleKinkCancellation.cancellation s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
        (FiniteSingleCancellation.tubeRadius_le (sgn s))))
  have hy := homeomorph_mem_bidiskBoundary_iff (FiniteKinkPorts.outerRadius_pos 1)
    (by norm_num [GlobalSelfPlumbing.normalRadius]) (by norm_num)
    (FiniteSingleCancellation.tubeRadius_pos (sgn s)) h (finitePair (sgn s) x)
  have he : h (finitePair (sgn s) x) = SingleKinkCancellation.cancellation s
      (FiniteSingleCancellation.tubeRadius_pos (sgn s)) (FiniteSingleCancellation.tubeRadius_le (sgn s))
        (FiniteSingleCancellation.filledToSingle (sgn s) x) := by
    change SingleKinkCancellation.cancellation s _ _ (FiniteSingleCancellation.filledToSingle (sgn s)
      ((finitePair (sgn s)).symm (finitePair (sgn s) x))) = _
    rw [Homeomorph.symm_apply_apply]
  rw [he] at hy
  exact hy.symm

/-- The marked-pair boundary, restricted, with its fixed `filledToSingle` image. -/
def boundaryLink : {x : CassonDesignRealization.ArbitraryFinite.Filled (sgn s) // finitePair (sgn s) x ∈ boundarySet 1}
    ≃ₜ actualBoundary s :=
  (FiniteSingleCancellation.filledToSingle (sgn s)).subtype (fun x => finitePair_mem_boundary_iff s x)

def boundaryPair : {x : CassonDesignRealization.ArbitraryFinite.Filled (sgn s) // finitePair (sgn s) x ∈ boundarySet 1}
    ≃ₜ BoundarySphere 1 :=
  (finitePair (sgn s)).subtype (fun _ => Iff.rfl)

theorem outerIn_mem (a : FiniteKinkPorts.OuterTorus 1) :
    finitePair (sgn s) (CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a) ∈ boundarySet 1 := by
  rw [CassonDesignRealization.ArbitraryFinite.finitePair_outer]
  exact Or.inl (mem_sphere_zero_iff_norm.1 a.1.property)

theorem filledToSingle_outerIn_mem (a : FiniteKinkPorts.OuterTorus 1) :
    FiniteSingleCancellation.filledToSingle (sgn s) (CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a) ∈
      actualBoundary s :=
  (finitePair_mem_boundary_iff s _).1 (outerIn_mem s a)

theorem filledToSingle_coface_mem (a : Parameters) :
    FiniteSingleCancellation.filledToSingle (sgn s) (childPoint (sgn s) 0 (cofaceParam 0 a)) ∈ actualBoundary s :=
  (finitePair_mem_boundary_iff s _).1 (coface_boundary_checkpoint s a).1

/-- **CP3 bridge.** A homeomorphism `ψ` of the FIXED actual filled boundary onto `BoundarySphere 1` that preserves the
whole parent outer torus and takes the whole child coface to `T` gives the original framed-face statement. -/
theorem framedFaceStatement_of_filledBoundary (T : Parameters → CompactHandle 1)
    (ψ : actualBoundary s ≃ₜ BoundarySphere 1)
    (hP : ∀ a, ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a)
    (hC : ∀ a, (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) = T a) :
    FramedFaceStatement (actualCoface s) T := by
  refine ⟨(boundaryPair s).symm.trans ((boundaryLink s).trans ψ), fun a => ?_, fun a =>
    ⟨(coface_boundary_checkpoint s a).1, ?_⟩⟩
  · have hs : (boundaryPair s).symm (parentOuter a) =
        ⟨CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a, outerIn_mem s a⟩ := by
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      exact (CassonDesignRealization.ArbitraryFinite.finitePair_outer (sgn s) a).symm
    change ψ (boundaryLink s ((boundaryPair s).symm (parentOuter a))) = parentOuter a
    rw [hs]
    exact hP a
  · have hs : (boundaryPair s).symm ⟨actualCoface s a, (coface_boundary_checkpoint s a).1⟩ =
        ⟨childPoint (sgn s) 0 (cofaceParam 0 a), (coface_boundary_checkpoint s a).1⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change (ψ (boundaryLink s ((boundaryPair s).symm ⟨actualCoface s a, _⟩)) : CompactHandle 1) = T a
    rw [hs]
    exact hC a

/-- The converse: the original framed-face statement gives such a `ψ`. -/
theorem exists_filledBoundary_of_framedFaceStatement (T : Parameters → CompactHandle 1)
    (h : FramedFaceStatement (actualCoface s) T) :
    ∃ ψ : actualBoundary s ≃ₜ BoundarySphere 1, (∀ a, ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      ∀ a, (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) = T a := by
  obtain ⟨H, hH, hface⟩ := h
  refine ⟨(boundaryLink s).symm.trans ((boundaryPair s).trans H), fun a => ?_, fun a => ?_⟩
  · have hs : (boundaryLink s).symm ⟨_, filledToSingle_outerIn_mem s a⟩ =
        ⟨CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a, outerIn_mem s a⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change H (boundaryPair s ((boundaryLink s).symm ⟨_, filledToSingle_outerIn_mem s a⟩)) = parentOuter a
    rw [hs]
    have he : boundaryPair s ⟨CassonDesignRealization.ArbitraryFinite.outerIn (sgn s) a, outerIn_mem s a⟩ =
        parentOuter a := Subtype.ext (CassonDesignRealization.ArbitraryFinite.finitePair_outer (sgn s) a)
    rw [he, hH]
  · obtain ⟨ha, hT⟩ := hface a
    have hs : (boundaryLink s).symm ⟨_, filledToSingle_coface_mem s a⟩ =
        ⟨childPoint (sgn s) 0 (cofaceParam 0 a), (coface_boundary_checkpoint s a).1⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    change (H (boundaryPair s ((boundaryLink s).symm ⟨_, filledToSingle_coface_mem s a⟩)) : CompactHandle 1) = T a
    rw [hs]
    exact hT

/-- **CP1, marked-pair form, whole closed child handle.** Extends `finitePair_childPoint_mem_boundary_iff`
(unglued base only) to every child point, seam and corner included. -/
theorem childPoint_mem_boundary_iff (x : CompactHandle 0) :
    finitePair (sgn s) (childPoint (sgn s) 0 x) ∈ boundarySet 1 ↔ ‖(x.2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  rw [finitePair_mem_boundary_iff]
  change adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (sgn s)))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
      (FiniteSingleCancellation.childrenCoordinates (FiniteSingleCancellation.tubeRadius_pos (sgn s))
        ⟨0, CassonDesignRealization.ArbitraryTree.capCoordinates 0 x⟩) ∈ actualBoundary s ↔ _
  rw [cell_mem_filledBoundary_iff]
  have h2 : ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign (capCoordinates 0 x)).2 : ℂ) =
      (x.2 : ℂ) :=
    congrArg (fun y : CompactHandle 0 => ((y.2 : closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius) : ℂ))
      ((CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).apply_symm_apply
        (CassonMarkedFamily.Arbitrary.baseRescale 0 x))
  have hw : ((FiniteSingleCancellation.childrenCoordinates (FiniteSingleCancellation.tubeRadius_pos (sgn s))
      ⟨0, capCoordinates 0 x⟩).2 : ℂ) =
        (FiniteSingleCancellation.tubeRadius (sgn s) / GlobalSelfPlumbing.normalRadius) • (x.2 : ℂ) := by
    change (FiniteSingleCancellation.tubeRadius (sgn s) / GlobalSelfPlumbing.normalRadius) •
      ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign (capCoordinates 0 x)).2 : ℂ) = _
    rw [h2]
  have hr := FiniteSingleCancellation.tubeRadius_pos (sgn s)
  have hn : (0 : ℝ) < GlobalSelfPlumbing.normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
  rw [hw, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le)]
  constructor
  · intro h
    have h' : FiniteSingleCancellation.tubeRadius (sgn s) / GlobalSelfPlumbing.normalRadius * ‖(x.2 : ℂ)‖ =
        FiniteSingleCancellation.tubeRadius (sgn s) / GlobalSelfPlumbing.normalRadius *
          GlobalSelfPlumbing.normalRadius := by
      rw [h, div_mul_cancel₀ _ hn.ne']
    exact mul_left_cancel₀ (div_pos hr hn).ne' h'
  · intro h
    rw [h, div_mul_cancel₀ _ hn.ne']

end Link

/-! ### CP2: every folded cut-ball point -/

section Parent

variable (negative : Bool) {r : ℝ} (hr : 0 < r) (hle : r ≤ ExplicitPeriodicTube.radius negative)

/-- The parent-lower inclusion of a folded cut-ball point. -/
def lowerPoint (x : closedBall (0 : StandardKirbyReference.E4) 1) :
    SingleKinkCancellation.RestrictedFilled negative hle :=
  adjunctionLower (i := ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle)
    (CutParentBall.ballFold negative x)

theorem continuous_lowerPoint : Continuous (lowerPoint negative hle) :=
  (continuous_adjunctionLower _ _).comp (CutParentBall.ballFold negative).continuous

/-- Both complete feet. -/
def feet : Set (closedBall (0 : StandardKirbyReference.E4) 1) :=
  range (CutParentBall.ballCocore negative false) ∪ range (CutParentBall.ballCocore negative true)

theorem isClosed_feet : IsClosed (feet negative) :=
  (CutParentBall.isClosedEmbedding_ballCocore negative false).isClosed_range.union
    (CutParentBall.isClosedEmbedding_ballCocore negative true).isClosed_range

/-- The closed attaching sub-tube of radius `r` of the whole explicit tube. -/
def subTube (r : ℝ) : Set StandardKirbyReference.E4 :=
  {y | ∃ (t : I) (w : CutGeneratorLift.NormalDisk negative), ‖(w : ℂ)‖ ≤ r ∧
    y = ActualCutGeneratorBallTube.explicitTubePoint negative t w}

theorem isClosed_subTube (r : ℝ) : IsClosed (subTube negative r) := by
  have hK : IsCompact {p : I × CutGeneratorLift.NormalDisk negative | ‖(p.2 : ℂ)‖ ≤ r} :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact
  have heq : subTube negative r = (fun p : I × CutGeneratorLift.NormalDisk negative =>
      ActualCutGeneratorBallTube.explicitTubePoint negative p.1 p.2) '' {p | ‖(p.2 : ℂ)‖ ≤ r} := by
    ext y
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      exact ⟨(t, w), hw, rfl⟩
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨t, w, hw, rfl⟩
  rw [heq]
  exact (hK.image (ActualCutGeneratorBallTube.isClosedEmbedding_explicitTubePoint negative).continuous).isClosed

/-- Every circle phase is an original tube phase `3/4 + t`. -/
theorem exists_phase (θ : loopCircle) : ∃ t : I, ((((3/4 + (t : ℝ)) : ℝ) : loopCircle)) = θ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨⟨Int.fract (u - 3/4), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  apply QuotientAddGroup.eq.2
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨⌊u - 3/4⌋, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  change (⌊u - 3/4⌋ : ℝ) = -(3/4 + Int.fract (u - 3/4)) + u
  rw [Int.fract]
  ring

/-- A folded cut-ball point on the attaching tube lies on the explicit closed sub-tube. -/
theorem mem_subTube_of_ballFold_mem (x : closedBall (0 : StandardKirbyReference.E4) 1)
    (hx : CutParentBall.ballFold negative x ∈ range (SingleKinkCancellation.restrictedTube negative hle)) :
    (x : StandardKirbyReference.E4) ∈ subTube negative r := by
  obtain ⟨⟨θ, w'⟩, hθ⟩ := hx
  obtain ⟨t, ht⟩ := exists_phase θ
  let w : CutGeneratorLift.NormalDisk negative := Set.inclusion (closedBall_subset_closedBall hle) w'
  have hw : ‖(w : ℂ)‖ ≤ r := mem_closedBall_zero_iff.1 w'.2
  have hfold : CutParentBall.ballFold negative x =
      CutParentBall.ballFold negative (CutParentBall.ballTube negative (t, w)) := by
    rw [CutParentBall.ballFold_ballTube, ht, ← hθ]
    rfl
  rcases (CutParentBall.ballFold_eq_iff negative x _).1 hfold with he | ⟨p, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩
  · exact ⟨t, w, hw, by rw [he]; exact ActualCutGeneratorBallTube.ballTube_explicit negative t w⟩
  · have ht1 : t = 1 := by
      have h := (CutParentBall.ballTube_mem_ballCocore_iff negative true t w).1 ⟨p, hy1.symm⟩
      simpa using h
    subst ht1
    have hp : p = ActualParentKirbyBridge.tubeCutDisk negative w :=
      (CutParentBall.isClosedEmbedding_ballCocore negative true).injective
        (hy1.symm.trans (CutParentBall.ballTube_one negative w))
    refine ⟨0, w, hw, ?_⟩
    rw [hx1, hp, ← CutParentBall.ballTube_zero]
    exact ActualCutGeneratorBallTube.ballTube_explicit negative 0 w
  · have ht0 : t = 0 := by
      have h := (CutParentBall.ballTube_mem_ballCocore_iff negative false t w).1 ⟨p, hy1.symm⟩
      simpa using h
    subst ht0
    have hp : p = ActualParentKirbyBridge.tubeCutDisk negative w :=
      (CutParentBall.isClosedEmbedding_ballCocore negative false).injective
        (hy1.symm.trans (CutParentBall.ballTube_zero negative w))
    refine ⟨1, w, hw, ?_⟩
    rw [hx1, hp, ← CutParentBall.ballTube_one]
    exact ActualCutGeneratorBallTube.ballTube_explicit negative 1 w

theorem ballFold_not_mem_tube {x : closedBall (0 : StandardKirbyReference.E4) 1}
    (hx : (x : StandardKirbyReference.E4) ∉ subTube negative r) :
    CutParentBall.ballFold negative x ∉ range (SingleKinkCancellation.restrictedTube negative hle) :=
  fun h => hx (mem_subTube_of_ballFold_mem negative hle x h)

/-- A sub-tube point is the attached child point over the same phase and normal parameter. -/
theorem lowerPoint_ballTube (t : I) (w : CutGeneratorLift.NormalDisk negative) (hw : ‖(w : ℂ)‖ ≤ r) :
    lowerPoint negative hle (CutParentBall.ballTube negative (t, w)) =
      adjunctionCell (ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle)
        (ReferenceCancellation.attachingInclusion r
          ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), ⟨(w : ℂ), mem_closedBall_zero_iff.2 hw⟩)) := by
  rw [adjunction_coherence]
  unfold lowerPoint
  rw [CutParentBall.ballFold_ballTube]
  rfl

theorem lowerPoint_ballTube_mem_iff (t : I) (w : CutGeneratorLift.NormalDisk negative) (hw : ‖(w : ℂ)‖ ≤ r) :
    lowerPoint negative hle (CutParentBall.ballTube negative (t, w)) ∈ filledBoundary negative hr hle ↔
      ‖(w : ℂ)‖ = r := by
  rw [lowerPoint_ballTube negative hle t w hw]
  exact cell_mem_filledBoundary_iff negative hr hle _ _

/-! #### The general chart criterion -/

/-- **Charts decide the fixed boundary.** For an open embedding `φ` into the filled space and any embedding `c` into
`ℂ × ℂ` of the same domain, `φ x` is off the fixed boundary iff `c x` is an interior point of the range of `c`. -/
theorem not_mem_filledBoundary_iff_of_chart {X : Type*} [TopologicalSpace X]
    {φ : X → SingleKinkCancellation.RestrictedFilled negative hle} (hφ : IsOpenEmbedding φ)
    {c : X → ℂ × ℂ} (hc : IsEmbedding c) (x : X) :
    φ x ∉ filledBoundary negative hr hle ↔ c x ∈ interior (range c) := by
  let can := SingleKinkCancellation.cancellation negative hr hle
  let F : X → ℂ × ℂ := bidiskCoords ∘ can ∘ φ
  have hF : IsEmbedding F := (isEmbedding_bidiskCoords 2 r).comp (can.isEmbedding.comp hφ.isEmbedding)
  have hrangeF : range F = bidiskCoords '' (can '' range φ) := by
    change range (bidiskCoords ∘ (can ∘ φ)) = _
    rw [range_comp, range_comp]
  have hopen : IsOpen (can '' range φ) := can.isOpenMap _ hφ.isOpen_range
  have hiff : F x ∈ interior (range F) ↔ φ x ∉ filledBoundary negative hr hle := by
    rw [hrangeF]
    exact mem_interior_image_bidiskCoords_iff (by norm_num) hr hopen ⟨φ x, ⟨x, rfl⟩, rfl⟩
  rw [← hiff]
  exact ⟨fun h => ActualSignedRamifiedDesignBridge.mem_interior_range_transfer hF hc h,
    fun h => ActualSignedRamifiedDesignBridge.mem_interior_range_transfer hc hF h⟩

/-! #### The cut-ball chart, off both feet and off the closed sub-tube -/

def offSet (r : ℝ) : Set (closedBall (0 : StandardKirbyReference.E4) 1) :=
  {x | x ∉ feet negative ∧ (x : StandardKirbyReference.E4) ∉ subTube negative r}

theorem isOpen_offSet (r : ℝ) : IsOpen (offSet negative r) :=
  (isClosed_feet negative).isOpen_compl.inter
    ((isClosed_subTube negative r).isOpen_compl.preimage continuous_subtype_val)

theorem ballFold_saturated {V : Set (closedBall (0 : StandardKirbyReference.E4) 1)} (hV : Disjoint V (feet negative)) :
    CutParentBall.ballFold negative ⁻¹' (CutParentBall.ballFold negative '' V) = V := by
  ext y
  constructor
  · rintro ⟨v, hv, he⟩
    rcases (CutParentBall.ballFold_eq_iff negative v y).1 he with rfl | ⟨p, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact hv
    · exact absurd (Or.inl ⟨p, h1.symm⟩ : v ∈ feet negative) (Set.disjoint_left.1 hV hv)
    · exact absurd (Or.inr ⟨p, h1.symm⟩ : v ∈ feet negative) (Set.disjoint_left.1 hV hv)
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem isOpen_ballFold_image {V : Set (closedBall (0 : StandardKirbyReference.E4) 1)} (hVo : IsOpen V)
    (hV : Disjoint V (feet negative)) : IsOpen (CutParentBall.ballFold negative '' V) := by
  rw [← (CutParentBall.isQuotientMap_ballFold negative).isOpen_preimage, ballFold_saturated negative hV]
  exact hVo

/-- The cut-ball chart. -/
def ballChart : offSet negative r → SingleKinkCancellation.RestrictedFilled negative hle :=
  fun x => lowerPoint negative hle x.1

theorem isOpenEmbedding_ballChart : IsOpenEmbedding (ballChart negative hle) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_lowerPoint negative hle).comp continuous_subtype_val
  · intro x y h
    have h1 := adjunctionLower_eq_of_not_mem _ _ (ballFold_not_mem_tube negative hle x.2.2) h
    rcases (CutParentBall.ballFold_eq_iff negative x.1 y.1).1 h1 with he | ⟨p, ⟨h2, -⟩ | ⟨h2, -⟩⟩
    · exact Subtype.ext he
    · exact absurd (Or.inl ⟨p, h2.symm⟩) x.2.1
    · exact absurd (Or.inr ⟨p, h2.symm⟩) x.2.1
  · intro U hU
    have hU' : IsOpen (Subtype.val '' U : Set (closedBall (0 : StandardKirbyReference.E4) 1)) :=
      (isOpen_offSet negative r).isOpenMap_subtype_val U hU
    have himg : ballChart negative hle '' U = adjunctionLower (i := ReferenceCancellation.attachingInclusion r)
        (SingleKinkCancellation.restrictedTube negative hle) ''
          (CutParentBall.ballFold negative '' (Subtype.val '' U)) := by
      rw [image_image, image_image]
      rfl
    rw [himg]
    refine isOpen_adjunctionLower_image _ _ (isOpen_ballFold_image negative hU' ?_) ?_
    · rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ hf
      exact u.2.1 hf
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩ hf
      exact ballFold_not_mem_tube negative hle u.2.2 hf

def ballCoords (x : offSet negative r) : ℂ × ℂ := StandardKirbyReference.realCoordinates.symm (x.1 : _)

theorem isEmbedding_ballCoords : IsEmbedding (ballCoords negative (r := r)) :=
  StandardKirbyReference.realCoordinates.symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

theorem ballCoords_mem_interior_iff (x : offSet negative r) :
    ballCoords negative x ∈ interior (range (ballCoords negative (r := r))) ↔
      ‖((x.1 : closedBall (0 : StandardKirbyReference.E4) 1) : StandardKirbyReference.E4)‖ < 1 := by
  let W : Set StandardKirbyReference.E4 :=
    (Subtype.val '' feet negative)ᶜ ∩ (subTube negative r)ᶜ
  have hW : IsOpen W := by
    refine IsOpen.inter ?_ (isClosed_subTube negative r).isOpen_compl
    exact (isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_feet negative)).isOpen_compl
  have hrange : range (ballCoords negative (r := r)) =
      StandardKirbyReference.realCoordinates.symm '' (closedBall (0 : StandardKirbyReference.E4) 1 ∩ W) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(y.1 : StandardKirbyReference.E4), ⟨y.1.2, ?_, y.2.2⟩, rfl⟩
      rintro ⟨v, hv, he⟩
      exact y.2.1 (by rw [← Subtype.ext he]; exact hv)
    · rintro ⟨e, ⟨he1, he2, he3⟩, rfl⟩
      exact ⟨⟨⟨e, he1⟩, fun hf => he2 ⟨⟨e, he1⟩, hf, rfl⟩, he3⟩, rfl⟩
  rw [hrange, ← StandardKirbyReference.realCoordinates.symm.image_interior]
  change StandardKirbyReference.realCoordinates.symm
      ((x.1 : closedBall (0 : StandardKirbyReference.E4) 1) : StandardKirbyReference.E4) ∈
    StandardKirbyReference.realCoordinates.symm '' interior (closedBall (0 : StandardKirbyReference.E4) 1 ∩ W) ↔ _
  rw [StandardKirbyReference.realCoordinates.symm.injective.mem_set_image, interior_inter, hW.interior_eq,
    interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  constructor
  · rintro ⟨h, -⟩
    exact mem_ball_zero_iff.1 h
  · intro h
    refine ⟨mem_ball_zero_iff.2 h, ?_, x.2.2⟩
    rintro ⟨v, hv, he⟩
    exact x.2.1 (by rw [← Subtype.ext he]; exact hv)

/-- **Off the feet and the closed sub-tube**, a folded point is on the fixed boundary iff it is on the sphere. -/
theorem lowerPoint_mem_iff_of_off (x : closedBall (0 : StandardKirbyReference.E4) 1) (hx : x ∈ offSet negative r) :
    lowerPoint negative hle x ∈ filledBoundary negative hr hle ↔ ‖(x : StandardKirbyReference.E4)‖ = 1 := by
  have h := not_mem_filledBoundary_iff_of_chart negative hr hle (isOpenEmbedding_ballChart negative hle)
    (isEmbedding_ballCoords negative) ⟨x, hx⟩
  rw [ballCoords_mem_interior_iff] at h
  have hx1 : ‖(x : StandardKirbyReference.E4)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  constructor
  · intro hb
    by_contra hne
    exact (h.2 (lt_of_le_of_ne hx1 hne)) hb
  · intro he
    by_contra hb
    have hlt : ‖(x : StandardKirbyReference.E4)‖ < 1 := h.1 hb
    rw [he] at hlt
    exact lt_irrefl _ hlt

/-! #### The uncut outside chart, at the folded feet -/

theorem continuous_restrictedTube : Continuous (SingleKinkCancellation.restrictedTube negative hle) :=
  continuous_subtype_val.comp ((ExplicitPeriodicTube.tube negative).continuous.comp
    (continuous_fst.prodMk ((continuous_inclusion (closedBall_subset_closedBall hle)).comp continuous_snd)))

theorem isClosed_range_restrictedTube : IsClosed (range (SingleKinkCancellation.restrictedTube negative hle)) :=
  (isCompact_range (continuous_restrictedTube negative hle)).isClosed

/-- Outside points strictly away from both ports and off the attaching tube. -/
def outsideSet : Set GlobalSelfPlumbing.Outside :=
  {u | GlobalSelfPlumbing.portRadius < dist (u.1 : ℂ) 1 ∧ GlobalSelfPlumbing.portRadius < dist (u.1 : ℂ) (-1) ∧
    GlobalSelfPlumbing.outsideInclusion negative u ∉ range (SingleKinkCancellation.restrictedTube negative hle)}

theorem isOpen_outsideSet : IsOpen (outsideSet negative hle) := by
  have hq : Continuous (fun u : GlobalSelfPlumbing.Outside => ((u.1 : ℂ))) :=
    continuous_subtype_val.comp continuous_fst
  refine (isOpen_lt continuous_const (continuous_dist.comp (hq.prodMk continuous_const))).inter
    ((isOpen_lt continuous_const (continuous_dist.comp (hq.prodMk continuous_const))).inter ?_)
  exact (isClosed_range_restrictedTube negative hle).isOpen_compl.preimage
    (GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion negative).continuous

theorem outsideSet_not_port {u : GlobalSelfPlumbing.Outside} (hu : u ∈ outsideSet negative hle) :
    u ∉ range GlobalSelfPlumbing.outsidePorts := by
  rintro ⟨⟨b, z⟩, hz⟩
  have hq : ((u.1 : ℂ)) = GlobalSelfPlumbing.center b + (z.1 : ℂ) := by
    rw [← hz]
    rfl
  have hd : dist (u.1 : ℂ) (GlobalSelfPlumbing.center b) = GlobalSelfPlumbing.portRadius := by
    rw [hq, dist_eq_norm, add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.1 z.1.2
  cases b
  · have h1 : dist (u.1 : ℂ) 1 = GlobalSelfPlumbing.portRadius := by
      simpa [GlobalSelfPlumbing.center] using hd
    have h2 := hu.1
    rw [h1] at h2
    exact lt_irrefl _ h2
  · have h1 : dist (u.1 : ℂ) (-1) = GlobalSelfPlumbing.portRadius := by
      simpa [GlobalSelfPlumbing.center] using hd
    have h2 := hu.2.1
    rw [h1] at h2
    exact lt_irrefl _ h2

/-- The uncut outside chart. -/
def outsideChart : outsideSet negative hle → SingleKinkCancellation.RestrictedFilled negative hle :=
  fun u => adjunctionLower (i := ReferenceCancellation.attachingInclusion r)
    (SingleKinkCancellation.restrictedTube negative hle) (GlobalSelfPlumbing.outsideInclusion negative u.1)

theorem isOpenEmbedding_outsideChart : IsOpenEmbedding (outsideChart negative hle) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_adjunctionLower _ _).comp
      ((GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion negative).continuous.comp continuous_subtype_val)
  · intro u v h
    exact Subtype.ext ((GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion negative).injective
      (adjunctionLower_eq_of_not_mem _ _ u.2.2.2 h))
  · intro U hU
    have hU' : IsOpen (Subtype.val '' U : Set GlobalSelfPlumbing.Outside) :=
      (isOpen_outsideSet negative hle).isOpenMap_subtype_val U hU
    have hports : Disjoint (Subtype.val '' U) (range GlobalSelfPlumbing.outsidePorts) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩
      exact outsideSet_not_port negative hle u.2
    have hO : IsOpen (GlobalSelfPlumbing.outsideInclusion negative '' (Subtype.val '' U)) :=
      isOpen_adjunctionLower_image (GlobalSelfPlumbing.localPorts negative) GlobalSelfPlumbing.outsidePorts hU' hports
    have himg : outsideChart negative hle '' U = adjunctionLower (i := ReferenceCancellation.attachingInclusion r)
        (SingleKinkCancellation.restrictedTube negative hle) ''
          (GlobalSelfPlumbing.outsideInclusion negative '' (Subtype.val '' U)) := by
      rw [image_image, image_image]
      rfl
    rw [himg]
    refine isOpen_adjunctionLower_image _ _ hO ?_
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩ hf
    exact u.2.2.2 hf

def outsideCoords (u : outsideSet negative hle) : ℂ × ℂ := ((u.1.1 : ℂ), (u.1.2 : ℂ))

theorem isEmbedding_outsideCoords : IsEmbedding (outsideCoords negative hle) :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

theorem outsideCoords_mem_interior_iff (u : outsideSet negative hle) :
    outsideCoords negative hle u ∈ interior (range (outsideCoords negative hle)) ↔
      ‖(u.1.1 : ℂ)‖ < 3 ∧ ‖(u.1.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius := by
  constructor
  · intro h
    have hsub : range (outsideCoords negative hle) ⊆
        closedBall (0 : ℂ) 3 ×ˢ closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius := by
      rintro _ ⟨v, rfl⟩
      exact ⟨v.1.1.2.1, v.1.2.2⟩
    have h2 := interior_mono hsub h
    rw [interior_prod_eq, interior_closedBall _ (by norm_num),
      interior_closedBall _ (by norm_num [GlobalSelfPlumbing.normalRadius])] at h2
    exact ⟨mem_ball_zero_iff.1 h2.1, mem_ball_zero_iff.1 h2.2⟩
  · rintro ⟨h1, h2⟩
    have hemb : IsEmbedding (fun v : GlobalSelfPlumbing.Outside => ((v.1 : ℂ), (v.2 : ℂ))) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    obtain ⟨W, hW, hWV⟩ := hemb.isInducing.isOpen_iff.1 (isOpen_outsideSet negative hle)
    let Bs : Set ℂ := ball (0 : ℂ) 3 ∩ ({q | GlobalSelfPlumbing.portRadius < dist q 1} ∩
      {q | GlobalSelfPlumbing.portRadius < dist q (-1)})
    have hBs : IsOpen Bs := isOpen_ball.inter
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
    rw [mem_interior]
    refine ⟨W ∩ Bs ×ˢ ball (0 : ℂ) GlobalSelfPlumbing.normalRadius, ?_, hW.inter (hBs.prod isOpen_ball), ?_⟩
    · rintro z ⟨hzW, ⟨hz1, hz3, hz4⟩, hz2⟩
      have hbase : z.1 ∈ GlobalSelfPlumbing.outsideBase := by
        refine ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz1).le, ?_⟩
        rintro (h | h)
        · exact (lt_asymm (mem_ball.1 h)) hz3
        · exact (lt_asymm (mem_ball.1 h)) hz4
      let v : GlobalSelfPlumbing.Outside := (⟨z.1, hbase⟩, ⟨z.2, ball_subset_closedBall hz2⟩)
      have hv : v ∈ outsideSet negative hle := by
        rw [← hWV]
        exact hzW
      exact ⟨⟨v, hv⟩, rfl⟩
    · refine ⟨?_, ⟨mem_ball_zero_iff.2 h1, u.2.1, u.2.2.1⟩, mem_ball_zero_iff.2 h2⟩
      show u.1 ∈ (fun v : GlobalSelfPlumbing.Outside => ((v.1 : ℂ), (v.2 : ℂ))) ⁻¹' W
      rw [hWV]
      exact u.2

/-- The tube crosses the co-core on its normal boundary. -/
theorem tubeCutDisk_mem_boundarySet (w : CutGeneratorLift.NormalDisk negative) :
    ActualParentKirbyBridge.tubeCutDisk negative w ∈ CocoreBall.boundarySet := by
  right
  right
  change ‖((ActualParentKirbyBridge.middleCocore negative _).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius
  rw [ActualParentKirbyBridge.middleCocore_normal, norm_smul,
    Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius]), Circle.norm_coe, mul_one]

theorem eq_tubeCutDisk_of_ballTube_eq {t : I} {w : CutGeneratorLift.NormalDisk negative} {b : Bool}
    {p : ActualParentKirbyBridge.Cocore}
    (h : CutParentBall.ballTube negative (t, w) = CutParentBall.ballCocore negative b p) :
    p = ActualParentKirbyBridge.tubeCutDisk negative w := by
  have ht := (CutParentBall.ballTube_mem_ballCocore_iff negative b t w).1 ⟨p, h.symm⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht
    subst ht
    exact (CutParentBall.isClosedEmbedding_ballCocore negative false).injective
      (h.symm.trans (CutParentBall.ballTube_zero negative w))
  · simp only [↓reduceIte] at ht
    subst ht
    exact (CutParentBall.isClosedEmbedding_ballCocore negative true).injective
      (h.symm.trans (CutParentBall.ballTube_one negative w))

theorem cocoreOutside_mem_outsideSet (b : Bool) (p : ActualParentKirbyBridge.Cocore)
    (hx : ((CutParentBall.ballCocore negative b p : closedBall (0 : StandardKirbyReference.E4) 1) :
      StandardKirbyReference.E4) ∉ subTube negative r) :
    ActualParentKirbyBridge.cocoreOutside p ∈ outsideSet negative hle := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ActualParentKirbyBridge.one_le_dist_center (p.1 : ℝ) false
    simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte] at h
    change GlobalSelfPlumbing.portRadius < dist (ActualParentKirbyBridge.imaginaryPoint p.1) 1
    norm_num [GlobalSelfPlumbing.portRadius]
    linarith
  · have h := ActualParentKirbyBridge.one_le_dist_center (p.1 : ℝ) true
    simp only [GlobalSelfPlumbing.center, ↓reduceIte] at h
    change GlobalSelfPlumbing.portRadius < dist (ActualParentKirbyBridge.imaginaryPoint p.1) (-1)
    norm_num [GlobalSelfPlumbing.portRadius]
    linarith
  · have h1 : GlobalSelfPlumbing.outsideInclusion negative (ActualParentKirbyBridge.cocoreOutside p) =
        CutParentBall.ballFold negative (CutParentBall.ballCocore negative b p) :=
      (CutParentBall.ballFold_ballCocore negative b p).symm
    rw [h1]
    exact ballFold_not_mem_tube negative hle hx

/-- **At a folded foot point off the closed sub-tube**, the point is on the fixed boundary iff its co-core
parameter is on the co-core's boundary. -/
theorem lowerPoint_ballCocore_mem_iff (b : Bool) (p : ActualParentKirbyBridge.Cocore)
    (hx : ((CutParentBall.ballCocore negative b p : closedBall (0 : StandardKirbyReference.E4) 1) :
      StandardKirbyReference.E4) ∉ subTube negative r) :
    lowerPoint negative hle (CutParentBall.ballCocore negative b p) ∈ filledBoundary negative hr hle ↔
      p ∈ CocoreBall.boundarySet := by
  have he : lowerPoint negative hle (CutParentBall.ballCocore negative b p) =
      outsideChart negative hle ⟨_, cocoreOutside_mem_outsideSet negative hle b p hx⟩ := by
    unfold lowerPoint outsideChart
    rw [CutParentBall.ballFold_ballCocore]
    rfl
  rw [he]
  have h := not_mem_filledBoundary_iff_of_chart negative hr hle (isOpenEmbedding_outsideChart negative hle)
    (isEmbedding_outsideCoords negative hle) ⟨_, cocoreOutside_mem_outsideSet negative hle b p hx⟩
  rw [outsideCoords_mem_interior_iff] at h
  have hy := p.1.2
  have hv := mem_closedBall_zero_iff.1 p.2.2
  have hiff : (‖(ActualParentKirbyBridge.imaginaryPoint p.1 : ℂ)‖ < 3 ∧
      ‖(p.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius) ↔ p ∉ CocoreBall.boundarySet := by
    rw [ActualParentKirbyBridge.norm_imaginaryPoint]
    simp only [CocoreBall.boundarySet, CocoreBall.boundaryPredicate, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, h2.ne⟩
      · intro h3
        rw [h3] at h1
        norm_num at h1
      · intro h3
        rw [h3] at h1
        norm_num at h1
    · rintro ⟨h1, h2, h3⟩
      exact ⟨abs_lt.2 ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩, lt_of_le_of_ne hv h3⟩
  change outsideChart negative hle ⟨_, _⟩ ∉ filledBoundary negative hr hle ↔
    ‖(ActualParentKirbyBridge.imaginaryPoint p.1 : ℂ)‖ < 3 ∧ ‖(p.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius at h
  rw [hiff] at h
  exact not_iff_not.mp h

/-! #### CP2 -/

/-- **CP2.** For EVERY cut-ball point, the folded parent point is on the fixed actual filled boundary iff it is on
the sphere, every foot through it has its co-core parameter on the co-core boundary, and it is off the OPEN
attaching sub-tube of radius `r` (all phases `t`, both endpoints included). -/
theorem lower_mem_filledBoundary_iff (x : closedBall (0 : StandardKirbyReference.E4) 1) :
    lowerPoint negative hle x ∈ filledBoundary negative hr hle ↔
      ‖(x : StandardKirbyReference.E4)‖ = 1 ∧
      (∀ b p, (x : StandardKirbyReference.E4) =
          (CutParentBall.ballCocore negative b p : StandardKirbyReference.E4) → p ∈ CocoreBall.boundarySet) ∧
      (∀ (t : I) (w : CutGeneratorLift.NormalDisk negative), ‖(w : ℂ)‖ < r →
        (x : StandardKirbyReference.E4) ≠ ActualCutGeneratorBallTube.explicitTubePoint negative t w) := by
  by_cases hT : (x : StandardKirbyReference.E4) ∈ subTube negative r
  · obtain ⟨t₀, w₀, hw₀, hx₀⟩ := hT
    have hxe : x = CutParentBall.ballTube negative (t₀, w₀) :=
      Subtype.ext (hx₀.trans (ActualCutGeneratorBallTube.ballTube_explicit negative t₀ w₀).symm)
    subst hxe
    rw [lowerPoint_ballTube_mem_iff negative hr hle t₀ w₀ hw₀]
    have hinj := (ActualCutGeneratorBallTube.isClosedEmbedding_explicitTubePoint negative).injective
    constructor
    · intro hr0
      refine ⟨?_, ?_, ?_⟩
      · rw [ActualCutGeneratorBallTube.ballTube_explicit]
        exact ActualCutGeneratorBallTube.norm_explicitTubePoint negative t₀ w₀
      · intro b p hp
        rw [eq_tubeCutDisk_of_ballTube_eq negative (Subtype.ext hp)]
        exact tubeCutDisk_mem_boundarySet negative w₀
      · intro t w hw he
        rw [ActualCutGeneratorBallTube.ballTube_explicit] at he
        have hw' : w₀ = w := congrArg Prod.snd (@hinj (t₀, w₀) (t, w) he)
        rw [← hw', hr0] at hw
        exact lt_irrefl _ hw
    · rintro ⟨-, -, htube⟩
      by_contra hne
      exact htube t₀ w₀ (lt_of_le_of_ne hw₀ hne) (ActualCutGeneratorBallTube.ballTube_explicit negative t₀ w₀)
  · by_cases hF : x ∈ feet negative
    · obtain ⟨b, p, rfl⟩ : ∃ b p, x = CutParentBall.ballCocore negative b p := by
        rcases hF with ⟨p, hp⟩ | ⟨p, hp⟩
        · exact ⟨false, p, hp.symm⟩
        · exact ⟨true, p, hp.symm⟩
      rw [lowerPoint_ballCocore_mem_iff negative hr hle b p hT]
      constructor
      · intro hp
        refine ⟨ActualCofaceCutBall.norm_ballCocore negative b p, ?_, ?_⟩
        · intro b' p' he
          have he' : CutParentBall.ballCocore negative b p = CutParentBall.ballCocore negative b' p' :=
            Subtype.ext he
          have hb : b' = b := by
            by_contra hne
            cases b <;> cases b'
            · exact hne rfl
            · exact Set.disjoint_left.1 (CutParentBall.disjoint_ballCocore negative) ⟨p, rfl⟩ ⟨p', he'.symm⟩
            · exact Set.disjoint_left.1 (CutParentBall.disjoint_ballCocore negative) ⟨p', rfl⟩ ⟨p, he'⟩
            · exact hne rfl
          subst hb
          rw [← (CutParentBall.isClosedEmbedding_ballCocore negative b').injective he']
          exact hp
        · intro t w hw he
          exact hT ⟨t, w, hw.le, he⟩
      · rintro ⟨-, hfeet, -⟩
        exact hfeet b p rfl
    · have hoff : x ∈ offSet negative r := ⟨hF, hT⟩
      rw [lowerPoint_mem_iff_of_off negative hr hle x hoff]
      constructor
      · intro h1
        refine ⟨h1, ?_, ?_⟩
        · intro b p he
          exfalso
          apply hF
          cases b
          · exact Or.inl ⟨p, (Subtype.ext he).symm⟩
          · exact Or.inr ⟨p, (Subtype.ext he).symm⟩
        · intro t w hw he
          exact hT ⟨t, w, hw.le, he⟩
      · exact fun h => h.1

/-- **The whole fixed boundary, explicitly.** Every point of the fixed filled boundary is a folded cut-ball point
satisfying the CP2 law or a child coface point; and conversely. -/
theorem filledBoundary_eq_union :
    filledBoundary negative hr hle =
      lowerPoint negative hle '' {x | ‖(x : StandardKirbyReference.E4)‖ = 1 ∧
        (∀ b p, (x : StandardKirbyReference.E4) =
          (CutParentBall.ballCocore negative b p : StandardKirbyReference.E4) → p ∈ CocoreBall.boundarySet) ∧
        (∀ (t : I) (w : CutGeneratorLift.NormalDisk negative), ‖(w : ℂ)‖ < r →
          (x : StandardKirbyReference.E4) ≠ ActualCutGeneratorBallTube.explicitTubePoint negative t w)} ∪
      adjunctionCell (ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube negative hle) ''
        {c | ‖(c.2 : ℂ)‖ = r} := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    rcases a with c | q
    · right
      exact ⟨c, (cell_mem_filledBoundary_iff negative hr hle c.1 c.2).1 hy, rfl⟩
    · left
      obtain ⟨x, rfl⟩ := (CutParentBall.isQuotientMap_ballFold negative).surjective q
      exact ⟨x, (lower_mem_filledBoundary_iff negative hr hle x).1 hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact (lower_mem_filledBoundary_iff negative hr hle x).2 hx
    · exact (cell_mem_filledBoundary_iff negative hr hle c.1 c.2).2 hc

end Parent

/-- **CP2 at the original radius `tubeRadius`.** -/
theorem lower_mem_actualBoundary_iff (s : Bool) (x : closedBall (0 : StandardKirbyReference.E4) 1) :
    lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s)) x ∈ actualBoundary s ↔
      ‖(x : StandardKirbyReference.E4)‖ = 1 ∧
      (∀ b p, (x : StandardKirbyReference.E4) =
          (CutParentBall.ballCocore s b p : StandardKirbyReference.E4) → p ∈ CocoreBall.boundarySet) ∧
      (∀ (t : I) (w : CutGeneratorLift.NormalDisk s), ‖(w : ℂ)‖ < FiniteSingleCancellation.tubeRadius (sgn s) →
        (x : StandardKirbyReference.E4) ≠ ActualCutGeneratorBallTube.explicitTubePoint s t w) :=
  lower_mem_filledBoundary_iff s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
    (FiniteSingleCancellation.tubeRadius_le (sgn s)) x

/-- **CP1 at the original radius.** -/
theorem cell_mem_actualBoundary_iff (s : Bool) (z : ReferenceCancellation.Disk)
    (w : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (sgn s))) :
    adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (sgn s)))
        (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s))) (z, w) ∈
      actualBoundary s ↔ ‖(w : ℂ)‖ = FiniteSingleCancellation.tubeRadius (sgn s) :=
  cell_mem_filledBoundary_iff s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
    (FiniteSingleCancellation.tubeRadius_le (sgn s)) z w

/-! ### Non-vacuity at the original radius: both truth values occur in CP1 and CP2 -/

section Inhabitants

variable (s : Bool)

def diskCenter : ReferenceCancellation.Disk := ⟨0, mem_closedBall_self (by norm_num)⟩

def normalCenter : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (sgn s)) :=
  ⟨0, mem_closedBall_self (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le⟩

def normalEdge : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (sgn s)) :=
  ⟨(FiniteSingleCancellation.tubeRadius (sgn s) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le]⟩

def ballCenter : closedBall (0 : StandardKirbyReference.E4) 1 := ⟨0, mem_closedBall_self (by norm_num)⟩

/-- The end centre `(3, 0)` of a foot. -/
def footEnd : ActualParentKirbyBridge.Cocore :=
  (⟨3, by norm_num, le_rfl⟩, ⟨0, mem_closedBall_self (by norm_num [GlobalSelfPlumbing.normalRadius])⟩)

theorem cell_corner_mem :
    adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (sgn s)))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
        (diskCenter, normalEdge s) ∈ actualBoundary s := by
  rw [cell_mem_actualBoundary_iff]
  change ‖((FiniteSingleCancellation.tubeRadius (sgn s) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (FiniteSingleCancellation.tubeRadius_pos (sgn s)).le]

theorem cell_center_not_mem :
    adjunctionCell (ReferenceCancellation.attachingInclusion (FiniteSingleCancellation.tubeRadius (sgn s)))
      (SingleKinkCancellation.restrictedTube s (FiniteSingleCancellation.tubeRadius_le (sgn s)))
        (diskCenter, normalCenter s) ∉ actualBoundary s := by
  rw [cell_mem_actualBoundary_iff]
  change ¬ ‖(0 : ℂ)‖ = _
  rw [norm_zero]
  exact (FiniteSingleCancellation.tubeRadius_pos (sgn s)).ne

/-- The cut-ball centre is not on the fixed boundary. -/
theorem lowerPoint_center_not_mem :
    lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s)) ballCenter ∉ actualBoundary s := by
  rw [lower_mem_actualBoundary_iff]
  rintro ⟨h, -, -⟩
  change ‖(0 : StandardKirbyReference.E4)‖ = 1 at h
  rw [norm_zero] at h
  exact zero_ne_one h

/-- The end centre `(3, 0)` of the first foot is on the fixed boundary. -/
theorem lowerPoint_foot_end_mem :
    lowerPoint s (FiniteSingleCancellation.tubeRadius_le (sgn s)) (CutParentBall.ballCocore s false footEnd) ∈
      actualBoundary s := by
  rw [lower_mem_actualBoundary_iff]
  refine ⟨ActualCofaceCutBall.norm_ballCocore s false _, ?_, ?_⟩
  · intro b p he
    have he' : CutParentBall.ballCocore s false footEnd = CutParentBall.ballCocore s b p := Subtype.ext he
    have hb : b = false := by
      cases b
      · rfl
      · exact (Set.disjoint_left.1 (CutParentBall.disjoint_ballCocore s) ⟨footEnd, rfl⟩ ⟨p, he'.symm⟩).elim
    subst hb
    rw [← (CutParentBall.isClosedEmbedding_ballCocore s false).injective he']
    exact Or.inr (Or.inl rfl)
  · intro t w _ he
    have he' : CutParentBall.ballTube s (t, w) = CutParentBall.ballCocore s false footEnd :=
      Subtype.ext ((ActualCutGeneratorBallTube.ballTube_explicit s t w).trans he.symm)
    have hp : footEnd = ActualParentKirbyBridge.tubeCutDisk s w := eq_tubeCutDisk_of_ballTube_eq s he'
    have h1 : ‖((ActualParentKirbyBridge.tubeCutDisk s w).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
      change ‖((ActualParentKirbyBridge.middleCocore s _).2 : ℂ)‖ = _
      rw [ActualParentKirbyBridge.middleCocore_normal, norm_smul,
        Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius]), Circle.norm_coe, mul_one]
    rw [← hp] at h1
    change ‖(0 : ℂ)‖ = _ at h1
    rw [norm_zero] at h1
    norm_num [GlobalSelfPlumbing.normalRadius] at h1

end Inhabitants

end Poincare4D.ActualFilledCutBallBoundary

#print axioms Poincare4D.ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.cell_mem_filledBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.finitePair_mem_boundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.framedFaceStatement_of_filledBoundary
#print axioms Poincare4D.ActualFilledCutBallBoundary.exists_filledBoundary_of_framedFaceStatement
#print axioms Poincare4D.ActualFilledCutBallBoundary.childPoint_mem_boundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.lowerPoint_mem_iff_of_off
#print axioms Poincare4D.ActualFilledCutBallBoundary.lowerPoint_ballTube_mem_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.lowerPoint_ballCocore_mem_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.lower_mem_filledBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.lower_mem_actualBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.cell_mem_actualBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.cell_corner_mem
#print axioms Poincare4D.ActualFilledCutBallBoundary.cell_center_not_mem
#print axioms Poincare4D.ActualFilledCutBallBoundary.lowerPoint_center_not_mem
#print axioms Poincare4D.ActualFilledCutBallBoundary.lowerPoint_foot_end_mem
#print axioms Poincare4D.ActualFilledCutBallBoundary.filledBoundary_eq_union
