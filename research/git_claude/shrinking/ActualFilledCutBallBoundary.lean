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

end Poincare4D.ActualFilledCutBallBoundary

#print axioms Poincare4D.ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.cell_mem_filledBoundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.finitePair_mem_boundary_iff
#print axioms Poincare4D.ActualFilledCutBallBoundary.framedFaceStatement_of_filledBoundary
#print axioms Poincare4D.ActualFilledCutBallBoundary.exists_filledBoundary_of_framedFaceStatement
#print axioms Poincare4D.ActualFilledCutBallBoundary.childPoint_mem_boundary_iff
