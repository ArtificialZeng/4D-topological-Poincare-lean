import DesignDecompositionTarget

/-!
# CL-ACTUAL-DESIGN-DECOMPOSITION: the generic decomposition-space homeomorphism

For a supported family `F` with indexed tube data `hτ`:
* every residual point `x` has its tube path `pathA hτ x` (unique tube at each depth, by disjointness), and the
  standard tubes along the same path are nested, compact and nonempty. `stdPt hτ x` is a point of their intersection.
  It is a standard residual point with exactly the same tube memberships (`stdPt_path`).
* `fwdQ hτ : X → Quot (endRel F.endsS tS)` is the exterior homeomorphism off the residual set and the class of
  `stdPt` on it. It respects the actual decomposition.
* It is continuous.
  - Off the residual set it is locally `Quot.mk ∘ G D`.
  - At a residual point, a neighbourhood of the standard class contains a whole standard tube of the path
    (nested compact sets). The finite maps carry the actual tube of the same index into it at every later depth, and
    the other tubes of that depth are closed and avoided. No diameter control is used.
* The inverse family (`invFamily`: inverse maps, tubes swapped) is again a supported family with tube data. The two
  lifted maps are mutually inverse.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDecomposition

open Set Topology Function Filter
open Poincare4D.ActualDesignComplement

section Generic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inverse family: inverse finite maps, actual and standard sets swapped. -/
def invFamily (F : SupportedFamily X Y) : SupportedFamily Y X where
  G D := (F.G D).symm
  A := F.S
  S := F.A
  isClosed_A := F.isClosed_S
  isClosed_S := F.isClosed_A
  A_succ := F.S_succ
  S_succ := F.A_succ
  image D := by
    rw [← F.image D, image_image]
    simp only [Homeomorph.symm_apply_apply, image_id']
  support D x hx := by
    have hy : F.G D x ∉ F.S D := fun h => hx ((F.mem_S_iff D x).1 h)
    have h := F.support D (F.G D x) hy
    rw [Homeomorph.symm_apply_apply] at h
    change (F.G (D + 1)).symm ((F.G D).symm.symm x) = x
    rw [Homeomorph.symm_symm, Homeomorph.symm_apply_eq]
    exact h.symm

variable {F : SupportedFamily X Y} {V : ℕ → Type} {par : ∀ D, V (D + 1) → V D}
  {tA : ∀ D, V D → Set X} {tS : ∀ D, V D → Set Y}

theorem IsTubeData.inv (hτ : IsTubeData F par tA tS) : IsTubeData (invFamily F) par tS tA where
  finite := hτ.finite
  A_eq := hτ.S_eq
  S_eq := hτ.A_eq
  isCompact_tA := hτ.isCompact_tS
  isCompact_tS := hτ.isCompact_tA
  disjoint_tA := hτ.disjoint_tS
  disjoint_tS := hτ.disjoint_tA
  nest_A := hτ.nest_S
  nest_S := hτ.nest_A
  image D d hd w := by
    change (F.G D).symm '' tS d w = tA d w
    rw [← hτ.image D d hd w, image_image]
    simp only [Homeomorph.symm_apply_apply, image_id']

variable (hτ : IsTubeData F par tA tS)
include hτ

theorem tubeA_unique {D : ℕ} {w w' : V D} {x : X} (h : x ∈ tA D w) (h' : x ∈ tA D w') : w = w' := by
  by_contra hne
  exact Set.disjoint_left.1 (hτ.disjoint_tA D w w' hne) h h'

theorem tubeS_unique {D : ℕ} {w w' : V D} {y : Y} (h : y ∈ tS D w) (h' : y ∈ tS D w') : w = w' := by
  by_contra hne
  exact Set.disjoint_left.1 (hτ.disjoint_tS D w w' hne) h h'

theorem mem_A_iff (D : ℕ) (x : X) : x ∈ F.A D ↔ ∃ w, x ∈ tA D w := by
  rw [hτ.A_eq D]; exact mem_iUnion

theorem mem_S_iff' (D : ℕ) (y : Y) : y ∈ F.S D ↔ ∃ w, y ∈ tS D w := by
  rw [hτ.S_eq D]; exact mem_iUnion

theorem exists_tube_of_end {x : X} (hx : x ∈ F.endsA) (D : ℕ) : ∃ w, x ∈ tA D w :=
  (mem_A_iff hτ D x).1 (mem_iInter.1 hx D)

/-- The tube path of a residual point. -/
def pathA {x : X} (hx : x ∈ F.endsA) (D : ℕ) : V D := Classical.choose (exists_tube_of_end hτ hx D)

theorem mem_pathA {x : X} (hx : x ∈ F.endsA) (D : ℕ) : x ∈ tA D (pathA hτ hx D) :=
  Classical.choose_spec (exists_tube_of_end hτ hx D)

theorem pathA_eq {x : X} (hx : x ∈ F.endsA) {D : ℕ} {w : V D} (h : x ∈ tA D w) : pathA hτ hx D = w :=
  tubeA_unique hτ (mem_pathA hτ hx D) h

theorem par_pathA {x : X} (hx : x ∈ F.endsA) (D : ℕ) : par D (pathA hτ hx (D + 1)) = pathA hτ hx D :=
  (pathA_eq hτ hx (hτ.nest_A D _ (mem_pathA hτ hx (D + 1)))).symm

theorem stdTubes_nested {x : X} (hx : x ∈ F.endsA) (D : ℕ) :
    tS (D + 1) (pathA hτ hx (D + 1)) ⊆ tS D (pathA hτ hx D) := by
  rw [← par_pathA hτ hx D]; exact hτ.nest_S D _

theorem stdTubes_antitone {x : X} (hx : x ∈ F.endsA) {D D' : ℕ} (h : D ≤ D') :
    tS D' (pathA hτ hx D') ⊆ tS D (pathA hτ hx D) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (stdTubes_nested hτ hx _).trans ih

theorem G_mem_stdTube {x : X} (hx : x ∈ F.endsA) (D : ℕ) : F.G D x ∈ tS D (pathA hτ hx D) := by
  rw [← hτ.image D D le_rfl]; exact ⟨x, mem_pathA hτ hx D, rfl⟩

variable [T2Space Y]

theorem stdTubes_inter_nonempty {x : X} (hx : x ∈ F.endsA) : (⋂ D, tS D (pathA hτ hx D)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (stdTubes_nested hτ hx)
    (fun D => ⟨_, G_mem_stdTube hτ hx D⟩) (hτ.isCompact_tS 0 _) (fun D => (hτ.isCompact_tS D _).isClosed)

/-- A standard residual point with the same tube path. -/
def stdPt {x : X} (hx : x ∈ F.endsA) : Y := (stdTubes_inter_nonempty hτ hx).some

theorem stdPt_mem {x : X} (hx : x ∈ F.endsA) (D : ℕ) : stdPt hτ hx ∈ tS D (pathA hτ hx D) :=
  mem_iInter.1 (stdTubes_inter_nonempty hτ hx).some_mem D

/-- Points of the standard tubes along the path of `x` have the same memberships as `x`. -/
omit [T2Space Y] in
theorem path_iff_of_mem {x : X} (hx : x ∈ F.endsA) {y : Y} (hy : ∀ D, y ∈ tS D (pathA hτ hx D)) (D : ℕ) (w : V D) :
    x ∈ tA D w ↔ y ∈ tS D w := by
  constructor
  · intro h; rw [← pathA_eq hτ hx h]; exact hy D
  · intro h; rw [← tubeS_unique hτ (hy D) h]; exact mem_pathA hτ hx D

omit [T2Space Y] in
theorem mem_endsS_of_path {x : X} (hx : x ∈ F.endsA) {y : Y} (hy : ∀ D, y ∈ tS D (pathA hτ hx D)) :
    y ∈ F.endsS :=
  mem_iInter.2 fun D => (mem_S_iff' hτ D y).2 ⟨_, hy D⟩

theorem stdPt_ends {x : X} (hx : x ∈ F.endsA) : stdPt hτ hx ∈ F.endsS :=
  mem_endsS_of_path hτ hx (stdPt_mem hτ hx)

theorem stdPt_path {x : X} (hx : x ∈ F.endsA) (D : ℕ) (w : V D) : x ∈ tA D w ↔ stdPt hτ hx ∈ tS D w :=
  path_iff_of_mem hτ hx (stdPt_mem hτ hx) D w

open Classical in
/-- **The forward map to the standard decomposition space.** -/
def fwdQ (x : X) : Quot (endRel F.endsS tS) :=
  if hx : x ∈ F.endsA then Quot.mk _ (stdPt hτ hx) else Quot.mk _ (F.fwd ⟨x, hx⟩)

theorem fwdQ_of_end {x : X} (hx : x ∈ F.endsA) : fwdQ hτ x = Quot.mk _ (stdPt hτ hx) := by
  unfold fwdQ
  exact dite_eq_left_of_eq_true (eq_true hx)

theorem fwdQ_of_ext {x : X} (hx : x ∉ F.endsA) : fwdQ hτ x = Quot.mk _ (F.fwd ⟨x, hx⟩) := by
  unfold fwdQ
  exact dite_eq_right_of_eq_false (eq_false hx)

theorem fwdQ_respects (x y : X) (h : endRel F.endsA tA x y) : fwdQ hτ x = fwdQ hτ y := by
  rcases h with rfl | ⟨hx, hy, hxy⟩
  · rfl
  · rw [fwdQ_of_end hτ hx, fwdQ_of_end hτ hy]
    apply Quot.sound
    refine Or.inr ⟨stdPt_ends hτ hx, stdPt_ends hτ hy, fun D w => ?_⟩
    rw [← stdPt_path hτ hx, ← stdPt_path hτ hy]
    exact hxy D w

omit hτ [T2Space Y] in
theorem endsA_sub (D : ℕ) : F.endsA ⊆ F.A D := fun _ hx => mem_iInter.1 hx D

theorem continuousAt_fwdQ_ext {x : X} (hx : x ∉ F.endsA) : ContinuousAt (fwdQ hτ) x := by
  obtain ⟨D, hD⟩ := F.exists_escape ⟨x, hx⟩
  have hO : IsOpen (F.A D)ᶜ := (F.isClosed_A D).isOpen_compl
  have heq : (fun z => Quot.mk (endRel F.endsS tS) (F.G D z)) =ᶠ[𝓝 x] fwdQ hτ := by
    filter_upwards [hO.mem_nhds hD] with z hz
    have hze : z ∉ F.endsA := fun h => hz (endsA_sub D h)
    rw [fwdQ_of_ext hτ hze, F.fwd_eq ⟨z, hze⟩ D hz]
  exact ((continuous_quot_mk.comp (F.G D).continuous).continuousAt).congr heq

variable [T2Space X]

theorem continuousAt_fwdQ_end {x : X} (hx : x ∈ F.endsA) : ContinuousAt (fwdQ hτ) x := by
  intro U hU
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
  set Ũ : Set Y := Quot.mk (endRel F.endsS tS) ⁻¹' U' with hŨ
  have hŨo : IsOpen Ũ := hU'o.preimage continuous_quot_mk
  -- the whole standard end class along the path lies in `Ũ`
  have hsub : (⋂ D, tS D (pathA hτ hx D)) ⊆ Ũ := by
    intro y hy
    have hyD : ∀ D, y ∈ tS D (pathA hτ hx D) := mem_iInter.1 hy
    change Quot.mk _ y ∈ U'
    have he : Quot.mk (endRel F.endsS tS) y = Quot.mk _ (stdPt hτ hx) := by
      apply Quot.sound
      refine Or.inr ⟨mem_endsS_of_path hτ hx hyD, stdPt_ends hτ hx, fun D w => ?_⟩
      rw [← path_iff_of_mem hτ hx hyD, ← stdPt_path hτ hx]
    rw [he, ← fwdQ_of_end hτ hx]
    exact hxU'
  have : Nonempty ℕ := ⟨0⟩
  obtain ⟨D, hD⟩ := exists_subset_nhds_of_isCompact' (V := fun D => tS D (pathA hτ hx D))
    (fun i j => ⟨max i j, stdTubes_antitone hτ hx (le_max_left i j), stdTubes_antitone hτ hx (le_max_right i j)⟩)
    (fun D => hτ.isCompact_tS D _) (fun D => (hτ.isCompact_tS D _).isClosed) (hŨo.mem_nhdsSet.2 hsub)
  have := hτ.finite D
  set Other : Set X := ⋃ w : {w : V D // w ≠ pathA hτ hx D}, tA D w.1 with hOther
  have hOc : IsClosed Other := isClosed_iUnion_of_finite fun w => (hτ.isCompact_tA D w.1).isClosed
  have hN : F.G D ⁻¹' Ũ ∩ Otherᶜ ∈ 𝓝 x := by
    refine ((hŨo.preimage (F.G D).continuous).inter hOc.isOpen_compl).mem_nhds ⟨hD (G_mem_stdTube hτ hx D), ?_⟩
    rintro hmem
    obtain ⟨w, hw⟩ := mem_iUnion.1 hmem
    exact w.2 (tubeA_unique hτ hw (mem_pathA hτ hx D))
  -- points of the neighbourhood in a depth-`D` tube are in the tube of the path
  have hpath : ∀ z ∈ F.G D ⁻¹' Ũ ∩ Otherᶜ, z ∈ F.A D → z ∈ tA D (pathA hτ hx D) := by
    rintro z ⟨-, hzo⟩ hzA
    obtain ⟨w, hw⟩ := (mem_A_iff hτ D z).1 hzA
    by_cases hwp : w = pathA hτ hx D
    · rw [← hwp]; exact hw
    · exact absurd (mem_iUnion.2 ⟨⟨w, hwp⟩, hw⟩) hzo
  refine Filter.mem_map.2 (mem_of_superset hN fun z hz => hU'U ?_)
  by_cases hze : z ∈ F.endsA
  · rw [fwdQ_of_end hτ hze]
    have hzt := hpath z hz (endsA_sub D hze)
    exact hD ((stdPt_path hτ hze D _).1 hzt)
  · rw [fwdQ_of_ext hτ hze]
    change F.fwd ⟨z, hze⟩ ∈ Ũ
    by_cases hzA : z ∈ F.A D
    · obtain ⟨D₁, hD₁⟩ := F.exists_escape ⟨z, hze⟩
      have hD₂ : z ∉ F.A (max D D₁) := fun h => hD₁ (F.A_antitone (le_max_right D D₁) h)
      rw [F.fwd_eq ⟨z, hze⟩ (max D D₁) hD₂]
      apply hD
      rw [← hτ.image (max D D₁) D (le_max_left D D₁)]
      exact ⟨z, hpath z hz hzA, rfl⟩
    · rw [F.fwd_eq ⟨z, hze⟩ D hzA]
      exact hz.1

theorem continuous_fwdQ : Continuous (fwdQ hτ) :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ F.endsA
    · exact continuousAt_fwdQ_end hτ hx
    · exact continuousAt_fwdQ_ext hτ hx

/-- The lifted forward map of decomposition spaces. -/
def liftQ : Quot (endRel F.endsA tA) → Quot (endRel F.endsS tS) := Quot.lift (fwdQ hτ) (fwdQ_respects hτ)

theorem continuous_liftQ : Continuous (liftQ hτ) := continuous_quot_lift _ (continuous_fwdQ hτ)

theorem liftQ_inv_liftQ (q : Quot (endRel F.endsA tA)) : liftQ hτ.inv (liftQ hτ q) = q := by
  induction q using Quot.ind with
  | mk x =>
    change liftQ hτ.inv (fwdQ hτ x) = Quot.mk _ x
    by_cases hx : x ∈ F.endsA
    · rw [fwdQ_of_end hτ hx]
      change fwdQ hτ.inv (stdPt hτ hx) = _
      rw [fwdQ_of_end hτ.inv (stdPt_ends hτ hx)]
      apply Quot.sound
      refine Or.inr ⟨stdPt_ends hτ.inv (stdPt_ends hτ hx), hx, fun D w => ?_⟩
      rw [stdPt_path hτ hx D w]
      exact (stdPt_path hτ.inv (stdPt_ends hτ hx) D w).symm
    · rw [fwdQ_of_ext hτ hx]
      change fwdQ hτ.inv (F.fwd ⟨x, hx⟩) = _
      have hy := F.fwd_mem ⟨x, hx⟩
      rw [fwdQ_of_ext hτ.inv hy]
      congr 1
      obtain ⟨D, hD⟩ := F.exists_escape ⟨x, hx⟩
      have h1 := (invFamily F).fwd_eq ⟨F.fwd ⟨x, hx⟩, hy⟩ D (F.fwd_not_mem ⟨x, hx⟩ D hD)
      rw [h1]
      change (F.G D).symm (F.fwd ⟨x, hx⟩) = x
      rw [F.fwd_eq ⟨x, hx⟩ D hD]
      exact (F.G D).symm_apply_apply x

theorem liftQ_liftQ_inv (q : Quot (endRel F.endsS tS)) : liftQ hτ (liftQ hτ.inv q) = q := by
  induction q using Quot.ind with
  | mk y =>
    change liftQ hτ (fwdQ hτ.inv y) = Quot.mk _ y
    by_cases hy : y ∈ F.endsS
    · rw [fwdQ_of_end hτ.inv hy]
      change fwdQ hτ (stdPt hτ.inv hy) = _
      rw [fwdQ_of_end hτ (stdPt_ends hτ.inv hy)]
      apply Quot.sound
      refine Or.inr ⟨stdPt_ends hτ (stdPt_ends hτ.inv hy), hy, fun D w => ?_⟩
      rw [← stdPt_path hτ (stdPt_ends hτ.inv hy) D w]
      exact (stdPt_path hτ.inv hy D w).symm
    · rw [fwdQ_of_ext hτ.inv hy]
      have hx : (invFamily F).fwd ⟨y, hy⟩ ∉ F.endsA := (invFamily F).fwd_mem ⟨y, hy⟩
      change fwdQ hτ ((invFamily F).fwd ⟨y, hy⟩) = _
      rw [fwdQ_of_ext hτ hx]
      congr 1
      obtain ⟨D, hD⟩ := F.exists_escape_S ⟨y, hy⟩
      have hxD : (invFamily F).fwd ⟨y, hy⟩ ∉ F.A D := (invFamily F).fwd_not_mem ⟨y, hy⟩ D hD
      rw [F.fwd_eq ⟨_, hx⟩ D hxD]
      have h1 := (invFamily F).fwd_eq ⟨y, hy⟩ D hD
      change F.G D ((invFamily F).fwd ⟨y, hy⟩) = y
      rw [h1]
      exact (F.G D).apply_symm_apply y

/-- **The decomposition-space homeomorphism.** -/
def decompHomeomorph : Quot (endRel F.endsA tA) ≃ₜ Quot (endRel F.endsS tS) where
  toFun := liftQ hτ
  invFun := liftQ hτ.inv
  left_inv := liftQ_inv_liftQ hτ
  right_inv := liftQ_liftQ_inv hτ
  continuous_toFun := continuous_liftQ hτ
  continuous_invFun := continuous_liftQ hτ.inv

end Generic

/-- **The generic frozen target.** -/
theorem decompositionHomeomorph_holds : decompositionHomeomorphTarget := by
  intro X Y _ _ _ _ F V par tA tS hτ
  refine ⟨decompHomeomorph hτ, fun x => ?_, fun x hx => ⟨stdPt hτ hx, stdPt_ends hτ hx, stdPt_path hτ hx⟩,
    fun y hy => ⟨stdPt hτ.inv hy, stdPt_ends hτ.inv hy, fun D w => (stdPt_path hτ.inv hy D w).symm⟩,
    fun x hx y hy hxy => ?_⟩
  · change fwdQ hτ x.val = _
    rw [fwdQ_of_ext hτ x.2]
    rfl
  · change fwdQ hτ x = _
    rw [fwdQ_of_end hτ hx]
    apply Quot.sound
    refine Or.inr ⟨stdPt_ends hτ hx, hy, fun D w => ?_⟩
    rw [← stdPt_path hτ hx]
    exact hxy D w

end Poincare4D.ActualDesignDecomposition
