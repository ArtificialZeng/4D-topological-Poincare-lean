import IdealHolesTarget
import IdealStepTwo

/-!
# Step 3 for a path design, leaf H1: the closed holes in the quotients (proof)

Proof of the frozen `idealHolesTarget`.

* Saturation: `closedHole_saturated` (I5d) and the fibre law of a Step 1 map.
* Different holes are disjoint in the model (different words: disjoint closed gaps; one word: disjoint tubes), hence
  so are their images; a hole misses the disks of the other indices (`hole_disjoint`).
* In a disk quotient: two points of hole images with one image are equal in the Step 1 quotient or lie in the image
  of one disk, and a disk meets only its own hole. Nullity: a hole lies in a piece of its depth, the images of the
  components of deep stages are small (`DefiningSequenceData.small`) and the disk quotient is uniformly continuous.
* The hole quotient: `compactQuotient_holds` for the relation of the null disjoint family of hole images.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D.BingShrinking (restrictPiece DefiningSequenceData)
open Poincare4D.BingShrinking.Whitehead (Ambient stageT)
open Poincare4D.CompactQuotient (FamilyRel compactQuotient_holds)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint endpoints_separated)

section Holes

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- A closed hole is compact. -/
theorem isCompact_closedHole (e : List Bool) (p : List Step) : IsCompact (closedHole e p) := by
  have h : closedHole e p = piece4 e p ∩ {X : Ambient | X.2.1 ∈ closedGap e} := by
    ext X
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, closedGap_subset_cellN e h2⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [h]
  exact (isCompact_piece4 e p).inter_right
    (isClosed_Icc.preimage (continuous_fst.comp continuous_snd))

/-- Two different closed holes of a path design are disjoint. -/
theorem closedHole_disjoint (hP : IsPathDesign P) {e e' : List Bool} {p p' : List Step} (hp : p ∈ P e)
    (hp' : p' ∈ P e') (hne : e ≠ e' ∨ p ≠ p') : Disjoint (closedHole e p) (closedHole e' p') := by
  rw [Set.disjoint_left]
  rintro X ⟨h1, h2⟩ ⟨h1', h2'⟩
  by_cases hee : e = e'
  · subst hee
    have hpp : p ≠ p' := hne.resolve_left fun h => h rfl
    exact Set.disjoint_left.1 (hP.disjoint_tubes hp hp' hpp) h1 h1'
  · have a1 : leftEndpoint e ≤ X.2.1 := h2.1
    have a2 : X.2.1 ≤ rightEndpoint e := h2.2
    have a3 : leftEndpoint e' ≤ X.2.1 := h2'.1
    have a4 : X.2.1 ≤ rightEndpoint e' := h2'.2
    rcases endpoints_separated e e' hee with h | h <;> linarith

/-- A closed hole is saturated for a Step 1 map. -/
theorem closedHole_preimage (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    π ⁻¹' (π '' closedHole e p) = closedHole e p := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, hxy⟩
    rcases (hπ.2.2.2 x y).1 hxy with h | h
    · rw [← h]
      exact hx
    · exact closedHole_saturated hP h hp hx
  · exact subset_preimage_image π _

/-- Membership of an image point in the image of a saturated closed hole. -/
theorem mem_closedHole_of_image (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) {e : List Bool} {p : List Step} (hp : p ∈ P e) {x : Ambient}
    (hx : π x ∈ π '' closedHole e p) : x ∈ closedHole e p := by
  have h : x ∈ π ⁻¹' (π '' closedHole e p) := hx
  rwa [closedHole_preimage hP π hπ hp] at h

theorem closedHole_image_disjoint (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) {e e' : List Bool} {p p' : List Step} (hp : p ∈ P e) (hp' : p' ∈ P e')
    (hne : e ≠ e' ∨ p ≠ p') : Disjoint (π '' closedHole e p) (π '' closedHole e' p') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hx'
  exact Set.disjoint_left.1 (closedHole_disjoint hP hp hp' hne) hx (mem_closedHole_of_image hP π hπ hp' hx')

theorem closedHole_image_disjoint_disk (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {Q : Type}
    [MetricSpace Q] (π : Ambient → Q) (hπ : IsStepOneMap P π) {e e' : List Bool} {p p' : List Step}
    (hp : p ∈ P e) (hp' : p' ∈ P e') (hdiff : e ≠ e' ∨ p ≠ p') :
    Disjoint (π '' closedHole e p) (π '' placedDisk p' (θ e' p')) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨d, hd, rfl⟩
  have hdh : d ∈ closedHole e p := mem_closedHole_of_image hP π hπ hp hx
  have hdiff' : e' ≠ e ∨ p' ≠ p := hdiff.imp (fun h h' => h h'.symm) (fun h h' => h h'.symm)
  exact Set.disjoint_left.1 (hole_disjoint hP hne hρ hF hp' hp hdiff') hd hdh

/-! ### In a disk quotient -/

section Quot

variable {Q : Type} [MetricSpace Q] {π : Ambient → Q} {X₂ : Type} [MetricSpace X₂] {α₂ : ↥(π '' coreK) → X₂}

theorem isClosed_holeImage (hπ : Continuous π) (hα₂ : Continuous α₂) (e : List Bool) (p : List Step) :
    IsClosed (holeImage π α₂ e p) := by
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ)
  have h1 : IsClosed (Subtype.val ⁻¹' (π '' closedHole e p) : Set ↥(π '' coreK)) :=
    ((isCompact_closedHole e p).image hπ).isClosed.preimage continuous_subtype_val
  exact (h1.isCompact.image hα₂).isClosed

/-- Two hole images with a common point belong to one index. -/
theorem holeImage_disjoint (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hπ : IsStepOneMap P π) (hα₂ : IsDiskQuotient P θ π α₂) {e e' : List Bool} {p p' : List Step}
    (hp : p ∈ P e) (hp' : p' ∈ P e') (hdiff : e ≠ e' ∨ p ≠ p') :
    Disjoint (holeImage π α₂ e p) (holeImage π α₂ e' p') := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have hu' : (u : Q) ∈ π '' closedHole e p := hu
  have hv' : (v : Q) ∈ π '' closedHole e' p' := hv
  rcases (hα₂.2.2 v u).1 hvu with h | ⟨e₁, p₁, hp₁, hv₁, hu₁⟩
  · rw [h] at hv'
    exact Set.disjoint_left.1 (closedHole_image_disjoint hP π hπ hp hp' hdiff) hu' hv'
  · -- the disk `(e₁, p₁)` meets both holes, so both indices are `(e₁, p₁)`
    have h1 : e = e₁ ∧ p = p₁ := by
      by_contra hcon
      have hd : e ≠ e₁ ∨ p ≠ p₁ := by
        by_contra hcon'
        exact hcon ⟨by_contra fun h => hcon' (Or.inl h), by_contra fun h => hcon' (Or.inr h)⟩
      exact Set.disjoint_left.1 (closedHole_image_disjoint_disk hP hne hρ hF π hπ hp hp₁ hd) hu' hu₁
    have h2 : e' = e₁ ∧ p' = p₁ := by
      by_contra hcon
      have hd : e' ≠ e₁ ∨ p' ≠ p₁ := by
        by_contra hcon'
        exact hcon ⟨by_contra fun h => hcon' (Or.inl h), by_contra fun h => hcon' (Or.inr h)⟩
      exact Set.disjoint_left.1 (closedHole_image_disjoint_disk hP hne hρ hF π hπ hp' hp₁ hd) hv' hv₁
    rcases hdiff with h | h
    · exact h (h1.1.trans h2.1.symm)
    · exact h (h1.2.trans h2.2.symm)

/-- The hole images form a null family. -/
theorem holeImage_null (hP : IsPathDesign P) (hπ : IsStepOneMap P π) (hα₂ : Continuous α₂) {δ : ℝ}
    (hδ : 0 < δ) : {i : List Bool × List Step | i.2 ∈ P i.1 ∧
      ∃ u ∈ holeImage π α₂ i.1 i.2, ∃ u' ∈ holeImage π α₂ i.1 i.2, δ ≤ dist u u'}.Finite := by
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ.1)
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hα₂) δ hδ
  obtain ⟨hdef, -⟩ := (idealStepOne_holds P hP).2 π hπ
  obtain ⟨n, hn⟩ := hdef.small η hη
  have hfin : {i : List Bool × List Step | i.1.length ≤ n ∧ i.2 ∈ P i.1}.Finite := by
    have h : (⋃ m ∈ {m : ℕ | m ≤ n}, stageIdx P m).Finite :=
      (finite_le_nat n).biUnion fun m _ => finite_stageIdx hP m
    refine h.subset ?_
    rintro ⟨e, p⟩ ⟨h1, h2⟩
    exact mem_biUnion (show e.length ∈ {m : ℕ | m ≤ n} from h1) ⟨rfl, h2⟩
  refine hfin.subset ?_
  rintro ⟨e, p⟩ ⟨hp, _, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, hd⟩
  refine ⟨?_, hp⟩
  by_contra hlen
  have hlen' : n ≤ e.length := (not_le.1 hlen).le
  obtain ⟨x, hx, hxu⟩ : (u : Q) ∈ π '' closedHole e p := hu
  obtain ⟨x', hx', hxu'⟩ : (u' : Q) ∈ π '' closedHole e p := hu'
  have hsub : closedHole e p ⊆ piece4 e p := fun X hX => ⟨hX.1, closedGap_subset_cellN e hX.2⟩
  have hst : piece4 e p ⊆ stage4 P n := fun X hX =>
    stage4_anti hP hlen' (mem_stage4.2 ⟨e, rfl, p, hp, hX⟩)
  have hcomp : x' ∈ connectedComponentIn (stage4 P n) x :=
    (isConnected_piece4 e p).isPreconnected.subset_connectedComponentIn (hsub hx) hst (hsub hx')
  have h1 : dist (π x) (π x') < η := hn x (hst (hsub hx)) x' hcomp
  have h2 : dist u u' < η := by
    show dist (u : Q) (u' : Q) < η
    rw [← hxu, ← hxu']
    exact h1
  exact absurd (hηδ h2) (not_lt.2 hd)

theorem exists_holeQuotient (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hπ : IsStepOneMap P π) (hα₂ : IsDiskQuotient P θ π α₂) :
    ∃ (Y : Type) (_ : MetricSpace Y) (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃ := by
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ.1)
  have : CompactSpace X₂ := ⟨by
    rw [← hα₂.2.1.range_eq]
    exact isCompact_range hα₂.1⟩
  let C : {i : List Bool × List Step // i.2 ∈ P i.1} → Set X₂ := fun i => holeImage π α₂ i.1.1 i.1.2
  have hC : ∀ i, IsClosed (C i) := fun i => isClosed_holeImage hπ.1 hα₂.1 i.1.1 i.1.2
  have hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    have hne' : i.1.1 ≠ j.1.1 ∨ i.1.2 ≠ j.1.2 := by
      by_contra hcon
      have h1 : i.1.1 = j.1.1 := by_contra fun h => hcon (Or.inl h)
      have h2 : i.1.2 = j.1.2 := by_contra fun h => hcon (Or.inr h)
      exact hij (Subtype.ext (Prod.ext h1 h2))
    exact holeImage_disjoint hP hne hρ hF hπ hα₂ i.2 j.2 hne'
  have hCn : ∀ δ : ℝ, 0 < δ → {i | ∃ u ∈ C i, ∃ u' ∈ C i, δ ≤ dist u u'}.Finite := by
    intro δ hδ
    refine ((holeImage_null hP hπ hα₂.1 hδ).preimage Subtype.val_injective.injOn).subset ?_
    rintro i ⟨u, hu, u', hu', hd⟩
    exact ⟨i.2, u, hu, u', hu', hd⟩
  obtain ⟨heq, hcl⟩ := compactQuotient_holds.2.1 C hC hCd hCn
  obtain ⟨Y, m, α₃, -, hα₃c, hα₃s, hα₃r⟩ := compactQuotient_holds.1 (FamilyRel C) heq hcl
  refine ⟨Y, m, α₃, hα₃c, hα₃s, fun u v => ?_⟩
  rw [hα₃r u v]
  constructor
  · rintro (h | ⟨i, hu, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.1.1, i.1.2, i.2, hu, hv⟩
  · rintro (h | ⟨e, p, hp, hu, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨(e, p), hp⟩, hu, hv⟩

/-- The image of the collar misses every hole image. -/
theorem collar_misses_holeImage (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hπ : IsStepOneMap P π) (hα₂ : IsDiskQuotient P θ π α₂) {e : List Bool} {p : List Step} (hp : p ∈ P e)
    {x : ↥coreK} (hx : (x : Ambient) ∉ coreU) : α₂ (restrictPiece π coreK x) ∉ holeImage π α₂ e p := by
  rintro ⟨v, hv, hvx⟩
  have hv' : (v : Q) ∈ π '' closedHole e p := hv
  rcases (hα₂.2.2 v (restrictPiece π coreK x)).1 hvx with h | ⟨e₁, p₁, hp₁, -, hx₁⟩
  · rw [h] at hv'
    have hxh : (x : Ambient) ∈ closedHole e p := mem_closedHole_of_image hP π hπ hp hv'
    exact hx (closedHole_subset_coreU e p hxh)
  · exact collar_image_misses_disks hP hne hρ hF π hπ e₁ p₁ hp₁ _ ⟨x, hx, rfl⟩ hx₁

end Quot

end Holes

/-- **The closed holes in the quotients.** -/
theorem idealHoles_holds : idealHolesTarget := by
  intro P hP hne ρ ε κ W θ hρ hF Q _ π hπ
  refine ⟨fun e p hp => closedHole_preimage hP π hπ hp,
    fun e p hp e' p' hp' hd => closedHole_image_disjoint hP π hπ hp hp' hd,
    fun e p hp e' p' hp' hd => closedHole_image_disjoint_disk hP hne hρ hF π hπ hp hp' hd, ?_⟩
  intro X₂ _ α₂ hα₂
  exact ⟨fun e p _ => isClosed_holeImage hπ.1 hα₂.1 e p,
    fun e p hp e' p' hp' hd => holeImage_disjoint hP hne hρ hF hπ hα₂ hp hp' hd,
    fun δ hδ => holeImage_null hP hπ hα₂.1 hδ, exists_holeQuotient hP hne hρ hF hπ hα₂,
    fun e p hp x hx => collar_misses_holeImage hP hne hρ hF hπ hα₂ hp hx⟩

end Poincare4D.IdealDesign
