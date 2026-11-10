import IdealStepTwoTarget
import IdealLemma81
import IdealDiskNull
import CompactQuotient
import StarLikeSubtype
import NullStarLikeRel

/-!
# Steps 1 and 2 for a path design on a compact core (proofs)

Proofs of the frozen `idealCoreTarget` and `idealStepTwoTarget` (revision 2).

* The core: the stages, the closed holes and the placed disks (also those of the top-level tubes) lie in `coreU`
  (`stage4_subset_coreU`, `closedHole_subset_coreU`, `placedDisk_subset_coreU`); `coreU` is saturated for a Step 1
  map (points off the stage `0` are singleton fibres), so its image is open (`isOpen_image_coreU`).
* Step 1 on the core (`stepOne_core`): an approximating homeomorphism of `Ambient` which equals `π` off the stage
  `m` maps `coreK` onto `π '' coreK`, so it restricts to the subspaces (`Homeomorph.subtype`).
* The disk quotient exists (`exists_diskQuotient`): the images of the disks in `↥(π '' coreK)` are closed, pairwise
  disjoint and null (`idealDiskNull_holds`), so their relation is a closed equivalence relation and the compact
  metric quotient exists (`compactQuotient_holds`).
* Step 2 (`stepTwo_core`): Theorem 7.2 of the October library (`nearHomeomorphismRel_of_countableNull_of_starLike`).
  A nontrivial fibre of a disk quotient is the image of one disk (`diskQuotient_fibre`); it is a flat 2-cell of `Q`
  (`idealLemma81_holds`), hence star-like charted, and the chart passes to the subspace because the open set
  `π '' coreU` lies between the image of the disk and `π '' coreK` (`starLikeSubtype_holds`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D (LargeFiberValues)
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece StarLikeChart IsFlatTwoCell
  nearHomeomorphismRel_of_countableNull_of_starLike isClosed_plane)
open Poincare4D.BingShrinking.Whitehead (Ambient stageT spanMap spanDomain truncDisk truncDisk_subset_spanDomain)
open Poincare4D.CompactQuotient (FamilyRel compactQuotient_holds)
open Poincare4D.StarLikeSubtype (starLikeSubtype_holds)
open DS045CantorGapIntervals (wordMap closedGap leftEndpoint rightEndpoint)

/-! ### The core -/

theorem isCompact_coreK : IsCompact coreK := by
  have h : coreK = (univ : Set Real.Angle) ×ˢ (Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : ℂ) 3) := by
    ext X
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mem_univ _, h1, mem_closedBall_zero_iff.2 h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, mem_closedBall_zero_iff.1 h2⟩
  rw [h]
  exact isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem isOpen_coreU : IsOpen coreU := by
  have h : coreU = (univ : Set Real.Angle) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ ball (0 : ℂ) 3) := by
    ext X
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mem_univ _, h1, mem_ball_zero_iff.2 h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, mem_ball_zero_iff.1 h2⟩
  rw [h]
  exact isOpen_univ.prod (isOpen_Ioo.prod isOpen_ball)

theorem coreU_subset_coreK : coreU ⊆ coreK := fun _ hX => ⟨⟨hX.1.1.le, hX.1.2.le⟩, hX.2.le⟩

/-- Every cell lies in the open interval of heights of the core. -/
theorem cellN_subset_Ioo (e : List Bool) : cellN e ⊆ Ioo (-1 : ℝ) 2 := by
  intro t ht
  have h1 : t ∈ cellN (e.take 0) := cellN_take_subset e 0 ht
  rw [List.take_zero] at h1
  have h2 : (0 : ℝ) - cellPad 0 ≤ t ∧ t ≤ 1 + cellPad 0 := h1
  have h3 : cellPad 0 = 1 / 10 := by
    unfold cellPad
    norm_num
  rw [h3] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem piece4_subset_coreU (e : List Bool) (p : List Step) : piece4 e p ⊆ coreU := by
  rintro X ⟨⟨y, hy, hXy⟩, hX2⟩
  refine ⟨cellN_subset_Ioo e hX2, ?_⟩
  have h1 : pathMap p y ∈ stageT := pathMap_mapsTo p hy
  have h2 : ‖(pathMap p y).2‖ ≤ 2 := mem_closedBall_zero_iff.1 h1.2
  have h3 : (pathMap p y).2 = X.2.2 := congrArg Prod.snd hXy
  rw [← h3]
  linarith

theorem closedHole_subset_coreU (e : List Bool) (p : List Step) : closedHole e p ⊆ coreU := fun _ hX =>
  piece4_subset_coreU e p ⟨hX.1, closedGap_subset_cellN e hX.2⟩

theorem disjoint_frontier_coreK_coreU : Disjoint (frontier coreK) coreU := by
  rw [Set.disjoint_left]
  intro X hX hXU
  exact hX.2 (interior_maximal coreU_subset_coreK isOpen_coreU hXU)

section Design

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem stage4_subset_coreU (n : ℕ) : stage4 P n ⊆ coreU := by
  intro X hX
  obtain ⟨e, -, p, -, hXp⟩ := mem_stage4.1 hX
  exact piece4_subset_coreU e p hXp

/-- Every placed disk lies in the open part of the core. -/
theorem placedDisk_subset_coreU (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) : placedDisk p (θ e p) ⊆ coreU := by
  intro X hX
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  have hxd := truncDisk_subset_spanDomain 2 hx
  refine ⟨cellN_subset_Ioo e (disk_height_mem_cellN hρ hF hp x), ?_⟩
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨q, st, hq⟩ := exists_concat hpne
  have h1 : placeOf p (spanMap x) ∈ pathMap q '' subTorus st := by
    rw [hq, placeOf_concat]
    exact capsule_subset q st ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := h1
  have h3 : pathMap q y ∈ openT := pathMap_mapsTo_openT q (subTorus_subset_openT st hy)
  have h4 : ‖(pathMap q y).2‖ < 2 := mem_ball_zero_iff.1 h3.2
  show ‖(placeOf p (spanMap x)).2‖ < 3
  rw [← hyx]
  linarith

/-! ### Step 1 on the core -/

/-- The open part of the core is saturated for a Step 1 map. -/
theorem coreU_saturated (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) {x : Ambient} (hx : x ∈ coreU) {y : Ambient} (hyx : π y = π x) : y ∈ coreU := by
  obtain ⟨hdef, -⟩ := (idealStepOne_holds P hP).2 π hπ
  by_contra hy
  have hys : y ∉ stage4 P 0 := fun h => hy (stage4_subset_coreU 0 h)
  have hxy : x = y := hdef.singleton_of_notMem 0 y hys x hyx.symm
  exact hy (hxy ▸ hx)

theorem image_coreU_eq (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) : π '' coreU = (π '' coreUᶜ)ᶜ := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy (coreU_saturated hP π hπ hx hyx)
  · intro hq
    obtain ⟨z, rfl⟩ := hπ.2.1 q
    exact ⟨z, by_contra fun hz => hq ⟨z, hz, rfl⟩, rfl⟩

theorem isOpen_image_coreU (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) : IsOpen (π '' coreU) := by
  rw [image_coreU_eq hP π hπ]
  exact (hπ.2.2.1 _ isOpen_coreU.isClosed_compl).isOpen_compl

theorem stepOne_core (hP : IsPathDesign P) {Q : Type} [MetricSpace Q] (π : Ambient → Q)
    (hπ : IsStepOneMap P π) (m : ℕ) :
    NearHomeomorphismRel (restrictPiece π coreK) {x : ↥coreK | (x : Ambient) ∉ stage4 P m} := by
  obtain ⟨hdef, -, -, happ⟩ := (idealStepOne_holds P hP).2 π hπ
  have hsing := hdef.singleton_of_notMem m
  have hS : stage4 P m ⊆ coreK := (stage4_subset_coreU m).trans coreU_subset_coreK
  intro η hη
  obtain ⟨h, hclose, hoff⟩ := happ m η hη
  have hiff : ∀ x, x ∈ coreK ↔ h x ∈ π '' coreK := by
    intro x
    constructor
    · intro hx
      by_cases hxs : x ∈ stage4 P m
      · obtain ⟨y, hy⟩ := hπ.2.1 (h x)
        have hys : y ∈ stage4 P m := by
          by_contra hys
          have e1 : h y = h x := by rw [hoff y hys, hy]
          have hyx : y = x := h.injective e1
          rw [hyx] at hys
          exact hys hxs
        exact ⟨y, hS hys, hy⟩
      · exact ⟨x, hx, (hoff x hxs).symm⟩
    · rintro ⟨y, hy, hyx⟩
      by_cases hxs : x ∈ stage4 P m
      · exact hS hxs
      · have e1 : π y = π x := by rw [hyx, hoff x hxs]
        have hyx' : y = x := hsing x hxs y e1
        rw [← hyx']
        exact hy
  refine ⟨h.subtype hiff, fun x => ?_, fun x hx => ?_⟩
  · show dist (π x) (h x) < η
    rw [dist_comm]
    exact hclose x
  · exact Subtype.ext (hoff x hx)

/-! ### The disk quotient -/

/-- A flat 2-cell is compact. -/
theorem isCompact_of_isFlatTwoCell {X : Type} [TopologicalSpace X] {C : Set X} (hC : IsFlatTwoCell C) :
    IsCompact C := by
  obtain ⟨φ, hφ, rfl⟩ := hC
  exact ((isCompact_closedBall _ _).inter_left isClosed_plane).image hφ.continuous

theorem exists_diskQuotient (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {Q : Type}
    [MetricSpace Q] (π : Ambient → Q) (hπ : IsStepOneMap P π) :
    ∃ (X₂ : Type) (_ : MetricSpace X₂) (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ := by
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ.1)
  obtain ⟨-, hdisj, hnull⟩ := idealDiskNull_holds P hP hne ρ ε κ W θ hρ hF π hπ
  have hflat := (idealDiskDisjoint_holds P hP hne ρ ε κ W θ hρ hF).1
  let C : {i : List Bool × List Step // i.2 ∈ P i.1} → Set ↥(π '' coreK) := fun i =>
    Subtype.val ⁻¹' (π '' placedDisk i.1.2 (θ i.1.1 i.1.2))
  have hC : ∀ i, IsClosed (C i) := fun i =>
    ((isCompact_of_isFlatTwoCell (hflat i.1.1 i.1.2 i.2)).image hπ.1).isClosed.preimage continuous_subtype_val
  have hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    have hne' : i.1.1 ≠ j.1.1 ∨ i.1.2 ≠ j.1.2 := by
      by_contra hcon
      have h1 : i.1.1 = j.1.1 := by_contra fun h => hcon (Or.inl h)
      have h2 : i.1.2 = j.1.2 := by_contra fun h => hcon (Or.inr h)
      exact hij (Subtype.ext (Prod.ext h1 h2))
    exact (hdisj i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2 hne').preimage Subtype.val
  have hCn : ∀ δ : ℝ, 0 < δ → {i | ∃ u ∈ C i, ∃ u' ∈ C i, δ ≤ dist u u'}.Finite := by
    intro δ hδ
    refine ((hnull δ hδ).preimage Subtype.val_injective.injOn).subset ?_
    rintro i ⟨u, ⟨x, hx, hxu⟩, u', ⟨x', hx', hxu'⟩, hd⟩
    refine ⟨i.2, x, hx, x', hx', ?_⟩
    rw [hxu, hxu']
    exact hd
  obtain ⟨heq, hcl⟩ := compactQuotient_holds.2.1 C hC hCd hCn
  obtain ⟨X₂, m, α₂, -, hα₂c, hα₂s, hα₂r⟩ := compactQuotient_holds.1 (FamilyRel C) heq hcl
  refine ⟨X₂, m, α₂, hα₂c, hα₂s, fun u v => ?_⟩
  rw [hα₂r u v]
  constructor
  · rintro (h | ⟨i, hu, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.1.1, i.1.2, i.2, hu, hv⟩
  · rintro (h | ⟨e, p, hp, hu, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨(e, p), hp⟩, hu, hv⟩

/-- A nontrivial fibre of a disk quotient is the image of one disk. -/
theorem diskQuotient_fibre {Q : Type} [MetricSpace Q] {π : Ambient → Q}
    (hdisj : ∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
      Disjoint (π '' placedDisk p (θ e p)) (π '' placedDisk p' (θ e' p')))
    {X₂ : Type} [TopologicalSpace X₂] {α₂ : ↥(π '' coreK) → X₂} (hα₂ : IsDiskQuotient P θ π α₂) {y : X₂}
    (hnt : (α₂ ⁻¹' {y}).Nontrivial) :
    ∃ e : List Bool, ∃ p ∈ P e, α₂ ⁻¹' {y} = Subtype.val ⁻¹' (π '' placedDisk p (θ e p)) := by
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hu' : α₂ u = y := hu
  have hv' : α₂ v = y := hv
  rcases (hα₂.2.2 u v).1 (hu'.trans hv'.symm) with h | ⟨e, p, hp, hue, hve⟩
  · exact absurd h huv
  · refine ⟨e, p, hp, ?_⟩
    ext w
    constructor
    · intro hw
      have hw' : α₂ w = y := hw
      rcases (hα₂.2.2 w u).1 (hw'.trans hu'.symm) with h | ⟨e', p', hp', hwe, hue'⟩
      · rw [h]
        exact hue
      · by_cases hsame : e = e' ∧ p = p'
        · obtain ⟨h1, h2⟩ := hsame
          rw [h1, h2]
          exact hwe
        · exfalso
          have hne' : e ≠ e' ∨ p ≠ p' := by
            by_contra hcon
            exact hsame ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩
          exact Set.disjoint_left.1 (hdisj e p hp e' p' hp' hne') hue hue'
    · intro hw
      show α₂ w = y
      rw [← hu']
      exact (hα₂.2.2 w u).2 (Or.inr ⟨e, p, hp, hw, hue⟩)

/-! ### Step 2 on the core -/

theorem stepTwo_core (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hsep : ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) {Q : Type} [MetricSpace Q]
    (π : Ambient → Q) (hπ : IsStepOneMap P π) {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂)
    (hα₂ : IsDiskQuotient P θ π α₂) {A : Set ↥(π '' coreK)} (hA : IsClosed A)
    (hAd : ∀ e, ∀ p ∈ P e, ∀ u ∈ A, (u : Q) ∉ π '' placedDisk p (θ e p)) : NearHomeomorphismRel α₂ A := by
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ.1)
  have : CompactSpace X₂ := ⟨by
    rw [← hα₂.2.1.range_eq]
    exact isCompact_range hα₂.1⟩
  obtain ⟨-, hdisj, hnull⟩ := idealDiskNull_holds P hP hne ρ ε κ W θ hρ hF π hπ
  refine nearHomeomorphismRel_of_countableNull_of_starLike α₂ hα₂.1 hα₂.2.1 ?_ ?_ hA ?_
  · intro δ hδ
    refine ((hnull δ hδ).biUnion (t := fun i => α₂ '' (Subtype.val ⁻¹' (π '' placedDisk i.2 (θ i.1 i.2))))
      fun i hi => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (hα₂.2.2 u v).2 (Or.inr ⟨i.1, i.2, hi.1, hu, hv⟩)
    · rintro y ⟨u, v, hu, hv, hd⟩
      have huv : u ≠ v := by
        rintro rfl
        rw [dist_self] at hd
        linarith
      rcases (hα₂.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e, p, hp, hue, hve⟩
      · exact absurd h huv
      · obtain ⟨x, hx, hxu⟩ := hue
        obtain ⟨x', hx', hxv⟩ := hve
        have hd' : δ ≤ dist (π x) (π x') := by
          rw [hxu, hxv]
          exact hd
        exact mem_biUnion (show ((e, p) : List Bool × List Step) ∈ {i : List Bool × List Step | i.2 ∈ P i.1 ∧
            ∃ x ∈ placedDisk i.2 (θ i.1 i.2), ∃ x' ∈ placedDisk i.2 (θ i.1 i.2), δ ≤ dist (π x) (π x')} from
          ⟨hp, x, hx, x', hx', hd'⟩) ⟨u, ⟨x, hx, hxu⟩, hu⟩
  · intro y hnt
    obtain ⟨e, p, hp, hfib⟩ := diskQuotient_fibre hdisj hα₂ hnt
    obtain ⟨u, hu, -⟩ := hnt
    rw [hfib] at hu ⊢
    have hflat : IsFlatTwoCell (π '' placedDisk p (θ e p)) :=
      (idealLemma81_holds P hP hne ρ ε κ W θ hρ hF π hπ e p hp (hsep e p hp)).2
    exact starLikeSubtype_holds.1 (isOpen_image_coreU hP π hπ)
      (image_mono (placedDisk_subset_coreU hne hρ hF hp)) (image_mono coreU_subset_coreK) ⟨u, hu⟩
      hflat.nonempty_starLikeChart
  · intro y hnt
    obtain ⟨e, p, hp, hfib⟩ := diskQuotient_fibre hdisj hα₂ hnt
    rw [hfib, Set.disjoint_left]
    intro u hu huA
    exact hAd e p hp u huA hu

/-- The image of the collar is closed. -/
theorem isClosed_collar_image {Q : Type} [MetricSpace Q] (π : Ambient → Q) (hπ : Continuous π) :
    IsClosed (restrictPiece π coreK '' {x : ↥coreK | (x : Ambient) ∉ coreU}) := by
  have : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hcl : IsClosed {x : ↥coreK | (x : Ambient) ∉ coreU} :=
    (isOpen_coreU.preimage continuous_subtype_val).isClosed_compl
  have hcont : Continuous (restrictPiece π coreK) := (hπ.comp continuous_subtype_val).subtype_mk _
  exact (hcl.isCompact.image hcont).isClosed

/-- The image of the collar misses the images of the disks. -/
theorem collar_image_misses_disks (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {Q : Type}
    [MetricSpace Q] (π : Ambient → Q) (hπ : IsStepOneMap P π) :
    ∀ e, ∀ p ∈ P e, ∀ u ∈ restrictPiece π coreK '' {x : ↥coreK | (x : Ambient) ∉ coreU},
      (u : Q) ∉ π '' placedDisk p (θ e p) := by
  rintro e p hp _ ⟨x, hx, rfl⟩ ⟨d, hd, hdx⟩
  have hdx' : π (x : Ambient) = π d := hdx.symm
  exact hx (coreU_saturated hP π hπ (placedDisk_subset_coreU hne hρ hF hp hd) hdx')

end Design

/-- **The compact core contains the design.** -/
theorem idealCore_holds : idealCoreTarget := by
  unfold idealCoreTarget
  refine ⟨isCompact_coreK, isOpen_coreU, coreU_subset_coreK, disjoint_frontier_coreK_coreU, fun P hP =>
    ⟨fun n => stage4_subset_coreU n, closedHole_subset_coreU,
      fun ρ ε κ W θ hne hρ hF e p hp => placedDisk_subset_coreU hne hρ hF hp, fun π hπ =>
      ⟨fun x hx y hyx => coreU_saturated hP π hπ hx hyx, isOpen_image_coreU hP π hπ,
        image_mono coreU_subset_coreK⟩⟩⟩

/-- **Steps 1 and 2 for a path design on the compact core.** -/
theorem idealStepTwo_holds : idealStepTwoTarget := by
  intro P hP hne ρ ε κ W θ hρ hF hsep Q _ π hπ
  exact ⟨fun m => stepOne_core hP π hπ m, exists_diskQuotient hP hne hρ hF π hπ,
    fun α₂ hα₂ A hA hAd => stepTwo_core hP hne hρ hF hsep π hπ α₂ hα₂ hA hAd,
    isClosed_collar_image π hπ.1, collar_image_misses_disks hP hne hρ hF π hπ⟩

end Poincare4D.IdealDesign
