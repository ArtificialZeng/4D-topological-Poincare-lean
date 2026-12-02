import ActualSeamSuccessor

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualExplicitSeam
open Set Function
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage stageMap)
open SmoothStageLead
open SSLeafCrossing SSRimCharts

variable {T : LevelTree} {n m : ℕ}

/-- The real-phase crossing windows and the phase/angle rim windows in the rounded atlas. -/
abbrev RoundedIndex := ℝ ⊕ (ℝ × ℝ)

abbrev roundedChart (s : SeamIndex T n) (i : RoundedIndex) :
    OpenPartialHomeomorph (Stage T n) H4 :=
  (rounded s).chart i

theorem rounded_target_lift (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex) :
    (roundedChart (liftIndex h s) i).target = (roundedChart s i).target := by
  cases i with
  | inl τ => exact crossing_target_lift h s τ
  | inr a =>
    change (rimChart (collar (liftIndex h s)) a.1 a.2).target =
      (rimChart (collar s) a.1 a.2).target
    rw [rimChart_target, rimChart_target, rimTarget_lift]

theorem rounded_inverse_lift (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex) {y : H4}
    (hy : y ∈ (roundedChart s i).target) :
    stageMap T h ((roundedChart s i).symm y) = (roundedChart (liftIndex h s) i).symm y := by
  cases i with
  | inl τ => exact crossing_inverse_lift h s τ hy
  | inr a => exact rim_inverse_lift h s a.1 a.2 hy

theorem rounded_source_lift (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex) :
    stageMap T h '' (roundedChart s i).source = (roundedChart (liftIndex h s) i).source := by
  ext x
  let e := roundedChart s i
  let e' := roundedChart (liftIndex h s) i
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hy : e a ∈ e.target := e.map_source ha
    have hy' : e a ∈ e'.target := (rounded_target_lift h s i).symm ▸ hy
    have he : stageMap T h a = e'.symm (e a) := by
      rw [← rounded_inverse_lift h s i hy, e.left_inv ha]
    exact he ▸ e'.map_target hy'
  · intro hx
    have hy' : e' x ∈ e'.target := e'.map_source hx
    have hy : e' x ∈ e.target := rounded_target_lift h s i ▸ hy'
    refine ⟨e.symm (e' x), e.map_target hy, ?_⟩
    rw [rounded_inverse_lift h s i hy, e'.left_inv hx]

theorem rounded_apply_lift (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex) {x : Stage T n}
    (hx : x ∈ (roundedChart s i).source) :
    roundedChart (liftIndex h s) i (stageMap T h x) = roundedChart s i x := by
  let e := roundedChart s i
  let e' := roundedChart (liftIndex h s) i
  have hy : e x ∈ e.target := e.map_source hx
  have hy' : e x ∈ e'.target := (rounded_target_lift h s i).symm ▸ hy
  have he : stageMap T h x = e'.symm (e x) := by
    rw [← rounded_inverse_lift h s i hy, e.left_inv hx]
  change e' (stageMap T h x) = e x
  rw [he, e'.right_inv hy']

theorem stageMap_mem_rounded_source_iff (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex)
    (x : Stage T n) :
    stageMap T h x ∈ (roundedChart (liftIndex h s) i).source ↔ x ∈ (roundedChart s i).source := by
  rw [← rounded_source_lift h s i]
  exact (Set.inclusion_injective (PlacementContractR3.stageSet_mono T h)).mem_set_image

/-- Every lifted rounded window is open in the actual larger stage and lies in the image of the old stage. -/
theorem rounded_source_subset_interior_stageImage (h : n ≤ m) (s : SeamIndex T n)
    (i : RoundedIndex) :
    (roundedChart (liftIndex h s) i).source ⊆ interior (range (stageMap T h)) := by
  apply interior_maximal _ (roundedChart (liftIndex h s) i).open_source
  rw [← rounded_source_lift h s i]
  exact image_subset_range _ _

/-- The whole original closed seam lands in the interior of the old stage image. -/
theorem stageMap_closedSeam_subset_interior_stageImage (h : n ≤ m) (s : SeamIndex T n) :
    stageMap T h '' closedSeam T n s ⊆ interior (range (stageMap T h)) := by
  rw [stageMap_closedSeam]
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((rounded (liftIndex h s)).cover hx)
  exact rounded_source_subset_interior_stageImage h s i hi

/-- The exact transition domain for any two held rounded windows is the same at both stages. -/
theorem rounded_overlap_source_lift (h : n ≤ m) (s t : SeamIndex T n) (i j : RoundedIndex) :
    ((roundedChart (liftIndex h s) i).symm.trans (roundedChart (liftIndex h t) j)).source =
      ((roundedChart s i).symm.trans (roundedChart t j)).source := by
  ext y
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage, rounded_target_lift]
  constructor
  · rintro ⟨hy, hj⟩
    rw [← rounded_inverse_lift h s i hy] at hj
    exact ⟨hy, (stageMap_mem_rounded_source_iff h t j _).mp hj⟩
  · rintro ⟨hy, hj⟩
    exact ⟨hy, (rounded_inverse_lift h s i hy) ▸ (stageMap_mem_rounded_source_iff h t j _).mpr hj⟩

/-- On that domain the actual rounded-to-rounded transition maps agree pointwise. -/
theorem rounded_overlap_eqOn (h : n ≤ m) (s t : SeamIndex T n) (i j : RoundedIndex) :
    EqOn ((roundedChart (liftIndex h s) i).symm.trans (roundedChart (liftIndex h t) j))
      ((roundedChart s i).symm.trans (roundedChart t j))
      ((roundedChart s i).symm.trans (roundedChart t j)).source := by
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  simp only [OpenPartialHomeomorph.trans_apply]
  rw [← rounded_inverse_lift h s i hy.1]
  exact rounded_apply_lift h t j hy.2

end Poincare4D.ActualExplicitSeam
