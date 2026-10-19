import DesignThreadFlat

/-!
# CL-003-COMPACTTHREADFLAT, Delivery A — the compact neighbourhood `K` and flatness in `K`

The original root disk touches the frontier of the core `D.stage e 0`, so it is not an interior flat cell of the
core. Instead, take `K = compactNbhd e δ = e '' cthickening δ (solidTorus 2)`, for a produced radius `δ > 0` with
`cthickening δ (solidTorus 2) ⊆ e.source`:

* `isCompact_compactNbhd`: `cthickening` of a compact set in the proper space `Ambient` is compact, and `e` is
  continuous on it;
* `stage_zero_subset_interior_compactNbhd`: the core lies in the open set `e '' thickening δ ⊆ K`;
* `compactNbhd_subset_target`;
* `threadDisk_flat_compactNbhd`: every selected disk, the root disk included, is an interior flat 2-cell of the
  subtype `K`. The chart is the range-controlled ambient chart `exists_flatChart_subset`, with range inside
  `e '' thickening δ ⊆ K`. `isFlatTwoCell_subtype` shows that its restriction is an open embedding into `K`, by
  preimages of open sets; no inclusion of a closed set is treated as an open embedding;
* **`exists_compact_thread_neighborhood`**: the exact packet terminal, with the radius produced.

Also `threadDisk_null_compactNbhd` and `threadDisk_pairwise_disjoint_compactNbhd` in `K`. Delivery B (the original
compact quotient map and image flatness) is in `DesignCompactThreadFlat.lean`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

/-- A margin around the model torus inside the source. -/
theorem exists_cthickening_subset_source {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X)
    (he : solidTorus 2 ⊆ e.source) : ∃ δ, 0 < δ ∧ cthickening δ (solidTorus 2) ⊆ e.source :=
  (isCompact_solidTorus 2).exists_cthickening_subset_open e.open_source he

/-- **The compact Step 2 domain**: `e '' cthickening δ (solidTorus 2)`. -/
def compactNbhd {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X) (δ : ℝ) : Set X :=
  e '' cthickening δ (solidTorus 2)

theorem isCompact_compactNbhd {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X) {δ : ℝ}
    (hδe : cthickening δ (solidTorus 2) ⊆ e.source) : IsCompact (compactNbhd e δ) :=
  ((isCompact_solidTorus 2).cthickening).image_of_continuousOn (e.continuousOn.mono hδe)

theorem compactNbhd_subset_target {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph Ambient X)
    {δ : ℝ} (hδe : cthickening δ (solidTorus 2) ⊆ e.source) : compactNbhd e δ ⊆ e.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact e.map_source (hδe hp)

/-- A flat cell of `X` inside `K`, by a chart with range in `K`, is a flat cell of the subspace `K`. -/
theorem isFlatTwoCell_subtype {X : Type*} [TopologicalSpace X] {K C : Set X}
    {φ : Poincare4D.BingShrinking.E4 → X} (hφ : IsOpenEmbedding φ)
    (hφC : φ '' (plane ∩ closedBall (0 : Poincare4D.BingShrinking.E4) 1) = C) (hrange : range φ ⊆ K) :
    IsFlatTwoCell {x : K | (x : X) ∈ C} := by
  refine ⟨fun v => ⟨φ v, hrange ⟨v, rfl⟩⟩, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hφ.continuous.subtype_mk _) ?_ ?_
    · intro v w h
      exact hφ.injective (congrArg Subtype.val h)
    · intro U hU
      have h : (fun v => (⟨φ v, hrange ⟨v, rfl⟩⟩ : K)) '' U = Subtype.val ⁻¹' (φ '' U) := by
        ext x
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, hvx⟩
          exact ⟨v, hv, Subtype.ext hvx⟩
      rw [h]
      exact (hφ.isOpenMap U hU).preimage continuous_subtype_val
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      show φ v ∈ C
      rw [← hφC]
      exact ⟨v, hv, rfl⟩
    · intro hx
      have hx' : (x : X) ∈ φ '' (plane ∩ closedBall (0 : Poincare4D.BingShrinking.E4) 1) := by
        rw [hφC]
        exact hx
      obtain ⟨v, hv, hvx⟩ := hx'
      exact ⟨v, hv, Subtype.ext hvx⟩

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source) {δ : ℝ} (hδ : 0 < δ) (hδe : cthickening δ (solidTorus 2) ⊆ e.source)

include hδ hδe

theorem stage_zero_subset_interior_compactNbhd : D.stage e 0 ⊆ interior (compactNbhd e δ) := by
  rw [D.stage_zero_eq e]
  have hopen : IsOpen (e '' thickening δ (solidTorus 2)) :=
    e.isOpen_image_of_subset_source isOpen_thickening ((thickening_subset_cthickening _ _).trans hδe)
  exact (image_mono (self_subset_thickening hδ _)).trans
    (interior_maximal (image_mono (thickening_subset_cthickening _ _)) hopen)

theorem stage_subset_compactNbhd (k : ℕ) : D.stage e k ⊆ compactNbhd e δ :=
  (D.stage_subset_stage_zero e k).trans ((D.stage_zero_subset_interior_compactNbhd e hδ hδe).trans interior_subset)

theorem threadDisk_subset_compactNbhd (i : D.ThreadDiskIndex) : D.threadDisk e i ⊆ compactNbhd e δ :=
  (D.threadDisk_subset_core e i).trans (D.stage_subset_compactNbhd e hδ hδe 0)

omit hδ in
theorem compactSpace_compactNbhd : CompactSpace (compactNbhd e δ) :=
  isCompact_iff_compactSpace.1 (isCompact_compactNbhd e hδe)

include he

/-- **Every selected disk is an interior flat 2-cell of `K`** (the root disk included). -/
theorem threadDisk_flat_compactNbhd (i : D.ThreadDiskIndex) :
    IsFlatTwoCell {x : compactNbhd e δ | (x : X) ∈ D.threadDisk e i} := by
  rcases i with ⟨⟩ | ⟨k, a⟩
  · obtain ⟨φ, hφ, hφC, hrange⟩ := exists_flatChart_subset e isOpen_thickening
      ((thickening_subset_cthickening _ _).trans hδe)
      (inter_subset_right.trans (self_subset_thickening hδ _))
    exact isFlatTwoCell_subtype hφ hφC (hrange.trans (image_mono (thickening_subset_cthickening _ _)))
  · set F := (D.χ (k + 1) a.val).trans e with hF
    have hFs : solidTorus 2 ⊆ F.source := D.χe_source e he (k + 1) a.val
    have hcont : ContinuousOn (D.χ (k + 1) a.val) F.source :=
      (D.χ (k + 1) a.val).continuousOn.mono (by rw [hF, OpenPartialHomeomorph.trans_source]; exact inter_subset_left)
    have hVopen : IsOpen (F.source ∩ D.χ (k + 1) a.val ⁻¹' thickening δ (solidTorus 2)) :=
      hcont.isOpen_inter_preimage F.open_source isOpen_thickening
    obtain ⟨φ, hφ, hφC, hrange⟩ := exists_flatChart_subset F hVopen inter_subset_left
      (fun p hp => ⟨hFs hp.2, self_subset_thickening hδ _ ((D.χ_spec (k + 1) a.val).2 p hp.2)⟩)
    refine isFlatTwoCell_subtype hφ hφC (hrange.trans ?_)
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨D.χ (k + 1) a.val p, thickening_subset_cthickening _ _ hp, rfl⟩

omit hδ hδe in
theorem threadDisk_null_compactNbhd :
    NullFamily (fun i => {x : compactNbhd e δ | (x : X) ∈ D.threadDisk e i}) := by
  intro ε hε
  refine (D.threadDisk_null e he ε hε).subset ?_
  rintro i ⟨x, hx, x', hx', hd⟩
  exact ⟨x, hx, x', hx', hd⟩

omit hδ hδe in
theorem threadDisk_pairwise_disjoint_compactNbhd :
    Pairwise (fun i j : D.ThreadDiskIndex => Disjoint {x : compactNbhd e δ | (x : X) ∈ D.threadDisk e i}
      {x : compactNbhd e δ | (x : X) ∈ D.threadDisk e j}) :=
  fun _ _ hij => Set.disjoint_left.2 fun _ hx hx' =>
    Set.disjoint_left.1 (D.threadDisk_pairwise_disjoint e he hij) hx hx'

end DesignTree

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **CL-003-COMPACTTHREADFLAT, Delivery A.** A compact neighbourhood of the core inside the chart target in which
every selected threading disk, the root disk included, is an interior flat 2-cell. The radius is produced, not
assumed: `K = e '' cthickening δ (solidTorus 2)`. -/
theorem exists_compact_thread_neighborhood :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∀ i : D.ThreadDiskIndex, IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i} := by
  obtain ⟨δ, hδ, hδe⟩ := exists_cthickening_subset_source e he
  exact ⟨compactNbhd e δ, isCompact_compactNbhd e hδe, D.stage_zero_subset_interior_compactNbhd e hδ hδe,
    compactNbhd_subset_target e hδe, fun i => D.threadDisk_flat_compactNbhd e he hδ hδe i⟩

end DesignTree

end Poincare4D.BingShrinking.Whitehead

#print axioms Poincare4D.BingShrinking.Whitehead.isFlatTwoCell_subtype
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.stage_zero_subset_interior_compactNbhd
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_flat_compactNbhd
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_null_compactNbhd
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_compact_thread_neighborhood
