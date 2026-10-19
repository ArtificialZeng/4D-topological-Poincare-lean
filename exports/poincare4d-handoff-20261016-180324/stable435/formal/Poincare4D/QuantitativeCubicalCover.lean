import Poincare4D.ScaledCubicalGrid
import Poincare4D.CubicalFlatCellCover
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Quantitative control of concrete grid cells near a compact set

The mesh and perturbation tolerance are derived from the actual compact chart
preimage and continuity on a larger coordinate ball. No uniform continuity of
the entire noncompact chart is assumed.
-/

noncomputable section

namespace Poincare4D.QuantitativeCubicalCover

open Set Metric Topology
open EuclideanCubeCharts CubicalGrid ScaledCubicalGrid
open CellMoves FlatAvoidance FiniteFlatCellCover

/-- A genuine positive mesh and a genuine positive two-way movement tolerance
make every perturbed grid cell meeting C lie in a prescribed small ball around
its point of intersection with C. -/
theorem exists_mesh_and_movement_control
    {X : Type*} [MetricSpace X] {φ : CubeSpace4 → X} (hφ : IsOpenEmbedding φ)
    {C : Set X} (hC : IsCompact C) (hCφ : C ⊆ range φ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m > 0, ∃ hm : 0 < m, ∃ η > 0,
      ∀ H : X ≃ₜ X,
        (∀ x, dist (H x) x < η) → (∀ x, dist (H.symm x) x < η) →
        ∀ k : GridIndex, ∀ c ∈ C,
          c ∈ H '' (φ '' scaledGridOpen m hm k) →
          H '' (φ '' scaledGridOpen m hm k) ⊆ ball c ρ := by
  have hpre : IsCompact (φ ⁻¹' C) := hφ.isInducing.isCompact_preimage' hC hCφ
  obtain ⟨R, hR, hpreR⟩ := hpre.isBounded.subset_ball_lt 1 (0 : CubeSpace4)
  have hCR : C ⊆ φ '' ball 0 R := by
    intro x hx
    obtain ⟨v, rfl⟩ := hCφ hx
    exact ⟨v, hpreR hx, rfl⟩
  obtain ⟨η₀, hη₀, hmargin⟩ := hC.exists_thickening_subset_open
    (hφ.isOpenMap _ isOpen_ball) hCR
  have huc := (isCompact_closedBall (0 : CubeSpace4) (R + 1)).uniformContinuousOn_of_continuous
    hφ.continuous.continuousOn
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc (ρ / 2) (by positivity)
  let m : ℝ := min 1 δ
  have hm : 0 < m := lt_min zero_lt_one hδ
  let η : ℝ := min η₀ (ρ / 8)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨m, hm, hm, η, hη, ?_⟩
  intro H hH hinv k c hc hhit z hz
  obtain ⟨u, ⟨y, hy, rfl⟩, hyc⟩ := hhit
  obtain ⟨v, ⟨q, hq, rfl⟩, hqz⟩ := hz
  have hcy : H.symm c = φ y := by rw [← hyc, H.symm_apply_apply]
  have hyimage : φ y ∈ φ '' ball 0 R := by
    rw [← hcy]
    exact hmargin (mem_thickening_iff.mpr
      ⟨c, hc, (hinv c).trans_le (min_le_left _ _)⟩)
  obtain ⟨y', hy', heq⟩ := hyimage
  have hyy : y' = y := hφ.injective heq
  have hyR : ‖y‖ < R := mem_ball_zero_iff.mp (hyy ▸ hy')
  have hqy : dist q y < m := dist_lt_mesh_of_mem_scaledGridOpen m hm k hq hy
  have hyball : y ∈ closedBall (0 : CubeSpace4) (R + 1) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hqball : q ∈ closedBall (0 : CubeSpace4) (R + 1) := by
    apply mem_closedBall_zero_iff.mpr
    have hn : ‖q‖ ≤ dist q y + ‖y‖ := by
      simpa only [sub_add_cancel, ← dist_eq_norm] using norm_add_le (q - y) y
    have hm1 : m ≤ 1 := min_le_left _ _
    linarith
  have hφdist : dist (φ q) (φ y) < ρ / 2 :=
    hcontrol q hqball y hyball (hqy.trans_le (min_le_right _ _))
  rw [← hqz]
  change dist (H (φ q)) c < ρ
  rw [← hyc]
  calc
    dist (H (φ q)) (H (φ y)) ≤ dist (H (φ q)) (φ q) + dist (φ q) (H (φ y)) :=
      dist_triangle _ _ _
    _ ≤ dist (H (φ q)) (φ q) + (dist (φ q) (φ y) + dist (φ y) (H (φ y))) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < η + (ρ / 2 + η) := add_lt_add (hH (φ q))
      (add_lt_add hφdist (by simpa only [dist_comm] using hH (φ y)))
    _ < ρ := by
      have hηρ : η ≤ ρ / 8 := min_le_right _ _
      linarith

/-- Concrete mesh selection and actual supported perturbation give arbitrarily
small, genuinely disjoint flat closed cells refining any prescribed open cover
of C. Each final cell retains the full Euclidean chart and has boundary missing
all of A. -/
theorem exists_finite_disjoint_small_flat_cell_cover_refining
    {X α : Type*} [MetricSpace X] [CompactSpace X]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C) (hCA : C ⊆ A)
    {φ : CubeSpace4 → X} (hφ : IsOpenEmbedding φ) (hCφ : C ⊆ range φ)
    (V : α → Set X) (hV : ∀ a, IsOpen (V a)) (hCV : C ⊆ ⋃ a, V a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ ξ : Fin n → EuclideanCubeCharts.E4 → X,
      (∀ i, IsOpenEmbedding (ξ i)) ∧ C ⊆ ⋃ i, ξ i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (ξ i '' closedBall 0 1) (ξ j '' closedBall 0 1)) ∧
      (∀ i, Disjoint A (ξ i '' sphere 0 1)) ∧
      (∀ i, diam (ξ i '' closedBall 0 1) < ε) ∧
      ∀ i, ∃ a, ξ i '' closedBall 0 1 ⊆ V a := by
  classical
  obtain ⟨ℓ, hℓ, hLeb⟩ := lebesgue_number_lemma_of_metric hC hV hCV
  let ρ : ℝ := min (ℓ / 2) (ε / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨m, -, hm, η, hη, hcontrol⟩ := exists_mesh_and_movement_control hφ hC hCφ hρ
  let B : Set X := φ '' scaledGridSkeleton m hm
  have hB : IsNowhereDense B := hφ.isInducing.isNowhereDense_image
    (isNowhereDense_scaledGridSkeleton m hm)
  obtain ⟨H, hHfix, hHavoid, hHsmall, hHinv⟩ := exists_small_avoidance_of_flat_sigmaCompact
    hA hflat hB hφ.isOpen_range (image_subset_range φ _) hη
  let θ : GridIndex → EuclideanCubeCharts.E4 → X := fun k => H ∘ φ ∘ scaledGridChart m hm k
  have hθ (k : GridIndex) : IsOpenEmbedding (θ k) :=
    H.isOpenEmbedding.comp (hφ.comp (scaledGridChart m hm k).isOpenEmbedding)
  have hθimage (k : GridIndex) : θ k '' ball 0 1 = H '' (φ '' scaledGridOpen m hm k) := by
    change (H ∘ (φ ∘ scaledGridChart m hm k)) '' ball 0 1 = _
    rw [image_comp, image_comp]
    rfl
  have hcover : C ⊆ ⋃ k, θ k '' ball 0 1 := by
    intro x hx
    have hnot : H.symm x ∉ B := by
      intro hzB
      exact disjoint_left.mp hHavoid
        ⟨H.symm x, hzB, H.apply_symm_apply x⟩ (hCA hx)
    have hzin : H.symm x ∈ range φ := mapsTo_region_of_fixing_complement H.symm
      (inverse_fixes_complement H hHfix) (hCφ hx)
    obtain ⟨z, hz⟩ := hzin
    have hznot : z ∉ scaledGridSkeleton m hm := fun hzS => hnot ⟨z, hzS, hz⟩
    obtain ⟨k, hzk⟩ := mem_iUnion.mp (compl_scaledGridSkeleton_subset_iUnion m hm hznot)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [hθimage]
    exact ⟨φ z, ⟨z, hzk, rfl⟩, by rw [hz, H.apply_symm_apply]⟩
  have hdisj : Pairwise (fun k l => Disjoint (θ k '' ball 0 1) (θ l '' ball 0 1)) := by
    intro k l hkl
    rw [hθimage, hθimage]
    exact disjoint_image_of_injective H.injective
      (disjoint_image_of_injective hφ.injective (pairwise_disjoint_scaledGridOpen m hm hkl))
  let I : Type := {k : GridIndex // (C ∩ θ k '' ball 0 1).Nonempty}
  have hcoverI : C ⊆ ⋃ i : I, θ i.1 '' ball 0 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨k, x, hx, hk⟩, hk⟩
  choose c hc hcin using fun i : I => i.property
  have hball (i : I) : θ i.1 '' ball 0 1 ⊆ ball (c i) ρ := by
    have hhit := hcin i
    rw [hθimage] at hhit ⊢
    exact hcontrol H hHsmall hHinv i.1 (c i) (hc i) hhit
  choose a ha using fun i : I => hLeb (c i) (hc i)
  have hVin (i : I) : θ i.1 '' ball 0 1 ⊆ V (a i) :=
    (hball i).trans ((ball_subset_ball (by
      have hρℓ : ρ ≤ ℓ / 2 := min_le_left _ _
      linarith)).trans (ha i))
  obtain ⟨s, hscover⟩ := hC.elim_finite_subcover
    (fun i : I => θ i.1 '' ball 0 1)
    (fun i => (hθ i.1).isOpenMap _ isOpen_ball) hcoverI
  let θs : ↥s → EuclideanCubeCharts.E4 → X := fun i => θ i.1.1
  have hcoverS : C ⊆ ⋃ i : ↥s, θs i '' ball 0 1 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hscover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  have hdisjS : Pairwise (fun i j : ↥s =>
      Disjoint (θs i '' ball 0 1) (θs j '' ball 0 1)) := by
    intro i j hij
    exact hdisj (fun h => hij (Subtype.ext (Subtype.ext h)))
  obtain ⟨ξ, hξ, hξcover, hξdisj, hξsmall, hξbd⟩ :=
    exists_disjoint_flat_cells_of_disjoint_interiors hA hflat hC θs
      (fun i => hθ i.1.1) hcoverS hdisjS
  have hξdiam (i : ↥s) : diam (ξ i '' closedBall 0 1) < ε := by
    have hb : ξ i '' closedBall 0 1 ⊆ closedBall (c i.1) ρ :=
      (hξsmall i).trans ((hball i.1).trans ball_subset_closedBall)
    have hd := diam_le_of_subset_closedBall hρ.le hb
    have hρε : ρ ≤ ε / 4 := min_le_right _ _
    linarith
  let e : ↥s ≃ Fin (Fintype.card ↥s) := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun i => ξ (e.symm i), fun i => hξ _, ?_, ?_,
    (fun i => hξbd _), (fun i => hξdiam _), ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hξcover hx)
    exact mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  · intro i j hij
    exact hξdisj (fun h => hij (e.symm.injective h))
  · intro i
    exact ⟨a (e.symm i).1, (hξsmall _).trans (hVin _)⟩

/-- The full quantitative result on the standard S4. Nowhere density selects
a puncture outside the closure of A; the concrete chart is constructed here.
The final closed cells refine any requested open cover of C. -/
theorem exists_finite_disjoint_small_flat_cell_cover_sphere4_refining
    {α : Type*} {A C : Set CubicalFlatCellCover.S4}
    (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hN : IsNowhereDense A) (hC : IsCompact C) (hCA : C ⊆ A)
    (V : α → Set CubicalFlatCellCover.S4) (hV : ∀ a, IsOpen (V a))
    (hCV : C ⊆ ⋃ a, V a) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ ξ : Fin n → EuclideanCubeCharts.E4 → CubicalFlatCellCover.S4,
      (∀ i, IsOpenEmbedding (ξ i)) ∧ C ⊆ ⋃ i, ξ i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (ξ i '' closedBall 0 1) (ξ j '' closedBall 0 1)) ∧
      (∀ i, Disjoint A (ξ i '' sphere 0 1)) ∧
      (∀ i, diam (ξ i '' closedBall 0 1) < ε) ∧
      ∀ i, ∃ a, ξ i '' closedBall 0 1 ⊆ V a := by
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 5))).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  let q₀ : CubicalFlatCellCover.S4 := ⟨v, hv⟩
  have hproper : closure A ≠ univ := by
    intro heq
    have hnd := hN
    change interior (closure A) = ∅ at hnd
    rw [heq, interior_univ] at hnd
    exact (show (univ : Set CubicalFlatCellCover.S4).Nonempty from ⟨q₀, mem_univ _⟩).ne_empty hnd
  obtain ⟨q, hq⟩ := nonempty_compl.mpr hproper
  let e := DifferentialGeometry.Topology.sphereComplSingletonHomeomorph q
  let L : EuclideanCubeCharts.E4 ≃L[ℝ] CubeSpace4 := EuclideanSpace.equiv (Fin 4) ℝ
  let φ : CubeSpace4 → CubicalFlatCellCover.S4 := (Subtype.val ∘ e.symm) ∘ L.symm
  have hφ : IsOpenEmbedding φ :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).comp
      L.symm.toHomeomorph.isOpenEmbedding
  have hrange : range φ = {q}ᶜ := by
    dsimp only [φ]
    rw [range_comp, L.symm.surjective.range_eq, image_univ,
      range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hCφ : C ⊆ range φ := by
    rw [hrange]
    intro x hx hxq
    have heq : x = q := mem_singleton_iff.mp hxq
    exact hq (heq ▸ subset_closure (hCA hx))
  exact exists_finite_disjoint_small_flat_cell_cover_refining
    hA hflat hC hCA hφ hCφ V hV hCV hε

/-- Arbitrarily tiny actual disjoint flat closed-cell covers inside a prescribed
open neighborhood, with all boundaries avoiding the whole sigma-compact obstacle. -/
theorem exists_finite_disjoint_small_flat_cell_cover_sphere4
    {A C U : Set CubicalFlatCellCover.S4}
    (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hN : IsNowhereDense A) (hC : IsCompact C) (hCA : C ⊆ A)
    (hU : IsOpen U) (hCU : C ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ ξ : Fin n → EuclideanCubeCharts.E4 → CubicalFlatCellCover.S4,
      (∀ i, IsOpenEmbedding (ξ i)) ∧ C ⊆ ⋃ i, ξ i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (ξ i '' closedBall 0 1) (ξ j '' closedBall 0 1)) ∧
      (∀ i, Disjoint A (ξ i '' sphere 0 1)) ∧
      (∀ i, diam (ξ i '' closedBall 0 1) < ε) ∧
      ∀ i, ξ i '' closedBall 0 1 ⊆ U := by
  have hcover : C ⊆ ⋃ (_ : Unit), U := by simpa only [iUnion_const] using hCU
  obtain ⟨n, ξ, hξ, hcoverξ, hdisj, hbd, hdiam, hrefine⟩ :=
    exists_finite_disjoint_small_flat_cell_cover_sphere4_refining
      hA hflat hN hC hCA (fun _ : Unit => U) (fun _ => hU) hcover hε
  exact ⟨n, ξ, hξ, hcoverξ, hdisj, hbd, hdiam, fun i => (hrefine i).choose_spec⟩

end Poincare4D.QuantitativeCubicalCover
