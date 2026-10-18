import TubeAssembly

/-! # Anchored normal-tube geometry (DS-001, new scope)

The DS-001 consumer body is frozen at proof HEAD `e4c73edc`. This file starts the remaining
substantive geometry: the anchored chart-level producer that ties the closed normal tubes to
the ORIGINAL prescribed centers `p : ι → M`, normalized to the model center `(1, 0)` in their
own charts. It builds on `LashofTubeAssembly.FlatChartFamily` (imported from the receipt olean
`20261018T115428Z`).

This round: the anchored structure, the center-in-tube lemma and the center-in-disc lemma.
The interior statement (`p i ∈ interior (D i)`) and the relative tube-extension/gluing lemma
are the next steps and are NOT claimed here. -/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace LashofTubeAssembly

/-- **Anchored chart-level geometric output.**  The thin `FlatChartFamily` data plus the
original prescribed centers `p : ι → M`, each lying in its own chart domain and normalized to
the model center `(1, 0)` of that chart.  This is the normal form Codex's guidance asks for:
the derived disc of tube `i` then contains `p i`, so the tube family is tied to the original
bad set rather than to unrelated new discs. -/
structure AnchoredFlatChartFamily (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*)
    extends FlatChartFamily M k ι where
  /-- the original prescribed centers -/
  p : ι → M
  /-- each center lies in its own chart domain -/
  hpU : ∀ i, p i ∈ U i
  /-- the chart sends the center to the model center `(1, 0)` -/
  hcenter : ∀ i, φ i ⟨p i, hpU i⟩ = (1, 0)

namespace AnchoredFlatChartFamily

variable {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}

/-- The consumer contract of the anchored family: the same `ChartFamilyData` bridge as the
unanchored structure (the anchoring only constrains the discs, it adds no consumer field). -/
noncomputable def toChartFamilyData (A : AnchoredFlatChartFamily M k ι) :
    ChartFamilyData M k ι :=
  A.toFlatChartFamily.toChartFamilyData

/-- The original center lies in its tube: the chart sends it to `(1, 0)` and the tube is
exactly the half-space preimage. -/
theorem center_mem_tube (A : AnchoredFlatChartFamily M k ι) (i : ι) : A.p i ∈ A.T i := by
  apply A.hcov i ⟨A.p i, A.hpU i⟩
  rw [A.hcenter i]
  exact show (0 : ℝ) ≤ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)).1 by norm_num

/-- The original center lies in the derived disc (`(1, 0)` is the model center, inside the
closed model disc of radius `1/8`). -/
theorem center_mem_D (A : AnchoredFlatChartFamily M k ι) (i : ι) :
    A.p i ∈ A.toChartFamilyData.D i := by
  change ∃ hx : A.p i ∈ A.T i,
    ((halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i)) ⟨A.p i, hx⟩ :
      ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
  refine ⟨A.center_mem_tube i, ?_⟩
  have hcoord : ((halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i))
      ⟨A.p i, A.center_mem_tube i⟩ : ↥(HalfSpace k)) =
      ⟨((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)), by
        show (0 : ℝ) ≤ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)).1
        norm_num⟩ := by
    apply Subtype.ext
    rw [halfspaceCoordinateOfChart_apply]
    exact A.hcenter i
  rw [hcoord]
  show ((1 - 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 : ℝ) ≤ (1 / 8) ^ 2
  rw [norm_zero]
  norm_num

/-- A small coordinate ball around the model centre lies in the closed model disc. -/
lemma ball_modelCenter_subset_modelDisc (k : ℕ) :
    Metric.ball ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)) (1 / 16) ⊆ modelDisc k := by
  intro z hz
  have hd : dist z ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)) < 1 / 16 := by
    rw [Metric.mem_ball] at hz
    exact hz
  rw [Prod.dist_eq] at hd
  have h1 : dist z.1 1 < 1 / 16 := lt_of_le_of_lt (le_max_left _ _) hd
  have h2 : dist z.2 (0 : EuclideanSpace ℝ (Fin k)) < 1 / 16 :=
    lt_of_le_of_lt (le_max_right _ _) hd
  rw [Real.dist_eq] at h1
  rw [dist_zero_right] at h2
  show (z.1 - 1) ^ 2 + ‖z.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
  have h1' : (z.1 - 1) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    have hsq : |z.1 - 1| ^ 2 = (z.1 - 1) ^ 2 := sq_abs _
    nlinarith [h1, abs_nonneg (z.1 - 1), hsq]
  have h2' : ‖z.2‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    nlinarith [h2, norm_nonneg z.2]
  nlinarith

/-- **The original center is an interior point of the derived disc.**  The coordinate of the
center is the model center `(1,0)`, a small open coordinate ball around it lies in the closed
model disc, and the center is in the interior of the tube, so the coordinate preimage of that
ball is an ambient-open neighbourhood of the center inside the derived disc. -/
theorem center_mem_interior_D (A : AnchoredFlatChartFamily M k ι) (i : ι) :
    A.p i ∈ interior (A.toChartFamilyData.D i) := by
  classical
  set e : ↥(A.T i) ≃ₜ ↥(HalfSpace k) :=
    halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i) with he
  have hpT : A.p i ∈ A.T i := A.center_mem_tube i
  have hcoord : (e ⟨A.p i, hpT⟩ : ↥(HalfSpace k)) =
      ⟨((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)), by
        show (0 : ℝ) ≤ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)).1
        norm_num⟩ := by
    rw [he]
    apply Subtype.ext
    rw [halfspaceCoordinateOfChart_apply]
    exact A.hcenter i
  have hpint : A.p i ∈ interior (A.T i) := by
    rw [mem_interior_of_chart_iff (A.hUopen i) (A.φ i) (A.hTU i) (A.hT i) (A.hcov i)
      ⟨A.p i, hpT⟩]
    have hval := congrArg Subtype.val hcoord
    rw [hval]
    norm_num
  let g : ↥(interior (A.T i)) → ℝ × EuclideanSpace ℝ (Fin k) := fun x =>
    (e ⟨x.1, interior_subset x.2⟩ : ↥(HalfSpace k))
  have hg : Continuous g := by
    have h1 : Continuous (fun x : ↥(interior (A.T i)) =>
        (⟨x.1, interior_subset x.2⟩ : ↥(A.T i))) :=
      Continuous.subtype_mk continuous_subtype_val (fun x => interior_subset x.2)
    exact continuous_subtype_val.comp (e.continuous.comp h1)
  let V : Set ↥(interior (A.T i)) := g ⁻¹' Metric.ball ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)) (1 / 16)
  have hVopen : IsOpen V := Metric.isOpen_ball.preimage hg
  let W : Set M := (fun x : ↥(interior (A.T i)) => (x : M)) '' V
  have hWopen : IsOpen W := isOpen_interior.isOpenMap_subtype_val V hVopen
  have hpW : A.p i ∈ W := by
    refine ⟨⟨A.p i, hpint⟩, ?_, rfl⟩
    have hsub : (⟨A.p i, interior_subset hpint⟩ : ↥(A.T i)) = ⟨A.p i, hpT⟩ := Subtype.ext rfl
    have hgp : g ⟨A.p i, hpint⟩ = (1, 0) := by
      show ((e ⟨A.p i, interior_subset hpint⟩ : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)) = (1, 0)
      rw [hsub]
      exact congrArg Subtype.val hcoord
    change g ⟨A.p i, hpint⟩ ∈
      Metric.ball ((1, 0) : ℝ × EuclideanSpace ℝ (Fin k)) (1 / 16)
    rw [hgp]
    exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)
  have hWD : W ⊆ A.toChartFamilyData.D i := by
    rintro x ⟨y, hyV, rfl⟩
    change ∃ hx : (y : M) ∈ A.T i,
      ((halfspaceCoordinateOfChart (A.φ i) (A.hTU i) (A.hT i) (A.hcov i))
        ⟨(y : M), hx⟩ : ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
    refine ⟨interior_subset y.2, ?_⟩
    have hgoal : ((e ⟨(y : M), interior_subset y.2⟩ : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k :=
      ball_modelCenter_subset_modelDisc k hyV
    rwa [he] at hgoal
  exact mem_interior.mpr ⟨W, hWD, hWopen, hpW⟩

end AnchoredFlatChartFamily

end LashofTubeAssembly
