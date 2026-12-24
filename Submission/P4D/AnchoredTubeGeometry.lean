import Submission.P4D.Port436
import Submission.P4D.TubeAssembly
import Submission.P4D.DS003CorridorsReview
import Submission.P4D.DifferentialGeometry.Topology.ClosedCover
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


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

/-- **Locally finite closed-cover gluing.**  Generalizes
`homeomorph_of_closed_cover_exact_overlap` from two pieces to a locally finite closed cover:
if `T : ι → Set X` and `R : ι → Set Y` are locally finite closed covers, `φ i : T i ≃ₜ R i`,
the charts agree pairwise on the intersections, and each chart maps `T i ∩ T j` **exactly
onto** `R i ∩ R j`, then the pasted map `X → Y` is a homeomorphism.  This is the assembly tool
for the countable normal-tube construction: the pieces are locally finite, consecutive pieces
overlap in collars, and the coordinates agree there. -/
theorem homeomorph_of_locallyFinite_cover_glue
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {T : ι → Set X} {R : ι → Set Y}
    (hTclosed : ∀ i, IsClosed (T i)) (hTlf : LocallyFinite T) (hTX : ⋃ i, T i = univ)
    (hRclosed : ∀ i, IsClosed (R i)) (hRlf : LocallyFinite R) (hRY : ⋃ i, R i = univ)
    (φ : ∀ i, ↥(T i) ≃ₜ ↥(R i))
    (hagree : ∀ (i j : ι) (x : ↥(T i ∩ T j)),
      ((φ i ⟨x.1, x.2.1⟩ : Y) = (φ j ⟨x.1, x.2.2⟩ : Y)))
    (hover : ∀ i j,
      (fun x : ↥(T i ∩ T j) => (φ i ⟨x.1, x.2.1⟩ : Y)) '' univ = R i ∩ R j) :
    ∃ Φ : X ≃ₜ Y, ∀ (i : ι) (x : X) (hx : x ∈ T i), (Φ x : Y) = (φ i ⟨x, hx⟩ : Y) := by
  -- inverse compatibility on the target overlaps, derived from the exact-overlap condition
  have he' : ∀ (i j : ι) (y : Y) (hyi : y ∈ R i) (hyj : y ∈ R j),
      ((φ i).symm ⟨y, hyi⟩ : X) = (φ j).symm ⟨y, hyj⟩ := by
    intro i j y hyi hyj
    have hy : y ∈ R i ∩ R j := ⟨hyi, hyj⟩
    have hpre : y ∈ (fun c : ↥(T i ∩ T j) => (φ i ⟨c.1, c.2.1⟩ : Y)) '' univ := by
      rw [hover i j]; exact hy
    obtain ⟨c, -, hc⟩ := hpre
    have hsubi : (φ i ⟨c.1, c.2.1⟩ : ↥(R i)) = ⟨y, hyi⟩ := Subtype.ext hc
    have hsubj : (φ j ⟨c.1, c.2.2⟩ : ↥(R j)) = ⟨y, hyj⟩ := by
      apply Subtype.ext
      rw [← hagree i j c]
      exact hc
    have h1 : ((φ i).symm ⟨y, hyi⟩ : X) = c.1 := by
      rw [← hsubi, (φ i).symm_apply_apply]
    have h2 : ((φ j).symm ⟨y, hyj⟩ : X) = c.1 := by
      rw [← hsubj, (φ j).symm_apply_apply]
    rw [h1, h2]
  -- forward compatibility in the shape required by the existing theorem
  have he : ∀ (i j : ι) (x : X) (hxi : x ∈ T i) (hxj : x ∈ T j),
      (φ i ⟨x, hxi⟩ : Y) = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    exact hagree i j ⟨x, ⟨hxi, hxj⟩⟩
  let Φ : X ≃ₜ Y := Homeomorph.liftClosedCover T R φ he he' hTX hTclosed hTlf hRY hRclosed hRlf
  refine ⟨Φ, ?_⟩
  intro i x hx
  have := Homeomorph.liftClosedCover_coe (S := T) (T := R) (e := φ) (he := he) (he' := he')
    (hS := hTX) (hSc := hTclosed) (hSf := hTlf) (hT := hRY) (hTc := hRclosed) (hTf := hRlf)
    (⟨x, hx⟩ : ↥(T i))
  simpa using this

/-- **Closed-cover gluing of homeomorphisms with exact overlap.**  Let `X = T₁ ∪ T₂` with
`T₁, T₂` closed and `Y = R₁ ∪ R₂` with `R₁, R₂` closed.  If `f : T₁ ≃ₜ R₁` and `g : T₂ ≃ₜ R₂`
agree on `C = T₁ ∩ T₂` and map `C` **exactly onto** `R₁ ∩ R₂`, then the pasted map `X → Y` is a
homeomorphism.

This is the correct replacement for the naive "agree on the intersection" gluing (which is
false: two half-lines charted onto `[0, ∞)` agreeing at `0` paste to `|x|`).  The exact-overlap
condition is what the tube assembly must supply: the two chart pieces overlap in a collar and
their coordinates agree there. -/
theorem homeomorph_of_closed_cover_exact_overlap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T₁ T₂ : Set X} {R₁ R₂ : Set Y}
    (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (hTX : T₁ ∪ T₂ = univ)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hRY : R₁ ∪ R₂ = univ)
    (f : ↥T₁ ≃ₜ ↥R₁) (g : ↥T₂ ≃ₜ ↥R₂)
    (hagree : ∀ c : ↥(T₁ ∩ T₂), (f ⟨c.1, c.2.1⟩ : Y) = (g ⟨c.1, c.2.2⟩ : Y))
    (hmap₁ : (fun c : ↥(T₁ ∩ T₂) => (f ⟨c.1, c.2.1⟩ : Y)) '' univ = R₁ ∩ R₂)
    (hmap₂ : (fun c : ↥(T₁ ∩ T₂) => (g ⟨c.1, c.2.2⟩ : Y)) '' univ = R₁ ∩ R₂) :
    ∃ Φ : X ≃ₜ Y,
      (∀ x (hx : x ∈ T₁), (Φ x : Y) = (f ⟨x, hx⟩ : Y)) ∧
      (∀ x (hx : x ∈ T₂), (Φ x : Y) = (g ⟨x, hx⟩ : Y)) := by
  classical
  have hT₂mem : ∀ x : X, x ∉ T₁ → x ∈ T₂ := by
    intro x hx
    have h : x ∈ T₁ ∪ T₂ := by rw [hTX]; exact Set.mem_univ x
    rcases h with h | h
    · exact absurd h hx
    · exact h
  let Φ : X → Y := fun x => if hx : x ∈ T₁ then (f ⟨x, hx⟩ : Y) else (g ⟨x, hT₂mem x hx⟩ : Y)
  have hΦ₁ : ∀ x (hx : x ∈ T₁), Φ x = (f ⟨x, hx⟩ : Y) := by
    intro x hx; simp only [Φ]; exact dif_pos hx
  have hΦ₂ : ∀ x (hx : x ∈ T₂), Φ x = (g ⟨x, hx⟩ : Y) := by
    intro x hx
    by_cases hx₁ : x ∈ T₁
    · have hmem : x ∈ T₁ ∩ T₂ := ⟨hx₁, hx⟩
      rw [hΦ₁ x hx₁]
      exact hagree ⟨x, hmem⟩
    · simp only [Φ]; exact dif_neg hx₁
  have hcont : Continuous Φ := by
    have h1 : ContinuousOn Φ T₁ := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun x : ↥T₁ => Φ x.1)
      have hfun : (fun x : ↥T₁ => Φ x.1) = fun x : ↥T₁ => (f x : Y) := by
        funext x
        simpa using hΦ₁ x.1 x.2
      rw [hfun]
      exact continuous_subtype_val.comp f.continuous
    have h2 : ContinuousOn Φ T₂ := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun x : ↥T₂ => Φ x.1)
      have hfun : (fun x : ↥T₂ => Φ x.1) = fun x : ↥T₂ => (g x : Y) := by
        funext x
        simpa using hΦ₂ x.1 x.2
      rw [hfun]
      exact continuous_subtype_val.comp g.continuous
    have h := ContinuousOn.union_of_isClosed h1 h2 hT₁ hT₂
    rwa [hTX, continuousOn_univ] at h
  have hinj : Function.Injective Φ := by
    intro x y hxy
    by_cases hx : x ∈ T₁
    · by_cases hy : y ∈ T₁
      · have h1 : (f ⟨x, hx⟩ : Y) = (f ⟨y, hy⟩ : Y) := by
          rw [← hΦ₁ x hx, ← hΦ₁ y hy]; exact hxy
        have hsub : (⟨x, hx⟩ : ↥T₁) = ⟨y, hy⟩ := by
          apply f.injective
          exact Subtype.ext h1
        exact congrArg Subtype.val hsub
      · have hy₂ : y ∈ T₂ := hT₂mem y hy
        have hfg : (f ⟨x, hx⟩ : Y) = (g ⟨y, hy₂⟩ : Y) := by
          rw [← hΦ₁ x hx, ← hΦ₂ y hy₂]; exact hxy
        have hxm : (f ⟨x, hx⟩ : Y) ∈ R₁ ∩ R₂ :=
          ⟨(f ⟨x, hx⟩).2, Eq.mp (congrArg (fun z : Y => z ∈ R₂) hfg.symm) (g ⟨y, hy₂⟩).2⟩
        have hpre : (f ⟨x, hx⟩ : Y) ∈
            (fun c : ↥(T₁ ∩ T₂) => (f ⟨c.1, c.2.1⟩ : Y)) '' univ := by
          rw [hmap₁]; exact hxm
        obtain ⟨c, -, hc⟩ := hpre
        have hceq : (⟨c.1, c.2.1⟩ : ↥T₁) = ⟨x, hx⟩ := by
          apply f.injective
          exact Subtype.ext hc
        have hxeq : x = c.1 := (congrArg Subtype.val hceq).symm
        have hxT₂ : x ∈ T₂ := Eq.mpr (congrArg (fun z => z ∈ T₂) hxeq) c.2.2
        have hxC : x ∈ T₁ ∩ T₂ := ⟨hx, hxT₂⟩
        have hgx : (g ⟨x, hxT₂⟩ : Y) = (f ⟨x, hx⟩ : Y) := (hagree ⟨x, hxC⟩).symm
        have hgy : (g ⟨y, hy₂⟩ : Y) = (g ⟨x, hxT₂⟩ : Y) := hfg.symm.trans hgx.symm
        have hyx : y = x := congrArg Subtype.val (g.injective (Subtype.ext hgy))
        exact hyx.symm
    · have hx₂ : x ∈ T₂ := hT₂mem x hx
      by_cases hy : y ∈ T₁
      · have hfg : (g ⟨x, hx₂⟩ : Y) = (f ⟨y, hy⟩ : Y) := by
          rw [← hΦ₂ x hx₂, ← hΦ₁ y hy]; exact hxy
        have hxm : (g ⟨x, hx₂⟩ : Y) ∈ R₁ ∩ R₂ :=
          ⟨Eq.mp (congrArg (fun z : Y => z ∈ R₁) hfg.symm) (f ⟨y, hy⟩).2, (g ⟨x, hx₂⟩).2⟩
        have hpre : (g ⟨x, hx₂⟩ : Y) ∈
            (fun c : ↥(T₁ ∩ T₂) => (g ⟨c.1, c.2.2⟩ : Y)) '' univ := by
          rw [hmap₂]; exact hxm
        obtain ⟨c, -, hc⟩ := hpre
        have hceq : (⟨c.1, c.2.2⟩ : ↥T₂) = ⟨x, hx₂⟩ := by
          apply g.injective
          exact Subtype.ext hc
        have hxeq : x = c.1 := (congrArg Subtype.val hceq).symm
        have hxT₁ : x ∈ T₁ := Eq.mpr (congrArg (fun z => z ∈ T₁) hxeq) c.2.1
        exact absurd hxT₁ hx
      · have hy₂ : y ∈ T₂ := hT₂mem y hy
        have h1 : (g ⟨x, hx₂⟩ : Y) = (g ⟨y, hy₂⟩ : Y) := by
          rw [← hΦ₂ x hx₂, ← hΦ₂ y hy₂]; exact hxy
        have hsub : (⟨x, hx₂⟩ : ↥T₂) = ⟨y, hy₂⟩ := by
          apply g.injective
          exact Subtype.ext h1
        exact congrArg Subtype.val hsub
  have hsurj : Function.Surjective Φ := by
    intro y
    by_cases hy : y ∈ R₁
    · obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
      refine ⟨x.1, ?_⟩
      rw [hΦ₁ x.1 x.2]
      exact congrArg Subtype.val hx
    · have hy₂ : y ∈ R₂ := by
        have h : y ∈ R₁ ∪ R₂ := by rw [hRY]; exact Set.mem_univ y
        rcases h with h | h
        · exact absurd h hy
        · exact h
      obtain ⟨x, hx⟩ := g.surjective ⟨y, hy₂⟩
      refine ⟨x.1, ?_⟩
      rw [hΦ₂ x.1 x.2]
      exact congrArg Subtype.val hx
  have hclosedmap : IsClosedMap Φ := by
    intro C hC
    have h1 : IsClosed ((fun x : ↥T₁ => (f x : Y)) '' (Subtype.val ⁻¹' C : Set ↥T₁)) := by
      have hc₁ : IsClosed (f '' (Subtype.val ⁻¹' C : Set ↥T₁)) :=
        f.isClosedMap _ (hC.preimage continuous_subtype_val)
      have h := hR₁.isClosedEmbedding_subtypeVal.isClosedMap _ hc₁
      simpa only [Set.image_image] using h
    have h2 : IsClosed ((fun x : ↥T₂ => (g x : Y)) '' (Subtype.val ⁻¹' C : Set ↥T₂)) := by
      have hc₂ : IsClosed (g '' (Subtype.val ⁻¹' C : Set ↥T₂)) :=
        g.isClosedMap _ (hC.preimage continuous_subtype_val)
      have h := hR₂.isClosedEmbedding_subtypeVal.isClosedMap _ hc₂
      simpa only [Set.image_image] using h
    have himg : Φ '' C = (fun x : ↥T₁ => (f x : Y)) '' (Subtype.val ⁻¹' C) ∪
        (fun x : ↥T₂ => (g x : Y)) '' (Subtype.val ⁻¹' C) := by
      ext y; constructor
      · rintro ⟨x, hxC, rfl⟩
        by_cases hx : x ∈ T₁
        · left; exact ⟨⟨x, hx⟩, hxC, (hΦ₁ x hx).symm⟩
        · right; exact ⟨⟨x, hT₂mem x hx⟩, hxC, (hΦ₂ x (hT₂mem x hx)).symm⟩
      · rintro (⟨a, haC, ha⟩ | ⟨a, haC, ha⟩)
        · exact ⟨a.1, haC, (hΦ₁ a.1 a.2).trans ha⟩
        · exact ⟨a.1, haC, (hΦ₂ a.1 a.2).trans ha⟩
    rw [himg]
    exact h1.union h2
  have hiso : IsHomeomorph Φ :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨hcont, hclosedmap, hinj, hsurj⟩
  refine ⟨hiso.homeomorph Φ, ?_, ?_⟩
  · intro x hx; exact hΦ₁ x hx
  · intro x hx; exact hΦ₂ x hx

/-- The capped half-space region `{p : H | p.1 ≤ 1}`: the target region of the "first half" of a
tube piece.  Together with the full half-space it covers `H` and their intersection is the
collar `{0 ≤ p.1 ≤ 1}`. -/
def capRegion (k : ℕ) : Set ↥(HalfSpace k) := {p | ((p : ℝ × EuclideanSpace ℝ (Fin k))).1 ≤ 1}

lemma capRegion_closed (k : ℕ) : IsClosed (capRegion k) := by
  have h : Continuous (fun p : ↥(HalfSpace k) => ((p : ℝ × EuclideanSpace ℝ (Fin k))).1) :=
    continuous_fst.comp continuous_subtype_val
  exact isClosed_le h continuous_const

/-- **Tube extension across a collar.**  If `X = T₁ ∪ T₂` is a closed cover, `T₁` is charted
onto the capped half-space, `T₂` onto the full half-space, and the two charts agree on the
overlap and map it exactly onto the capped region (the collar), then `X` is homeomorphic to the
half-space.  This is the exact-overlap gluing lemma instantiated for the target regions of the
relative tube extension: a capped piece extended by a full half-space piece. -/
theorem exists_homeomorph_of_cap_cover
    {X : Type*} [TopologicalSpace X] {k : ℕ}
    {T₁ T₂ : Set X} (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (hTX : T₁ ∪ T₂ = univ)
    (f : ↥T₁ ≃ₜ ↥(capRegion k)) (g : ↥T₂ ≃ₜ ↥(HalfSpace k))
    (hagree : ∀ c : ↥(T₁ ∩ T₂),
      (f ⟨c.1, c.2.1⟩ : ↥(HalfSpace k)) = (g ⟨c.1, c.2.2⟩ : ↥(HalfSpace k)))
    (hmap₁ : (fun c : ↥(T₁ ∩ T₂) => (f ⟨c.1, c.2.1⟩ : ↥(HalfSpace k))) '' univ = capRegion k)
    (hmap₂ : (fun c : ↥(T₁ ∩ T₂) => (g ⟨c.1, c.2.2⟩ : ↥(HalfSpace k))) '' univ = capRegion k) :
    ∃ Φ : X ≃ₜ ↥(HalfSpace k),
      (∀ x (hx : x ∈ T₁), (Φ x : ↥(HalfSpace k)) = (f ⟨x, hx⟩ : ↥(HalfSpace k))) ∧
      (∀ x (hx : x ∈ T₂), (Φ x : ↥(HalfSpace k)) = (g ⟨x, hx⟩ : ↥(HalfSpace k))) := by
  have hR : IsClosed (capRegion k) := capRegion_closed k
  have hRY : capRegion k ∪ (univ : Set ↥(HalfSpace k)) = univ := Set.union_univ _
  let g' : ↥T₂ ≃ₜ ↥(univ : Set ↥(HalfSpace k)) :=
    g.trans (Homeomorph.Set.univ ↥(HalfSpace k)).symm
  have hagree' : ∀ c : ↥(T₁ ∩ T₂),
      (f ⟨c.1, c.2.1⟩ : ↥(HalfSpace k)) = (g' ⟨c.1, c.2.2⟩ : ↥(HalfSpace k)) := by
    intro c
    simpa [g'] using hagree c
  obtain ⟨Φ, hΦ⟩ := homeomorph_of_closed_cover_exact_overlap
    (Y := ↥(HalfSpace k)) (R₁ := capRegion k) (R₂ := univ)
    hT₁ hT₂ hTX hR isClosed_univ hRY f g' hagree'
    (by rw [Set.inter_univ]; exact hmap₁)
    (by rw [Set.inter_univ]; simpa [g'] using hmap₂)
  refine ⟨Φ, hΦ.1, ?_⟩
  intro x hx
  simpa [g'] using hΦ.2 x hx

/-- Any tube family chosen inside open corridors with pairwise disjoint closures inherits the
disjointness and local finiteness required by `FlatChartFamily`.  This is how DS-003's corridor
theorem discharges those two fields of the tube data in the producer pipeline. -/
theorem tubeFamily_disjoint_and_locallyFinite_of_corridors
    {M : Type*} [TopologicalSpace M] {ι : Type*}
    (U T : ι → Set M) (hUlf : LocallyFinite U) (hTU : ∀ i, T i ⊆ U i)
    (hUdisj : ∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) :
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ LocallyFinite T := by
  constructor
  · intro i j hij
    exact (hUdisj i j hij).mono (fun x hx => subset_closure (hTU i hx))
      (fun x hx => subset_closure (hTU j hx))
  · exact hUlf.subset hTU

/-- **Corridor-controlled tube family.**  From an already disjoint locally finite closed family
(the ray images) and prescribed open neighborhoods, DS-003 produces open corridors `U` with
pairwise disjoint closures and local finiteness, and *any* family of tubes `T i ⊆ U i` then has
the disjointness and local finiteness required by `FlatChartFamily`.  This is the exact
interface between the DS-003 corridor producer and the DS-001 tube data; it does not supply
the tube charts (that is the remaining geometric input). -/
theorem exists_corridor_controlled_tube_family
    {M : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] {ι : Type*}
    (S W : ι → Set M) (hS : ∀ i, IsClosed (S i)) (hLF : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, S i ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U ∧
      ∀ T : ι → Set M, (∀ i, T i ⊆ U i) →
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ LocallyFinite T := by
  obtain ⟨U, hUo, hSU, hUcl, hUdisj, hUlf⟩ :=
    DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings S W hS hLF hdisj hW hSW
  exact ⟨U, hUo, hSU, hUcl, hUdisj, hUlf,
    fun T hTU => tubeFamily_disjoint_and_locallyFinite_of_corridors U T hUlf hTU hUdisj⟩

/-- **The exact geometric output for one normal tube.**  An open chart domain `U` around the
ray, a chart `φ : U ≃ₜ ℝ × ℝ^k` whose half-space preimage is the closed tube `T` (closed in
the original `M`), plus the original center `p`, in `U`, normalized to `(1,0)`.  This is the
per-tube contract that the locally flat ray data must supply; all downstream structure
(`TubeChart`, the consumer isotopies, the anchored disc lemmas) is derived from it. -/
structure RayTubeChart (M : Type*) [TopologicalSpace M] (k : ℕ) where
  U : Set M
  hUopen : IsOpen U
  φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))
  T : Set M
  hTU : T ⊆ U
  hTclosed : IsClosed T
  hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k
  hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T
  p : M
  hpU : p ∈ U
  hcenter : φ ⟨p, hpU⟩ = (1, 0)

namespace RayTubeChart

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-- The single-tube thin geometric output (the `FlatChartFamily` with `Unit` index). -/
noncomputable def toFlatChartFamily (C : RayTubeChart M k) : FlatChartFamily M k Unit where
  U := fun _ => C.U
  hUopen := fun _ => C.hUopen
  φ := fun _ => C.φ
  T := fun _ => C.T
  hTU := fun _ => C.hTU
  hTclosed := fun _ => C.hTclosed
  hT := fun _ => C.hT
  hcov := fun _ => C.hcov
  hdisj := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  hUlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩

/-- The anchored single-tube output. -/
noncomputable def toAnchoredFlatChartFamily (C : RayTubeChart M k) :
    AnchoredFlatChartFamily M k Unit :=
  { C.toFlatChartFamily with
    p := fun _ => C.p
    hpU := fun _ => C.hpU
    hcenter := fun _ => C.hcenter }

/-- The consumer contract of the single tube. -/
noncomputable def toChartFamilyData (C : RayTubeChart M k) : ChartFamilyData M k Unit :=
  C.toAnchoredFlatChartFamily.toChartFamilyData

/-- The per-tube chart object consumed by the p. 309 chain. -/
noncomputable def toTubeChart (C : RayTubeChart M k) : TubeChart M k :=
  C.toChartFamilyData.toProducer.chart ()

/-- The original center lies in the tube. -/
theorem center_mem_tube (C : RayTubeChart M k) : C.p ∈ C.T :=
  AnchoredFlatChartFamily.center_mem_tube C.toAnchoredFlatChartFamily ()

/-- The original center lies in the derived disc. -/
theorem center_mem_D (C : RayTubeChart M k) :
    C.p ∈ C.toChartFamilyData.D () :=
  AnchoredFlatChartFamily.center_mem_D C.toAnchoredFlatChartFamily ()

/-- The original center is an interior point of the derived disc. -/
theorem center_mem_interior_D (C : RayTubeChart M k) :
    C.p ∈ interior (C.toChartFamilyData.D ()) :=
  AnchoredFlatChartFamily.center_mem_interior_D C.toAnchoredFlatChartFamily ()

end RayTubeChart

/-- **A family of per-tube charts with the disjointness/local-finiteness data.**  This is the
exact producer target: DS-002's rays supply the charts, and DS-003's corridors supply the
disjointness and local finiteness (see `exists_corridor_controlled_tube_family`). -/
structure RayTubeChartFamily (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  chart : ι → RayTubeChart M k
  hdisj : ∀ i j, i ≠ j → Disjoint (chart i).T (chart j).T
  hlf : LocallyFinite fun i => (chart i).T

namespace RayTubeChartFamily

variable {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}

/-- The consumer producer object. -/
noncomputable def toProducer (F : RayTubeChartFamily M k ι) : TubeChartProducer M k ι where
  chart := fun i => (F.chart i).toTubeChart
  hdisj := F.hdisj
  hlf := F.hlf

/-- The p. 309 push-off isotopy from a family of per-tube charts. -/
theorem toGlobalIsotopy (F : RayTubeChartFamily M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) :=
  F.toProducer.toGlobalIsotopy

/-- The ambient-isotopy companion from the same family. -/
theorem toHomeomorphismCompanion (F : RayTubeChartFamily M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (F.chart i).toTubeChart.D))
        (⋃ i, (F.chart i).toTubeChart.D) :=
  F.toProducer.toHomeomorphismCompanion

end RayTubeChartFamily

/-- **The minimal single-ray producer contract** (GPT-6's `RegularRayChart`): an open embedding
of the ambient model `ℝ × ℝ^k` into `M` whose restriction to the closed half-space is
**proper**, together with the ray-axis condition.  From it the ambient chart, the closedness of
the tube (via properness, not a relative-closedness assumption), the tube coordinate and the
center facts are all derived.  This is stronger than `T ≃ₜ H`: it supplies the ambient chart the
consumer needs. -/
structure RegularRayChart (M : Type*) [TopologicalSpace M] (k : ℕ) where
  ray : Set.Ici (0 : ℝ) → M
  F : ℝ × EuclideanSpace ℝ (Fin k) → M
  openEmbedding : Topology.IsOpenEmbedding F
  properHalf : IsProperMap (fun x : ↥(HalfSpace k) => F x.1)
  axis : ∀ (t : ℝ) (ht : 0 ≤ t), F (1 + t, 0) = ray ⟨t, ht⟩

namespace RegularRayChart

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-- The ambient chart domain. -/
def chartDomain (r : RegularRayChart M k) : Set M := Set.range r.F

/-- The closed tube: the image of the closed half-space under the ambient embedding. -/
def tube (r : RegularRayChart M k) : Set M :=
  Set.range (fun x : ↥(HalfSpace k) => r.F x.1)

/-- The ambient chart domain is open. -/
theorem chartDomain_open (r : RegularRayChart M k) : IsOpen (chartDomain r) :=
  r.openEmbedding.isOpen_range

/-- The tube is closed in the original `M`, derived from properness of the half-restriction. -/
theorem tube_closed (r : RegularRayChart M k) : IsClosed (tube r) :=
  r.properHalf.isClosedMap.isClosed_range

/-- The ambient chart: the inverse of the embedding onto its range. -/
noncomputable def chartHomeomorph (r : RegularRayChart M k) : ↥(chartDomain r) ≃ₜ
    ℝ × EuclideanSpace ℝ (Fin k) :=
  (r.openEmbedding.toIsEmbedding.toHomeomorph).symm

/-- The tube coordinate: the half-space read through the ambient chart. -/
noncomputable def tubeHomeomorph (r : RegularRayChart M k) : ↥(tube r) ≃ₜ ↥(HalfSpace k) :=
  (Topology.IsEmbedding.toHomeomorph
    (r.openEmbedding.toIsEmbedding.comp (Topology.IsEmbedding.subtypeVal))).symm

/-- The tube lies in the ambient chart domain. -/
theorem tube_subset_chartDomain (r : RegularRayChart M k) : tube r ⊆ chartDomain r := by
  rintro x ⟨y, rfl⟩
  exact ⟨y.1, rfl⟩

/-- The ambient chart sends the image of a model point back to that point. -/
theorem chartHomeomorph_apply (r : RegularRayChart M k) (y : ℝ × EuclideanSpace ℝ (Fin k))
    (hy : r.F y ∈ chartDomain r) :
    (r.chartHomeomorph ⟨r.F y, hy⟩ : ℝ × EuclideanSpace ℝ (Fin k)) = y := by
  have h := Topology.IsEmbedding.toHomeomorph_symm_apply (f := r.F)
    r.openEmbedding.toIsEmbedding (x := y)
  rw [show (⟨r.F y, hy⟩ : ↥(chartDomain r)) = ⟨r.F y, ⟨y, rfl⟩⟩ from Subtype.ext rfl]
  exact h

/-- The original center: the image of the model point `(1,0)`. -/
def center (r : RegularRayChart M k) : M := r.F (1, 0)

theorem center_mem_chartDomain (r : RegularRayChart M k) : r.center ∈ chartDomain r :=
  ⟨(1, 0), rfl⟩

theorem center_eq_ray_zero (r : RegularRayChart M k) :
    r.center = r.ray ⟨0, by simp⟩ := by
  simpa [center] using r.axis 0 (le_refl 0)

theorem chartHomeomorph_center (r : RegularRayChart M k) :
    (r.chartHomeomorph ⟨r.center, r.center_mem_chartDomain⟩ :
      ℝ × EuclideanSpace ℝ (Fin k)) = (1, 0) :=
  r.chartHomeomorph_apply (1, 0) r.center_mem_chartDomain

/-- The per-tube chart object of the frozen consumer, with the half-space as the tube and the
center normalized to `(1,0)`. -/
noncomputable def toRayTubeChart (r : RegularRayChart M k) : RayTubeChart M k where
  U := chartDomain r
  hUopen := r.chartDomain_open
  φ := r.chartHomeomorph
  T := tube r
  hTU := r.tube_subset_chartDomain
  hTclosed := r.tube_closed
  hT := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hx
    have h := r.chartHomeomorph_apply y.1 (r.tube_subset_chartDomain ⟨y, rfl⟩)
    show (r.chartHomeomorph ⟨r.F y.1, r.tube_subset_chartDomain ⟨y, rfl⟩⟩ :
      ℝ × EuclideanSpace ℝ (Fin k)) ∈ HalfSpace k
    rw [h]
    exact y.2
  hcov := by
    rintro ⟨x, hx⟩ hy
    obtain ⟨z, rfl⟩ := hx
    have hz : z ∈ HalfSpace k := by
      have h := r.chartHomeomorph_apply z ⟨z, rfl⟩
      rw [← h]
      exact hy
    exact ⟨⟨z, hz⟩, rfl⟩
  p := r.center
  hpU := r.center_mem_chartDomain
  hcenter := r.chartHomeomorph_center

end RegularRayChart

/-- **Coherent open stages along the ray** (GPT-6's representation): open model stages
`O n : ℝ × ℝ^k`, open ambient stages `V n ⊆ M`, a monotone covering family `O`, and
homeomorphisms `e n : O n ≃ₜ V n` that agree **exactly** on the overlaps (as maps into `M`). -/
structure CoherentOpenStages (M : Type*) [TopologicalSpace M] (k : ℕ) where
  O : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin k))
  V : ℕ → Set M
  openO : ∀ n, IsOpen (O n)
  openV : ∀ n, IsOpen (V n)
  monoO : Monotone O
  coverO : ⋃ n, O n = univ
  e : ∀ n, ↥(O n) ≃ₜ ↥(V n)
  compatible : ∀ (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin k)) (hx : x ∈ O n),
    ((e n ⟨x, hx⟩ : ↥(V n)) : M) =
      ((e (n + 1) ⟨x, monoO (Nat.le_succ n) hx⟩ : ↥(V (n + 1))) : M)

namespace CoherentOpenStages

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-- Monotone stage compatibility: the parametrizations agree whenever both stages contain the
point. -/
theorem stage_mono (s : CoherentOpenStages M k) :
    ∀ (n m : ℕ) (hnm : n ≤ m) (x : ℝ × EuclideanSpace ℝ (Fin k)) (hx : x ∈ s.O n),
      (s.e n ⟨x, hx⟩ : M) = (s.e m ⟨x, s.monoO hnm hx⟩ : M) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => intro x hx; rfl
  | succ m hnm ih =>
      intro x hx
      exact (ih x hx).trans (s.compatible m x (s.monoO hnm hx))

/-- The stage index chosen for a model point. -/
noncomputable def stageIdx (s : CoherentOpenStages M k) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    ℕ :=
  Classical.choose (Set.mem_iUnion.mp (by rw [s.coverO]; exact Set.mem_univ x))

theorem stageIdx_mem (s : CoherentOpenStages M k) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    x ∈ s.O (s.stageIdx x) :=
  Classical.choose_spec (Set.mem_iUnion.mp (by rw [s.coverO]; exact Set.mem_univ x))

/-- The assembled parametrization. -/
noncomputable def assembleFun (s : CoherentOpenStages M k) :
    ℝ × EuclideanSpace ℝ (Fin k) → M :=
  fun x => (s.e (s.stageIdx x) ⟨x, s.stageIdx_mem x⟩ : M)

/-- On every stage, the assembled map is that stage's parametrization. -/
theorem assembleFun_eq (s : CoherentOpenStages M k) (n : ℕ)
    (x : ℝ × EuclideanSpace ℝ (Fin k)) (hx : x ∈ s.O n) :
    s.assembleFun x = (s.e n ⟨x, hx⟩ : M) := by
  classical
  have hidx : x ∈ s.O (s.stageIdx x) := s.stageIdx_mem x
  by_cases h : n ≤ s.stageIdx x
  · exact (s.stage_mono n (s.stageIdx x) h x hx).symm
  · push_neg at h
    exact (s.stage_mono (s.stageIdx x) n h.le x hidx).trans rfl

/-- The assembled map is continuous (continuity on the open cover `O`). -/
theorem continuous_assembleFun (s : CoherentOpenStages M k) : Continuous s.assembleFun := by
  apply continuous_of_continuousOn_iUnion_of_isOpen _ s.openO s.coverO
  intro n
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun x : ↥(s.O n) => s.assembleFun x.1)
  have hfun : (fun x : ↥(s.O n) => s.assembleFun x.1) = fun x : ↥(s.O n) => (s.e n x : M) := by
    funext x
    exact s.assembleFun_eq n x.1 x.2
  rw [hfun]
  exact continuous_subtype_val.comp (s.e n).continuous

/-- The assembled map is injective (any two source points lie in a common stage). -/
theorem injective_assembleFun (s : CoherentOpenStages M k) :
    Function.Injective s.assembleFun := by
  intro x y hxy
  let n := max (s.stageIdx x) (s.stageIdx y)
  have hx : x ∈ s.O n := s.monoO (le_max_left _ _) (s.stageIdx_mem x)
  have hy : y ∈ s.O n := s.monoO (le_max_right _ _) (s.stageIdx_mem y)
  rw [s.assembleFun_eq n x hx, s.assembleFun_eq n y hy] at hxy
  exact congrArg Subtype.val ((s.e n).injective (Subtype.ext hxy))

/-- The assembled map is open. -/
theorem isOpenMap_assembleFun (s : CoherentOpenStages M k) : IsOpenMap s.assembleFun := by
  intro U hU
  have himg : s.assembleFun '' U = ⋃ n,
      ((fun x : ↥(s.O n) => (s.e n x : M)) '' {x : ↥(s.O n) | (x : ℝ × EuclideanSpace ℝ (Fin k)) ∈ U}) := by
    ext y; constructor
    · rintro ⟨x, hxU, rfl⟩
      exact Set.mem_iUnion.mpr ⟨s.stageIdx x, ⟨⟨x, s.stageIdx_mem x⟩, hxU, rfl⟩⟩
    · intro hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      obtain ⟨x, hxU, hxy⟩ := hn
      refine ⟨x.1, hxU, ?_⟩
      rw [s.assembleFun_eq n x.1 x.2]
      exact hxy
  rw [himg]
  apply isOpen_iUnion
  intro n
  have h1 : IsOpen ((s.e n) '' {x : ↥(s.O n) | (x : ℝ × EuclideanSpace ℝ (Fin k)) ∈ U}) :=
    (s.e n).isOpenMap _ (hU.preimage continuous_subtype_val)
  have h2 : IsOpen ((fun v : ↥(s.V n) => (v : M)) ''
      ((s.e n) '' {x : ↥(s.O n) | (x : ℝ × EuclideanSpace ℝ (Fin k)) ∈ U})) :=
    (s.openV n).isOpenMap_subtype_val _ h1
  simpa only [Set.image_image] using h2

/-- **The countable assembly theorem.**  Coherent open stages assemble to one open embedding
of the ambient model into `M`. -/
theorem assemble (s : CoherentOpenStages M k) :
    ∃ F : ℝ × EuclideanSpace ℝ (Fin k) → M,
      Topology.IsOpenEmbedding F ∧
      ∀ (n : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin k)) (hx : x ∈ s.O n),
        F x = (s.e n ⟨x, hx⟩ : M) :=
  ⟨s.assembleFun,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      s.continuous_assembleFun s.injective_assembleFun s.isOpenMap_assembleFun,
    s.assembleFun_eq⟩

end CoherentOpenStages

/-- **The reserved geometric gap** (GPT-6's `regularRayChart_exists`): every prescribed ray
with a suitable corridor admits an anchored ambient straightening whose range lies in the
corridor.  This is a `Prop` used as an **explicit hypothesis** of the conditional producer; it
is not an axiom and is not assumed anywhere else. -/
def RayStraighteningExists (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*)
    (rays : ι → Set.Ici (0 : ℝ) → M) (C : ι → Set M) : Prop :=
  ∀ i, ∃ R : RegularRayChart M k, R.ray = rays i ∧ Set.range R.F ⊆ C i

/-- **The conditional producer.**  Given prescribed rays, open corridors with pairwise disjoint
closures and local finiteness, and the geometric straightening hypothesis, build a
`RayTubeChartFamily` with every tube inside its corridor.  The family then yields both p. 309
conclusions through the compiled consumers.  The geometric hypothesis is exactly the unproved
frontier; nothing is assumed beyond it. -/
theorem produce_rayTubeChartFamily
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (rays : ι → Set.Ici (0 : ℝ) → M) (C : ι → Set M)
    (hClf : LocallyFinite C)
    (hCdisj : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (hgeo : RayStraighteningExists M k ι rays C) :
    ∃ F : RayTubeChartFamily M k ι, ∀ i, (F.chart i).T ⊆ C i := by
  choose R hRray hRsub using hgeo
  have htube_sub : ∀ i, (R i).tube ⊆ Set.range (R i).F := by
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y.1, rfl⟩
  have hSubC : ∀ i, (R i).tube ⊆ C i := fun i x hx => hRsub i (htube_sub i hx)
  have hdisj : ∀ i j, i ≠ j → Disjoint ((R i).tube) ((R j).tube) := by
    intro i j hij
    exact (hCdisj i j hij).mono
      (fun x hx => subset_closure (hSubC i hx))
      (fun x hx => subset_closure (hSubC j hx))
  have hlf : LocallyFinite fun i => (R i).tube := hClf.subset hSubC
  let chart : ι → RayTubeChart M k := fun i => (R i).toRayTubeChart
  refine ⟨⟨chart, ?_, ?_⟩, ?_⟩
  · intro i j hij
    change Disjoint (RegularRayChart.tube (R i)) (RegularRayChart.tube (R j))
    exact hdisj i j hij
  · change LocallyFinite fun i => RegularRayChart.tube (R i)
    exact hlf
  · intro i
    exact hSubC i

/-- The push-off p. 309 conclusion from the conditional producer. -/
theorem produce_p309_pushoff
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (rays : ι → Set.Ici (0 : ℝ) → M) (C : ι → Set M)
    (hClf : LocallyFinite C)
    (hCdisj : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (hgeo : RayStraighteningExists M k ι rays C) :
    ∃ (F : RayTubeChartFamily M k ι) (Ψ : C(unitInterval × M, M)),
      (∀ i, (F.chart i).T ⊆ C i) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) := by
  obtain ⟨F, hF⟩ := produce_rayTubeChartFamily rays C hClf hCdisj hgeo
  obtain ⟨Ψ, h0, hemb, hdisj⟩ := F.toGlobalIsotopy
  exact ⟨F, Ψ, hF, h0, hemb, hdisj⟩

/-- The companion conclusion from the conditional producer. -/
theorem produce_p309_companion
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (rays : ι → Set.Ici (0 : ℝ) → M) (C : ι → Set M)
    (hClf : LocallyFinite C)
    (hCdisj : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (hgeo : RayStraighteningExists M k ι rays C) :
    ∃ (F : RayTubeChartFamily M k ι) (Ψ : C(unitInterval × M, M)),
      (∀ i, (F.chart i).T ⊆ C i) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (F.chart i).toTubeChart.D))
        (⋃ i, (F.chart i).toTubeChart.D) := by
  obtain ⟨F, hF⟩ := produce_rayTubeChartFamily rays C hClf hCdisj hgeo
  obtain ⟨Ψ, h0, hbij, hdisj⟩ := F.toHomeomorphismCompanion
  exact ⟨F, Ψ, hF, h0, hbij, hdisj⟩

/-- **Compact closed-cover pasting of embeddings** (GPT-6's finite assembly): let
`X = A ∪ B` be a closed cover of a compact space, and let `f : A → M`, `g : B → M` be
continuous injective maps into a Hausdorff space that agree on `A ∩ B` and whose images meet
**only** along the overlap (`f x = g y ⇒ x = y`).  Then the pasted map `X → M` is a closed
embedding extending both pieces.  No homeomorphism of the pieces is needed: compactness gives
closedness, injectivity gives the embedding. -/
theorem exists_closedEmbedding_paste
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] [CompactSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (f : ↥A → M) (g : ↥B → M)
    (hf : Continuous f) (hfi : Function.Injective f)
    (hg : Continuous g) (hgi : Function.Injective g)
    (hmatch : ∀ x : ↥(A ∩ B), f ⟨x.1, x.2.1⟩ = g ⟨x.1, x.2.2⟩)
    (hno : ∀ (x : ↥A) (y : ↥B), f x = g y → (x.1 : X) = y.1) :
    ∃ F : X → M,
      Topology.IsClosedEmbedding F ∧
      (∀ x (hx : x ∈ A), F x = f ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ B), F x = g ⟨x, hx⟩) := by
  classical
  have hBmem : ∀ x : X, x ∉ A → x ∈ B := by
    intro x hx
    have h : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ x
    rcases h with h | h
    · exact absurd h hx
    · exact h
  let F : X → M := fun x =>
    if hx : x ∈ A then f ⟨x, hx⟩ else g ⟨x, hBmem x hx⟩
  have hF_A : ∀ x (hx : x ∈ A), F x = f ⟨x, hx⟩ := by
    intro x hx; simp only [F]; exact dif_pos hx
  have hF_B : ∀ x (hx : x ∈ B), F x = g ⟨x, hx⟩ := by
    intro x hx
    by_cases hxA : x ∈ A
    · have hmem : x ∈ A ∩ B := ⟨hxA, hx⟩
      rw [hF_A x hxA]
      exact hmatch ⟨x, hmem⟩
    · simp only [F]; exact dif_neg hxA
  have hcont : Continuous F := by
    have h1 : ContinuousOn F A := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun x : ↥A => F x.1)
      have hfun : (fun x : ↥A => F x.1) = fun x : ↥A => f x := by
        funext x; exact hF_A x.1 x.2
      rw [hfun]; exact hf
    have h2 : ContinuousOn F B := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun x : ↥B => F x.1)
      have hfun : (fun x : ↥B => F x.1) = fun x : ↥B => g x := by
        funext x; exact hF_B x.1 x.2
      rw [hfun]; exact hg
    have h := ContinuousOn.union_of_isClosed h1 h2 hA hB
    rwa [hcover, continuousOn_univ] at h
  have hinj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · rw [hF_A x hx, hF_A y hy] at hxy
        exact congrArg Subtype.val (hfi hxy)
      · have hyB : y ∈ B := hBmem y hy
        rw [hF_A x hx, hF_B y hyB] at hxy
        exact hno ⟨x, hx⟩ ⟨y, hyB⟩ hxy
    · have hxB : x ∈ B := hBmem x hx
      by_cases hy : y ∈ A
      · rw [hF_B x hxB, hF_A y hy] at hxy
        exact (hno ⟨y, hy⟩ ⟨x, hxB⟩ hxy.symm).symm
      · have hyB : y ∈ B := hBmem y hy
        rw [hF_B x hxB, hF_B y hyB] at hxy
        exact congrArg Subtype.val (hgi hxy)
  have hclosed : IsClosedMap F := hcont.isClosedMap
  exact ⟨F, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosed,
    hF_A, hF_B⟩

/-- **Relative framed tube extension** (GPT-6's `relativeFramedTubeExtension` interface,
abstract form).  On a closed cover `X = K₀ ∪ A` of a compact space, continuous injective pieces
`f` on `K₀` and `g` on `A` that agree on the attachment overlap and are collision-free
(their images meet only along the overlap) extend to one closed embedding of `X` into `M`.
The geometric correction homeomorphism is what must supply the overlap agreement; the
collision-free condition is the attachment condition.  This is
`exists_closedEmbedding_paste` under the producer-plan name; the ambient-model specialization
(concentric compact pieces in `ℝ × ℝ^k`) is a coercion-only wrapper to be added when the
geometric correction data is available. -/
theorem relativeFramedTubeExtension
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] [CompactSpace X]
    {K₀ A : Set X} (hK₀ : IsClosed K₀) (hA : IsClosed A) (hcover : K₀ ∪ A = univ)
    (f : ↥K₀ → M) (g : ↥A → M)
    (hf : Continuous f) (hfi : Function.Injective f)
    (hg : Continuous g) (hgi : Function.Injective g)
    (hmatch : ∀ x : ↥(K₀ ∩ A), f ⟨x.1, x.2.1⟩ = g ⟨x.1, x.2.2⟩)
    (hno : ∀ (x : ↥K₀) (y : ↥A), f x = g y → (x.1 : X) = y.1) :
    ∃ F : X → M,
      Topology.IsClosedEmbedding F ∧
      (∀ x (hx : x ∈ K₀), F x = f ⟨x, hx⟩) ∧
      (∀ y (hy : y ∈ A), F y = g ⟨y, hy⟩) :=
  exists_closedEmbedding_paste hK₀ hA hcover f g hf hfi hg hgi hmatch hno

/-- **Shell local finiteness gives tube closedness** (GPT-6's step-3 alternative to properness).
Let `F : ℝ × ℝ^k → M` be continuous into a Hausdorff space, and let `S : ℕ → Set ↥(HalfSpace k)`
be compact shells covering the half-space whose **images** `F '' S n` are locally finite.
Then the tube `F '' HalfSpace` is closed in `M`.  Each shell image is compact hence closed;
the union is the tube, and a locally finite union of closed sets is closed.  (The cumulative
images `F '' (closedBall n)` are nested, hence never locally finite; the annular shells are the
right objects.) -/
theorem tube_closed_of_locallyFinite_shells
    {M : Type*} [TopologicalSpace M] [T2Space M] {k : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin k) → M) (hF : Continuous F)
    (S : ℕ → Set ↥(HalfSpace k))
    (hScomp : ∀ n, IsCompact (S n))
    (hScover : ⋃ n, S n = univ)
    (hlf : LocallyFinite fun n => F '' (Subtype.val '' S n)) :
    IsClosed (Set.range (fun x : ↥(HalfSpace k) => F x.1)) := by
  have hclosed : ∀ n, IsClosed (F '' (Subtype.val '' S n)) := by
    intro n
    exact (((hScomp n).image continuous_subtype_val).image hF).isClosed
  have hcover : Set.range (fun x : ↥(HalfSpace k) => F x.1) =
      ⋃ n, F '' (Subtype.val '' S n) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ n, S n := by rw [hScover]; exact Set.mem_univ x
      obtain ⟨n, hn⟩ : ∃ n, x ∈ S n := by simpa using hx
      exact Set.mem_iUnion.mpr ⟨n, ⟨x.1, ⟨x, hn, rfl⟩, rfl⟩⟩
    · intro hy
      obtain ⟨n, hn⟩ : ∃ n, y ∈ F '' (Subtype.val '' S n) := by simpa using hy
      obtain ⟨a, ha, hEq⟩ : ∃ a ∈ (Subtype.val '' S n), F a = y := by simpa using hn
      obtain ⟨z, hz, hza⟩ : ∃ z ∈ S n, (z : ℝ × EuclideanSpace ℝ (Fin k)) = a := by
        simpa using ha
      refine ⟨z, ?_⟩
      simpa [hza] using hEq
  rw [hcover]
  exact hlf.isClosed_iUnion hclosed

/-- **Non-vacuity of the compact pasting lemma**: two disjoint one-point closed pieces
covering a two-point compact space, with genuine continuous injective pieces into `ℝ`. -/
example : ∃ F : Bool → ℝ,
    Topology.IsClosedEmbedding F ∧ F false = 0 ∧ F true = 1 := by
  have hA : IsClosed ({false} : Set Bool) := isClosed_singleton
  have hB : IsClosed ({true} : Set Bool) := isClosed_singleton
  have hcover : ({false} : Set Bool) ∪ {true} = univ := by
    ext x; cases x <;> simp
  let f : ↥({false} : Set Bool) → ℝ := fun _ => 0
  let g : ↥({true} : Set Bool) → ℝ := fun _ => 1
  have hf : Continuous f := continuous_of_discreteTopology
  have hg : Continuous g := continuous_of_discreteTopology
  have hfi : Function.Injective f := by
    intro x y _
    apply Subtype.ext
    have hx : (x.1 : Bool) = false := Set.mem_singleton_iff.mp x.2
    have hy : (y.1 : Bool) = false := Set.mem_singleton_iff.mp y.2
    rw [hx, hy]
  have hgi : Function.Injective g := by
    intro x y _
    apply Subtype.ext
    have hx : (x.1 : Bool) = true := Set.mem_singleton_iff.mp x.2
    have hy : (y.1 : Bool) = true := Set.mem_singleton_iff.mp y.2
    rw [hx, hy]
  have hmatch : ∀ x : ↥(({false} : Set Bool) ∩ {true}), f ⟨x.1, x.2.1⟩ = g ⟨x.1, x.2.2⟩ := by
    intro x
    have h1 : (x.1 : Bool) = false := Set.mem_singleton_iff.mp x.2.1
    have h2 : (x.1 : Bool) = true := Set.mem_singleton_iff.mp x.2.2
    exact absurd (h1.symm.trans h2) (by decide)
  have hno : ∀ (x : ↥({false} : Set Bool)) (y : ↥({true} : Set Bool)),
      f x = g y → (x.1 : Bool) = y.1 := by
    intro x y hxy
    exact absurd hxy (by norm_num [f, g])
  obtain ⟨F, hF, hFA, hFB⟩ :=
    exists_closedEmbedding_paste hA hB hcover f g hf hfi hg hgi hmatch hno
  refine ⟨F, hF, ?_, ?_⟩
  · have h := hFA false (by simp)
    simpa [f] using h
  · have h := hFB true (by simp)
    simpa [g] using h

/-- **Compact escape** (GPT-6's condition): the half-restriction's preimages of compact sets
are bounded in the model (with the `N + 2` margin of the shell construction). -/
def CompactEscape {M : Type*} [TopologicalSpace M] {k : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin k) → M) : Prop :=
  ∀ C : Set M, IsCompact C → ∃ N : ℕ, ∀ x : ↥(HalfSpace k),
    F x.1 ∈ C → x.1 ∈ Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2)

/-- **Compact escape gives properness.**  A continuous ambient map whose half-restriction
escapes every compact set is proper when the target is Hausdorff and compactly coherent
(automatic for locally compact Hausdorff spaces, in particular manifolds).  This is the
alternative to assuming `IsProperMap` directly in the producer contract. -/
theorem isProperMap_of_compactEscape
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactlyCoherentSpace M] {k : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin k) → M) (hF : Continuous F)
    (hesc : CompactEscape F) :
    IsProperMap (fun x : ↥(HalfSpace k) => F x.1) := by
  rw [isProperMap_iff_isCompact_preimage]
  have hcont : Continuous fun x : ↥(HalfSpace k) => F x.1 := hF.comp continuous_subtype_val
  refine ⟨hcont, ?_⟩
  intro C hC
  obtain ⟨N, hN⟩ := hesc C hC
  have hclosed : IsClosed ((fun x : ↥(HalfSpace k) => F x.1) ⁻¹' C) :=
    hC.isClosed.preimage hcont
  have hsub : (fun x : ↥(HalfSpace k) => F x.1) ⁻¹' C ⊆
      Subtype.val ⁻¹' Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2) :=
    fun x hx => hN x hx
  have hcompact : IsCompact (Subtype.val ⁻¹' Metric.closedBall
      (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2) : Set ↥(HalfSpace k)) := by
    have hclosedBall : IsCompact (Metric.closedBall
        (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2)) := isCompact_closedBall _ _
    have hHalf : IsClosed (HalfSpace k) := isClosed_le continuous_const continuous_fst
    have hS : IsCompact ((Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2))
        ∩ HalfSpace k) := hclosedBall.inter_right hHalf
    have himg : ((fun x : ↥((Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2))
        ∩ HalfSpace k) => (⟨x.1, x.2.2⟩ : ↥(HalfSpace k))) '' univ) =
        Subtype.val ⁻¹' Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin k)) (N + 2) := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact y.2.1
      · intro hx
        exact ⟨⟨x.1, ⟨hx, x.2⟩⟩, trivial, rfl⟩
    rw [← himg]
    haveI := isCompact_iff_compactSpace.mp hS
    exact isCompact_univ.image
      (Continuous.subtype_mk continuous_subtype_val (fun x => x.2.2))
  exact hcompact.of_isClosed_subset hclosed hsub

/-- **Ambient-model specialization of the relative extension**: consecutive compact model
pieces `K₀, A` in `ℝ × ℝ^k` (with compact union), continuous injective pieces agreeing on the
attachment overlap and collision-free, extend to one closed embedding of `K₀ ∪ A`. -/
theorem relativeFramedTubeExtension_of_model
    {M : Type*} [TopologicalSpace M] [T2Space M] {k : ℕ}
    {K₀ A : Set (ℝ × EuclideanSpace ℝ (Fin k))}
    (hK₀ : IsClosed K₀) (hA : IsClosed A) (hcompact : IsCompact (K₀ ∪ A))
    (f : ↥K₀ → M) (g : ↥A → M)
    (hf : Continuous f) (hfi : Function.Injective f)
    (hg : Continuous g) (hgi : Function.Injective g)
    (hmatch : ∀ x : ↥(K₀ ∩ A), f ⟨x.1, x.2.1⟩ = g ⟨x.1, x.2.2⟩)
    (hno : ∀ (x : ↥K₀) (y : ↥A), f x = g y → (x.1 : ℝ × EuclideanSpace ℝ (Fin k)) = y.1) :
    ∃ F : ↥(K₀ ∪ A) → M,
      Topology.IsClosedEmbedding F ∧
      (∀ x : ↥K₀, F ⟨x.1, Set.mem_union_left _ x.2⟩ = f x) ∧
      (∀ y : ↥A, F ⟨y.1, Set.mem_union_right _ y.2⟩ = g y) := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin k)) := K₀ ∪ A
  have hUcomp : CompactSpace ↥U := isCompact_iff_compactSpace.mp hcompact
  let K₀' : Set ↥U := {x | (x.1 : ℝ × EuclideanSpace ℝ (Fin k)) ∈ K₀}
  let A' : Set ↥U := {x | (x.1 : ℝ × EuclideanSpace ℝ (Fin k)) ∈ A}
  have hK₀' : IsClosed K₀' := hK₀.preimage continuous_subtype_val
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hcover : K₀' ∪ A' = univ := by
    ext x
    constructor
    · rintro _; exact Set.mem_univ x
    · intro _
      have hx : (x.1 : ℝ × EuclideanSpace ℝ (Fin k)) ∈ K₀ ∪ A := x.2
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr h
  let f' : ↥K₀' → M := fun x => f ⟨x.1.1, x.2⟩
  let g' : ↥A' → M := fun x => g ⟨x.1.1, x.2⟩
  have hinner₀ : Continuous (fun x : ↥K₀' => (⟨x.1.1, x.2⟩ : ↥K₀)) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.2)
  have hinner₁ : Continuous (fun x : ↥A' => (⟨x.1.1, x.2⟩ : ↥A)) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.2)
  have hf' : Continuous f' := hf.comp hinner₀
  have hg' : Continuous g' := hg.comp hinner₁
  have hfi' : Function.Injective f' := by
    intro x y hxy
    have h1 : (⟨x.1.1, x.2⟩ : ↥K₀) = ⟨y.1.1, y.2⟩ := hfi hxy
    have h2 : x.1.1 = y.1.1 :=
      congrArg (fun z : ↥K₀ => (z : ℝ × EuclideanSpace ℝ (Fin k))) h1
    exact Subtype.ext (Subtype.ext h2)
  have hgi' : Function.Injective g' := by
    intro x y hxy
    have h1 : (⟨x.1.1, x.2⟩ : ↥A) = ⟨y.1.1, y.2⟩ := hgi hxy
    have h2 : x.1.1 = y.1.1 :=
      congrArg (fun z : ↥A => (z : ℝ × EuclideanSpace ℝ (Fin k))) h1
    exact Subtype.ext (Subtype.ext h2)
  have hmatch' : ∀ x : ↥(K₀' ∩ A'), f' ⟨x.1, x.2.1⟩ = g' ⟨x.1, x.2.2⟩ := by
    intro x
    exact hmatch ⟨x.1.1, ⟨x.2.1, x.2.2⟩⟩
  have hno' : ∀ (x : ↥K₀') (y : ↥A'), f' x = g' y → (x.1 : ↥U) = y.1 := by
    intro x y hxy
    exact Subtype.ext (hno ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ hxy)
  obtain ⟨F, hF, hFA, hFB⟩ :=
    exists_closedEmbedding_paste hK₀' hA' hcover f' g' hf' hfi' hg' hgi' hmatch' hno'
  refine ⟨F, hF, ?_, ?_⟩
  · intro x
    have h := hFA ⟨x.1, Or.inl x.2⟩ x.2
    simpa [f'] using h
  · intro y
    have h := hFB ⟨y.1, Or.inr y.2⟩ y.2
    simpa [g'] using h

/-- **The model ambient chart** (non-vacuity of `RegularRayChart`): the identity on
`ℝ × ℝ^k`, tube the closed half-space, ray the axis, center `(1,0)`. -/
noncomputable def modelRegularRayChart (k : ℕ) :
    RegularRayChart (ℝ × EuclideanSpace ℝ (Fin k)) k where
  ray := fun t => (1 + (t : ℝ), 0)
  F := id
  openEmbedding := Topology.IsOpenEmbedding.id
  properHalf := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨continuous_subtype_val, ?_⟩
    intro K hK
    have hH : IsClosed (HalfSpace k) := isClosed_le continuous_const continuous_fst
    have hcomp : IsCompact (K ∩ HalfSpace k) := hK.inter_right hH
    have himg : ((fun x : ↥(K ∩ HalfSpace k) =>
        (⟨x.1, x.2.2⟩ : ↥(HalfSpace k))) '' univ) = Subtype.val ⁻¹' K := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact y.2.1
      · intro hx
        exact ⟨⟨x.1, ⟨hx, x.2⟩⟩, trivial, rfl⟩
    change IsCompact (Subtype.val ⁻¹' K)
    rw [← himg]
    haveI := isCompact_iff_compactSpace.mp hcomp
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val (fun x => x.2.2))
  axis := by
    intro t ht
    rfl

/-- The axis ray family for the model instance. -/
def modelRays (k : ℕ) : Unit → Set.Ici (0 : ℝ) → ℝ × EuclideanSpace ℝ (Fin k) :=
  fun _ t => (1 + (t : ℝ), 0)

/-- **The reserved geometric hypothesis holds in the model case.** -/
theorem modelRayStraighteningExists (k : ℕ) :
    RayStraighteningExists (ℝ × EuclideanSpace ℝ (Fin k)) k Unit
      (modelRays k) (fun _ => univ) := by
  intro i
  exact ⟨modelRegularRayChart k, rfl, fun _ _ => Set.mem_univ _⟩

/-- **End-to-end non-vacuity**: the conditional producer instantiates in the model case and
yields a `RayTubeChartFamily` with its tube inside the (universal) corridor. -/
theorem modelRayTubeChartFamily (k : ℕ) :
    ∃ F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit,
      ∀ i, (F.chart i).T ⊆ (fun _ => univ : Unit → Set (ℝ × EuclideanSpace ℝ (Fin k))) i := by
  refine produce_rayTubeChartFamily (modelRays k) (fun _ => univ) ?_ ?_ (modelRayStraighteningExists k)
  · intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- **End-to-end model instance of the push-off conclusion**: the conditional producer's
push-off isotopy exists in the model case `M = ℝ × ℝ^k`. -/
theorem model_p309_pushoff (k : ℕ) :
    ∃ (F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit)
      (Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k))),
      (∀ i, (F.chart i).T ⊆ (fun _ => univ : Unit → Set (ℝ × EuclideanSpace ℝ (Fin k))) i) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (F.chart i).toTubeChart.D) := by
  refine produce_p309_pushoff (modelRays k) (fun _ => univ) ?_ ?_ (modelRayStraighteningExists k)
  · intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- **End-to-end model instance of the companion conclusion**. -/
theorem model_p309_companion (k : ℕ) :
    ∃ (F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit)
      (Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k))),
      (∀ i, (F.chart i).T ⊆ (fun _ => univ : Unit → Set (ℝ × EuclideanSpace ℝ (Fin k))) i) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (F.chart i).toTubeChart.D))
        (⋃ i, (F.chart i).toTubeChart.D) := by
  refine produce_p309_companion (modelRays k) (fun _ => univ) ?_ ?_ (modelRayStraighteningExists k)
  · intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- **The positive-part shear** of the ambient model: translate the transverse coordinate by
`-(max 0 x₁) • v`.  It is the identity on the incoming negative half-space `{x₁ ≤ 0}` and a
nondegenerate shear on the positive part.  This is the concrete transition/collar map for the
ambient elbow/transition construction (Codex's "positive-part shear preserves an entire
incoming negative halfspace"). -/
def positiveShear (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
  fun p => (p.1, p.2 - (max 0 p.1) • v)

/-- The inverse shear. -/
def positiveShearInv (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
  fun p => (p.1, p.2 + (max 0 p.1) • v)

theorem continuous_positiveShear (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    Continuous (positiveShear k v) := by
  apply Continuous.prodMk
  · exact continuous_fst
  · exact continuous_snd.sub ((continuous_const.max continuous_fst).smul continuous_const)

theorem continuous_positiveShearInv (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    Continuous (positiveShearInv k v) := by
  apply Continuous.prodMk
  · exact continuous_fst
  · exact continuous_snd.add ((continuous_const.max continuous_fst).smul continuous_const)

/-- The positive-part shear is a homeomorphism of the ambient model. -/
noncomputable def positiveShearHomeomorph (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) where
  toFun := positiveShear k v
  invFun := positiveShearInv k v
  left_inv := by
    intro p
    simp only [positiveShear, positiveShearInv, Prod.mk.injEq, true_and]
    rw [sub_add_cancel]
  right_inv := by
    intro p
    simp only [positiveShear, positiveShearInv, Prod.mk.injEq, true_and]
    rw [add_sub_cancel_right]
  continuous_toFun := continuous_positiveShear k v
  continuous_invFun := continuous_positiveShearInv k v

/-- The shear fixes the entire incoming negative half-space pointwise. -/
theorem positiveShear_fixes_nonpos (k : ℕ) (v : EuclideanSpace ℝ (Fin k))
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ 0) :
    positiveShear k v p = p := by
  simp only [positiveShear, Prod.mk.injEq, true_and]
  rw [max_eq_left hp, zero_smul, sub_zero]

/-- The shear preserves the incoming negative half-space as a set. -/
theorem positiveShear_image_nonpos (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    positiveShear k v '' {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} =
      {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [positiveShear] using hp
  · intro hq
    refine ⟨q, hq, ?_⟩
    exact positiveShear_fixes_nonpos k v hq

/-- The shear preserves the closed half-space tube. -/
theorem positiveShear_image_HalfSpace (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    positiveShear k v '' HalfSpace k = HalfSpace k := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [positiveShear, HalfSpace] using hp
  · intro hq
    refine ⟨positiveShearInv k v q, ?_, ?_⟩
    · simpa [positiveShearInv, HalfSpace] using hq
    · simp [positiveShear, positiveShearInv]

/-- The zero shear is the identity. -/
theorem positiveShear_zero (k : ℕ) :
    positiveShear k (0 : EuclideanSpace ℝ (Fin k)) = id := by
  funext p
  simp [positiveShear]

/-- Shears compose additively in their vector parameter. -/
theorem positiveShear_comp (k : ℕ) (v w : EuclideanSpace ℝ (Fin k)) :
    positiveShear k v ∘ positiveShear k w = positiveShear k (v + w) := by
  funext p
  simp only [Function.comp_apply, positiveShear, Prod.mk.injEq, true_and]
  rw [smul_add, sub_sub, sub_eq_add_neg, sub_eq_add_neg]
  abel

/-- A nonzero shear moves every point of the open positive part. -/
theorem positiveShear_ne_self_of_pos (k : ℕ) (v : EuclideanSpace ℝ (Fin k))
    (hv : v ≠ 0) {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : 0 < p.1) :
    positiveShear k v p ≠ p := by
  intro h
  have h2 : p.2 - (max 0 p.1) • v = p.2 := congrArg Prod.snd h
  have hm : max 0 p.1 = p.1 := max_eq_right hp.le
  rw [hm] at h2
  have h3 : p.1 • v = 0 := by
    simpa using (sub_eq_self.mp h2)
  exact hv ((smul_eq_zero.mp h3).resolve_left (ne_of_gt hp))

/-- **The buffered positive-part shear**: translate the transverse coordinate by
`-(max 0 (x₁ - c)) • v`.  It is the identity on the entire collar `{x₁ ≤ c}` (a positive buffer
before the bend), preserves the closed half-space tube, and is a homeomorphism of the model.
This is the collar condition of the ambient elbow/transition construction: the collar is fixed
pointwise **before** the bend, not in an open neighborhood of it. -/
def positiveShearAt (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
  fun p => (p.1, p.2 - (max 0 (p.1 - c)) • v)

/-- The inverse buffered shear. -/
def positiveShearAtInv (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
  fun p => (p.1, p.2 + (max 0 (p.1 - c)) • v)

theorem continuous_positiveShearAt (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    Continuous (positiveShearAt k c v) := by
  apply Continuous.prodMk
  · exact continuous_fst
  · exact continuous_snd.sub
      ((continuous_const.max (continuous_fst.sub continuous_const)).smul continuous_const)

theorem continuous_positiveShearAtInv (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    Continuous (positiveShearAtInv k c v) := by
  apply Continuous.prodMk
  · exact continuous_fst
  · exact continuous_snd.add
      ((continuous_const.max (continuous_fst.sub continuous_const)).smul continuous_const)

/-- The buffered positive-part shear is a homeomorphism of the ambient model. -/
noncomputable def positiveShearAtHomeomorph (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) where
  toFun := positiveShearAt k c v
  invFun := positiveShearAtInv k c v
  left_inv := by
    intro p
    simp only [positiveShearAt, positiveShearAtInv, Prod.mk.injEq, true_and]
    rw [sub_add_cancel]
  right_inv := by
    intro p
    simp only [positiveShearAt, positiveShearAtInv, Prod.mk.injEq, true_and]
    rw [add_sub_cancel_right]
  continuous_toFun := continuous_positiveShearAt k c v
  continuous_invFun := continuous_positiveShearAtInv k c v

/-- The buffered shear fixes the entire collar `{x₁ ≤ c}` pointwise. -/
theorem positiveShearAt_fixes_le (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k))
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ c) :
    positiveShearAt k c v p = p := by
  simp only [positiveShearAt, Prod.mk.injEq, true_and]
  rw [max_eq_left (sub_nonpos.mpr hp), zero_smul, sub_zero]

/-- The buffered shear preserves the closed half-space tube. -/
theorem positiveShearAt_image_HalfSpace (k : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    positiveShearAt k c v '' HalfSpace k = HalfSpace k := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [positiveShearAt, HalfSpace] using hp
  · intro hq
    refine ⟨positiveShearAtInv k c v q, ?_, ?_⟩
    · simpa [positiveShearAtInv, HalfSpace] using hq
    · simp [positiveShearAt, positiveShearAtInv]

/-- **The buffered shear preserves the tube and bends the axis.**  Precomposing an ambient chart
`r.F` with the buffered shear `positiveShearAt k c v` keeps it an open embedding with the
**same tube** (the shear preserves the half-space), while the axis becomes the sheared axis —
the model-side elbow/transition: the collar `{x₁ ≤ c}` is fixed and the outgoing axis is tilted
by `-v`. -/
theorem positiveShearAt_preserves_tube (r : RegularRayChart M k) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    Topology.IsOpenEmbedding (r.F ∘ positiveShearAt k c v) ∧
    (r.F ∘ positiveShearAt k c v) '' HalfSpace k = r.tube := by
  have hshear : Topology.IsOpenEmbedding (positiveShearAt k c v) := by
    have hcont : Continuous (positiveShearAt k c v) := continuous_positiveShearAt k c v
    have hinj : Function.Injective (positiveShearAt k c v) :=
      (positiveShearAtHomeomorph k c v).injective
    have hopen : IsOpenMap (positiveShearAt k c v) :=
      (positiveShearAtHomeomorph k c v).isOpenMap
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  constructor
  · -- composition of open embeddings
    have hcomp : Topology.IsOpenEmbedding (r.F ∘ positiveShearAt k c v) := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact r.openEmbedding.continuous.comp (continuous_positiveShearAt k c v)
      · exact r.openEmbedding.injective.comp (positiveShearAtHomeomorph k c v).injective
      · exact r.openEmbedding.isOpenMap.comp (positiveShearAtHomeomorph k c v).isOpenMap
    exact hcomp
  · -- the tube image is unchanged because the shear permutes the half-space
    rw [show (r.F ∘ positiveShearAt k c v) '' HalfSpace k =
      r.F '' (positiveShearAt k c v '' HalfSpace k) from
      (Set.image_image r.F (positiveShearAt k c v) (HalfSpace k)).symm]
    rw [positiveShearAt_image_HalfSpace]
    exact Set.image_eq_range r.F (HalfSpace k)

/-- **Two elbow transitions composed**: two buffered shears with ordered cutoffs `c₁ ≤ c₂` give
a transition with two bends.  The collar `{x₁ ≤ c₁}` is still fixed pointwise, and the
half-space tube is preserved, so the composite chart has the same tube and a polygonal axis
with breakpoints at `c₁` and `c₂`. -/
def positiveShearAtComp (k : ℕ) (c₁ c₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    ℝ × EuclideanSpace ℝ (Fin k) → ℝ × EuclideanSpace ℝ (Fin k) :=
  positiveShearAt k c₁ v₁ ∘ positiveShearAt k c₂ v₂

/-- The composite of two buffered shears preserves the closed half-space tube. -/
theorem positiveShearAtComp_image_HalfSpace (k : ℕ) (c₁ c₂ : ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    positiveShearAtComp k c₁ c₂ v₁ v₂ '' HalfSpace k = HalfSpace k := by
  rw [positiveShearAtComp, Set.image_comp,
    positiveShearAt_image_HalfSpace, positiveShearAt_image_HalfSpace]

/-- The composite of two ordered buffered shears fixes the collar `{x₁ ≤ c₁}` pointwise. -/
theorem positiveShearAtComp_fixes_le (k : ℕ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (v₁ v₂ : EuclideanSpace ℝ (Fin k))
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ c₁) :
    positiveShearAtComp k c₁ c₂ v₁ v₂ p = p := by
  simp only [positiveShearAtComp, Function.comp_apply]
  rw [positiveShearAt_fixes_le k c₂ v₂ (le_trans hp hc),
    positiveShearAt_fixes_le k c₁ v₁ hp]

/-- **The composite chart at the two-bend transition** has the same tube as the original. -/
theorem positiveShearAtComp_preserves_tube (r : RegularRayChart M k) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    Topology.IsOpenEmbedding (r.F ∘ positiveShearAtComp k c₁ c₂ v₁ v₂) ∧
    (r.F ∘ positiveShearAtComp k c₁ c₂ v₁ v₂) '' HalfSpace k = r.tube := by
  constructor
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact r.openEmbedding.continuous.comp
        ((continuous_positiveShearAt k c₁ v₁).comp (continuous_positiveShearAt k c₂ v₂))
    · exact r.openEmbedding.injective.comp
        (Function.Injective.comp (positiveShearAtHomeomorph k c₁ v₁).injective
          (positiveShearAtHomeomorph k c₂ v₂).injective)
    · exact r.openEmbedding.isOpenMap.comp
        ((positiveShearAtHomeomorph k c₁ v₁).isOpenMap.comp
          (positiveShearAtHomeomorph k c₂ v₂).isOpenMap)
  · rw [Set.image_comp, positiveShearAtComp_image_HalfSpace]
    exact Set.image_eq_range r.F (HalfSpace k)

/-- **A finite sequence of buffered shears**: the transition with `n` bends, composing
`positiveShearAt k (c j) (v j)` for `j < n`. -/
def shearSeq (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) :
    ℕ → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)) :=
  fun n => Nat.rec (fun p => p)
    (fun n rec => fun p => positiveShearAt k (c n) (v n) (rec p)) n

/-- **Closed form of the finite shear sequence**: the first coordinate is unchanged and the
transverse coordinate is translated by the sum of the active cutoff terms.  This is the
polygonal axis formula. -/
theorem shearSeq_apply (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (shearSeq k c v n p).1 = p.1 ∧
    (shearSeq k c v n p).2 =
      p.2 - ∑ j ∈ Finset.range n, (max 0 (p.1 - c j)) • v j := by
  induction n with
  | zero => simp [shearSeq]
  | succ n ih =>
      have h1 := ih
      have hstep : shearSeq k c v (n + 1) p =
          positiveShearAt k (c n) (v n) (shearSeq k c v n p) := rfl
      rw [hstep]
      constructor
      · simp only [positiveShearAt]
        exact h1.1
      · simp only [positiveShearAt]
        rw [h1.1, h1.2, Finset.sum_range_succ]
        exact sub_sub ..

/-- The finite shear sequence preserves the closed half-space tube. -/
theorem shearSeq_image_HalfSpace (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) :
    ∀ n, shearSeq k c v n '' HalfSpace k = HalfSpace k
  | 0 => by simp [shearSeq]
  | n + 1 => by
      have hstep : (fun p => positiveShearAt k (c n) (v n) (shearSeq k c v n p)) ''
          HalfSpace k =
          positiveShearAt k (c n) (v n) '' (shearSeq k c v n '' HalfSpace k) :=
        (Set.image_image (positiveShearAt k (c n) (v n)) (shearSeq k c v n)
          (HalfSpace k)).symm
      change (fun p => positiveShearAt k (c n) (v n) (shearSeq k c v n p)) ''
        HalfSpace k = HalfSpace k
      rw [hstep, shearSeq_image_HalfSpace k c v n, positiveShearAt_image_HalfSpace]

/-- The finite shear sequence fixes the collar `{x₁ ≤ c 0}` pointwise when the first cutoff is
minimal. -/
theorem shearSeq_fixes_collar (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k))
    (hc : ∀ j, c 0 ≤ c j) (n : ℕ) {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ c 0) :
    shearSeq k c v n p = p := by
  have h := shearSeq_apply k c v n p
  refine Prod.ext h.1 ?_
  rw [h.2]
  have hzero : ∀ j ∈ Finset.range n, (max 0 (p.1 - c j)) • v j = 0 := by
    intro j hj
    rw [max_eq_left (sub_nonpos.mpr (le_trans hp (hc j))), zero_smul]
  rw [Finset.sum_eq_zero hzero, sub_zero]

/-- The finite shear sequence as a homeomorphism of the ambient model (recursively composed
single-shear homeomorphisms). -/
noncomputable def shearSeqHomeomorph (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) :
    ℕ → (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
  fun n => Nat.rec (Homeomorph.refl _)
    (fun n rec => rec.trans (positiveShearAtHomeomorph k (c n) (v n))) n

/-- The pointwise function of the homeomorphism is the shear sequence. -/
theorem shearSeqHomeomorph_apply (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k))
    (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    shearSeqHomeomorph k c v n p = shearSeq k c v n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      -- one step of both definitions
      have hrec : shearSeqHomeomorph k c v (n + 1) =
          (shearSeqHomeomorph k c v n).trans (positiveShearAtHomeomorph k (c n) (v n)) := rfl
      rw [hrec, Homeomorph.trans_apply, ih]
      rfl

/-- The finite shear sequence as a homeomorphism of the closed half-space tube. -/
noncomputable def shearSeqHalfHomeomorph (k : ℕ) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k) where
  toFun := fun p => ⟨shearSeq k c v n p.1, by
    have h : shearSeq k c v n p.1 ∈ shearSeq k c v n '' HalfSpace k := ⟨p.1, p.2, rfl⟩
    rwa [shearSeq_image_HalfSpace k c v n] at h⟩
  invFun := fun p => ⟨(shearSeqHomeomorph k c v n).symm p.1, by
    have hinj : Function.Injective (shearSeq k c v n) := by
      intro a b hab
      have h' : shearSeqHomeomorph k c v n a = shearSeqHomeomorph k c v n b := by
        rw [shearSeqHomeomorph_apply, shearSeqHomeomorph_apply]; exact hab
      exact (shearSeqHomeomorph k c v n).injective h'
    have hmem : shearSeq k c v n ((shearSeqHomeomorph k c v n).symm p.1) ∈ HalfSpace k := by
      rw [← shearSeqHomeomorph_apply, Homeomorph.apply_symm_apply]
      exact p.2
    have hx : (shearSeqHomeomorph k c v n).symm p.1 ∈ shearSeq k c v n ⁻¹' HalfSpace k := hmem
    have hpre : shearSeq k c v n ⁻¹' HalfSpace k = HalfSpace k := by
      ext x
      constructor
      · intro hx
        have hx' : shearSeq k c v n x ∈ shearSeq k c v n '' HalfSpace k := by
          rw [shearSeq_image_HalfSpace k c v n]; exact hx
        obtain ⟨y, hy, hyx⟩ := hx'
        have : y = x := hinj hyx
        rwa [this] at hy
      · intro hx
        have hx' : shearSeq k c v n x ∈ shearSeq k c v n '' HalfSpace k := ⟨x, hx, rfl⟩
        rwa [shearSeq_image_HalfSpace k c v n] at hx'
    rwa [hpre] at hx⟩
  left_inv := by
    intro p
    apply Subtype.ext
    show (shearSeqHomeomorph k c v n).symm (shearSeq k c v n p.1) = p.1
    rw [← shearSeqHomeomorph_apply k c v n p.1]
    exact (shearSeqHomeomorph k c v n).symm_apply_apply p.1
  right_inv := by
    intro p
    apply Subtype.ext
    show shearSeq k c v n ((shearSeqHomeomorph k c v n).symm p.1) = p.1
    rw [← shearSeqHomeomorph_apply k c v n ((shearSeqHomeomorph k c v n).symm p.1)]
    exact (shearSeqHomeomorph k c v n).apply_symm_apply p.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hcont : Continuous (shearSeq k c v n) := by
      rw [show shearSeq k c v n = (shearSeqHomeomorph k c v n : _ → _) by
        funext p; exact (shearSeqHomeomorph_apply k c v n p).symm]
      exact (shearSeqHomeomorph k c v n).continuous
    exact hcont.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (shearSeqHomeomorph k c v n).symm.continuous.comp continuous_subtype_val

theorem continuous_shearSeq (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    Continuous (shearSeq k c v n) := by
  rw [show shearSeq k c v n = (shearSeqHomeomorph k c v n : _ → _) by
    funext p; exact (shearSeqHomeomorph_apply k c v n p).symm]
  exact (shearSeqHomeomorph k c v n).continuous

theorem injective_shearSeq (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    Function.Injective (shearSeq k c v n) := by
  rw [show shearSeq k c v n = (shearSeqHomeomorph k c v n : _ → _) by
    funext p; exact (shearSeqHomeomorph_apply k c v n p).symm]
  exact (shearSeqHomeomorph k c v n).injective

theorem isOpenMap_shearSeq (k : ℕ) (c : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    IsOpenMap (shearSeq k c v n) := by
  rw [show shearSeq k c v n = (shearSeqHomeomorph k c v n : _ → _) by
    funext p; exact (shearSeqHomeomorph_apply k c v n p).symm]
  exact (shearSeqHomeomorph k c v n).isOpenMap

/-- **The polygonal ray tube chart**: an ambient chart whose ray is the polygonal axis obtained
from a finite shear sequence, with the **same tube** as the original chart.  This is the
finitely-bent locally flat ray inside a fixed closed normal tube. -/
noncomputable def RegularRayChart.shearSeqChart (r : RegularRayChart M k) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) : RegularRayChart M k where
  ray := fun t => r.F (shearSeq k c v n (1 + (t : ℝ), 0))
  F := r.F ∘ shearSeq k c v n
  openEmbedding := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact r.openEmbedding.continuous.comp (continuous_shearSeq k c v n)
    · exact r.openEmbedding.injective.comp (injective_shearSeq k c v n)
    · exact r.openEmbedding.isOpenMap.comp (isOpenMap_shearSeq k c v n)
  properHalf := by
    show IsProperMap (fun x : ↥(HalfSpace k) => r.F (shearSeq k c v n x.1))
    exact r.properHalf.comp (shearSeqHalfHomeomorph k c v n).isProperMap
  axis := by
    intro t ht
    rfl

/-- The polygonal chart has the same tube as the original chart. -/
theorem RegularRayChart.shearSeqChart_tube (r : RegularRayChart M k) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    (r.shearSeqChart c v n).tube = r.tube := by
  have h1 : (r.shearSeqChart c v n).tube =
      (fun y => (r.F ∘ shearSeq k c v n) y) '' HalfSpace k :=
    (Set.image_eq_range (fun y => (r.F ∘ shearSeq k c v n) y) (HalfSpace k)).symm
  rw [h1, Set.image_comp, shearSeq_image_HalfSpace k c v n]
  exact Set.image_eq_range r.F (HalfSpace k)

/-- **The model chart with a two-bend polygonal ray** (same tube as the straight model chart). -/
noncomputable def modelBentRayChart (k : ℕ) [NeZero k] :
    RegularRayChart (ℝ × EuclideanSpace ℝ (Fin k)) k :=
  (modelRegularRayChart k).shearSeqChart (fun _ => 1)
    (fun _ => EuclideanSpace.single (0 : Fin k) 1) 2

/-- The bent-ray model chart has the closed half-space as its tube. -/
theorem modelBentRayChart_tube (k : ℕ) [NeZero k] :
    (modelBentRayChart k).tube = HalfSpace k := by
  rw [modelBentRayChart, RegularRayChart.shearSeqChart_tube]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

/-- The reserved geometric hypothesis holds for the bent-ray model chart. -/
theorem modelBentRayStraighteningExists (k : ℕ) [NeZero k] :
    RayStraighteningExists (ℝ × EuclideanSpace ℝ (Fin k)) k Unit
      (fun _ => (modelBentRayChart k).ray) (fun _ => univ) := by
  intro i
  exact ⟨modelBentRayChart k, rfl, fun _ _ => Set.mem_univ _⟩

/-- **End-to-end bent-ray model instance**: the conditional producer applies to the polygonal
(bent) ray, yielding a `RayTubeChartFamily` with the tube inside the corridor. -/
theorem modelBentRayTubeChartFamily (k : ℕ) [NeZero k] :
    ∃ F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit,
      ∀ i, (F.chart i).T ⊆ (fun _ => univ : Unit → Set (ℝ × EuclideanSpace ℝ (Fin k))) i := by
  refine produce_rayTubeChartFamily (fun _ => (modelBentRayChart k).ray) (fun _ => univ)
    ?_ ?_ (modelBentRayStraighteningExists k)
  · intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- The finite shear sequence fixes a point whose first coordinate lies below every cutoff. -/
theorem shearSeq_fixes_of_le (k : ℕ) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ)
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : ∀ j, p.1 ≤ c j) :
    shearSeq k c v n p = p := by
  have h := shearSeq_apply k c v n p
  refine Prod.ext h.1 ?_
  rw [h.2]
  have hzero : ∀ j ∈ Finset.range n, (max 0 (p.1 - c j)) • v j = 0 := by
    intro j hj
    rw [max_eq_left (sub_nonpos.mpr (hp j)), zero_smul]
  rw [Finset.sum_eq_zero hzero, sub_zero]

/-- **Preassigned-collar preservation**: if every cutoff is at least `1`, the finite shear
sequence fixes the incoming collar `{x₁ ≤ 1}` pointwise (in particular the center `(1,0)`).
This is the exact-matching property for a preassigned transition/collar: the correction acts
only beyond the center. -/
theorem shearSeq_fixes_collar_one (k : ℕ) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (hc : ∀ j, 1 ≤ c j) (n : ℕ)
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ 1) :
    shearSeq k c v n p = p :=
  shearSeq_fixes_of_le k c v n (fun j => le_trans hp (hc j))

/-- **The polygonal chart fixes the original center** when all cutoffs are at least `1`. -/
theorem RegularRayChart.shearSeqChart_center (r : RegularRayChart M k) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) (hc : ∀ j, 1 ≤ c j) :
    (r.shearSeqChart c v n).F (1, 0) = r.F (1, 0) := by
  show r.F (shearSeq k c v n (1, 0)) = r.F (1, 0)
  rw [shearSeq_fixes_collar_one k c v hc n (le_refl (1 : ℝ))]

/-- **The polygonal chart fixes the incoming collar of the original chart** pointwise when all
cutoffs are at least `1`. -/
theorem RegularRayChart.shearSeqChart_fixes_collar (r : RegularRayChart M k) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) (hc : ∀ j, 1 ≤ c j)
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : p.1 ≤ 1) :
    (r.shearSeqChart c v n).F p = r.F p := by
  show r.F (shearSeq k c v n p) = r.F p
  rw [shearSeq_fixes_collar_one k c v hc n hp]

/-- **Quantitative deviation bound for the polygonal axis**: the transverse displacement of the
finite shear sequence is bounded by the sum of the active cutoff terms times the shear
magnitudes.  In particular small shears give a controlled perturbation of the axis. -/
theorem shearSeq_deviation_bound (k : ℕ) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    ‖(shearSeq k c v n p).2 - p.2‖ ≤
      ∑ j ∈ Finset.range n, max 0 (p.1 - c j) * ‖v j‖ := by
  have h := (shearSeq_apply k c v n p).2
  rw [h]
  have hneg : (p.2 - ∑ j ∈ Finset.range n, max 0 (p.1 - c j) • v j) - p.2 =
      -(∑ j ∈ Finset.range n, max 0 (p.1 - c j) • v j) := by
    abel
  rw [hneg, norm_neg]
  calc ‖∑ j ∈ Finset.range n, max 0 (p.1 - c j) • v j‖
      ≤ ∑ j ∈ Finset.range n, ‖max 0 (p.1 - c j) • v j‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.range n, max 0 (p.1 - c j) * ‖v j‖ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]

/-- If the deviation bound is below `r`, the polygonal axis stays within the transverse radius
`r` of the original axis. -/
theorem shearSeq_deviation_lt (k : ℕ) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) {r : ℝ}
    (h : ∑ j ∈ Finset.range n, max 0 (p.1 - c j) * ‖v j‖ < r) :
    ‖(shearSeq k c v n p).2 - p.2‖ < r :=
  lt_of_le_of_lt (shearSeq_deviation_bound k c v n p) h

/-- The restriction of a tube-preserving ambient model homeomorphism to the closed half-space. -/
noncomputable def halfHomeomorphOf {k : ℕ}
    (h : (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    (hH : h '' HalfSpace k = HalfSpace k) : ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k) where
  toFun := fun p => ⟨h p.1, by
    have hm : h p.1 ∈ h '' HalfSpace k := ⟨p.1, p.2, rfl⟩
    rwa [hH] at hm⟩
  invFun := fun p => ⟨h.symm p.1, by
    have hinj : Function.Injective h := h.injective
    have hpre : h ⁻¹' HalfSpace k = HalfSpace k := by
      ext x
      constructor
      · intro hx
        have hx' : h x ∈ h '' HalfSpace k := by rw [hH]; exact hx
        obtain ⟨y, hy, hyx⟩ := hx'
        have : y = x := hinj hyx
        rwa [this] at hy
      · intro hx
        have hx' : h x ∈ h '' HalfSpace k := ⟨x, hx, rfl⟩
        rwa [hH] at hx'
    have hm : h (h.symm p.1) ∈ HalfSpace k := by
      rw [Homeomorph.apply_symm_apply]
      exact p.2
    have hx : h.symm p.1 ∈ h ⁻¹' HalfSpace k := hm
    rwa [hpre] at hx⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact h.symm_apply_apply p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact h.apply_symm_apply p.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact h.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact h.symm.continuous.comp continuous_subtype_val

/-- **Tube-preserving model homeomorphisms transfer ambient charts**: composing a
`RegularRayChart` with any model homeomorphism that preserves the closed half-space gives
another `RegularRayChart` with the **same tube** (and the transformed ray).  This is the
interoperability interface for any geometric correction map supplied by another worker. -/
theorem RegularRayChart.compHom (r : RegularRayChart M k)
    (h : (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    (hH : h '' HalfSpace k = HalfSpace k) :
    ∃ r' : RegularRayChart M k, r'.F = r.F ∘ h ∧ r'.tube = r.tube := by
  refine ⟨{ ray := fun t => r.F (h (1 + (t : ℝ), 0))
            F := r.F ∘ h
            openEmbedding := ?_
            properHalf := ?_
            axis := by intro t ht; rfl }, rfl, ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact r.openEmbedding.continuous.comp h.continuous
    · exact r.openEmbedding.injective.comp h.injective
    · exact r.openEmbedding.isOpenMap.comp h.isOpenMap
  · have hcomp : IsProperMap ((fun x : ↥(HalfSpace k) => r.F x.1) ∘
        halfHomeomorphOf h hH) :=
      r.properHalf.comp (halfHomeomorphOf h hH).isProperMap
    convert hcomp using 2
    simp only [halfHomeomorphOf]
    rfl
  · show Set.range (fun x : ↥(HalfSpace k) => (r.F ∘ h) x.1) = r.tube
    rw [← Set.image_eq_range (fun y => (r.F ∘ h) y) (HalfSpace k)]
    rw [Set.image_comp, hH]
    exact Set.image_eq_range r.F (HalfSpace k)

/-- **Protected chart extension** — the elementary consumer step of the protected-polyhedron
engulfing producer (Codex's reuse audit): if an ambient homeomorphism `H` fixes a protected set
`C` pointwise, then `H ∘ j` is again an open embedding and agrees with `j` on the whole
preimage of `C`.  This is the compiled interface between an engulfing/homeomorphism producer
and the chart machinery, with no extra hypothesis on `j` beyond being an open embedding. -/
theorem protected_chart_extension
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    (j : ℝ × EuclideanSpace ℝ (Fin k) → M) (hj : Topology.IsOpenEmbedding j)
    (H : M ≃ₜ M) {C : Set M} (hC : ∀ x ∈ C, H x = x) :
    Topology.IsOpenEmbedding (H ∘ j) ∧
    (∀ x, j x ∈ C → (H ∘ j) x = j x) := by
  constructor
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact H.continuous.comp hj.continuous
    · exact H.injective.comp hj.injective
    · exact H.isOpenMap.comp hj.isOpenMap
  · intro x hx
    exact hC (j x) hx

/-- The extended chart has the same image on the protected preimage as the original chart. -/
theorem protected_chart_extension_image
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    (j : ℝ × EuclideanSpace ℝ (Fin k) → M) (H : M ≃ₜ M) {C : Set M}
    (hC : ∀ x ∈ C, H x = x) :
    (H ∘ j) '' (j ⁻¹' C) = j '' (j ⁻¹' C) := by
  apply Set.image_congr
  intro x hx
  exact hC (j x) hx

/-- **Explicit polygonal ray formula**: the ray of the shear-sequence chart at parameter `t`
is the original chart evaluated at the explicit model point
`(1 + t, - Σ_j max 0 (1 + t - c_j) • v_j)`.  This is the concrete axis formula the producer
reads off. -/
theorem RegularRayChart.shearSeqChart_ray_apply (r : RegularRayChart M k) (c : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (r.shearSeqChart c v n).ray ⟨t, ht⟩ =
      r.F (1 + t, -(∑ j ∈ Finset.range n, max 0 ((1 + t) - c j) • v j)) := by
  show r.F (shearSeq k c v n (1 + t, 0)) =
    r.F (1 + t, -(∑ j ∈ Finset.range n, max 0 ((1 + t) - c j) • v j))
  have h := shearSeq_apply k c v n ((1 + t : ℝ), 0)
  have hpair : shearSeq k c v n (1 + t, 0) =
      (1 + t, -(∑ j ∈ Finset.range n, max 0 ((1 + t) - c j) • v j)) := by
    refine Prod.ext h.1 ?_
    rw [h.2]
    simp
  rw [hpair]

/-- **Target-side gauge fixing the tube**: an ambient homeomorphism that fixes the tube
pointwise produces another `RegularRayChart` with the **same tube**, the same model coordinates
on the whole half-space, and the transformed ray.  This is the dual of `compHom` (which acts on
the model side) and lets collar/transition adjustments be made in the ambient space without
changing the tube chart data. -/
theorem RegularRayChart.targetHom (r : RegularRayChart M k) (H : M ≃ₜ M)
    (hH : ∀ x ∈ r.tube, H x = x) :
    ∃ r' : RegularRayChart M k,
      r'.F = H ∘ r.F ∧ r'.tube = r.tube ∧
      (∀ x : ↥(HalfSpace k), r'.F x.1 = r.F x.1) := by
  have hfix : ∀ x : ↥(HalfSpace k), H (r.F x.1) = r.F x.1 := by
    intro x
    exact hH (r.F x.1) ⟨x, rfl⟩
  refine ⟨{ ray := fun t => H (r.ray t)
            F := H ∘ r.F
            openEmbedding := ?_
            properHalf := ?_
            axis := ?_ }, rfl, ?_, ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact H.continuous.comp r.openEmbedding.continuous
    · exact H.injective.comp r.openEmbedding.injective
    · exact H.isOpenMap.comp r.openEmbedding.isOpenMap
  · show IsProperMap (fun x : ↥(HalfSpace k) => H (r.F x.1))
    exact H.isProperMap.comp r.properHalf
  · intro t ht
    show H (r.F (1 + (t : ℝ), 0)) = H (r.ray ⟨t, ht⟩)
    rw [r.axis t ht]
  · show Set.range (fun x : ↥(HalfSpace k) => (H ∘ r.F) x.1) = r.tube
    rw [show Set.range (fun x : ↥(HalfSpace k) => (H ∘ r.F) x.1) =
        H '' r.tube from ?_]
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hH x hx]
      · intro hy
        exact ⟨y, hy, hH y hy⟩
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨r.F x.1, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := hz
        exact ⟨x, rfl⟩
  · intro x
    exact hfix x

/-- **The family constructor from given regular ray charts**: if the geometric producer supplies
a `RegularRayChart` per tube with pairwise disjoint tubes and local finiteness, the
`RayTubeChartFamily` (and hence both p. 309 conclusions) follows directly.  This is the
convenience API for the geometry worker; `produce_rayTubeChartFamily` remains the version from
the reserved straightening hypothesis. -/
theorem exists_rayTubeChartFamily_of_regular
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (R : ι → RegularRayChart M k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i).tube (R j).tube)
    (hlf : LocallyFinite fun i => (R i).tube) :
    ∃ F : RayTubeChartFamily M k ι, ∀ i, (F.chart i).T = (R i).tube := by
  refine ⟨⟨fun i => (R i).toRayTubeChart, ?_, ?_⟩, fun i => rfl⟩
  · intro i j hij
    change Disjoint (RegularRayChart.tube (R i)) (RegularRayChart.tube (R j))
    exact hdisj i j hij
  · change LocallyFinite fun i => RegularRayChart.tube (R i)
    exact hlf

/-- The reflection `(x₁, x₂) ↦ (-x₁ - 1, x₂)` of the ambient model (self-inverse). -/
def modelMirrorFun (k : ℕ) : (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)) :=
  fun p => (-(p.1) - 1, p.2)

/-- The reflection as a homeomorphism. -/
noncomputable def modelMirrorHomeomorph (k : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) where
  toFun := modelMirrorFun k
  invFun := modelMirrorFun k
  left_inv := by
    intro p
    simp only [modelMirrorFun, Prod.mk.injEq, true_and]
    ring
  right_inv := by
    intro p
    simp only [modelMirrorFun, Prod.mk.injEq, true_and]
    ring
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_fst.neg.sub continuous_const)
    · exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (continuous_fst.neg.sub continuous_const)
    · exact continuous_snd

/-- The **mirrored tube chart**: the model with the chart the reflection and the tube the
opposite closed half-space `{x₁ ≤ -1}`, centered at `(-2, 0)`. -/
noncomputable def modelMirrorRayTubeChart (k : ℕ) :
    RayTubeChart (ℝ × EuclideanSpace ℝ (Fin k)) k where
  U := univ
  hUopen := isOpen_univ
  φ := (Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (modelMirrorHomeomorph k)
  T := {q | q.1 ≤ -1}
  hTU := by intro x hx; exact Set.mem_univ _
  hTclosed := isClosed_le continuous_fst continuous_const
  hT := by
    intro x
    have hx : x.1.1 ≤ -1 := x.2
    show modelMirrorFun k x.1 ∈ HalfSpace k
    simp only [modelMirrorFun, HalfSpace, Set.mem_setOf_eq]
    linarith
  hcov := by
    intro y hy
    have hy' : (modelMirrorFun k y.1).1 ≥ 0 := hy
    show y.1.1 ≤ -1
    simp only [modelMirrorFun] at hy'
    linarith
  p := ((Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (modelMirrorHomeomorph k)).symm (1, 0)
  hpU := Set.mem_univ _
  hcenter := by
    show (Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (modelMirrorHomeomorph k)
      (((Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (modelMirrorHomeomorph k)).symm (1, 0)) = (1, 0)
    exact Homeomorph.apply_symm_apply _ _

/-- The tube of the straight model chart is the closed half-space. -/
theorem modelRegularRayChart_tube (k : ℕ) :
    (modelRegularRayChart k).tube = HalfSpace k := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

/-- **A two-tube model family**: the straight half-space chart and the mirrored chart have
disjoint closed tubes (`{x₁ ≥ 0}` and `{x₁ ≤ -1}`), giving a genuine multi-tube
`RayTubeChartFamily` and hence both p. 309 conclusions. -/
noncomputable def modelTwoTubeFamily (k : ℕ) :
    RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k (Fin 2) where
  chart := fun i => if i = 0 then (modelRegularRayChart k).toRayTubeChart
    else modelMirrorRayTubeChart k
  hdisj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · -- tube 0 = HalfSpace, tube 1 = {q.1 ≤ -1}
      show Disjoint ((modelRegularRayChart k).toRayTubeChart.T)
        (modelMirrorRayTubeChart k).T
      rw [show (modelRegularRayChart k).toRayTubeChart.T = HalfSpace k from
        modelRegularRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [HalfSpace, Set.mem_setOf_eq] at hx
      change x.1 ≤ -1 at hx'
      linarith
    · -- i = 1, j = 0: symmetric
      show Disjoint (modelMirrorRayTubeChart k).T ((modelRegularRayChart k).toRayTubeChart.T)
      rw [show (modelRegularRayChart k).toRayTubeChart.T = HalfSpace k from
        modelRegularRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      change x.1 ≤ -1 at hx
      simp only [HalfSpace, Set.mem_setOf_eq] at hx'
      linarith
    · exact absurd rfl hij
  hlf := locallyFinite_of_finite _

/-- **The two-tube family's push-off conclusion** (end-to-end multi-tube instance). -/
theorem modelTwoTube_pushoff (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (⋃ i, ((modelTwoTubeFamily k).chart i).toTubeChart.D) :=
  (modelTwoTubeFamily k).toGlobalIsotopy

/-- **The two-tube family's companion conclusion**. -/
theorem modelTwoTube_companion (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, ((modelTwoTubeFamily k).chart i).toTubeChart.D))
        (⋃ i, ((modelTwoTubeFamily k).chart i).toTubeChart.D) :=
  (modelTwoTubeFamily k).toHomeomorphismCompanion

/-- **A two-tube family with a bent ray**: the bent-ray chart (polygonal axis, tube the closed
half-space) and the mirrored chart (tube `{x₁ ≤ -1}`).  This combines the genuinely bent-ray
instance with the multi-tube setting. -/
noncomputable def modelTwoTubeBentFamily (k : ℕ) [NeZero k] :
    RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k (Fin 2) where
  chart := fun i => if i = 0 then (modelBentRayChart k).toRayTubeChart
    else modelMirrorRayTubeChart k
  hdisj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint ((modelBentRayChart k).toRayTubeChart.T) (modelMirrorRayTubeChart k).T
      rw [show (modelBentRayChart k).toRayTubeChart.T = HalfSpace k from modelBentRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [HalfSpace, Set.mem_setOf_eq] at hx
      change x.1 ≤ -1 at hx'
      linarith
    · show Disjoint (modelMirrorRayTubeChart k).T ((modelBentRayChart k).toRayTubeChart.T)
      rw [show (modelBentRayChart k).toRayTubeChart.T = HalfSpace k from modelBentRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      change x.1 ≤ -1 at hx
      simp only [HalfSpace, Set.mem_setOf_eq] at hx'
      linarith
    · exact absurd rfl hij
  hlf := locallyFinite_of_finite _

/-- The bent two-tube family's push-off conclusion. -/
theorem modelTwoTubeBent_pushoff (k : ℕ) [NeZero k] :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (⋃ i, ((modelTwoTubeBentFamily k).chart i).toTubeChart.D) :=
  (modelTwoTubeBentFamily k).toGlobalIsotopy

/-- The bent two-tube family's companion conclusion. -/
theorem modelTwoTubeBent_companion (k : ℕ) [NeZero k] :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, ((modelTwoTubeBentFamily k).chart i).toTubeChart.D))
        (⋃ i, ((modelTwoTubeBentFamily k).chart i).toTubeChart.D) :=
  (modelTwoTubeBentFamily k).toHomeomorphismCompanion

/-- **Re-chart a tube by a model-side correction**: composing the chart with a model
homeomorphism that preserves the closed half-space and fixes the center gives another
`RayTubeChart` with the same tube and center. -/
noncomputable def RayTubeChart.rechart (C : RayTubeChart M k)
    (h : (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    (hH : h '' HalfSpace k = HalfSpace k) (hc : h (1, 0) = (1, 0)) :
    RayTubeChart M k where
  U := C.U
  hUopen := C.hUopen
  φ := C.φ.trans h
  T := C.T
  hTU := C.hTU
  hTclosed := C.hTclosed
  hT := by
    intro x
    have hx : C.φ ⟨x.1, C.hTU x.2⟩ ∈ HalfSpace k := C.hT x
    have himg : h (C.φ ⟨x.1, C.hTU x.2⟩) ∈ h '' HalfSpace k := Set.mem_image_of_mem h hx
    rwa [hH] at himg
  hcov := by
    intro y hy
    have hpre : h ⁻¹' HalfSpace k = HalfSpace k := by
      ext x
      constructor
      · intro hx
        have hx' : h x ∈ h '' HalfSpace k := by rw [hH]; exact hx
        obtain ⟨z, hz, hzx⟩ := hx'
        have : z = x := h.injective hzx
        rwa [this] at hz
      · intro hx
        have hx' : h x ∈ h '' HalfSpace k := ⟨x, hx, rfl⟩
        rwa [hH] at hx'
    exact C.hcov y (by
      have : C.φ y ∈ h ⁻¹' HalfSpace k := hy
      rwa [hpre] at this)
  p := C.p
  hpU := C.hpU
  hcenter := by
    show h (C.φ ⟨C.p, C.hpU⟩) = (1, 0)
    rw [C.hcenter, hc]

/-- **Family-level re-charting**: applying per-chart model-side corrections (preserving the
half-space and fixing the center) re-charts the whole family with the same tubes, so the
disjointness and local finiteness transfer. -/
noncomputable def RayTubeChartFamily.rechart (F : RayTubeChartFamily M k ι)
    (h : ι → (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    (hH : ∀ i, h i '' HalfSpace k = HalfSpace k)
    (hc : ∀ i, h i (1, 0) = (1, 0)) : RayTubeChartFamily M k ι where
  chart := fun i => (F.chart i).rechart (h i) (hH i) (hc i)
  hdisj := by
    intro i j hij
    exact F.hdisj i j hij
  hlf := F.hlf

/-- **The mirrored bent chart**: the bent chart's ambient map composed with the reflection, a
genuinely bent chart whose tube is the opposite closed half-space `{x₁ ≤ -1}`. -/
noncomputable def modelMirrorBentChart (k : ℕ) [NeZero k] :
    RegularRayChart (ℝ × EuclideanSpace ℝ (Fin k)) k where
  ray := fun t => modelMirrorFun k ((modelBentRayChart k).F (1 + (t : ℝ), 0))
  F := fun p => modelMirrorFun k ((modelBentRayChart k).F p)
  openEmbedding := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (modelMirrorHomeomorph k).continuous.comp (modelBentRayChart k).openEmbedding.continuous
    · exact (modelMirrorHomeomorph k).injective.comp (modelBentRayChart k).openEmbedding.injective
    · exact (modelMirrorHomeomorph k).isOpenMap.comp (modelBentRayChart k).openEmbedding.isOpenMap
  properHalf := by
    show IsProperMap (fun x : ↥(HalfSpace k) =>
      modelMirrorFun k ((modelBentRayChart k).F (x.1)))
    have hcomp : IsProperMap ((modelMirrorHomeomorph k) ∘
        fun x : ↥(HalfSpace k) => (modelBentRayChart k).F (x.1)) :=
      (modelMirrorHomeomorph k).isProperMap.comp (modelBentRayChart k).properHalf
    convert hcomp using 2
    rfl
  axis := by
    intro t ht
    rfl

/-- The reflection is an involution. -/
theorem modelMirrorFun_involutive (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    modelMirrorFun k (modelMirrorFun k p) = p := by
  simp only [modelMirrorFun, Prod.mk.injEq, true_and]
  ring

/-- The mirrored bent chart's tube lies in the opposite closed half-space. -/
theorem modelMirrorBentChart_tube_subset (k : ℕ) [NeZero k] :
    (modelMirrorBentChart k).tube ⊆ {q | q.1 ≤ -1} := by
  rintro q ⟨x, rfl⟩
  have hx : (modelBentRayChart k).F x.1 ∈ HalfSpace k := by
    have hm : (modelBentRayChart k).F x.1 ∈ (modelBentRayChart k).tube := ⟨x, rfl⟩
    rwa [modelBentRayChart_tube k] at hm
  change (modelMirrorFun k ((modelBentRayChart k).F x.1)).1 ≤ -1
  simp only [modelMirrorFun, HalfSpace, Set.mem_setOf_eq] at hx ⊢
  linarith

/-- **A two-family with two genuinely bent rays**: the two-bend shear chart (tube `{x₁ ≥ 0}`)
and its mirrored version (tube `{x₁ ≤ -1}`). -/
noncomputable def modelTwoBentFamily (k : ℕ) [NeZero k] :
    RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k (Fin 2) where
  chart := fun i => if i = 0 then (modelBentRayChart k).toRayTubeChart
    else (modelMirrorBentChart k).toRayTubeChart
  hdisj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint ((modelBentRayChart k).toRayTubeChart.T)
        ((modelMirrorBentChart k).toRayTubeChart.T)
      rw [show (modelBentRayChart k).toRayTubeChart.T = HalfSpace k from modelBentRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [HalfSpace, Set.mem_setOf_eq] at hx
      have hx'' : x.1 ≤ -1 := modelMirrorBentChart_tube_subset k hx'
      linarith
    · show Disjoint ((modelMirrorBentChart k).toRayTubeChart.T)
        ((modelBentRayChart k).toRayTubeChart.T)
      rw [show (modelBentRayChart k).toRayTubeChart.T = HalfSpace k from modelBentRayChart_tube k]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [HalfSpace, Set.mem_setOf_eq] at hx'
      have hx'' : x.1 ≤ -1 := modelMirrorBentChart_tube_subset k hx
      linarith
    · exact absurd rfl hij
  hlf := locallyFinite_of_finite _

/-- The two-bent family's push-off conclusion. -/
theorem modelTwoBent_pushoff (k : ℕ) [NeZero k] :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (⋃ i, ((modelTwoBentFamily k).chart i).toTubeChart.D) :=
  (modelTwoBentFamily k).toGlobalIsotopy

/-- The two-bent family's companion conclusion. -/
theorem modelTwoBent_companion (k : ℕ) [NeZero k] :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)), ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, ((modelTwoBentFamily k).chart i).toTubeChart.D))
        (⋃ i, ((modelTwoBentFamily k).chart i).toTubeChart.D) :=
  (modelTwoBentFamily k).toHomeomorphismCompanion

/-- **The anchored family from a tube-chart family**: every `RayTubeChart` carries the center
data, so a `RayTubeChartFamily` is also an `AnchoredFlatChartFamily`; this makes the anchored
center/disc lemmas available for any family (and for both consumers). -/
noncomputable def RayTubeChartFamily.toAnchoredFlatChartFamily
    (F : RayTubeChartFamily M k ι)
    (hUlf : LocallyFinite fun i => (F.chart i).U) : AnchoredFlatChartFamily M k ι where
  U := fun i => (F.chart i).U
  hUopen := fun i => (F.chart i).hUopen
  φ := fun i => (F.chart i).φ
  T := fun i => (F.chart i).T
  hTU := fun i => (F.chart i).hTU
  hTclosed := fun i => (F.chart i).hTclosed
  hT := fun i => (F.chart i).hT
  hcov := fun i => (F.chart i).hcov
  hdisj := by
    intro i j hij
    exact F.hdisj i j hij
  hUlf := hUlf
  p := fun i => (F.chart i).p
  hpU := fun i => (F.chart i).hpU
  hcenter := fun i => (F.chart i).hcenter

/-- The family's original center lies in the family tube. -/
theorem RayTubeChartFamily.center_mem_tube (F : RayTubeChartFamily M k ι)
    (hUlf : LocallyFinite fun i => (F.chart i).U) (i : ι) :
    (F.chart i).p ∈ (F.chart i).T :=
  AnchoredFlatChartFamily.center_mem_tube (F.toAnchoredFlatChartFamily hUlf) i

/-- The family's original center lies in the derived disc. -/
theorem RayTubeChartFamily.center_mem_D (F : RayTubeChartFamily M k ι)
    (hUlf : LocallyFinite fun i => (F.chart i).U) (i : ι) :
    (F.chart i).p ∈ (F.toAnchoredFlatChartFamily hUlf).toChartFamilyData.D i :=
  AnchoredFlatChartFamily.center_mem_D (F.toAnchoredFlatChartFamily hUlf) i

/-- The family's original center is an interior point of the derived disc. -/
theorem RayTubeChartFamily.center_mem_interior_D (F : RayTubeChartFamily M k ι)
    (hUlf : LocallyFinite fun i => (F.chart i).U) (i : ι) :
    (F.chart i).p ∈ interior ((F.toAnchoredFlatChartFamily hUlf).toChartFamilyData.D i) :=
  AnchoredFlatChartFamily.center_mem_interior_D (F.toAnchoredFlatChartFamily hUlf) i

/-- **Concrete anchored-family instance for the two-tube family**: the chart domains are all of
the model, so the family is anchored and the center lemmas apply to its charts. -/
theorem modelTwoTube_center (k : ℕ) :
    ((modelTwoTubeFamily k).chart 0).p ∈ ((modelTwoTubeFamily k).chart 0).T :=
  (modelTwoTubeFamily k).center_mem_tube (locallyFinite_of_finite _) 0

/-- The two-tube family's center is an interior point of the derived disc. -/
theorem modelTwoTube_center_interior (k : ℕ) :
    ((modelTwoTubeFamily k).chart 0).p ∈
      interior ((((modelTwoTubeFamily k).toAnchoredFlatChartFamily
        (locallyFinite_of_finite _)).toChartFamilyData).D 0) :=
  (modelTwoTubeFamily k).center_mem_interior_D (locallyFinite_of_finite _) 0

/-- **Ambient extension of a regular ray chart**: composing a `RegularRayChart` with any
ambient homeomorphism of `M` gives another regular ray chart with the transformed tube.  This is
the outside-in dual of `compHom`/`targetHom`: a producer's ambient correction (e.g. the
engulfing homeomorphism fixing a collar) extends the chart and its tube, and where the
homeomorphism fixes a set the chart agrees with the original there. -/
noncomputable def RegularRayChart.ambientExtend (r : RegularRayChart M k) (H : M ≃ₜ M) :
    RegularRayChart M k where
  ray := fun t => H (r.ray t)
  F := H ∘ r.F
  openEmbedding := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact H.continuous.comp r.openEmbedding.continuous
    · exact H.injective.comp r.openEmbedding.injective
    · exact H.isOpenMap.comp r.openEmbedding.isOpenMap
  properHalf := by
    show IsProperMap (fun x : ↥(HalfSpace k) => H (r.F x.1))
    exact H.isProperMap.comp r.properHalf
  axis := by
    intro t ht
    show H (r.F (1 + (t : ℝ), 0)) = H (r.ray ⟨t, ht⟩)
    rw [r.axis t ht]

/-- The tube of the ambient extension is the image of the original tube. -/
theorem RegularRayChart.ambientExtend_tube (r : RegularRayChart M k) (H : M ≃ₜ M) :
    (r.ambientExtend H).tube = H '' r.tube := by
  show Set.range (fun x : ↥(HalfSpace k) => H (r.F x.1)) = H '' r.tube
  rw [show Set.range (fun x : ↥(HalfSpace k) => H (r.F x.1)) =
      (fun p : ℝ × EuclideanSpace ℝ (Fin k) => H (r.F p)) '' HalfSpace k from
    (Set.image_eq_range (fun p => H (r.F p)) (HalfSpace k)).symm]
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin k) => H (r.F p)) '' HalfSpace k =
      H '' (r.F '' HalfSpace k) from
    (Set.image_image H r.F (HalfSpace k)).symm]
  rw [show r.F '' HalfSpace k = r.tube from Set.image_eq_range r.F (HalfSpace k)]

/-- Where the ambient homeomorphism fixes a set, the extended chart agrees with the original. -/
theorem RegularRayChart.ambientExtend_apply_of_fixed (r : RegularRayChart M k) (H : M ≃ₜ M)
    {x : ↥(HalfSpace k)} (hx : r.F x.1 ∈ {y | H y = y}) :
    (r.ambientExtend H).F x.1 = r.F x.1 := by
  show H (r.F x.1) = r.F x.1
  exact hx

/-- The extended chart agrees with the original on a protected collar that `H` fixes and that
lies in the tube. -/
theorem RegularRayChart.ambientExtend_agrees_on_collar (r : RegularRayChart M k) (H : M ≃ₜ M)
    {C : Set M} (hC : ∀ y ∈ C, H y = y) {x : ↥(HalfSpace k)} (hx : r.F x.1 ∈ C) :
    (r.ambientExtend H).F x.1 = r.F x.1 :=
  r.ambientExtend_apply_of_fixed (x := x) H
    (show H (r.F x.1) = r.F x.1 from hC (r.F x.1) hx)

/-- **The extended tube contains the protected collar**: if `H` fixes a collar `C` inside the
original tube, then `C` is still inside the extended tube. -/
theorem RegularRayChart.collar_subset_ambientExtend_tube (r : RegularRayChart M k) (H : M ≃ₜ M)
    {C : Set M} (hC : ∀ y ∈ C, H y = y) (hCtube : C ⊆ r.tube) :
    C ⊆ (r.ambientExtend H).tube := by
  intro y hy
  rw [r.ambientExtend_tube]
  exact ⟨y, hCtube hy, hC y hy⟩

/-- Locally finite families push forward under homeomorphisms. -/
theorem LocallyFinite.image_homeomorph {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ι → Set X} (hf : LocallyFinite f) (e : X ≃ₜ Y) :
    LocallyFinite fun i => e '' f i := by
  intro y
  obtain ⟨V, hV, hfin⟩ := hf (e.symm y)
  obtain ⟨W, hWV, hWopen, heW⟩ := mem_nhds_iff.mp hV
  have hmem : y ∈ e '' W := ⟨e.symm y, heW, e.apply_symm_apply y⟩
  refine ⟨e '' W, (e.isOpenMap W hWopen).mem_nhds hmem, ?_⟩
  have hsets : {i | (((fun i => e '' f i) i) ∩ e '' W).Nonempty} = {i | (f i ∩ W).Nonempty} := by
    ext i
    constructor
    · rintro ⟨z, hzf, hzW⟩
      obtain ⟨v, hv, rfl⟩ := hzW
      obtain ⟨w, hw, hvw⟩ := hzf
      have hvw' : w = v := e.injective hvw
      exact ⟨v, by rwa [hvw'] at hw, hv⟩
    · rintro ⟨v, hvf, hvW⟩
      exact ⟨e v, ⟨v, hvf, rfl⟩, ⟨v, hvW, rfl⟩⟩
  rw [hsets]
  exact hfin.subset (fun i hi => by
    obtain ⟨v, hvf, hvW⟩ := hi
    exact ⟨v, hvf, hWV hvW⟩)




/-- **Family-level ambient transfer**: conjugating a family of regular ray charts by one
ambient homeomorphism gives a `RayTubeChartFamily` whose tubes are the images of the original
tubes.  The disjointness transfers by injectivity and the local finiteness by
`LocallyFinite.image_homeomorph`. -/
theorem exists_family_rechartAmbient_of_regular
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (R : ι → RegularRayChart M k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i).tube (R j).tube)
    (hlf : LocallyFinite fun i => (R i).tube)
    (H : M ≃ₜ M) :
    ∃ F : RayTubeChartFamily M k ι, ∀ i, (F.chart i).T = H '' (R i).tube := by
  have hd : ∀ i j, i ≠ j → Disjoint ((R i).ambientExtend H).tube ((R j).ambientExtend H).tube := by
    intro i j hij
    rw [show ((R i).ambientExtend H).tube = H '' (R i).tube from
        RegularRayChart.ambientExtend_tube (R i) H,
      show ((R j).ambientExtend H).tube = H '' (R j).tube from
        RegularRayChart.ambientExtend_tube (R j) H]
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hba⟩ := hx'
    have hab : a = b := H.injective hba.symm
    subst hab
    exact (Set.disjoint_left.mp (hdisj i j hij)) ha hb
  have hl : LocallyFinite fun i => ((R i).ambientExtend H).tube := by
    rw [show (fun i => ((R i).ambientExtend H).tube) = (fun i => H '' (R i).tube) from by
      funext i; exact RegularRayChart.ambientExtend_tube (R i) H]
    exact LocallyFinite.image_homeomorph hlf H
  obtain ⟨F, hF⟩ := exists_rayTubeChartFamily_of_regular (fun i => (R i).ambientExtend H) hd hl
  exact ⟨F, fun i => by rw [hF i, RegularRayChart.ambientExtend_tube]⟩


/-- The tube of the iterated ambient extension is the double image. -/
theorem RegularRayChart.ambientExtend_ambientExtend_tube (r : RegularRayChart M k) (H₁ H₂ : M ≃ₜ M) :
    ((r.ambientExtend H₁).ambientExtend H₂).tube = H₂ '' (H₁ '' r.tube) := by
  rw [ambientExtend_tube, ambientExtend_tube]

/-- A collar fixed by both homeomorphisms stays inside the tube after two extensions. -/
theorem RegularRayChart.collar_subset_iterated_tube (r : RegularRayChart M k) (H₁ H₂ : M ≃ₜ M)
    {C : Set M} (hCtube : C ⊆ r.tube) (hfix₁ : ∀ x ∈ C, H₁ x = x)
    (hfix₂ : ∀ x ∈ C, H₂ x = x) :
    C ⊆ ((r.ambientExtend H₁).ambientExtend H₂).tube := by
  rw [ambientExtend_ambientExtend_tube]
  intro x hx
  exact ⟨H₁ x, ⟨x, hCtube hx, rfl⟩, by rw [hfix₁ x hx, hfix₂ x hx]⟩

/-- Iterated ambient extension of a regular ray chart by a finite list of homeomorphisms. -/
noncomputable def RegularRayChart.ambientExtendList (r : RegularRayChart M k) :
    List (M ≃ₜ M) → RegularRayChart M k
  | [] => r
  | H :: Hs => (r.ambientExtendList Hs).ambientExtend H

/-- A collar fixed pointwise by every homeomorphism of the list stays inside the tube of the
iterated extension — the finite-stage assembly tool for the normal-tube producer. -/
theorem RegularRayChart.collar_subset_ambientExtendList_tube (r : RegularRayChart M k)
    (Hs : List (M ≃ₜ M)) {C : Set M} (hC : C ⊆ r.tube)
    (hfix : ∀ H ∈ Hs, ∀ x ∈ C, H x = x) :
    C ⊆ (r.ambientExtendList Hs).tube := by
  induction Hs with
  | nil => exact hC
  | cons H Hs ih =>
    rw [RegularRayChart.ambientExtendList]
    exact (r.ambientExtendList Hs).collar_subset_ambientExtend_tube H
      (hfix H (by simp))
      (ih (fun K hK => hfix K (List.mem_cons_of_mem H hK)))

/-- The bent-ray form of the conditional producer: the model bent ray with the universal
corridor yields a tube-chart family (non-vacuity of the producer beyond the straight ray). -/
theorem modelBentProduce (k : ℕ) [NeZero k] :
    ∃ F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit,
      ∀ i, (F.chart i).T ⊆ (univ : Set (ℝ × EuclideanSpace ℝ (Fin k))) :=
  produce_rayTubeChartFamily (fun _ t => (modelBentRayChart k).ray t) (fun _ => univ)
    (locallyFinite_of_finite _) (fun i j hij => absurd rfl hij)
    (modelBentRayStraighteningExists k)

/-- **General non-vacuity of the straightening hypothesis**: any `RegularRayChart` witnesses
`RayStraighteningExists` for its own ray, with its range as the corridor. -/
theorem rayStraighteningExists_of_chart (R₀ : RegularRayChart M k) :
    RayStraighteningExists M k Unit (fun _ => R₀.ray) (fun _ => Set.range R₀.F) := by
  intro i
  exact ⟨R₀, rfl, fun _ hy => hy⟩

/-- The bent-ray producer with the chart's own range as a **non-universal** corridor. -/
theorem modelBentProduce_range (k : ℕ) [NeZero k] :
    ∃ F : RayTubeChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Unit,
      ∀ i, (F.chart i).T ⊆ Set.range (modelBentRayChart k).F :=
  produce_rayTubeChartFamily (fun _ t => (modelBentRayChart k).ray t)
    (fun _ => Set.range (modelBentRayChart k).F) (locallyFinite_of_finite _)
    (fun i j hij => absurd rfl hij)
    (rayStraighteningExists_of_chart (modelBentRayChart k))

end AnchoredFlatChartFamily

end LashofTubeAssembly
