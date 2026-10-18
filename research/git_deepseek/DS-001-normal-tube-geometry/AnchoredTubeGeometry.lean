import TubeAssembly
import DS003CorridorsReview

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
  classical
  have hcover : ∀ x : X, ∃ i, x ∈ T i := by
    intro x
    have h : x ∈ ⋃ i, T i := by rw [hTX]; exact Set.mem_univ x
    exact Set.mem_iUnion.mp h
  let idx : X → ι := fun x => Classical.choose (hcover x)
  have hidx : ∀ x : X, x ∈ T (idx x) := fun x => Classical.choose_spec (hcover x)
  let Φ : X → Y := fun x => (φ (idx x) ⟨x, hidx x⟩ : Y)
  have hΦ : ∀ (i : ι) (x : X) (hx : x ∈ T i), Φ x = (φ i ⟨x, hx⟩ : Y) := by
    intro i x hx
    have hxmem : x ∈ T (idx x) ∩ T i := ⟨hidx x, hx⟩
    have h := hagree (idx x) i ⟨x, hxmem⟩
    simpa [Φ] using h
  have hcont : Continuous Φ := by
    refine hTlf.continuous hTX hTclosed ?_
    intro i
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun x : ↥(T i) => Φ x.1)
    have hfun : (fun x : ↥(T i) => Φ x.1) = fun x : ↥(T i) => (φ i x : Y) := by
      funext x
      exact hΦ i x.1 x.2
    rw [hfun]
    exact continuous_subtype_val.comp (φ i).continuous
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have hfg : (φ (idx x) ⟨x, hidx x⟩ : Y) = (φ (idx y) ⟨y, hidx y⟩ : Y) := hxy
    have hxm : (φ (idx x) ⟨x, hidx x⟩ : Y) ∈ R (idx x) ∩ R (idx y) :=
      ⟨(φ (idx x) ⟨x, hidx x⟩).2,
        hfg.symm ▸ (φ (idx y) ⟨y, hidx y⟩).2⟩
    have hpre : (φ (idx x) ⟨x, hidx x⟩ : Y) ∈
        (fun c : ↥(T (idx x) ∩ T (idx y)) => (φ (idx x) ⟨c.1, c.2.1⟩ : Y)) '' univ := by
      rw [hover (idx x) (idx y)]; exact hxm
    obtain ⟨c, -, hc⟩ := hpre
    -- x = c.1, and y = c.1 via agreement and injectivity of φ (idx y)
    have hxsub : (⟨x, hidx x⟩ : ↥(T (idx x))) = ⟨c.1, c.2.1⟩ := by
      apply (φ (idx x)).injective
      exact (Subtype.ext hc).symm
    have hxeq : x = c.1 := congrArg Subtype.val hxsub
    have hcy : (φ (idx y) ⟨c.1, c.2.2⟩ : Y) = (φ (idx y) ⟨y, hidx y⟩ : Y) := by
      have hag := hagree (idx x) (idx y) c
      exact hag.symm.trans (hc.trans hfg)
    have hysub : (⟨c.1, c.2.2⟩ : ↥(T (idx y))) = ⟨y, hidx y⟩ := by
      apply (φ (idx y)).injective
      exact Subtype.ext hcy
    have hyeq : y = c.1 := (congrArg Subtype.val hysub).symm
    exact hxeq.trans hyeq.symm
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ ⋃ i, R i := by rw [hRY]; exact Set.mem_univ y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hx⟩ := (φ i).surjective ⟨y, hi⟩
    refine ⟨x.1, ?_⟩
    rw [hΦ i x.1 x.2]
    exact congrArg Subtype.val hx
  have hclosedmap : IsClosedMap Φ := by
    intro C hC
    have himg : Φ '' C = ⋃ i,
        ((fun a : ↥(R i) => (a : Y)) '' ((φ i) '' (Subtype.val ⁻¹' C : Set ↥(T i)))) := by
      ext z; constructor
      · rintro ⟨x, hxC, rfl⟩
        refine Set.mem_iUnion.mpr ⟨idx x, ?_⟩
        exact ⟨⟨φ (idx x) ⟨x, hidx x⟩, (φ (idx x) ⟨x, hidx x⟩).2⟩,
          ⟨⟨x, hidx x⟩, hxC, rfl⟩, rfl⟩
      · intro hz
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
        obtain ⟨a, ⟨b, hbC, hb⟩, hab⟩ := hi
        refine ⟨b.1, hbC, ?_⟩
        rw [hΦ i b.1 b.2]
        exact hab ▸ hb.symm ▸ rfl
    rw [himg]
    have hsubset : ∀ i, ((fun a : ↥(R i) => (a : Y)) ''
        ((φ i) '' (Subtype.val ⁻¹' C : Set ↥(T i)))) ⊆ R i := by
      intro i z hz
      obtain ⟨a, -, rfl⟩ := hz
      exact a.2
    have hfin : LocallyFinite (fun i =>
        ((fun a : ↥(R i) => (a : Y)) '' ((φ i) '' (Subtype.val ⁻¹' C : Set ↥(T i))))) :=
      hRlf.subset hsubset
    refine hfin.isClosed_iUnion (fun i => ?_)
    have hc : IsClosed ((φ i) '' (Subtype.val ⁻¹' C : Set ↥(T i))) :=
      (φ i).isClosedMap _ (hC.preimage continuous_subtype_val)
    have h := hRclosed i |>.isClosedEmbedding_subtypeVal.isClosedMap _ hc
    simpa only [Set.image_image] using h
  have hiso : IsHomeomorph Φ :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hcont, hclosedmap, hinj, hsurj⟩
  exact ⟨hiso.homeomorph Φ, hΦ⟩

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

end AnchoredFlatChartFamily

end LashofTubeAssembly
