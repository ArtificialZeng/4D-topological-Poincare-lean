import DS005
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# DS-010: a relatively compact open Euclidean cell through finitely many original points

Terminal target (contract `coord/tasks/DS-010-FINITE-POINT-CELL.md`):

`∃ u : E4 → M, IsOpenEmbedding u ∧ (S ∪ {a}) ⊆ range u ∧ IsCompact (closure (range u))`

Compiled so far: the 0-dimensional simplicial complex at a single vertex together with its exact
space (`{v}`), the object DS-005 needs for the singleton-target induction.
-/

open Set Metric

noncomputable section

namespace DSFinitePointCell

abbrev E4 := EuclideanSpace ℝ (Fin 4)


def singleVertexPre (v : E4) : PreAbstractSimplicialComplex E4 where
  faces := {{v}}
  isRelLowerSet_faces := by
    intro a ha
    have ha' : a = {v} := Set.mem_singleton_iff.mp ha
    subst ha'
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    intro b hb hbn
    rw [Set.mem_singleton_iff]
    rcases Finset.subset_singleton_iff.1 hb with rfl | rfl
    · exact absurd hbn (by simp)
    · rfl

example (v : E4) (a : ↥(⋃ s ∈ (singleVertexPre v).faces, (s : Set E4))) : (a : E4) = v := by
  have h := a.2
  simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨s, hs, has⟩ := h
  subst hs
  simpa using has

noncomputable def singleVertexComplex (v : E4) : Geometry.SimplicialComplex ℝ E4 :=
  Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (singleVertexPre v) (by
    haveI : Subsingleton ↥(⋃ s ∈ (singleVertexPre v).faces, (s : Set E4)) :=
      ⟨fun a b => Subtype.ext (by
        have ha : (a : E4) = v := by
          have h := a.2
          simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
          obtain ⟨s, hs, has⟩ := h
          subst hs
          simpa using has
        have hb : (b : E4) = v := by
          have h := b.2
          simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
          obtain ⟨s, hs, has⟩ := h
          subst hs
          simpa using has
        rw [ha, hb])⟩
    exact affineIndependent_of_subsingleton ℝ _)

theorem face_mem (v : E4) : ({v} : Finset E4) ∈ (singleVertexComplex v).faces := by
  change ({v} : Finset E4) ∈ (singleVertexPre v).faces
  simp [singleVertexPre]

theorem singleVertexComplex_space (v : E4) : (singleVertexComplex v).space = {v} := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    have hs' : s = {v} := by
      change s ∈ (singleVertexPre v).faces at hs
      simpa [singleVertexPre] using hs
    subst hs'
    simp only [Finset.coe_singleton, convexHull_singleton] at hxs
    simpa using hxs
  · intro hx
    refine ⟨{v}, face_mem v, ?_⟩
    simp only [Finset.coe_singleton, convexHull_singleton]
    simpa using hx


@[simp] theorem singleVertexPre_faces (v : E4) : (singleVertexPre v).faces = {{v}} := rfl

theorem singleVertexComplex_faces_finite (v : E4) :
    (singleVertexComplex v).faces.Finite := by
  change (singleVertexPre v).faces.Finite
  rw [singleVertexPre_faces]
  exact Set.finite_singleton _

theorem singleVertexComplex_dim (v : E4) :
    ∀ s ∈ (singleVertexComplex v).faces, s.card ≤ 2 := by
  change ∀ s ∈ (singleVertexPre v).faces, s.card ≤ 2
  rw [singleVertexPre_faces]
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  simp


/-- A chart cell through an arbitrary original point: an open embedding `E4 → M` whose range
contains the point (the chart at the point composed with a small ball parametrisation). -/
theorem chartCellAt {M : Type*} [MetricSpace M] [ChartedSpace E4 M] (x : M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧ x ∈ Set.range u := by
  let φ := chartAt E4 x
  have hx_src : x ∈ φ.source := mem_chart_source E4 x
  have hx_tgt : φ x ∈ φ.target := φ.map_source hx_src
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) hx_tgt
  have hε2 : 0 < ε / 2 := by positivity
  have hε2ne : ε / 2 ≠ 0 := ne_of_gt hε2
  let b : E4 → E4 := fun z => φ x + (ε / 2) • (Homeomorph.unitBall z : E4)
  have hb_unit : Topology.IsOpenEmbedding (fun z : E4 => (Homeomorph.unitBall z : E4)) :=
    (IsOpen.isOpenEmbedding_subtypeVal isOpen_ball).comp Homeomorph.unitBall.isOpenEmbedding
  have hb_aff : Topology.IsOpenEmbedding (fun y : E4 => φ x + (ε / 2) • y) := by
    have heq : (fun y : E4 => φ x + (ε / 2) • y) =
        (⇑(Homeomorph.addLeft (φ x))) ∘
          (⇑(Homeomorph.smul (Units.mk0 (ε / 2) hε2ne))) := by
      funext y
      simp [Homeomorph.smul_apply]
    rw [heq]
    exact (Homeomorph.addLeft (φ x)).isOpenEmbedding.comp
      (Homeomorph.smul (Units.mk0 (ε / 2) hε2ne)).isOpenEmbedding
  have hb : Topology.IsOpenEmbedding b := hb_aff.comp hb_unit
  have hb_range : Set.range b ⊆ φ.target := by
    rintro y ⟨z, rfl⟩
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε2]
    have hu : ‖(Homeomorph.unitBall z : E4)‖ < 1 :=
      mem_ball_zero_iff.mp (Homeomorph.unitBall z).2
    nlinarith [hε, hu]
  let u : E4 → M := fun z => φ.symm (b z)
  have hu_cont : Continuous u :=
    (φ.symm.continuousOn_toFun).comp_continuous hb.continuous
      (by
        intro z
        have hz : b z ∈ φ.target := hb_range ⟨z, rfl⟩
        simpa [OpenPartialHomeomorph.symm_source] using hz)
  have hu_inj : Function.Injective u := by
    intro z₁ z₂ h
    have hb_inj : Function.Injective b := hb.isEmbedding.injective
    apply hb_inj
    have h1 : b z₁ ∈ φ.target := hb_range ⟨z₁, rfl⟩
    have h2 : b z₂ ∈ φ.target := hb_range ⟨z₂, rfl⟩
    have := congrArg (fun y => φ y) h
    simpa [u, φ.right_inv h1, φ.right_inv h2] using this
  have hu_open : IsOpenMap u := by
    intro U hU
    have hbU : IsOpen (b '' U) := hb.isOpenMap U hU
    have hsub : b '' U ⊆ φ.target := (Set.image_subset_range b U).trans hb_range
    have := φ.symm.isOpen_image_of_subset_source hbU hsub
    simpa [u, Set.image_image] using this
  have hu : Topology.IsOpenEmbedding u :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hu_cont hu_inj hu_open
  refine ⟨u, hu, ?_⟩
  refine ⟨0, ?_⟩
  simp [u, b, Homeomorph.coe_unitBall_apply_zero, φ.left_inv hx_src]


/-- A chart cell through a point with the parametrisation sending `0` to the point. -/
theorem chartCellAtZero {M : Type*} [MetricSpace M] [ChartedSpace E4 M] (x : M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧ u 0 = x := by
  obtain ⟨u, hu, z₀, hz⟩ := chartCellAt x
  refine ⟨u ∘ (⇑(Homeomorph.addLeft z₀)), ?_, ?_⟩
  · exact hu.comp (Homeomorph.addLeft z₀).isOpenEmbedding
  · simp [hz]

/-- **The singleton-target induction**: one cell through any finite set and an anchor. -/
theorem exists_cell_containing_finset {M : Type*} [MetricSpace M] [ChartedSpace E4 M]
    [ContractibleSpace M] (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧ ((S : Set M) ∪ {a}) ⊆ Set.range u := by
  classical
  induction S using Finset.induction with
  | empty =>
      obtain ⟨u, hu, hu0⟩ := chartCellAtZero a
      refine ⟨u, hu, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · exact absurd hy (by simp)
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, hu0⟩
  | insert s S hs ih =>
      obtain ⟨u, hu, hsub⟩ := ih
      obtain ⟨j, hj, hj0⟩ := chartCellAtZero s
      let K : Geometry.SimplicialComplex ℝ E4 := singleVertexComplex 0
      have hK : K.faces.Finite := singleVertexComplex_faces_finite 0
      have hdim : ∀ t ∈ K.faces, t.card ≤ 2 := singleVertexComplex_dim 0
      have hKspace : K.space = {0} := singleVertexComplex_space 0
      let B : Set M := (S : Set M) ∪ {a}
      have hB : IsCompact B := (S.finite_toSet.union (Set.finite_singleton a)).isCompact
      have hBU : B ⊆ Set.range u := hsub
      obtain ⟨H, hHfix, hHengulf, -⟩ :=
        DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact
          (u := u) (j := j) hu hj hB hBU K hK hdim
      have hs_in : s ∈ H '' Set.range u := by
        have hmem : j 0 ∈ j '' K.space := by
          refine ⟨0, ?_, rfl⟩
          rw [hKspace]
          exact Set.mem_singleton_iff.mpr rfl
        have := hHengulf hmem
        simpa [hj0] using this
      refine ⟨⇑H ∘ u, H.isOpenEmbedding.comp hu, ?_⟩
      intro y hy
      rw [Finset.coe_insert] at hy
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with (hy | hy) | hy
      · -- the new point s
        subst hy
        obtain ⟨z, hzr, hz⟩ := hs_in
        obtain ⟨x, hx⟩ := hzr
        exact ⟨x, by rw [Function.comp_apply, hx]; exact hz⟩
      · -- an old point of S
        obtain ⟨x, hx⟩ := hsub (Or.inl hy)
        exact ⟨x, by rw [Function.comp_apply, hx]; exact hHfix y (Or.inl hy)⟩
      · -- the anchor a
        rw [hy]
        obtain ⟨x, hx⟩ := hsub (Or.inr (Set.mem_singleton_iff.mpr rfl))
        exact ⟨x, by rw [Function.comp_apply, hx]; exact hHfix a (Or.inr rfl)⟩

end DSFinitePointCell
