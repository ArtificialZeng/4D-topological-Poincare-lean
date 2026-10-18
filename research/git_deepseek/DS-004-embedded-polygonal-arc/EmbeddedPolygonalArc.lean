/-
DS-004-EMBEDDED-POLYGONAL-ARC
An actual injective compact polygonal arc through a general-position vertex.

The concatenation-helper proof `injective_trans` below is adapted from
`DifferentialGeometry.Topology.injective_trans` in the reference repository
file `DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean`
(Copyright (c) 2026 DifferentialGeometry contributors, Apache 2.0 license;
authors: DifferentialGeometry contributors), lines 14--37.  Its statement and
proof are reused here with Mathlib-only imports and explicit attribution; this
is not claimed as a novel proof.  The geometric input
`Freedman4D.exists_vertex_avoiding_forbidden_segments` is consumed as a copied
byte-for-byte dependency (`reference/SegmentAvoidance.lean`, SHA256
2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a).
That geometric source is now L1 accepted on the integration branch at commit
`bcd2acb1205b3a44b137953bb1c33c49c5448bfc`; full evidence is recorded in
`coord/milestones/DS-002-SEGMENT-REPAIR/L1_ACCEPTED.json` on that branch.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff
import SegmentAvoidance

open Set
open scoped Convex unitInterval

namespace Freedman4D

/-! ## Generic injective concatenation -/

/-- Concatenation of injective paths whose ranges meet only at the junction is
injective.

Adapted from `DifferentialGeometry.Topology.injective_trans`
(`DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean`, lines 14--37),
Apache 2.0, authors DifferentialGeometry contributors. -/
theorem injective_trans {X : Type*} [TopologicalSpace X]
    {a b c : X} {p : Path a b} {q : Path b c}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : Set.range p ∩ Set.range q ⊆ {b}) : Function.Injective (p.trans q) := by
  intro s t hst
  simp only [Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hp hst)
    simp only at h
    exact Subtype.ext (by linarith)
  · have hmem : p _ ∈ Set.range p ∩ Set.range q := ⟨⟨_, rfl⟩, ⟨_, hst.symm⟩⟩
    have hb : p _ = b := hpq hmem
    have hs1 := congrArg Subtype.val (hp (hb.trans p.target.symm))
    have ht0 := congrArg Subtype.val (hq ((hst.symm.trans hb).trans q.source.symm))
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hs1 ht0
    exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) ht
  · have hmem : p _ ∈ Set.range p ∩ Set.range q := ⟨⟨_, rfl⟩, ⟨_, hst⟩⟩
    have hb : p _ = b := hpq hmem
    have hs1 := congrArg Subtype.val (hp (hb.trans p.target.symm))
    have ht0 := congrArg Subtype.val (hq ((hst.trans hb).trans q.source.symm))
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hs1 ht0
    exact absurd (by linarith : (s : ℝ) ≤ 1 / 2) hs
  · have h := congrArg Subtype.val (hq hst)
    simp only at h
    exact Subtype.ext (by linarith)

/-- The actual two-leg polygonal path built from the closed segments `[a,z]`
and `[z,b]`. -/
noncomputable def polygonalArc {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (a z b : E) : Path a b :=
  (Path.segment a z).trans (Path.segment z b)

/-- The two-leg polygonal path has exactly the union of the two closed segments
as its range. -/
theorem range_polygonalArc {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (a z b : E) :
    Set.range (polygonalArc a z b) = segment ℝ a z ∪ segment ℝ z b := by
  rw [polygonalArc, Path.trans_range, Path.range_segment, Path.range_segment]

/-- The two-leg polygonal path is injective when the legs are nondegenerate and
meet only at the junction. -/
theorem injective_polygonalArc {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
    (hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
    Function.Injective (polygonalArc a z b) := by
  refine injective_trans (Path.segment_injective_of_ne haz) (Path.segment_injective_of_ne hzb) ?_
  simpa [Path.range_segment] using hmeet

/-- **Actual injective compact polygonal arc.**  In a real normed vector space,
two nondegenerate segments meeting only at the common endpoint assemble into an
actual injective path whose range is exactly their union. -/
theorem exists_injective_path_union_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
    (hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
    ∃ γ : Path a b, Function.Injective γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b := by
  exact ⟨polygonalArc a z b, injective_polygonalArc haz hzb hmeet,
    range_polygonalArc a z b⟩

/-- A continuous injective path from the compact unit interval into a Hausdorff
space is a closed embedding.  This packages the native
`Continuous.isClosedEmbedding` API. -/
theorem isClosedEmbedding_of_injective_path
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {γ : Path a b} (hγ : Function.Injective γ) :
    Topology.IsClosedEmbedding γ :=
  (Path.continuous γ).isClosedEmbedding hγ

/-! ## Consumption of the whole-segment vertex theorem -/

/-- **Embedded compact polygonal arc avoiding every whole forbidden segment.**

With exactly the original hypotheses of
`Freedman4D.exists_vertex_avoiding_forbidden_segments` (open convex `U ⊆ E4`,
finite forbidden closed segments `[u i, v i]`, distinct endpoints `a b ∈ U`
outside every forbidden segment), this produces an actual path `γ : Path a b`
which is injective and a closed embedding, whose range is exactly the union
`[a,z] ∪ [z,b]` for the vertex `z` supplied by the geometric theorem, lies in
`U`, and is disjoint from every whole forbidden segment.

No injectivity or embeddedness of `γ` is assumed. -/
theorem exists_embedded_arc_avoiding_forbidden_segments
    {ι : Type*} [Fintype ι]
    {U : Set E4} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (u v : ι → E4) {a b : E4} (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b)
    (ha_forbid : ∀ i, a ∉ segment ℝ (u i) (v i))
    (hb_forbid : ∀ i, b ∉ segment ℝ (u i) (v i)) :
    ∃ (z : E4) (γ : Path a b),
      z ∈ U ∧
      Function.Injective γ ∧
      Topology.IsClosedEmbedding γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b ∧
      Set.range γ ⊆ U ∧
      (∀ i, Disjoint (Set.range γ) (segment ℝ (u i) (v i))) := by
  obtain ⟨z, hzU, hzazU, hzzbU, hzAB, _hzA, _hzB, hdisjA, hdisjB, hinter, _hncol⟩ :=
    exists_vertex_avoiding_forbidden_segments hUopen hUconv u v haU hbU hab
      ha_forbid hb_forbid
  have haz : a ≠ z := by
    intro h
    apply hzAB
    rw [← h]
    exact mem_affineSpan ℝ (by simp)
  have hzb : z ≠ b := by
    intro h
    apply hzAB
    rw [h]
    exact mem_affineSpan ℝ (by simp)
  obtain ⟨γ, hinj, hrange⟩ :=
    exists_injective_path_union_segments haz hzb (le_of_eq hinter)
  refine ⟨z, γ, hzU, hinj, isClosedEmbedding_of_injective_path hinj, hrange, ?_, ?_⟩
  · rw [hrange]
    exact union_subset hzazU hzzbU
  · intro i
    rw [hrange, Set.disjoint_iff_inter_eq_empty, Set.union_inter_distrib_right,
      hdisjA i, hdisjB i, Set.empty_union]

/-! ## Genuine nondegenerate obstacle test -/

/-- Every point of a closed segment whose endpoints have first coordinate `2`
itself has first coordinate `2`.  This is the elementary convexity computation
used by the genuine-obstacle regression test below. -/
theorem test_segment_coord0 {p q : E4} (hp : p 0 = 2) (hq : q 0 = 2)
    {y : E4} (hy : y ∈ segment ℝ p q) : y 0 = 2 := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, -, rfl⟩ := hy
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, hq]
  ring

/-- **Genuine nondegenerate obstacle regression test.**

With `a = 0`, `b = e₀`, `U = univ`, the single index `Unit`, and the forbidden
segment joining `p = 2e₀ + e₁` to `q = 2e₀ - e₁`:

* `p ≠ q`, witnessed by their second coordinates `1` and `-1`;
* `a` and `b` lie outside the whole forbidden segment because every point of
  that segment has first coordinate `2` (while `a 0 = 0` and `b 0 = 1`);

so the general consumer applies and returns an actual injective closed embedded
two-leg path from `a` to `b`, with exact image `[a,z] ∪ [z,b]`, contained in
`U`, and disjoint from the whole nondegenerate forbidden segment. -/
theorem genuine_obstacle_test :
    let e0 : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    let e1 : E4 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
    let p : E4 := 2 • e0 + e1
    let q : E4 := 2 • e0 - e1
    p ≠ q ∧
    (0 : E4) ∉ segment ℝ p q ∧
    e0 ∉ segment ℝ p q ∧
    ∃ (z : E4) (γ : Path (0 : E4) e0),
      Function.Injective γ ∧
      Topology.IsClosedEmbedding γ ∧
      Set.range γ = segment ℝ (0 : E4) z ∪ segment ℝ z e0 ∧
      Set.range γ ⊆ (univ : Set E4) ∧
      Disjoint (Set.range γ) (segment ℝ p q) := by
  dsimp only
  set e0 : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ) with he0
  set e1 : E4 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ) with he1
  set p : E4 := 2 • e0 + e1 with hp
  set q : E4 := 2 • e0 - e1 with hq
  have hp0 : p 0 = 2 := by
    rw [hp]
    simp [he0, he1]
  have hq0 : q 0 = 2 := by
    rw [hq]
    simp [he0, he1]
  have hpq : p ≠ q := by
    intro h
    have h1 := congrArg (fun x : E4 => x 1) h
    rw [hp, hq] at h1
    simp [he0, he1] at h1
    norm_num at h1
  have he0val : e0 0 = 1 := by
    rw [he0, PiLp.single_apply]
    simp
  have ha : (0 : E4) ∉ segment ℝ p q := by
    intro h
    have h0 := test_segment_coord0 hp0 hq0 h
    norm_num at h0
  have hb : e0 ∉ segment ℝ p q := by
    intro h
    have h0 := test_segment_coord0 hp0 hq0 h
    rw [he0val] at h0
    norm_num at h0
  have hab : (0 : E4) ≠ e0 := by
    intro h
    have h0 := congrArg (fun x : E4 => x 0) h
    rw [he0val] at h0
    norm_num at h0
  obtain ⟨z, γ, _hzU, hinj, hemb, hrange, hsubU, hdisj⟩ :=
    exists_embedded_arc_avoiding_forbidden_segments
      (ι := Unit) (U := univ) (u := fun _ => p) (v := fun _ => q)
      (a := 0) (b := e0)
      (hUopen := isOpen_univ) (hUconv := convex_univ)
      (haU := by simp) (hbU := by simp) (hab := hab)
      (ha_forbid := fun _ => ha) (hb_forbid := fun _ => hb)
  exact ⟨hpq, ha, hb, z, γ, hinj, hemb, hrange, hsubU, hdisj ()⟩

end Freedman4D
