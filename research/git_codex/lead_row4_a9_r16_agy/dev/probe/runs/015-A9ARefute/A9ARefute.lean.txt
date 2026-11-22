import A9AHandleBoundary
import GPLRow3OutwardTube
import R4DStatements

/-!
# A9ARefute: Refutation of frozen `Row3Geometry`, `torusTransverseOnceTarget`, and `a9Target`

Combines `row3Rim_exists_misses_attach` with `A9AHandleBoundary` to prove that for every
`LevelTree` `Q` with `Nonempty (PortIndex Q 1)`, frozen `Row3Geometry Q` is empty.
Hence `¬ torusTransverseOnceTarget`, and `a9Target` is refuted on every pinned 3-stage tower.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.A9A
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree
  (nodeEmbedding nodeBlock block cap isClosedEmbedding_block isClosedEmbedding_cap
    block_caps_cover block_mem_cap_iff block_outer)
open FiniteKinkPorts (outerRadius)
open PlacementContractR3 (Handle)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2

private theorem block_resident_normalBoundary {n : ℕ} (s : Fin n → Bool) (k : Fin n) (w : S1) :
    ∃ u : S1,
      let y := block s (FiniteKinkPlumbing.localInclusion s k (torusPatch (s k) (u, w)))
      ‖(y.1 : ℂ)‖ < outerRadius n ∧ ‖(y.2 : ℂ)‖ = normalRadius := by
  obtain ⟨u, hout⟩ := row3Rim_exists_misses_attach s k w
  let p := FiniteKinkPlumbing.localInclusion s k (torusPatch (s k) (u, w))
  let y := block s p
  have hy1 : ‖(y.1 : ℂ)‖ < outerRadius n := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.1.property) ?_
    intro h1
    let a : FiniteKinkPorts.OuterTorus n := (⟨y.1.val, mem_sphere_zero_iff_norm.mpr h1⟩, y.2)
    have hp : p = FiniteCorrectedOuterMark.correctedMark s a :=
      (isClosedEmbedding_block s).injective (block_outer s a).symm
    have hmem : p ∈ range (FiniteCorrectedOuterMark.correctedMark s) := ⟨a, hp.symm⟩
    rw [FiniteCorrectedOuterMark.range_correctedMark] at hmem
    exact row3Rim_not_blockOutside s k u w ⟨_, hmem.choose_spec⟩
  refine ⟨u, hy1, le_antisymm (mem_closedBall_zero_iff.mp y.2.property) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hnotcap : y ∉ ⋃ j : Fin n, range (cap s j 0) := by
    intro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact hout (fun _ => 0) j ((block_mem_cap_iff s j 0 p).mp hj)
  have hclosed : IsClosed (⋃ j : Fin n, range (cap s j 0)) :=
    isClosed_iUnion_of_finite fun j => (isClosedEmbedding_cap s j 0).isClosed_range
  have hy_int : y ∈ interior (range (block s)) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hnotcap) ?_)
    intro z hz
    have hcov : z ∈ range (block s) ∪ ⋃ j, range (cap s j 0) := by
      rw [block_caps_cover s (fun _ => 0)]; trivial
    exact hcov.resolve_right hz
  let loc := FiniteKinkPlumbing.localInclusion s k
  have hloc_int : p ∈ interior (range loc) :=
    row3LocalPatch_resident s k (torusPatch (s k) (u, w)) (row3Rim_not_blockOutside s k u w)
  have hloc_emb : IsEmbedding loc := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).isEmbedding
  have hfb_int : p ∈ interior (loc '' row3FaceBand (s k)) := by
    obtain ⟨W, hW, hWpre⟩ := hloc_emb.isInducing.isOpen_iff.mp (row3FaceBand_open (s k))
    have hpW : p ∈ W := by change _ ∈ loc ⁻¹' W; rw [hWpre]; exact row3Rim_in_faceBand (s k) u w
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Filter.inter_mem (hW.mem_nhds hpW) (isOpen_interior.mem_nhds hloc_int)) ?_)
    rintro z ⟨hzW, hzI⟩
    obtain ⟨q, rfl⟩ := interior_subset hzI
    exact ⟨q, hWpre ▸ hzW, rfl⟩
  have hy_fb : y ∈ interior (block s '' (loc '' row3FaceBand (s k))) := by
    obtain ⟨W, hW, hWpre⟩ := (isClosedEmbedding_block s).isEmbedding.isInducing.isOpen_iff.mp isOpen_interior
    have hyW : y ∈ W := by change p ∈ block s ⁻¹' W; rw [hWpre]; exact hfb_int
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Filter.inter_mem (hW.mem_nhds hyW) (isOpen_interior.mem_nhds hy_int)) ?_)
    rintro z ⟨hzW, hzI⟩
    obtain ⟨q, rfl⟩ := interior_subset hzI
    exact ⟨q, interior_subset (hWpre ▸ hzW), rfl⟩
  let e := handleInteriorChart n
  let V := interior (block s '' (loc '' row3FaceBand (s k)))
  let U := e.target ∩ e.symm ⁻¹' V
  have hU : IsOpen U := e.symm.isOpen_inter_preimage isOpen_interior
  let f : GlobalSelfPlumbing.LocalPatch (s k) → CompactHandle n := fun q => block s (loc q)
  have hf_emb : IsEmbedding f := (isClosedEmbedding_block s).isEmbedding.comp hloc_emb
  let hf_inv := hf_emb.toHomeomorph.symm
  have hUsub : ∀ v ∈ U, e.symm v ∈ range f := by
    intro v hv; obtain ⟨_, ⟨q, -, rfl⟩, hq⟩ := interior_subset hv.2; exact ⟨q, hq⟩
  let real := KinkyPlumbing.closedRealization (s k) (by norm_num : normalRadius ≤ portRadius)
  have hreal_inj : Injective real := fun a b h =>
    (KinkyPlumbing.closedPlumbingHomeomorph (s k) _).injective (Subtype.ext h)
  have hreal_cont : Continuous real :=
    continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph (s k) _).continuous
  classical
  let g : FourSpace → FourSpace := fun v =>
    if h : v ∈ U then real (hf_inv ⟨e.symm v, hUsub v h⟩) else 0
  have hg_eq : ∀ v (hv : v ∈ U), g v = real (hf_inv ⟨e.symm v, hUsub v hv⟩) :=
    fun v hv => dif_pos hv
  have hg : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun v : U => real (hf_inv ⟨e.symm v.val, hUsub v.val v.property⟩)) :=
      hreal_cont.comp (hf_inv.continuous.comp
        (((e.continuousOn_symm.mono inter_subset_left).domRestrict).subtype_mk _))
    exact hc.congr fun v => (hg_eq v.val v.property).symm
  have hi : InjOn g U := by
    intro v₁ hv₁ v₂ hv₂ h
    rw [hg_eq v₁ hv₁, hg_eq v₂ hv₂] at h
    exact e.symm.injOn hv₁.1 hv₂.1 (congrArg Subtype.val (hf_inv.injective (hreal_inj h)))
  have hopen : IsOpen (g '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hg hi
  have hys : y ∈ e.source := (mem_handleInteriorChart_source y).mpr ⟨hy1, hlt⟩
  have hmemU : e y ∈ U := ⟨e.map_source hys, by
    change e.symm (e y) ∈ V; rw [e.left_inv hys]; exact hy_fb⟩
  have hmem : torusAmbient (u, w) ∈ g '' U := by
    refine ⟨e y, hmemU, ?_⟩
    rw [hg_eq _ hmemU]
    have heq : (⟨e.symm (e y), hUsub _ hmemU⟩ : range f) =
        hf_emb.toHomeomorph (torusPatch (s k) (u, w)) := Subtype.ext (e.left_inv hys)
    rw [heq, Homeomorph.symm_apply_apply]
    exact torusPatch_realization (s k) (u, w)
  have hsub : g '' U ⊆ {v : ℂ × ℂ | ‖v.1‖ ≤ normalRadius} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hg_eq v hv]
    obtain ⟨_, ⟨q, hqfb, rfl⟩, hqv⟩ := interior_subset hv.2
    have hqeq : hf_inv ⟨e.symm v, hUsub v hv⟩ = q :=
      hf_emb.injective ((congrArg Subtype.val (hf_emb.toHomeomorph.apply_symm_apply _)).trans hqv.symm)
    rw [hqeq]
    rcases (KinkyPlumbing.closedPlumbingHomeomorph (s k)
      (by norm_num : normalRadius ≤ portRadius) q).property with hc | hc
    · exact (not_le_of_gt hqfb.2.1 hc.2).elim
    · exact hc.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  let v0 : ℂ × ℂ := ((normalRadius + ε / 2) • (u : ℂ), ThreeStageMeridian.faceRadius • (w : ℂ))
  have hv0 : v0 ∈ ball (torusAmbient (u, w)) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [v0, torusAmbient, hε]⟩
    rw [dist_eq_norm]
    change ‖(normalRadius + ε / 2) • (u : ℂ) - normalRadius • (u : ℂ)‖ < ε
    rw [← sub_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hε).le,
      mem_sphere_zero_iff_norm.mp u.property, mul_one]
    exact half_lt_self hε
  have hle : ‖v0.1‖ ≤ normalRadius := hsub (hball hv0)
  change ‖(normalRadius + ε / 2) • (u : ℂ)‖ ≤ normalRadius at hle
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [normalRadius]; linarith),
    mem_sphere_zero_iff_norm.mp u.property, mul_one] at hle
  linarith

/-- At every depth-1 port and second phase, some point of the literal distinguished torus
lies on the topological boundary `∂(Handle Q)` of the compact root handle. -/
theorem row3Torus_mem_handleBoundary (Q : LevelTree) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1,
      let x : Handle Q := (distinguishedTorus Q 2 1 one_le_two a.1 a.2 (u, w)).val
      ‖(x.1 : ℂ)‖ = outerRadius (Q.kinkCount 0 (rootVertex Q)) ∨ ‖(x.2 : ℂ)‖ = normalRadius := by
  obtain ⟨u, hy1, hy2⟩ := block_resident_normalBoundary (Q.sign 1 a.1) a.2 w
  refine ⟨u, ?_⟩
  have h0 : ∀ x, nodeEmbedding Q 0 (rootVertex Q) x = x := fun x => by simp [nodeEmbedding]
  have hne : ∃ j : Fin (Q.kinkCount 0 (rootVertex Q)),
      (distinguishedTorus Q 2 1 one_le_two a.1 a.2 (u, w)).val =
        cap (Q.sign 0 (rootVertex Q)) j (Q.kinkCount 1 a.1)
          (block (Q.sign 1 a.1) (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
            (torusPatch (Q.sign 1 a.1 a.2) (u, w)))) := by
    change ∃ j, nodeEmbedding Q 0 (Q.children 0 a.1).1
      (cap (Q.sign 0 (Q.children 0 a.1).1) (Q.children 0 a.1).2 (Q.kinkCount 1 a.1) _) = _
    generalize Q.children 0 a.1 = ch
    rcases ch with ⟨r, j⟩
    have hr : r = rootVertex Q := rootVertex_unique Q r
    subst hr
    exact ⟨j, h0 _⟩
  obtain ⟨j, hj⟩ := hne
  dsimp only
  rw [hj]
  exact cap_mem_boundary_of_normal _ j _ hy1 hy2

/-- **Refutation of frozen `Row3Geometry`:** any tree with a depth-1 port has empty `Row3Geometry`. -/
theorem row3Geometry_isEmpty_of_port (Q : LevelTree) (h : Nonempty (PortIndex Q 1)) :
    IsEmpty (Row3Geometry Q) := by
  obtain ⟨a⟩ := h
  refine ⟨fun E => ?_⟩
  obtain ⟨u, hb⟩ := row3Torus_mem_handleBoundary Q a one
  have hreg : (u, one) ∈ (E.torus_immersion a).source.regular := by rw [E.torus_regular a]; trivial
  have himg := (E.torus_immersion a).image_regular (u, one) hreg
  have heq : (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 E.charts).into
      (E.torus a (u, one)) = (distinguishedTorus Q 2 1 one_le_two a.1 a.2 (u, one)).val :=
    congrArg Subtype.val (E.torus_eq a (u, one))
  rw [heq] at himg
  exact handle_no_open_chart_at_boundary _ _ hb (E.charts.chart _) (E.charts.mem_source _ himg)

theorem row3Geometry_isEmpty_of_lowNonterminal (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    IsEmpty (Row3Geometry Q) := by
  have h0 : 0 < Q.kinkCount 0 (rootVertex Q) := hQ 0 (by decide) (rootVertex Q)
  let v : Vertex Q 1 := (Q.children 0).symm ⟨rootVertex Q, ⟨0, h0⟩⟩
  have h1 : 0 < Q.kinkCount 1 v := hQ 1 (by decide) v
  exact row3Geometry_isEmpty_of_port Q ⟨⟨v, ⟨0, h1⟩⟩⟩

/-- Concrete unary tree with one kink at every vertex. -/
def unaryTree : LevelTree where
  width _ := 1
  width_zero := rfl
  kinkCount _ _ := 1
  sign _ _ _ := false
  children _ :=
    { toFun := fun _ => ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun v => Fin.ext (Nat.lt_one_iff.mp v.isLt).symm
      right_inv := fun ⟨v, k⟩ => Sigma.ext (Fin.ext (Nat.lt_one_iff.mp v.isLt).symm)
        (heq_of_eq (Fin.ext (Nat.lt_one_iff.mp k.isLt).symm)) }

/-- **Unconditional refutation of frozen `torusTransverseOnceTarget`.** -/
theorem not_torusTransverseOnceTarget : ¬ torusTransverseOnceTarget := by
  intro h
  obtain ⟨E⟩ := h unaryTree
  have hport : Nonempty (PortIndex unaryTree 1) := ⟨⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩⟩
  exact (row3Geometry_isEmpty_of_port unaryTree hport).false E

/-- **Refutation of frozen `a9Target` on every pinned three-stage geometric tower.** -/
theorem not_a9_of_tower (Q : LevelTree) (G : PlacementContractR3.GeometricTower Q 2)
    (_pin : BlockPin G) :
    ¬ ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
        RootChartsCompatible G.smoothStage E.charts ∧
        (∀ a, Nonempty (Row4Design.NormalCrossings (E.core_immersion a))) ∧
        Nonempty (Row4Design.Row3WhitneyDual R E) := by
  rintro ⟨_, E, -, -, -⟩
  have hQ : LowNonterminal Q 2 := fun d hd v => G.nonterminal ⟨d, by omega⟩ v
  exact (row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E

theorem not_a9Target_of_exists_tower
    (h : ∃ (Q : LevelTree) (G : PlacementContractR3.GeometricTower Q 2), BlockPin G) :
    ¬ Row4Design.a9Target := by
  obtain ⟨Q, G, pin⟩ := h
  intro ha9
  exact not_a9_of_tower Q G pin (ha9 Q G pin)

end Poincare4D.A9A
