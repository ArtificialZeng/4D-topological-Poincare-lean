import R3CStatements
import B4AObstruction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap Manifold

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Row4Design.B4A (halfBox domeHeight)
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)

private theorem compact_lowerSpine (Q : LevelTree) (m : ℕ) (D : Spines Q m) (j : Fin (m+1)) :
    IsCompact (lowerSpine D j) := by
  unfold lowerSpine
  exact (isCompact_iUnion (fun _ => isCompact_iUnion (fun _ => isCompact_range (by fun_prop)))).union
    (isCompact_iUnion (fun _ => isCompact_iUnion (fun _ => isCompact_range (by fun_prop))))

private def halfBoxInside : Set ↥halfBox :=
  {p | ‖p.val.1.1‖ < 2 ∧ |p.val.1.2| < 1 ∧ p.val.2 < 1}

/-- At an open face of a half-box chart of the spine complement, the image
belongs to the physical boundary of the corrected finite stage. -/
theorem halfBox_face_physical {Q : LevelTree} (S : SmoothStage Q 2)
    (chart : C(↥halfBox, Complement Q)) (hemb : IsEmbedding chart)
    (hopen : IsOpen (chart '' halfBoxInside))
    (p : ↥halfBox) (hp : p ∈ halfBoxInside) (hzero : p.val.2 = 0) :
    (chart p).val ∈ physicalBoundary Q 2 := by
  classical
  by_contra hbad
  let _ := S.charts
  let y := (chart p).val
  let J := 𝓡∂ 4
  let E := EuclideanSpace ℝ (Fin 4)
  let e := extChartAt J y
  have hy : J.IsInteriorPoint y :=
    (J.isInteriorPoint_iff_not_isBoundaryPoint y).2 (by
      change y ∉ J.boundary (Stage Q 2)
      rw [S.boundary_eq]
      exact hbad)
  let A : Set (Stage Q 2) := Subtype.val '' (chart '' halfBoxInside)
  have hA : IsOpen A :=
    (compact_lowerSpine Q 2 _ 1).isClosed.isOpen_compl.isOpenMap_subtype_val _ hopen
  let U : Set E := interior e.target ∩ e.symm ⁻¹' A
  have hU : IsOpen U := ((continuousOn_extChartAt_symm y).mono interior_subset).isOpen_inter_preimage
    isOpen_interior hA
  have hye : e y ∈ U := by
    refine ⟨J.isInteriorPoint_iff.mp hy, ?_⟩
    change e.symm (e y) ∈ A
    rw [e.left_inv (mem_extChartAt_source y)]
    exact ⟨chart p, ⟨p,hp,rfl⟩, rfl⟩
  have hcomp (v : U) : e.symm v.val ∈
      (lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1)ᶜ := by
    obtain ⟨x, _, hx⟩ := v.property.2
    exact hx ▸ x.property
  let u (v : U) : Complement Q := ⟨e.symm v.val, hcomp v⟩
  have hr (v : U) : u v ∈ range chart := by
    obtain ⟨x, ⟨q, _, hq⟩, hx⟩ := v.property.2
    exact ⟨q, hq.trans (Subtype.ext hx)⟩
  let φ := hemb.toHomeomorph
  let k (v : U) : (ℂ × ℝ) × ℝ := (φ.symm ⟨u v,hr v⟩).val
  have hcont : Continuous k := by
    refine continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ((continuousOn_extChartAt_symm y).mono (fun _ hv => interior_subset hv.1)).domRestrict.subtype_mk _
  have hinj : Function.Injective k := by
    intro v w hvw
    have hh := φ.symm.injective (Subtype.ext hvw)
    have heq := congrArg (fun x : range chart => x.val.val) hh
    exact Subtype.ext (e.symm.injOn (interior_subset v.property.1) (interior_subset w.property.1) heq)
  let g (v : E) : (ℂ × ℝ) × ℝ := if hv : v ∈ U then k ⟨v,hv⟩ else 0
  have hg : ∀ (v : U), g v.val = k v := by intro v; simp [g,v.property]
  have hc : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (hcont.congr (fun v => (hg v).symm))
  have hi : InjOn g U := by
    intro v hv w hw heq
    exact congrArg Subtype.val (hinj ((hg ⟨v,hv⟩).symm.trans (heq.trans (hg ⟨w,hw⟩))))
  have hfin : Module.finrank ℝ E = Module.finrank ℝ ((ℂ × ℝ) × ℝ) := by
    norm_num [E, finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex]
  have ho := invariance_of_domain_isOpen_image_of_finrank_eq hfin hU hc hi
  have hpoint : g (e y) = p.val := by
    rw [hg (⟨e y,hye⟩ : U)]
    have he : (⟨u ⟨e y,hye⟩,hr ⟨e y,hye⟩⟩ : range chart) = φ p := by
      apply Subtype.ext; apply Subtype.ext
      exact e.left_inv (mem_extChartAt_source y)
    change (φ.symm _).val = p.val
    rw [he, Homeomorph.symm_apply_apply]
  have hmem : p.val ∈ g '' U := ⟨e y, hye, hpoint⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho _ hmem
  let q : (ℂ × ℝ) × ℝ := (p.val.1, -ε / 2)
  have hq : q ∈ ball p.val ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [q] using hε, ?_⟩
    change dist (-ε / 2) p.val.2 < ε
    rw [hzero, Real.dist_eq, sub_zero, abs_of_nonpos (by linarith : -ε / 2 ≤ 0)]
    linarith
  obtain ⟨v,hv,heq⟩ := hball hq
  have hn : 0 ≤ (g v).2 := by
    rw [hg (⟨v,hv⟩ : U)]
    exact (φ.symm ⟨u ⟨v,hv⟩, hr ⟨v,hv⟩⟩).property.2.2.1
  rw [heq] at hn
  change 0 ≤ -ε / 2 at hn
  linarith

theorem MovedCores.boundary_not_mem_spine {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (y : Complement Q) (hy : y.val ∈ physicalBoundary Q 2) : y.val ∉ M.spine := by
  rintro (h | h)
  · exact y.property h
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  obtain ⟨p, ⟨z, rfl⟩, hz⟩ := ha
  exact M.off_boundary a z (hz.symm ▸ hy)

/-- The exact half-box obstruction cannot occur for the repaired input.
The chart assumptions and the graph equation are the ones in the old dome record. -/
theorem no_boundary_dome {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (S : SmoothStage Q 2) (chart : C(↥halfBox, Complement Q)) (hemb : IsEmbedding chart)
    (hopen : IsOpen (chart '' halfBoxInside))
    (graph : ∀ p : ↥halfBox, ‖p.val.1.1‖ ≤ 3 / 2 →
      ((chart p).val ∈ M.spine ↔ p.val.1.2 = 0 ∧ p.val.2 = domeHeight p.val.1.1)) : False := by
  let p : ↥halfBox := ⟨(((1 : ℂ), 0), 0), by norm_num [halfBox]⟩
  have hp : p ∈ halfBoxInside := by norm_num [p, halfBoxInside]
  apply M.boundary_not_mem_spine (chart p) (halfBox_face_physical S chart hemb hopen p hp rfl)
  apply (graph p (by norm_num [p])).2
  norm_num [p, domeHeight]

end Poincare4D.Row34R3
