import I4CCollarExcision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Unconditional finite generation of `H_0(K_X ∩ V_s; ℤ)` (`I4CCompactSideH0`)

Proves unconditionally (zero hypotheses, standard 3 axioms):
- `i4CompactSideH0FG_holds : I4CompactSideH0FG U`:
  using `exists_frontierCollarBuffer` and coordinate balls in the 4-manifolds `P` and `U`,
  every path component of the compact side `K_X ∩ V_s` is open in `K_X ∩ V_s`, hence
  `ZerothHomotopy (compactMinusSide n X)` is finite and `H_0` is finitely generated over `ℤ`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- `range (bottom U) = {w : W U | w.val.2 = 0}` is closed in `W U` (without `R`). -/
lemma isClosed_sideSet_bottom : IsClosed (sideSet U .bottom) := by
  have heq : sideSet U .bottom = {w : W U | w.val.2 = (0 : unitInterval)} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩; rfl
    · intro hw; exact ⟨w.val.1, Subtype.ext (Prod.ext rfl hw.symm)⟩
  rw [heq]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- `range (top U) = {w : W U | w.val.2 = 1}` is closed in `W U` (without `R`). -/
lemma isClosed_sideSet_top : IsClosed (sideSet U .top) := by
  have heq : sideSet U .top = {w : W U | w.val.2 = (1 : unitInterval)} := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩; rfl
    · intro hw
      have hu : w.val.1 ∈ (U : Set P) := by
        rcases w.property with hlt | hmem
        · exact absurd (hw ▸ hlt) (lt_irrefl _)
        · exact hmem
      exact ⟨⟨w.val.1, hu⟩, Subtype.ext (Prod.ext rfl hw.symm)⟩
  rw [heq]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- Either side `sideSet U s` is closed in `W U` unconditionally. -/
lemma isClosed_sideSet_uncond (s : Side) : IsClosed (sideSet U s) := by
  cases s with
  | bottom => exact isClosed_sideSet_bottom
  | top => exact isClosed_sideSet_top

/-- `sideSet U .bottom ≃ₜ P`. -/
def sideSetBottomHomeomorph : (sideSet U .bottom : Set (W U)) ≃ₜ P where
  toFun w := w.val.val.1
  invFun p := ⟨bottom (U : Set P) p, ⟨p, rfl⟩⟩
  left_inv := by rintro ⟨_, p, rfl⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := (bottom (U : Set P)).continuous.subtype_mk _

private lemma top_mem_U {w : W U} (hw : w ∈ sideSet U .top) : w.val.1 ∈ (U : Set P) := by
  rcases hw with ⟨u, hu⟩
  have h1 : (top (U : Set P) u).val.1 = u.val := rfl
  rw [← hu, h1]
  exact u.property

/-- `sideSet U .top ≃ₜ U`. -/
def sideSetTopHomeomorph : (sideSet U .top : Set (W U)) ≃ₜ U where
  toFun w := ⟨w.val.val.1, top_mem_U w.property⟩
  invFun u := ⟨top (U : Set P) u, ⟨u, rfl⟩⟩
  left_inv := by rintro ⟨_, u, rfl⟩; rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (top (U : Set P)).continuous.subtype_mk _

/-- In any Euclidean4-charted manifold `M`, every open neighborhood of `x` contains an open
path-connected neighborhood of `x` (image of a coordinate ball). -/
lemma exists_open_pathConnected_sub_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euclidean4 M] {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ V : Set M, V ⊆ O ∧ IsOpen V ∧ x ∈ V ∧ IsPathConnected V := by
  let e := chartAt Euclidean4 x
  have hxS : x ∈ e.source := mem_chart_source Euclidean4 x
  have hImgOpen : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hO
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source hxS, by change e.symm (e x) ∈ O; rw [e.left_inv hxS]; exact hx⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hImgOpen (e x) hex_mem
  let V : Set M := e.symm '' ball (e x) r
  have hV_sub : V ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hball hv).2
  have hV_open : IsOpen V := by
    have heq : V = e.source ∩ e ⁻¹' ball (e x) r := by
      ext m
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hvt : v ∈ e.target := (hball hv).1
        exact ⟨e.map_target hvt, by change e (e.symm v) ∈ ball (e x) r; rw [e.right_inv hvt]; exact hv⟩
      · rintro ⟨hmS, hmB⟩
        exact ⟨e m, hmB, e.left_inv hmS⟩
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
  have hx_V : x ∈ V := ⟨e x, mem_ball_self hr_pos, e.left_inv hxS⟩
  have hV_pc : IsPathConnected V := by
    have hball_pc : IsPathConnected (ball (e x) r) :=
      (convex_ball (e x) r).isPathConnected (nonempty_ball.mpr hr_pos)
    exact hball_pc.image' (e.continuousOn_symm.mono fun v hv => (hball hv).1)
  exact ⟨V, hV_sub, hV_open, hx_V, hV_pc⟩

/-- Every open neighborhood in `sideSet U s` contains an open path-connected neighborhood. -/
lemma exists_open_pathConnected_sideSet (s : Side) {O : Set (sideSet U s)} (hO : IsOpen O)
    {x : sideSet U s} (hx : x ∈ O) :
    ∃ V : Set (sideSet U s), V ⊆ O ∧ IsOpen V ∧ x ∈ V ∧ IsPathConnected V := by
  cases s with
  | bottom =>
    let e := sideSetBottomHomeomorph (U := U)
    obtain ⟨W, hW_sub, hW_open, hxW, hW_pc⟩ :=
      exists_open_pathConnected_sub_chart (hO.preimage e.symm.continuous)
        (show e x ∈ e.symm ⁻¹' O by simpa using hx)
    refine ⟨e.symm '' W, ?_, e.symm.isOpenMap W hW_open, ⟨e x, hxW, e.symm_apply_apply x⟩,
      hW_pc.image e.symm.continuous⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hW_sub hw
  | top =>
    let e := sideSetTopHomeomorph (U := U)
    obtain ⟨W, hW_sub, hW_open, hxW, hW_pc⟩ :=
      exists_open_pathConnected_sub_chart (hO.preimage e.symm.continuous)
        (show e x ∈ e.symm ⁻¹' O by simpa using hx)
    refine ⟨e.symm '' W, ?_, e.symm.isOpenMap W hW_open, ⟨e x, hxW, e.symm_apply_apply x⟩,
      hW_pc.image e.symm.continuous⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hW_sub hw

/-- If `Y` is compact and every path component is open, `ZerothHomotopy Y` is finite. -/
lemma finite_zerothHomotopy_of_compact_open_pathComponents {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (hopen : ∀ y : Y, IsOpen (pathComponent y)) :
    Finite (ZerothHomotopy Y) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => pathComponent y) hopen
    (fun y _ => mem_iUnion.mpr ⟨y, mem_pathComponent_self y⟩)
  have hsurj : Surjective (fun y : s => (Quotient.mk _ y.val : ZerothHomotopy Y)) := by
    intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨i, his, hyi⟩ := mem_iUnion₂.mp (hs (mem_univ y))
      exact ⟨⟨i, his⟩, Quotient.sound hyi⟩
  exact Finite.of_surjective _ hsurj

/-- A space with finitely many path components has finitely generated `H_0(Y; ℤ)`. -/
lemma module_finite_h0_of_finite_zerothHomotopy {Y : Type} [TopologicalSpace Y]
    (hfin : Finite (ZerothHomotopy Y)) :
    Module.Finite ℤ (integralSingularHomology 0 Y) := by
  have : Fintype (ZerothHomotopy Y) := Fintype.ofFinite _
  let e1 : integralSingularHomology 0 Y ≅
      ∐ (fun _ : ZerothHomotopy Y => integralSingularCoefficients.{0}) :=
    TopCat.singularHomology₀Iso (TopCat.of Y) integralSingularCoefficients.{0}
  let e2 : (∐ (fun _ : ZerothHomotopy Y => integralSingularCoefficients.{0})) ≅
      ModuleCat.of ℤ (DirectSum (ZerothHomotopy Y) fun _ => ULift.{0} ℤ) :=
    ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy Y => integralSingularCoefficients.{0})
  let e : integralSingularHomology 0 Y ≃ₗ[ℤ]
      DirectSum (ZerothHomotopy Y) (fun _ => ULift.{0} ℤ) :=
    (e1 ≪≫ e2).toLinearEquiv
  have : Module.Finite ℤ (ULift.{0} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
  have : Module.Finite ℤ (DirectSum (ZerothHomotopy Y) (fun _ => ULift.{0} ℤ)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℤ (ZerothHomotopy Y) (fun _ => ULift.{0} ℤ)).symm
  exact Module.Finite.equiv e.symm

/-- UNCONDITIONAL LEAF I4a-2: `H_0(K_X ∩ V_s; ℤ)` is finitely generated over `ℤ`. -/
theorem i4CompactSideH0FG_holds : I4CompactSideH0FG U := by
  intro n X N hK
  let s := minusSide n
  obtain ⟨B⟩ := exists_frontierCollarBuffer X N (isCompact_frontier_of_compactCompl hK)
  have hKside_compact : IsCompact (compactMinusSide n X) := by
    have : CompactSpace (compactCompl X) := isCompact_iff_compactSpace.mp hK
    exact ((isClosed_sideSet_uncond s).preimage continuous_subtype_val).isCompact
  have : CompactSpace (compactMinusSide n X) := isCompact_iff_compactSpace.mp hKside_compact
  apply module_finite_h0_of_finite_zerothHomotopy
  apply finite_zerothHomotopy_of_compact_open_pathComponents
  intro y0
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let yS : sideSet U s := ⟨y.val.val, y.property⟩
  let U_side : Set (sideSet U s) := {w : sideSet U s | w.val ∈ B.U_buf}
  have hU_open : IsOpen U_side := B.isOpen_buf.preimage continuous_subtype_val
  have hy_mem : yS ∈ U_side := B.compl_subset_buf y.val.property
  obtain ⟨V_side, hV_sub, hV_open, hy_V, hV_pc⟩ :=
    exists_open_pathConnected_sideSet s hU_open hy_mem
  let V_K : Set (compactMinusSide n X) :=
    {z : compactMinusSide n X | (⟨z.val.val, z.property⟩ : sideSet U s) ∈ V_side}
  have hVK_open : IsOpen V_K :=
    hV_open.preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hVK_sub : V_K ⊆ pathComponent y0 := by
    intro z hz
    obtain ⟨γ, hγ⟩ := hV_pc.joinedIn yS hy_V _ hz
    let γK : Path y z :=
      { toFun := fun t =>
          ⟨⟨B.H (1, (γ t).val), B.H_one_buf (γ t).val (hV_sub (hγ t))⟩,
            (B.H_strata 1 (γ t).val s).mpr (γ t).property⟩
        continuous_toFun :=
          ((B.H.continuous.comp (continuous_const.prodMk
            (continuous_subtype_val.comp γ.continuous))).subtype_mk _).subtype_mk _
        source' := by
          apply Subtype.ext; apply Subtype.ext
          change B.H (1, (γ 0).val) = y.val.val
          rw [γ.source]
          exact B.H_fix_compl 1 y.val.val y.val.property
        target' := by
          apply Subtype.ext; apply Subtype.ext
          change B.H (1, (γ 1).val) = z.val.val
          rw [γ.target]
          exact B.H_fix_compl 1 z.val.val z.val.property }
    exact hy.trans ⟨γK⟩
  exact Filter.mem_of_superset (hVK_open.mem_nhds hy_V) hVK_sub

end Poincare4D.H1.Handle.I4C
