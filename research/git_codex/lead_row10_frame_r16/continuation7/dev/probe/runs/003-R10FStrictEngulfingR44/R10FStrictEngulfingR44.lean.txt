import R10FProtectedEngulfingR43
import R10FSmoothBallR43

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open R41 R42 R43

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Every engulfed upper component lands strictly in the open interior of its closed 4-ball. -/
def StrictUpperInterior {P : PlacementFamilyLeaf} (E : RelativeEngulfingLeaf P) : Prop :=
  ∀ Q G pin ε hε v,
    (engulf P E (Q := Q) G pin ε hε).move '' placedUpperSix (placed P G pin).into v ⊆
      ((engulf P E (Q := Q) G pin ε hε).ball v).chart '' {z : FourBall | ‖z.val‖ < 1}

/-- Shrinking by half the ball radius keeps the compact set inside the open ball interior
while retaining every property of `Engulfed` and interior ball placement. -/
theorem shrink_chart_compact_strict {Y : Type} [MetricSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
    (U : Opens Y) (e : E₄ ≃ₘ⟮𝓘(ℝ,E₄),𝓡∂ 4⟯ U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Y ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y) (B : ClosedFourBall Y),
      EqOn G id (U : Set Y)ᶜ ∧ range B.chart ⊆ U ∧
      (∀ y z, y ∈ range B.chart → z ∈ range B.chart → dist y z < ε) ∧
      G '' K ⊆ B.chart '' {z : FourBall | ‖z.val‖ < 1} := by
  let j : E₄ → Y := fun x => (e x).val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  have hjr : range j = U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact (e x).property
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hc : IsCompact (j ⁻¹' K) := hj.isInducing.isCompact_preimage' hK (hjr.symm ▸ hKU)
  obtain ⟨w, hw, hwj⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.preimage hj.continuous).mem_nhds
      (show j 0 ∈ ball (j 0) (ε / 2) from mem_ball_self (by linarith)))
  let s := w / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsw : s < w := by dsimp [s]; linarith
  obtain ⟨r, hsr, hKr⟩ := hc.isBounded.subset_closedBall_lt s 0
  have hr : 0 < r := hs.trans hsr
  have hd : 0 < (s / 2) / r := div_pos (half_pos hs) hr
  have hd1 : (s / 2) / r ≤ 1 := (div_le_one hr).mpr (by linarith)
  obtain ⟨f, S, hS, _, hf, hfix⟩ :=
    exists_supported_dilation (E := E₄) (show r < r + 1 by linarith) hd hd1
  let q : U ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ U := (e.symm.trans f).trans e
  have hSJ : j '' S ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact (e x).property
  have hq : ∀ x : U, x.val ∉ j '' S → q x = x := by
    intro x hx
    have hn : e.symm x ∉ S := fun h =>
      hx ⟨e.symm x, h, congrArg Subtype.val (e.apply_symm_apply x)⟩
    change e (f (e.symm x)) = x
    rw [hfix hn]
    exact e.apply_symm_apply x
  let G := extendCompactDiffeomorph U q (j '' S) (hS.image hj.continuous).isClosed hSJ hq
  let B := chartBall U e s hs
  have hB : range B.chart = j '' closedBall 0 s := chartBall_range U e hs
  refine ⟨G, B, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact identityExtension_off U q (j '' S) hq x (fun h => hx (hSJ h))
  · rw [hB]; rintro _ ⟨x, _, rfl⟩; exact (e x).property
  · rw [hB]
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have hx' : dist (j x) (j 0) < ε / 2 := hwj (closedBall_subset_ball hsw hx)
    have hy' : dist (j y) (j 0) < ε / 2 := hwj (closedBall_subset_ball hsw hy)
    have ht := dist_triangle_right (j x) (j y) (j 0)
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ : y ∈ range j := hjr.symm ▸ hKU hy
    have hfx : f x = ((s / 2) / r) • x := hf (hKr hy)
    have hnorm : ‖s⁻¹ • f x‖ < 1 := by
      rw [hfx, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr hs) hd)]
      have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hKr hy)
      have h1 : s⁻¹ * ((s / 2) / r) * ‖x‖ ≤ s⁻¹ * ((s / 2) / r) * r :=
        mul_le_mul_of_nonneg_left hxr (mul_nonneg (inv_nonneg.mpr hs.le) hd.le)
      have h2 : s⁻¹ * ((s / 2) / r) * r = 1 / 2 := by field_simp [hs.ne', hr.ne']
      linarith
    refine ⟨⟨s⁻¹ • f x, mem_closedBall_zero_iff.mpr hnorm.le⟩, hnorm, ?_⟩
    change (e (s • (s⁻¹ • f x))).val = identityExtension U q (e x).val
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, identityExtension_on]
    change (e (f x)).val = (e (f (e.symm (e x)))).val
    rw [e.symm_apply_apply]

/-- Any `ProtectedUpperChartLeaf P` produces a valid `RelativeEngulfingLeaf P`
whose balls lie in the host interior and strictly engulf every upper component. -/
theorem strictEngulfing_of_protected_charts (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) :
    ∃ E : RelativeEngulfingLeaf P, EngulfingBallsInInterior E ∧ StrictUpperInterior E := by
  have hstep : ∀ Q (G : GeometricTower Q 5) (pin : Thm51Rows34.R2.BlockPin G)
      (ε : ℝ) (_ : 0 < ε),
      ∃ H : Engulfed (placed P G pin) ε,
        (∀ v, range (H.ball v).chart ⊆ (physicalBoundary Q 5)ᶜ) ∧
        (∀ v, H.move '' placedUpperSix (placed P G pin).into v ⊆
          (H.ball v).chart '' {z : FourBall | ‖z.val‖ < 1}) := by
    intro Q G pin ε hε
    letI := G.smoothStage.charts
    let C := (U Q G pin).some
    have h v := shrink_chart_compact_strict (C.opens v) (C.chart v)
      (isCompact_placedUpperSix (placed P G pin).into v) (C.upper v) hε
    choose A B hfix hball hsmall hcarries using h
    obtain ⟨move, hmove, houtside⟩ := disjoint_motions
      (fun v => (C.opens v : Set (Stage Q 5))) C.disjoint A hfix
    have hprotected (x : Stage Q 5) (hx :
        x ∈ physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩) : move x = x := by
      apply houtside
      rintro h
      obtain ⟨v, hv⟩ := mem_iUnion.mp h
      exact C.avoids_protected v hv hx
    refine ⟨{
      move := move.toHomeomorph
      smooth := move.contMDiff
      inverse_smooth := move.symm.contMDiff
      fixes_boundary := fun x hx => hprotected x (Or.inl hx)
      fixes_spines := fun j x hx => hprotected x (Or.inr
        (lowerSpine_monoR3 G.spines (show j.val ≤ (2 : ℕ) by omega) hx))
      ball := B
      disjoint_ball := fun v w hne => (C.disjoint hne).mono (hball v) (hball w)
      small_ball := hsmall
      carries_upper := fun v y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨z, _, hz⟩ := hcarries v ⟨x, hx, rfl⟩
        change move x ∈ range (B v).chart
        rw [hmove v (C.upper v hx), ← hz]
        exact mem_range_self z },
      fun v _ hy hb => C.avoids_protected v (hball v hy) (Or.inl hb),
      fun v y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        change move x ∈ _
        rw [hmove v (C.upper v hx)]
        exact hcarries v ⟨x, hx, rfl⟩⟩
  exact ⟨fun Q G pin ε hε => (hstep Q G pin ε hε).choose,
    fun Q G pin ε hε => (hstep Q G pin ε hε).choose_spec.1,
    fun Q G pin ε hε => (hstep Q G pin ε hε).choose_spec.2⟩

/-- Equal-dimensional invariance of domain: an interior point of a closed 4-ball
maps into the topological interior of the ball's image in any half-space 4-manifold. -/
theorem open_ball_image_in_interior {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) Y] {f : FourBall → Y}
    (hf : Continuous f) (hi : Injective f) {z : FourBall} (hz : ‖z.val‖ < 1) :
    f z ∈ interior (range f) := by
  let inc : E₄ → FourBall := fun w =>
    ⟨(smoothUnitBall (E := E₄) w).val, ball_subset_closedBall (smoothUnitBall (E := E₄) w).property⟩
  have hinc_c : Continuous inc :=
    (continuous_subtype_val.comp (smoothUnitBall (E := E₄)).continuous).subtype_mk _
  have hinc_i : Injective inc := fun a b hab =>
    (smoothUnitBall (E := E₄)).injective
      (Subtype.ext (congrArg (Subtype.val : FourBall → E₄) hab))
  let d := extChartAt (𝓡∂ 4) (f z)
  have hd_open : IsOpen d.source := by
    change IsOpen (extChartAt (𝓡∂ 4) (f z)).source
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace 4) (f z)).open_source
  let V : Set E₄ := (f ∘ inc) ⁻¹' d.source
  have hV : IsOpen V := hd_open.preimage (hf.comp hinc_c)
  let g : E₄ → E₄ := d ∘ f ∘ inc
  have hgc : ContinuousOn g V :=
    (continuousOn_extChartAt (I := 𝓡∂ 4) (f z)).comp (hf.comp hinc_c).continuousOn (fun _ h => h)
  have hgi : InjOn g V := fun _ ha _ hb hab => hinc_i (hi (d.injOn ha hb hab))
  have hO : IsOpen (g '' V) := invariance_of_domain_isOpen_image_of_finrank_eq rfl hV hgc hgi
  have hW : IsOpen (d.source ∩ d ⁻¹' (g '' V)) :=
    (continuousOn_extChartAt (I := 𝓡∂ 4) (f z)).isOpen_inter_preimage hd_open hO
  have hsub : d.source ∩ d ⁻¹' (g '' V) ⊆ range f := by
    rintro y ⟨hy, w, hw, hgw⟩
    have hyw : y = f (inc w) := d.injOn hy hw hgw.symm
    exact ⟨inc w, hyw.symm⟩
  let u : E₄ := (smoothUnitBall (E := E₄)).symm ⟨z.val, mem_ball_zero_iff.mpr hz⟩
  have hu : inc u = z := Subtype.ext (congrArg (Subtype.val : unitOpen E₄ → E₄)
    ((smoothUnitBall (E := E₄)).apply_symm_apply ⟨z.val, mem_ball_zero_iff.mpr hz⟩))
  have huV : u ∈ V := by
    change f (inc u) ∈ d.source
    rw [hu]
    exact mem_extChartAt_source (f z)
  exact interior_maximal hsub hW ⟨mem_extChartAt_source (f z), u, huV, by simp [g, hu]⟩

end Poincare4D.R10F.R44
