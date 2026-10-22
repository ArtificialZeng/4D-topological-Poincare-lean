import SingleCrossingThickTarget
import UniformNormalNeighborhood

/-!
# CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP: CP1 and CP2

Proves `narrowFaceTarget` and `thickOverlapTarget` of `SingleCrossingThickTarget` (frozen at `408671e41`).

* **CP1** (`narrowFaceTarget_holds`).
  - `narrow_face_eq` is the all-parameter identity of ORIGINAL formulas: `handleAttaching D₃ (u, (δ/r₃) • v)` is
    `χ (recombine (√(2h + r₃²‖(δ/r₃)v‖²) • u) (r₃ • (δ/r₃) • v))`, and that is literally
    `attachingTubeMap D₃ (δ • v, u) = χ (recombine (√(√(2h)² + ‖δ v‖²) • u) (δ • v))`.
  - `attach3δ_eq_tube` transports this by the SAME `B` through `bandAttachingTube_apply_val`.
  - `range_attach3δ` is exactness against the closed whole tube: `v ↦ δ • v` is onto the closed normal ball of radius
    `δ`, with inverse `n ↦ δ⁻¹ • n`.
* **CP2** (`thickOverlapTarget_holds`).
  - **Corner chart.** The actual corner chart comes from `exists_actual_band_corner_chart` at the zero belt slice and
    is re-centred at the actual meeting (`zero_parallel_belt_eq`, `cornerRecenter`, from `f8a6d8bd8`).
  - **Uniform localization.** `exists_uniform_normal_radius` is applied ONCE. The normal variable is the product
    `{y : E2 × E2 // ‖y‖ < min r₂ r₃}`, the sphere parameter is `S² × S²`, and the map is
    `(n₂, n₃, u', v') ↦ (T₂ (n₂, u'), T₃ (n₃, v'))`. The closed bad set is `diagonal ∩ (C.source)ᶜ × univ`. GLOBAL
    singleton incidence makes the zero section avoid it: a zero-section coincidence `β u' = α v'` is `β u`, which is
    in `C.source`.
  - **Bidisk.** `δ = min (ε/2) (ρ/2)`, where `ball 0 ρ ⊆ C.target`. `C.coordinate_eq = pairedNormal` reads both
    normal parameters (`ambientNormal_tube`, `ambientNormal_of_mem`), which gives both inclusions of
    `C '' (beltThick δ ∩ range attach3δ) = closedBall 0 δ ×ˢ closedBall 0 δ`.

`[T2Space P]` makes the diagonal closed and is an explicit instance argument of CP2.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.SingleCrossingThickOverlap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes FramedSphereTransport
open ActualTransverseSphereCornerChart TransverseSphereIntersections NormalTubeParallelTransversality
open ActualCommonLevelPair ActualNormalTubeObstacleAvoidance

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ} {R : RegularBand U g a b} {c₂ c₃ : ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The literal old narrowed attaching face is the original attaching tube with normal `δ • v`, for EVERY `v`. -/
theorem narrow_face_eq (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < handleRadius D₃) (uv : AttachingRegion 3 2) :
    handleAttaching D₃ (uv.1, narrowCell (beltNormalRadius_pos D₃) hδ.le hδr.le uv.2) =
      (attachingTubeMap D₃ (thickNormal hδ.le hδr uv.2, uv.1)).val := by
  have hr := beltNormalRadius_pos D₃
  show D₃.χ (modelHandleMap three_le_five (handleHeight D₃) (handleRadius D₃)
      (attachingInclusion 3 (5-3) (uv.1, narrowCell hr hδ.le hδr.le uv.2))) =
    D₃.χ (attachingModelPoint three_le_five (attachingNormalScale D₃) (δ • uv.2.val) uv.1)
  congr 1
  simp only [modelHandleMap, attachingModelPoint, narrowCell, attachingInclusion, cellBoundaryInclusion,
    Prod.map, id]
  have hpos : handleRadius D₃ • ((δ / handleRadius D₃) • uv.2.val) = δ • uv.2.val := by
    rw [smul_smul, mul_div_cancel₀ _ hr.ne']
  have hsq : 2 * handleHeight D₃ + handleRadius D₃ ^ 2 * ‖(δ / handleRadius D₃) • uv.2.val‖ ^ 2 =
      attachingNormalScale D₃ ^ 2 + ‖δ • uv.2.val‖ ^ 2 := by
    rw [attachingNormalScale_sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hδ.le hr.le), abs_of_nonneg hδ.le]
    field_simp
  rw [hpos, hsq]

/-- The SAME-`B` transport of the narrowed face is the transported original attaching tube. -/
theorem attach3δ_eq_tube (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < handleRadius D₃) (uv : AttachingRegion 3 2) :
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    attach3δ D₃ h₃ B t ht hδ hδr uv = (bandAttachingTube D₃ h₃ B t ht (thickNormal hδ.le hδr uv.2, uv.1)).val := by
  intro _ _
  rw [bandAttachingTube_apply_val]
  exact congrArg (B.maps _ h₃ t ht) (Subtype.ext (narrow_face_eq D₃ hδ hδr uv))

/-- The whole transported narrowed face is EXACTLY the closed whole attaching tube of radius `δ`. -/
theorem range_attach3δ (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < handleRadius D₃) :
    range (attach3δ D₃ h₃ B t ht hδ hδr) = attachingThick D₃ h₃ B t ht δ := by
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  ext x
  constructor
  · rintro ⟨uv, rfl⟩
    refine ⟨(thickNormal hδ.le hδr uv.2, uv.1), ?_, (attach3δ_eq_tube D₃ h₃ B t ht hδ hδr uv).symm⟩
    show ‖δ • uv.2.val‖ ≤ δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le uv.2.2
  · rintro ⟨w, hw, rfl⟩
    have hc : ‖δ⁻¹ • w.1.val‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
      calc δ⁻¹ * ‖w.1.val‖ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hw (inv_pos.2 hδ).le
        _ = 1 := inv_mul_cancel₀ hδ.ne'
    refine ⟨(w.2, ⟨δ⁻¹ • w.1.val, hc⟩), ?_⟩
    rw [attach3δ_eq_tube D₃ h₃ B t ht hδ hδr]
    have hw' : (thickNormal hδ.le hδr ⟨δ⁻¹ • w.1.val, hc⟩, w.2) = w := by
      refine Prod.ext (Subtype.ext ?_) rfl
      show δ • δ⁻¹ • w.1.val = w.1.val
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hw']

/-- **CP1.** -/
theorem narrowFaceTarget_holds : narrowFaceTarget (U := U) (g := g) (hg := hg) (R := R) (c₃ := c₃) := by
  intro D₃ h₃ B t ht δ hδ hδr
  exact ⟨narrow_face_eq D₃ hδ hδr, fun uv => handleAttaching_value D₃ _,
    attach3δ_eq_tube D₃ h₃ B t ht hδ hδr, range_attach3δ D₃ h₃ B t ht hδ hδr⟩

section Ambient
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The ambient normal coordinate of a whole-tube point is its literal normal parameter. -/
theorem ambientNormal_tube {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (w : NormalSphereProduct r) : ambientNormal O T (T w).val = w.1.val := by
  simp [ambientNormal, (T w).property]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ambientNormal_of_mem {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    {x : X} (hx : x ∈ O) : ambientNormal O T x = (T.symm ⟨x, hx⟩).1.val := by
  simp [ambientNormal, hx]
end Ambient

variable [T2Space P]

/-- **CP2.** -/
theorem thickOverlapTarget_holds :
    thickOverlapTarget (U := U) (g := g) (hg := hg) (R := R) (c₂ := c₂) (c₃ := c₃) := by
  intro D₂ h₂ D₃ h₃ B t ht _ _ _ _ O₂ O₃ T₂ T₃ z₂ z₃ u v h hsingle htrans
  -- the actual corner chart at the zero belt slice, re-centred at the actual meeting point
  have hzero := zero_parallel_belt_eq D₂ h₂ B t ht
  have key := exists_actual_band_corner_chart (R := R) (hg := hg) D₂ h₂ D₃ h₃ B t ht z₂ u v
  dsimp only at key
  obtain ⟨C₀, hC1, hC2⟩ := key ((congrFun hzero u).trans h) (meetTransverseAt_congr_left hzero u v h htrans)
  let C := cornerRecenter C₀ (congrFun hzero u)
  have hC1' : ∀ x ∈ C.chart.source, (C.chart x).1 = 0 ↔ x ∈ range (bandBeltSphere D₂ h₂ B t ht) := by
    intro x hx
    have hrange : range (actualBandParallelBeltSphere D₂ h₂ B t ht z₂) = range (bandBeltSphere D₂ h₂ B t ht) := by
      rw [hzero]
    rw [← hrange]
    exact hC1 x hx
  have hcoord : ∀ x ∈ C.chart.source, C.chart x = (ambientNormal O₂ T₂ x, ambientNormal O₃ T₃ x) := by
    intro x hx
    rw [C.coordinate_eq hx]
    exact Prod.ext (sub_zero _) (sub_zero _)
  -- uniform localization of ALL thick intersections, by compactness of `S² × S²`
  have hz₂ : ∀ u', (T₂ (z₂, u')).val = bandBeltSphere D₂ h₂ B t ht u' :=
    fun u' => congrFun (bandBeltTube_zero_section D₂ h₂ B t ht) u'
  have hz₃ : ∀ v', (T₃ (z₃, v')).val = bandAttachingSphere D₃ h₃ B t ht v' :=
    fun v' => congrFun (bandAttachingTube_zero_section D₃ h₃ B t ht) v'
  let r := min (handleRadius D₂) (handleRadius D₃)
  have hr : 0 < r := lt_min (beltNormalRadius_pos D₂) (beltNormalRadius_pos D₃)
  have hn₂ : ∀ y : {y : E2 × E2 // ‖y‖ < r}, ‖y.val.1‖ < handleRadius D₂ := fun y =>
    lt_of_le_of_lt (norm_fst_le _) (lt_of_lt_of_le y.2 (min_le_left _ _))
  have hn₃ : ∀ y : {y : E2 × E2 // ‖y‖ < r}, ‖y.val.2‖ < handleRadius D₃ := fun y =>
    lt_of_le_of_lt (norm_snd_le _) (lt_of_lt_of_le y.2 (min_le_right _ _))
  let F : ({y : E2 × E2 // ‖y‖ < r} × (CellBoundary 3 × CellBoundary 3)) → FullLevel U g t × FullLevel U g t :=
    fun p => ((T₂ (⟨p.1.val.1, hn₂ p.1⟩, p.2.1)).val, (T₃ (⟨p.1.val.2, hn₃ p.1⟩, p.2.2)).val)
  have hF : Continuous F := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_subtype_val.comp (T₂.continuous.comp
        ((Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
          (continuous_fst.comp continuous_snd)))
    · exact continuous_subtype_val.comp (T₃.continuous.comp
        ((Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
          (continuous_snd.comp continuous_snd)))
  let K : Set (FullLevel U g t × FullLevel U g t) := diagonal _ ∩ Prod.fst ⁻¹' (C.chart.source)ᶜ
  have hK : IsClosed K := isClosed_diagonal.inter (C.chart.open_source.isClosed_compl.preimage continuous_fst)
  have hcpt : CompactSpace (CellBoundary 3) := inferInstance
  have hzeroK : ∀ s : CellBoundary 3 × CellBoundary 3, F (⟨0, by simpa using hr⟩, s) ∉ K := by
    rintro s ⟨hdiag, hns⟩
    have e1 : (F (⟨0, by simpa using hr⟩, s)).1 = bandBeltSphere D₂ h₂ B t ht s.1 := hz₂ s.1
    have e2 : (F (⟨0, by simpa using hr⟩, s)).2 = bandAttachingSphere D₃ h₃ B t ht s.2 := hz₃ s.2
    have hd : (F (⟨0, by simpa using hr⟩, s)).1 = (F (⟨0, by simpa using hr⟩, s)).2 := hdiag
    have hmem : bandBeltSphere D₂ h₂ B t ht s.1 ∈
        range (bandBeltSphere D₂ h₂ B t ht) ∩ range (bandAttachingSphere D₃ h₃ B t ht) :=
      ⟨⟨s.1, rfl⟩, ⟨s.2, (e2.symm.trans hd.symm).trans e1⟩⟩
    rw [hsingle] at hmem
    apply hns
    rw [e1, show bandBeltSphere D₂ h₂ B t ht s.1 = bandBeltSphere D₂ h₂ B t ht u from hmem]
    exact C.mem_source
  obtain ⟨ε, hε, hεr, havoid⟩ := exists_uniform_normal_radius hr F hF K hK hzeroK
  -- a target ball around the centre
  have h0 : (0 : E2 × E2) ∈ C.chart.target := by
    have := C.chart.map_source C.mem_source
    rwa [C.center_eq] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 C.chart.open_target 0 h0
  let δ := min (ε/2) (ρ/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hρ)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  have hδ₂ : δ < handleRadius D₂ := lt_of_lt_of_le hδε (hεr.trans (min_le_left _ _))
  have hδ₃ : δ < handleRadius D₃ := lt_of_lt_of_le hδε (hεr.trans (min_le_right _ _))
  -- the whole thick overlap lies in the chart source
  have hsub : beltThick D₂ h₂ B t ht δ ∩ range (attach3δ D₃ h₃ B t ht hδ hδ₃) ⊆ C.chart.source := by
    rintro x ⟨⟨w₂, hw₂, rfl⟩, hx₃⟩
    rw [range_attach3δ] at hx₃
    obtain ⟨w₃, hw₃, hx⟩ := hx₃
    have hp : ‖((w₂.1.val, w₃.1.val) : E2 × E2)‖ < r := by
      rw [Prod.norm_def]
      exact max_lt (lt_of_le_of_lt hw₂ (lt_of_lt_of_le hδε hεr)) (lt_of_le_of_lt hw₃ (lt_of_lt_of_le hδε hεr))
    have hpε : ‖((w₂.1.val, w₃.1.val) : E2 × E2)‖ ≤ ε := by
      rw [Prod.norm_def]
      exact max_le (hw₂.trans hδε.le) (hw₃.trans hδε.le)
    by_contra hns
    exact havoid ⟨(w₂.1.val, w₃.1.val), hp⟩ hpε (w₂.2, w₃.2) ⟨hx.symm, hns⟩
  -- the closed bidisk lies in the chart target
  have hbidisk : closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ ⊆ C.chart.target := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    apply hball
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    rw [mem_closedBall_zero_iff] at hp hq
    exact max_lt (lt_of_le_of_lt hp hδρ) (lt_of_le_of_lt hq hδρ)
  refine ⟨δ, hδ, hδ₂, hδ₃, C, hC1', hC2, fun uv => attach3δ_eq_tube D₃ h₃ B t ht hδ hδ₃ uv,
    range_attach3δ D₃ h₃ B t ht hδ hδ₃, hsub, hbidisk, ?_⟩
  -- the exact bidisk
  ext ⟨p, q⟩
  constructor
  · rintro ⟨x, hx, hxpq⟩
    have hxs := hsub hx
    obtain ⟨⟨w₂, hw₂, rfl⟩, hx₃⟩ := hx
    rw [range_attach3δ] at hx₃
    obtain ⟨w₃, hw₃, hx⟩ := hx₃
    rw [hcoord _ hxs] at hxpq
    rw [← hxpq]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ambientNormal_tube]
      exact hw₂
    · rw [mem_closedBall_zero_iff, ← hx, ambientNormal_tube]
      exact hw₃
  · intro hpq
    have ht' := hbidisk hpq
    have hs := C.chart.map_target ht'
    have hO := C.source_subset hs
    have hc := hcoord _ hs
    rw [C.chart.right_inv ht'] at hc
    obtain ⟨hp, hq⟩ := Prod.mk.inj hc
    refine ⟨C.chart.symm (p, q), ⟨?_, ?_⟩, C.chart.right_inv ht'⟩
    · refine ⟨T₂.symm ⟨_, hO.1⟩, ?_, congrArg Subtype.val (T₂.apply_symm_apply ⟨_, hO.1⟩)⟩
      rw [← ambientNormal_of_mem O₂ T₂ hO.1, ← hp]
      exact mem_closedBall_zero_iff.1 hpq.1
    · rw [range_attach3δ]
      refine ⟨T₃.symm ⟨_, hO.2⟩, ?_, congrArg Subtype.val (T₃.apply_symm_apply ⟨_, hO.2⟩)⟩
      rw [← ambientNormal_of_mem O₃ T₃ hO.2, ← hq]
      exact mem_closedBall_zero_iff.1 hpq.2

end Poincare4D.SingleCrossingThickOverlap

#print axioms Poincare4D.SingleCrossingThickOverlap.narrowFaceTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.thickOverlapTarget_holds
