import B2SLowerPieceOrbit

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

omit [T2Space P] in
theorem lower_piece_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ B.pAxial B.lowerExtendedRoom ∧
    ∀ η : ℝ, ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.pQuadratic η) B.lowerExtendedRoom :=
  ⟨lowerTubeArc_smooth B.lower,fun η =>
    (lowerQuad_contDiff X B.lower.tail.T η).contMDiff.comp_contMDiffOn B.lower.extension_smooth⟩

theorem lower_piece_axial_rate {x : W U} (hx : x ∈ B.lowerExtendedRoom) :
    dfV fiveModel B.pAxial C.strip.V x =
      -(ModelField.theta (lowerChart C).r₀ (B.pRead x) * B.pAxial x) :=
  lowerTubeArc_rate B.lower hx

omit [T2Space P] in
theorem lower_piece_quadratic_rate {x : W U} (hx : x ∈ B.lowerExtendedRoom) (η : ℝ) :
    dfV fiveModel (B.pQuadratic η) C.strip.V x =
      ModelField.theta (lowerChart C).r₀ (B.pRead x) *
        (2 * ‖negPart (lowerChart C).hk (B.pRead x)‖ ^ 2 +
          2 * η * ‖lowerPerp X B.lower.tail.T (B.pRead x)‖ ^ 2) :=
  B.lower.potential_rate η x hx

omit [T2Space P] in
theorem lower_piece_quadratic_rate_sign {x : W U} (hx : x ∈ B.lowerExtendedRoom)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (B.pQuadratic η) C.strip.V x ∧
    (dfV fiveModel (B.pQuadratic η) C.strip.V x = 0 ↔ B.pTransverseZero x) ∧
    (0 < dfV fiveModel (B.pQuadratic η) C.strip.V x ↔ ¬ B.pTransverseZero x) := by
  have hn : 0 ≤ dfV fiveModel (B.pQuadratic η) C.strip.V x := by
    rw [B.lower_piece_quadratic_rate hx]
    have hθ := (ModelField.theta_pos (lowerChart C).hr₀ (B.pRead x)).le
    positivity
  have h0 : dfV fiveModel (B.pQuadratic η) C.strip.V x = 0 ↔ B.pTransverseZero x := by
    constructor
    · intro h
      by_contra! hz
      have hz' : negPart (lowerChart C).hk (B.pRead x) ≠ 0 ∨
          lowerPerp X B.lower.tail.T (B.pRead x) ≠ 0 := not_and_or.mp hz
      exact (B.lower.potential_strict X hx hη hz').ne' h
    · rintro ⟨h₁,h₂⟩
      rw [B.lower_piece_quadratic_rate hx,h₁,h₂]
      simp
  refine ⟨hn,h0,?_⟩
  rw [lt_iff_le_and_ne, and_iff_right hn, ne_comm]
  exact not_congr h0

theorem lower_piece_axial_sign {x : W U} (hx : x ∈ B.lowerExtendedRoom) :
    (dfV fiveModel B.pAxial C.strip.V x < 0 ↔ 0 < B.pAxial x) ∧
    (dfV fiveModel B.pAxial C.strip.V x = 0 ↔ B.pAxial x = 0) ∧
    (0 < dfV fiveModel B.pAxial C.strip.V x ↔ B.pAxial x < 0) := by
  have hθ := ModelField.theta_pos (lowerChart C).hr₀ (B.pRead x)
  rw [B.lower_piece_axial_rate hx, neg_lt_zero, neg_eq_zero, neg_pos,
    mul_pos_iff_of_pos_left hθ, mul_eq_zero, or_iff_right hθ.ne']
  have he : ModelField.theta (lowerChart C).r₀ (B.pRead x) * B.pAxial x < 0 ↔ B.pAxial x < 0 := by
    constructor
    · intro h
      by_contra! h'
      exact h.not_ge (mul_nonneg hθ.le h')
    · exact mul_neg_of_pos_of_neg hθ
  exact ⟨Iff.rfl,Iff.rfl,he⟩

/-- Literal lower-chart differential has a right inverse in both parts
of the q-independent extended domain. -/
theorem lower_read_surjective {x : W U} (hx : x ∈ B.lowerExtendedRoom) :
    Surjective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x) := by
  by_cases hn : x ∈ lowerNativeModelBall C
  · let d := lowerChart C
    obtain ⟨y,hy,he⟩ := C.strip.modelBall_subset_image_ball C.p (lower_mem C) hn
    change d.χ y = x at he
    subst x
    have hread : B.pRead =ᶠ[𝓝 (d.χ y)] (d.χ.symm : W U → Fin 5 → ℝ) := by
      filter_upwards [(isOpen_lowerNativeModelBall C).mem_nhds hn] with z hz
      exact ite_eq_left hz
    have hc := d.mdifferentiableAt_chart hy
    have hd := ((d.mdifferentiableAt_symm ⟨y,hy,rfl⟩).hasMFDerivAt.congr_of_eventuallyEq_abuse hread)
    have hEq : B.pRead ∘ d.χ =ᶠ[𝓝 y] id := by
      have h₀ := hc.continuousAt.eventually hread
      filter_upwards [h₀, Metric.isOpen_ball.mem_nhds hy] with z hz hz'
      exact hz.trans (d.χ.left_inv (d.hball hz'))
    intro w
    refine ⟨mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel d.χ y w,?_⟩
    have h := DFunLike.congr_fun
      ((hd.comp y hc.hasMFDerivAt).congr_of_eventuallyEq_abuse hEq.symm).mfderiv w
    rw [mfderiv_id] at h
    have hd' := DFunLike.congr_fun hd.mfderiv
      (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel d.χ y w)
    exact hd'.trans h.symm
  · let e := B.lower.chart
    have ht : x ∈ lowerModelDomain C B.cp B.lower.sectionData.ρ := hx.resolve_left hn
    have hd : x ∈ e.source := B.lower.chart_source.symm ▸ ht
    have hread : B.pRead =ᶠ[𝓝 x] (e : W U → Fin 5 → ℝ) := by
      filter_upwards [(isOpen_lowerModelDomain C B.lower.sectionData.radius_le).mem_nhds ht] with y hy
      change lowerExtendedModelChart C B.cp y = e y
      rw [lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le
        (Ioo_subset_Icc_self B.lower.sectionData.cut_mem) B.lower.sectionData.cut_lower hy,
        B.lower.chart_forward]
    rw [hread.mfderiv_eq]
    intro w
    have hI := (B.lower.inverse_smooth.contMDiffAt
      (e.open_target.mem_nhds (e.map_source hd))).mdifferentiableAt (by simp)
    have hi : e.symm (e x) = x := e.left_inv hd
    have hD : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) e (e.symm (e x)) :=
      hi.symm ▸ (B.lower.smooth.contMDiffAt (e.open_source.mem_nhds hd)).mdifferentiableAt (by simp)
    refine ⟨mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm (e x) w,?_⟩
    have he : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hd)] with y hy
      exact e.right_inv hy
    have h := DFunLike.congr_fun
      ((hD.hasMFDerivAt.comp (e x) hI.hasMFDerivAt).congr_of_eventuallyEq_abuse he.symm).mfderiv w
    rw [mfderiv_id] at h
    change w = mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e (e.symm (e x))
      (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm (e x) w) at h
    rw [hi] at h
    exact h.symm

/-- The exact derivative in the pure axial direction, including at p.
The vector is the inverse image of the fixed unit axial coordinate vector. -/
theorem lower_piece_axial_direction {x : W U} (hx : x ∈ B.lowerExtendedRoom) (η μ : ℝ) :
    ∃ v : TangentSpace fiveModel x,
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x v = lowerAxialVector B.lower ∧
      mfderiv fiveModel 𝓘(ℝ,ℝ) (B.pBranch η μ) x v = μ := by
  obtain ⟨v,hv⟩ := B.lower_read_surjective hx (lowerAxialVector B.lower)
  exact ⟨v,hv,lowerTube_potential_add_arc_axis B.lower hx η μ hv⟩

omit [T2Space P] in
/-- The actual negative scalar when the original lower index equals one. -/
def lowerNegativeCoord (hindex : Index S C.p = 1) (x : W U) : ℝ :=
  let i : Fin (lowerChart C).k := ⟨0, by
    rw [lowerChart_index C,hindex]
    decide⟩
  (negPart (lowerChart C).hk (B.pRead x)) i

omit [T2Space P] in
theorem lowerNegativeCoord_sq (hindex : Index S C.p = 1) (x : W U) :
    B.lowerNegativeCoord hindex x ^ 2 = ‖negPart (lowerChart C).hk (B.pRead x)‖ ^ 2 := by
  let i : Fin (lowerChart C).k := ⟨0, by rw [lowerChart_index C,hindex]; decide⟩
  let z := negPart (lowerChart C).hk (B.pRead x)
  change (z i) ^ 2 = ‖z‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs,sq_abs]
  · intro j hj hji
    exfalso
    have hd := (lowerChart_index C).trans hindex
    have hj' := j.isLt
    exact hji (Fin.ext (show j.val = 0 by omega))
  · simp

end OriginalCommonRegularTube
end Poincare4D.B2S
