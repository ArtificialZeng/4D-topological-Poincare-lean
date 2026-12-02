import B2STwoChartTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {f : W U → ℝ} {a b : ℝ} {crit : Finset (W U)}
  (G : GradientLikeStrip fiveModel f a b crit) (p : W U) (hp : p ∈ crit)

def stripHalfBall : Set (W U) :=
  (G.chart p hp).χ '' {y | morseNorm 5 y ≤ (G.chart p hp).r₀ / 2}

def shrinkScalar (r : ℝ) (x : W U) : ℝ :=
  if x ∈ stripHalfBall G p hp then
    ModelField.theta r ((G.chart p hp).χ.symm x) /
      ModelField.theta (G.chart p hp).r₀ ((G.chart p hp).χ.symm x)
  else 1

omit [T2Space P] in
private theorem chartPullback_injective {x : W U}
    (hx : x ∈ (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R') :
    Injective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (G.chart p hp).χ.symm x) := by
  let d := G.chart p hp
  have hc := mfderiv_comp (I' := 𝓘(ℝ,Fin 5 → ℝ)) x
    (d.mdifferentiableAt_chart (d.symm_mem_ball hx)) (d.mdifferentiableAt_symm hx)
  have he : d.χ ∘ d.χ.symm =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem (d.isOpen_image_ball.mem_nhds hx) fun _ hy => d.symm_image_eq hy
  have hi := he.mfderiv_eq (I := fiveModel) (I' := fiveModel)
  rw [mfderiv_id] at hi
  intro v w hvw
  exact ((DFunLike.congr_fun (hc.symm.trans hi) v).symm.trans
    (congrArg (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel d.χ (d.χ.symm x)) hvw)).trans
    (DFunLike.congr_fun (hc.symm.trans hi) w)

theorem shrinkScalar_continuous {r : ℝ} (hr : 0 < r)
    (hle : r ≤ (G.chart p hp).r₀) : Continuous (shrinkScalar G p hp r) := by
  let d := G.chart p hp
  let K := stripHalfBall G p hp
  let V := d.χ '' {y | morseNorm 5 y < d.r₀ / 2}
  have hR : d.r₀ / 2 < d.R' :=
    (half_r₀_lt_rm (D := G) (p := p) (hp := hp)).trans (G.rm_lt_R' p hp)
  have hk : IsClosed K := (d.isCompact_image_le hR).isClosed
  have hv : IsOpen V := d.isOpen_image_of_lt hR.le
  have hVK : V ⊆ K := image_mono fun y hy =>
    show morseNorm 5 y ≤ d.r₀ / 2 from le_of_lt hy
  have hKt : K ⊆ d.χ.target := by
    rintro x ⟨y, hy, rfl⟩
    exact d.χ.mapsTo (d.hball (half_r₀_ball_subset (D := G) (p := p) (hp := hp) hy))
  have hs : ContinuousOn d.χ.symm K := d.χ.continuousOn_symm.mono hKt
  have h₁ : ContinuousOn (shrinkScalar G p hp r) K := by
    apply ((ModelField.continuous_theta hr).comp_continuousOn hs |>.div
      ((ModelField.continuous_theta d.hr₀).comp_continuousOn hs)
      (fun x _ => (ModelField.theta_pos d.hr₀ (d.χ.symm x)).ne')).congr
    intro x hx
    exact ite_eq_left hx
  have h₂ : ContinuousOn (shrinkScalar G p hp r) Vᶜ := by
    apply (@continuousOn_const _ _ _ _ Vᶜ (1 : ℝ)).congr
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hxK
      have hyball := half_r₀_ball_subset (D := G) (p := p) (hp := hp) hy
      have hyge : d.r₀ / 2 ≤ morseNorm 5 y :=
        le_of_not_gt (fun h => hx (mem_image_of_mem _ h))
      unfold shrinkScalar
      rw [ite_eq_left (show d.χ y ∈ stripHalfBall G p hp from mem_image_of_mem _ hy),
        d.χ.left_inv (d.hball hyball), ModelField.theta_eq hr (by linarith),
        ← ModelField.theta_eq d.hr₀ hyge, div_self (ModelField.theta_pos d.hr₀ y).ne']
    · exact ite_eq_right hxK
  have he : K ∪ Vᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ V
    · exact Or.inl (hVK hx)
    · exact Or.inr hx
  rw [← continuousOn_univ, ← he]
  exact h₁.union_of_isClosed h₂ hk hv.isClosed_compl

theorem shrinkScalar_bounds {r : ℝ} (hr : 0 < r) (hle : r ≤ (G.chart p hp).r₀) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x, m ≤ shrinkScalar G p hp r x ∧ shrinkScalar G p hp r x ≤ M := by
  let d := G.chart p hp
  let K := stripHalfBall G p hp
  have hK : IsCompact K := d.isCompact_image_le
    ((half_r₀_lt_rm (D := G) (p := p) (hp := hp)).trans (G.rm_lt_R' p hp))
  have hne : K.Nonempty :=
    ⟨d.χ 0, mem_image_of_mem _ (by rw [mem_ofPred_eq, morseNorm_zero]; linarith [d.hr₀])⟩
  have hcont := shrinkScalar_continuous G p hp hr hle
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  refine ⟨min 1 (shrinkScalar G p hp r u), max 1 (shrinkScalar G p hp r v), ?_, ?_⟩
  · apply lt_min zero_lt_one
    rw [shrinkScalar, ite_eq_left hu]
    exact div_pos (ModelField.theta_pos hr _) (ModelField.theta_pos d.hr₀ _)
  · intro x
    by_cases hx : x ∈ stripHalfBall G p hp
    · exact ⟨(min_le_right _ _).trans (hmin hx), (hmax hx).trans (le_max_right _ _)⟩
    · have he : shrinkScalar G p hp r x = 1 := ite_eq_right hx
      rw [he]
      exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem shrinkAt_field_eq_scalar {r : ℝ} (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f)
    (hr : 0 < r) (hle : r ≤ (G.chart p hp).r₀) (x : W U) :
    (shrinkAt (D := G) hf hr hle).V x = shrinkScalar G p hp r x • G.V x := by
  by_cases hx : x ∈ stripHalfBall G p hp
  · obtain ⟨y, hy, rfl⟩ := hx
    let d := G.chart p hp
    have hyR := half_r₀_ball_subset (D := G) (p := p) (hp := hp) hy
    have hyrm := lt_of_le_of_lt hy (half_r₀_lt_rm (D := G) (p := p) (hp := hp))
    apply chartPullback_injective G p hp (mem_image_of_mem _ hyR)
    rw [shrinkAt_V, pullback_shrunkV hyrm, map_smul, G.model p hp y hyrm,
      shrinkScalar, ite_eq_left (show d.χ y ∈ stripHalfBall G p hp from mem_image_of_mem _ hy),
      d.χ.left_inv (d.hball hyR)]
    change ModelField.theta r y • ModelField.modelDesc d.k y =
      (ModelField.theta r y / ModelField.theta d.r₀ y) •
        (ModelField.theta d.r₀ y • ModelField.modelDesc d.k y)
    rw [smul_smul, div_mul_cancel₀ _ (ModelField.theta_pos d.hr₀ y).ne']
  · rw [shrinkAt_V, shrunkV_of_notMem_image hr hle hx, shrinkScalar, ite_eq_right hx, one_smul]


private theorem shrinkAt_scalar_other {q : W U} (hq : q ∈ crit) (hne : q ≠ p)
    {r s : ℝ} (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f)
    (hr : 0 < r) (hle : r ≤ (G.chart p hp).r₀) :
    shrinkScalar (shrinkAt (D := G) hf hr hle) q hq s = shrinkScalar G q hq s := by
  funext x
  simp only [shrinkScalar, stripHalfBall, shrinkAt_chart_χ, shrinkAt_chart_r₀_of_ne hf hr hle hq hne]
  rfl

/-- The scalar uses only the two old chart maps and their original radii. -/
theorem shrink₂_field_eq_scalar {q : W U} (hq : q ∈ crit) (hne : q ≠ p)
    {r s : ℝ} (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f)
    (hr : 0 < r) (hle : r ≤ (G.chart p hp).r₀)
    (hs : 0 < s) (hsle : s ≤ (G.chart q hq).r₀) (x : W U) :
    (shrink₂ (D := G) hf hp hq hne hr hle hs hsle).V x =
      (shrinkScalar G q hq s x * shrinkScalar G p hp r x) • G.V x := by
  unfold shrink₂
  rw [shrinkAt_field_eq_scalar, shrinkAt_scalar_other G p hp hq hne hf hr hle,
    shrinkAt_field_eq_scalar, smul_smul]

theorem shrink₂_scalar_bounds {q : W U} (hq : q ∈ crit)
    {r s : ℝ} (hr : 0 < r) (hle : r ≤ (G.chart p hp).r₀)
    (hs : 0 < s) (hsle : s ≤ (G.chart q hq).r₀) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x,
      m ≤ shrinkScalar G q hq s x * shrinkScalar G p hp r x ∧
      shrinkScalar G q hq s x * shrinkScalar G p hp r x ≤ M := by
  obtain ⟨mp, Mp, hmp, hbp⟩ := shrinkScalar_bounds G p hp hr hle
  obtain ⟨mq, Mq, hmq, hbq⟩ := shrinkScalar_bounds G q hq hs hsle
  refine ⟨mq * mp, Mq * Mp, mul_pos hmq hmp, fun x => ?_⟩
  have hp₀ := hmp.le.trans (hbp x).1
  have hq₀ := hmq.le.trans (hbq x).1
  exact ⟨mul_le_mul (hbq x).1 (hbp x).1 hmp.le hq₀,
    mul_le_mul (hbq x).2 (hbp x).2 hp₀ (hq₀.trans (hbq x).2)⟩

end Poincare4D.B2S
