import NativeLevelTransitionCone

/-!
# CL-NATIVE-LEVEL-TRANSITION: actual local holonomy and transverse cone input

Root dispatch `9120636a5`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:2016-2501`
(the Holonomy section: `sheet`, `flowedSheet`, `pSheetCoordinates`, `sheetProjection`, `perp`/`axial`,
`transverseSheetMap`, the derivative identity, injectivity, and the positive inner product). It works on the actual
native `D`/`F`/charts and my actual transverse field `Z` (`dabc46d6`). It does NOT use the reference
`IndexZeroCancellingPair` or `D.flow`.

**Raw inputs only:**
- `u₀` is a pure `q` level vector: `posPart = 0`, `‖u₀‖² = 2ν`;
- `y₀` is in `p`'s ball with `‖y₀‖² = 2γ`;
- their genuine fixed-time flow equality `F.flow (c₂−c₁) (χ_q u₀) = χ_p y₀`;
- the regular band.

**Proof.** Everything is proved:
- **Sheet algebra and the level `c₂`.** The sheet `v ↦ recombine (√(2ν+‖v‖²)/√(2ν) • u₀⁻, v)` has positive part
  `v`, negative part of norm² `2ν+‖v‖²`, and normal-form level `c₂`; at `v = 0` it is `u₀`.
- **Radius and smoothness.** Continuity at `0` gives a radius `r` keeping the sheet in `q`'s `rm` ball and `H v` in
  `p`'s. There `Y = χ_p⁻¹ ∘ F.flow (c₂−c₁) ∘ χ_q ∘ sheet` and `T = perp ∘ Y` are C∞.
- **Level and inverses.** Level transport across the regular band gives `g (H v) = c₁`, so `‖Y v‖² = 2γ` by the
  index-zero normal form. Actual flow addition gives `Q (Y v) = v` and `ζ (H v) = v`.
- **`Z` derivative identity.** `pChartZ (Y v) = −DY(v) v`, from `TransverseField.hasDerivAt_G` (`φ = χ_p⁻¹`) and the
  exact sheet invariance `G r (H v) = H (e^{−r} v)`.
- **Injectivity and the axial component.** `DY(0)` is injective because `Q ∘ Y = id`. The axial part of `DY(0)`
  vanishes because the `p`-sphere level is constant. `DT(0)` is injective.
- **Cone bound.** The positive inner product comes from the ported generic `exists_pos_inner_of_injective`.

The final check proves EXACTLY root's `NativeLevelTransitionTargets.nativeLevelTransitionTarget`.

Not done here: the choice of `δ`/`τ`, the full `hdB`/`hcone`, the compact cancellation field, the buffer-level
specialization (Codex buffer-entry), annuli and support (DS185), and the cancellation itself.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.LevelTransition
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## Axial / perpendicular linear algebra (the target's literal convention) -/

/-- The axial projection as a continuous linear map. -/
def axialL (e₁ : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ ((EuclideanSpace.equiv (Fin 5) ℝ).symm e₁)).comp
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap

theorem axialL_apply (e₁ y : Fin 5 → ℝ) : axialL e₁ y = transitionAxial e₁ y := by
  simp only [axialL, transitionAxial, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe]
  exact real_inner_comm _ _

/-- The perpendicular projection as a continuous linear map. -/
def perpL (e₁ : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (axialL e₁).smulRight e₁

theorem perpL_apply (e₁ y : Fin 5 → ℝ) : perpL e₁ y = transitionPerp e₁ y := by
  simp only [perpL, transitionPerp, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, axialL_apply]

theorem transitionPerp_eq (e₁ : Fin 5 → ℝ) : transitionPerp e₁ = ⇑(perpL e₁) := by
  funext y; rw [perpL_apply]

theorem transitionAxial_eq_sum (e₁ y : Fin 5 → ℝ) : transitionAxial e₁ y = ∑ i, y i * e₁ i := by
  unfold transitionAxial
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-! ## Sheet algebra -/

variable {D : GradientLikeStrip fiveModel g a b crit} {q : CappedCylinder (U:Set P)} (hq : q ∈ crit)

theorem posPart_sheet (ν : ℝ) (u₀ : Fin 5 → ℝ) (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    posPart (D.chart q hq).hk (transitionSheet (D:=D) hq ν u₀ v) = v :=
  ModelField.posPart_recombine _ _ _

theorem negPart_sheet (ν : ℝ) (u₀ : Fin 5 → ℝ) (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    negPart (D.chart q hq).hk (transitionSheet (D:=D) hq ν u₀ v) =
      (Real.sqrt (2*ν+‖v‖^2)/Real.sqrt (2*ν)) • negPart (D.chart q hq).hk u₀ :=
  ModelField.negPart_recombine _ _ _

theorem eq_of_parts {y z : Fin 5 → ℝ} (h1 : negPart (D.chart q hq).hk y = negPart (D.chart q hq).hk z)
    (h2 : posPart (D.chart q hq).hk y = posPart (D.chart q hq).hk z) : y = z := by
  rw [← recombine_decompose (D.chart q hq).hk y, ← recombine_decompose (D.chart q hq).hk z, h1, h2]

theorem normSq_negPart_u₀ {ν : ℝ} {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) : ‖negPart (D.chart q hq).hk u₀‖ ^ 2 = 2 * ν := by
  have h := morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk u₀
  rw [hu₀pos, norm_zero] at h
  nlinarith [h, hu₀sq]

theorem normSq_negPart_sheet {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    ‖negPart (D.chart q hq).hk (transitionSheet (D:=D) hq ν u₀ v)‖ ^ 2 = 2 * ν + ‖v‖ ^ 2 := by
  rw [negPart_sheet, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), normSq_negPart_u₀ hq hu₀pos hu₀sq]
  field_simp

theorem morseNorm_sheet_sq {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) ^ 2 = 2 * ν + 2 * ‖v‖ ^ 2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk, normSq_negPart_sheet hq hν hu₀pos hu₀sq,
    posPart_sheet]
  ring

theorem nf_sheet {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    morseNormalForm (D.chart q hq).hk (g q) (transitionSheet (D:=D) hq ν u₀ v) = g q - ν := by
  rw [morseNormalForm_split, normSq_negPart_sheet hq hν hu₀pos hu₀sq, posPart_sheet]
  ring

theorem sheet_zero {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) :
    transitionSheet (D:=D) hq ν u₀ 0 = u₀ := by
  apply eq_of_parts hq
  · rw [negPart_sheet, norm_zero]
    have hne : Real.sqrt (2 * ν) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    rw [show (2 * ν + (0:ℝ) ^ 2) = 2 * ν by ring, div_self hne, one_smul]
  · rw [posPart_sheet, hu₀pos]

theorem contDiff_sheet {ν : ℝ} (hν : 0 < ν) (u₀ : Fin 5 → ℝ) :
    ContDiff ℝ ∞ (transitionSheet (D:=D) hq ν u₀) := by
  have h1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) =>
      Real.sqrt (2*ν+‖v‖^2)/Real.sqrt (2*ν)) :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity).div_const _
  have h2 : (transitionSheet (D:=D) hq ν u₀) = fun v =>
      ModelField.recombineL (D.chart q hq).hk
        ((Real.sqrt (2*ν+‖v‖^2)/Real.sqrt (2*ν)) • negPart (D.chart q hq).hk u₀, v) := by
    funext v
    rw [ModelField.recombineL_apply]
    rfl
  rw [h2]
  exact (ModelField.recombineL (D.chart q hq).hk).contDiff.comp ((h1.smul contDiff_const).prodMk contDiff_id)

/-- The level lift of a sheet point is again a sheet point (reference `lev_sheet`). -/
theorem lev_sheet {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ} (r : ℝ)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    nativeTransverseLevelLift (D:=D) hq ν r (transitionSheet (D:=D) hq ν u₀ v) =
      transitionSheet (D:=D) hq ν u₀ (Real.exp (-r) • v) := by
  apply eq_of_parts hq
  · rw [TransverseField.negPart_lev, negPart_sheet, negPart_sheet, posPart_sheet, smul_smul]
    congr 1
    have hE : ‖Real.exp (-r) • v‖ ^ 2 = Real.exp (-2 * r) * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [hE, add_comm (2 * ν) (‖v‖ ^ 2), add_comm (2 * ν) (Real.exp (-2 * r) * ‖v‖ ^ 2)]
    have h1 : 0 < ‖v‖ ^ 2 + 2 * ν := by positivity
    have h2 : Real.sqrt (‖v‖ ^ 2 + 2 * ν) ≠ 0 := Real.sqrt_ne_zero'.2 h1
    field_simp
  · rw [TransverseField.posPart_lev, posPart_sheet, posPart_sheet]

/-! ## The actual flowed sheet, its level, and the inverse identities -/

variable (F : RelativeGradientFlow D) {p : CappedCylinder (U:Set P)} (hp : p ∈ crit)

theorem g_chart_sheet {ν : ℝ} (hν : 0 < ν) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    g ((D.chart q hq).χ (transitionSheet (D:=D) hq ν u₀ v)) = g q - ν := by
  rw [(D.chart q hq).hnorm _ (hvrm.le.trans (D.hrm q hq).2), nf_sheet hq hν hu₀pos hu₀sq]

theorem g_H (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ν lo hi c₁ c₂ : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi) (hc₁ab : c₁ ∈ Ioo a b)
    (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    g (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) = c₁ := by
  unfold flowedTransitionSheet
  have hfy : g ((D.chart q hq).χ (transitionSheet (D:=D) hq ν u₀ v)) = c₂ := by
    rw [g_chart_sheet hq hν hu₀pos hu₀sq hvrm, hc₂]
  have h := F.f_flow_eq_sub_of_levels hg (x := (D.chart q hq).χ (transitionSheet (D:=D) hq ν u₀ v))
    (T := c₂ - c₁)
    (by rw [hfy]; exact ⟨hc₂ab.1.le, hc₂ab.2.le⟩)
    (by rw [hfy, sub_sub_cancel]; exact ⟨hc₁ab.1.le, hc₁ab.2.le⟩)
    (by
      intro y hy r' hr' hmem
      rw [hfy, sub_sub_cancel] at hy
      have hyI : g y ∈ Ioo lo hi := (Set.ordConnected_Ioo.uIcc_subset
        ⟨by linarith [hord.1, hord.2.1], hord.2.2⟩ ⟨hord.1, by linarith [hord.2.1, hord.2.2]⟩) hy
      exact TransverseField.band_not_mem_closedSmallBall F hreg hyI r' hr'
        (D.smallBall_subset_closedSmallBall r' hr' hmem))
    _ right_mem_uIcc
  rw [h, hfy]; ring

theorem reverse_flow_H (c₁ c₂ ν : ℝ) (u₀ : Fin 5 → ℝ) (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    F.flow (c₁ - c₂) (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) =
      (D.chart q hq).χ (transitionSheet (D:=D) hq ν u₀ v) := by
  unfold flowedTransitionSheet
  rw [F.add, show c₂ - c₁ + (c₁ - c₂) = 0 by ring, F.flow_zero]

theorem π_H (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ν lo hi c₁ c₂ : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi) (hc₁ab : c₁ ∈ Ioo a b)
    (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    F.π c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) =
      (D.chart q hq).χ (transitionSheet (D:=D) hq ν u₀ v) := by
  unfold RelativeGradientFlow.π
  rw [g_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm]
  exact reverse_flow_H hq F c₁ c₂ ν u₀ v

theorem ζ_H (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ν lo hi c₁ c₂ : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi) (hc₁ab : c₁ ∈ Ioo a b)
    (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    nativeTransverseZeta F hq c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) = v := by
  unfold nativeTransverseZeta nativeTransverseCoordinates
  rw [π_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm,
    (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _ (hvrm.le.trans (D.hrm q hq).2)), posPart_sheet]

theorem H_mem_tube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ν lo hi c₁ c₂ : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi) (hc₁ab : c₁ ∈ Ioo a b)
    (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    flowedTransitionSheet F hq c₁ c₂ ν u₀ v ∈ nativeTransverseTube F hq lo hi c₂ := by
  refine ⟨?_, ?_⟩
  · change g (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) ∈ Ioo lo hi
    rw [g_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm]
    exact ⟨hord.1, by linarith [hord.2.1, hord.2.2]⟩
  · change F.π c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) ∈
      (D.chart q hq).χ '' {y | morseNorm 5 y < D.rm q hq}
    rw [π_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm]
    exact ⟨_, hvrm, rfl⟩

/-- The deformation moves the flowed sheet along the sheet: `G r (H v) = H (e^{−r} v)`. -/
theorem G_H (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ν lo hi c₁ c₂ : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi) (hc₁ab : c₁ ∈ Ioo a b)
    (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {u₀ : Fin 5 → ℝ}
    (hu₀pos : posPart (D.chart q hq).hk u₀ = 0) (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) (r : ℝ) :
    nativeLevelDeformation F hq c₂ ν r (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) =
      flowedTransitionSheet F hq c₁ c₂ ν u₀ (Real.exp (-r) • v) := by
  have hw : nativeTransverseCoordinates F hq c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) =
      transitionSheet (D:=D) hq ν u₀ v := by
    unfold nativeTransverseCoordinates
    rw [π_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm,
      (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _ (hvrm.le.trans (D.hrm q hq).2))]
  unfold nativeLevelDeformation
  rw [g_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm, hw, lev_sheet hq hν r v]
  rfl

theorem contMDiffAt_H {ν : ℝ} (hν : 0 < ν) (c₁ c₂ : ℝ) (u₀ : Fin 5 → ℝ)
    {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hvrm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) fiveModel ∞
      (flowedTransitionSheet F hq c₁ c₂ ν u₀) v :=
  (F.contMDiff_flow (c₂ - c₁)).contMDiffAt.comp v
    (((D.chart q hq).contMDiffAt_chart
      (mem_ball_of_morseNorm_lt (hvrm.trans (D.rm_lt_R' q hq)))).comp v
      (contDiff_sheet hq hν u₀).contMDiff.contMDiffAt)

/-! ## The main transition theorem -/

theorem hasDerivAt_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    HasDerivAt (fun r : ℝ => Real.exp (-r) • v) (-v) 0 := by
  have := ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).smul_const v
  refine this.congr_deriv ?_
  simp

theorem index_zero_level {hkp : (D.chart p hp).k = 0} {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y ≤ (D.chart p hp).R) :
    g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 := by
  have hneg0 : negPart (D.chart p hp).hk y = 0 := by
    ext i
    have := i.isLt
    omega
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y
  rw [hneg0, norm_zero] at hsq
  rw [(D.chart p hp).hnorm y hy, morseNormalForm_split, hneg0, norm_zero, hsq]
  ring

/-- **The actual native local level transition** (native port of reference `CancelField.lean:2016-2501`). -/
theorem native_level_transition (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hkp : (D.chart p hp).k = 0) {ν γ lo hi c₁ c₂ : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hc₁ : c₁ = g p + γ) (hc₂ : c₂ = g q - ν) (hord : lo < c₁ ∧ c₁ < c₂ ∧ c₂ < hi)
    (hc₁ab : c₁ ∈ Ioo a b) (hc₂ab : c₂ ∈ Ioo a b) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂)
    {u₀ y₀ : Fin 5 → ℝ} (hu₀ : morseNorm 5 u₀ < D.rm q hq) (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) (hy₀ : morseNorm 5 y₀ < D.rm p hp)
    (hy₀sq : morseNorm 5 y₀ ^ 2 = 2 * γ)
    (hflow : F.flow (c₂ - c₁) ((D.chart q hq).χ u₀) = (D.chart p hp).χ y₀) :
    pChartTransition F hp hq c₁ c₂ ν u₀ 0 = y₀ ∧ morseNorm 5 (transitionAxis y₀) = 1 ∧
    transverseTransition F hp hq c₁ c₂ ν u₀ y₀ 0 = 0 ∧
    ∃ r : ℝ, 0 < r ∧
      ContDiffOn ℝ ∞ (pChartTransition F hp hq c₁ c₂ ν u₀) (Metric.ball 0 r) ∧
      ContDiffOn ℝ ∞ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) (Metric.ball 0 r) ∧
      (∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
        morseNorm 5 (transitionSheet hq ν u₀ v) < D.rm q hq ∧
        flowedTransitionSheet F hq c₁ c₂ ν u₀ v ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} ∧
        morseNorm 5 (pChartTransition F hp hq c₁ c₂ ν u₀ v) ^ 2 = 2 * γ ∧
        reverseTransitionProjection F hp hq c₁ c₂ (pChartTransition F hp hq c₁ c₂ ν u₀ v) = v ∧
        nativeTransverseZeta F hq c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) = v ∧
        pChartZ F hp hq c₂ ν (pChartTransition F hp hq c₁ c₂ ν u₀ v) =
          -(fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v)) ∧
      Function.Injective (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0) ∧
      (∀ w : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)),
        transitionAxial (transitionAxis y₀) (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w) = 0) ∧
      Function.Injective (fderiv ℝ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) 0) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ r ∧
        ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), v ≠ 0 → ‖v‖ < δ₀ →
          0 < ⟪transverseTransition F hp hq c₁ c₂ ν u₀ y₀ v,
            fderiv ℝ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) v v⟫ := by
  -- notation-free abbreviations
  set e₁ : Fin 5 → ℝ := transitionAxis y₀ with he₁def
  have hy₀pos : 0 < morseNorm 5 y₀ := by
    rcases (ModelField.morseNorm_nonneg y₀).eq_or_lt with h | h
    · exfalso; rw [← h] at hy₀sq; nlinarith
    · exact h
  have hy₀R : morseNorm 5 y₀ ≤ (D.chart p hp).R := hy₀.le.trans (D.hrm p hp).2
  -- (1) Y 0 = y₀
  have hH0 : flowedTransitionSheet F hq c₁ c₂ ν u₀ 0 = (D.chart p hp).χ y₀ := by
    unfold flowedTransitionSheet
    rw [sheet_zero hq hν hu₀pos]
    exact hflow
  have hY0 : pChartTransition F hp hq c₁ c₂ ν u₀ 0 = y₀ := by
    unfold pChartTransition
    rw [hH0, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y₀ hy₀R)]
  -- (2) the unit axis and T 0 = 0
  have he₁ : morseNorm 5 e₁ = 1 := by
    rw [he₁def, transitionAxis, IndexZeroFlowRay.morseNorm_smul', abs_of_pos (inv_pos.2 hy₀pos),
      inv_mul_cancel₀ hy₀pos.ne']
  have haxy₀ : transitionAxial e₁ y₀ = morseNorm 5 y₀ := by
    rw [transitionAxial_eq_sum, he₁def, transitionAxis]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, y₀ i * ((morseNorm 5 y₀)⁻¹ * y₀ i) = (morseNorm 5 y₀)⁻¹ * ∑ i, y₀ i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← LevelTransitionCone.morseNorm_sq_eq_sum]
    field_simp
  have hperp0 : transitionPerp e₁ y₀ = 0 := by
    unfold transitionPerp
    rw [haxy₀, he₁def, transitionAxis, smul_smul, mul_inv_cancel₀ hy₀pos.ne', one_smul, sub_self]
  have hT0 : transverseTransition F hp hq c₁ c₂ ν u₀ y₀ 0 = 0 := by
    unfold transverseTransition
    rw [hY0, ← he₁def, hperp0, map_zero]
  -- (3) the radius
  have hsheetc : Continuous (transitionSheet (D:=D) hq ν u₀) := (contDiff_sheet hq hν u₀).continuous
  have hN₁ : {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) |
      morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq} ∈ 𝓝 0 :=
    (hsheetc.isOpen_preimage _ (isOpen_morseNorm_lt _)).mem_nhds (by
      change morseNorm 5 (transitionSheet (D:=D) hq ν u₀ 0) < D.rm q hq
      rw [sheet_zero hq hν hu₀pos]; exact hu₀)
  have hH0rm : morseNorm 5 (transitionSheet (D:=D) hq ν u₀ 0) < D.rm q hq := by
    rw [sheet_zero hq hν hu₀pos]; exact hu₀
  have hN₂ : {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) |
      flowedTransitionSheet F hq c₁ c₂ ν u₀ v ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}} ∈ 𝓝 0 :=
    (contMDiffAt_H hq F hν c₁ c₂ u₀ hH0rm).continuousAt.preimage_mem_nhds
      ((D.isOpen_modelBall p hp).mem_nhds (by rw [hH0]; exact ⟨y₀, hy₀, rfl⟩))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN₁ hN₂)
  have hgood : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      morseNorm 5 (transitionSheet (D:=D) hq ν u₀ v) < D.rm q hq ∧
      flowedTransitionSheet F hq c₁ c₂ ν u₀ v ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} :=
    fun v hv => hball (show v ∈ Metric.ball 0 r by simpa using hv)
  -- smoothness of Y and T at every point of the ball
  have hYat : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      ContDiffAt ℝ ∞ (pChartTransition F hp hq c₁ c₂ ν u₀) v := fun v hv =>
    (((D.chart p hp).contMDiffAt_symm (D.modelBall_subset_image_ball p hp (hgood v hv).2)).comp v
      (contMDiffAt_H hq F hν c₁ c₂ u₀ (hgood v hv).1)).contDiffAt
  have hYd : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      DifferentiableAt ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v := fun v hv =>
    (hYat v hv).differentiableAt (by simp)
  have hTeq : transverseTransition F hp hq c₁ c₂ ν u₀ y₀ =
      (EuclideanSpace.equiv (Fin 5) ℝ).symm ∘ (perpL e₁) ∘ pChartTransition F hp hq c₁ c₂ ν u₀ := by
    funext v
    unfold transverseTransition
    rw [← he₁def, transitionPerp_eq]
    rfl
  have hTat : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      ContDiffAt ℝ ∞ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) v := fun v hv => by
    rw [hTeq]
    exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.contDiffAt.comp v
      ((perpL e₁).contDiff.contDiffAt.comp v (hYat v hv))
  have hTder : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      ∀ w, fderiv ℝ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) v w =
        (EuclideanSpace.equiv (Fin 5) ℝ).symm (perpL e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v w)) := by
    intro v hv w
    have hd : HasFDerivAt (transverseTransition F hp hq c₁ c₂ ν u₀ y₀)
        ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
          ((perpL e₁).comp (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v))) v := by
      rw [hTeq]
      exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp v
        ((perpL e₁).hasFDerivAt.comp v (hYd v hv).hasFDerivAt)
    rw [hd.fderiv]
    rfl
  -- pointwise identities on the ball
  have hpoint : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖ < r →
      morseNorm 5 (transitionSheet hq ν u₀ v) < D.rm q hq ∧
      flowedTransitionSheet F hq c₁ c₂ ν u₀ v ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} ∧
      morseNorm 5 (pChartTransition F hp hq c₁ c₂ ν u₀ v) ^ 2 = 2 * γ ∧
      reverseTransitionProjection F hp hq c₁ c₂ (pChartTransition F hp hq c₁ c₂ ν u₀ v) = v ∧
      nativeTransverseZeta F hq c₂ (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) = v ∧
      pChartZ F hp hq c₂ ν (pChartTransition F hp hq c₁ c₂ ν u₀ v) =
        -(fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v v) := by
    intro v hv
    obtain ⟨hvrm, hHp⟩ := hgood v hv
    have hχY : (D.chart p hp).χ (pChartTransition F hp hq c₁ c₂ ν u₀ v) =
        flowedTransitionSheet F hq c₁ c₂ ν u₀ v :=
      (D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)
    have hYrm : morseNorm 5 (pChartTransition F hp hq c₁ c₂ ν u₀ v) < D.rm p hp := by
      obtain ⟨y, hy, hyx⟩ := hHp
      have : pChartTransition F hp hq c₁ c₂ ν u₀ v = y := by
        unfold pChartTransition
        rw [← hyx, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y ((le_of_lt hy).trans (D.hrm p hp).2))]
      rw [this]; exact hy
    have hlev : morseNorm 5 (pChartTransition F hp hq c₁ c₂ ν u₀ v) ^ 2 = 2 * γ := by
      have h1 := index_zero_level (hkp := hkp) hp (hYrm.le.trans (D.hrm p hp).2)
      rw [hχY, g_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm] at h1
      linarith [hc₁]
    have hQ : reverseTransitionProjection F hp hq c₁ c₂ (pChartTransition F hp hq c₁ c₂ ν u₀ v) = v := by
      unfold reverseTransitionProjection
      rw [hχY, reverse_flow_H hq F c₁ c₂ ν u₀ v,
        (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _ (hvrm.le.trans (D.hrm q hq).2)), posPart_sheet]
    have hζ := ζ_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm
    -- the genuine Z derivative identity
    have hx := H_mem_tube hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm
    have hφ : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) (D.chart p hp).χ.symm
        (flowedTransitionSheet F hq c₁ c₂ ν u₀ v) :=
      ((D.chart p hp).contMDiffAt_symm (D.modelBall_subset_image_ball p hp hHp)).mdifferentiableAt
        (by simp)
    have h1 := TransverseField.hasDerivAt_G F hq hg hν hx hφ
    have hZv : pChartZ F hp hq c₂ ν (pChartTransition F hp hq c₁ c₂ ν u₀ v) =
        (NormedSpace.fromTangentSpace ((D.chart p hp).χ.symm (flowedTransitionSheet F hq c₁ c₂ ν u₀ v)))
          (mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (D.chart p hp).χ.symm (flowedTransitionSheet F hq c₁ c₂ ν u₀ v)
            (nativeTransverseField F hq c₂ ν (flowedTransitionSheet F hq c₁ c₂ ν u₀ v))) := by
      unfold pChartZ
      rw [hχY]
      rfl
    rw [← hZv] at h1
    have h2 : (fun r => pChartTransition F hp hq c₁ c₂ ν u₀ (Real.exp (-r) • v)) =
        fun r => (D.chart p hp).χ.symm (nativeLevelDeformation F hq c₂ ν r
          (flowedTransitionSheet F hq c₁ c₂ ν u₀ v)) := by
      funext r
      rw [G_H hq F hg hν hc₂ hord hc₁ab hc₂ab hreg hu₀pos hu₀sq hvrm r]
      rfl
    have h3 : HasDerivAt (fun r => pChartTransition F hp hq c₁ c₂ ν u₀ (Real.exp (-r) • v))
        (pChartZ F hp hq c₂ ν (pChartTransition F hp hq c₁ c₂ ν u₀ v)) 0 := by
      rw [h2]; exact h1
    have hf' : HasFDerivAt (pChartTransition F hp hq c₁ c₂ ν u₀)
        (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v) (Real.exp (-0) • v) := by
      rw [neg_zero, Real.exp_zero, one_smul]; exact (hYd v hv).hasFDerivAt
    have h4 : HasDerivAt (pChartTransition F hp hq c₁ c₂ ν u₀ ∘ fun r => Real.exp (-r) • v)
        (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) v (-v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf' (hasDerivAt_exp_smul v)
    refine ⟨hvrm, hHp, hlev, hQ, hζ, ?_⟩
    rw [h3.unique h4, map_neg]
  -- (4) injectivity of DY(0), via Q ∘ Y = id
  have hr0 : ‖(0 : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))‖ < r := by simpa using hr
  have hY0d := hYd 0 hr0
  have hQd : DifferentiableAt ℝ (reverseTransitionProjection F hp hq c₁ c₂)
      (pChartTransition F hp hq c₁ c₂ ν u₀ 0) := by
    rw [hY0]
    have hy₀ball : y₀ ∈ Metric.ball (0 : Fin 5 → ℝ) (D.chart p hp).R' :=
      mem_ball_of_morseNorm_lt (hy₀.trans (D.rm_lt_R' p hp))
    have h1 : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (D.chart p hp).χ y₀ :=
      (D.chart p hp).contMDiffAt_chart hy₀ball
    have h2 : ContMDiffAt fiveModel fiveModel ∞ (F.flow (c₁ - c₂)) ((D.chart p hp).χ y₀) :=
      (F.contMDiff_flow _).contMDiffAt
    have hback : F.flow (c₁ - c₂) ((D.chart p hp).χ y₀) = (D.chart q hq).χ u₀ := by
      rw [← hflow, F.add, show c₂ - c₁ + (c₁ - c₂) = 0 by ring, F.flow_zero]
    have h3 : ContMDiffAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞ (D.chart q hq).χ.symm
        (F.flow (c₁ - c₂) ((D.chart p hp).χ y₀)) := by
      apply (D.chart q hq).contMDiffAt_symm
      rw [hback]
      exact mem_image_of_mem _ (mem_ball_of_morseNorm_lt (hu₀.trans (D.rm_lt_R' q hq)))
    have h4 : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ∞
        (posPart (D.chart q hq).hk) ((D.chart q hq).χ.symm (F.flow (c₁ - c₂) ((D.chart p hp).χ y₀))) :=
      (ModelField.posPartL (D.chart q hq).hk).contDiff.contMDiff.contMDiffAt
    have h5 : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ∞
        (posPart (D.chart q hq).hk ∘ ((D.chart q hq).χ.symm ∘ (F.flow (c₁ - c₂) ∘ (D.chart p hp).χ))) y₀ :=
      h4.comp y₀ (h3.comp y₀ (h2.comp y₀ h1))
    exact h5.contDiffAt.differentiableAt (by simp)
  have hDYinj : Function.Injective (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0) := by
    have hcomp : HasFDerivAt (reverseTransitionProjection F hp hq c₁ c₂ ∘ pChartTransition F hp hq c₁ c₂ ν u₀)
        ((fderiv ℝ (reverseTransitionProjection F hp hq c₁ c₂) (pChartTransition F hp hq c₁ c₂ ν u₀ 0)).comp
          (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0)) 0 :=
      hQd.hasFDerivAt.comp 0 hY0d.hasFDerivAt
    have hid : HasFDerivAt (reverseTransitionProjection F hp hq c₁ c₂ ∘ pChartTransition F hp hq c₁ c₂ ν u₀)
        (ContinuousLinearMap.id ℝ _) 0 := by
      refine (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) hr] with v hv
      exact (hpoint v (by simpa using hv)).2.2.2.1
    have heq := hcomp.unique hid
    intro x y hxy
    have hx := DFunLike.congr_fun heq x
    have hy := DFunLike.congr_fun heq y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  -- (5) the axial component of DY(0) vanishes (constant p-sphere level)
  have haxial : ∀ w : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)),
      transitionAxial e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w) = 0 := by
    intro w
    have hcurve : HasDerivAt (fun t : ℝ => pChartTransition F hp hq c₁ c₂ ν u₀ (t • w))
        (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w) 0 := by
      have hf' : HasFDerivAt (pChartTransition F hp hq c₁ c₂ ν u₀)
          (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0) ((0 : ℝ) • w) := by
        rw [zero_smul]; exact hY0d.hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        have := (hasDerivAt_id (0 : ℝ)).smul_const w
        simpa using this
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf' hl
    have h1 := LevelTransitionCone.hasDerivAt_morseNorm_sq_half hcurve
    rw [zero_smul] at h1
    have h2 : HasDerivAt (fun t : ℝ => morseNorm 5 (pChartTransition F hp hq c₁ c₂ ν u₀ (t • w)) ^ 2 / 2) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) γ).congr_of_eventuallyEq ?_
      have hc : Continuous (fun t : ℝ => t • w) := by fun_prop
      have hmem : {t : ℝ | ‖t • w‖ < r} ∈ 𝓝 (0 : ℝ) :=
        (hc.norm.continuousAt).preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using hr))
      filter_upwards [hmem] with t ht
      rw [(hpoint (t • w) ht).2.2.1]; ring
    have h := h1.unique h2
    rw [hY0] at h
    rw [transitionAxial_eq_sum, he₁def, transitionAxis]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w i * ((morseNorm 5 y₀)⁻¹ * y₀ i) =
        (morseNorm 5 y₀)⁻¹ * ∑ i, y₀ i * fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, h, mul_zero]
  -- (6) injectivity of DT(0)
  have hDTinj : Function.Injective (fderiv ℝ (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) 0) := by
    intro x y hxy
    rw [hTder 0 hr0 x, hTder 0 hr0 y] at hxy
    have h1 := (EuclideanSpace.equiv (Fin 5) ℝ).symm.injective hxy
    have hperp : ∀ w, perpL e₁ (fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w) =
        fderiv ℝ (pChartTransition F hp hq c₁ c₂ ν u₀) 0 w := fun w => by
      rw [perpL_apply, transitionPerp, haxial w, zero_smul, sub_zero]
    rw [hperp, hperp] at h1
    exact hDYinj h1
  -- (7) the positive inner product (ported generic lemma)
  have hT1 : ContDiffOn ℝ 1 (transverseTransition F hp hq c₁ c₂ ν u₀ y₀) (Metric.ball 0 r) := fun v hv =>
    ((hTat v (by simpa using hv)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  obtain ⟨δ₀, hδ₀, hposI⟩ := LevelTransitionCone.exists_pos_inner_of_injective hr hT1 hT0 hDTinj
  refine ⟨hY0, he₁, hT0, r, hr, fun v hv => (hYat v (by simpa using hv)).contDiffWithinAt,
    fun v hv => (hTat v (by simpa using hv)).contDiffWithinAt, hpoint, hDYinj, haxial, hDTinj,
    min δ₀ r, lt_min hδ₀ hr, min_le_right _ _, fun v hv hvδ => hposI v hv (hvδ.trans_le (min_le_left _ _))⟩

/-! ## The exact target -/

/-- The actual level transition proves EXACTLY root's `NativeLevelTransitionTargets.nativeLevelTransitionTarget`. -/
theorem nativeLevelTransitionTarget_holds :
    NativeLevelTransitionTargets.nativeLevelTransitionTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) := by
  unfold NativeLevelTransitionTargets.nativeLevelTransitionTarget
  intro p q D F hg hp hq hkp _hkq ν γ lo hi hν hγ c₁ c₂ hord hc₁ab hc₂ab hreg u₀ y₀ hu₀ hu₀pos hu₀sq hy₀
    hy₀sq hflow _E _Y _H _Q _e₁ _T
  exact native_level_transition hq F hp hg hkp hν hγ rfl rfl hord hc₁ab hc₂ab hreg hu₀ hu₀pos hu₀sq
    hy₀ hy₀sq hflow

end Poincare4D.NativeRelativeCriticalSwap.LevelTransition
