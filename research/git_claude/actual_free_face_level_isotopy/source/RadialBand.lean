import RadialBandTarget
import TubeCorrection

/-!
# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY: L4 proof (same-chart radial band flow)

Proves `radialBandTarget` (frozen at `9fe2c4756`, `TARGET_FREEZE.sha256` `cb76591b…`).

1. **Model.**
   - `radialField y = recombine 0 (-(‖pos y‖²)⁻¹ • pos y)` has `d(morseNormalForm)(radialField) = -1` wherever
     `pos ≠ 0` (`radialField_rate`), and is `C^∞` there.
   - The radial curve `recombine n (√(A - 2τ) • y)` solves `m' = radialField m` (`hasDerivAt_radialCurve`).
2. **SAME chart.** The field is pushed through the ACTUAL `χ` of `D₂` by its own derivative, `chartRadialField`, on the
   open radial domain (smooth ball, `morseNorm < R`, `pos ≠ 0`).
   - Smoothness of the tangent-bundle section comes from the tangent map of `χ` (`chartRadialField_smoothOn`).
   - The exact rate `dg = -1` follows from the chain rule and the original normal form (`chartRadialField_rate`).
   - The radial curve through `χ` is its integral curve (`hasMFDerivAt_chartRadialCurve`).
3. **Patching** (`exists_radial_slab_field`).
   - A compact smooth cutoff (Codex's `exists_compact_cutoff`, reproduced) is one on the compact corridor and
     supported in the chart radial domain.
   - It splices the chart field with the ACTUAL original regular slab field `exists_actual_native_regular_slab_field`.
   - All slab laws hold: smooth section, compact support, rate `-1` on the band, global bounds `[-1, 0]`, and
     tangency to the physical ends. End points are boundary points (`CappedCylinder.boundary_eq_ends`), while the
     whole chart target is interior (`F.interior.interior`).
4. **Band** (`radialBandTarget_holds`).
   - The SAME generic completion builds the flow and the band transport: `exists_capped_complete_solution_family`,
     `exists_smooth_native_complete_family`, `native_integralCurve_slab_rate`, `transportFamilyOfFlow`.
   - Mathlib integral-curve uniqueness through interior points (`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`) identifies
     the actual flow with the explicit radial curve on the corridor.

No flow, field, radial law, matching or isotopy is an input.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.ActualFreeFaceLevelIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

section Model
variable {n k : ℕ} (hk : k ≤ n)

/-- The negative-coordinate projection as a continuous linear map. -/
def negL : MorseModel n →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i : Fin k => ContinuousLinearMap.proj (negIdx hk i))

/-- The positive-coordinate projection as a continuous linear map. -/
def posL : MorseModel n →L[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
  (EuclideanSpace.equiv (Fin (n - k)) ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun j : Fin (n - k) => ContinuousLinearMap.proj (posIdx hk j))

theorem negL_apply (y : MorseModel n) : negL hk y = negPart hk y := rfl
theorem posL_apply (y : MorseModel n) : posL hk y = posPart hk y := rfl

/-- The derivative of the Morse normal form. -/
theorem hasFDerivAt_normalForm (c : ℝ) (y : MorseModel n) :
    HasFDerivAt (morseNormalForm hk c)
      ((innerSL ℝ (posPart hk y)).comp (posL hk) - (innerSL ℝ (negPart hk y)).comp (negL hk)) y := by
  have h : morseNormalForm hk c = fun y =>
      c + (1 / 2) * (‖posL hk y‖ ^ 2 - ‖negL hk y‖ ^ 2) := by
    funext y; exact morseNormalForm_split hk c y
  rw [h]
  have h1 := (posL hk).hasFDerivAt (x := y) |>.norm_sq
  have h2 := (negL hk).hasFDerivAt (x := y) |>.norm_sq
  have := ((h1.sub h2).const_mul (1 / 2)).const_add c
  convert this using 1
  ext w
  simp [two_smul, posL_apply, negL_apply]
  ring

/-- The positive-radial unit-rate model field `(0, -v/‖v‖²)`. -/
def radialField (y : MorseModel n) : MorseModel n :=
  recombine hk 0 (-(‖posPart hk y‖^2)⁻¹ • posPart hk y)

theorem radialField_rate (c : ℝ) (y : MorseModel n) (hy : posPart hk y ≠ 0) :
    fderiv ℝ (morseNormalForm hk c) y (radialField hk y) = -1 := by
  rw [(hasFDerivAt_normalForm hk c y).fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    posL_apply, negL_apply, radialField, posPart_recombine, negPart_recombine, inner_zero_right, sub_zero,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have : ‖posPart hk y‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  field_simp

theorem contDiff_recombine_zero :
    ContDiff ℝ ∞ (fun b : EuclideanSpace ℝ (Fin (n - k)) => recombine hk (0 : EuclideanSpace ℝ (Fin k)) b) := by
  rw [contDiff_pi]
  intro i
  by_cases h : i.val < k
  · simp only [recombine, h, dite_true]
    exact contDiff_const
  · simp only [recombine, h, dite_false]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val - k, by have := i.isLt; omega⟩ : Fin (n - k))).contDiff

theorem contDiffOn_radialField :
    ContDiffOn ℝ ∞ (radialField hk) {y | posPart hk y ≠ 0} := by
  have hp : ContDiff ℝ ∞ (fun y : MorseModel n => posPart hk y) := (posL hk).contDiff
  have hn : ContDiffOn ℝ ∞ (fun y : MorseModel n => (‖posPart hk y‖^2)⁻¹) {y | posPart hk y ≠ 0} := by
    apply ContDiffOn.inv ((contDiff_norm_sq ℝ).comp hp).contDiffOn
    intro y hy; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  exact (contDiff_recombine_zero hk).comp_contDiffOn (hn.neg.smul hp.contDiffOn)

/-- The radial model curve: negative coordinate `n₀`, positive direction `y`, positive radius `√(A − 2τ)`. -/
def radialCurve (n₀ : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (n - k))) (A τ : ℝ) : MorseModel n :=
  recombine hk n₀ (Real.sqrt (A - 2*τ) • y)

theorem hasDerivAt_radialCurve (n₀ : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (n - k)))
    (hy : ‖y‖ = 1) (A τ : ℝ) (hA : 0 < A - 2*τ) :
    HasDerivAt (radialCurve hk n₀ y A) (radialField hk (radialCurve hk n₀ y A τ)) τ := by
  have hs : HasDerivAt (fun τ => Real.sqrt (A - 2*τ)) (-(Real.sqrt (A - 2*τ))⁻¹) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => A - 2*τ) (-2) τ := by
      simpa using (hasDerivAt_id τ).const_mul 2 |>.const_sub A
    have h2 : HasDerivAt (fun τ => Real.sqrt (A - 2*τ)) (1 / (2 * Real.sqrt (A - 2*τ)) * -2) τ :=
      (Real.hasDerivAt_sqrt hA.ne').comp τ h1
    convert h2 using 1
    have : Real.sqrt (A - 2*τ) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    field_simp
  rw [hasDerivAt_pi]
  intro i
  by_cases h : i.val < k
  · simp only [radialCurve, radialField, recombine, h, dite_true]
    exact hasDerivAt_const τ _
  · simp only [radialCurve, radialField, recombine, h, dite_false, posPart_recombine]
    have hnorm : ‖Real.sqrt (A - 2*τ) • y‖^2 = A - 2*τ := by
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hA.le]
    rw [hnorm]
    have hsq : Real.sqrt (A - 2*τ) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    have hval : (-(A - 2*τ)⁻¹ • Real.sqrt (A - 2*τ) • y) =
        (-(Real.sqrt (A - 2*τ))⁻¹) • y := by
      rw [smul_smul]; congr 1
      have hs2 : Real.sqrt (A - 2*τ) * Real.sqrt (A - 2*τ) = A - 2*τ := Real.mul_self_sqrt hA.le
      calc -(A - 2*τ)⁻¹ * Real.sqrt (A - 2*τ)
          = -((Real.sqrt (A - 2*τ) * Real.sqrt (A - 2*τ))⁻¹ * Real.sqrt (A - 2*τ)) := by rw [hs2]; ring
        _ = -(Real.sqrt (A - 2*τ))⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsq, mul_one]
    rw [hval]
    simpa [PiLp.smul_apply] using hs.smul_const (y ⟨i.val - k, by have := i.isLt; omega⟩)
end Model

section Chart
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ}
variable (D : MorseChart 5 2 two_le_five c fiveModel g)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chart_native_smooth :
    ContMDiffOn 𝓘(ℝ, MorseModel 5) nativeModel ∞ D.χ (Metric.ball 0 D.smoothRadius) :=
  (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_right (I := nativeModel)).mp D.contMDiffOn

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chart_native_symm_smooth :
    ContMDiffOn nativeModel 𝓘(ℝ, MorseModel 5) ∞ D.χ.symm (D.χ '' Metric.ball 0 D.smoothRadius) :=
  (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I := nativeModel)).mp D.symm_contMDiffOn

/-- The SAME-chart pushforward of the radial model field `(0, -v/‖v‖²)`. -/
def chartRadialField (z : CappedCylinder (U:Set P)) : TangentSpace nativeModel z :=
  mfderivWithin 𝓘(ℝ, MorseModel 5) nativeModel D.χ (Metric.ball 0 D.smoothRadius) (D.χ.symm z)
    (radialField two_le_five (D.χ.symm z))

/-- The open model domain of the radial field: the smooth ball, away from the positive pole. -/
def radialDomain : Set (MorseModel 5) :=
  (Metric.ball 0 D.smoothRadius ∩ {y | morseNorm 5 y < D.R}) ∩ {y | posPart two_le_five y ≠ 0}

theorem chartRadialField_smoothOn :
    ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun z => (⟨z, chartRadialField D z⟩ : TangentBundle nativeModel (CappedCylinder (U:Set P))))
      (D.χ '' radialDomain D) := by
  have hsrc : ∀ y ∈ Metric.ball (0 : MorseModel 5) D.smoothRadius ∩ {y | morseNorm 5 y < D.R},
      y ∈ D.χ.source := fun y hy => D.closedBall_subset_source y (le_of_lt hy.2)
  have hT := (chart_native_smooth D).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (Metric.isOpen_ball.uniqueMDiffOn)
  have h1 : ContMDiffOn nativeModel 𝓘(ℝ, MorseModel 5) ∞ D.χ.symm (D.χ '' radialDomain D) :=
    (chart_native_symm_smooth D).mono (image_mono (inter_subset_left.trans inter_subset_left))
  have hmaps : MapsTo D.χ.symm (D.χ '' radialDomain D) (radialDomain D) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [D.χ.left_inv (hsrc y hy.1)]; exact hy
  have h2 : ContMDiffOn nativeModel 𝓘(ℝ, MorseModel 5) ∞ (fun z => radialField two_le_five (D.χ.symm z))
      (D.χ '' radialDomain D) :=
    ((contDiffOn_radialField two_le_five).mono inter_subset_right).contMDiffOn.comp h1 hmaps
  have h12 := h1.prodMk_space h2
  rw [modelWithCornersSelf_prod] at h12
  have hS : ContMDiffOn nativeModel 𝓘(ℝ, MorseModel 5).tangent ∞
      (fun z => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, MorseModel 5)).symm
        (D.χ.symm z, radialField two_le_five (D.χ.symm z))) (D.χ '' radialDomain D) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h12
  have hcomp := hT.comp hS (fun z hz => (hmaps hz).1.1)
  refine hcomp.congr ?_
  rintro _ ⟨y, hy, rfl⟩
  have hys : D.χ.symm (D.χ y) = y := D.χ.left_inv (hsrc y hy.1)
  show (⟨D.χ y, chartRadialField D (D.χ y)⟩ : TangentBundle nativeModel _) =
    tangentMapWithin 𝓘(ℝ, MorseModel 5) nativeModel D.χ (Metric.ball 0 D.smoothRadius)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, MorseModel 5)).symm
        (D.χ.symm (D.χ y), radialField two_le_five (D.χ.symm (D.χ y))))
  unfold chartRadialField
  rw [hys]
  rfl
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chart_mdifferentiableAt {y : MorseModel 5} (hy : y ∈ Metric.ball 0 D.smoothRadius) :
    MDifferentiableAt 𝓘(ℝ, MorseModel 5) nativeModel D.χ y :=
  (((chart_native_smooth D) y hy).contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem chartRadialField_apply {y : MorseModel 5} (hy : y ∈ radialDomain D) :
    chartRadialField D (D.χ y) =
      mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ y (radialField two_le_five y) := by
  have hys : D.χ.symm (D.χ y) = y := D.χ.left_inv (D.closedBall_subset_source y (le_of_lt hy.1.2))
  unfold chartRadialField
  rw [hys, mfderivWithin_of_isOpen Metric.isOpen_ball hy.1.1]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The SAME-chart radial field has exact `g`-rate `-1`. -/
theorem chartRadialField_rate (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {y : MorseModel 5}
    (hy : y ∈ radialDomain D) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) g (D.χ y) (chartRadialField D (D.χ y)) = -1 := by
  rw [chartRadialField_apply D hy]
  have hgd : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) g (D.χ y) := (hg (D.χ y)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hgd (chart_mdifferentiableAt D hy.1.1)
  have h1 : mfderiv nativeModel 𝓘(ℝ,ℝ) g (D.χ y)
      (mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ y (radialField two_le_five y)) =
      mfderiv 𝓘(ℝ, MorseModel 5) 𝓘(ℝ,ℝ) (g ∘ D.χ) y (radialField two_le_five y) := by
    rw [hcomp]; rfl
  rw [h1, mfderiv_eq_fderiv]
  have heq : (g ∘ D.χ) =ᶠ[𝓝 y] morseNormalForm two_le_five c := by
    have hopen : IsOpen {y : MorseModel 5 | morseNorm 5 y < D.R} :=
      isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const
    filter_upwards [hopen.mem_nhds hy.1.2] with y' hy'
    exact D.normalForm_on y' (le_of_lt hy')
  show fderiv ℝ (g ∘ D.χ) y (radialField two_le_five y) = -1
  rw [heq.fderiv_eq]
  exact radialField_rate two_le_five c y hy.2

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The explicit radial curve through the SAME chart is an integral curve of the chart radial field. -/
theorem hasMFDerivAt_chartRadialCurve (n₀ : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5-2)))
    (hy : ‖y‖ = 1) (A τ : ℝ) (hA : 0 < A - 2*τ) (hmem : radialCurve two_le_five n₀ y A τ ∈ radialDomain D) :
    HasMFDerivAt 𝓘(ℝ,ℝ) nativeModel (fun τ => D.χ (radialCurve two_le_five n₀ y A τ)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chartRadialField D (D.χ (radialCurve two_le_five n₀ y A τ)))) := by
  have hm : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ, MorseModel 5) (radialCurve two_le_five n₀ y A) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (radialField two_le_five (radialCurve two_le_five n₀ y A τ))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_radialCurve two_le_five n₀ y hy A τ hA).hasFDerivAt
  have hχ := (chart_mdifferentiableAt D hmem.1.1).hasMFDerivAt
  have h := HasMFDerivAt.comp τ hχ hm
  rw [chartRadialField_apply D hmem]
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ
      (radialCurve two_le_five n₀ y A τ) (radialField two_le_five (radialCurve two_le_five n₀ y A τ))) =
      (mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ (radialCurve two_le_five n₀ y A τ)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (radialField two_le_five (radialCurve two_le_five n₀ y A τ))) := by
    apply ContinuousLinearMap.ext_ring
    show (1:ℝ) • (mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ (radialCurve two_le_five n₀ y A τ)
        (radialField two_le_five (radialCurve two_le_five n₀ y A τ))) =
      mfderiv 𝓘(ℝ, MorseModel 5) nativeModel D.χ (radialCurve two_le_five n₀ y A τ)
        ((1:ℝ) • radialField two_le_five (radialCurve two_le_five n₀ y A τ))
    rw [one_smul, one_smul]
  rw [heq]; exact h
end Chart

section Cutoff
/-- Compact smooth cutoff, equal to one on a compact set and supported in a given open set. This is Codex's
`NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff` (`native_local_rate_normalization`), reproduced
with the same statement and proof because that module is not on this scope's path. -/
theorem exists_compact_cutoff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M]
    (K N : Set M) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) :
    ∃ phi : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ phi ∧ (∀ x, phi x ∈ Icc 0 1) ∧
      (∀ x ∈ K, phi x = 1) ∧ IsCompact (tsupport phi) ∧ tsupport phi ⊆ N := by
  have localBump : ∀ x : K, ∃ f : SmoothBumpFunction I (x:M), tsupport f ⊆ N := by
    intro x
    obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I) (x:M)).mem_iff.mp
      (hN.mem_nhds (hKN x.2))
    exact ⟨f, hf⟩
  choose f hf using localBump
  let O : K → Set M := fun z => interior {x | f z x = 1}
  have hcover : K ⊆ ⋃ z : K, O z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (f ⟨x, hx⟩).eventuallyEq_one
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun _ => isOpen_interior) hcover
  let phi : M → ℝ := fun x => 1 - ∏ z ∈ s, (1 - f z x)
  let C : Set M := ⋃ z ∈ s, tsupport (f z)
  have hC : IsCompact C := s.finite_toSet.isCompact_biUnion fun z _ => (f z).hasCompactSupport
  have hprodAll : ∀ t : Finset K, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ∏ z ∈ t, (1 - f z x)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (1:ℝ)))
    | @insert z t hz ih =>
      have hh := ((contMDiff_const (c:=(1:ℝ))).sub (f z).contMDiff).mul ih
      convert hh using 1
      funext x
      exact Finset.prod_insert hz
  have hprod := hprodAll s
  have hsupp : support phi ⊆ C := by
    intro x hx
    by_contra hn
    have hz : ∀ z ∈ s, f z x = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact hn (mem_iUnion₂.mpr ⟨z, hz, hx⟩)
    have hone : (∏ z ∈ s, (1 - f z x)) = 1 := by
      apply Finset.prod_eq_one
      intro z hzs
      rw [hz z hzs, sub_zero]
    exact hx (by dsimp [phi]; rw [hone, sub_self])
  have hts : tsupport phi ⊆ C := closure_minimal hsupp hC.isClosed
  refine ⟨phi, contMDiff_const.sub hprod, ?_, ?_, hC.of_isClosed_subset (isClosed_tsupport phi) hts, ?_⟩
  · intro x
    have h0 : 0 ≤ ∏ z ∈ s, (1 - f z x) := Finset.prod_nonneg fun z _ => sub_nonneg.mpr (f z).le_one
    have h1 : (∏ z ∈ s, (1 - f z x)) ≤ 1 :=
      Finset.prod_le_one₀ (fun z _ => sub_nonneg.mpr (f z).le_one) (fun z _ => sub_le_self _ (f z).nonneg)
    exact ⟨sub_nonneg.mpr h1, by dsimp [phi]; linarith⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs hx)
    have hz1 : f z x = 1 := by
      have hh : x ∈ {y : M | f z y = 1} := interior_subset hxz
      exact hh
    have hp0 : (∏ z ∈ s, (1 - f z x)) = 0 := Finset.prod_eq_zero_iff.mpr ⟨z, hz, by rw [hz1, sub_self]⟩
    dsimp [phi]
    rw [hp0, sub_zero]
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hts hx)
    exact hf z hxz
end Cutoff

section Glue
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment RegularSlabFields NativeFlow
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ}
variable (D : MorseChart 5 2 two_le_five c fiveModel g)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem isOpen_radialDomain : IsOpen (radialDomain D) := by
  refine (Metric.isOpen_ball.inter ?_).inter ?_
  · exact isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const
  · exact isOpen_ne_fun (posL two_le_five).continuous continuous_const

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem radialDomain_subset_source : radialDomain D ⊆ D.χ.source :=
  fun y hy => D.closedBall_subset_source y (le_of_lt hy.1.2)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem isOpen_chartRadialImage : IsOpen (D.χ '' radialDomain D) :=
  D.χ.isOpen_image_of_subset_source (isOpen_radialDomain D) (radialDomain_subset_source D)

/-- The patched slab field: the SAME-chart radial field on a compact corridor `K`, the original slab field away
from it, with all slab-field laws. -/
theorem exists_radial_slab_field (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hint : ∀ x ∈ D.χ.target, nativeModel.IsInteriorPoint x) {lo hi : ℝ}
    (hslab : HasNativeRegularSlabField U g lo hi) (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hKN : K ⊆ D.χ '' radialDomain D) :
    ∃ V : (z : CappedCylinder (U:Set P)) → TangentSpace nativeModel z,
      ContMDiff nativeModel nativeModel.tangent ∞ (fun z => (⟨z, V z⟩ : TangentBundle nativeModel _)) ∧
      IsCompact (tsupport V) ∧
      (∀ z, g z ∈ Icc lo hi → (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z (V z)) = -1) ∧
      (∀ z, -1 ≤ (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z (V z)) ∧
        (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z (V z)) ≤ 0) ∧
      TangentToEnds U V ∧
      (∀ z ∈ K, V z = chartRadialField D z) := by
  obtain ⟨V₀, hV₀, hc₀, hrate₀, hbd₀, htan₀, -⟩ := hslab
  obtain ⟨φ, hφ, hφb, hφK, hφc, hφN⟩ := exists_compact_cutoff nativeModel K (D.χ '' radialDomain D) hK
    (isOpen_chartRadialImage D) hKN
  let V : (z : CappedCylinder (U:Set P)) → TangentSpace nativeModel z :=
    φ • chartRadialField D + (fun z => 1 - φ z) • V₀
  have hVz : ∀ z, V z = φ z • chartRadialField D z + (1 - φ z) • V₀ z := fun z => rfl
  have hzero : ∀ z, z ∉ tsupport φ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  -- smoothness
  have hsmooth : ContMDiff nativeModel nativeModel.tangent ∞ (fun z => (⟨z, V z⟩ : TangentBundle nativeModel _)) := by
    intro z
    by_cases hz : z ∈ D.χ '' radialDomain D
    · have h1 : ContMDiffAt nativeModel nativeModel.tangent ∞
          (fun z => (⟨z, chartRadialField D z⟩ : TangentBundle nativeModel _)) z :=
        ((chartRadialField_smoothOn D) z hz).contMDiffAt ((isOpen_chartRadialImage D).mem_nhds hz)
      have h2 : ContMDiffAt nativeModel 𝓘(ℝ,ℝ) ∞ (fun z => 1 - φ z) z :=
        (contMDiff_const.sub hφ) z
      exact (ContMDiffAt.smul_section (hφ z) h1).add_section (ContMDiffAt.smul_section h2 (hV₀ z))
    · have hz' : z ∉ tsupport φ := fun h => hz (hφN h)
      have hev : (fun z => (⟨z, V z⟩ : TangentBundle nativeModel _)) =ᶠ[𝓝 z]
          (fun z => (⟨z, V₀ z⟩ : TangentBundle nativeModel _)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz'] with w hw
        rw [hVz, hzero w hw, zero_smul, zero_add, sub_zero, one_smul]
      exact (hV₀ z).congr_of_eventuallyEq hev
  have hlin : ∀ (z : CappedCylinder (U:Set P)) (t : ℝ) (v w : TangentSpace nativeModel z),
      (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z (t • v + (1 - t) • w)) =
        t * (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z v) +
          (1 - t) * (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z w) := by
    intro z t v w
    simp only [map_add, map_smul, smul_eq_mul]
  have hrateV : ∀ z, φ z ≠ 0 →
      (NormedSpace.fromTangentSpace (g z)) (mfderiv nativeModel 𝓘(ℝ,ℝ) g z (chartRadialField D z)) = -1 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hφN (subset_tsupport φ hz)
    rw [chartRadialField_rate D hg hy]
    rfl
  refine ⟨V, hsmooth, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hφc.union hc₀).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ ((isClosed_tsupport φ).union (isClosed_tsupport V₀))
    intro z hz
    by_contra hn
    rw [mem_union, not_or] at hn
    have h1 : φ z = 0 := hzero z hn.1
    have h2 : V₀ z = 0 := image_eq_zero_of_notMem_tsupport hn.2
    have h3 : V z = 0 := by rw [hVz, h1, h2, zero_smul, smul_zero, add_zero]
    exact hz h3
  · intro z hzb
    rw [hVz, hlin]
    by_cases hz : φ z = 0
    · rw [hz, zero_mul, zero_add, sub_zero, one_mul]; exact hrate₀ z hzb
    · rw [hrateV z hz, hrate₀ z hzb]; ring
  · intro z
    rw [hVz, hlin]
    obtain ⟨hφ0, hφ1⟩ := hφb z
    have hb0 := hbd₀ z
    by_cases hz : φ z = 0
    · rw [hz, zero_mul, zero_add, sub_zero, one_mul]; exact hb0
    · rw [hrateV z hz]
      constructor <;> nlinarith [hb0.1, hb0.2]
  · intro z hz
    have hzt : z ∉ tsupport φ := by
      intro h
      obtain ⟨y, hy, rfl⟩ := hφN h
      have hb : nativeModel.IsBoundaryPoint (D.χ y) := by
        change D.χ y ∈ nativeModel.boundary (CappedCylinder (U:Set P))
        rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
        exact hz
      exact (nativeModel.isBoundaryPoint_iff_not_isInteriorPoint _).mp hb
        (hint _ (D.χ.map_source (radialDomain_subset_source D hy)))
    have h := htan₀ z hz
    rw [hVz, hzero z hzt, zero_smul, zero_add, sub_zero, one_smul]
    exact h
  · intro z hz
    rw [hVz, hφK z hz, one_smul, sub_self, zero_smul, add_zero]
end Glue

section Corridor
variable {n k : ℕ} (hk : k ≤ n)

theorem continuous_recombine :
    Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => recombine hk q.1 q.2) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < k
  · simp only [recombine, h, dite_true]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, h⟩ : Fin k)).continuous.comp continuous_fst
  · simp only [recombine, h, dite_false]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val - k, by have := i.isLt; omega⟩ : Fin (n - k))).continuous.comp
      continuous_snd

theorem norm_le_morseNorm (y : MorseModel n) : ‖y‖ ≤ morseNorm n y := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 y) i
end Corridor

section Band
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment RegularSlabFields NativeFlow
open CountableMorseSupplier RegularLevelSmoothTransport ProperJointHandles AllStrataCommonCut
open ProperMorseHandleAttachment ActualTubeCorrection
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Corridor geometry: every radial corridor point (with a margin `η`) lies in the radial domain of the SAME chart. -/
theorem corridor_mem_radialDomain {c : ℝ} (D : MorseChart 5 2 two_le_five c fiveModel g) {κ h₀ η : ℝ}
    (hκ : κ < handleRadius D) (hκ0 : 0 ≤ κ) (hηc : η ≤ (h₀ - c)/2) (hηR : η ≤ (handleRadius D)^2/2)
    (hc : c < h₀) (n₀ : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5-2))) (hn : ‖n₀‖ ≤ κ) (hy : ‖y‖ = 1)
    (h : ℝ) (hh : h ∈ Icc (h₀ - η) (c + (handleRadius D)^2/2 + η)) :
    recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y) ∈ radialDomain D := by
  have hR := ActualMorseLevelSpheres.beltNormalRadius_pos D
  have hpos : 0 < ‖n₀‖^2 + 2*(h - c) := by nlinarith [norm_nonneg n₀, hh.1]
  have hsq : ‖Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y‖^2 = ‖n₀‖^2 + 2*(h - c) := by
    rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  have hm2 : morseNorm 5 (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y))^2 =
      2*‖n₀‖^2 + 2*(h - c) := by
    rw [morseNorm_sq_eq_negPart_add_posPart two_le_five, negPart_recombine, posPart_recombine, hsq]; ring
  have hκ2 : ‖n₀‖^2 ≤ (handleRadius D)^2 := by nlinarith [norm_nonneg n₀]
  have hle : morseNorm 5 (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y)) ≤ 2*handleRadius D := by
    have h4 : morseNorm 5 (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y))^2 ≤
        (2*handleRadius D)^2 := by rw [hm2]; nlinarith [hh.2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4
  have hmin : 4*handleRadius D = min D.R D.smoothRadius := by unfold handleRadius; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    calc _ ≤ morseNorm 5 (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y)) := norm_le_morseNorm _
      _ ≤ 2*handleRadius D := hle
      _ < 4*handleRadius D := by linarith
      _ ≤ D.smoothRadius := by rw [hmin]; exact min_le_right _ _
  · show morseNorm 5 _ < D.R
    calc _ ≤ 2*handleRadius D := hle
      _ < 4*handleRadius D := by linarith
      _ ≤ D.R := by rw [hmin]; exact min_le_left _ _
  · show posPart two_le_five _ ≠ 0
    rw [posPart_recombine]
    intro h0
    have := congrArg norm h0
    rw [norm_zero, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact (Real.sqrt_pos.2 hpos).ne' this
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The transported chart has literally the same `χ`. -/
theorem toIndexTwo_chi {k : ℕ} {hk : k ≤ 5} {c' c₀ : ℝ} (D : MorseChart 5 k hk c' fiveModel g)
    (hk2 : k = 2) (hc : c' = c₀) : (toIndexTwo D hk2 hc).χ = D.χ := by
  subst hk2; subst hc; rfl

/-- **L4 PROVED: the same-chart radial band flow.** -/
theorem radialBandTarget_holds :
    radialBandTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F c p hk2 lo hi h₀ κ hreg hB hT hclo hloh₀ hh₀s hshi hκ hκR
  set D := indexTwoChart F p hk2 with hD
  have hR := ActualMorseLevelSpheres.beltNormalRadius_pos D
  have hχeq : D.χ = (F.interior.D p.val).χ := toIndexTwo_chi _ hk2 p.property
  have hint : ∀ x ∈ D.χ.target, nativeModel.IsInteriorPoint x := by
    intro x hx; rw [hχeq] at hx; exact F.interior.interior p.val x hx
  set η := min ((h₀ - c)/2) ((handleRadius D)^2/2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hηc : η ≤ (h₀ - c)/2 := min_le_left _ _
  have hηR : η ≤ (handleRadius D)^2/2 := min_le_right _ _
  let μ : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin (5-2)) × ℝ) → MorseModel 5 :=
    fun q => recombine two_le_five q.1 (Real.sqrt (‖q.1‖^2 + 2*(q.2.2 - c)) • q.2.1)
  have hμc : Continuous μ := by
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin (5-2)) × ℝ) =>
        Real.sqrt (‖q.1‖^2 + 2*(q.2.2 - c)) :=
      (((continuous_norm.comp continuous_fst).pow 2).add
        (continuous_const.mul ((continuous_snd.comp continuous_snd).sub continuous_const))).sqrt
    exact (continuous_recombine two_le_five).comp (continuous_fst.prodMk
      (h1.smul (continuous_fst.comp continuous_snd)))
  let Kp : Set (EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin (5-2)) × ℝ)) :=
    Metric.closedBall 0 κ ×ˢ (Metric.sphere 0 1 ×ˢ Icc (h₀ - η) (c + (handleRadius D)^2/2 + η))
  have hKp : IsCompact Kp := (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)
  have hKm : μ '' Kp ⊆ radialDomain D := by
    rintro _ ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact corridor_mem_radialDomain D hκR hκ.le hηc hηR (by linarith) q.1 q.2.1
      (by simpa using hq1) (by simpa using hq2) q.2.2 hq3
  let K : Set (CappedCylinder (U:Set P)) := D.χ '' (μ '' Kp)
  have hK : IsCompact K := (hKp.image hμc).image_of_continuousOn
    (D.χ.continuousOn.mono (hKm.trans (radialDomain_subset_source D)))
  have hKN : K ⊆ D.χ '' radialDomain D := image_mono hKm
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  have hslab := ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field U g f₀ f₁ A₀.smooth
    A₀.sublevels hbot htop lo hi hreg hB hT
  obtain ⟨V, hVs, hVc, hVr, hVb, hVt, hVK⟩ := exists_radial_slab_field D A₀.smooth hint hslab K hK hKN
  have hcomplete := NativeBoundaryFlow.exists_capped_complete_solution_family U V hVs hVt hVc
  obtain ⟨Φ, hzero, hcurve, hadd, hsm, hends, hstat⟩ := exists_smooth_native_complete_family U V hVc hcomplete
  let Bf : SmoothRegularFlow U g lo hi :=
    { field := V, field_smooth := hVs, compact_support := hVc, flow := Φ, zero := hzero, integral := hcurve,
      add := hadd, smooth := hsm, ends := fun x t => ⟨(hends x t).1, (hends x t).2.1⟩, stationary := hstat,
      value := by
        intro x t hx ht
        have h := NativeRegularSlabProduct.native_integralCurve_slab_rate g A₀.smooth V hVr hVb (hcurve x) t
          (by simpa only [hzero] using hx) (by simpa only [hzero] using ht)
        simpa only [hzero] using h.1 }
  refine ⟨transportFamilyOfFlow Bf, ?_⟩
  intro n₀ y hn hy h τ hh hhτ
  show Φ (radialBandPoint D n₀ y h) τ = radialBandPoint D n₀ y (h - τ)
  set A := ‖n₀‖^2 + 2*(h - c) with hA
  let γ : ℝ → CappedCylinder (U:Set P) := fun t => D.χ (radialCurve two_le_five n₀ y A t)
  have hγpt : ∀ t, radialCurve two_le_five n₀ y A t = μ (n₀, y, h - t) := by
    intro t
    show recombine two_le_five n₀ (Real.sqrt (A - 2*t) • y) =
      recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*((h - t) - c)) • y)
    rw [show A - 2*t = ‖n₀‖^2 + 2*((h - t) - c) by rw [hA]; ring]
  have hmax : max 0 τ ≤ h - h₀ := max_le (by linarith [hh.1]) (by linarith [hhτ.1])
  have hmin : h - (c + (handleRadius D)^2/2) ≤ min 0 τ := le_min (by linarith [hh.2]) (by linarith [hhτ.2])
  have hab : ∀ t ∈ Ioo (min 0 τ - η) (max 0 τ + η),
      h - t ∈ Icc (h₀ - η) (c + (handleRadius D)^2/2 + η) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγK : ∀ t ∈ Ioo (min 0 τ - η) (max 0 τ + η), radialCurve two_le_five n₀ y A t ∈ μ '' Kp := by
    intro t ht
    refine ⟨(n₀, y, h - t), ⟨?_, ?_, hab t ht⟩, (hγpt t).symm⟩
    · simpa using hn
    · simpa using hy
  have hγ : IsMIntegralCurveOn γ V (Ioo (min 0 τ - η) (max 0 τ + η)) := by
    intro t ht
    have hmem := hKm (hγK t ht)
    have hA2 : 0 < A - 2*t := by
      have := (hab t ht).1
      rw [hA]; nlinarith [norm_nonneg n₀]
    rw [hVK _ ⟨_, hγK t ht, rfl⟩]
    exact (hasMFDerivAt_chartRadialCurve D n₀ y hy A t hA2 hmem).hasMFDerivWithinAt
  have h0 : (0:ℝ) ∈ Ioo (min 0 τ - η) (max 0 τ + η) :=
    ⟨by linarith [min_le_left (0:ℝ) τ], by linarith [le_max_left (0:ℝ) τ]⟩
  have hτ : τ ∈ Ioo (min 0 τ - η) (max 0 τ + η) :=
    ⟨by linarith [min_le_right (0:ℝ) τ], by linarith [le_max_right (0:ℝ) τ]⟩
  have hint' : ∀ t ∈ Ioo (min 0 τ - η) (max 0 τ + η), nativeModel.IsInteriorPoint (γ t) := fun t ht =>
    hint _ (D.χ.map_source (radialDomain_subset_source D (hKm (hγK t ht))))
  have hinit : γ 0 = Φ (radialBandPoint D n₀ y h) 0 := by
    rw [hzero]
    show D.χ (recombine two_le_five n₀ (Real.sqrt (A - 2*0) • y)) =
      D.χ (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*(h - c)) • y))
    rw [hA, mul_zero, sub_zero]
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff h0 hint' (hVs.of_le (by simp)) hγ
    ((hcurve _).isMIntegralCurveOn _) hinit
  rw [← heq hτ]
  show D.χ (recombine two_le_five n₀ (Real.sqrt (A - 2*τ) • y)) =
    D.χ (recombine two_le_five n₀ (Real.sqrt (‖n₀‖^2 + 2*((h - τ) - c)) • y))
  rw [show A - 2*τ = ‖n₀‖^2 + 2*((h - τ) - c) by rw [hA]; ring]
end Band

end Poincare4D.ActualFreeFaceLevelIsotopy

#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.chartRadialField_smoothOn
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.exists_radial_slab_field
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds
