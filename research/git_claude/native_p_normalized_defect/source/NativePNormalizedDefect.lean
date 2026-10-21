import NativePNormalizedDefectTarget
import NativePBallNonzero

/-!
# CL-NATIVE-P-NORMALIZED-DEFECT: the actual normalized p axial-defect sign and flow derivative

Native successor of reference `CancelFlow.lean:1134–1228` for the normalized defect
`B(y) = 1 − axial(e₁, y)/N(y)` on the SAME original `W`, canonical cone `C` and full constants `K`
(no Good input), with the literal Codex velocity `PChartFlowRates.actualPVelocity k y`.

CP1: on `N² < 3ε`, `y ≠ 0`, with the CLM `D = CancelModel.axialDefectDeriv e₁ y`:
* the radial terms vanish: `D(modelField 0) = D(−θ y) = 0` and the reversal term `D((2w)(θ y)) = 0`
  (`axialDefectDeriv_self`), so no weight bound is needed;
* the axial push gives `D(c e₁) = −c·perpSq/N³ ≤ 0` (`axialDefectDeriv_e₁`, `perpSq_nonneg`, `c = m′βpψp ≥ 0`);
* the transverse term `z·D Z` with `z = 2·lam·β′ψ′ ≥ 0` is `≤ 0`, by cases:
  - the literal `β′ = 0`;
  - otherwise `‖ζ‖ < δ′`, and if `ζ = 0` then `Z = 0` (`Z_eq_zero_iff`);
  - otherwise the actual `K.hdB` gives `D Z < 0` (`pb_defect_eq`).
* zero rate: both terms vanish, giving `βp ψp = 0 ∨ perpSq = 0` and `β′ψ′ = 0 ∨ (tube ∧ ζ = 0)`.

CP2: Codex's `PChartFlowRates.coordinate_rate` composed with `CancelModel.hasFDerivAt_axialDefect`.

No sign/zero-set/Good/Boundaryless input or replacement field. Not proved here: the annulus exit,
p escape, q-side work, cancellation, a product, DET, Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PNormalizedDefect
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **CL-NATIVE-P-NORMALIZED-DEFECT.** The actual normalized p axial-defect rate along the actual p
velocity is nonpositive on the whole original `3ε` p-ball away from the origin, with both literal
reference zero-rate clauses, and it is the actual derivative along every actual same-field flow. -/
theorem nativePNormalizedDefectTarget_holds [T2Space P] :
    PNormalizedDefectTargets.nativePNormalizedDefectTarget
      (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold PNormalizedDefectTargets.nativePNormalizedDefectTarget
  intro p q D F hg hp hq ε hε hchart hlt C K k
  refine ⟨?_, ?_⟩
  · -- CP1: the pointwise sign and zero set
    intro y hy3 hy0
    dsimp only
    have hN := CancelModel.morseNorm_pos hy0
    have hN3 : 0<morseNorm 5 y^3 := pow_pos hN 3
    have he : morseNorm 5 C.e₁ = 1 := C.e₁_unit
    have hyrm : morseNorm 5 y<D.rm p hp := by
      have h8 := (hchart p hp).2
      have hrm := D.rm_pos p hp
      by_contra h
      push Not at h
      nlinarith [mul_le_mul h h hrm.le (hrm.le.trans h)]
    have hM : ModelField.modelField 0 k.rp y = -(ModelField.theta k.rp y•y) :=
      CancelModel.modelField_index_zero _ _
    have hpM : k.pModel y = (k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*
        CancelModel.ψp k.ρA k.ρB y))•C.e₁ := rfl
    have hself : CancelModel.axialDefectDeriv C.e₁ y y = 0 := CancelModel.axialDefectDeriv_self C.e₁ hy0
    have hDe : CancelModel.axialDefectDeriv C.e₁ y C.e₁ =
        -(CancelModel.perpSq C.e₁ y/morseNorm 5 y^3) := CancelModel.axialDefectDeriv_e₁ he hy0
    have hperp : 0≤CancelModel.perpSq C.e₁ y := CancelModel.perpSq_nonneg he y
    have hmp : 0<k.mprime := by
      have h1 := div_pos (by norm_num : (0:ℝ)<3) (D.chart p hp).hr₀
      have h2 := div_pos (by norm_num : (0:ℝ)<3) (D.chart q hq).hr₀
      have : k.mprime = 3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1 := rfl
      rw [this]
      linarith
    have hβψ0 : 0≤CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y :=
      mul_nonneg (CancelModel.βp_nonneg _) (CancelModel.ψp_nonneg _)
    have hc : 0≤k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y) :=
      mul_nonneg hmp.le hβψ0
    have hpush : 0≤k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
        (CancelModel.perpSq C.e₁ y/morseNorm 5 y^3) := mul_nonneg hc (div_nonneg hperp hN3.le)
    -- the zero-push clause, in the target's literal constants
    have hclause1 : k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
        (CancelModel.perpSq C.e₁ y/morseNorm 5 y^3) = 0 →
        CancelModel.βp K.δ K.τ C.e₁ y*CancelModel.ψp C.data.ρA C.data.ρB y=0 ∨
          CancelModel.perpSq C.e₁ y=0 := by
      intro h0
      rcases mul_eq_zero.1 h0 with h | h
      · left
        have hβψ : CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y = 0 :=
          (mul_eq_zero.1 h).resolve_left hmp.ne'
        rw [C.rhoA_eq, C.rhoB_eq]
        exact hβψ
      · right
        exact (div_eq_zero_iff.1 h).resolve_right hN3.ne'
    by_cases hT : (D.chart p hp).χ y∈k.middle.orientedTube
    · -- inside the actual oriented tube
      have hc₂lh : k.middle.c₂∈Ioo (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) :=
        ⟨by linarith [k.middle.hc, k.middle.hη], by linarith [k.middle.hη]⟩
      have hlam : 0<k.middle.lam := by
        have hlamdef : k.middle.lam = 1/(C.data.ν-bufferEta D hp hq ε)+1 := rfl
        have hη := GoodWidthNumeric.bufferEta_le_upper (D := D) (hp := hp) (hq := hq) ε
        have hu : upperEps D hq ε = ((D.chart q hq).r₀^2/2+ε)/2 := rfl
        have hr := sq_nonneg (D.chart q hq).r₀
        have hνη : 0<C.data.ν-bufferEta D hp hq ε := by rw [C.nu_eq]; rw [hu] at hη ⊢; linarith
        have := one_div_pos.2 hνη
        rw [hlamdef]
        linarith
      have htw0 : 0≤k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y) :=
        mul_nonneg (k.middle.β'_nonneg _) (k.middle.ψ'_nonneg _)
      have hz0 : 0≤2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*
          k.middle.ψ' ((D.chart p hp).χ y))) :=
        mul_nonneg (by norm_num) (mul_nonneg hlam.le htw0)
      -- the transverse derivative: zero when ζ = 0, negative when 0 < ‖ζ‖ < δ′
      have hkey : k.middle.β' ((D.chart p hp).χ y)≠0 →
          (k.middle.ζ ((D.chart p hp).χ y)=0 →
            CancelModel.axialDefectDeriv C.e₁ y (k.pChartZ y)=0) ∧
          (k.middle.ζ ((D.chart p hp).χ y)≠0 →
            CancelModel.axialDefectDeriv C.e₁ y (k.pChartZ y)<0) := by
        intro hβ'
        have h2δ : (2*K.δ)^2<K.δ'^2 := by
          have h1 := K.hδδ'
          have h2 := K.hδ
          nlinarith
        have hlt2 : ‖k.middle.ζ ((D.chart p hp).χ y)‖^2<K.δ'^2 :=
          CancelModel.lt_of_cut_ne_zero h2δ hβ'
        have hζlt : ‖k.middle.ζ ((D.chart p hp).χ y)‖<K.δ' := by
          by_contra h
          push Not at h
          have := K.hδ'
          nlinarith [norm_nonneg (k.middle.ζ ((D.chart p hp).χ y))]
        refine ⟨fun hζ0 => ?_, fun hζ0 => ?_⟩
        · have hZ0 : NativeTransverseFieldTargets.nativeTransverseField F hq k.middle.c₂ k.middle.ν
              ((D.chart p hp).χ y) = 0 :=
            (TransverseField.Z_eq_zero_iff F hq hg k.middle.hν k.middle.hc₂ k.middle.hreg
              k.middle.hc₂ab hc₂lh hT.1).2 hζ0
          have hZ : k.pChartZ y = 0 := by
            unfold NativeCancelFieldAssembly.Parameters.pChartZ
            rw [hZ0]
            exact map_zero _
          rw [hZ, map_zero]
        · have hlo : C.data.lo = g p+C.data.γ-bufferEta D hp hq ε := by rw [C.lo_eq, C.gamma_eq]
          have hhi : C.data.hi = g q-C.data.ν+bufferEta D hp hq ε := by rw [C.hi_eq, C.nu_eq]
          have hT' : (D.chart p hp).χ y∈C.data.orientedTube C.σ := by
            unfold CancelAxisTube.AxisData.orientedTube
            rw [hlo, hhi]
            exact hT
          have hdB : NativeCancelHdBTargets.axialDefectDifferential C.data.axis y (k.pChartZ y)<0 :=
            K.hdB y hy3 hT' (norm_pos_iff.2 hζ0) hζlt
          rw [PBallNonzero.pb_defect_eq, C.e₁_eq]
          exact hdB
      have hzneg : 2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))*
          CancelModel.axialDefectDeriv C.e₁ y (k.pChartZ y)≤0 := by
        by_cases hβ' : k.middle.β' ((D.chart p hp).χ y) = 0
        · rw [hβ']; simp
        by_cases hζ0 : k.middle.ζ ((D.chart p hp).χ y) = 0
        · rw [((hkey hβ').1 hζ0), mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos hz0 ((hkey hβ').2 hζ0).le
      have hrate : CancelModel.axialDefectDeriv C.e₁ y (PChartFlowRates.actualPVelocity k y) =
          -(k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
              (CancelModel.perpSq C.e₁ y/morseNorm 5 y^3))+
            2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))*
              CancelModel.axialDefectDeriv C.e₁ y (k.pChartZ y) := by
        unfold PChartFlowRates.actualPVelocity
        simp only [hT, ↓reduceIte]
        rw [hM, hpM]
        simp only [map_add, map_smul, map_neg, smul_eq_mul, hself, hDe]
        ring
      simp only [hT, ↓reduceIte, true_and]
      rw [hrate]
      refine ⟨by linarith, fun h0 => ⟨hclause1 (by linarith), ?_⟩⟩
      have hz : 2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))*
          CancelModel.axialDefectDeriv C.e₁ y (k.pChartZ y) = 0 := by linarith
      by_cases hβ' : k.middle.β' ((D.chart p hp).χ y) = 0
      · left
        rw [hβ', zero_mul]
      by_cases hζ0 : k.middle.ζ ((D.chart p hp).χ y) = 0
      · exact Or.inr hζ0
      · left
        have hneg := (hkey hβ').2 hζ0
        rcases mul_eq_zero.1 hz with h | h
        · have h' : k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*
              k.middle.ψ' ((D.chart p hp).χ y)) = 0 := by linarith
          exact (mul_eq_zero.1 h').resolve_left hlam.ne'
        · exact absurd h hneg.ne
    · -- outside the actual oriented tube
      have hrate : CancelModel.axialDefectDeriv C.e₁ y (PChartFlowRates.actualPVelocity k y) =
          -(k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*CancelModel.ψp k.ρA k.ρB y)*
              (CancelModel.perpSq C.e₁ y/morseNorm 5 y^3)) := by
        unfold PChartFlowRates.actualPVelocity
        simp only [hT, ↓reduceIte]
        rw [hM, hpM]
        simp only [map_add, map_smul, map_neg, smul_eq_mul, hself, hDe, map_zero]
        ring
      simp only [hT, ↓reduceIte]
      rw [hrate]
      exact ⟨by linarith, fun h0 => ⟨hclause1 (by linarith), Or.inl trivial⟩⟩
  · -- CP2: the actual same-field flow derivative
    intro Φ hΦ x s hball y hys
    have hcoord := PChartFlowRates.coordinate_rate k Φ hΦ x s hball
    exact (CancelModel.hasFDerivAt_axialDefect C.e₁ hys).comp_hasDerivAt s hcoord

#print axioms nativePNormalizedDefectTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.PNormalizedDefect
