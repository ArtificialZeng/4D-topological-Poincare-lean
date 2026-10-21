import NativeCancelZetaLowerBoundTarget
import NativeMiddleCarrierCharacterization

/-!
# CL-NATIVE-CANCEL-ZETA-LOWER-BOUND: the actual positive ζ lower bound on the canonical p-annulus

Packet `8b3127d79`, setup `4acdfcea0`. This is the native port of reference
`stable435/.../Cancellation/Flow/CancelGoodExists.lean:239-307` (`exists_mζ`). It is an original-flow compact
separation statement on the SAME actual native `D`/`F`, the canonical `C`, and `k = canonicalFieldParameters … C`.

No ζ-nonzero, compactness or lower-bound certificate is an input.

**CP1, the actual compact set.**
`B = {y | ρA ≤ ‖y‖ ≤ ρB, τ²/4 ≤ axialDefect e₁ y, χ_p y ∈ k.middle.carrier}`.
- `B` is compact, inside the closed `ρB`-ball:
  - the defect is continuous away from `0`, since `ρA > 0`;
  - `χ_p` is continuous on its chart domain, since `ρB < rm`;
  - the carrier (`CancelMiddleTube.closedFlowTube`) is closed by the existing `isClosed_carrier`, not reproved.
- `‖ζ ∘ χ_p‖` is continuous on `B`, because `carrier ⊆ orientedTube ⊆ tube` and `contMDiffOn_ζ` holds on the tube.

**CP2, zero-to-axis positivity.** Suppose `ζ(χ_p y) = 0` on `B`.
- The middle oriented tube is literally `C.cone.data.orientedTube C.cone.σ`.
- My frozen `PBallNonzero.pb_pi_of_zeta_zero` and `pb_axis_of_pi` (`3d06fd3f0`) give `y = ‖y‖ • axis = ‖y‖ • e₁`.
- Then `axialDefect_smul_self` gives a defect of `0`, which is less than `τ²/4`, a contradiction.
- A positive minimum exists by compactness, and the empty case is handled explicitly.

**Independent level bound.** On the annulus,
`g(χ_p y) = g p + ‖y‖²/2 ∈ [c₁ − η/4, c₁ + η/4] ⊆ Icc (c₁ − η/2) (c₂ + η/2)`.

**CP3, the exact target.** Each requested point is oriented, has `‖ζ‖ ≤ δ'`, and has the annulus level. So it lies in
the carrier, by the `←` direction of DS191's published
`NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube` (DeepSeek author host commit `5a112742f`,
source `f3dddb8e…`, object `7150fcd3…`). That supplier is imported and NOT reproved. The CP1/CP2 minimum then applies.

Not claimed: that the current widths are Good, escape of the new S, cancellation, a product, DET or Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelZetaLowerBound
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
open CanonicalCancelConsts CancelBufferCone CancelAxisTube NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **Independent level bound.** On the canonical closed p-annulus, the actual height lies inside the carrier's outer
height window `Icc (c₁ − η/2) (c₂ + η/2)` of the SAME middle record. -/
theorem annulus_level_mem [T2Space P] {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε) {y : Fin 5 → ℝ}
    (h1 : C.cone.data.ρA ≤ morseNorm 5 y) (h2 : morseNorm 5 y ≤ C.cone.data.ρB) :
    g ((D.chart p hp).χ y) ∈ Icc ((canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.c₁ -
        (canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.η / 2)
      ((canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.c₂ +
        (canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.η / 2) := by
  have hBuf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at hBuf
  have hη0 : 0 < bufferEta D hp hq ε := hBuf.eta_pos
  have hηl : bufferEta D hp hq ε < C.cone.data.γ - (D.chart p hp).r₀ ^ 2 / 2 := by
    rw [C.cone.gamma_eq]; exact hBuf.eta_left
  have hρA0 := C.cone.data.rhoA_pos
  have hρAsq : C.cone.data.ρA ^ 2 = 2 * C.cone.data.γ - bufferEta D hp hq ε / 2 := by
    have : C.cone.data.ρA = Real.sqrt (2 * C.cone.data.γ - bufferEta D hp hq ε / 2) := by
      rw [C.cone.rhoA_eq, C.cone.gamma_eq]; rfl
    rw [this, Real.sq_sqrt (by linarith [sq_nonneg (D.chart p hp).r₀])]
  have hρBsq : C.cone.data.ρB ^ 2 = 2 * C.cone.data.γ + bufferEta D hp hq ε / 2 := by
    have : C.cone.data.ρB = Real.sqrt (2 * C.cone.data.γ + bufferEta D hp hq ε / 2) := by
      rw [C.cone.rhoB_eq, C.cone.gamma_eq]; rfl
    rw [this, Real.sq_sqrt (by linarith [sq_nonneg (D.chart p hp).r₀])]
  have hfx : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 :=
    LevelTransition.index_zero_level (hkp := C.cone.data.hkp) hp
      ((h2.trans C.cone.data.right.le).trans (D.hrm p hp).2)
  have hl := pow_le_pow_left₀ hρA0.le h1 2
  have hu := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) h2 2
  have hc := C.cone.data.levels
  rw [hfx]
  show g p + morseNorm 5 y ^ 2 / 2 ∈ Icc (g p + C.cone.data.γ - bufferEta D hp hq ε / 2)
    (g q - C.cone.data.ν + bufferEta D hp hq ε / 2)
  constructor <;> nlinarith

/-- **CP1 + CP2: the actual positive ζ lower bound on the compact carrier annulus** (reference `exists_mζ`, with the
reference's closed flow tube being the actual `k.middle.carrier`). -/
theorem carrier_annulus_zeta_lower_bound [T2Space P] {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : Fin 5 → ℝ,
      C.cone.data.ρA ≤ morseNorm 5 y → morseNorm 5 y ≤ C.cone.data.ρB →
      C.consts.τ ^ 2 / 4 ≤ CancelModel.axialDefect C.cone.e₁ y →
      (D.chart p hp).χ y ∈ (canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.carrier →
      m ≤ ‖(canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle.ζ ((D.chart p hp).χ y)‖ := by
  set k := canonicalFieldParameters D F hp hq hg hε hchart hlt C with hk
  set B : Set (Fin 5 → ℝ) := {y | C.cone.data.ρA ≤ morseNorm 5 y ∧ morseNorm 5 y ≤ C.cone.data.ρB ∧
    C.consts.τ ^ 2 / 4 ≤ CancelModel.axialDefect C.cone.e₁ y ∧ (D.chart p hp).χ y ∈ k.middle.carrier}
    with hB
  have hρA := C.cone.data.rhoA_pos
  have hρBR' : C.cone.data.ρB < (D.chart p hp).R' := C.cone.data.right.trans (D.rm_lt_R' p hp)
  -- CP1: compactness of the actual carrier annulus
  have hBc : IsCompact B := by
    have h1 : IsClosed ({y : Fin 5 → ℝ | C.cone.data.ρA ≤ morseNorm 5 y} ∩
        (CancelModel.axialDefect C.cone.e₁) ⁻¹' Ici (C.consts.τ ^ 2 / 4)) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_
        (isClosed_le continuous_const continuous_morseNorm) isClosed_Ici
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        have : C.cone.data.ρA ≤ morseNorm 5 (0 : Fin 5 → ℝ) := hy
        rw [morseNorm_zero] at this
        linarith
      exact (CancelModel.contDiffAt_axialDefect C.cone.e₁ hy0).continuousAt.continuousWithinAt
    have h2 : IsClosed ({y : Fin 5 → ℝ | morseNorm 5 y ≤ C.cone.data.ρB} ∩
        (D.chart p hp).χ ⁻¹' k.middle.carrier) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_
        (isClosed_le continuous_morseNorm continuous_const) (k.middle.isClosed_carrier hg)
      exact (D.chart p hp).χ.continuousOn.mono fun y hy =>
        (D.chart p hp).hball (mem_ball_of_morseNorm_lt (lt_of_le_of_lt hy hρBR'))
    have hBeq : B = ({y : Fin 5 → ℝ | C.cone.data.ρA ≤ morseNorm 5 y} ∩
        (CancelModel.axialDefect C.cone.e₁) ⁻¹' Ici (C.consts.τ ^ 2 / 4)) ∩
        ({y : Fin 5 → ℝ | morseNorm 5 y ≤ C.cone.data.ρB} ∩ (D.chart p hp).χ ⁻¹' k.middle.carrier) := by
      ext y
      simp only [hB, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici]
      tauto
    rw [hBeq]
    exact (isCompact_morseNorm_le C.cone.data.ρB).of_isClosed_subset (h1.inter h2) fun _ hy => hy.2.1
  -- the carrier lies in the actual oriented tube, hence in the tube where `ζ` is smooth
  have hsub := k.middle.carrier_subset_orientedTube hg
  have hcont : ContinuousOn (fun y => ‖k.middle.ζ ((D.chart p hp).χ y)‖) B := by
    refine ContinuousOn.norm (((TransverseField.contMDiffOn_ζ F hq hg (k.middle.c₁ - k.middle.η)
      (k.middle.c₂ + k.middle.η) k.middle.c₂).continuousOn).comp ?_ ?_)
    · exact (D.chart p hp).χ.continuousOn.mono fun y hy =>
        (D.chart p hp).hball (mem_ball_of_morseNorm_lt (lt_of_le_of_lt hy.2.1 hρBR'))
    · intro y hy
      exact (hsub hy.2.2.2).1
  -- CP2: the actual zero-to-axis contradiction
  have hlo : C.cone.data.lo = g p + C.cone.data.γ - bufferEta D hp hq ε := by
    rw [C.cone.lo_eq, C.cone.gamma_eq]
  have hhi : C.cone.data.hi = g q - C.cone.data.ν + bufferEta D hp hq ε := by
    rw [C.cone.hi_eq, C.cone.nu_eq]
  have hreg' : g ⁻¹' Ioo C.cone.data.lo C.cone.data.hi ⊆ F.regularFlowDomain (g q - C.cone.data.ν) := by
    rw [hlo, hhi]
    exact k.middle.hreg
  have hτ4 : 0 < C.consts.τ ^ 2 / 4 := by have := C.consts.hτ; positivity
  have hpos : ∀ y ∈ B, 0 < ‖k.middle.ζ ((D.chart p hp).χ y)‖ := by
    intro y hy
    rw [norm_pos_iff]
    intro hζ
    have hT : (D.chart p hp).χ y ∈ k.middle.orientedTube := hsub hy.2.2.2
    have hT' : (D.chart p hp).χ y ∈ C.cone.data.orientedTube C.cone.σ := by
      unfold AxisData.orientedTube
      rw [hlo, hhi]
      exact hT
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : C.cone.data.ρA ≤ morseNorm 5 (0 : Fin 5 → ℝ) := hy.1
      rw [morseNorm_zero] at this
      linarith
    have hyrm : morseNorm 5 y < D.rm p hp := lt_of_le_of_lt hy.2.1 C.cone.data.right
    have hπ := PBallNonzero.pb_pi_of_zeta_zero F hp hq hg C.cone.data C.cone.sigma_forward hreg'
      k.middle.hc₂ab hT' hζ
    have hax := PBallNonzero.pb_axis_of_pi F hp hq C.cone.data hyrm hy0 hπ
    rw [← C.cone.e₁_eq] at hax
    have hd0 : CancelModel.axialDefect C.cone.e₁ y = 0 := by
      rw [hax, CancelModel.axialDefect_smul_self C.cone.e₁_unit (hρA.trans_le hy.1)]
    have := hy.2.2.1
    rw [hd0] at this
    linarith
  -- positive minimum (the empty case is legitimate)
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine ⟨1, one_pos, fun y h1 h2 h3 h4 => ?_⟩
    have hyB : y ∈ B := ⟨h1, h2, h3, h4⟩
    rw [hBe] at hyB
    exact absurd hyB (notMem_empty y)
  · obtain ⟨y₀, hy₀, hmin⟩ := hBc.exists_isMinOn hBne hcont
    exact ⟨‖k.middle.ζ ((D.chart p hp).χ y₀)‖, hpos y₀ hy₀,
      fun y h1 h2 h3 h4 => hmin (show y ∈ B from ⟨h1, h2, h3, h4⟩)⟩

/-- **CP3: the actual positive ζ lower bound on the canonical p-annulus** (native reference `exists_mζ`). It proves
EXACTLY root's `NativeCancelZetaLowerBoundTargets.nativeCancelZetaLowerBoundTarget`, with the explicit Hausdorff
binder. -/
theorem nativeCancelZetaLowerBoundTarget_proof [T2Space P] :
    NativeCancelZetaLowerBoundTargets.nativeCancelZetaLowerBoundTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) := by
  unfold NativeCancelZetaLowerBoundTargets.nativeCancelZetaLowerBoundTarget
  intro p q D F hp hq hg ε hε hchart hlt C k
  obtain ⟨m, hm, hmin⟩ := carrier_annulus_zeta_lower_bound D F hp hq hg hε hchart hlt C
  refine ⟨m, hm, fun y h1 h2 h3 hT hζ => hmin y h1 h2 h3 ?_⟩
  exact (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube D F hq k.middle hg
    ((D.chart p hp).χ y) hT).2 ⟨annulus_level_mem D F hp hq hg hε hchart hlt C h1 h2, hζ⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelZetaLowerBound
