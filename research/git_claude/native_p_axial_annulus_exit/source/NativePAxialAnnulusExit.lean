import NativePAxialAnnulusExitTarget
import NativePBallNonzero

/-!
# CL-NATIVE-P-AXIAL-ANNULUS-EXIT: actual finite exit of the p axial annulus

Native successor of reference `CancelFlow.lean:1960–1987`, on the SAME original data, cone `C`,
full constants `K`, Good record and actual same-field flow `Φ`, with the SAME fixed `ρs` witness.
The actual set is `A = χ_p '' {ρs ≤ N ≤ ρB, B ≤ τ²/4}` (`B = 1 − axial/N`, the normalized defect).

* compactness and the inverse chart follow the public pattern of Codex's inner-angular exit: the
  coordinate set is closed in the compact `ρB` ball (`B` is continuous where `N ≥ ρs > 0`), and the
  original chart is continuous on its source;
* first Lyapunov `L₁ = B ∘ χ_p⁻¹`: my normalized-defect CP2 (`d89311f5`) gives the true derivative along
  the same flow, and CP1 gives `rate ≤ 0`. A zero rate gives CP1's transverse clause. On the annulus,
  Codex's geometry (`42f143de`) gives tube membership and `‖ζ‖ < δ′`, so the literal `β′ > 0` and the wide
  plateau `ψ′ = 1` (`g = g p + N²/2 ∈ [lo₁, hi₂]`). The transverse weight is therefore positive, which
  forces `ζ = 0`, and my `pb_pi_of_zeta_zero`/`pb_axis_of_pi` put `y` on the positive axis;
* second Lyapunov `L₂ = axial ∘ χ_p⁻¹` on the positive axis: Codex's `coordinate_rate` and
  `PAxisPositiveVelocity.axial_velocity_positive_of_axis` give a strictly positive derivative;
* `FlowCompactLyapunov.exists_exit_of_lyapunov_pair` concludes.

No compact/sign/stay/finite-exit certificate or Boundaryless substitution. Not proved here: the
p-ball-to-middle transition, q-side work, cancellation, a product, DET, Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePAxialAnnulusExitTargets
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
private local instance fiveIsManifoldPAE : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section AnnulusRegion
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
  (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)

/-- The actual coordinate inverse is valid on the entire closed annulus. -/
theorem pae_coordinate_source {ρs : ℝ} {y : Fin 5→ℝ} (hy : y∈pAxialAnnulusCoordinates C K ρs) :
    y∈(D.chart p hp).χ.source :=
  (D.chart p hp).hball (mem_ball_of_morseNorm_lt
    (hy.2.1.trans_lt (C.data.right.trans (D.rm_lt_R' p hp))))

/-- The normalized defect is continuous where `N ≥ ρs > 0`. -/
theorem pae_continuousOn_defect {ρs : ℝ} (hsA : C.data.ρA≤ρs) :
    ContinuousOn (CancelModel.axialDefect C.e₁) {y : Fin 5→ℝ | ρs≤morseNorm 5 y} := by
  have hs0 : 0<ρs := ((D.chart p hp).hr₀.trans C.data.left).trans_le hsA
  intro y hy
  have hy0 : y≠0 := by
    rintro rfl
    change ρs≤morseNorm 5 (0 : Fin 5→ℝ) at hy
    rw [morseNorm_zero] at hy
    linarith
  exact (CancelModel.contDiffAt_axialDefect C.e₁ hy0).continuousAt.continuousWithinAt

/-- Real compactness of the literal original p-chart annulus. -/
theorem pae_isCompact {ρs : ℝ} (hsA : C.data.ρA≤ρs) :
    IsCompact (pAxialAnnulus C K ρs) := by
  have hpre : IsClosed ({y : Fin 5→ℝ | ρs≤morseNorm 5 y} ∩
      (CancelModel.axialDefect C.e₁) ⁻¹' Iic (K.τ^2/4)) :=
    (pae_continuousOn_defect C hsA).preimage_isClosed_of_isClosed
      (isClosed_le continuous_const continuous_morseNorm) isClosed_Iic
  have heq : pAxialAnnulusCoordinates C K ρs =
      ({y : Fin 5→ℝ | ρs≤morseNorm 5 y} ∩ (CancelModel.axialDefect C.e₁) ⁻¹' Iic (K.τ^2/4)) ∩
        {y : Fin 5→ℝ | morseNorm 5 y≤C.data.ρB} := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, h2, h3⟩
  have hclosed : IsClosed (pAxialAnnulusCoordinates C K ρs) := by
    rw [heq]
    exact hpre.inter (isClosed_le continuous_morseNorm continuous_const)
  have hcoord : IsCompact (pAxialAnnulusCoordinates C K ρs) :=
    (isCompact_morseNorm_le C.data.ρB).of_isClosed_subset hclosed (fun y hy => hy.2.1)
  exact hcoord.image_of_continuousOn ((D.chart p hp).χ.continuousOn.mono
    (fun y hy => pae_coordinate_source C K hy))

/-- The original inverse chart is continuous on the actual annulus. -/
theorem pae_continuousOn_inverse {ρs : ℝ} :
    ContinuousOn (D.chart p hp).χ.symm (pAxialAnnulus C K ρs) := by
  refine (D.chart p hp).χ.symm.continuousOn.mono ?_
  rintro x ⟨y, hy, rfl⟩
  exact (D.chart p hp).χ.map_source (pae_coordinate_source C K hy)

/-- Membership transfers through the actual chart inverse. -/
theorem pae_inverse_mem {ρs : ℝ} {x : CappedCylinder (U:Set P)} (hx : x∈pAxialAnnulus C K ρs) :
    (D.chart p hp).χ.symm x∈pAxialAnnulusCoordinates C K ρs := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [(D.chart p hp).χ.left_inv (pae_coordinate_source C K hy)]
  exact hy

/-- Every annulus point lies in the actual open p-ball of the proved coordinate rates. -/
theorem pae_subset_pBall (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) {ρs : ℝ} :
    pAxialAnnulus C K ρs ⊆ (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  have h := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy.2.1 2
  exact h.trans_lt (PInnerAngularExit.rhoB_sq_lt_three C hε hchart)

end AnnulusRegion

/-- **CL-NATIVE-P-AXIAL-ANNULUS-EXIT.** Every point of the literal actual p axial annulus leaves it
in finite nonnegative time along any actual flow of the SAME assembled field. -/
theorem nativePAxialAnnulusExitTarget_holds [T2Space P] :
    nativePAxialAnnulusExitTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativePAxialAnnulusExitTarget
  intro p q D F hg hp hq ε hε hchart hlt C K G ρs hAs hsB hcut Φ k hΦ
  have hs0 : 0<ρs := ((D.chart p hp).hr₀.trans C.data.left).trans_le hAs
  have hball := pae_subset_pBall C K hε hchart (ρs := ρs)
  have hinv := pae_continuousOn_inverse C K (ρs := ρs)
  -- actual suppliers on the SAME data
  obtain ⟨hCP1, hCP2⟩ :=
    PNormalizedDefect.nativePNormalizedDefectTarget_holds (P := P) (U := U) (g := g) (a := a) (b := b)
      D F hg hp hq hε hchart hlt C K
  obtain ⟨-, hG2, -⟩ :=
    PAxialAnnulusGeometry.nativePAxialAnnulusGeometryTarget_holds (P := P) (U := U) (g := g) (a := a)
      (b := b) D F hg hp hq hε hchart hlt C K
  -- canonical radii and levels
  have hη : 0<bufferEta D hp hq ε := GoodWidthNumeric.bufferEta_pos_of_chart hchart
  have hl : lowerEps D hp ε = ((D.chart p hp).r₀^2/2+ε)/2 := rfl
  have hrp0 := sq_nonneg (D.chart p hp).r₀
  have hηl : bufferEta D hp hq ε≤(lowerEps D hp ε-(D.chart p hp).r₀^2/2)/2 := by
    have := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    unfold bufferEta
    linarith
  have hA2 : C.data.ρA^2 = 2*lowerEps D hp ε-bufferEta D hp hq ε/2 := by
    rw [C.rhoA_eq]
    unfold rhoA
    exact Real.sq_sqrt (by rw [hl] at hηl ⊢; linarith)
  have hB2 : C.data.ρB^2 = 2*lowerEps D hp ε+bufferEta D hp hq ε/2 := by
    rw [C.rhoB_eq]
    unfold rhoB
    exact Real.sq_sqrt (by rw [hl] at hηl ⊢; linarith)
  have hγ : C.data.γ = lowerEps D hp ε := C.gamma_eq
  have hlev12 : g p+C.data.γ<g q-C.data.ν := C.data.levels
  have hA0 : 0≤C.data.ρA := C.data.rhoA_pos.le
  apply FlowCompactLyapunov.exists_exit_of_lyapunov_pair Φ (pae_isCompact C K hAs)
    (L₁ := fun x => CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm x))
    (L₂ := fun x => CancelModel.axial C.e₁ ((D.chart p hp).χ.symm x))
    ((pae_continuousOn_defect C hAs).comp hinv (fun x hx => (pae_inverse_mem C K hx).1))
    ((CancelModel.continuous_axial C.e₁).comp_continuousOn hinv)
    (Z := {x | (D.chart p hp).χ.symm x = morseNorm 5 ((D.chart p hp).χ.symm x)•C.e₁})
  · -- first Lyapunov: normalized defect, zero rate forces the positive p axis
    intro x hx
    obtain ⟨hys, hyB, hyD⟩ := pae_inverse_mem C K hx
    have hy0 : (D.chart p hp).χ.symm x≠0 := by
      intro h
      rw [h, morseNorm_zero] at hys
      linarith
    have hy3 : morseNorm 5 ((D.chart p hp).χ.symm x)^2<3*ε := by
      have h := pow_le_pow_left₀ (ModelField.morseNorm_nonneg _) hyB 2
      exact h.trans_lt (PInnerAngularExit.rhoB_sq_lt_three C hε hchart)
    obtain ⟨hle, hzero⟩ := hCP1 ((D.chart p hp).χ.symm x) hy3 hy0
    have hd := hCP2 Φ hΦ x 0 (by rw [Φ.map_zero_apply]; exact hball hx)
      (by show (D.chart p hp).χ.symm (Φ 0 x)≠0; rw [Φ.map_zero_apply]; exact hy0)
    simp only [Φ.map_zero_apply] at hd
    refine ⟨_, hle, hd, fun h0 => ?_⟩
    -- the actual annulus geometry: tube membership and ‖ζ‖ < δ′
    obtain ⟨-, hT, hζlt⟩ := hG2 ((D.chart p hp).χ.symm x) (hAs.trans hys) hyB hyD
    have hyR : morseNorm 5 ((D.chart p hp).χ.symm x)≤(D.chart p hp).R :=
      hyB.trans (C.data.right.le.trans (D.hrm p hp).2)
    have hlev : g ((D.chart p hp).χ ((D.chart p hp).χ.symm x)) =
        g p+morseNorm 5 ((D.chart p hp).χ.symm x)^2/2 :=
      LevelTransition.index_zero_level hp (hkp := C.data.hkp) hyR
    -- the literal transverse weight is positive on the annulus
    have h2δ : (2*K.δ)^2<K.δ'^2 := by
      have h1 := K.hδδ'
      have h2 := K.hδ
      nlinarith
    have hζ2 : ‖k.middle.ζ ((D.chart p hp).χ ((D.chart p hp).χ.symm x))‖^2<K.δ'^2 := by
      have hn := norm_nonneg (k.middle.ζ ((D.chart p hp).χ ((D.chart p hp).χ.symm x)))
      have h' : ‖k.middle.ζ ((D.chart p hp).χ ((D.chart p hp).χ.symm x))‖<K.δ' := hζlt
      nlinarith
    have hβ'pos : 0<k.middle.β' ((D.chart p hp).χ ((D.chart p hp).χ.symm x)) :=
      CancelModel.cut_pos_of_lt h2δ hζ2
    have hψ' : k.middle.ψ' ((D.chart p hp).χ ((D.chart p hp).χ.symm x)) = 1 := by
      have hN2lo : C.data.ρA^2≤morseNorm 5 ((D.chart p hp).χ.symm x)^2 :=
        pow_le_pow_left₀ hA0 (hAs.trans hys) 2
      have hN2hi : morseNorm 5 ((D.chart p hp).χ.symm x)^2≤C.data.ρB^2 :=
        pow_le_pow_left₀ (ModelField.morseNorm_nonneg _) hyB 2
      show CancelModel.plateau (g p+C.data.γ-bufferEta D hp hq ε/2) (g p+C.data.γ-bufferEta D hp hq ε/4)
        (g q-C.data.ν+bufferEta D hp hq ε/4) (g q-C.data.ν+bufferEta D hp hq ε/2)
        (g ((D.chart p hp).χ ((D.chart p hp).χ.symm x))) = 1
      rw [hlev]
      apply CancelModel.plateau_eq_one
      · linarith
      · linarith
      · rw [hA2, hγ] at *; linarith
      · rw [hB2, hγ] at *; linarith
    have htw : k.middle.β' ((D.chart p hp).χ ((D.chart p hp).χ.symm x))*
        k.middle.ψ' ((D.chart p hp).χ ((D.chart p hp).χ.symm x))≠0 := by
      rw [hψ', mul_one]
      exact hβ'pos.ne'
    -- CP1's zero clause now forces ζ = 0
    have hζ0 : k.middle.ζ ((D.chart p hp).χ ((D.chart p hp).χ.symm x)) = 0 := by
      rcases (hzero h0).2 with h | ⟨-, h⟩
      · split_ifs at h with h'
        · exact absurd h htw
        · exact absurd hT h'
      · exact h
    -- ζ = 0 in the actual oriented tube puts the coordinate on the positive axis
    have hlo : C.data.lo = g p+C.data.γ-bufferEta D hp hq ε := by rw [C.lo_eq, C.gamma_eq]
    have hhi : C.data.hi = g q-C.data.ν+bufferEta D hp hq ε := by rw [C.hi_eq, C.nu_eq]
    have hT' : (D.chart p hp).χ ((D.chart p hp).χ.symm x)∈C.data.orientedTube C.σ := by
      unfold CancelAxisTube.AxisData.orientedTube
      rw [hlo, hhi]
      exact hT
    have hreg' : g ⁻¹' Ioo C.data.lo C.data.hi⊆F.regularFlowDomain (g q-C.data.ν) := by
      rw [hlo, hhi]
      exact k.middle.hreg
    have hπ := PBallNonzero.pb_pi_of_zeta_zero F hp hq hg C.data C.sigma_forward hreg'
      k.middle.hc₂ab hT' hζ0
    have hyrm : morseNorm 5 ((D.chart p hp).χ.symm x)<D.rm p hp := hyB.trans_lt C.data.right
    have hax := PBallNonzero.pb_axis_of_pi F hp hq C.data hyrm hy0 hπ
    rw [← C.e₁_eq] at hax
    exact hax
  · -- second Lyapunov: the axial coordinate strictly increases on the positive axis
    rintro x ⟨hx, hR⟩
    have hy := pae_inverse_mem C K hx
    have hc := PChartFlowRates.coordinate_rate k Φ hΦ x 0 (by
      rw [Φ.map_zero_apply]
      exact hball hx)
    rw [Φ.map_zero_apply] at hc
    have hd := (CancelModel.hasFDerivAt_axial C.e₁ ((D.chart p hp).χ.symm (Φ 0 x))).comp_hasDerivAt 0 hc
    have hd' : HasDerivAt (fun t => CancelModel.axial C.e₁ ((D.chart p hp).χ.symm (Φ t x)))
        (CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity k ((D.chart p hp).χ.symm x))) 0 := by
      refine hd.congr_deriv ?_
      rw [CancelModel.dotL_apply, CancelModel.axial, CancelModel.dot_comm]
    have hpos := PAxisPositiveVelocity.axial_velocity_positive_of_axis D F hg hp hq hε hchart hlt C K
      hy.2.1 hR
    exact ⟨_, hpos, hd'⟩

#print axioms nativePAxialAnnulusExitTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.NativePAxialAnnulusExitTargets
