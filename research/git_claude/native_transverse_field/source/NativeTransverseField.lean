import NativeTransverseFieldTarget
import NativeTransverseVelocity

/-!
# CL-NATIVE-TRANSVERSE-FIELD: the actual native level deformation and transverse field

Root dispatch `391ad82fc`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelTransverse.lean:293-737`
(`openChartTube`, `w`, `ζ`, `lev`, `levelDeformation`, `transverseField`, and their smoothness, differential and zero
identities). It works on the actual native `D`/`F`/chart and does NOT use the reference `IndexZeroCancellingPair` or
`D.flow`.

**Inputs.** The only band input is the honest raw `g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂`, with `c₂ = g q − ν`.
From it:
- every band point avoids every closed small ball (time `0` of its regular orbit);
- every band point lies in `(a, b)`;
- the level `c₂` therefore misses every small ball, which is `F.π_flow`'s premise.

**Proof.**
- **Interiority.** It is proved, not assumed: `F.π c₂ x` lies in the `q` chart ball, which is interior by Codex's
  `NormalChartInterior.morseNormalChart_ball_interior`, and interiority moves along the actual flow
  (`F.flow_interior_iff`).
- **Smoothness of `Z`.** The section `x ↦ ⟨x, Z x⟩` is smooth by the native interior-point velocity lemma
  `TransverseVelocity.contMDiffAt_velocity_of_isInteriorPoint`. That lemma replaces the reference's `Boundaryless`
  argument.

The final check proves EXACTLY root's `NativeTransverseFieldTargets.nativeTransverseFieldTarget`.

Not done here: the cone/radius control and the full compact cancellation field, DS184's buffers and margins, and the
0/1 cancellation. Not claimed: Whitney/DET, a global product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.TransverseField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets TransverseVelocity
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {q : CappedCylinder (U:Set P)} (hq : q ∈ crit)

/-! ## The band: consequences of the honest regular-domain input -/

theorem band_not_mem_closedSmallBall {lo hi c₂ : ℝ}
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) {y : CappedCylinder (U:Set P)}
    (hy : g y ∈ Ioo lo hi) (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) :
    y ∉ D.closedSmallBall r hr := by
  have h := (hreg hy).2 0 left_mem_uIcc r hr
  rwa [F.flow_zero] at h

theorem smallBall_level_ne {lo hi c₂ : ℝ} (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂)
    (hc₂ : c₂ ∈ Ioo lo hi) : ∀ r hr, ∀ y ∈ D.smallBall r hr, g y ≠ c₂ :=
  fun r hr y hy h => band_not_mem_closedSmallBall F hreg (by rw [h]; exact hc₂) r hr
    (D.smallBall_subset_closedSmallBall r hr hy)

/-! ## The tube, its interiority and the coordinates `w`, `ζ` -/

theorem isOpen_tube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (lo hi c₂ : ℝ) :
    IsOpen (nativeTransverseTube F hq lo hi c₂) :=
  (isOpen_Ioo.preimage hg.continuous).inter
    ((D.isOpen_modelBall q hq).preimage (F.continuous_π hg c₂))

theorem tube_interior {lo hi c₂ : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) : nativeModel.IsInteriorPoint x := by
  have h1 : nativeModel.IsInteriorPoint (F.π c₂ x) :=
    NormalChartInterior.morseNormalChart_ball_interior (D.chart q hq)
      (D.modelBall_subset_image_ball q hq hx.2)
  exact (F.flow_interior_iff x (g x - c₂)).mp h1

theorem tube_five_interior {lo hi c₂ : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) : fiveModel.IsInteriorPoint x := by
  let e : CappedCylinder (U:Set P) ≃ₘ^∞⟮nativeModel,fiveModel⟯ CappedCylinder (U:Set P) :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel (CappedCylinder (U:Set P))
      fiveCoordinates
  have hInt : nativeModel.IsInteriorPoint x ↔ fiveModel.IsInteriorPoint x :=
    (e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)
  exact hInt.mp (tube_interior F hq hx)

theorem tube_w_spec {lo hi c₂ : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    morseNorm 5 (nativeTransverseCoordinates F hq c₂ x) < D.rm q hq ∧
      (D.chart q hq).χ (nativeTransverseCoordinates F hq c₂ x) = F.π c₂ x := by
  obtain ⟨y, hy, hyx⟩ := hx.2
  have hy' : morseNorm 5 y < D.rm q hq := hy
  have hw : nativeTransverseCoordinates F hq c₂ x = y := by
    unfold nativeTransverseCoordinates
    rw [← hyx, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (hy'.le.trans (D.hrm q hq).2))]
  refine ⟨by rw [hw]; exact hy', ?_⟩
  rw [hw, hyx]

theorem nf_w (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ : ℝ}
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    morseNormalForm (D.chart q hq).hk (g q) (nativeTransverseCoordinates F hq c₂ x) = c₂ := by
  obtain ⟨hlt, hχ⟩ := tube_w_spec F hq hx
  rw [← (D.chart q hq).hnorm _ (hlt.le.trans (D.hrm q hq).2), hχ,
    F.f_π hg ⟨hc₂ab.1.le, hc₂ab.2.le⟩ (hreg hx.1)]

theorem normSq_negPart_w (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ}
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    ‖negPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x)‖ ^ 2 =
      ‖posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x)‖ ^ 2 + 2 * ν := by
  have h := nf_w F hq hg hreg hc₂ab hx
  rw [morseNormalForm_split] at h
  linarith

theorem contMDiffOn_w (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (lo hi c₂ : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,Fin 5→ℝ) ∞ (nativeTransverseCoordinates F hq c₂)
      (nativeTransverseTube F hq lo hi c₂) :=
  (D.chart q hq).hχsymm.comp (F.contMDiff_π hg c₂).contMDiffOn fun _ hx =>
    D.modelBall_subset_image_ball q hq hx.2

theorem contMDiffOn_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (lo hi c₂ : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ∞
      (nativeTransverseZeta F hq c₂) (nativeTransverseTube F hq lo hi c₂) :=
  (ModelField.posPartL (D.chart q hq).hk).contMDiff.comp_contMDiffOn (contMDiffOn_w F hq hg lo hi c₂)

theorem mdifferentiableAt_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ : ℝ}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    MDifferentiableAt fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
      (nativeTransverseZeta F hq c₂) x :=
  ((contMDiffOn_ζ F hq hg lo hi c₂).contMDiffAt
    ((isOpen_tube F hq hg lo hi c₂).mem_nhds hx)).mdifferentiableAt (by simp)

/-! ## The explicit level-preserving lift (reference `lev`) -/

theorem negPart_lev {ν : ℝ} (r : ℝ) (y : Fin 5 → ℝ) :
    negPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r y) =
      (Real.sqrt (Real.exp (-2*r)*‖posPart (D.chart q hq).hk y‖^2+2*ν) /
        Real.sqrt (‖posPart (D.chart q hq).hk y‖^2+2*ν)) • negPart (D.chart q hq).hk y :=
  ModelField.negPart_recombine _ _ _

theorem posPart_lev {ν : ℝ} (r : ℝ) (y : Fin 5 → ℝ) :
    posPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r y) =
      Real.exp (-r) • posPart (D.chart q hq).hk y :=
  ModelField.posPart_recombine _ _ _

theorem lev_zero {ν : ℝ} (hν : 0 < ν) (y : Fin 5 → ℝ) :
    nativeTransverseLevelLift (D:=D) hq ν 0 y = y := by
  unfold nativeTransverseLevelLift
  have hpos : 0 < ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν := by positivity
  rw [mul_zero, Real.exp_zero, one_mul, neg_zero, Real.exp_zero, one_smul,
    div_self (Real.sqrt_ne_zero'.2 hpos), one_smul, recombine_decompose]

theorem lev_of_posPart_eq_zero {ν : ℝ} (hν : 0 < ν) {y : Fin 5 → ℝ}
    (hv : posPart (D.chart q hq).hk y = 0) (r : ℝ) :
    nativeTransverseLevelLift (D:=D) hq ν r y = y := by
  unfold nativeTransverseLevelLift
  have h0 : ‖posPart (D.chart q hq).hk y‖ ^ 2 = 0 := by rw [hv, norm_zero]; ring
  have hne : Real.sqrt (‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (by positivity)
  have hnum : Real.sqrt (Real.exp (-2 * r) * ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν) =
      Real.sqrt (‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν) := by
    rw [h0, mul_zero]
  rw [hnum, div_self hne, one_smul, hv, smul_zero]
  conv_rhs => rw [← recombine_decompose (D.chart q hq).hk y, hv]

theorem normSq_negPart_lev {ν : ℝ} (hν : 0 < ν) {y : Fin 5 → ℝ}
    (hy : ‖negPart (D.chart q hq).hk y‖ ^ 2 = ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν) (r : ℝ) :
    ‖negPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r y)‖ ^ 2 =
      ‖posPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r y)‖ ^ 2 + 2 * ν := by
  rw [negPart_lev, posPart_lev, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, div_pow, hy]
  have h1 : 0 ≤ Real.exp (-2 * r) * ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν := by positivity
  have h2 : 0 < ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν := by positivity
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2.le, div_mul_cancel₀ _ h2.ne', ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem nf_lev {c₂ ν : ℝ} (hν : 0 < ν) (hc₂ : c₂ = g q - ν) {y : Fin 5 → ℝ}
    (hy : ‖negPart (D.chart q hq).hk y‖ ^ 2 = ‖posPart (D.chart q hq).hk y‖ ^ 2 + 2 * ν) (r : ℝ) :
    morseNormalForm (D.chart q hq).hk (g q) (nativeTransverseLevelLift (D:=D) hq ν r y) = c₂ := by
  rw [morseNormalForm_split, normSq_negPart_lev hq hν hy r, hc₂]
  ring

theorem contDiff_lev {ν : ℝ} (hν : 0 < ν) :
    ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => nativeTransverseLevelLift (D:=D) hq ν z.1 z.2) := by
  have hv : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => posPart (D.chart q hq).hk z.2) :=
    (ModelField.posPartL (D.chart q hq).hk).contDiff.comp contDiff_snd
  have hu : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => negPart (D.chart q hq).hk z.2) :=
    (ModelField.negPartL (D.chart q hq).hk).contDiff.comp contDiff_snd
  have hnsq : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => ‖posPart (D.chart q hq).hk z.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hv
  have hexp : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => Real.exp (-2 * z.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hexp' : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => Real.exp (-z.1)) :=
    Real.contDiff_exp.comp contDiff_fst.neg
  have hnum : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) =>
      Real.sqrt (Real.exp (-2 * z.1) * ‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν)) :=
    ((hexp.mul hnsq).add contDiff_const).sqrt fun z => by positivity
  have hden : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) =>
      Real.sqrt (‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν)) :=
    (hnsq.add contDiff_const).sqrt fun z => by positivity
  have hquot : ContDiff ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) =>
      Real.sqrt (Real.exp (-2 * z.1) * ‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν) /
        Real.sqrt (‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν)) :=
    hnum.div hden fun z => Real.sqrt_ne_zero'.2 (by positivity)
  have : (fun z : ℝ × (Fin 5 → ℝ) => nativeTransverseLevelLift (D:=D) hq ν z.1 z.2) = fun z =>
      ModelField.recombineL (D.chart q hq).hk
        ((Real.sqrt (Real.exp (-2 * z.1) * ‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν) /
          Real.sqrt (‖posPart (D.chart q hq).hk z.2‖ ^ 2 + 2 * ν)) • negPart (D.chart q hq).hk z.2,
          Real.exp (-z.1) • posPart (D.chart q hq).hk z.2) := by
    funext z
    rw [ModelField.recombineL_apply]
    rfl
  rw [this]
  exact (ModelField.recombineL (D.chart q hq).hk).contDiff.comp
    ((hquot.smul hu).prodMk (hexp'.smul hv))

/-! ## The level deformation `G` and its domain `Ω` -/

theorem G_zero {lo hi c₂ ν : ℝ} (hν : 0 < ν) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) : nativeLevelDeformation F hq c₂ ν 0 x = x := by
  unfold nativeLevelDeformation
  rw [lev_zero hq hν, (tube_w_spec F hq hx).2]
  unfold RelativeGradientFlow.π
  rw [F.add, show g x - c₂ + (c₂ - g x) = 0 by ring, F.flow_zero]

theorem continuousOn_lev_w (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun z : ℝ × CappedCylinder (U:Set P) =>
      nativeTransverseLevelLift (D:=D) hq ν z.1 (nativeTransverseCoordinates F hq c₂ z.2))
      {z | z.2 ∈ nativeTransverseTube F hq lo hi c₂} := by
  have h1 : ContinuousOn (fun z : ℝ × CappedCylinder (U:Set P) =>
      (z.1, nativeTransverseCoordinates F hq c₂ z.2)) {z | z.2 ∈ nativeTransverseTube F hq lo hi c₂} :=
    continuousOn_fst.prodMk ((contMDiffOn_w F hq hg lo hi c₂).continuousOn.comp continuousOn_snd
      fun z hz => hz)
  exact (contDiff_lev hq hν).continuous.comp_continuousOn h1

theorem isOpen_Ω (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν) :
    IsOpen (nativeLevelDeformationDomain F hq lo hi c₂ ν) := by
  have h1 : IsOpen {z : ℝ × CappedCylinder (U:Set P) | z.2 ∈ nativeTransverseTube F hq lo hi c₂} :=
    (isOpen_tube F hq hg lo hi c₂).preimage continuous_snd
  exact (continuousOn_lev_w F hq hg hν).isOpen_inter_preimage h1 (isOpen_morseNorm_lt _)

theorem mem_Ω {lo hi c₂ ν : ℝ} (hν : 0 < ν) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) : ((0:ℝ), x) ∈ nativeLevelDeformationDomain F hq lo hi c₂ ν := by
  refine ⟨hx, ?_⟩
  change morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν 0 (nativeTransverseCoordinates F hq c₂ x)) <
    D.rm q hq
  rw [lev_zero hq hν]
  exact (tube_w_spec F hq hx).1

theorem contMDiffOn_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
      (fun z : ℝ × CappedCylinder (U:Set P) => nativeLevelDeformation F hq c₂ ν z.1 z.2)
      (nativeLevelDeformationDomain F hq lo hi c₂ ν) := by
  have hw : ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) 𝓘(ℝ, ℝ × (Fin 5 → ℝ)) ∞
      (fun z : ℝ × CappedCylinder (U:Set P) => (z.1, nativeTransverseCoordinates F hq c₂ z.2))
      (nativeLevelDeformationDomain F hq lo hi c₂ ν) :=
    contMDiffOn_fst.prodMk_space ((contMDiffOn_w F hq hg lo hi c₂).comp contMDiffOn_snd fun z hz => hz.1)
  have hlev : ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) 𝓘(ℝ, Fin 5 → ℝ) ∞
      (fun z : ℝ × CappedCylinder (U:Set P) =>
        nativeTransverseLevelLift (D:=D) hq ν z.1 (nativeTransverseCoordinates F hq c₂ z.2))
      (nativeLevelDeformationDomain F hq lo hi c₂ ν) :=
    (contDiff_lev hq hν).contMDiff.comp_contMDiffOn hw
  have hχ : ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
      (fun z : ℝ × CappedCylinder (U:Set P) => (D.chart q hq).χ
        (nativeTransverseLevelLift (D:=D) hq ν z.1 (nativeTransverseCoordinates F hq c₂ z.2)))
      (nativeLevelDeformationDomain F hq lo hi c₂ ν) :=
    (D.chart q hq).hχ.comp hlev fun z hz =>
      mem_ball_of_morseNorm_lt (hz.2.trans (D.rm_lt_R' q hq))
  have hpair : ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) (𝓘(ℝ,ℝ).prod fiveModel) ∞
      (fun z : ℝ × CappedCylinder (U:Set P) => (c₂ - g z.2, (D.chart q hq).χ
        (nativeTransverseLevelLift (D:=D) hq ν z.1 (nativeTransverseCoordinates F hq c₂ z.2))))
      (nativeLevelDeformationDomain F hq lo hi c₂ ν) :=
    ((contMDiff_const.sub (hg.comp contMDiff_snd)).contMDiffOn).prodMk hχ
  exact F.smooth.comp_contMDiffOn hpair

/-! ## Local level preservation and `ζ` contraction -/

theorem eventually_lev_mem {lo hi c₂ ν : ℝ} (hν : 0 < ν) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    ∀ᶠ r in 𝓝 (0 : ℝ), morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x)) < D.rm q hq := by
  have hc : Continuous (fun r : ℝ =>
      nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) :=
    (contDiff_lev hq hν).continuous.comp (continuous_id.prodMk continuous_const)
  exact (hc.continuousAt (x := 0)).preimage_mem_nhds
    ((isOpen_morseNorm_lt (D.rm q hq)).mem_nhds (by
      change morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν 0
        (nativeTransverseCoordinates F hq c₂ x)) < D.rm q hq
      rw [lev_zero hq hν]; exact (tube_w_spec F hq hx).1))

theorem g_chart_lev (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) <
      D.rm q hq) :
    g ((D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x))) =
      c₂ := by
  rw [(D.chart q hq).hnorm _ (hr.le.trans (D.hrm q hq).2),
    nf_lev hq hν hc₂ (normSq_negPart_w F hq hg hc₂ hreg hc₂ab hx) r]

theorem g_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) <
      D.rm q hq) :
    g (nativeLevelDeformation F hq c₂ ν r x) = g x := by
  unfold nativeLevelDeformation
  have hfy := g_chart_lev F hq hg hν hc₂ hreg hc₂ab hx hr
  have hxab : g x ∈ Ioo a b := (hreg hx.1).1
  have h := F.f_flow_eq_sub_of_levels hg
    (x := (D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)))
    (T := c₂ - g x)
    (by rw [hfy]; exact ⟨hc₂ab.1.le, hc₂ab.2.le⟩)
    (by rw [hfy, sub_sub_cancel]; exact ⟨hxab.1.le, hxab.2.le⟩)
    (by
      intro y hy r' hr' hmem
      rw [hfy, sub_sub_cancel] at hy
      have hyI : g y ∈ Ioo lo hi := (Set.ordConnected_Ioo.uIcc_subset hc₂lh hx.1) hy
      exact band_not_mem_closedSmallBall F hreg hyI r' hr'
        (D.smallBall_subset_closedSmallBall r' hr' hmem))
    _ right_mem_uIcc
  rw [h, hfy]; ring

theorem π_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) <
      D.rm q hq) :
    F.π c₂ (nativeLevelDeformation F hq c₂ ν r x) =
      (D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) := by
  have hfy := g_chart_lev F hq hg hν hc₂ hreg hc₂ab hx hr
  have hyreg : (D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x)) ∈ F.regularFlowDomain c₂ :=
    hreg (by rw [mem_preimage, hfy]; exact hc₂lh)
  have hGreg : nativeLevelDeformation F hq c₂ ν r x ∈ F.regularFlowDomain c₂ :=
    hreg (by rw [mem_preimage, g_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr]; exact hx.1)
  have h := F.π_flow hg ⟨hc₂ab.1.le, hc₂ab.2.le⟩ (smallBall_level_ne F hreg hc₂lh) hyreg
    (s := c₂ - g x) hGreg
  unfold nativeLevelDeformation
  rw [h]
  exact F.π_eq_self_of_level hfy

theorem G_mem_tube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) <
      D.rm q hq) :
    nativeLevelDeformation F hq c₂ ν r x ∈ nativeTransverseTube F hq lo hi c₂ := by
  refine ⟨?_, ?_⟩
  · change g (nativeLevelDeformation F hq c₂ ν r x) ∈ Ioo lo hi
    rw [g_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr]; exact hx.1
  · change F.π c₂ (nativeLevelDeformation F hq c₂ ν r x) ∈
      (D.chart q hq).χ '' {y | morseNorm 5 y < D.rm q hq}
    rw [π_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr]
    exact ⟨_, hr, rfl⟩

theorem ζ_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)) <
      D.rm q hq) :
    nativeTransverseZeta F hq c₂ (nativeLevelDeformation F hq c₂ ν r x) =
      Real.exp (-r) • nativeTransverseZeta F hq c₂ x := by
  have hw : nativeTransverseCoordinates F hq c₂ (nativeLevelDeformation F hq c₂ ν r x) =
      nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x) := by
    change (D.chart q hq).χ.symm (F.π c₂ (nativeLevelDeformation F hq c₂ ν r x)) = _
    rw [π_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr,
      (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _ (hr.le.trans (D.hrm q hq).2))]
  change posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂
    (nativeLevelDeformation F hq c₂ ν r x)) = _
  rw [hw, posPart_lev]
  rfl

theorem eventually_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    ∀ᶠ r in 𝓝 (0:ℝ), nativeLevelDeformation F hq c₂ ν r x ∈ nativeTransverseTube F hq lo hi c₂ ∧
      g (nativeLevelDeformation F hq c₂ ν r x) = g x ∧
      nativeTransverseZeta F hq c₂ (nativeLevelDeformation F hq c₂ ν r x) =
        Real.exp (-r) • nativeTransverseZeta F hq c₂ x := by
  filter_upwards [eventually_lev_mem F hq hν hx] with r hr
  exact ⟨G_mem_tube F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr, g_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr,
    ζ_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr⟩

/-! ## The transverse field `Z`: smoothness, differential identities, zero set -/

theorem contMDiffOn_Z (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν) :
    ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x, nativeTransverseField F hq c₂ ν x⟩ :
        TangentBundle fiveModel (CappedCylinder (U:Set P))))
      (nativeTransverseTube F hq lo hi c₂) := fun _ hx =>
  (contMDiffAt_velocity_of_isInteriorPoint (Z := nativeTransverseField F hq c₂ ν)
    (isOpen_Ω F hq hg hν) (contMDiffOn_G F hq hg hν) (isOpen_tube F hq hg lo hi c₂)
    (fun _ hx => mem_Ω F hq hν hx) (fun _ hx => G_zero F hq hν hx) (fun _ _ => rfl) hx
    (tube_five_interior F hq hx)).contMDiffWithinAt

theorem mdifferentiableAt_G_curve (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    MDifferentiableAt 𝓘(ℝ, ℝ) fiveModel (fun r => nativeLevelDeformation F hq c₂ ν r x) 0 := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod fiveModel) fiveModel ∞
      (fun z : ℝ × CappedCylinder (U:Set P) => nativeLevelDeformation F hq c₂ ν z.1 z.2) (0, x) :=
    (contMDiffOn_G (lo := lo) (hi := hi) F hq hg hν).contMDiffAt
      ((isOpen_Ω F hq hg hν).mem_nhds (mem_Ω F hq hν hx))
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod fiveModel) ∞ (fun r : ℝ => (r, x)) 0 :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact (h1.comp 0 h2).mdifferentiableAt (by simp)

theorem hasDerivAt_G (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : CappedCylinder (U:Set P) → E}
    (hφ : MDifferentiableAt fiveModel 𝓘(ℝ, E) φ x) :
    HasDerivAt (fun r => φ (nativeLevelDeformation F hq c₂ ν r x))
      ((NormedSpace.fromTangentSpace (φ x))
        (mfderiv fiveModel 𝓘(ℝ, E) φ x (nativeTransverseField F hq c₂ ν x))) 0 := by
  have key : ∀ y, nativeLevelDeformation F hq c₂ ν 0 x = y → MDifferentiableAt fiveModel 𝓘(ℝ, E) φ y →
      HasDerivAt (fun r => φ (nativeLevelDeformation F hq c₂ ν r x))
        ((NormedSpace.fromTangentSpace (φ y))
          (mfderiv fiveModel 𝓘(ℝ, E) φ y (mfderiv 𝓘(ℝ, ℝ) fiveModel
            (fun r => nativeLevelDeformation F hq c₂ ν r x) 0 (unitTangent 0)))) 0 := by
    rintro y rfl hφ'
    exact hasDerivAt_comp_curve' (mdifferentiableAt_G_curve F hq hg hν hx) hφ'
  exact key x (G_zero F hq hν hx) hφ

theorem df_Z (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    dfV fiveModel g (nativeTransverseField F hq c₂ ν) x = 0 := by
  have h1 := hasDerivAt_G F hq hg hν hx ((hg x).mdifferentiableAt (by simp))
  have h2 : HasDerivAt (fun r => g (nativeLevelDeformation F hq c₂ ν r x)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (g x)).congr_of_eventuallyEq
      ((eventually_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx).mono fun r hr => hr.2.1)
  exact h1.unique h2

theorem dζ_Z (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    (NormedSpace.fromTangentSpace (nativeTransverseZeta F hq c₂ x))
      (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (nativeTransverseZeta F hq c₂) x
        (nativeTransverseField F hq c₂ ν x)) = -nativeTransverseZeta F hq c₂ x := by
  have h1 := hasDerivAt_G F hq hg hν hx (mdifferentiableAt_ζ F hq hg hx)
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-r) • nativeTransverseZeta F hq c₂ x)
      ((Real.exp (-0) * -1) • nativeTransverseZeta F hq c₂ x) 0 :=
    ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).smul_const _
  rw [neg_zero, Real.exp_zero, one_mul, neg_one_smul] at h2
  have h3 : HasDerivAt (fun r => nativeTransverseZeta F hq c₂ (nativeLevelDeformation F hq c₂ ν r x))
      (-nativeTransverseZeta F hq c₂ x) 0 :=
    h2.congr_of_eventuallyEq ((eventually_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx).mono fun r hr => hr.2.2)
  exact h1.unique h3

/-- Actual-flow invariance of `ζ` on the tube (via `F.π_flow`; its level premise is derived). -/
theorem ζ_flow (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ : ℝ}
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b) (hc₂lh : c₂ ∈ Ioo lo hi)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) {s : ℝ}
    (hs : F.flow s x ∈ nativeTransverseTube F hq lo hi c₂) :
    nativeTransverseZeta F hq c₂ (F.flow s x) = nativeTransverseZeta F hq c₂ x := by
  unfold nativeTransverseZeta nativeTransverseCoordinates
  rw [F.π_flow hg ⟨hc₂ab.1.le, hc₂ab.2.le⟩ (smallBall_level_ne F hreg hc₂lh) (hreg hx.1) (hreg hs.1)]

theorem dζ_V (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ : ℝ}
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b) (hc₂lh : c₂ ∈ Ioo lo hi)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    (NormedSpace.fromTangentSpace (nativeTransverseZeta F hq c₂ x))
      (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (nativeTransverseZeta F hq c₂) x
        (D.V x)) = 0 := by
  have key : ∀ y, F.flow 0 x = y →
      MDifferentiableAt fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
        (nativeTransverseZeta F hq c₂) y →
      HasDerivAt (fun t => nativeTransverseZeta F hq c₂ (F.flow t x))
        ((NormedSpace.fromTangentSpace (nativeTransverseZeta F hq c₂ y))
          (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (nativeTransverseZeta F hq c₂) y
            (D.V y))) 0 := by
    rintro y rfl hy
    exact hasDerivAt_comp_integralCurve' (F.integral x) hy
  have h1 := key x (F.flow_zero x) (mdifferentiableAt_ζ F hq hg hx)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), nativeTransverseZeta F hq c₂ (F.flow t x) = nativeTransverseZeta F hq c₂ x := by
    have hmem : {t : ℝ | F.flow t x ∈ nativeTransverseTube F hq lo hi c₂} ∈ 𝓝 (0 : ℝ) :=
      (F.continuous_flow_curve x).continuousAt.preimage_mem_nhds
        ((isOpen_tube F hq hg lo hi c₂).mem_nhds (by rw [F.flow_zero]; exact hx))
    filter_upwards [hmem] with t ht using ζ_flow F hq hg hreg hc₂ab hc₂lh hx ht
  have h2 : HasDerivAt (fun t => nativeTransverseZeta F hq c₂ (F.flow t x)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (nativeTransverseZeta F hq c₂ x)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem Z_eq_zero_iff (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hc₂lh : c₂ ∈ Ioo lo hi) {x : CappedCylinder (U:Set P)} (hx : x ∈ nativeTransverseTube F hq lo hi c₂) :
    nativeTransverseField F hq c₂ ν x = 0 ↔ nativeTransverseZeta F hq c₂ x = 0 := by
  constructor
  · intro h
    have := dζ_Z F hq hg hν hc₂ hreg hc₂ab hc₂lh hx
    rw [h, map_zero, map_zero] at this
    exact neg_eq_zero.1 this.symm
  · intro h
    have hconst : (fun r => nativeLevelDeformation F hq c₂ ν r x) = fun _ => x := by
      funext r
      unfold nativeLevelDeformation
      rw [lev_of_posPart_eq_zero hq hν h r, (tube_w_spec F hq hx).2]
      unfold RelativeGradientFlow.π
      rw [F.add, show g x - c₂ + (c₂ - g x) = 0 by ring, F.flow_zero]
    change mfderiv 𝓘(ℝ, ℝ) fiveModel (fun r => nativeLevelDeformation F hq c₂ ν r x) 0 (1 : ℝ) = 0
    rw [hconst, mfderiv_const]
    rfl

/-! ## The exact target -/

/-- The actual transverse deformation and field prove EXACTLY root's
`NativeTransverseFieldTargets.nativeTransverseFieldTarget`. -/
theorem nativeTransverseFieldTarget_holds :
    NativeTransverseFieldTargets.nativeTransverseFieldTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) := by
  unfold NativeTransverseFieldTargets.nativeTransverseFieldTarget
  intro p q D F hg hq _hk ν lo hi hν hc₂ab hlohi hreg
  have hc₂lh : g q - ν ∈ Ioo lo hi := ⟨hlohi.1, hlohi.2⟩
  exact ⟨isOpen_tube F hq hg lo hi _, fun _ hx => tube_interior F hq hx, contMDiffOn_w F hq hg lo hi _,
    contMDiffOn_ζ F hq hg lo hi _, isOpen_Ω F hq hg hν, fun _ hx => ⟨mem_Ω F hq hν hx, G_zero F hq hν hx⟩,
    contMDiffOn_G F hq hg hν, contMDiffOn_Z F hq hg hν,
    fun _ hx => ⟨eventually_G F hq hg hν rfl hreg hc₂ab hc₂lh hx, df_Z F hq hg hν rfl hreg hc₂ab hc₂lh hx,
      dζ_Z F hq hg hν rfl hreg hc₂ab hc₂lh hx, dζ_V F hq hg hreg hc₂ab hc₂lh hx,
      Z_eq_zero_iff F hq hg hν rfl hreg hc₂ab hc₂lh hx⟩,
    fun _ hx _ hs => ζ_flow F hq hg hreg hc₂ab hc₂lh hx hs⟩

end Poincare4D.NativeRelativeCriticalSwap.TransverseField
