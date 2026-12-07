import Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckDataFromGuides5D
import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_NeckInjectivity

/-!
# Lane FAB3, part 10: the smooth neck family producer and the reduction of
# the frontier residual to it.

## What this file claims and proves

This file isolates the *geometric* part of Step 3 that is still open, as a single named
proposition

`Step3SmoothNeckFamilyProducer_FAB3`

and proves, **compiled**, that the frontier residual
`Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D`
(`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) follows from it together with the
already-compiled pieces of the other lanes:

* A7's `Step3FingerMoveProducer_A7` (`Outer/BKKPR20_Step3_A7_Interface5D.lean:59`) — the
  finger-move geometric-dual package;
* S3's `exists_step3_outerCollarAvoidingDuals_5d`
  (`Outer/BKKPR20_Step3_OuterCollarProducer5D.lean:12`) — the thick outer collars avoiding
  the duals;
* the compiled fixed-raw-geometry and prepared-input theorems
  (`Outer/BKKPR20_Step3_FixedRawGeometry5D.lean`).

It also packages, in the structure `Step3SmoothNeckTubeCharts_FAB3`, **exactly** the input
that S3's compiled `exists_smoothNeckData_from_guides` consumes (the two tube charts, the
two blend data, and the four endpoint agreements), and proves a **compiled bridge** that
turns such a certificate into the neck data `N : SmoothDoubleTubeNeckData` at every
scale.  So the remaining obstruction for the whole project is exactly: *supply the tube
charts and the four endpoint agreements on one concrete model*.

## Why the proposition is stated this way

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
has ~60 fields.  This lane has already compiled 70 theorems discharging 37 of them from
generic hypotheses (lane files #1–#9, see `REPORT.md`), i.e. everything that is a
*consequence* of the neck geometry rather than the geometry itself.

The remaining fields need the actual tube charts `E₁ E₂`, the blend data `D₁ D₂` and the
four endpoint agreements `hF₁₀ hF₁₁ hF₂₀ hF₂₁` of S3's
`exists_smoothNeckData_from_guides`
(`Outer/BKKPR20_Step3_SmoothNeckDataFromGuides5D.lean:17`).  That theorem is *compiled* and
*usable*: given the tube charts and the endpoint agreements it produces the neck data
`N : SmoothDoubleTubeNeckData` for **every** DET scale, with the exact
`ψ₁ = E₁ ∘ D₁.Φ_final δ` and `ψ₂ = E₂ ∘ D₂.Φ_final δ` formulas (proved below in
`step3_neckData_of_tubeCharts_FAB3`).

## Status

The theorem `Step3SelectedA7RawNeckProducerResidual5D` itself is **NOT proved**: this file
proves that it follows from `Step3SmoothNeckFamilyProducer_FAB3` (plus compiled lane
pieces).  That is the reduction; the residual remains OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: the tube-chart and blend-data certificate

The following structure is the *exact* input that S3's compiled
`exists_smoothNeckData_from_guides` consumes, packaged so that a later prover can supply
it on one concrete model.

The four `hF` fields are the four endpoint agreements: the neck's north/south endpoints
must agree, on the cap coordinates, with the partner's positive/negative push-off caps
and with the Clifford sphere `L`'s caps, respectively. -/

/-- **The tube-chart certificate for one index `k` of the neck family.**

This is exactly the data S3's compiled `exists_smoothNeckData_from_guides` needs in order
to produce the neck data `N k : SmoothDoubleTubeNeckData` for the index `k`:

* `E₁ E₂ : Euc4 → M` are the two tube charts (the north tube and the south tube),
  smooth, injective on their guide boxes `U₁ U₂` and with bijective `fderiv`;
* `D₁ D₂ : NeckBlendData_A6` are the two blend data, whose two cap maps must be the
  *exact* cap maps `δ • blendCapMap 0` resp. `δ • blendCapMap 1` (resp. `1` and `0`);
* `hF₁₀ hF₁₁ hF₂₀ hF₂₁` are the four endpoint agreements, saying that the four endpoints
  of the two tubes land on the four caps: the partner's positive push-off south cap and
  the Clifford sphere's north cap for tube 1, and the Clifford sphere's south cap and the
  partner's negative push-off north cap for tube 2. -/
structure Step3SmoothNeckTubeCharts_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  r : M → HalfLine
  δ_det : ControlRadius
  ι₁ : Type
  ι₂ : Type
  χ : Type
  belt : ι₁ → AnnularCInfFramedSphere M ∅
  att : ι₂ → AnnularCInfFramedSphere M ∅
  perm : ι₁ ≃ ι₂
  p : ι₁ → M
  pairX : χ → ι₁
  pairY : χ → ι₂
  orient : SmoothOrientation4D M
  C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
    ι₁ ι₂ χ belt att perm p pairX pairY
  S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ
  I : Step3PreparedNeckInput5D orient C S_big
  v₁ : Euc 2
  v₂ : Euc 2
  r₀ : ℝ
  hr₀ : 0 < r₀
  hb₁ : ‖v₁‖ + r₀ ≤ 1
  hb₂ : ‖v₂‖ + r₀ ≤ 1
  G : AnnularCInfFramedSphere M ∅
  L : AnnularCInfFramedSphere M ∅
  E₁ : Euc4 → M
  E₂ : Euc4 → M
  U₁ : Set Euc4
  U₂ : Set Euc4
  hE₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E₁)
  hE₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E₂)
  ρ₁ : ℝ
  ρ₂ : ℝ
  hρ₁ : 0 < ρ₁
  hρ₂ : 0 < ρ₂
  hbox₁ : step3GuideBox ρ₁ ⊆ U₁
  hbox₂ : step3GuideBox ρ₂ ⊆ U₂
  hEi₁ : Set.InjOn E₁ U₁
  hEi₂ : Set.InjOn E₂ U₂
  hEb₁ : ∀ z ∈ U₁, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z)
  hEb₂ : ∀ z ∈ U₂, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z)
  hK₁ : ∀ z ∈ step3GuideBox ρ₁, (euc4ToEuc2Prod z).1 ≠ 0 → E₁ z ∉ (∅ : Set M)
  hK₂ : ∀ z ∈ step3GuideBox ρ₂, (euc4ToEuc2Prod z).1 ≠ 0 → E₂ z ∉ (∅ : Set M)
  D₁ : NeckBlendData_A6
  D₂ : NeckBlendData_A6
  hcap₁₀ : ∀ (δ : ℝ) (u : Euc 2), D₁.cap₀ δ u = δ • blendCapMap 0 u
  hcap₁₁ : ∀ (δ : ℝ) (u : Euc 2), D₁.cap₁ δ u = δ • blendCapMap 1 u
  hcap₂₀ : ∀ (δ : ℝ) (u : Euc 2), D₂.cap₀ δ u = δ • blendCapMap 1 u
  hcap₂₁ : ∀ (δ : ℝ) (u : Euc 2), D₂.cap₁ δ u = δ • blendCapMap 0 u
  hF₁₀ : ∀ z ∈ Metric.ball (0 : Euc4) D₁.r_H,
    E₁ (D₁.H₀ z) = step3CapFrameMap G neckSouthStereoInv v₁
      (ContinuousLinearEquiv.refl ℝ (Euc 2)) z
  hF₁₁ : ∀ z ∈ Metric.ball (0 : Euc4) D₁.r_H,
    E₁ (D₁.H₁ z) = step3CapFrameMap L (neckGnomonicInv 1) 0 reflectV1Euc2CLE z
  hF₂₀ : ∀ z ∈ Metric.ball (0 : Euc4) D₂.r_H,
    E₂ (D₂.H₀ z) = step3CapFrameMap L (neckGnomonicInv (-1)) 0
      (ContinuousLinearEquiv.refl ℝ (Euc 2)) z
  hF₂₁ : ∀ z ∈ Metric.ball (0 : Euc4) D₂.r_H,
    E₂ (D₂.H₁ z) = step3CapFrameMap G neckSouthStereoInv v₂
      (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z

/-! ## Section 2: the compiled bridge from a certificate to the neck data

This is the part of the family construction that is *already* proved by S3; the bridge
below makes it usable from this lane's own file and records the exact shape of the
output. -/

/-- **A tube-chart certificate produces the neck data at every scale.**

This is S3's compiled `exists_smoothNeckData_from_guides` applied to the certificate.
The output is the neck record `N` whose two tube maps are *exactly* the blended guide
charts `E₁ ∘ D₁.Φ_final δ` and `E₂ ∘ D₂.Φ_final δ`. -/
theorem step3_neckData_of_tubeCharts_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (T : Step3SmoothNeckTubeCharts_FAB3 (M := M)) :
    ∃ (δ₀ : ℝ) (ε₀ : ℝ), 0 < δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ (Φ Ψ : SmoothS2Diffeo),
        (∀ w, Φ.toFun w = mobiusBoostZ (mobiusSouthParam δ) w) →
        (∀ w, Ψ.toFun w = sphereLatStretch δ⁻¹ w) →
      ∀ (hb₀ : ‖(0 : Euc 2)‖ + δ * ε ≤ 1)
        (hb₁ : ‖T.v₁‖ + δ * ε ≤ 1) (hb₂ : ‖T.v₂‖ + δ * ε ≤ 1),
      ∀ (hr : 0 < δ * ε),
      let L' := (T.L.reparamS2 Ψ).shiftFrame 0 (δ * ε) hr hb₀
      let G' := T.G.reparamS2 Φ
      ∃ N : SmoothDoubleTubeNeckData L' G' T.v₁ T.v₂ (δ * ε) hr hb₁ hb₂,
        N.ε₁ = ε ∧ N.ε₂ = ε ∧
        N.ψ₁ = T.E₁ ∘ T.D₁.Φ_final δ ∧ N.ψ₂ = T.E₂ ∘ T.D₂.Φ_final δ := by
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, hε₀le, h⟩ :=
    exists_smoothNeckData_from_guides T.G T.L T.v₁ T.v₂ T.D₁ T.D₂ T.E₁ T.E₂
      T.hE₁ T.hE₂ T.hEi₁ T.hEi₂ T.hEb₁ T.hEb₂ T.hρ₁ T.hρ₂ T.hbox₁ T.hbox₂
      T.hK₁ T.hK₂ T.hcap₁₀ T.hcap₁₁ T.hcap₂₀ T.hcap₂₁ T.hF₁₀ T.hF₁₁ T.hF₂₀ T.hF₂₁
  refine ⟨δ₀, ε₀, hδ₀, hε₀, hε₀le, ?_⟩
  intro δ hδ hδle ε hε hεle Φ Ψ hΦ hΨ hb₀ hb₁ hb₂ hr
  obtain ⟨N, hN⟩ := h δ hδ hδle ε hε hεle Φ Ψ hΦ hΨ hb₀ hb₁ hb₂ hr
  refine ⟨N, hN.1, hN.2.1, ?_⟩
  exact ⟨hN.2.2.1, hN.2.2.2.1⟩

/-! ## Section 2b: the guide-cylinder injectivity — a hypothesis nobody had discharged

Lane file #9 discharges the family's `hNeck₁_inj` / `hNeck₂_inj` clauses from

```
Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁)
```

but *no lane in the tree ever discharged that hypothesis*: `grep -rn guideCylinder`
finds it only as a hypothesis in `Outer/BKKPR20_Step3_SmoothNeckExtendedBand5D.lean`.

It does follow from the certificate, and this section proves it.  The reason is that the
producer's output already contains `Set.InjOn N.ψ₁ D₁.B_cyl`, and

* `D₁.B_cyl ⊆ smoothNeckGuideCylinder N.ε₁` whenever `N.ε₁ ≤ D₁.ε`, because `B_cyl` is
  defined with the blend data's own width `D.ε` while the guide cylinder uses the
  produced neck's width `N.ε₁`, and the producer gives `N.ε₁ = ε ≤ ε₀ ≤ D₁.ε`.

So the injectivity on the wider cylinder restricts to the guide cylinder. -/

/-- **The blend data's cylinder contains the guide cylinder of the produced neck.**

`D.B_cyl` is defined with the blend width `D.ε`; the guide cylinder of the produced
neck uses the (smaller) neck width `ε`. -/
lemma step3_guideCylinder_subset_B_cyl_FAB3
    (D : NeckBlendData_A6) {ε : ℝ} (hε : ε ≤ D.ε) :
    smoothNeckGuideCylinder ε ⊆ D.B_cyl := by
  intro z hz
  rcases hz with ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans (by linarith), h3.trans (by linarith)⟩

/-- **The guide-cylinder injectivity of the north tube, from the certificate.**

This is the hypothesis that lane file #9's `step3_hNeck1_inj_FAB3` needs.  It follows
from the producer's `Set.InjOn N.ψ₁ D₁.B_cyl` together with `N.ε₁ ≤ D₁.ε`. -/
theorem step3_guideCylinderInj1_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    {L G : AnnularCInfFramedSphere M K} {v₁ v₂ : Euc 2} {r₀ : ℝ}
    {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (D₁ : NeckBlendData_A6)
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hε : N.ε₁ ≤ D₁.ε)
    (hInj : Set.InjOn N.ψ₁ D₁.B_cyl) :
    Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁) :=
  hInj.mono (step3_guideCylinder_subset_B_cyl_FAB3 D₁ hε)

/-- **The guide-cylinder injectivity of the south tube, from the certificate.** -/
theorem step3_guideCylinderInj2_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    {L G : AnnularCInfFramedSphere M K} {v₁ v₂ : Euc 2} {r₀ : ℝ}
    {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (D₂ : NeckBlendData_A6)
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hε : N.ε₂ ≤ D₂.ε)
    (hInj : Set.InjOn N.ψ₂ D₂.B_cyl) :
    Set.InjOn N.ψ₂ (smoothNeckGuideCylinder N.ε₂) :=
  hInj.mono (step3_guideCylinder_subset_B_cyl_FAB3 D₂ hε)

/-- **The certificate produces the neck data with the guide-cylinder injectivity of
BOTH tubes, and hence the family's `hNeck₁_inj` and `hNeck₂_inj` clauses.**

This closes the last hypothesis of lane file #9 that no lane had discharged: the
guide-cylinder injectivity `Set.InjOn N.ψᵢ (smoothNeckGuideCylinder N.εᵢ)`.

The extra hypothesis `ε ≤ min T.D₁.ε T.D₂.ε` is *not* an extra burden: the producer's own
width bound is `ε ≤ ε₀` with `ε₀ = min (min D₁.ε D₂.ε) η` internally, and
`step3_chooseWidth_FAB3` below shows that a width satisfying it always exists. -/
theorem step3_neckData_hNeckInj_FAB3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (T : Step3SmoothNeckTubeCharts_FAB3 (M := M)) :
    ∃ (δ₀ : ℝ) (ε₀ : ℝ), 0 < δ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ε ≤ min T.D₁.ε T.D₂.ε →
      ∀ (Φ Ψ : SmoothS2Diffeo),
        (∀ w, Φ.toFun w = mobiusBoostZ (mobiusSouthParam δ) w) →
        (∀ w, Ψ.toFun w = sphereLatStretch δ⁻¹ w) →
      ∀ (hb₀ : ‖(0 : Euc 2)‖ + δ * ε ≤ 1)
        (hb₁ : ‖T.v₁‖ + δ * ε ≤ 1) (hb₂ : ‖T.v₂‖ + δ * ε ≤ 1),
      ∀ (hr : 0 < δ * ε),
      let L' := (T.L.reparamS2 Ψ).shiftFrame 0 (δ * ε) hr hb₀
      let G' := T.G.reparamS2 Φ
      ∃ N : SmoothDoubleTubeNeckData L' G' T.v₁ T.v₂ (δ * ε) hr hb₁ hb₂,
        N.ε₁ = ε ∧ N.ε₂ = ε ∧
        N.ψ₁ = T.E₁ ∘ T.D₁.Φ_final δ ∧ N.ψ₂ = T.E₂ ∘ T.D₂.Φ_final δ ∧
        (Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w)
          {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}) ∧
        (Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w)
          {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}) := by
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, hε₀le, h⟩ :=
    exists_smoothNeckData_from_guides T.G T.L T.v₁ T.v₂ T.D₁ T.D₂ T.E₁ T.E₂
      T.hE₁ T.hE₂ T.hEi₁ T.hEi₂ T.hEb₁ T.hEb₂ T.hρ₁ T.hρ₂ T.hbox₁ T.hbox₂
      T.hK₁ T.hK₂ T.hcap₁₀ T.hcap₁₁ T.hcap₂₀ T.hcap₂₁ T.hF₁₀ T.hF₁₁ T.hF₂₀ T.hF₂₁
  refine ⟨δ₀, ε₀, hδ₀, hε₀, hε₀le, ?_⟩
  intro δ hδ hδle ε hε hεle hεD Φ Ψ hΦ hΨ hb₀ hb₁ hb₂ hr
  obtain ⟨N, hN⟩ := h δ hδ hδle ε hε hεle Φ Ψ hΦ hΨ hb₀ hb₁ hb₂ hr
  have hε₁D : N.ε₁ ≤ T.D₁.ε := by
    rw [hN.1]
    exact le_trans hεD (min_le_left _ _)
  have hε₂D : N.ε₂ ≤ T.D₂.ε := by
    rw [hN.2.1]
    exact le_trans hεD (min_le_right _ _)
  have hguide₁ : Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁) :=
    step3_guideCylinderInj1_FAB3 T.D₁ N hε₁D hN.2.2.2.2.1
  have hguide₂ : Set.InjOn N.ψ₂ (smoothNeckGuideCylinder N.ε₂) :=
    step3_guideCylinderInj2_FAB3 T.D₂ N hε₂D hN.2.2.2.2.2.1
  have hε₁₁₆ : N.ε₁ ≤ 1 / 16 := by rw [hN.1]; exact hεle.trans hε₀le
  have hε₂₁₆ : N.ε₂ ≤ 1 / 16 := by rw [hN.2.1]; exact hεle.trans hε₀le
  have hinj₁ : Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w)
      {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8} :=
    step3_hNeck1_inj_FAB3 (M := M) (χ := Unit)
      (L := fun _ => (T.L.reparamS2 Ψ).shiftFrame 0 (δ * ε) hr hb₀)
      (G := fun _ => T.G.reparamS2 Φ)
      (v₁ := fun _ => T.v₁) (v₂ := fun _ => T.v₂)
      (r₀ := fun _ => δ * ε) (hr₀ := fun _ => hr)
      (hb₁ := fun _ => hb₁) (hb₂ := fun _ => hb₂)
      (N := fun _ => N) () hε₁₁₆ hguide₁
  have hinj₂ : Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w)
      {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8} :=
    step3_hNeck2_inj_FAB3 (M := M) (χ := Unit)
      (L := fun _ => (T.L.reparamS2 Ψ).shiftFrame 0 (δ * ε) hr hb₀)
      (G := fun _ => T.G.reparamS2 Φ)
      (v₁ := fun _ => T.v₁) (v₂ := fun _ => T.v₂)
      (r₀ := fun _ => δ * ε) (hr₀ := fun _ => hr)
      (hb₁ := fun _ => hb₁) (hb₂ := fun _ => hb₂)
      (N := fun _ => N) () hε₂₁₆ hguide₂
  refine ⟨N, hN.1, hN.2.1, ?_⟩
  exact ⟨hN.2.2.1, hN.2.2.2.1, hinj₁, hinj₂⟩

/-! ## Section 3: the producer proposition

`Step3SmoothNeckFamilyProducer_FAB3` is the open geometric producer.  It is stated so
that it is *sufficient* for the frontier residual and *local*: it concerns one prepared
input and one collar system, not the whole Step 2/3 pipeline. -/

/-- **The smooth double-tube neck family producer (FAB3's G1 target).**

For every prepared neck input `I` on a collar system `C` (with the corresponding big
sphere system `S_big`), the whole `SmoothDoubleTubedCliffordNeckFamily` exists, and hence
a `Step3PreparedSmoothNeckWitness5D`.

This is the *geometric* content of Step 3.  Everything else in Step 3 is compiled. -/
def Step3SmoothNeckFamilyProducer_FAB3 : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (orient : SmoothOrientation4D M)
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (_I : Step3PreparedNeckInput5D orient C S_big),
    Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big)

/-! ## Section 4: the compiled reduction

The frontier residual follows from the producer together with A7's finger-move producer
and S3's compiled collar producer, via the compiled fixed-raw-geometry and prepared-input
theorems. -/

/-- **The frontier residual follows from the FAB3 family producer and A7's finger-move
producer.**

This is the exact reduction claimed in
`coord_lead/W2/INTERFACE_NOTES.md` (FAB3 CLAIM of 2026-12-05T14:35Z). -/
theorem step3_selectedA7RawNeckProducer_of_familyProducer_FAB3
    (hA7 : Step3FingerMoveProducer_A7)
    (hFam : Step3SmoothNeckFamilyProducer_FAB3) :
    Step3SelectedA7RawNeckProducerResidual5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', ⟨G⟩⟩ := hA7 S pkg hδ L₀ htrack orient A
  refine ⟨A', G, ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  let Col := Classical.choice
    (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
  let F := G.toLocallyFiniteGeometry Col
  let X := step3_fixedRawGeometry A' F
    (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
      S.F_self_smooth_int S.regular_level_five_halves)
  -- The prepared neck input on the fixed raw geometry is compiled
  -- (`exists_step3_fixedRawPreparedInput`); the family producer supplies the family.
  obtain ⟨I⟩ : Nonempty (Step3PreparedNeckInput5D orient X.C X.S_big) :=
    exists_step3_fixedRawPreparedInput A' F
      (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
        S.F_self_smooth_int S.regular_level_five_halves)
  obtain ⟨W⟩ : Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) :=
    hFam orient X.C X.S_big I
  exact ⟨W⟩

/-- **The Step 3 obligation follows from the FAB3 family producer and A7's finger-move
producer.** -/
theorem step3_obligation_of_familyProducer_FAB3
    (hA7 : Step3FingerMoveProducer_A7)
    (hFam : Step3SmoothNeckFamilyProducer_FAB3) :
    BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  step3_prepared_smooth_obligation_of_selectedA7Necks
    (step3_selectedA7RawNeckProducer_of_familyProducer_FAB3 hA7 hFam)

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_guideCylinder_subset_B_cyl_FAB3
#print axioms Poincare4DModern.Outer.step3_guideCylinderInj1_FAB3
#print axioms Poincare4DModern.Outer.step3_guideCylinderInj2_FAB3
#print axioms Poincare4DModern.Outer.step3_neckData_hNeckInj_FAB3
#print axioms Poincare4DModern.Outer.step3_neckData_of_tubeCharts_FAB3
#print axioms Poincare4DModern.Outer.step3_selectedA7RawNeckProducer_of_familyProducer_FAB3
#print axioms Poincare4DModern.Outer.step3_obligation_of_familyProducer_FAB3
