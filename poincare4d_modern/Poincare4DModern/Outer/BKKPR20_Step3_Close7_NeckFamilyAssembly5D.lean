import Poincare4DModern.Outer.BKKPR20_Step3_Close7_NeckGuides5D
import Poincare4DModern.Outer.BKKPR20_Step3_Close7_GenericPartners5D
import Poincare4DModern.Outer.BKKPR20_Step3_NeckGuideOrientedFamily5D
import Poincare4DModern.Outer.BKKPR20_Step3_OrientedCanonicalPrepared5D
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedInputLocalFiniteness5D
import Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D
import Poincare4DModern.Accept.A7

/-!
# Close7 Module 3B: Full Smooth Double-Tubed Clifford Neck Family Assembly (Frontier #7 Closure)

Unconditionally proves Frontier #7 (`Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D`):
1. Consumes gated `Poincare4DModern.Accept.a7_regular_closed` (`A'`, `G`, `hreg`).
2. Prepares locally finite canonical Clifford tori `I₁` (`exists_step3_fixedRawPreparedInput_locallyFinite`
   + `canonical_preparedNeckInput_of_discs_oriented`), aligns their two opposite-signed arch hits to
   `northPoleS2` / `southPoleS2` (`exists_mobiusAlignHitPair`).
3. Builds the full generic transversal partner family `P : Step3GenericPartnerFamily5D` using Close7
   Module 2 (`exists_step3_genericPartnerFamily_c7`) with matched transverse sign `-sL_N k` and
   matched intrinsic frame sign `sL_frame k`.
4. Constructs pairwise disjoint, locally finite oriented guide tubes on `X.S_sys`
   (`exists_step3NeckGuideTubes_oriented`), normalizes both endpoints (`exists_neckBlendData_from_guide_c7`),
   applies quantitative retained-cap isolation + guide-box clearance (`exists_neck{1,2}_avoid_retained_{G,L}`
   + `exists_step3GuideBox_clearance`), builds the smooth double tubes (`exists_smoothNeckData_from_guides`),
   adapts `L` (`adapt_poleAligned_L_c7`), and packages `Step3PreparedSmoothNeckWitness5D orient X.C X.S_big`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Section 1 — Cap-Frame Intrinsic Orientation Sign Helpers -/

section CapFrameSigns

private lemma step3GuideAxis_subset_box_c7 {ρ : ℝ} (hρ : 0 < ρ) :
    step3GuideAxis ⊆ step3GuideBox ρ := by
  rintro z ⟨s, hs, rfl⟩
  have h1 : (euc4ToEuc2Prod (step3GuideAxisParam s)).1 = 0 := by
    ext i; fin_cases i <;> simp [euc4ToEuc2Prod, step3GuideAxisParam]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, norm_zero]; exact hρ
  · simpa [step3GuideAxisParam] using hρ
  · have h3 : (step3GuideAxisParam s) 3 = s := by simp [step3GuideAxisParam]
    rw [h3]; linarith [abs_le.mpr hs]

private lemma step3GuideAxis_subset_closedBox_c7 {ρ : ℝ} (hρ : 0 < ρ) :
    step3GuideAxis ⊆ step3GuideClosedBox ρ :=
  (step3GuideAxis_subset_box_c7 hρ).trans (step3GuideBox_subset_closedBox ρ)

private lemma step3_capFrame_frameSign_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2 → Euc 3)
    (τ : Euc 2 → Euc 2) (hτ0 : τ 0 = sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτdet : LinearMap.det (fderiv ℝ τ 0).toLinearMap ≠ 0)
    (hτ : cap =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D θ ∘ τ)
    (hreg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) :
    step3MapFrameSign orient (step3CapFrameMap g cap v.1 B) 0 =
      step3AnnularFrameSign orient g θ v *
        (if 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap then 1 else -1) *
        (if 0 < LinearMap.det B.toLinearEquiv.toLinearMap then 1 else -1) := by
  let F := step3CapFrameMap g cap v.1 B
  have hcap0 : cap 0 = θ.1 := by
    rw [hτ.eq_of_nhds, Function.comp_apply, hτ0, sphereLocalParam4D_apply_coord]
  have hF0 : F 0 = g.framing (θ, v) := by
    change g.extMap (cap (euc4PrjL_A6 0), v.1 + B (euc4PrjR_A6 0)) = _
    simp only [map_zero, add_zero, hcap0]; exact g.extMap_eq θ v
  have hdetF := step3_capFrameMap_det_transport g θ v B cap τ hτ0 hτcd hτ
  have hdG_ne : step3FrameDet g θ v ≠ 0 := (det_ne_zero_iff_injective _).mpr hreg.1
  have hdB_ne : LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0 :=
    (det_ne_zero_iff_injective B.toContinuousLinearMap).mpr B.injective
  have hprod_ne : LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0 :=
    mul_ne_zero hτdet hdB_ne
  have hsgn_mul : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 →
      (if 0 < x * y then (1 : ℤ) else if x * y < 0 then -1 else 0) =
      (if 0 < x then 1 else -1) * (if 0 < y then 1 else -1) := by
    intro x y hx hy
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · have hpos : 0 < x * y := mul_pos_of_neg_of_neg hx' hy'
      simp [hpos, not_lt_of_ge hx'.le, not_lt_of_ge hy'.le]
    · have hneg : x * y < 0 := mul_neg_of_neg_of_pos hx' hy'
      simp [hneg, not_lt_of_ge hneg.le, not_lt_of_ge hx'.le, hy']
    · have hneg : x * y < 0 := mul_neg_of_pos_of_neg hx' hy'
      simp [hneg, not_lt_of_ge hneg.le, hx', not_lt_of_ge hy'.le]
    · have hpos : 0 < x * y := mul_pos hx' hy'
      simp [hpos, hx', hy']
  have hsgn_mul2 : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 →
      (if 0 < x * y then (1 : ℤ) else -1) =
      (if 0 < x then 1 else -1) * (if 0 < y then 1 else -1) := by
    intro x y hx hy
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · simp [mul_pos_of_neg_of_neg hx' hy', not_lt_of_ge hx'.le, not_lt_of_ge hy'.le]
    · simp [not_lt_of_ge (mul_neg_of_neg_of_pos hx' hy').le, not_lt_of_ge hx'.le, hy']
    · simp [not_lt_of_ge (mul_neg_of_pos_of_neg hx' hy').le, hx', not_lt_of_ge hy'.le]
    · simp [mul_pos hx' hy', hx', hy']
  rw [step3AnnularFrameSign_eq_det orient g θ v hreg]
  unfold step3MapFrameSign
  dsimp only
  change orient.chartSign (chartAt Euc4 (F 0)) (F 0) * _ = _
  rw [hdetF, hF0]
  change orient.chartSign (chartAt Euc4 (g.framing (θ, v))) (g.framing (θ, v)) *
    (if 0 < step3FrameDet g θ v * (LinearMap.det (fderiv ℝ τ 0).toLinearMap *
      LinearMap.det B.toLinearEquiv.toLinearMap) then 1
     else if step3FrameDet g θ v * (LinearMap.det (fderiv ℝ τ 0).toLinearMap *
      LinearMap.det B.toLinearEquiv.toLinearMap) < 0 then -1 else 0) = _
  rw [hsgn_mul hdG_ne hprod_ne, hsgn_mul2 hτdet hdB_ne]
  ring

private lemma step3_sign_eq_pm_one_of_ne_zero_c7
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2)
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨ manifoldTransverseSign4D orient α β x y = -1 := by
  let e := chartAt Euc4 (α x)
  have hcs := orient.chartSign_eq_pm_one e
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)) (α x) (mem_chart_source _ _)
  unfold manifoldTransverseSign4D transverseSign at hne ⊢
  dsimp only at hne ⊢
  change orient.chartSign e (α x) * _ ≠ 0 at hne
  change orient.chartSign e (α x) * _ = 1 ∨ orient.chartSign e (α x) * _ = -1
  set d := LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) x y).toLinearMap
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · simp only [not_lt_of_ge hlt.le, ↓reduceIte, hlt]
    rcases hcs with h | h <;> simp [h]
  · simp [heq] at hne
  · simp only [hgt, ↓reduceIte]
    rcases hcs with h | h <;> simp [h]

private lemma step3_annularFrameSign_pm_one_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (w : SphereS2) (v : ClosedD2)
    (hreg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (G.framing (w, v)) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    step3AnnularFrameSign orient G w v = 1 ∨ step3AnnularFrameSign orient G w v = -1 := by
  rw [step3AnnularFrameSign_eq_det orient G w v hreg]
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (G.framing (w, v)))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.framing (w, v)))
    (G.framing (w, v)) (mem_chart_source _ _)
  by_cases hd : 0 < step3FrameDet G w v <;> rcases hcs with h | h <;> simp [hd, h]

private lemma isManifoldTransverseAt_of_sign_ne_zero_c7
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    IsManifoldTransverseAt 4 α β x y := by
  intro _
  apply (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4)
    (chartAt Euc4 (α x) ∘ α) (chartAt Euc4 (α x) ∘ β) x y).mp
  intro hd0
  apply hne
  unfold manifoldTransverseSign4D transverseSign
  simp [hd0]

private lemma annular_reparamS2_shiftFrame_localCoreMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    annularSphereLocalCoreMap4D ((G.reparamS2 Φ).shiftFrame v r hr hb) w =
      annularSphereLocalCoreMap4D ((G.shiftFrame v r hr hb).reparamS2 Φ) w := rfl

private lemma annular_reparamS2_shiftFrame_reverseOrientZ4D_localCoreMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    {μ : ℝ} (Φ_pos Φ_neg : SmoothS2Diffeo)
    (hΦp : ∀ w, Φ_pos.toFun w = mobiusBoostZ μ w)
    (hΦn : ∀ w, Φ_neg.toFun w = mobiusBoostZ (-μ) w)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    annularSphereLocalCoreMap4D (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D) w =
      annularSphereLocalCoreMap4D (((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg) w := by
  funext u
  exact annular_reparamS2_shiftFrame_reverseOrientZ4D_extMap_c7 G Φ_pos Φ_neg hΦp hΦn v r hr hb
    (sphereLocalParam4D w u, 0)

end CapFrameSigns

/-! ## Section 2 — Per-Excess Blended Double-Tube Neck Package -/

section PerExcessNeck

/-- Bundled per-excess smooth double-tube neck data together with all geometric clearance
and cap-isolation certificates needed to assemble `SmoothDoubleTubedCliffordNeckFamily`. -/
private structure PerExcessNeckPkg_c7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {κ χ : Type} {att : κ → AnnularCInfFramedSphere M ∅} {pairY : χ → κ}
    (L₀ : χ → AnnularCInfFramedSphere M ∅)
    (G₀ : χ → AnnularCInfFramedSphere M ∅)
    (v₁ v₂ : χ → Euc 2) (δ_zone : χ → ℝ)
    (V : χ × Bool → Set M) (k : χ) where
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_zone : δ ≤ δ_zone k
  ε₀ : ℝ
  hε₀_pos : 0 < ε₀
  hε₀_le : ε₀ ≤ 1 / 16
  Φ_G : SmoothS2Diffeo
  hΦ_G : ∀ w, Φ_G.toFun w = mobiusBoostZ (mobiusSouthParam δ) w
  Φ_G_neg : SmoothS2Diffeo
  hΦ_G_neg : ∀ w, Φ_G_neg.toFun w = mobiusBoostZ (-mobiusSouthParam δ) w
  Ψ_L : SmoothS2Diffeo
  hΨ_L : ∀ w, Ψ_L.toFun w = sphereLatStretch δ⁻¹ w
  hΨ_N : Ψ_L.toHomeomorph northPoleS2 = northPoleS2
  hΨ_S : Ψ_L.toHomeomorph southPoleS2 = southPoleS2
  hΨ_eq : ∀ w : SphereS2, w.1 2 = 0 ↔ (Ψ_L.toHomeomorph w).1 2 = 0
  mkNeck : ∀ (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ ε₀)
    (hb₀ : ‖(0 : Euc 2)‖ + δ * ε ≤ 1) (hb₁ : ‖v₁ k‖ + δ * ε ≤ 1) (hb₂ : ‖v₂ k‖ + δ * ε ≤ 1),
    let hr : 0 < δ * ε := mul_pos hδ_pos hε
    let L := ((L₀ k).reparamS2 Ψ_L).shiftFrame 0 (δ * ε) hr hb₀
    let G := (G₀ k).reparamS2 Φ_G
    ∃ N : SmoothDoubleTubeNeckData L G (v₁ k) (v₂ k) (δ * ε) hr hb₁ hb₂,
      N.ε₁ = ε ∧ N.ε₂ = ε ∧
      (∀ (w : SphereS2) (v : ClosedD2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
        N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1)) ∈ V (k, true) ∧
        N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1)) ∉ Set.range (att (pairY k)).core) ∧
      (∀ (w : SphereS2) (v : ClosedD2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
        N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1)) ∈ V (k, false) ∧
        N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1)) ∉ Set.range (att (pairY k)).core) ∧
      Set.InjOn N.toAnnularCInfFramedSphere.core {w | |w.1 2 - 1 / 2| ≤ 1 / 8} ∧
      Set.InjOn N.toAnnularCInfFramedSphere.core {w | |w.1 2 + 1 / 2| ≤ 1 / 8} ∧
      (∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
        (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
        N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂) ∧
      (∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
        (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
        N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂)


private theorem build_perExcessNeckPkg_c7
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r_sys : M → HalfLine} {δ_sys : ControlRadius} {ι κ χ τ : Type}
    (att : κ → AnnularCInfFramedSphere M ∅)
    (S_sys : AnnularSphereCollarDualSystem r_sys δ_sys (ι ⊕ κ) τ)
    (pairY : χ → κ)
    (L₀ G₀ : χ → AnnularCInfFramedSphere M ∅)
    (v₁ v₂ : χ → Euc 2) (r₀ δ_zone : χ → ℝ)
    (hr₀ : ∀ l, 0 < r₀ l) (hb₁ : ∀ l, ‖v₁ l‖ + r₀ l ≤ 1) (hb₂ : ∀ l, ‖v₂ l‖ + r₀ l ≤ 1)
    (V : χ × Bool → Set M) (ρ_g : χ × Bool → ℝ)
    (E_g : χ × Bool → Euc4 → M) (inv_g : χ × Bool → M → Euc4) (ε_sgn : χ × Bool → ℤ)
    (x_g : χ × Bool → Bool → SphereS2) (Disc : Set M)
    (k : χ)
    (hs_k : S_sys.sph (Sum.inr (pairY k)) = att (pairY k))
    (hatt_inj_k : Function.Injective (att (pairY k)).core)
    (hL₀_bij_k : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((L₀ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L₀ k) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hL₀_arch_k : ∀ w : SphereS2, (L₀ k).core w ∈ Set.range (att (pairY k)).core ↔
      w = northPoleS2 ∨ w = southPoleS2)
    (qN_L qS_L : SphereS2)
    (hqN_L : (att (pairY k)).core qN_L = (L₀ k).core northPoleS2)
    (hqS_L : (att (pairY k)).core qS_L = (L₀ k).core southPoleS2)
    (hne_L : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN_L)
      (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN_L) (sphereLocalCoord4D northPoleS2) ≠ 0)
    (hopp_L : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN_L)
      (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN_L) (sphereLocalCoord4D northPoleS2) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qS_L)
      (annularSphereLocalCoreMap4D (L₀ k) southPoleS2) (sphereLocalCoord4D qS_L) (sphereLocalCoord4D southPoleS2))
    (hG₀_bij_k : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G₀ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G₀ k) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hG₀_frameSign_k : step3AnnularFrameSign orient (G₀ k) southPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ =
      step3AnnularFrameSign orient (L₀ k) northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩)
    (hδ_zone_pos_k : 0 < δ_zone k)
    (hgPos_hit_k : ∀ θ : SphereS2, (att (pairY k)).core θ =
      ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) θ)
        (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) southPoleS2)
        (sphereLocalCoord4D θ) (sphereLocalCoord4D southPoleS2) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN_L)
        (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN_L) (sphereLocalCoord4D northPoleS2))
    (hgNeg_hit_k : ∀ θ : SphereS2, (att (pairY k)).core θ =
      ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) θ)
        (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)) southPoleS2)
        (sphereLocalCoord4D θ) (sphereLocalCoord4D southPoleS2) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN_L)
        (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN_L) (sphereLocalCoord4D northPoleS2))
    (hGonly_k : ∀ (b : Bool) (w : SphereS2),
      (if b then (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
        else (G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).core w ∈ Set.range (S_sys.sph (Sum.inr (pairY k))).core →
      w = southPoleS2)
    (hx_eq_k : ∀ b d : Bool,
      (S_sys.sph (Sum.inr (pairY k))).core (x_g (k, b) d) =
        step3NeckEndpoint (fun q : χ × Bool => (L₀ q.1).core (if q.2 then northPoleS2 else southPoleS2))
          (fun q : χ × Bool => (if q.2 then (G₀ q.1).shiftFrame (v₁ q.1) (r₀ q.1) (hr₀ q.1) (hb₁ q.1)
            else (G₀ q.1).shiftFrame (v₂ q.1) (r₀ q.1) (hr₀ q.1) (hb₂ q.1)).core southPoleS2) (k, b) d)
    (hVobs_k : ∀ b : Bool, Disjoint (closure (V (k, b)))
      (step3NeckGuideObstacle S_sys (fun l => Sum.inr (pairY l)) L₀
        (fun q : χ × Bool => if q.2 then (G₀ q.1).shiftFrame (v₁ q.1) (r₀ q.1) (hr₀ q.1) (hb₁ q.1)
          else (G₀ q.1).shiftFrame (v₂ q.1) (r₀ q.1) (hr₀ q.1) (hb₂ q.1))
        Disc
        (fun q : χ × Bool => if q.2 then {w : SphereS2 | 1 / 2 < w.1 2} else {w : SphereS2 | w.1 2 < -1 / 2})
        (fun _ => {w : SphereS2 | w.1 2 < -1 / 2}) (k, b)))
    (hEg_k : ∀ b : Bool,
      0 < ρ_g (k, b) ∧ ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E_g (k, b)) ∧
      Set.InjOn (E_g (k, b)) (Metric.thickening (ρ_g (k, b)) step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening (ρ_g (k, b)) step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E_g (k, b) z) ∘ E_g (k, b)) z)) ∧
      E_g (k, b) '' Metric.thickening (ρ_g (k, b)) step3GuideAxis ⊆ V (k, b) ∧
      IsOpen (E_g (k, b) '' Metric.thickening (ρ_g (k, b)) step3GuideAxis) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_g (k, b)) (E_g (k, b) '' Metric.thickening (ρ_g (k, b)) step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening (ρ_g (k, b)) step3GuideAxis, inv_g (k, b) (E_g (k, b) z) = z) ∧
      (∀ y ∈ E_g (k, b) '' Metric.thickening (ρ_g (k, b)) step3GuideAxis, E_g (k, b) (inv_g (k, b) y) = y) ∧
      (∀ y ∈ E_g (k, b) '' Metric.thickening (ρ_g (k, b)) step3GuideAxis, inv_g (k, b) y ∈ Metric.thickening (ρ_g (k, b)) step3GuideAxis) ∧
      E_g (k, b) (step3GuideAxisParam (if b then 1 else -1)) = (L₀ k).core (if b then northPoleS2 else southPoleS2) ∧
      E_g (k, b) (step3GuideAxisParam (if b then -1 else 1)) =
        (if b then (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
          else (G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).core southPoleS2 ∧
      (∀ z ∈ Metric.thickening (ρ_g (k, b)) step3GuideAxis,
        E_g (k, b) z ∈ Set.range (S_sys.sph (Sum.inr (pairY k))).core ↔ z 0 = 0 ∧ z 1 = 0) ∧
      (ε_sgn (k, b) = 1 ∨ ε_sgn (k, b) = -1) ∧
      (∀ (d : Bool) (α : Euc 2 → M) (y : Euc 2), α y = (S_sys.sph (Sum.inr (pairY k))).core (x_g (k, b) d) →
        manifoldTransverseSign4D orient α
          (fun v : Euc 2 => E_g (k, b) (step3GuideAxisParam (if d then 1 else -1) + euc4IncR_A6 v)) y 0 =
        ε_sgn (k, b) * manifoldTransverseSign4D orient α
          (annularSphereLocalCoreMap4D (S_sys.sph (Sum.inr (pairY k))) (x_g (k, b) d)) y
          (sphereLocalCoord4D (x_g (k, b) d)))) :
    Nonempty (PerExcessNeckPkg_c7 (att := att) (pairY := pairY) L₀ G₀ v₁ v₂ δ_zone V k) := by
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let pair : χ → ι ⊕ κ := fun l => Sum.inr (pairY l)
  let lp : χ × Bool → SphereS2 := fun q => if q.2 then northPoleS2 else southPoleS2
  let gp : χ × Bool → SphereS2 := fun _ => southPoleS2
  let G_end : χ × Bool → AnnularCInfFramedSphere M ∅ := fun q =>
    if q.2 then (G₀ q.1).shiftFrame (v₁ q.1) (r₀ q.1) (hr₀ q.1) (hb₁ q.1)
    else (G₀ q.1).shiftFrame (v₂ q.1) (r₀ q.1) (hr₀ q.1) (hb₂ q.1)
  let UL₀ : χ × Bool → Set SphereS2 := fun q =>
    if q.2 then {w : SphereS2 | 1 / 2 < w.1 2} else {w : SphereS2 | w.1 2 < -1 / 2}
  let UG₀ : χ × Bool → Set SphereS2 := fun _ => {w : SphereS2 | w.1 2 < -1 / 2}
  let sL_N : ℤ :=
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN_L)
      (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN_L) (sphereLocalCoord4D northPoleS2)
  let sL_frame : ℤ := step3AnnularFrameSign orient (L₀ k) northPoleS2 z₀
  have hGend_core_true : (G_end (k, true)).core southPoleS2 =
      (G₀ k).framing (southPoleS2, ⟨v₁ k, mem_closedBall_zero_iff.mpr (by linarith [hr₀ k, hb₁ k])⟩) := by
    change (G₀ k).framing (southPoleS2, ⟨v₁ k + r₀ k • 0, _⟩) = _
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hGend_core_false : (G_end (k, false)).core southPoleS2 =
      (G₀ k).framing (southPoleS2, ⟨v₂ k, mem_closedBall_zero_iff.mpr (by linarith [hr₀ k, hb₂ k])⟩) := by
    change (G₀ k).framing (southPoleS2, ⟨v₂ k + r₀ k • 0, _⟩) = _
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  let v₁_d : ClosedD2 := ⟨v₁ k, mem_closedBall_zero_iff.mpr (by linarith [hr₀ k, hb₁ k])⟩
  let v₂_d : ClosedD2 := ⟨v₂ k, mem_closedBall_zero_iff.mpr (by linarith [hr₀ k, hb₂ k])⟩
  let F₁₀ := step3CapFrameMap (G₀ k) neckSouthStereoInv (v₁ k) (ContinuousLinearEquiv.refl ℝ (Euc 2))
  let F₁₁ := step3CapFrameMap (L₀ k) (neckGnomonicInv 1) 0 reflectV1Euc2CLE
  let F₂₀ := step3CapFrameMap (L₀ k) (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2))
  let F₂₁ := step3CapFrameMap (G₀ k) neckSouthStereoInv (v₂ k) (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
  obtain ⟨hcd_SS, hmem_SS, h0_SS, τ_SS, hτ0_SS, hτcd_SS, hτbij_SS, hτ_SS⟩ := neckSouthStereoInv_regular_chart
  obtain ⟨hcd_GN, hmem_GN, h0_GN, τ_GN, hτ0_GN, hτcd_GN, hτbij_GN, hτ_GN⟩ := neckGnomonicInv_north_regular_chart
  obtain ⟨hcd_GS, hmem_GS, h0_GS, τ_GS, hτ0_GS, hτcd_GS, hτbij_GS, hτ_GS⟩ := neckGnomonicInv_south_regular_chart
  obtain ⟨hF₁₀_sm, hF₁₀_0, hF₁₀_bij, _⟩ := step3_capFrameMap_regular (G₀ k) southPoleS2 v₁_d
    (ContinuousLinearEquiv.refl ℝ (Euc 2)) (hG₀_bij_k southPoleS2 v₁_d)
    neckSouthStereoInv hcd_SS hmem_SS h0_SS τ_SS hτ0_SS hτcd_SS hτbij_SS hτ_SS
  obtain ⟨hF₁₁_sm, hF₁₁_0, hF₁₁_bij, _⟩ := step3_capFrameMap_regular (L₀ k) northPoleS2 z₀
    reflectV1Euc2CLE (hL₀_bij_k northPoleS2 z₀)
    (neckGnomonicInv 1) hcd_GN hmem_GN h0_GN τ_GN hτ0_GN hτcd_GN hτbij_GN hτ_GN
  obtain ⟨hF₂₀_sm, hF₂₀_0, hF₂₀_bij, _⟩ := step3_capFrameMap_regular (L₀ k) southPoleS2 z₀
    (ContinuousLinearEquiv.refl ℝ (Euc 2)) (hL₀_bij_k southPoleS2 z₀)
    (neckGnomonicInv (-1)) hcd_GS hmem_GS h0_GS τ_GS hτ0_GS hτcd_GS hτbij_GS hτ_GS
  obtain ⟨hF₂₁_sm, hF₂₁_0, hF₂₁_bij, _⟩ := step3_capFrameMap_regular (G₀ k) southPoleS2 v₂_d
    (reflectV1Euc2CLE.trans reflectV0Euc2CLE) (hG₀_bij_k southPoleS2 v₂_d)
    neckSouthStereoInv hcd_SS hmem_SS h0_SS τ_SS hτ0_SS hτcd_SS hτbij_SS hτ_SS
  obtain ⟨hρ₁, hE₁, hE₁inj, hE₁bij, hE₁sub, hV₁open, hinv₁, hEi₁, hiE₁, hiU₁, hE₁_L, hE₁_G, hE₁_sph, hε₁_pm, hE₁_sgn⟩ :=
    hEg_k true
  obtain ⟨hρ₂, hE₂, hE₂inj, hE₂bij, hE₂sub, hV₂open, hinv₂, hEi₂, hiE₂, hiU₂, hE₂_L, hE₂_G, hE₂_sph, hε₂_pm, hE₂_sgn⟩ :=
    hEg_k false
  have hF₁₀_eq : F₁₀ 0 = E_g (k, true) (step3GuideAxisParam (-1)) :=
    (hF₁₀_0.trans hGend_core_true.symm).trans hE₁_G.symm
  have hF₁₁_eq : F₁₁ 0 = E_g (k, true) (step3GuideAxisParam 1) := hF₁₁_0.trans hE₁_L.symm
  have hF₂₀_eq : F₂₀ 0 = E_g (k, false) (step3GuideAxisParam (-1)) := hF₂₀_0.trans hE₂_L.symm
  have hF₂₁_eq : F₂₁ 0 = E_g (k, false) (step3GuideAxisParam 1) :=
    (hF₂₁_0.trans hGend_core_false.symm).trans hE₂_G.symm
  have hG_fs_v₁ : step3AnnularFrameSign orient (G₀ k) southPoleS2 v₁_d = sL_frame :=
    (step3AnnularFrameSign_const orient (G₀ k) (hG₀_bij_k) southPoleS2 southPoleS2 v₁_d z₀).trans (hG₀_frameSign_k)
  have hG_fs_v₂ : step3AnnularFrameSign orient (G₀ k) southPoleS2 v₂_d = sL_frame :=
    (step3AnnularFrameSign_const orient (G₀ k) (hG₀_bij_k) southPoleS2 southPoleS2 v₂_d z₀).trans (hG₀_frameSign_k)
  have hL_fs_S : step3AnnularFrameSign orient (L₀ k) southPoleS2 z₀ = sL_frame :=
    step3AnnularFrameSign_const orient (L₀ k) (hL₀_bij_k) southPoleS2 northPoleS2 z₀ z₀
  have hsph_k : S_sys.sph (pair k) = att (pairY k) := hs_k
  have hτN_ev : neckGnomonicInv 1 =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D northPoleS2 ∘ gnomonicToStereoN northPoleS2 := by
    have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN northPoleS2).symm
    have hhh (u : Euc 3) : householder3 northPoleU3 northPoleS2 u = u := by
      have hp : northPoleU3 = northPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv 1 u = sphereLocalParam4D northPoleS2 (gnomonicToStereoN northPoleS2 u)
    rw [neckGnomonicInv_eq_gnomonicN, ← hu, hhh]
  have hτS_ev : neckGnomonicInv (-1) =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D southPoleS2 ∘ gnomonicToStereoS southPoleS2 := by
    have h := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS southPoleS2).symm
    have hhh (u : Euc 3) : householder3 southPoleU3 southPoleS2 u = u := by
      have hp : southPoleU3 = southPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
    filter_upwards [h] with u hu
    change neckGnomonicInv (-1) u = sphereLocalParam4D southPoleS2 (gnomonicToStereoS southPoleS2 u)
    rw [neckGnomonicInv_eq_gnomonicS, ← hu, hhh]
  have hFs₁₀ : step3MapFrameSign orient F₁₀ 0 = -sL_frame := by
    rw [step3_capFrame_frameSign_c7 orient (G₀ k) southPoleS2 v₁_d (ContinuousLinearEquiv.refl ℝ (Euc 2))
      neckSouthStereoInv neckSouthStereoTransition neckSouthStereoTransition_zero
      neckSouthStereoTransition.differentiableAt
      (by rw [det_neckSouthStereoTransition]; norm_num)
      (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition) (hG₀_bij_k southPoleS2 v₁_d),
      hG_fs_v₁, det_neckSouthStereoTransition]
    have hid : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Euc 2)).toLinearEquiv.toLinearMap = 1 := LinearMap.det_id
    rw [hid]; norm_num
  have hFs₁₁ : step3MapFrameSign orient F₁₁ 0 = -sL_frame := by
    rw [step3_capFrame_frameSign_c7 orient (L₀ k) northPoleS2 z₀ reflectV1Euc2CLE
      (neckGnomonicInv 1) (gnomonicToStereoN northPoleS2) (gnomonicToStereoN_zero _)
      ((contDiffAt_gnomonicToStereoN_zero _).differentiableAt (by simp))
      (by rw [det_neckGnomonicToStereoN_zero]; norm_num) hτN_ev (hL₀_bij_k northPoleS2 z₀),
      det_neckGnomonicToStereoN_zero, det_reflectV1Euc2CLE]
    change sL_frame * _ * _ = -sL_frame; norm_num
  have hFs₂₀ : step3MapFrameSign orient F₂₀ 0 = -sL_frame := by
    rw [step3_capFrame_frameSign_c7 orient (L₀ k) southPoleS2 z₀ (ContinuousLinearEquiv.refl ℝ (Euc 2))
      (neckGnomonicInv (-1)) (gnomonicToStereoS southPoleS2) (gnomonicToStereoS_zero _)
      ((contDiffAt_gnomonicToStereoS_zero _).differentiableAt (by simp))
      (by rw [det_neckGnomonicToStereoS_zero]; norm_num) hτS_ev (hL₀_bij_k southPoleS2 z₀),
      hL_fs_S, det_neckGnomonicToStereoS_zero]
    have hid : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Euc 2)).toLinearEquiv.toLinearMap = 1 := LinearMap.det_id
    rw [hid]; norm_num
  have hFs₂₁ : step3MapFrameSign orient F₂₁ 0 = -sL_frame := by
    rw [step3_capFrame_frameSign_c7 orient (G₀ k) southPoleS2 v₂_d (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
      neckSouthStereoInv neckSouthStereoTransition neckSouthStereoTransition_zero
      neckSouthStereoTransition.differentiableAt
      (by rw [det_neckSouthStereoTransition]; norm_num)
      (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition) (hG₀_bij_k southPoleS2 v₂_d),
      hG_fs_v₂, det_neckSouthStereoTransition, det_reflectV1_trans_reflectV0]
    norm_num
  have hTs₁₀ : manifoldTransverseSign4D orient (F₁₀ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
      ε_sgn (k, true) * sL_N := by
    rw [step3_capFrameMap_transverseSign_transport orient (G₀ k) southPoleS2 v₁_d _ neckSouthStereoInv
      neckSouthStereoTransition neckSouthStereoTransition_zero
      neckSouthStereoTransition.differentiableAt
      (by rw [det_neckSouthStereoTransition]; norm_num)
      (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition),
      det_neckSouthStereoTransition]
    have hA_eq : (fun u : Euc 2 => (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₁_d.1)) =
        annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2 := by
      funext u; change (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₁ k) =
        (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₁ k + r₀ k • 0); simp
    rw [hA_eq]
    have hhit_x : annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
        (S_sys.sph (pair k)).core (x_g (k, true) false) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hx_eq_k true false]; simp [step3NeckEndpoint, G_end]
    have hEs := hE₁_sgn false (annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2)
      (sphereLocalCoord4D southPoleS2) hhit_x
    change (if 0 < (-1 / 4 : ℝ) then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (if false then 1 else -1) + euc4IncR_A6 v))
        (sphereLocalCoord4D southPoleS2) 0 = _
    rw [hEs]
    have hsw : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2)
        (annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (x_g (k, true) false))
        (sphereLocalCoord4D southPoleS2) (sphereLocalCoord4D (x_g (k, true) false)) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) (x_g (k, true) false))
        (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) southPoleS2)
        (sphereLocalCoord4D (x_g (k, true) false)) (sphereLocalCoord4D southPoleS2) := by
      have hEq_sw : annularSphereLocalCoreMap4D (G_end (k, true)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (x_g (k, true) false)
            (sphereLocalCoord4D (x_g (k, true) false)) :=
        hhit_x.trans (annularSphereLocalCoreMap4D_apply_coord _ _).symm
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq_sw, hsph_k]; rfl
    rw [hsw]
    have hatt_hit : (att (pairY k)).core (x_g (k, true) false) =
        ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core southPoleS2 := by
      have h := hx_eq_k true false; rw [hsph_k] at h; simpa [step3NeckEndpoint, gp, G_end] using h
    rw [hgPos_hit_k (x_g (k, true) false) hatt_hit]
    simp only [show ¬(0 < (-1 / 4 : ℝ)) by norm_num, ↓reduceIte]; ring
  have hTs₁₁ : manifoldTransverseSign4D orient (F₁₁ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
      ε_sgn (k, true) * sL_N := by
    rw [step3_capFrameMap_transverseSign_transport orient (L₀ k) northPoleS2 z₀ _ (neckGnomonicInv 1)
      (gnomonicToStereoN northPoleS2) (gnomonicToStereoN_zero _)
      ((contDiffAt_gnomonicToStereoN_zero _).differentiableAt (by simp))
      (by rw [det_neckGnomonicToStereoN_zero]; norm_num) hτN_ev,
      det_neckGnomonicToStereoN_zero]
    have hA_eq : (fun u : Euc 2 => (L₀ k).extMap (sphereLocalParam4D northPoleS2 u, z₀.1)) =
        annularSphereLocalCoreMap4D (L₀ k) northPoleS2 := rfl
    rw [hA_eq]
    have hhit_x : annularSphereLocalCoreMap4D (L₀ k) northPoleS2 (sphereLocalCoord4D northPoleS2) =
        (S_sys.sph (pair k)).core (x_g (k, true) true) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hx_eq_k true true]; simp [step3NeckEndpoint, lp]
    have hEs := hE₁_sgn true (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
      (sphereLocalCoord4D northPoleS2) hhit_x
    change (if 0 < (1 / 4 : ℝ) then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (if true then 1 else -1) + euc4IncR_A6 v))
        (sphereLocalCoord4D northPoleS2) 0 = _
    rw [hEs]
    have hx_eq_qN : x_g (k, true) true = qN_L := hatt_inj_k (by
      have h := hx_eq_k true true; rw [hsph_k] at h; simpa [step3NeckEndpoint, lp] using h.trans (hqN_L).symm)
    rw [hx_eq_qN]
    have hsw : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
        (annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (qN_L))
        (sphereLocalCoord4D northPoleS2) (sphereLocalCoord4D (qN_L)) = sL_N := by
      have hEq_sw : annularSphereLocalCoreMap4D (L₀ k) northPoleS2 (sphereLocalCoord4D northPoleS2) =
          annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (qN_L) (sphereLocalCoord4D (qN_L)) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hsph_k]
        exact (hqN_L).symm
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq_sw, hsph_k]
    rw [hsw]; norm_num
  have hTs₂₀ : manifoldTransverseSign4D orient (F₂₀ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
      ε_sgn (k, false) * sL_N := by
    rw [step3_capFrameMap_transverseSign_transport orient (L₀ k) southPoleS2 z₀ _ (neckGnomonicInv (-1))
      (gnomonicToStereoS southPoleS2) (gnomonicToStereoS_zero _)
      ((contDiffAt_gnomonicToStereoS_zero _).differentiableAt (by simp))
      (by rw [det_neckGnomonicToStereoS_zero]; norm_num) hτS_ev,
      det_neckGnomonicToStereoS_zero]
    have hA_eq : (fun u : Euc 2 => (L₀ k).extMap (sphereLocalParam4D southPoleS2 u, z₀.1)) =
        annularSphereLocalCoreMap4D (L₀ k) southPoleS2 := rfl
    rw [hA_eq]
    have hhit_x : annularSphereLocalCoreMap4D (L₀ k) southPoleS2 (sphereLocalCoord4D southPoleS2) =
        (S_sys.sph (pair k)).core (x_g (k, false) false) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hx_eq_k false false]; simp [step3NeckEndpoint, lp]
    have hEs := hE₂_sgn false (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
      (sphereLocalCoord4D southPoleS2) hhit_x
    change (if 0 < (-1 / 4 : ℝ) then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (if false then 1 else -1) + euc4IncR_A6 v))
        (sphereLocalCoord4D southPoleS2) 0 = _
    rw [hEs]
    have hx_eq_qS : x_g (k, false) false = qS_L := hatt_inj_k (by
      have h := hx_eq_k false false; rw [hsph_k] at h; simpa [step3NeckEndpoint, lp] using h.trans (hqS_L).symm)
    rw [hx_eq_qS]
    have hsw : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
        (annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (qS_L))
        (sphereLocalCoord4D southPoleS2) (sphereLocalCoord4D (qS_L)) = -sL_N := by
      have hEq_sw : annularSphereLocalCoreMap4D (L₀ k) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (qS_L) (sphereLocalCoord4D (qS_L)) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hsph_k]
        exact (hqS_L).symm
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq_sw, hsph_k]
      change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) (qS_L))
        (annularSphereLocalCoreMap4D (L₀ k) southPoleS2) (sphereLocalCoord4D (qS_L))
        (sphereLocalCoord4D southPoleS2) = -sL_N
      have h := hopp_L; change sL_N = -_ at h; linarith
    rw [hsw]; simp only [show ¬(0 < (-1 / 4 : ℝ)) by norm_num, ↓reduceIte]; ring
  have hTs₂₁ : manifoldTransverseSign4D orient (F₂₁ ∘ euc4IncL_A6)
      (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
      ε_sgn (k, false) * sL_N := by
    rw [step3_capFrameMap_transverseSign_transport orient (G₀ k) southPoleS2 v₂_d _ neckSouthStereoInv
      neckSouthStereoTransition neckSouthStereoTransition_zero
      neckSouthStereoTransition.differentiableAt
      (by rw [det_neckSouthStereoTransition]; norm_num)
      (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition),
      det_neckSouthStereoTransition]
    have hA_eq : (fun u : Euc 2 => (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₂_d.1)) =
        annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2 := by
      funext u; change (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₂ k) =
        (G₀ k).extMap (sphereLocalParam4D southPoleS2 u, v₂ k + r₀ k • 0); simp
    rw [hA_eq]
    have hhit_x : annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
        (S_sys.sph (pair k)).core (x_g (k, false) true) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hx_eq_k false true]; simp [step3NeckEndpoint, G_end]
    have hEs := hE₂_sgn true (annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2)
      (sphereLocalCoord4D southPoleS2) hhit_x
    change (if 0 < (-1 / 4 : ℝ) then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (if true then 1 else -1) + euc4IncR_A6 v))
        (sphereLocalCoord4D southPoleS2) 0 = _
    rw [hEs]
    have hsw : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2)
        (annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (x_g (k, false) true))
        (sphereLocalCoord4D southPoleS2) (sphereLocalCoord4D (x_g (k, false) true)) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) (x_g (k, false) true))
        (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)) southPoleS2)
        (sphereLocalCoord4D (x_g (k, false) true)) (sphereLocalCoord4D southPoleS2) := by
      have hEq_sw : annularSphereLocalCoreMap4D (G_end (k, false)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          annularSphereLocalCoreMap4D (S_sys.sph (pair k)) (x_g (k, false) true)
            (sphereLocalCoord4D (x_g (k, false) true)) :=
        hhit_x.trans (annularSphereLocalCoreMap4D_apply_coord _ _).symm
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq_sw, hsph_k]; rfl
    rw [hsw]
    have hatt_hit : (att (pairY k)).core (x_g (k, false) true) =
        ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).core southPoleS2 := by
      have h := hx_eq_k false true; rw [hsph_k] at h; simpa [step3NeckEndpoint, gp, G_end] using h
    rw [hgNeg_hit_k (x_g (k, false) true) hatt_hit]
    simp only [show ¬(0 < (-1 / 4 : ℝ)) by norm_num, ↓reduceIte]; ring
  have hε₁_ne : ε_sgn (k, true) ≠ 0 := by rcases hε₁_pm with h | h <;> simp [h]
  have hε₂_ne : ε_sgn (k, false) ≠ 0 := by rcases hε₂_pm with h | h <;> simp [h]
  have htr₁₀ := isManifoldTransverseAt_of_sign_ne_zero_c7 orient (by rw [hTs₁₀]; exact mul_ne_zero hε₁_ne (hne_L))
  have htr₁₁ := isManifoldTransverseAt_of_sign_ne_zero_c7 orient (by rw [hTs₁₁]; exact mul_ne_zero hε₁_ne (hne_L))
  have htr₂₀ := isManifoldTransverseAt_of_sign_ne_zero_c7 orient (by rw [hTs₂₀]; exact mul_ne_zero hε₂_ne (hne_L))
  have htr₂₁ := isManifoldTransverseAt_of_sign_ne_zero_c7 orient (by rw [hTs₂₁]; exact mul_ne_zero hε₂_ne (hne_L))
  -- Build normalized `NeckBlendData_A6` for both necks!
  obtain ⟨D_nf₁, ρ_box₁, B₁, hρ_box₁, _, _, _, _, hD₁plane, hD₁box_sub, hE₁'_sm, hE₁'_inj, hE₁'_bij,
    hB₁_H₀inj, hB₁_H₁inj, hB₁_H₀mem, hB₁_H₁mem, hB₁_F₀, hB₁_F₁, hB₁_cap₀, hB₁_cap₁⟩ :=
    exists_neckBlendData_from_guide_c7 orient hρ₁ (E_g (k, true)) (inv_g (k, true))
      hE₁ hE₁inj hE₁bij hV₁open hinv₁ hEi₁ hiE₁ hiU₁ F₁₀ F₁₁ hF₁₀_sm hF₁₁_sm hF₁₀_eq hF₁₁_eq
      hF₁₀_bij hF₁₁_bij htr₁₀ htr₁₁ (hFs₁₀.trans hFs₁₁.symm) (hTs₁₀.trans hTs₁₁.symm)
      0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  obtain ⟨D_nf₂, ρ_box₂, B₂, hρ_box₂, _, _, _, _, hD₂plane, hD₂box_sub, hE₂'_sm, hE₂'_inj, hE₂'_bij,
    hB₂_H₀inj, hB₂_H₁inj, hB₂_H₀mem, hB₂_H₁mem, hB₂_F₀, hB₂_F₁, hB₂_cap₀, hB₂_cap₁⟩ :=
    exists_neckBlendData_from_guide_c7 orient hρ₂ (E_g (k, false)) (inv_g (k, false))
      hE₂ hE₂inj hE₂bij hV₂open hinv₂ hEi₂ hiE₂ hiU₂ F₂₀ F₂₁ hF₂₀_sm hF₂₁_sm hF₂₀_eq hF₂₁_eq
      hF₂₀_bij hF₂₁_bij htr₂₀ htr₂₁ (hFs₂₀.trans hFs₂₁.symm) (hTs₂₀.trans hTs₂₁.symm)
      1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  -- Quantitative cap-isolation radii + small endpoint coordinate patches
  obtain ⟨a₁G, ha₁G, ha₁G_le, d₁G, hd₁G, hiso₁G⟩ := B₁.exists_neck1_avoid_retained_G hB₁_H₀inj hB₁_cap₀
  obtain ⟨a₁L, ha₁L, ha₁L_le, d₁L, hd₁L, hiso₁L⟩ := B₁.exists_neck1_avoid_retained_L hB₁_H₁inj hB₁_cap₁
  obtain ⟨a₂L, ha₂L, ha₂L_le, d₂L, hd₂L, hiso₂L⟩ := B₂.exists_neck2_avoid_retained_L hB₂_H₀inj hB₂_cap₀
  obtain ⟨a₂G, ha₂G, ha₂G_le, d₂G, hd₂G, hiso₂G⟩ := B₂.exists_neck2_avoid_retained_G hB₂_H₁inj hB₂_cap₁
  obtain ⟨η₁G, hη₁G, _, hpatch₁G⟩ := exists_neckSouthStereo_patch ha₁G
  obtain ⟨η₁L, hη₁L, _, hpatch₁L, _⟩ := exists_neckGnomonic_patch ha₁L
  obtain ⟨η₂L, hη₂L, _, _, hpatch₂L⟩ := exists_neckGnomonic_patch ha₂L
  obtain ⟨η₂G, hη₂G, _, hpatch₂G⟩ := exists_neckSouthStereo_patch ha₂G
  -- Shrink guide boxes so they avoid the complements of the small endpoint patches!
  let K_exc₁ : Set M := (L₀ k).core '' {w : SphereS2 | w.1 2 ≤ 1 - η₁L} ∪
    (G_end (k, true)).core '' {w : SphereS2 | -1 + η₁G ≤ w.1 2}
  have hK_exc₁_cl : IsClosed K_exc₁ :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
        continuous_const).isCompact.image (L₀ k).core.continuous).isClosed.union
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (G_end (k, true)).core.continuous).isClosed
  have hAxis₁_clear : (E_g (k, true) ∘ D_nf₁) '' step3GuideAxis ⊆ K_exc₁ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩)
    · have hz_in : D_nf₁ z ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
        hD₁box_sub ⟨z, step3GuideAxis_subset_closedBox_c7 hρ_box₁ hz, rfl⟩
      have hz01 : z 0 = 0 ∧ z 1 = 0 := by obtain ⟨s, _, rfl⟩ := hz; simp [step3GuideAxisParam]
      have hmem_att : (E_g (k, true) (D_nf₁ z)) ∈ Set.range (att (pairY k)).core := by
        have h := (hE₁_sph (D_nf₁ z) hz_in).mpr ((hD₁plane z).mpr hz01)
        rw [hs_k] at h; exact h
      rcases (hL₀_arch_k w).mp (hEq ▸ hmem_att) with rfl | rfl
      · norm_num [northPoleS2] at hw; linarith
      · have hinV : (L₀ k).core southPoleS2 ∈ closure (V (k, true)) :=
          subset_closure (hEq ▸ hE₁sub ⟨D_nf₁ z, hz_in, rfl⟩)
        have hinObs : (L₀ k).core southPoleS2 ∈ step3NeckGuideObstacle S_sys pair L₀ G_end Disc UL₀ UG₀ (k, true) :=
          Or.inr (Or.inl (mem_iUnion.mpr ⟨k, southPoleS2, by norm_num [UL₀, southPoleS2], rfl⟩))
        exact Set.disjoint_left.mp (hVobs_k true) hinV hinObs
    · have hz_in : D_nf₁ z ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
        hD₁box_sub ⟨z, step3GuideAxis_subset_closedBox_c7 hρ_box₁ hz, rfl⟩
      have hz01 : z 0 = 0 ∧ z 1 = 0 := by obtain ⟨s, _, rfl⟩ := hz; simp [step3GuideAxisParam]
      have hmem_att : (E_g (k, true) (D_nf₁ z)) ∈ Set.range (att (pairY k)).core := by
        have h := (hE₁_sph (D_nf₁ z) hz_in).mpr ((hD₁plane z).mpr hz01)
        rw [hs_k] at h; exact h
      have hw_sp : w = southPoleS2 := hGonly_k true w (by rw [hs_k]; exact hEq ▸ hmem_att)
      subst hw_sp; norm_num [southPoleS2] at hw; linarith
  obtain ⟨ρ₁_raw, hρ₁_raw, _, hE₁_exc⟩ := exists_step3GuideBox_clearance (step3GuideBox_isOpen ρ_box₁)
    (step3GuideAxis_subset_box_c7 hρ_box₁)
    hE₁'_sm.continuous.continuousOn hK_exc₁_cl.isOpen_compl hAxis₁_clear
  let ρ₁_sh := min ρ₁_raw ρ_box₁
  have hρ₁_sh : 0 < ρ₁_sh := lt_min hρ₁_raw hρ_box₁
  let K_exc₂ : Set M := (L₀ k).core '' {w : SphereS2 | -1 + η₂L ≤ w.1 2} ∪
    (G_end (k, false)).core '' {w : SphereS2 | -1 + η₂G ≤ w.1 2}
  have hK_exc₂_cl : IsClosed K_exc₂ :=
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (L₀ k).core.continuous).isClosed.union
    ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (G_end (k, false)).core.continuous).isClosed
  have hAxis₂_clear : (E_g (k, false) ∘ D_nf₂) '' step3GuideAxis ⊆ K_exc₂ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩)
    · have hz_in : D_nf₂ z ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
        hD₂box_sub ⟨z, step3GuideAxis_subset_closedBox_c7 hρ_box₂ hz, rfl⟩
      have hz01 : z 0 = 0 ∧ z 1 = 0 := by obtain ⟨s, _, rfl⟩ := hz; simp [step3GuideAxisParam]
      have hmem_att : (E_g (k, false) (D_nf₂ z)) ∈ Set.range (att (pairY k)).core := by
        have h := (hE₂_sph (D_nf₂ z) hz_in).mpr ((hD₂plane z).mpr hz01)
        rw [hs_k] at h; exact h
      rcases (hL₀_arch_k w).mp (hEq ▸ hmem_att) with rfl | rfl
      · have hinV : (L₀ k).core northPoleS2 ∈ closure (V (k, false)) :=
          subset_closure (hEq ▸ hE₂sub ⟨D_nf₂ z, hz_in, rfl⟩)
        have hinObs : (L₀ k).core northPoleS2 ∈ step3NeckGuideObstacle S_sys pair L₀ G_end Disc UL₀ UG₀ (k, false) :=
          Or.inr (Or.inl (mem_iUnion.mpr ⟨k, northPoleS2, by norm_num [UL₀, northPoleS2], rfl⟩))
        exact Set.disjoint_left.mp (hVobs_k false) hinV hinObs
      · norm_num [southPoleS2] at hw; linarith
    · have hz_in : D_nf₂ z ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
        hD₂box_sub ⟨z, step3GuideAxis_subset_closedBox_c7 hρ_box₂ hz, rfl⟩
      have hz01 : z 0 = 0 ∧ z 1 = 0 := by obtain ⟨s, _, rfl⟩ := hz; simp [step3GuideAxisParam]
      have hmem_att : (E_g (k, false) (D_nf₂ z)) ∈ Set.range (att (pairY k)).core := by
        have h := (hE₂_sph (D_nf₂ z) hz_in).mpr ((hD₂plane z).mpr hz01)
        rw [hs_k] at h; exact h
      have hw_sp : w = southPoleS2 := hGonly_k false w (by rw [hs_k]; exact hEq ▸ hmem_att)
      subst hw_sp; norm_num [southPoleS2] at hw; linarith
  obtain ⟨ρ₂_raw, hρ₂_raw, _, hE₂_exc⟩ := exists_step3GuideBox_clearance (step3GuideBox_isOpen ρ_box₂)
    (step3GuideAxis_subset_box_c7 hρ_box₂)
    hE₂'_sm.continuous.continuousOn hK_exc₂_cl.isOpen_compl hAxis₂_clear
  let ρ₂_sh := min ρ₂_raw ρ_box₂
  have hρ₂_sh : 0 < ρ₂_sh := lt_min hρ₂_raw hρ_box₂
  -- Get shaft-nonzero thresholds and `exists_smoothNeckData_from_guides`
  have hbox₁_sub_cl : step3GuideBox ρ₁_sh ⊆ step3GuideClosedBox ρ_box₁ :=
    (step3GuideBox_mono (min_le_right _ _)).trans (step3GuideBox_subset_closedBox _)
  have hbox₂_sub_cl : step3GuideBox ρ₂_sh ⊆ step3GuideClosedBox ρ_box₂ :=
    (step3GuideBox_mono (min_le_right _ _)).trans (step3GuideBox_subset_closedBox _)
  obtain ⟨d_sh₁, hd_sh₁, hblend₁_sh⟩ :=
    B₁.exists_neckBlend_in_guide (E_g (k, true) ∘ D_nf₁) hE₁'_sm hE₁'_inj hE₁'_bij hρ₁_sh hbox₁_sub_cl
  obtain ⟨d_sh₂, hd_sh₂, hblend₂_sh⟩ :=
    B₂.exists_neckBlend_in_guide (E_g (k, false) ∘ D_nf₂) hE₂'_sm hE₂'_inj hE₂'_bij hρ₂_sh hbox₂_sub_cl
  obtain ⟨δ_ng, hδ_ng, ε_ng, hε_ng, hε_ng_le, hmkN⟩ :=
    exists_smoothNeckData_from_guides (G₀ k) (L₀ k) (v₁ k) (v₂ k) B₁ B₂
      (E_g (k, true) ∘ D_nf₁) (E_g (k, false) ∘ D_nf₂)
      hE₁'_sm hE₂'_sm hE₁'_inj hE₂'_inj hE₁'_bij hE₂'_bij hρ₁_sh hρ₂_sh
      hbox₁_sub_cl hbox₂_sub_cl
      (fun _ _ _ => Set.notMem_empty _) (fun _ _ _ => Set.notMem_empty _)
      hB₁_cap₀ hB₁_cap₁ hB₂_cap₀ hB₂_cap₁ hB₁_F₀ hB₁_F₁ hB₂_F₀ hB₂_F₁
  let δ_k := min (min (min δ_ng (δ_zone k)) (min d_sh₁ d_sh₂)) (min (min d₁G d₁L) (min d₂L d₂G))
  have hδ_k_pos : 0 < δ_k := lt_min
    (lt_min (lt_min hδ_ng (hδ_zone_pos_k)) (lt_min hd_sh₁ hd_sh₂))
    (lt_min (lt_min hd₁G hd₁L) (lt_min hd₂L hd₂G))
  have hδ_k_ng : δ_k ≤ δ_ng := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_k_zone : δ_k ≤ δ_zone k := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_k_sh1 : δ_k ≤ d_sh₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_k_sh2 : δ_k ≤ d_sh₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_k_d1G : δ_k ≤ d₁G := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_k_d1L : δ_k ≤ d₁L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_k_d2L : δ_k ≤ d₂L := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_k_d2G : δ_k ≤ d₂G := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ε₀_k := min ε_ng (min B₁.ε B₂.ε)
  have hε₀_k_pos : 0 < ε₀_k := lt_min hε_ng (lt_min B₁.ε_pos B₂.ε_pos)
  have hε₀_k_le : ε₀_k ≤ 1 / 16 := (min_le_left _ _).trans hε_ng_le
  obtain ⟨Φ_G, hΦ_G, _⟩ := exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one hδ_k_pos)
  obtain ⟨Φ_G_neg, hΦ_G_neg, _⟩ := exists_mobiusBoostZDiffeo (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one hδ_k_pos)
  obtain ⟨Ψ_L, hΨ_L, hΨ_N, hΨ_S, hΨ_eq⟩ := exists_neckPoleStretch δ_k hδ_k_pos
  refine ⟨{
    δ := δ_k, hδ_pos := hδ_k_pos, hδ_zone := hδ_k_zone
    ε₀ := ε₀_k, hε₀_pos := hε₀_k_pos, hε₀_le := hε₀_k_le
    Φ_G := Φ_G, hΦ_G := hΦ_G, Φ_G_neg := Φ_G_neg, hΦ_G_neg := hΦ_G_neg
    Ψ_L := Ψ_L, hΨ_L := hΨ_L, hΨ_N := hΨ_N, hΨ_S := hΨ_S, hΨ_eq := hΨ_eq
    mkNeck := fun ε hε hεle hb₀ hb₁ hb₂ => ?_ }⟩
  have hε_ng' : ε ≤ ε_ng := hεle.trans (min_le_left _ _)
  have hε_B1 : ε ≤ B₁.ε := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_B2 : ε ≤ B₂.ε := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_16 : ε ≤ 1 / 16 := hεle.trans hε₀_k_le
  have hr : 0 < δ_k * ε := mul_pos hδ_k_pos hε
  obtain ⟨N, hNε₁, hNε₂, hNψ₁, hNψ₂, hNinj₁, hNinj₂, hNbox₁, hNbox₂⟩ :=
    hmkN δ_k hδ_k_pos hδ_k_ng ε hε hε_ng' Φ_G Ψ_L hΦ_G hΨ_L hb₀ hb₁ hb₂ hr
  have hsh₁ := (hblend₁_sh δ_k hδ_k_pos hδ_k_sh1).2.2.2
  have hsh₂ := (hblend₂_sh δ_k hδ_k_pos hδ_k_sh2).2.2.2
  have hneck₁_mem (w : SphereS2) (v : ClosedD2) (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) :
      let z := neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1)
      z ∈ B₁.B_cyl ∧ B₁.Φ_final δ_k z ∈ step3GuideBox ρ₁_sh ∧
      N.ψ₁ z ∈ V (k, true) ∧ N.ψ₁ z ∉ Set.range (att (pairY k)).core := by
    intro z
    have hz_eq : z = neckModelMapZ (1 / 2) ε (w.1, v.1) := by dsimp only [z]; rw [hNε₁]
    have hz_cyl : z ∈ B₁.B_cyl := hz_eq ▸ B₁.neck_source_mem_cyl (Or.inl rfl) hε hε_B1 w v.1
      (hw.trans (by norm_num)) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))
    have hbox : B₁.Φ_final δ_k z ∈ step3GuideBox ρ₁_sh := hNbox₁ z hz_cyl
    have hthick : D_nf₁ (B₁.Φ_final δ_k z) ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
      hD₁box_sub ⟨B₁.Φ_final δ_k z, hbox₁_sub_cl hbox, rfl⟩
    refine ⟨hz_cyl, hbox, ?_, ?_⟩
    · rw [hNψ₁]; exact hE₁sub ⟨D_nf₁ (B₁.Φ_final δ_k z), hthick, rfl⟩
    · rw [hNψ₁]; intro hatt
      have h01 := (hD₁plane _).mp ((hE₁_sph _ hthick).mp (by rw [hs_k]; exact hatt))
      have hge : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        rw [hz_eq]
        exact (neckModelMapZ_blendCylinder (Or.inl rfl) hε hε_16 w v.1
          (hw.trans (by norm_num)) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))).1.le
      apply hsh₁ z hz_cyl hge
      ext i; fin_cases i
      · exact h01.1
      · exact h01.2
  have hneck₂_mem (w : SphereS2) (v : ClosedD2) (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) :
      let z := neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1)
      z ∈ B₂.B_cyl ∧ B₂.Φ_final δ_k z ∈ step3GuideBox ρ₂_sh ∧
      N.ψ₂ z ∈ V (k, false) ∧ N.ψ₂ z ∉ Set.range (att (pairY k)).core := by
    intro z
    have hw' : |w.1 2 - (-1 / 2)| ≤ 1 / 8 := by
      simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hw
    have hz_eq : z = neckModelMapZ (-1 / 2) ε (w.1, v.1) := by dsimp only [z]; rw [hNε₂]
    have hz_cyl : z ∈ B₂.B_cyl := hz_eq ▸ B₂.neck_source_mem_cyl (Or.inr rfl) hε hε_B2 w v.1
      (hw'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))
    have hbox : B₂.Φ_final δ_k z ∈ step3GuideBox ρ₂_sh := hNbox₂ z hz_cyl
    have hthick : D_nf₂ (B₂.Φ_final δ_k z) ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
      hD₂box_sub ⟨B₂.Φ_final δ_k z, hbox₂_sub_cl hbox, rfl⟩
    refine ⟨hz_cyl, hbox, ?_, ?_⟩
    · rw [hNψ₂]; exact hE₂sub ⟨D_nf₂ (B₂.Φ_final δ_k z), hthick, rfl⟩
    · rw [hNψ₂]; intro hatt
      have h01 := (hD₂plane _).mp ((hE₂_sph _ hthick).mp (by rw [hs_k]; exact hatt))
      have hge : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        rw [hz_eq]
        exact (neckModelMapZ_blendCylinder (Or.inr rfl) hε hε_16 w v.1
          (hw'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))).1.le
      apply hsh₂ z hz_cyl hge
      ext i; fin_cases i
      · exact h01.1
      · exact h01.2
  refine ⟨N, hNε₁, hNε₂,
    fun w v hw => ⟨(hneck₁_mem w v hw).2.2.1, (hneck₁_mem w v hw).2.2.2⟩,
    fun w v hw => ⟨(hneck₂_mem w v hw).2.2.1, (hneck₂_mem w v hw).2.2.2⟩,
    ?_, ?_, ?_, ?_⟩
  · -- `hNeck₁_inj`
    have hguide₁ : Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁) :=
      hNinj₁.mono fun z hz => show z ∈ B₁.B_cyl from
        ⟨hz.1, hz.2.1.trans (by linarith [hNε₁, hε_B1]), hz.2.2.trans (by linarith [hNε₁, hε_B1])⟩
    have hNε₁_le : N.ε₁ ≤ 1 / 16 := by rw [hNε₁]; exact hε_16
    exact (N.inj_core_neck1_extended hNε₁_le hguide₁).mono fun w (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) =>
      show |w.1 2 - 1 / 2| < 9 / 64 from lt_of_le_of_lt hw (by norm_num)
  · -- `hNeck₂_inj`
    have hguide₂ : Set.InjOn N.ψ₂ (smoothNeckGuideCylinder N.ε₂) :=
      hNinj₂.mono fun z hz => show z ∈ B₂.B_cyl from
        ⟨hz.1, hz.2.1.trans (by linarith [hNε₂, hε_B2]), hz.2.2.trans (by linarith [hNε₂, hε_B2])⟩
    have hNε₂_le : N.ε₂ ≤ 1 / 16 := by rw [hNε₂]; exact hε_16
    exact (N.inj_core_neck2_extended hNε₂_le hguide₂).mono fun w (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) =>
      show |w.1 2 + 1 / 2| < 9 / 64 from lt_of_le_of_lt hw (by norm_num)
  · -- `hNeck₁_avoid_rest`
    intro w₁ w₂ hw₁ hw₂ hEq
    rw [step3_doubleTube_core_neck1_c7 N hw₁] at hEq
    have hm₁ := hneck₁_mem w₁ z₀ hw₁
    set z := neckModelMapZ (1 / 2) N.ε₁ (w₁.1, (0 : Euc 2))
    have hz_eq : z = neckModelMapZ (1 / 2) ε (w₁.1, 0) := by dsimp only [z]; rw [hNε₁]
    have hbox_raw : B₁.Φ_final δ_k z ∈ step3GuideClosedBox ρ₁_raw :=
      step3GuideBox_subset_closedBox _ (step3GuideBox_mono (min_le_left _ _) hm₁.2.1)
    have hthick₁ : D_nf₁ (B₁.Φ_final δ_k z) ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
      hD₁box_sub ⟨B₁.Φ_final δ_k z, hbox₁_sub_cl hm₁.2.1, rfl⟩
    rcases hw₂ with hmid | hnorth | hsouth
    · obtain ⟨hc2, hlat2⟩ := step3_doubleTube_core_mid_c7 N hmid
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hmid.trans (by norm_num))⟩
      let w_raw : SphereS2 := Ψ_L.toHomeomorph w'
      have hrhs : (((L₀ k).reparamS2 Ψ_L).shiftFrame 0 (δ_k * ε) hr hb₀).core w' = (L₀ k).core w_raw := by
        change (L₀ k).framing (w_raw, ⟨0 + (δ_k * ε) • 0, _⟩) = (L₀ k).framing (w_raw, z₀)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [z₀]))
      rw [hrhs, hNψ₁] at hEq
      by_cases hpatch : 1 - η₁L < w_raw.1 2
      · obtain ⟨hq_lt, hq_inv⟩ := hpatch₁L w_raw hpatch
        let q := neckPolarGnomonic w_raw.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) B₁.r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_eq]; exact hq_lt.trans_le ha₁L_le
        have hFq : F₁₁ (euc4IncL_A6 q) = (L₀ k).core w_raw := by
          change (L₀ k).extMap (neckGnomonicInv 1 q, 0 + reflectV1Euc2CLE 0) = _
          rw [map_zero, add_zero, hq_inv]; exact (L₀ k).extMap_eq w_raw z₀
        have hEE : E_g (k, true) (D_nf₁ (B₁.Φ_final δ_k z)) = E_g (k, true) (D_nf₁ (B₁.H₁ (euc4IncL_A6 q))) := by
          change (E_g (k, true) ∘ D_nf₁) (B₁.Φ_final δ_k z) = (E_g (k, true) ∘ D_nf₁) (B₁.H₁ (euc4IncL_A6 q))
          rw [hB₁_F₁ _ hq_ball, hFq]; exact hEq
        have hΦeq := D_nf₁.injective (hE₁inj hthick₁ (hB₁_H₁mem _ hq_ball) hEE)
        rw [hz_eq] at hΦeq
        exact hiso₁L δ_k hδ_k_pos hδ_k_d1L ε hε hε_B1 w₁ hw₁ q w' hq_lt (abs_lt.mp hlat2).2
          (hq_inv.trans (hΨ_L w'.1)) hΦeq
      · push Not at hpatch
        exact hE₁_exc ⟨B₁.Φ_final δ_k z, hbox_raw, rfl⟩ (Or.inl ⟨w_raw, hpatch, hEq.symm⟩)
    · obtain ⟨hc2, hlat2⟩ := step3_doubleTube_core_north_c7 N hnorth
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩
      let w_raw : SphereS2 := Φ_G.toHomeomorph w'
      have hrhs : (((G₀ k).reparamS2 Φ_G).shiftFrame (v₁ k) (δ_k * ε) hr hb₁).core w' =
          (G_end (k, true)).core w_raw := by
        change (G₀ k).framing (w_raw, ⟨v₁ k + (δ_k * ε) • 0, _⟩) =
          (G₀ k).framing (w_raw, ⟨v₁ k + r₀ k • 0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      rw [hrhs, hNψ₁] at hEq
      by_cases hpatch : w_raw.1 2 < -1 + η₁G
      · obtain ⟨hq_lt, hq_inv⟩ := hpatch₁G w_raw hpatch
        let q := neckSouthStereo w_raw.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) B₁.r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_eq]; exact hq_lt.trans_le ha₁G_le
        have hFq : F₁₀ (euc4IncL_A6 q) = (G_end (k, true)).core w_raw := by
          rw [show F₁₀ (euc4IncL_A6 q) = (G₀ k).extMap (neckSouthStereoInv q, v₁ k) by
            simp only [F₁₀, step3CapFrameMap, euc4IncL_A6_apply, euc4PrjL_A6_apply, euc4PrjR_A6_apply,
              euc4ToEuc2Prod_euc2ProdToEuc4, ContinuousLinearEquiv.refl_apply, add_zero]]
          rw [hq_inv, (G₀ k).extMap_eq w_raw v₁_d]
          change (G₀ k).framing (w_raw, v₁_d) = (G₀ k).framing (w_raw, ⟨v₁ k + r₀ k • 0, _⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v₁_d]))
        have hEE : E_g (k, true) (D_nf₁ (B₁.Φ_final δ_k z)) = E_g (k, true) (D_nf₁ (B₁.H₀ (euc4IncL_A6 q))) := by
          change (E_g (k, true) ∘ D_nf₁) (B₁.Φ_final δ_k z) = (E_g (k, true) ∘ D_nf₁) (B₁.H₀ (euc4IncL_A6 q))
          rw [hB₁_F₀ _ hq_ball, hFq]; exact hEq
        have hΦeq := D_nf₁.injective (hE₁inj hthick₁ (hB₁_H₀mem _ hq_ball) hEE)
        rw [hz_eq] at hΦeq
        exact hiso₁G δ_k hδ_k_pos hδ_k_d1G ε hε hε_B1 w₁ hw₁ q w' hq_lt hlat2
          (hq_inv.trans (hΦ_G w'.1)) hΦeq
      · push Not at hpatch
        exact hE₁_exc ⟨B₁.Φ_final δ_k z, hbox_raw, rfl⟩ (Or.inr ⟨w_raw, hpatch, hEq.symm⟩)
    · obtain ⟨hc2, _⟩ := step3_doubleTube_core_south_c7 N hsouth
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩
      let w_raw : SphereS2 := Φ_G.toHomeomorph (reflectZSphereS2 w')
      have hrhs : ((((G₀ k).reparamS2 Φ_G).shiftFrame (v₂ k) (δ_k * ε) hr hb₂).reverseOrientZ4D).core w' =
          (G_end (k, false)).core w_raw := by
        change (G₀ k).framing (w_raw, ⟨v₂ k + (δ_k * ε) • reflectV0Euc2CLE 0, _⟩) =
          (G₀ k).framing (w_raw, ⟨v₂ k + r₀ k • 0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero]))
      rw [hrhs] at hEq
      have hinV : N.ψ₁ z ∈ closure (V (k, true)) := subset_closure hm₁.2.2.1
      have hinObs : (G_end (k, false)).core w_raw ∈ step3NeckGuideObstacle S_sys pair L₀ G_end Disc UL₀ UG₀ (k, true) :=
        Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, false), w_raw, (fun h => by cases h.1), rfl⟩))
      exact Set.disjoint_left.mp (hVobs_k true) hinV (hEq ▸ hinObs)
  · -- `hNeck₂_avoid_rest`
    intro w₁ w₂ hw₁ hw₂ hEq
    rw [step3_doubleTube_core_neck2_c7 N hw₁] at hEq
    have hm₂ := hneck₂_mem w₁ z₀ hw₁
    set z := neckModelMapZ (-1 / 2) N.ε₂ (w₁.1, (0 : Euc 2))
    have hz_eq : z = neckModelMapZ (-1 / 2) ε (w₁.1, 0) := by dsimp only [z]; rw [hNε₂]
    have hbox_raw : B₂.Φ_final δ_k z ∈ step3GuideClosedBox ρ₂_raw :=
      step3GuideBox_subset_closedBox _ (step3GuideBox_mono (min_le_left _ _) hm₂.2.1)
    have hthick₂ : D_nf₂ (B₂.Φ_final δ_k z) ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
      hD₂box_sub ⟨B₂.Φ_final δ_k z, hbox₂_sub_cl hm₂.2.1, rfl⟩
    rcases hw₂ with hmid | hnorth | hsouth
    · obtain ⟨hc2, hlat2⟩ := step3_doubleTube_core_mid_c7 N hmid
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hmid.trans (by norm_num))⟩
      let w_raw : SphereS2 := Ψ_L.toHomeomorph w'
      have hrhs : (((L₀ k).reparamS2 Ψ_L).shiftFrame 0 (δ_k * ε) hr hb₀).core w' = (L₀ k).core w_raw := by
        change (L₀ k).framing (w_raw, ⟨0 + (δ_k * ε) • 0, _⟩) = (L₀ k).framing (w_raw, z₀)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [z₀]))
      rw [hrhs, hNψ₂] at hEq
      by_cases hpatch : w_raw.1 2 < -1 + η₂L
      · obtain ⟨hq_lt, hq_inv⟩ := hpatch₂L w_raw hpatch
        let q := neckPolarGnomonic w_raw.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) B₂.r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_eq]; exact hq_lt.trans_le ha₂L_le
        have hFq : F₂₀ (euc4IncL_A6 q) = (L₀ k).core w_raw := by
          rw [show F₂₀ (euc4IncL_A6 q) = (L₀ k).extMap (neckGnomonicInv (-1) q, 0) by
            simp only [F₂₀, step3CapFrameMap, euc4IncL_A6_apply, euc4PrjL_A6_apply, euc4PrjR_A6_apply,
              euc4ToEuc2Prod_euc2ProdToEuc4, ContinuousLinearEquiv.refl_apply, add_zero]]
          rw [hq_inv]; exact (L₀ k).extMap_eq w_raw z₀
        have hEE : E_g (k, false) (D_nf₂ (B₂.Φ_final δ_k z)) = E_g (k, false) (D_nf₂ (B₂.H₀ (euc4IncL_A6 q))) := by
          change (E_g (k, false) ∘ D_nf₂) (B₂.Φ_final δ_k z) = (E_g (k, false) ∘ D_nf₂) (B₂.H₀ (euc4IncL_A6 q))
          rw [hB₂_F₀ _ hq_ball, hFq]; exact hEq
        have hΦeq := D_nf₂.injective (hE₂inj hthick₂ (hB₂_H₀mem _ hq_ball) hEE)
        rw [hz_eq] at hΦeq
        exact hiso₂L δ_k hδ_k_pos hδ_k_d2L ε hε hε_B2 w₁ hw₁ q w' hq_lt (by linarith [(abs_lt.mp hlat2).1])
          (hq_inv.trans (hΨ_L w'.1)) hΦeq
      · push Not at hpatch
        exact hE₂_exc ⟨B₂.Φ_final δ_k z, hbox_raw, rfl⟩ (Or.inl ⟨w_raw, hpatch, hEq.symm⟩)
    · obtain ⟨hc2, _⟩ := step3_doubleTube_core_north_c7 N hnorth
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩
      let w_raw : SphereS2 := Φ_G.toHomeomorph w'
      have hrhs : (((G₀ k).reparamS2 Φ_G).shiftFrame (v₁ k) (δ_k * ε) hr hb₁).core w' =
          (G_end (k, true)).core w_raw := by
        change (G₀ k).framing (w_raw, ⟨v₁ k + (δ_k * ε) • 0, _⟩) =
          (G₀ k).framing (w_raw, ⟨v₁ k + r₀ k • 0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      rw [hrhs] at hEq
      have hinV : N.ψ₂ z ∈ closure (V (k, false)) := subset_closure hm₂.2.2.1
      have hinObs : (G_end (k, true)).core w_raw ∈ step3NeckGuideObstacle S_sys pair L₀ G_end Disc UL₀ UG₀ (k, false) :=
        Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, true), w_raw, (fun h => by cases h.1), rfl⟩))
      exact Set.disjoint_left.mp (hVobs_k false) hinV (hEq ▸ hinObs)
    · obtain ⟨hc2, hlat2⟩ := step3_doubleTube_core_south_c7 N hsouth
      rw [hc2] at hEq
      let w' : SphereS2 := ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩
      let b_ref : SphereS2 := reflectZSphereS2 w'
      have hb_lat : -1 / 4 < b_ref.1 2 := by change -1 / 4 < -w'.1 2; linarith
      let w_raw : SphereS2 := Φ_G.toHomeomorph b_ref
      have hrhs : ((((G₀ k).reparamS2 Φ_G).shiftFrame (v₂ k) (δ_k * ε) hr hb₂).reverseOrientZ4D).core w' =
          (G_end (k, false)).core w_raw := by
        change (G₀ k).framing (w_raw, ⟨v₂ k + (δ_k * ε) • reflectV0Euc2CLE 0, _⟩) =
          (G₀ k).framing (w_raw, ⟨v₂ k + r₀ k • 0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero]))
      rw [hrhs, hNψ₂] at hEq
      by_cases hpatch : w_raw.1 2 < -1 + η₂G
      · obtain ⟨hq_lt, hq_inv⟩ := hpatch₂G w_raw hpatch
        let q := neckSouthStereo w_raw.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) B₂.r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_eq]; exact hq_lt.trans_le ha₂G_le
        have hFq : F₂₁ (euc4IncL_A6 q) = (G_end (k, false)).core w_raw := by
          change (G₀ k).extMap (neckSouthStereoInv q, v₂ k + (reflectV1Euc2CLE.trans reflectV0Euc2CLE) 0) =
            (G₀ k).framing (w_raw, ⟨v₂ k + r₀ k • 0, _⟩)
          rw [map_zero, add_zero, hq_inv, (G₀ k).extMap_eq w_raw v₂_d]
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v₂_d]))
        have hEE : E_g (k, false) (D_nf₂ (B₂.Φ_final δ_k z)) = E_g (k, false) (D_nf₂ (B₂.H₁ (euc4IncL_A6 q))) := by
          change (E_g (k, false) ∘ D_nf₂) (B₂.Φ_final δ_k z) = (E_g (k, false) ∘ D_nf₂) (B₂.H₁ (euc4IncL_A6 q))
          rw [hB₂_F₁ _ hq_ball, hFq]; exact hEq
        have hΦeq := D_nf₂.injective (hE₂inj hthick₂ (hB₂_H₁mem _ hq_ball) hEE)
        rw [hz_eq] at hΦeq
        exact hiso₂G δ_k hδ_k_pos hδ_k_d2G ε hε hε_B2 w₁ hw₁ q b_ref hq_lt hb_lat
          (hq_inv.trans (hΦ_G b_ref.1)) hΦeq
      · push Not at hpatch
        exact hE₂_exc ⟨B₂.Φ_final δ_k z, hbox_raw, rfl⟩ (Or.inr ⟨w_raw, hpatch, hEq.symm⟩)
end PerExcessNeck

/-! ## Section 3 — Fixed-Raw Smooth Double-Tubed Clifford Neck Witness Assembly -/

section FixedRawAssembly

private theorem exists_step3_preparedSmoothNeckWitness_fixedRaw_abstract_c7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D_end : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D_end eU) δ_in}
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (hSP : IsSmoothStablyParallelizable4D M)
    (orient : SmoothOrientation4D M)
    (A' : BKKPR20Step2Data5D hU Wctrl orient)
    (G : Step3GeometricDualPackage_A7 A'.belt A'.att)
    (hreg : ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M)
    (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    let Col := Classical.choice
      (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
    let F := G.toLocallyFiniteGeometry Col
    let X := step3_fixedRawGeometry A' F hSP
    Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  dsimp only
  set Col := Classical.choice (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
  set F := G.toLocallyFiniteGeometry Col
  set X := step3_fixedRawGeometry A' F hSP
  have hsub_Col : ∀ k : Col.χ, X.C.φ k '' whitneyModelOuterThickOpen ⊆
      Col.C.φ k '' whitneyModelOuterThickOpen := X.hsub
  -- Step 1: Locally finite canonical prepared input with opposite-signed arch intersections on `att`
  obtain ⟨I_raw, hdisc_lf_raw⟩ := exists_step3_fixedRawPreparedInput_locallyFinite (orient := orient) A' F hSP
  have hatt_inj : ∀ j : A'.κ, Function.Injective (A'.att j).core :=
    fun j => A'.combinedSphere_injective (Sum.inr j)
  have hatt_reg : ∀ (j : A'.κ) (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 ((A'.att j).framing (w, v)) ∘ annularSphereLocalFramedMap4D (A'.att j) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) :=
    fun j => A'.combinedSphere_bijective_fderiv (Sum.inr j)
  have homit : ∀ k : Col.χ,
      (A'.att (Col.pairY k)).core (G.s_dual (Sum.inr (Col.pairY k))) ∉
        X.C.φ k '' whitneyModelOuterThickOpen := by
    intro k hm
    have hhit : (A'.att (Col.pairY k)).core (G.s_dual (Sum.inr (Col.pairY k))) ∈
        Set.range (G.dual (Sum.inr (Col.pairY k))).core :=
      ⟨G.pole (Sum.inr (Col.pairY k)), (G.hit (Sum.inr (Col.pairY k))).symm⟩
    exact Set.disjoint_left.mp (Col.coll_disj_dual k (Sum.inr (Col.pairY k)))
      (subset_closure (hsub_Col k hm)) hhit
  obtain ⟨I₁, hdisc_eq1, hKW₁, hdiag₁, a_L, b_L, R_L, hR_lo, hR_hi, ha0, hb0, hyab, hzab, hapos,
    hpa₁, hpb₁, harch₁, hsigns₁⟩ :=
    canonical_preparedNeckInput_of_discs_oriented orient X.C X.S_big I_raw
      (fun _ => step3_zero_controlDiameter _ _) X.hbc hatt_inj hatt_reg
      (fun j => G.s_dual (Sum.inr j)) homit
  have hdisc_lf_fr : LocallyFinite (fun k => Set.range (I₁.discCInf k).framing) := by
    rw [hdisc_eq1]; exact hdisc_lf_raw
  have hdisc_lf_core : LocallyFinite (fun k => Set.range (I₁.discCInf k).core) :=
    hdisc_lf_fr.subset fun k _ ⟨u, hu⟩ => ⟨(u, z₀), hu⟩
  -- Step 2: Align `a_L, b_L` to `northPoleS2, southPoleS2` once and extract `sL_N`, `sL_frame`
  obtain ⟨Φ_L, hΦ_LN, hΦ_LS, hΦ_Leq⟩ := exists_mobiusAlignHitPair a_L b_L ha0 hb0 hyab hzab hapos
  let L₀ : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => (I₁.L k).reparamS2 Φ_L
  have hL₀_bij : ∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((L₀ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L₀ k) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) :=
    fun k => (I₁.L k).reparamS2_bijective_fderiv Φ_L (I₁.L_bij k)
  have hL₀_N (k : Col.χ) : (L₀ k).core northPoleS2 = X.C.φ k (step3CanonicalArchPt R_L true) := by
    change (I₁.L k).core (Φ_L.toHomeomorph northPoleS2) = _
    rw [hΦ_LN]; exact hpa₁ k
  have hL₀_S (k : Col.χ) : (L₀ k).core southPoleS2 = X.C.φ k (step3CanonicalArchPt R_L false) := by
    change (I₁.L k).core (Φ_L.toHomeomorph southPoleS2) = _
    rw [hΦ_LS]; exact hpb₁ k
  have hL₀_arch (k : Col.χ) (w : SphereS2) :
      (L₀ k).core w ∈ Set.range (A'.att (Col.pairY k)).core ↔ w = northPoleS2 ∨ w = southPoleS2 := by
    change (I₁.L k).core (Φ_L.toHomeomorph w) ∈ _ ↔ _
    rw [harch₁ k, ← hΦ_LN, ← hΦ_LS]
    simp only [Φ_L.toHomeomorph.injective.eq_iff]
  have hL₀_signs : ∀ k : Col.χ, ∃ qN qS : SphereS2,
      (A'.att (Col.pairY k)).core qN = (L₀ k).core northPoleS2 ∧
      (A'.att (Col.pairY k)).core qS = (L₀ k).core southPoleS2 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN) (sphereLocalCoord4D northPoleS2) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN) (sphereLocalCoord4D northPoleS2) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qS)
        (annularSphereLocalCoreMap4D (L₀ k) southPoleS2) (sphereLocalCoord4D qS) (sphereLocalCoord4D southPoleS2) := by
    intro k
    obtain ⟨qN, qS, hqN, hqS, hne, hopp⟩ := hsigns₁ k
    have hqN' : (A'.att (Col.pairY k)).core qN = (L₀ k).core northPoleS2 := by
      change _ = (I₁.L k).core (Φ_L.toHomeomorph northPoleS2); rw [hΦ_LN]; exact hqN
    have hqS' : (A'.att (Col.pairY k)).core qS = (L₀ k).core southPoleS2 := by
      change _ = (I₁.L k).core (Φ_L.toHomeomorph southPoleS2); rw [hΦ_LS]; exact hqS
    have htrN : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D qN) (sphereLocalCoord4D northPoleS2) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN)
        (annularSphereLocalCoreMap4D (I₁.L k) a_L) (sphereLocalCoord4D qN) (sphereLocalCoord4D a_L) := by
      have hEq : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qN (sphereLocalCoord4D qN) =
          (I₁.L k).core (Φ_L.toHomeomorph northPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, hΦ_LN]; exact hqN
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (I₁.L k) Φ_L _ northPoleS2 hEq, hΦ_LN]
    have htrS : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qS)
        (annularSphereLocalCoreMap4D (L₀ k) southPoleS2) (sphereLocalCoord4D qS) (sphereLocalCoord4D southPoleS2) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qS)
        (annularSphereLocalCoreMap4D (I₁.L k) b_L) (sphereLocalCoord4D qS) (sphereLocalCoord4D b_L) := by
      have hEq : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) qS (sphereLocalCoord4D qS) =
          (I₁.L k).core (Φ_L.toHomeomorph southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, hΦ_LS]; exact hqS
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (I₁.L k) Φ_L _ southPoleS2 hEq, hΦ_LS]
    exact ⟨qN, qS, hqN', hqS', htrN ▸ hne, by rw [htrN, htrS]; exact hopp⟩
  choose qN_L qS_L hqN_L hqS_L hne_L hopp_L using hL₀_signs
  let sL_N : Col.χ → ℤ := fun k =>
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN_L k))
      (annularSphereLocalCoreMap4D (L₀ k) northPoleS2) (sphereLocalCoord4D (qN_L k)) (sphereLocalCoord4D northPoleS2)
  let sL_frame : Col.χ → ℤ := fun k => step3AnnularFrameSign orient (L₀ k) northPoleS2 z₀
  have hsLN_pm : ∀ k, -sL_N k = 1 ∨ -sL_N k = -1 := fun k => by
    rcases step3_sign_eq_pm_one_of_ne_zero_c7 orient _ _ _ _ (hne_L k) with h | h <;> simp [sL_N, h]
  have hsLf_pm : ∀ k, sL_frame k = 1 ∨ sL_frame k = -1 :=
    fun k => step3_annularFrameSign_pm_one_c7 orient (L₀ k) northPoleS2 z₀ (hL₀_bij k northPoleS2 z₀)
  -- Step 3: Build the full generic transversal partner family via Close7 Module 2!
  have hdisc_bdy_Ocol : ∀ k : Col.χ, Set.range (X.C.b_int k).map ⊆
      ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) := by
    intro k; rintro _ ⟨q, rfl⟩
    refine mem_iUnion.mpr ⟨k, subset_closure (hsub_Col k ?_)⟩
    exact ⟨whitneyInnerParam q.1,
      whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩
  have hdisc_avoid_Osph : ∀ (k : Col.χ) (u : ClosedD2), (I₁.discCInf k).core u ∉
      ⋃ i, Set.range (SmoothOuterCollarSystem.sph A'.belt A'.att i).core :=
    fun k u => I₁.disc_core_avoid_originalSpheres X.hbs k u
  obtain ⟨P⟩ := exists_step3_genericPartnerFamily_c7 orient G Col
    (fun j => hreg (Sum.inr j)) hatt_inj I₁.discCInf hdisc_lf_core hdisc_bdy_Ocol hdisc_avoid_Osph
    (fun k => -sL_N k) sL_frame hsLN_pm hsLf_pm
  -- Step 4: Construct pairwise disjoint, locally finite oriented guide tubes on `X.S_sys`
  let pair : Col.χ → A'.ι ⊕ A'.κ := fun k => Sum.inr (Col.pairY k)
  let lp : Col.χ × Bool → SphereS2 := fun q => if q.2 then northPoleS2 else southPoleS2
  let gp : Col.χ × Bool → SphereS2 := fun _ => southPoleS2
  let G_end : Col.χ × Bool → AnnularCInfFramedSphere M ∅ := fun q =>
    if q.2 then (P.G₀ q.1).shiftFrame (P.v₁ q.1) (P.r₀ q.1) (P.hr₀ q.1) (P.hb₁ q.1)
    else (P.G₀ q.1).shiftFrame (P.v₂ q.1) (P.r₀ q.1) (P.hr₀ q.1) (P.hb₂ q.1)
  have hL_pt (q : Col.χ × Bool) : (L₀ q.1).core (lp q) = X.C.φ q.1 (step3CanonicalArchPt R_L q.2) := by
    rcases q with ⟨k, b⟩; cases b
    · exact hL₀_S k
    · exact hL₀_N k
  have hGend_core_true (k : Col.χ) : (G_end (k, true)).core southPoleS2 =
      (P.G₀ k).framing (southPoleS2, ⟨P.v₁ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₁ k])⟩) := by
    change (P.G₀ k).framing (southPoleS2, ⟨P.v₁ k + P.r₀ k • 0, _⟩) = _
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hGend_core_false (k : Col.χ) : (G_end (k, false)).core southPoleS2 =
      (P.G₀ k).framing (southPoleS2, ⟨P.v₂ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₂ k])⟩) := by
    change (P.G₀ k).framing (southPoleS2, ⟨P.v₂ k + P.r₀ k • 0, _⟩) = _
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hG_pt_in_att (q : Col.χ × Bool) : (G_end q).core (gp q) ∈ Set.range (X.S_sys.sph (pair q.1)).core := by
    rw [X.hs]; rcases q with ⟨k, b⟩; cases b
    · rw [show gp (k, false) = southPoleS2 from rfl, hGend_core_false]
      exact (P.G₀_pole_in_att k ⟨P.v₂ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₂ k])⟩).1
    · rw [show gp (k, true) = southPoleS2 from rfl, hGend_core_true]
      exact (P.G₀_pole_in_att k ⟨P.v₁ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₁ k])⟩).1
  have hL_pt_in_att (q : Col.χ × Bool) : (L₀ q.1).core (lp q) ∈ Set.range (X.S_sys.sph (pair q.1)).core := by
    rw [X.hs, hL_pt]; exact step3CanonicalArchPt_in_att X.C hR_lo hR_hi q.1 q.2
  have hObsCol_sub_Ocol : X.S_sys.ObsCol ⊆ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) := by
    intro m hm
    obtain ⟨l, hl⟩ := mem_iUnion.mp hm
    rw [X.hc l] at hl
    obtain ⟨z, hz, rfl⟩ := hl
    exact mem_iUnion.mpr ⟨l, subset_closure (hsub_Col l ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' hz, rfl⟩)⟩
  have hL_pt_good (q : Col.χ × Bool) : (L₀ q.1).core (lp q) ∉
      (⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ pair q.1} : Set (A'.ι ⊕ A'.κ)), Set.range (X.S_sys.sph j).core) ∪
      X.S_sys.ObsCol := by
    rw [hL_pt]; rintro (h | h)
    · exact step3CanonicalArchPt_avoid_other X.C hR_lo hR_hi q.1 q.2 (by simpa only [X.hs] using h)
    · apply step3CanonicalArchPt_avoid_small X.C hR_lo hR_hi q.1 q.2
      simpa only [AnnularSphereCollarDualSystem.ObsCol, X.hc] using h
  have hG_pt_good (q : Col.χ × Bool) : (G_end q).core (gp q) ∉
      (⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ pair q.1} : Set (A'.ι ⊕ A'.κ)), Set.range (X.S_sys.sph j).core) ∪
      X.S_sys.ObsCol := by
    rintro (h | h)
    · rcases q with ⟨k, b⟩; cases b
      · rw [show gp (k, false) = southPoleS2 from rfl, hGend_core_false] at h
        exact (P.G₀_pole_in_att k ⟨P.v₂ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₂ k])⟩).2
          (Or.inr (by simpa only [X.hs] using h))
      · rw [show gp (k, true) = southPoleS2 from rfl, hGend_core_true] at h
        exact (P.G₀_pole_in_att k ⟨P.v₁ k, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k, P.hb₁ k])⟩).2
          (Or.inr (by simpa only [X.hs] using h))
    · have hmem : (G_end q).core (gp q) ∈ Set.range (P.G₀ q.1).framing := by
        rcases q with ⟨k, b⟩; cases b
        · rw [show gp (k, false) = southPoleS2 from rfl, hGend_core_false]; exact ⟨_, rfl⟩
        · rw [show gp (k, true) = southPoleS2 from rfl, hGend_core_true]; exact ⟨_, rfl⟩
      exact P.G₀_avoid_Ocol q.1 hmem (hObsCol_sub_Ocol h)
  have hL_pt_inj : Function.Injective (fun q : Col.χ × Bool => (L₀ q.1).core (lp q)) := by
    intro q t hEq
    exact step3CanonicalArchPt_global_injective X.C hR_lo hR_hi ((hL_pt q).symm.trans (hEq.trans (hL_pt t)))
  have hG_pt_inj : Function.Injective (fun q : Col.χ × Bool => (G_end q).core (gp q)) := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
    change (G_end (k₁, b₁)).core (gp (k₁, b₁)) = (G_end (k₂, b₂)).core (gp (k₂, b₂)) at hEq
    have hmem₁ : (G_end (k₁, b₁)).core (gp (k₁, b₁)) ∈
        Set.range (fun v : ClosedD2 => (P.G₀ k₁).framing (southPoleS2, v)) := by
      cases b₁
      · exact ⟨⟨P.v₂ k₁, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k₁, P.hb₂ k₁])⟩, by
          change (P.G₀ k₁).framing (southPoleS2, ⟨P.v₂ k₁, _⟩) = (P.G₀ k₁).framing (southPoleS2, ⟨P.v₂ k₁ + P.r₀ k₁ • 0, _⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp))⟩
      · exact ⟨⟨P.v₁ k₁, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k₁, P.hb₁ k₁])⟩, by
          change (P.G₀ k₁).framing (southPoleS2, ⟨P.v₁ k₁, _⟩) = (P.G₀ k₁).framing (southPoleS2, ⟨P.v₁ k₁ + P.r₀ k₁ • 0, _⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp))⟩
    have hmem₂ : (G_end (k₂, b₂)).core (gp (k₂, b₂)) ∈
        Set.range (fun v : ClosedD2 => (P.G₀ k₂).framing (southPoleS2, v)) := by
      cases b₂
      · exact ⟨⟨P.v₂ k₂, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k₂, P.hb₂ k₂])⟩, by
          change (P.G₀ k₂).framing (southPoleS2, ⟨P.v₂ k₂, _⟩) = (P.G₀ k₂).framing (southPoleS2, ⟨P.v₂ k₂ + P.r₀ k₂ • 0, _⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp))⟩
      · exact ⟨⟨P.v₁ k₂, mem_closedBall_zero_iff.mpr (by linarith [P.hr₀ k₂, P.hb₁ k₂])⟩, by
          change (P.G₀ k₂).framing (southPoleS2, ⟨P.v₁ k₂, _⟩) = (P.G₀ k₂).framing (southPoleS2, ⟨P.v₁ k₂ + P.r₀ k₂ • 0, _⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp))⟩
    have hk : k₁ = k₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (P.G₀_pole_pw hne) hmem₁ (hEq ▸ hmem₂)
    subst hk
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have hv := congrArg Subtype.val (P.G₀_pole_inj k₁ hEq)
      change P.v₂ k₁ + P.r₀ k₁ • (0 : Euc 2) = P.v₁ k₁ + P.r₀ k₁ • (0 : Euc 2) at hv
      simp only [smul_zero, add_zero] at hv; exact P.hv_ne k₁ hv.symm
    · exfalso
      have hv := congrArg Subtype.val (P.G₀_pole_inj k₁ hEq)
      change P.v₁ k₁ + P.r₀ k₁ • (0 : Euc 2) = P.v₂ k₁ + P.r₀ k₁ • (0 : Euc 2) at hv
      simp only [smul_zero, add_zero] at hv; exact P.hv_ne k₁ hv
    · rfl
  have hLG_ne (q t : Col.χ × Bool) : (L₀ q.1).core (lp q) ≠ (G_end t).core (gp t) := by
    intro hEq
    have hL_in : (L₀ q.1).core (lp q) ∈ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) :=
      mem_iUnion.mpr ⟨q.1, subset_closure (hsub_Col q.1 (by rw [hL_pt]; exact ⟨_, step3CanonicalArchPt_thick hR_lo hR_hi q.2, rfl⟩))⟩
    have hG_in : (G_end t).core (gp t) ∈ Set.range (P.G₀ t.1).framing := by
      rcases t with ⟨k, b⟩; cases b
      · rw [show gp (k, false) = southPoleS2 from rfl, hGend_core_false]; exact ⟨_, rfl⟩
      · rw [show gp (k, true) = southPoleS2 from rfl, hGend_core_true]; exact ⟨_, rfl⟩
    exact P.G₀_avoid_Ocol t.1 hG_in (hEq ▸ hL_in)
  obtain ⟨x_g, hx_eq, hx_reg, hx_inj⟩ :=
    exists_step3NeckGuideEndpointParams X.S_sys pair
      (fun q => (L₀ q.1).core (lp q)) (fun q => (G_end q).core (gp q))
      hL_pt_in_att hG_pt_in_att hL_pt_good hG_pt_good
      (step3NeckEndpoint_injective hL_pt_inj hG_pt_inj hLG_ne)
  have hfin_pair : ∀ i : A'.ι ⊕ A'.κ, {k : Col.χ | pair k = i}.Finite := by
    intro i; cases i with
    | inl x => exact Set.finite_empty.subset (fun _ hk => Sum.inr_ne_inl hk)
    | inr j =>
      refine (X.C.φ_lf.finite_nonempty_inter_compact (isCompact_range (A'.att j).core.continuous)).subset ?_
      intro k hk
      have hjk : Col.pairY k = j := Sum.inr.inj hk
      refine ⟨X.C.φ k (step3CanonicalArchPt R_L true), ⟨_, step3CanonicalArchPt_thick hR_lo hR_hi true, rfl⟩, ?_⟩
      rw [← hjk]; exact step3CanonicalArchPt_in_att X.C hR_lo hR_hi k true
  have hne_reg : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i).Nonempty := fun i => by
    refine ⟨G.s_dual i, ?_⟩
    change (X.S_sys.sph i).core (G.s_dual i) ∉ _ ∪ X.S_sys.ObsCol
    rw [X.hs]; rintro (h | h)
    · exact G.hit_out_sph i h
    · have hmem := hObsCol_sub_Ocol h
      obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (Col.coll_disj_dual k i) hk ⟨G.pole i, (G.hit i).symm⟩
  have hproper_reg : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i)ᶜ.Nonempty := fun i => by
    cases i with
    | inl x =>
      refine ⟨θ_S x, ?_⟩
      change ¬ ((X.S_sys.sph (Sum.inl x)).core (θ_S x) ∉ _ ∪ X.S_sys.ObsCol)
      push Not; left; rw [X.hs]
      refine mem_iUnion₂.mpr ⟨Sum.inr (A'.perm x), Sum.inr_ne_inl, ?_⟩
      exact ⟨θ_T x, (hpT x).trans (hpS x).symm⟩
    | inr y =>
      let x := A'.perm.symm y
      refine ⟨θ_T x, ?_⟩
      change ¬ ((X.S_sys.sph (Sum.inr y)).core (θ_T x) ∉ _ ∪ X.S_sys.ObsCol)
      push Not; left; rw [X.hs]
      refine mem_iUnion₂.mpr ⟨Sum.inl x, Sum.inl_ne_inr, ?_⟩
      have hpy : A'.perm x = y := A'.perm.apply_symm_apply y
      exact ⟨θ_S x, (hpS x).trans (by rw [← hpT x, hpy]; rfl)⟩
  have hLonly : ∀ (k : Col.χ) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (L₀ k).core w ∈ Set.range (X.S_sys.sph i).core → i = pair k ∧ ∃ b : Bool, w = lp (k, b) := by
    intro k w i hh
    rw [X.hs] at hh
    refine step3CanonicalL_only_hits X.C L₀ lp hR_lo hR_hi
      (fun k' w' hkw => hKW₁ k' (Φ_L.toHomeomorph w') z₀ hkw) hL_pt
      (fun k' w' hatt => by
        rcases (hL₀_arch k' w').mp hatt with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩) k w i hh
  have hGonly : ∀ (q : Col.χ × Bool) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (G_end q).core w ∈ Set.range (X.S_sys.sph i).core → i = pair q.1 ∧ w = gp q := by
    intro q w i hh
    rw [X.hs] at hh
    have hw_sp : w = southPoleS2 := by
      by_contra hne
      rcases q with ⟨k, b⟩; cases b
      · exact P.G₀_avoid_Osph_off_pole k w ⟨P.v₂ k + P.r₀ k • 0, _⟩ hne (mem_iUnion.mpr ⟨i, hh⟩)
      · exact P.G₀_avoid_Osph_off_pole k w ⟨P.v₁ k + P.r₀ k • 0, _⟩ hne (mem_iUnion.mpr ⟨i, hh⟩)
    subst hw_sp
    refine ⟨?_, rfl⟩
    by_contra hne
    exact hG_pt_good q (Or.inl (mem_iUnion₂.mpr ⟨i, hne, by simpa only [X.hs] using hh⟩))
  have hLlf : LocallyFinite (fun k => Set.range (L₀ k).core) :=
    X.C.φ_lf.subset fun k => ((L₀ k).range_core_subset.trans (by
      rw [show L₀ k = (I₁.L k).reparamS2 Φ_L from rfl, AnnularCInfFramedSphere.reparamS2_range_framing]
      exact I₁.L_sub_thick k))
  have hGlf : LocallyFinite (fun q : Col.χ × Bool => Set.range (G_end q).core) := by
    intro x
    obtain ⟨Ux, hUx, hfinx⟩ := P.G₀_lf x
    refine ⟨Ux, hUx, (hfinx.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k, b⟩ ⟨y, hyG, hyU⟩
    refine ⟨⟨y, ?_, hyU⟩, mem_univ b⟩
    cases b
    · exact (P.G₀ k).shiftFrame_range_subset (P.v₂ k) (P.r₀ k) (P.hr₀ k) (P.hb₂ k) ((G_end (k, false)).range_core_subset hyG)
    · exact (P.G₀ k).shiftFrame_range_subset (P.v₁ k) (P.r₀ k) (P.hr₀ k) (P.hb₁ k) ((G_end (k, true)).range_core_subset hyG)
  let Disc : Set M := ⋃ k, Set.range (I₁.discCInf k).core
  have hDisc_cl : IsClosed Disc :=
    hdisc_lf_core.isClosed_iUnion fun k => (isCompact_range (I₁.discCInf k).core.continuous).isClosed
  have hDisc_sph : ∀ i, Disjoint Disc (Set.range (X.S_sys.sph i).core) := fun i => by
    rw [Set.disjoint_left]; rintro x hx hS
    obtain ⟨k, u, rfl⟩ := mem_iUnion.mp hx
    exact hdisc_avoid_Osph k u (mem_iUnion.mpr ⟨i, X.hs ▸ hS⟩)
  let UL₀ : Col.χ × Bool → Set SphereS2 := fun q =>
    if q.2 then {w : SphereS2 | 1 / 2 < w.1 2} else {w : SphereS2 | w.1 2 < -1 / 2}
  let UG₀ : Col.χ × Bool → Set SphereS2 := fun _ => {w : SphereS2 | w.1 2 < -1 / 2}
  have hUL₀_open : ∀ q, IsOpen (UL₀ q) := fun q => by
    dsimp only [UL₀]; split_ifs
    · exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    · exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  have hUG₀_open : ∀ q, IsOpen (UG₀ q) := fun _ =>
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  have hUL₀_hit : ∀ q, lp q ∈ UL₀ q := fun ⟨k, b⟩ => by cases b <;> norm_num [UL₀, lp, northPoleS2, southPoleS2]
  have hUG₀_hit : ∀ q, gp q ∈ UG₀ q := fun _ => by norm_num [UG₀, gp, southPoleS2]
  obtain ⟨V, ρ_g, E_g, inv_g, ε_sgn, hVc, hVpw, hVlf, hVobs, hEg⟩ :=
    exists_step3NeckGuideTubes_oriented orient X.S_sys pair L₀ G_end lp gp x_g
      hfin_pair hx_inj hx_reg hne_reg hproper_reg
      (fun q => by rcases q with ⟨k, b⟩; rw [hx_eq (k, b) b]; simp [step3NeckEndpoint])
      (fun q => by rcases q with ⟨k, b⟩; rw [hx_eq (k, b) (!b)]; cases b <;> simp [step3NeckEndpoint])
      hLonly hGonly hLlf hGlf Disc hDisc_cl hDisc_sph UL₀ UG₀ hUL₀_open hUG₀_open hUL₀_hit hUG₀_hit
  -- Step 5 & 6: Build `PerExcessNeckPkg_c7` for every `k : Col.χ`
  have hPerK : ∀ k : Col.χ, Nonempty (PerExcessNeckPkg_c7 (att := A'.att) (pairY := Col.pairY) L₀ P.G₀ P.v₁ P.v₂ P.δ_zone V k) :=
    fun k => build_perExcessNeckPkg_c7 orient A'.att X.S_sys Col.pairY L₀ P.G₀ P.v₁ P.v₂ P.r₀ P.δ_zone
      P.hr₀ P.hb₁ P.hb₂ V ρ_g E_g inv_g ε_sgn x_g Disc k
      (by rw [X.hs]; rfl) (hatt_inj (Col.pairY k)) (hL₀_bij k) (hL₀_arch k)
      (qN_L k) (qS_L k) (hqN_L k) (hqS_L k) (hne_L k) (hopp_L k)
      (P.G₀_bij k) (P.G₀_frameSign k) (P.hδ_zone_pos k)
      (P.gPos_pole_hit k).2 (P.gNeg_base_pole_hit k).2
      (fun b w hw => (hGonly (k, b) w (pair k) hw).2)
      (fun b d => hx_eq (k, b) d) (fun b => hVobs (k, b)) (fun b => hEg (k, b))
  -- Step 7: Choose `pkg k`, adapt `I_final` via `adapt_poleAligned_L_c7`, choose `ε k` and `N k`!
  let pkg : ∀ k : Col.χ, PerExcessNeckPkg_c7 (att := A'.att) (pairY := Col.pairY) L₀ P.G₀ P.v₁ P.v₂ P.δ_zone V k :=
    fun k => Classical.choice (hPerK k)
  obtain ⟨η_L, hη_L_pos, hAdapt⟩ := adapt_poleAligned_L_c7 orient X.C X.S_big I₁ hKW₁ hdiag₁ a_L b_L harch₁
    Φ_L hΦ_LN hΦ_LS hΦ_Leq (fun k => (pkg k).Ψ_L) (fun k => (pkg k).hΨ_N) (fun k => (pkg k).hΨ_S) (fun k => (pkg k).hΨ_eq)
  let ε_fin : Col.χ → ℝ := fun k => min (pkg k).ε₀ (min (P.r₀ k) (min (η_L k) 1) / (pkg k).δ)
  have hε_fin_pos : ∀ k, 0 < ε_fin k := fun k =>
    lt_min (pkg k).hε₀_pos (div_pos (lt_min (P.hr₀ k) (lt_min (hη_L_pos k) one_pos)) (pkg k).hδ_pos)
  have hε_fin_le : ∀ k, ε_fin k ≤ (pkg k).ε₀ := fun k => min_le_left _ _
  let r₀_fin : Col.χ → ℝ := fun k => (pkg k).δ * ε_fin k
  have hr₀_fin_pos : ∀ k, 0 < r₀_fin k := fun k => mul_pos (pkg k).hδ_pos (hε_fin_pos k)
  have hr₀_fin_bd : ∀ k, r₀_fin k ≤ min (P.r₀ k) (min (η_L k) 1) := fun k => by
    have h := (min_le_right _ _ : ε_fin k ≤ min (P.r₀ k) (min (η_L k) 1) / (pkg k).δ)
    have hmul := mul_le_mul_of_nonneg_left h (pkg k).hδ_pos.le
    rwa [mul_div_cancel₀ _ (pkg k).hδ_pos.ne'] at hmul
  have hr₀_fin_P : ∀ k, r₀_fin k ≤ P.r₀ k := fun k => (hr₀_fin_bd k).trans (min_le_left _ _)
  have hr₀_fin_η : ∀ k, r₀_fin k ≤ η_L k := fun k => ((hr₀_fin_bd k).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr₀_fin_1 : ∀ k, r₀_fin k ≤ 1 := fun k => ((hr₀_fin_bd k).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hb₀_fin : ∀ k, ‖(0 : Euc 2)‖ + r₀_fin k ≤ 1 := fun k => by simpa using hr₀_fin_1 k
  have hb₁_fin : ∀ k, ‖P.v₁ k‖ + r₀_fin k ≤ 1 := fun k => by linarith [hr₀_fin_P k, P.hb₁ k]
  have hb₂_fin : ∀ k, ‖P.v₂ k‖ + r₀_fin k ≤ 1 := fun k => by linarith [hr₀_fin_P k, P.hb₂ k]
  obtain ⟨I_final, hIf_disc, hIf_L⟩ := hAdapt r₀_fin hr₀_fin_pos hr₀_fin_η hr₀_fin_1
  let G_fin : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => (P.G₀ k).reparamS2 (pkg k).Φ_G
  have hN_ex : ∀ k : Col.χ,
      ∃ N : SmoothDoubleTubeNeckData (I_final.L k) (G_fin k) (P.v₁ k) (P.v₂ k) (r₀_fin k)
        (hr₀_fin_pos k) (hb₁_fin k) (hb₂_fin k),
        N.ε₁ = ε_fin k ∧ N.ε₂ = ε_fin k ∧
        (∀ (w : SphereS2) (v : ClosedD2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
          N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1)) ∈ V (k, true) ∧
          N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1)) ∉ Set.range (A'.att (Col.pairY k)).core) ∧
        (∀ (w : SphereS2) (v : ClosedD2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
          N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1)) ∈ V (k, false) ∧
          N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1)) ∉ Set.range (A'.att (Col.pairY k)).core) ∧
        Set.InjOn N.toAnnularCInfFramedSphere.core {w | |w.1 2 - 1 / 2| ≤ 1 / 8} ∧
        Set.InjOn N.toAnnularCInfFramedSphere.core {w | |w.1 2 + 1 / 2| ≤ 1 / 8} ∧
        (∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
          (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
          N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂) ∧
        (∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
          (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
          N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂) := fun k => by
    have hL_eq : I_final.L k = ((L₀ k).reparamS2 (pkg k).Ψ_L).shiftFrame 0 (r₀_fin k) (hr₀_fin_pos k) (hb₀_fin k) := hIf_L k
    rw [hL_eq]
    exact (pkg k).mkNeck (ε_fin k) (hε_fin_pos k) (hε_fin_le k) (hb₀_fin k) (hb₁_fin k) (hb₂_fin k)
  choose N hNε₁ hNε₂ hN1_V hN2_V hN1_inj hN2_inj hN1_rest hN2_rest using hN_ex
  -- Step 8: Assemble EVERY field of `SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf I_final.L`!
  -- Shorthands and clean reduction lemmas for `gPos_fin` / `gNeg_fin` vs `gPos_base` / `gNeg_base`
  let gP_base (k : Col.χ) := (P.G₀ k).shiftFrame (P.v₁ k) (P.r₀ k) (P.hr₀ k) (P.hb₁ k)
  let gN_base (k : Col.χ) := ((P.G₀ k).shiftFrame (P.v₂ k) (P.r₀ k) (P.hr₀ k) (P.hb₂ k)).reverseOrientZ4D
  let gP_fin (k : Col.χ) := (G_fin k).shiftFrame (P.v₁ k) (r₀_fin k) (hr₀_fin_pos k) (hb₁_fin k)
  let gN_fin (k : Col.χ) := ((G_fin k).shiftFrame (P.v₂ k) (r₀_fin k) (hr₀_fin_pos k) (hb₂_fin k)).reverseOrientZ4D
  have hgP_core (k : Col.χ) (w : SphereS2) : (gP_fin k).core w = ((gP_base k).reparamS2 (pkg k).Φ_G).core w := by
    rw [show gP_fin k = ((P.G₀ k).reparamS2 (pkg k).Φ_G).shiftFrame (P.v₁ k) (r₀_fin k) (hr₀_fin_pos k) (hb₁_fin k) from rfl,
      annular_reparamS2_shiftFrame_core_c7]
    exact DFunLike.congr_fun (annular_shiftFrame_radius_core_eq_c7 (P.G₀ k) (P.v₁ k) (hr₀_fin_pos k) (P.hr₀ k) (hb₁_fin k) (P.hb₁ k)) _
  have hgP_loc (k : Col.χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (gP_fin k) w = annularSphereLocalCoreMap4D ((gP_base k).reparamS2 (pkg k).Φ_G) w := by
    rw [show gP_fin k = ((P.G₀ k).reparamS2 (pkg k).Φ_G).shiftFrame (P.v₁ k) (r₀_fin k) (hr₀_fin_pos k) (hb₁_fin k) from rfl,
      annular_reparamS2_shiftFrame_localCoreMap_c7]
    funext u
    change (P.G₀ k).extMap ((pkg k).Φ_G.toFun (unitVec3 (sphereLocalParam4D w u)), P.v₁ k + r₀_fin k • 0) =
      (P.G₀ k).extMap ((pkg k).Φ_G.toFun (unitVec3 (sphereLocalParam4D w u)), P.v₁ k + P.r₀ k • 0)
    simp
  have hgN_core (k : Col.χ) (w : SphereS2) : (gN_fin k).core w = ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core w := by
    rw [show gN_fin k = (((P.G₀ k).reparamS2 (pkg k).Φ_G).shiftFrame (P.v₂ k) (r₀_fin k) (hr₀_fin_pos k) (hb₂_fin k)).reverseOrientZ4D from rfl,
      annular_reparamS2_shiftFrame_reverseOrientZ4D_core_c7 (P.G₀ k) (pkg k).Φ_G (pkg k).Φ_G_neg (pkg k).hΦ_G (pkg k).hΦ_G_neg]
    exact DFunLike.congr_fun (annular_shiftFrame_reverseOrientZ4D_radius_core_eq_c7 (P.G₀ k) (P.v₂ k)
      (hr₀_fin_pos k) (P.hr₀ k) (hb₂_fin k) (P.hb₂ k)) _
  have hΦ_mob_eq (k : Col.χ) (w : SphereS2) :
      ((pkg k).Φ_G.toHomeomorph w : SphereS2) =
        ⟨mobiusBoostZ (mobiusSouthParam (pkg k).δ) w.1,
          mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one (pkg k).hδ_pos) w⟩ :=
    Subtype.ext ((pkg k).hΦ_G w.1)
  have hΦneg_mob_eq (k : Col.χ) (w : SphereS2) :
      ((pkg k).Φ_G_neg.toHomeomorph w : SphereS2) =
        ⟨mobiusBoostZ (-mobiusSouthParam (pkg k).δ) w.1,
          mobiusBoostZ_mem_sphere (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one (pkg k).hδ_pos) w⟩ :=
    Subtype.ext ((pkg k).hΦ_G_neg w.1)
  have hgN_loc (k : Col.χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (gN_fin k) w = annularSphereLocalCoreMap4D ((gN_base k).reparamS2 (pkg k).Φ_G_neg) w := by
    rw [show gN_fin k = (((P.G₀ k).reparamS2 (pkg k).Φ_G).shiftFrame (P.v₂ k) (r₀_fin k) (hr₀_fin_pos k) (hb₂_fin k)).reverseOrientZ4D from rfl,
      annular_reparamS2_shiftFrame_reverseOrientZ4D_localCoreMap_c7 (P.G₀ k) (pkg k).Φ_G (pkg k).Φ_G_neg (pkg k).hΦ_G (pkg k).hΦ_G_neg]
    funext u
    change (P.G₀ k).extMap (reflectZEuc3CLE ((pkg k).Φ_G_neg.toFun (unitVec3 (sphereLocalParam4D w u))), P.v₂ k + r₀_fin k • reflectV0Euc2CLE 0) =
      (P.G₀ k).extMap (reflectZEuc3CLE ((pkg k).Φ_G_neg.toFun (unitVec3 (sphereLocalParam4D w u))), P.v₂ k + P.r₀ k • reflectV0Euc2CLE 0)
    simp [reflectV0Euc2CLE_zero]
  have hgP_range_G0 (k : Col.χ) : Set.range (gP_fin k).core ⊆ Set.range (G_end (k, true)).core := by
    rintro _ ⟨w, rfl⟩; rw [hgP_core]; exact ⟨(pkg k).Φ_G.toHomeomorph w, rfl⟩
  have hgN_range_G0 (k : Col.χ) : Set.range (gN_fin k).core ⊆ Set.range (G_end (k, false)).core := by
    rintro _ ⟨w, rfl⟩; rw [hgN_core]
    refine ⟨reflectZSphereS2 ((pkg k).Φ_G_neg.toHomeomorph w), ?_⟩
    change (P.G₀ k).framing (reflectZSphereS2 ((pkg k).Φ_G_neg.toHomeomorph w), ⟨P.v₂ k + P.r₀ k • 0, _⟩) =
      (P.G₀ k).framing (reflectZSphereS2 ((pkg k).Φ_G_neg.toHomeomorph w), ⟨P.v₂ k + P.r₀ k • reflectV0Euc2CLE 0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero]))
  have hLfin_range_L0 (k : Col.χ) : Set.range (I_final.L k).core = Set.range (L₀ k).core := by
    rw [hIf_L k]
    ext m; constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(pkg k).Ψ_L.toHomeomorph w, ?_⟩
      change (L₀ k).framing ((pkg k).Ψ_L.toHomeomorph w, z₀) = (L₀ k).framing ((pkg k).Ψ_L.toHomeomorph w, ⟨0 + r₀_fin k • 0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp [z₀]))
    · rintro ⟨w, rfl⟩
      refine ⟨(pkg k).Ψ_L.toHomeomorph.symm w, ?_⟩
      change (L₀ k).framing ((pkg k).Ψ_L.toHomeomorph ((pkg k).Ψ_L.toHomeomorph.symm w), ⟨0 + r₀_fin k • 0, _⟩) = (L₀ k).framing (w, z₀)
      rw [(pkg k).Ψ_L.toHomeomorph.apply_symm_apply]; congr 1; exact Prod.ext rfl (Subtype.ext (by simp [z₀]))
  -- Clean obstacle avoidance for necks (against `X.C.K_W`, `X.C.b_int`, `I_final.discCInf`, `I_final.L`, other `G_fin`)
  have hV_disj_KW_off_att (q : Col.χ × Bool) (m : M) (hmV : m ∈ V q) (hmAtt : m ∉ Set.range (A'.att (Col.pairY q.1)).core) :
      m ∉ X.C.K_W := by
    rintro (hSph | hCol)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hSph
      by_cases hip : i = pair q.1
      · subst hip; exact hmAtt hi
      · exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV)
          (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hip, by simpa only [X.hs] using hi⟩))))
    · obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV)
        (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨z, ⟨hz.1, hz.2.le⟩, rfl⟩⟩))))
  have hV_disj_bdy (q : Col.χ × Bool) (l : Col.χ) (m : M) (hmV : m ∈ V q) :
      m ∉ Set.range (X.C.b_int l).map := by
    rintro ⟨pt, rfl⟩
    have hmem : (X.C.b_int l).map pt ∈ X.S_sys.ObsCol :=
      mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨whitneyInnerParam pt.1, whitneyInnerParam_mem_outerCollar_of_attaching pt, rfl⟩⟩
    exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV) (Or.inl (Or.inl (Or.inr hmem)))
  have hV_disj_disc (q : Col.χ × Bool) (k₁ : Col.χ) (u : ClosedD2) (m : M) (hmV : m ∈ V q) :
      (I_final.discCInf k₁).core u ≠ m := by
    intro hEq
    have hmem : m ∈ Disc := hEq ▸ mem_iUnion.mpr ⟨k₁, u, by rw [hIf_disc]⟩
    exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV) (Or.inl (Or.inr hmem))
  have hV_disj_otherL (q : Col.χ × Bool) (k₁ : Col.χ) (hne : k₁ ≠ q.1) (w₁ : SphereS2) (m : M) (hmV : m ∈ V q) :
      (I_final.L k₁).core w₁ ≠ m := by
    intro hEq
    obtain ⟨w', hw'⟩ := (hLfin_range_L0 k₁).subset ⟨w₁, rfl⟩
    have hmem : m ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_end Disc UL₀ UG₀ q :=
      Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, w', fun h => hne h.1, hw'.trans hEq⟩))
    exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV) hmem
  have hV_disj_otherG (q : Col.χ × Bool) (t : Col.χ × Bool) (hne : t ≠ q) (w : SphereS2) (m : M) (hmV : m ∈ V q) :
      (G_end t).core w ≠ m := by
    intro hEq
    have hmem : m ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_end Disc UL₀ UG₀ q :=
      Or.inr (Or.inr (mem_iUnion.mpr ⟨t, w, fun h => hne h.1, hEq⟩))
    exact Set.disjoint_left.mp (hVobs q) (subset_closure hmV) hmem
  -- `L`-vs-`G` disjointness (since `L ⊆ Ocol` and `G ⊆ Ocolᶜ`)
  have hL_disj_G (k₁ k₂ : Col.χ) : Disjoint (Set.range (I_final.L k₁).framing) (Set.range (G_fin k₂).framing) := by
    rw [Set.disjoint_left]; rintro m hmL hmG
    have h1 : m ∈ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen) :=
      mem_iUnion.mpr ⟨k₁, subset_closure (hsub_Col k₁ (I_final.L_sub_thick k₁ hmL))⟩
    have h2 : m ∈ Set.range (P.G₀ k₂).framing := by
      rwa [show G_fin k₂ = (P.G₀ k₂).reparamS2 (pkg k₂).Φ_G from rfl, AnnularCInfFramedSphere.reparamS2_range_framing] at hmG
    exact P.G₀_avoid_Ocol k₂ h2 h1
  have hL_disj_gP (k₁ k₂ : Col.χ) : Disjoint (Set.range (I_final.L k₁).core) (Set.range (gP_fin k₂).core) :=
    (hL_disj_G k₁ k₂).mono (I_final.L k₁).range_core_subset
      ((gP_fin k₂).range_core_subset.trans ((G_fin k₂).shiftFrame_range_subset (P.v₁ k₂) (r₀_fin k₂) (hr₀_fin_pos k₂) (hb₁_fin k₂)))
  have hL_disj_gN (k₁ k₂ : Col.χ) : Disjoint (Set.range (I_final.L k₁).core) (Set.range (gN_fin k₂).core) :=
    (hL_disj_G k₁ k₂).mono (I_final.L k₁).range_core_subset
      ((gN_fin k₂).range_core_subset.trans ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset.trans
        ((G_fin k₂).shiftFrame_range_subset (P.v₂ k₂) (r₀_fin k₂) (hr₀_fin_pos k₂) (hb₂_fin k₂))))
  -- Transport `disc_gP`, `disc_gN`, `disc_g_cancel`
  have hdisc_gP_tr_all (k₁ k₂ : Col.χ) :
      ∃ hfin : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2}.Finite,
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
            (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2} := hfin.fintype
         letI : Fintype {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = (gP_base k₂).core q.2} := (P.disc_gP_fin k₁ k₂).fintype
         (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
             (annularSphereLocalCoreMap4D (gP_fin k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
         (∑ q : {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = (gP_base k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I₁.discCInf k₁))
             (annularSphereLocalCoreMap4D (gP_base k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))) := by
    obtain ⟨hf, htr, hsum⟩ := disc_annularInter_reparamS2_right_c7 orient (I₁.discCInf k₁) (gP_base k₂) (pkg k₂).Φ_G
      (P.disc_gP_fin k₁ k₂) (P.disc_gP_tr k₁ k₂)
    have hset : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2} =
        {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = ((gP_base k₂).reparamS2 (pkg k₂).Φ_G).core q.2} := by
      ext q; simp only [Set.mem_setOf_eq, hIf_disc, hgP_core]
    refine ⟨hset ▸ hf, fun q hq => ?_, ?_⟩
    · rw [hIf_disc, hgP_core] at hq
      have hdm : discCoreMap4D (I_final.discCInf k₁) = discCoreMap4D (I₁.discCInf k₁) := by rw [hIf_disc]
      exact (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β q.1.1 (sphereLocalCoord4D q.2)) hdm (hgP_loc k₂ q.2)).symm ▸ htr q hq
    · rw [← hsum]
      letI : Fintype _ := (hset ▸ hf).fintype
      letI : Fintype _ := hf.fintype
      let eSet : ↥{q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_fin k₂).core q.2} ≃
          ↥{q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = ((gP_base k₂).reparamS2 (pkg k₂).Φ_G).core q.2} :=
        ⟨fun q => ⟨q.1, hset ▸ q.2⟩, fun q => ⟨q.1, hset.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q => ?_
      have hdm : discCoreMap4D (I_final.discCInf k₁) = discCoreMap4D (I₁.discCInf k₁) := by rw [hIf_disc]
      exact congrArg₂ (fun α β => manifoldTransverseSign4D orient α β q.1.1.1 (sphereLocalCoord4D q.1.2)) hdm (hgP_loc k₂ q.1.2)
  have hdisc_gN_tr_all (k₁ k₂ : Col.χ) :
      ∃ hfin : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2}.Finite,
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
            (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2} := hfin.fintype
         letI : Fintype {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = (gN_base k₂).core q.2} := (P.disc_gN_fin k₁ k₂).fintype
         (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
             (annularSphereLocalCoreMap4D (gN_fin k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
         (∑ q : {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = (gN_base k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I₁.discCInf k₁))
             (annularSphereLocalCoreMap4D (gN_base k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))) := by
    obtain ⟨hf, htr, hsum⟩ := disc_annularInter_reparamS2_right_c7 orient (I₁.discCInf k₁) (gN_base k₂) (pkg k₂).Φ_G_neg
      (P.disc_gN_fin k₁ k₂) (P.disc_gN_tr k₁ k₂)
    have hset : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2} =
        {q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg).core q.2} := by
      ext q; simp only [Set.mem_setOf_eq, hIf_disc, hgN_core]
    refine ⟨hset ▸ hf, fun q hq => ?_, ?_⟩
    · rw [hIf_disc, hgN_core] at hq
      have hdm : discCoreMap4D (I_final.discCInf k₁) = discCoreMap4D (I₁.discCInf k₁) := by rw [hIf_disc]
      exact (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β q.1.1 (sphereLocalCoord4D q.2)) hdm (hgN_loc k₂ q.2)).symm ▸ htr q hq
    · rw [← hsum]
      letI : Fintype _ := (hset ▸ hf).fintype
      letI : Fintype _ := hf.fintype
      let eSet : ↥{q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_fin k₂).core q.2} ≃
          ↥{q : ClosedD2 × SphereS2 | (I₁.discCInf k₁).core q.1 = ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg).core q.2} :=
        ⟨fun q => ⟨q.1, hset ▸ q.2⟩, fun q => ⟨q.1, hset.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q => ?_
      have hdm : discCoreMap4D (I_final.discCInf k₁) = discCoreMap4D (I₁.discCInf k₁) := by rw [hIf_disc]
      exact congrArg₂ (fun α β => manifoldTransverseSign4D orient α β q.1.1.1 (sphereLocalCoord4D q.1.2)) hdm (hgN_loc k₂ q.1.2)
  -- Transport cross-partner intersections `(gP_fin/gN_fin k₁)` vs `(gP_fin/gN_fin k₂)` for `k₁ ≠ k₂`!
  have hpair_transport (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) :
      ∃ (hfPP : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite)
        (hfPN : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite)
        (hfNP : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite)
        (hfNN : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2 → manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1) (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2 → manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1) (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2 → manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1) (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2 → manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1) (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularAlgInter orient (gP_fin k₁) (gP_fin k₂) hfPP + annularAlgInter orient (gP_fin k₁) (gN_fin k₂) hfPN +
        annularAlgInter orient (gN_fin k₁) (gP_fin k₂) hfNP + annularAlgInter orient (gN_fin k₁) (gN_fin k₂) hfNN = 0 := by
    obtain ⟨hf1, ht1, hs1⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k₁) (gP_base k₂) (pkg k₁).Φ_G (pkg k₂).Φ_G (P.cross_PP_fin k₁ k₂ hne) (P.cross_PP_tr k₁ k₂ hne)
    obtain ⟨hf2, ht2, hs2⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k₁) (gN_base k₂) (pkg k₁).Φ_G (pkg k₂).Φ_G_neg (P.cross_PN_fin k₁ k₂ hne) (P.cross_PN_tr k₁ k₂ hne)
    obtain ⟨hf3, ht3, hs3⟩ := annular_pairInter_reparamS2_both_c7 orient (gN_base k₁) (gP_base k₂) (pkg k₁).Φ_G_neg (pkg k₂).Φ_G (P.cross_NP_fin k₁ k₂ hne) (P.cross_NP_tr k₁ k₂ hne)
    obtain ⟨hf4, ht4, hs4⟩ := annular_pairInter_reparamS2_both_c7 orient (gN_base k₁) (gN_base k₂) (pkg k₁).Φ_G_neg (pkg k₂).Φ_G_neg (P.cross_NN_fin k₁ k₂ hne) (P.cross_NN_tr k₁ k₂ hne)
    have hS1 : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2} =
        {q : SphereS2 × SphereS2 | ((gP_base k₁).reparamS2 (pkg k₁).Φ_G).core q.1 = ((gP_base k₂).reparamS2 (pkg k₂).Φ_G).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgP_core]
    have hS2 : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2} =
        {q : SphereS2 × SphereS2 | ((gP_base k₁).reparamS2 (pkg k₁).Φ_G).core q.1 = ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgP_core, hgN_core]
    have hS3 : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2} =
        {q : SphereS2 × SphereS2 | ((gN_base k₁).reparamS2 (pkg k₁).Φ_G_neg).core q.1 = ((gP_base k₂).reparamS2 (pkg k₂).Φ_G).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgP_core, hgN_core]
    have hS4 : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2} =
        {q : SphereS2 × SphereS2 | ((gN_base k₁).reparamS2 (pkg k₁).Φ_G_neg).core q.1 = ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgN_core]
    have hEqA : ∀ (A₁ A₂ B₁ B₂ : AnnularCInfFramedSphere M ∅) (hfA : {q : SphereS2 × SphereS2 | A₁.core q.1 = A₂.core q.2}.Finite)
        (hfB : {q : SphereS2 × SphereS2 | B₁.core q.1 = B₂.core q.2}.Finite)
        (hEqS : {q : SphereS2 × SphereS2 | A₁.core q.1 = A₂.core q.2} = {q : SphereS2 × SphereS2 | B₁.core q.1 = B₂.core q.2}),
        (∀ w, annularSphereLocalCoreMap4D A₁ w = annularSphereLocalCoreMap4D B₁ w) →
        (∀ w, annularSphereLocalCoreMap4D A₂ w = annularSphereLocalCoreMap4D B₂ w) →
        annularAlgInter orient A₁ A₂ hfA = annularAlgInter orient B₁ B₂ hfB := by
      intro A₁ A₂ B₁ B₂ hfA hfB hEqS hl1 hl2
      letI : Fintype _ := hfA.fintype; letI : Fintype _ := hfB.fintype
      unfold annularAlgInter
      let eSet : ↥{q : SphereS2 × SphereS2 | A₁.core q.1 = A₂.core q.2} ≃
          ↥{q : SphereS2 × SphereS2 | B₁.core q.1 = B₂.core q.2} :=
        ⟨fun q => ⟨q.1, hEqS ▸ q.2⟩, fun q => ⟨q.1, hEqS.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q =>
        congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) (hl1 q.1.1) (hl2 q.1.2)
    refine ⟨hS1 ▸ hf1, hS2 ▸ hf2, hS3 ▸ hf3, hS4 ▸ hf4,
      fun q hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgP_loc k₁ q.1) (hgP_loc k₂ q.2)).symm ▸ ht1 q (by rwa [← hgP_core, ← hgP_core]),
      fun q hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgP_loc k₁ q.1) (hgN_loc k₂ q.2)).symm ▸ ht2 q (by rwa [← hgP_core, ← hgN_core]),
      fun q hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgN_loc k₁ q.1) (hgP_loc k₂ q.2)).symm ▸ ht3 q (by rwa [← hgN_core, ← hgP_core]),
      fun q hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgN_loc k₁ q.1) (hgN_loc k₂ q.2)).symm ▸ ht4 q (by rwa [← hgN_core, ← hgN_core]), ?_⟩
    have e1 := (hEqA (gP_fin k₁) (gP_fin k₂) ((gP_base k₁).reparamS2 (pkg k₁).Φ_G) ((gP_base k₂).reparamS2 (pkg k₂).Φ_G) (hS1 ▸ hf1) hf1 hS1 (hgP_loc k₁) (hgP_loc k₂)).trans hs1
    have e2 := (hEqA (gP_fin k₁) (gN_fin k₂) ((gP_base k₁).reparamS2 (pkg k₁).Φ_G) ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg) (hS2 ▸ hf2) hf2 hS2 (hgP_loc k₁) (hgN_loc k₂)).trans hs2
    have e3 := (hEqA (gN_fin k₁) (gP_fin k₂) ((gN_base k₁).reparamS2 (pkg k₁).Φ_G_neg) ((gP_base k₂).reparamS2 (pkg k₂).Φ_G) (hS3 ▸ hf3) hf3 hS3 (hgN_loc k₁) (hgP_loc k₂)).trans hs3
    have e4 := (hEqA (gN_fin k₁) (gN_fin k₂) ((gN_base k₁).reparamS2 (pkg k₁).Φ_G_neg) ((gN_base k₂).reparamS2 (pkg k₂).Φ_G_neg) (hS4 ▸ hf4) hf4 hS4 (hgN_loc k₁) (hgN_loc k₂)).trans hs4
    linarith [e1, e2, e3, e4, P.cross_cancel k₁ k₂ hne]
  -- Dual vs dual (`k₁ ≠ k₂`) neck avoidance
  have hdual_avoid_n1 (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2) (hw₂ : |w₂.1 2 - 1 / 2| ≤ 1 / 8) :
      (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂ := by
    rw [step3_doubleTube_core_neck1_c7 (N k₂) hw₂]
    have hm2 := (hN1_V k₂ w₂ z₀ hw₂).1
    rcases sphereS2_five_zones_c7 w₁ with hN1 | hnk1 | hM1 | hnk2 | hS1
    · rw [(step3_doubleTube_core_north_c7 (N k₁) hN1).1]
      obtain ⟨w', hw'⟩ := hgP_range_G0 k₁ ⟨_, rfl⟩
      rw [← hw']; exact hV_disj_otherG (k₂, true) (k₁, true) (fun h => hne (congrArg Prod.fst h)) w' _ hm2
    · rw [step3_doubleTube_core_neck1_c7 (N k₁) hnk1]
      intro hEq
      exact Set.disjoint_left.mp (hVpw (show (k₁, true) ≠ (k₂, true) from fun h => hne (congrArg Prod.fst h)))
        (subset_closure (hN1_V k₁ w₁ z₀ hnk1).1) (subset_closure (hEq ▸ hm2))
    · rw [(step3_doubleTube_core_mid_c7 (N k₁) hM1).1]
      exact hV_disj_otherL (k₂, true) k₁ hne _ _ hm2
    · rw [step3_doubleTube_core_neck2_c7 (N k₁) hnk2]
      intro hEq
      exact Set.disjoint_left.mp (hVpw (show (k₁, false) ≠ (k₂, true) from fun h => by cases h))
        (subset_closure (hN2_V k₁ w₁ z₀ hnk2).1) (subset_closure (hEq ▸ hm2))
    · rw [(step3_doubleTube_core_south_c7 (N k₁) hS1).1]
      obtain ⟨w', hw'⟩ := hgN_range_G0 k₁ ⟨_, rfl⟩
      rw [← hw']; exact hV_disj_otherG (k₂, true) (k₁, false) (fun h => by cases h) w' _ hm2
  have hdual_avoid_n2 (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2) (hw₂ : |w₂.1 2 + 1 / 2| ≤ 1 / 8) :
      (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂ := by
    rw [step3_doubleTube_core_neck2_c7 (N k₂) hw₂]
    have hm2 := (hN2_V k₂ w₂ z₀ hw₂).1
    rcases sphereS2_five_zones_c7 w₁ with hN1 | hnk1 | hM1 | hnk2 | hS1
    · rw [(step3_doubleTube_core_north_c7 (N k₁) hN1).1]
      obtain ⟨w', hw'⟩ := hgP_range_G0 k₁ ⟨_, rfl⟩
      rw [← hw']; exact hV_disj_otherG (k₂, false) (k₁, true) (fun h => by cases h) w' _ hm2
    · rw [step3_doubleTube_core_neck1_c7 (N k₁) hnk1]
      intro hEq
      exact Set.disjoint_left.mp (hVpw (show (k₁, true) ≠ (k₂, false) from fun h => by cases h))
        (subset_closure (hN1_V k₁ w₁ z₀ hnk1).1) (subset_closure (hEq ▸ hm2))
    · rw [(step3_doubleTube_core_mid_c7 (N k₁) hM1).1]
      exact hV_disj_otherL (k₂, false) k₁ hne _ _ hm2
    · rw [step3_doubleTube_core_neck2_c7 (N k₁) hnk2]
      intro hEq
      exact Set.disjoint_left.mp (hVpw (show (k₁, false) ≠ (k₂, false) from fun h => hne (congrArg Prod.fst h)))
        (subset_closure (hN2_V k₁ w₁ z₀ hnk2).1) (subset_closure (hEq ▸ hm2))
    · rw [(step3_doubleTube_core_south_c7 (N k₁) hS1).1]
      obtain ⟨w', hw'⟩ := hgN_range_G0 k₁ ⟨_, rfl⟩
      rw [← hw']; exact hV_disj_otherG (k₂, false) (k₁, false) (fun h => hne (congrArg Prod.fst h)) w' _ hm2
  -- Transport `dual_gPos` / `dual_gNeg` via `smoothDoubleTube_partner_intersections_transport`!
  have hdual_g_all (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) :
      let D1 := (N k₁).toAnnularCInfFramedSphere
      ∃ (hfP : {q : SphereS2 × SphereS2 | D1.core q.1 = (gP_fin k₂).core q.2}.Finite)
        (hfN : {q : SphereS2 × SphereS2 | D1.core q.1 = (gN_fin k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, D1.core q.1 = (gP_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1)
            (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, D1.core q.1 = (gN_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1)
            (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularAlgInter orient D1 (gP_fin k₂) hfP + annularAlgInter orient D1 (gN_fin k₂) hfN = 0 := by
    intro D1
    obtain ⟨hfPP, hfPN, hfNP, hfNN, htPP, htPN, htNP, htNN, hsum4⟩ := hpair_transport k₂ k₁ hne.symm
    have hPzone₁ : ∀ a w : SphereS2, (gP_fin k₂).core a = (gP_fin k₁).core w → -1 / 4 < w.1 2 := by
      intro a w hEq; rw [hgP_core, hgP_core] at hEq
      refine P.zone_gP_of_mobius k₁ (pkg k₁).δ (pkg k₁).hδ_pos (pkg k₁).hδ_zone w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne.symm, Or.inl ⟨(pkg k₂).Φ_G.toHomeomorph a, ?_⟩⟩)))
      exact hEq.trans (congrArg (gP_base k₁).core (hΦ_mob_eq k₁ w))
    have hNzone₁ : ∀ a w : SphereS2, (gP_fin k₂).core a = (gN_fin k₁).core w → w.1 2 < 1 / 4 := by
      intro a w hEq; rw [hgP_core, hgN_core] at hEq
      refine P.zone_gN_of_mobius k₁ (pkg k₁).δ (pkg k₁).hδ_pos (pkg k₁).hδ_zone w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne.symm, Or.inl ⟨(pkg k₂).Φ_G.toHomeomorph a, ?_⟩⟩)))
      exact hEq.trans (congrArg (gN_base k₁).core (hΦneg_mob_eq k₁ w))
    have hPzone₂ : ∀ a w : SphereS2, (gN_fin k₂).core a = (gP_fin k₁).core w → -1 / 4 < w.1 2 := by
      intro a w hEq; rw [hgN_core, hgP_core] at hEq
      refine P.zone_gP_of_mobius k₁ (pkg k₁).δ (pkg k₁).hδ_pos (pkg k₁).hδ_zone w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne.symm, Or.inr ⟨(pkg k₂).Φ_G_neg.toHomeomorph a, ?_⟩⟩)))
      exact hEq.trans (congrArg (gP_base k₁).core (hΦ_mob_eq k₁ w))
    have hNzone₂ : ∀ a w : SphereS2, (gN_fin k₂).core a = (gN_fin k₁).core w → w.1 2 < 1 / 4 := by
      intro a w hEq; rw [hgN_core, hgN_core] at hEq
      refine P.zone_gN_of_mobius k₁ (pkg k₁).δ (pkg k₁).hδ_pos (pkg k₁).hδ_zone w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne.symm, Or.inr ⟨(pkg k₂).Φ_G_neg.toHomeomorph a, ?_⟩⟩)))
      exact hEq.trans (congrArg (gN_base k₁).core (hΦneg_mob_eq k₁ w))
    obtain ⟨hfP, htP, hsP⟩ := smoothDoubleTube_partner_intersections_transport orient (N k₁) (gP_fin k₂)
      (hL_disj_gP k₁ k₂).symm
      (fun a w hw => by
        rw [step3_doubleTube_core_neck1_c7 (N k₁) hw]
        obtain ⟨w', hw'⟩ := hgP_range_G0 k₂ ⟨a, rfl⟩
        rw [← hw']; exact hV_disj_otherG (k₁, true) (k₂, true) (fun h => hne.symm (congrArg Prod.fst h)) w' _ (hN1_V k₁ w z₀ hw).1)
      (fun a w hw => by
        rw [step3_doubleTube_core_neck2_c7 (N k₁) hw]
        obtain ⟨w', hw'⟩ := hgP_range_G0 k₂ ⟨a, rfl⟩
        rw [← hw']; exact hV_disj_otherG (k₁, false) (k₂, true) (fun h => by cases h) w' _ (hN2_V k₁ w z₀ hw).1)
      hPzone₁ hNzone₁ hfPP hfPN htPP htPN
    obtain ⟨hfN, htN, hsN⟩ := smoothDoubleTube_partner_intersections_transport orient (N k₁) (gN_fin k₂)
      (hL_disj_gN k₁ k₂).symm
      (fun a w hw => by
        rw [step3_doubleTube_core_neck1_c7 (N k₁) hw]
        obtain ⟨w', hw'⟩ := hgN_range_G0 k₂ ⟨a, rfl⟩
        rw [← hw']; exact hV_disj_otherG (k₁, true) (k₂, false) (fun h => by cases h) w' _ (hN1_V k₁ w z₀ hw).1)
      (fun a w hw => by
        rw [step3_doubleTube_core_neck2_c7 (N k₁) hw]
        obtain ⟨w', hw'⟩ := hgN_range_G0 k₂ ⟨a, rfl⟩
        rw [← hw']; exact hV_disj_otherG (k₁, false) (k₂, false) (fun h => hne.symm (congrArg Prod.fst h)) w' _ (hN2_V k₁ w z₀ hw).1)
      hPzone₂ hNzone₂ hfNP hfNN htNP htNN
    refine ⟨hfP, hfN, htP, htN, ?_⟩
    rw [hsP, hsN]; linarith
  -- Transport self & mutual intersections of `(gP_fin k, gN_fin k)`!
  have hself_all (k : Col.χ) :
      ∃ (hfPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2}.Finite)
        (hfNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2}.Finite)
        (hfPN : {q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gP_fin k).core q.1 = (gP_fin k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1) (annularSphereLocalCoreMap4D (gP_fin k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gN_fin k).core q.1 = (gN_fin k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k) q.1) (annularSphereLocalCoreMap4D (gN_fin k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP_fin k).core q.1 = (gN_fin k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1) (annularSphereLocalCoreMap4D (gN_fin k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2} := hfPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2} := hfNN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2} := hfPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1.1) (annularSphereLocalCoreMap4D (gP_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k) q.1.1) (annularSphereLocalCoreMap4D (gN_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
         2 * (∑ q : {q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1.1) (annularSphereLocalCoreMap4D (gN_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    obtain ⟨hfP, htP, hsP⟩ := annular_selfInter_reparamS2_c7 orient (gP_base k) (pkg k).Φ_G (P.hfin_PP k) (P.htr_PP k)
    obtain ⟨hfN, htN, hsN⟩ := annular_selfInter_reparamS2_c7 orient (gN_base k) (pkg k).Φ_G_neg (P.hfin_NN k) (P.htr_NN k)
    obtain ⟨hfPN, htPN, hsPN⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k) (gN_base k) (pkg k).Φ_G (pkg k).Φ_G_neg (P.hfin_PN k) (P.htr_PN k)
    have hSP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2} =
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((gP_base k).reparamS2 (pkg k).Φ_G).core q.1 = ((gP_base k).reparamS2 (pkg k).Φ_G).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgP_core]
    have hSN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2} =
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.1 = ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgN_core]
    have hSPN : {q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2} =
        {q : SphereS2 × SphereS2 | ((gP_base k).reparamS2 (pkg k).Φ_G).core q.1 = ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.2} := by ext q; simp only [Set.mem_setOf_eq, hgP_core, hgN_core]
    refine ⟨hSP ▸ hfP, hSN ▸ hfN, hSPN ▸ hfPN,
      fun q hne hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgP_loc k q.1) (hgP_loc k q.2)).symm ▸ htP q hne (by rwa [← hgP_core, ← hgP_core]),
      fun q hne hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgN_loc k q.1) (hgN_loc k q.2)).symm ▸ htN q hne (by rwa [← hgN_core, ← hgN_core]),
      fun q hq => (congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) (hgP_loc k q.1) (hgN_loc k q.2)).symm ▸ htPN q (by rwa [← hgP_core, ← hgN_core]), ?_⟩
    have h1 : (letI : Fintype _ := (hSP ▸ hfP).fintype; ∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1.1) (annularSphereLocalCoreMap4D (gP_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        (letI : Fintype _ := (P.hfin_PP k).fintype; ∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_base k).core q.1 = (gP_base k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_base k) q.1.1) (annularSphereLocalCoreMap4D (gP_base k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
      rw [← hsP]; letI : Fintype _ := (hSP ▸ hfP).fintype; letI : Fintype _ := hfP.fintype
      let eSet : ↥{q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_fin k).core q.1 = (gP_fin k).core q.2} ≃
          ↥{q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((gP_base k).reparamS2 (pkg k).Φ_G).core q.1 = ((gP_base k).reparamS2 (pkg k).Φ_G).core q.2} :=
        ⟨fun q => ⟨q.1, hSP ▸ q.2⟩, fun q => ⟨q.1, hSP.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q =>
        congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) (hgP_loc k q.1.1) (hgP_loc k q.1.2)
    have h2 : (letI : Fintype _ := (hSN ▸ hfN).fintype; ∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k) q.1.1) (annularSphereLocalCoreMap4D (gN_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        (letI : Fintype _ := (P.hfin_NN k).fintype; ∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_base k).core q.1 = (gN_base k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_base k) q.1.1) (annularSphereLocalCoreMap4D (gN_base k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
      rw [← hsN]; letI : Fintype _ := (hSN ▸ hfN).fintype; letI : Fintype _ := hfN.fintype
      let eSet : ↥{q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_fin k).core q.1 = (gN_fin k).core q.2} ≃
          ↥{q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.1 = ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.2} :=
        ⟨fun q => ⟨q.1, hSN ▸ q.2⟩, fun q => ⟨q.1, hSN.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q =>
        congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) (hgN_loc k q.1.1) (hgN_loc k q.1.2)
    have h3 : (letI : Fintype _ := (hSPN ▸ hfPN).fintype; ∑ q : {q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k) q.1.1) (annularSphereLocalCoreMap4D (gN_fin k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        (letI : Fintype _ := (P.hfin_PN k).fintype; ∑ q : {q : SphereS2 × SphereS2 | (gP_base k).core q.1 = (gN_base k).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_base k) q.1.1) (annularSphereLocalCoreMap4D (gN_base k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
      change annularAlgInter orient (gP_fin k) (gN_fin k) (hSPN ▸ hfPN) = annularAlgInter orient (gP_base k) (gN_base k) (P.hfin_PN k)
      rw [← hsPN]; letI : Fintype _ := (hSPN ▸ hfPN).fintype; letI : Fintype _ := hfPN.fintype
      unfold annularAlgInter
      let eSet : ↥{q : SphereS2 × SphereS2 | (gP_fin k).core q.1 = (gN_fin k).core q.2} ≃
          ↥{q : SphereS2 × SphereS2 | ((gP_base k).reparamS2 (pkg k).Φ_G).core q.1 = ((gN_base k).reparamS2 (pkg k).Φ_G_neg).core q.2} :=
        ⟨fun q => ⟨q.1, hSPN ▸ q.2⟩, fun q => ⟨q.1, hSPN.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv eSet _ _ fun q =>
        congrArg₂ (fun α β => manifoldTransverseSign4D orient α β (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) (hgP_loc k q.1.1) (hgN_loc k q.1.2)
    rw [h1, h2, h3]; exact P.hsum_self k
  -- Final assembly of `SmoothDoubleTubedCliffordNeckFamily`!
  let F_neck : SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf I_final.L := {
    G := G_fin
    G_bij := fun k => (P.G₀ k).reparamS2_bijective_fderiv (pkg k).Φ_G (P.G₀_bij k)
    G_disj_bdy := fun k l => by
      rw [Set.disjoint_left]; rintro m hmG hmB
      have hG0 : m ∈ Set.range (P.G₀ k).framing := by
        rwa [show G_fin k = (P.G₀ k).reparamS2 (pkg k).Φ_G from rfl, AnnularCInfFramedSphere.reparamS2_range_framing] at hmG
      exact P.G₀_avoid_Ocol k hG0 (hdisc_bdy_Ocol l hmB)
    v₁ := P.v₁, v₂ := P.v₂, r₀ := r₀_fin, hr₀ := hr₀_fin_pos, hb₁ := hb₁_fin, hb₂ := hb₂_fin
    gPos_retained_disj_KW := fun k w v hw hKW => by
      have hw_ne : w ≠ southPoleS2 := fun h => by subst h; norm_num [southPoleS2] at hw
      have hΦ_sp : (pkg k).Φ_G.toHomeomorph southPoleS2 = southPoleS2 :=
        Subtype.ext (by
          change (pkg k).Φ_G.toFun southPoleS2.1 = southPoleS2.1
          rw [(pkg k).hΦ_G]; exact mobiusBoostZ_southPole_c7 (mobiusSouthParam_abs_lt_one (pkg k).hδ_pos))
      have hΦ_ne : (pkg k).Φ_G.toHomeomorph w ≠ southPoleS2 :=
        fun h => hw_ne ((pkg k).Φ_G.toHomeomorph.injective (h.trans hΦ_sp.symm))
      rcases hKW with hSph | hCol
      · exact P.G₀_avoid_Osph_off_pole k ((pkg k).Φ_G.toHomeomorph w) _ hΦ_ne hSph
      · obtain ⟨l, z, hz, hEq⟩ := mem_iUnion.mp hCol
        have hmem_Ocol : (P.G₀ k).framing ((pkg k).Φ_G.toHomeomorph w, _) ∈ ⋃ l', closure (Col.C.φ l' '' whitneyModelOuterThickOpen) :=
          mem_iUnion.mpr ⟨l, subset_closure (hsub_Col l ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz.1, hz.2.le⟩, hEq⟩)⟩
        exact P.G₀_avoid_Ocol k ⟨_, rfl⟩ hmem_Ocol
    gNeg_retained_disj_KW := fun k w v hw hKW => by
      have href_ne : reflectZSphereS2 w ≠ southPoleS2 := fun h => by
        have h2 := congrArg (fun x : SphereS2 => x.1 2) h
        change -w.1 2 = -1 at h2; linarith
      have hΦ_sp : (pkg k).Φ_G.toHomeomorph southPoleS2 = southPoleS2 :=
        Subtype.ext (by
          change (pkg k).Φ_G.toFun southPoleS2.1 = southPoleS2.1
          rw [(pkg k).hΦ_G]; exact mobiusBoostZ_southPole_c7 (mobiusSouthParam_abs_lt_one (pkg k).hδ_pos))
      have hΦ_ne : (pkg k).Φ_G.toHomeomorph (reflectZSphereS2 w) ≠ southPoleS2 :=
        fun h => href_ne ((pkg k).Φ_G.toHomeomorph.injective (h.trans hΦ_sp.symm))
      rcases hKW with hSph | hCol
      · exact P.G₀_avoid_Osph_off_pole k ((pkg k).Φ_G.toHomeomorph (reflectZSphereS2 w)) _ hΦ_ne hSph
      · obtain ⟨l, z, hz, hEq⟩ := mem_iUnion.mp hCol
        have hmem_Ocol : (P.G₀ k).framing ((pkg k).Φ_G.toHomeomorph (reflectZSphereS2 w), _) ∈ ⋃ l', closure (Col.C.φ l' '' whitneyModelOuterThickOpen) :=
          mem_iUnion.mpr ⟨l, subset_closure (hsub_Col l ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz.1, hz.2.le⟩, hEq⟩)⟩
        exact P.G₀_avoid_Ocol k ⟨_, rfl⟩ hmem_Ocol
    N := N
    neck₁_disj_KW := fun k q hq => hV_disj_KW_off_att (k, true) _ (hN1_V k q.1 q.2 hq).1 (hN1_V k q.1 q.2 hq).2
    neck₂_disj_KW := fun k q hq => hV_disj_KW_off_att (k, false) _ (hN2_V k q.1 q.2 hq).1 (hN2_V k q.1 q.2 hq).2
    neck₁_disj_bdy := fun k l q hq => hV_disj_bdy (k, true) l _ (hN1_V k q.1 q.2 hq).1
    neck₂_disj_bdy := fun k l q hq => hV_disj_bdy (k, false) l _ (hN2_V k q.1 q.2 hq).1
    D_small := fun _ => step3_zero_controlDiameter _ _
    lf_family := by
      have hL_fr_lf : LocallyFinite (fun k => Set.range (I_final.L k).framing) :=
        X.C.φ_lf.subset fun k => I_final.L_sub_thick k
      have hG_fr_lf : LocallyFinite (fun k => Set.range (G_fin k).framing) :=
        P.G₀_lf.subset fun k => by rw [show G_fin k = (P.G₀ k).reparamS2 (pkg k).Φ_G from rfl, AnnularCInfFramedSphere.reparamS2_range_framing]
      have hV1_lf : LocallyFinite (fun k => closure (V (k, true))) :=
        hVlf.comp_injective (g := fun k : Col.χ => (k, true)) (fun _ _ h => congrArg Prod.fst h)
      have hV2_lf : LocallyFinite (fun k => closure (V (k, false))) :=
        hVlf.comp_injective (g := fun k : Col.χ => (k, false)) (fun _ _ h => congrArg Prod.fst h)
      have hdisc_fin_lf : LocallyFinite (fun k => Set.range (I_final.discCInf k).framing) := by
        rw [hIf_disc]; exact hdisc_lf_fr
      have hLF_union : ∀ {s t : Col.χ → Set M}, LocallyFinite s → LocallyFinite t → LocallyFinite (fun k => s k ∪ t k) := by
        intro s t hs ht x
        obtain ⟨U, hU, hf1⟩ := hs x; obtain ⟨W, hW, hf2⟩ := ht x
        exact ⟨U ∩ W, Filter.inter_mem hU hW, (hf1.union hf2).subset fun k ⟨y, hy, hyU, hyW⟩ =>
          hy.elim (fun h1 => Or.inl ⟨y, h1, hyU⟩) (fun h2 => Or.inr ⟨y, h2, hyW⟩)⟩
      refine (hLF_union (hLF_union (hLF_union (hLF_union hdisc_fin_lf hL_fr_lf) hG_fr_lf) hV1_lf) hV2_lf).subset fun k m hm => ?_
      rcases hm with hD | hN
      · exact Or.inl (Or.inl (Or.inl (Or.inl hD)))
      · rcases (N k).range_framing_subset hN with ((hL | hG) | hnk1) | hnk2
        · exact Or.inl (Or.inl (Or.inl (Or.inr hL)))
        · exact Or.inl (Or.inl (Or.inr hG))
        · rcases hnk1 with ⟨_, ⟨⟨x, v⟩, ⟨hxS, hxlat, hvB⟩, rfl⟩, rfl⟩
          exact Or.inl (Or.inr (subset_closure (hN1_V k ⟨x, hxS⟩ ⟨v, hvB⟩ hxlat).1))
        · rcases hnk2 with ⟨_, ⟨⟨x, v⟩, ⟨hxS, hxlat, hvB⟩, rfl⟩, rfl⟩
          exact Or.inr (subset_closure (hN2_V k ⟨x, hxS⟩ ⟨v, hvB⟩ hxlat).1)
    disc_avoid_neck₁ := fun k₁ k₂ u w hw => by
      rw [step3_doubleTube_core_neck1_c7 (N k₂) hw]
      exact hV_disj_disc (k₂, true) k₁ u _ (hN1_V k₂ w z₀ hw).1
    disc_avoid_neck₂ := fun k₁ k₂ u w hw => by
      rw [step3_doubleTube_core_neck2_c7 (N k₂) hw]
      exact hV_disj_disc (k₂, false) k₁ u _ (hN2_V k₂ w z₀ hw).1
    disc_gPos_north := fun k₁ k₂ u w hEq => by
      rw [hIf_disc, hgP_core] at hEq
      refine P.zone_gP_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w
        (Or.inr (Or.inr (Or.inl ⟨k₁, u, ?_⟩)))
      exact hEq.trans (congrArg (gP_base k₂).core (hΦ_mob_eq k₂ w))
    disc_gNeg_south := fun k₁ k₂ u w hEq => by
      rw [hIf_disc, hgN_core] at hEq
      refine P.zone_gN_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w
        (Or.inr (Or.inr (Or.inl ⟨k₁, u, ?_⟩)))
      exact hEq.trans (congrArg (gN_base k₂).core (hΦneg_mob_eq k₂ w))
    disc_gPos_fin := fun k₁ k₂ => (hdisc_gP_tr_all k₁ k₂).choose
    disc_gNeg_fin := fun k₁ k₂ => (hdisc_gN_tr_all k₁ k₂).choose
    disc_gPos_tr := fun k₁ k₂ => (hdisc_gP_tr_all k₁ k₂).choose_spec.1
    disc_gNeg_tr := fun k₁ k₂ => (hdisc_gN_tr_all k₁ k₂).choose_spec.1
    disc_g_cancel := fun k₁ k₂ => by
      have h1 := (hdisc_gP_tr_all k₁ k₂).choose_spec.2
      have h2 := (hdisc_gN_tr_all k₁ k₂).choose_spec.2
      change _ + _ = 0
      rw [h1, h2]; exact P.disc_g_cancel k₁ k₂
    L_avoid_neck₁ := fun k₁ k₂ hne w₁ w₂ hw₂ => by
      rw [step3_doubleTube_core_neck1_c7 (N k₂) hw₂]
      exact hV_disj_otherL (k₂, true) k₁ hne w₁ _ (hN1_V k₂ w₂ z₀ hw₂).1
    L_avoid_neck₂ := fun k₁ k₂ hne w₁ w₂ hw₂ => by
      rw [step3_doubleTube_core_neck2_c7 (N k₂) hw₂]
      exact hV_disj_otherL (k₂, false) k₁ hne w₁ _ (hN2_V k₂ w₂ z₀ hw₂).1
    L_gPos_zone := fun k₁ k₂ w₁ w₂ hEq => (Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨w₁, rfl⟩ ⟨w₂, hEq.symm⟩).elim
    L_gNeg_zone := fun k₁ k₂ w₁ w₂ hEq => (Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨w₁, rfl⟩ ⟨w₂, hEq.symm⟩).elim
    L_gPos_fin := fun k₁ k₂ => Set.finite_empty.subset fun q hq =>
      Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩
    L_gNeg_fin := fun k₁ k₂ => Set.finite_empty.subset fun q hq =>
      Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩
    L_gPos_tr := fun k₁ k₂ q hq => (Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩).elim
    L_gNeg_tr := fun k₁ k₂ q hq => (Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩).elim
    L_g_cancel := fun k₁ k₂ => by
      dsimp only
      rw [Finset.sum_eq_zero (fun q _ => (Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨q.1.1, rfl⟩ ⟨q.1.2, q.2.symm⟩).elim),
        Finset.sum_eq_zero (fun q _ => (Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨q.1.1, rfl⟩ ⟨q.1.2, q.2.symm⟩).elim), add_zero]
    dual_avoid_neck₁ := hdual_avoid_n1
    dual_avoid_neck₂ := hdual_avoid_n2
    dual_L_mid := fun k₁ k₂ hne w₁ w₂ hEq => by
      exfalso
      rcases sphereS2_five_zones_c7 w₁ with hN1 | hnk1 | hM1 | hnk2 | hS1
      · rw [(step3_doubleTube_core_north_c7 (N k₁) hN1).1] at hEq
        exact Set.disjoint_left.mp (hL_disj_gP k₂ k₁) ⟨w₂, rfl⟩ ⟨_, hEq⟩
      · rw [step3_doubleTube_core_neck1_c7 (N k₁) hnk1] at hEq
        exact hV_disj_otherL (k₁, true) k₂ hne.symm w₂ _ (hN1_V k₁ w₁ z₀ hnk1).1 hEq.symm
      · rw [(step3_doubleTube_core_mid_c7 (N k₁) hM1).1] at hEq
        exact Set.disjoint_left.mp (I_final.L_pw hne) ((I_final.L k₁).range_core_subset ⟨_, rfl⟩)
          ((I_final.L k₂).range_core_subset ⟨w₂, hEq.symm⟩)
      · rw [step3_doubleTube_core_neck2_c7 (N k₁) hnk2] at hEq
        exact hV_disj_otherL (k₁, false) k₂ hne.symm w₂ _ (hN2_V k₁ w₁ z₀ hnk2).1 hEq.symm
      · rw [(step3_doubleTube_core_south_c7 (N k₁) hS1).1] at hEq
        exact Set.disjoint_left.mp (hL_disj_gN k₂ k₁) ⟨w₂, rfl⟩ ⟨_, hEq⟩
    dual_gPos_north := fun k₁ k₂ hne w₁ w₂ hEq => by
      rcases sphereS2_five_zones_c7 w₁ with hN1 | hnk1 | hM1 | hnk2 | hS1
      · rw [(step3_doubleTube_core_north_c7 (N k₁) hN1).1, hgP_core, hgP_core] at hEq
        refine P.zone_gP_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w₂
          (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inl ⟨(pkg k₁).Φ_G.toHomeomorph ⟨doubleCapNorth w₁.1, doubleCapNorth_mem_sphere (by linarith)⟩, ?_⟩⟩)))
        exact hEq.trans (congrArg (gP_base k₂).core (hΦ_mob_eq k₂ w₂))
      · rw [step3_doubleTube_core_neck1_c7 (N k₁) hnk1] at hEq
        obtain ⟨w', hw'⟩ := hgP_range_G0 k₂ ⟨w₂, rfl⟩
        exact (hV_disj_otherG (k₁, true) (k₂, true) (fun h => hne.symm (congrArg Prod.fst h)) w' _ (hN1_V k₁ w₁ z₀ hnk1).1 (hw'.trans hEq.symm)).elim
      · rw [(step3_doubleTube_core_mid_c7 (N k₁) hM1).1] at hEq
        exact (Set.disjoint_left.mp (hL_disj_gP k₁ k₂) ⟨_, rfl⟩ ⟨w₂, hEq.symm⟩).elim
      · rw [step3_doubleTube_core_neck2_c7 (N k₁) hnk2] at hEq
        obtain ⟨w', hw'⟩ := hgP_range_G0 k₂ ⟨w₂, rfl⟩
        exact (hV_disj_otherG (k₁, false) (k₂, true) (fun h => by cases h) w' _ (hN2_V k₁ w₁ z₀ hnk2).1 (hw'.trans hEq.symm)).elim
      · rw [(step3_doubleTube_core_south_c7 (N k₁) hS1).1, hgN_core, hgP_core] at hEq
        refine P.zone_gP_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w₂
          (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inr ⟨(pkg k₁).Φ_G_neg.toHomeomorph ⟨doubleCapSouth w₁.1, doubleCapSouth_mem_sphere (by linarith)⟩, ?_⟩⟩)))
        exact hEq.trans (congrArg (gP_base k₂).core (hΦ_mob_eq k₂ w₂))
    dual_gNeg_south := fun k₁ k₂ hne w₁ w₂ hEq => by
      rcases sphereS2_five_zones_c7 w₁ with hN1 | hnk1 | hM1 | hnk2 | hS1
      · rw [(step3_doubleTube_core_north_c7 (N k₁) hN1).1, hgP_core, hgN_core] at hEq
        refine P.zone_gN_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w₂
          (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inl ⟨(pkg k₁).Φ_G.toHomeomorph ⟨doubleCapNorth w₁.1, doubleCapNorth_mem_sphere (by linarith)⟩, ?_⟩⟩)))
        exact hEq.trans (congrArg (gN_base k₂).core (hΦneg_mob_eq k₂ w₂))
      · rw [step3_doubleTube_core_neck1_c7 (N k₁) hnk1] at hEq
        obtain ⟨w', hw'⟩ := hgN_range_G0 k₂ ⟨w₂, rfl⟩
        exact (hV_disj_otherG (k₁, true) (k₂, false) (fun h => by cases h) w' _ (hN1_V k₁ w₁ z₀ hnk1).1 (hw'.trans hEq.symm)).elim
      · rw [(step3_doubleTube_core_mid_c7 (N k₁) hM1).1] at hEq
        exact (Set.disjoint_left.mp (hL_disj_gN k₁ k₂) ⟨_, rfl⟩ ⟨w₂, hEq.symm⟩).elim
      · rw [step3_doubleTube_core_neck2_c7 (N k₁) hnk2] at hEq
        obtain ⟨w', hw'⟩ := hgN_range_G0 k₂ ⟨w₂, rfl⟩
        exact (hV_disj_otherG (k₁, false) (k₂, false) (fun h => hne.symm (congrArg Prod.fst h)) w' _ (hN2_V k₁ w₁ z₀ hnk2).1 (hw'.trans hEq.symm)).elim
      · rw [(step3_doubleTube_core_south_c7 (N k₁) hS1).1, hgN_core, hgN_core] at hEq
        refine P.zone_gN_of_mobius k₂ (pkg k₂).δ (pkg k₂).hδ_pos (pkg k₂).hδ_zone w₂
          (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inr ⟨(pkg k₁).Φ_G_neg.toHomeomorph ⟨doubleCapSouth w₁.1, doubleCapSouth_mem_sphere (by linarith)⟩, ?_⟩⟩)))
        exact hEq.trans (congrArg (gN_base k₂).core (hΦneg_mob_eq k₂ w₂))
    dual_gPos_fin := fun k₁ k₂ hne => (hdual_g_all k₁ k₂ hne).choose
    dual_gNeg_fin := fun k₁ k₂ hne => (hdual_g_all k₁ k₂ hne).choose_spec.choose
    dual_gPos_tr := fun k₁ k₂ hne => (hdual_g_all k₁ k₂ hne).choose_spec.choose_spec.1
    dual_gNeg_tr := fun k₁ k₂ hne => (hdual_g_all k₁ k₂ hne).choose_spec.choose_spec.2.1
    dual_g_cancel := fun k₁ k₂ hne => (hdual_g_all k₁ k₂ hne).choose_spec.choose_spec.2.2
    hNeck₁_inj := hN1_inj
    hNeck₂_inj := hN2_inj
    hNecks_disj := fun k w₁ w₂ hw₁ hw₂ hEq => by
      rw [step3_doubleTube_core_neck1_c7 (N k) hw₁, step3_doubleTube_core_neck2_c7 (N k) hw₂] at hEq
      exact Set.disjoint_left.mp (hVpw (show (k, true) ≠ (k, false) from fun h => by cases h))
        (subset_closure (hN1_V k w₁ z₀ hw₁).1) (subset_closure (hEq ▸ (hN2_V k w₂ z₀ hw₂).1))
    hNeck₁_avoid_rest := hN1_rest
    hNeck₂_avoid_rest := hN2_rest
    hPP_zone := fun k w₁ w₂ hne hEq => by
      rw [hgP_core, hgP_core] at hEq
      have hne' : (pkg k).Φ_G.toHomeomorph w₁ ≠ (pkg k).Φ_G.toHomeomorph w₂ :=
        fun h => hne ((pkg k).Φ_G.toHomeomorph.injective h)
      refine ⟨P.zone_gP_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone w₁ (Or.inl ⟨(pkg k).Φ_G.toHomeomorph w₂, ?_, ?_⟩),
        P.zone_gP_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone w₂ (Or.inl ⟨(pkg k).Φ_G.toHomeomorph w₁, ?_, ?_⟩)⟩
      · intro h; exact hne' ((hΦ_mob_eq k w₁).trans h)
      · exact (congrArg (gP_base k).core (hΦ_mob_eq k w₁).symm).trans hEq
      · intro h; exact hne'.symm ((hΦ_mob_eq k w₂).trans h)
      · exact (congrArg (gP_base k).core (hΦ_mob_eq k w₂).symm).trans hEq.symm
    hNN_zone := fun k w₁ w₂ hne hEq => by
      rw [hgN_core, hgN_core] at hEq
      have hne' : (pkg k).Φ_G_neg.toHomeomorph w₁ ≠ (pkg k).Φ_G_neg.toHomeomorph w₂ :=
        fun h => hne ((pkg k).Φ_G_neg.toHomeomorph.injective h)
      refine ⟨P.zone_gN_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone w₁ (Or.inl ⟨(pkg k).Φ_G_neg.toHomeomorph w₂, ?_, ?_⟩),
        P.zone_gN_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone w₂ (Or.inl ⟨(pkg k).Φ_G_neg.toHomeomorph w₁, ?_, ?_⟩)⟩
      · intro h; exact hne' ((hΦneg_mob_eq k w₁).trans h)
      · exact (congrArg (gN_base k).core (hΦneg_mob_eq k w₁).symm).trans hEq
      · intro h; exact hne'.symm ((hΦneg_mob_eq k w₂).trans h)
      · exact (congrArg (gN_base k).core (hΦneg_mob_eq k w₂).symm).trans hEq.symm
    hPN_zone := fun k wP wN hEq => by
      rw [hgP_core, hgN_core] at hEq
      refine ⟨P.zone_gP_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone wP (Or.inr (Or.inl ⟨(pkg k).Φ_G_neg.toHomeomorph wN, ?_⟩)),
        P.zone_gN_of_mobius k (pkg k).δ (pkg k).hδ_pos (pkg k).hδ_zone wN (Or.inr (Or.inl ⟨(pkg k).Φ_G.toHomeomorph wP, ?_⟩))⟩
      · exact (congrArg (gP_base k).core (hΦ_mob_eq k wP).symm).trans hEq
      · exact hEq.trans (congrArg (gN_base k).core (hΦneg_mob_eq k wN))
    hfin_PP := fun k => (hself_all k).choose
    hfin_NN := fun k => (hself_all k).choose_spec.choose
    hfin_PN := fun k => (hself_all k).choose_spec.choose_spec.choose
    htr_PP := fun k => (hself_all k).choose_spec.choose_spec.choose_spec.1
    htr_NN := fun k => (hself_all k).choose_spec.choose_spec.choose_spec.2.1
    htr_PN := fun k => (hself_all k).choose_spec.choose_spec.choose_spec.2.2.1
    hsum_G := fun k => (hself_all k).choose_spec.choose_spec.choose_spec.2.2.2
  }
  exact ⟨⟨I_final, F_neck⟩⟩

theorem exists_step3_preparedSmoothNeckWitness_fixedRaw_c7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D_end : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D_end eU δ_in) :
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid)
      (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G : Step3GeometricDualPackage_A7 A'.belt A'.att)
      (_hreg : ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
      (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid)
      (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
      (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
      (hdiag : ∀ i, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
        (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
        (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1),
      let Col := Classical.choice
        (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
      let F := G.toLocallyFiniteGeometry Col
      let X := step3_fixedRawGeometry A' F
        (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
          S.F_self_smooth_int S.regular_level_five_halves)
      Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  let M := BKKPR20MiddleLevel5D S
  letI : ChartedSpace Euc4 M :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  dsimp only
  intro orient A' G hreg θ_S θ_T p hpS hpT hdiag
  exact exists_step3_preparedSmoothNeckWitness_fixedRaw_abstract_c7
    (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
      S.F_self_smooth_int S.regular_level_five_halves)
    orient A' G hreg θ_S θ_T p hpS hpT hdiag

end FixedRawAssembly

/-! ## Section 4 — Unconditional Closure of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`) -/

/-- **CLOSES FRONTIER #7 (`Step3SelectedA7RawNeckProducerResidual5D`)** unconditionally on
`propext`, `Classical.choice`, `Quot.sound` only! -/
theorem step3SelectedA7RawNeckProducerResidual5D_Close7 :
    Step3SelectedA7RawNeckProducerResidual5D := by
  intro P _ _ _ _ _ _ U hU D_end eU δ_in S pkg hδ_small L₀ hL₀_track
  letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', G, hreg⟩ :=
    Poincare4DModern.Accept.a7_regular_closed S pkg hδ_small L₀ hL₀_track orient A
  refine ⟨A', G, fun θ_S θ_T p hpS hpT hdiag => ?_⟩
  exact exists_step3_preparedSmoothNeckWitness_fixedRaw_c7 S orient A' G hreg θ_S θ_T p hpS hpT hdiag

#print axioms exists_step3_preparedSmoothNeckWitness_fixedRaw_c7
#print axioms step3SelectedA7RawNeckProducerResidual5D_Close7

end Poincare4DModern.Outer
