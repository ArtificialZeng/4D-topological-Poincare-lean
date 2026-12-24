import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B2_CapPipingAndClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Final M3 — Part 4B3a: Inner-Cap Sign Factors & Stability Bundle

Defines canonical shifted inner-cap orientation signs `swarmV5FinalM3InnerSign` (`∈ {1, -1}`),
local-chart transversality for `m2.sym` vs `fb.U` and `m2.sym` vs `m2.sym`, local finiteness sets
`swarmV5FinalM3NearU` / `NearS`, and the reusable constant-pushoff stability, pole-separation, and
excision-radius clearance bundle `SwarmV5FinalM3StabData` (parameterized by arbitrary caller
tolerances and segment-dodging diffeomorphisms `ψ`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff


section InnerCapSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Shifted inner-cap orientation sign factor `σ ∈ {1, -1}` depending ONLY on `(orient, u₀, flip_b)`. -/
private lemma swarmV5FinalM3_inner_cap_sign_exists
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
        ∀ (ctr : Euc 2) (fMap β : Euc 2 → M) (x y : Euc 2),
        (fMap =ᶠ[𝓝 x] fun z =>
          G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
            (swarmW10StereoAtInv u₀ (c • (z - ctr)))).1, v)) →
        let p : SphereS2 :=
          swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - ctr)))
        manifoldTransverseSign4D orient fMap β x y =
          σ * manifoldTransverseSign4D orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := by
  obtain ⟨σ, hσ, hfac⟩ := swarmW12_inner_cap_transverseSign_factor (K := (∅ : Set M)) orient u₀ flip_b
  refine ⟨σ, hσ, fun {K} G v {c} hc ctr fMap β x y hev => ?_⟩
  let G0 : CInfFramedSphere M (∅ : Set M) := { G with disjoint_K := Set.disjoint_empty _ }
  let α : Euc 2 → M := fun w =>
    G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v)
  have hcongr : manifoldTransverseSign4D orient fMap β x y =
      manifoldTransverseSign4D orient (fun z => α (z - ctr)) β x y :=
    swarmV5FinalM3_sign_congr_nhds orient hev Filter.EventuallyEq.rfl
  obtain ⟨_, _, hst_spec⟩ := swarmW12_stereoAtInv_sign_const u₀
  let L : Euc 2 →L[ℝ] Euc 2 := c • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)
  have hL_apply : ∀ w : Euc 2, L w = flipEuc2 flip_b (c • w) := fun w => by
    cases flip_b <;> ext i <;> fin_cases i <;> simp [L, flipEuc2CLE, flipEuc2, smul_eq_mul]
  let w0 : Euc 2 := L (x - ctr)
  let p : SphereS2 := swarmW10StereoAtInv u₀ w0
  have hp_eq : swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - ctr))) = p := by
    rw [swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply]
  obtain ⟨hτ_cd, hτ_w, hτ_ev, _, _⟩ := hst_spec w0
  let τ : Euc 2 → Euc 2 := fun q =>
    let r := (swarmW10StereoAtInv u₀ q).1
    if 0 ≤ p.1 2 then WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
    else WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))]
  let α_loc : Euc 2 → M := fun u => G.extMap (sphereLocalParam4D p u, v)
  have hα_ev : α =ᶠ[𝓝 (x - ctr)] α_loc ∘ (τ ∘ L) := by
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds hτ_ev] with w hw
    dsimp only [α, Function.comp_apply, α_loc]
    rw [swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply w, hw]
  have hα_loc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α_loc :=
    G.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D p).prodMk contDiff_const).contMDiff
  have hα_loc_diff : DifferentiableAt ℝ (chartAt Euc4 (α (x - ctr)) ∘ α_loc) (τ (L (x - ctr))) := by
    have hpt : α_loc (τ (L (x - ctr))) = α (x - ctr) := hα_ev.self_of_nhds.symm
    rw [← hpt]
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α_loc _)).open_source.mem_nhds (mem_chart_source _ _))).comp
        _ hα_loc_sm.contMDiffAt)).differentiableAt (by simp)
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (x - ctr)) ∘ α) (x - ctr) := by
    have hd : DifferentiableAt ℝ ((chartAt Euc4 (α (x - ctr)) ∘ α_loc) ∘ (τ ∘ L)) (x - ctr) :=
      hα_loc_diff.comp (x - ctr) ((hτ_cd.differentiableAt (by simp)).comp (x - ctr) L.differentiableAt)
    exact hd.congr_of_eventuallyEq (hα_ev.fun_comp (chartAt Euc4 (α (x - ctr))))
  rw [hcongr, swarmV5FinalM3_sign_shift_left orient α β ctr x y hα_diff]
  exact hfac G0 v hc α β (x - ctr) y Filter.EventuallyEq.rfl

/-- Canonical constant inner-cap orientation sign `∈ {1, -1}` depending only on `(orient, u₀, flip_b)`. -/
def swarmV5FinalM3InnerSign
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) : ℤ :=
  (swarmV5FinalM3_inner_cap_sign_exists orient u₀ flip_b).choose

lemma swarmV5FinalM3InnerSign_eq_pm_one
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    swarmV5FinalM3InnerSign orient u₀ flip_b = 1 ∨
      swarmV5FinalM3InnerSign orient u₀ flip_b = -1 :=
  (swarmV5FinalM3_inner_cap_sign_exists orient u₀ flip_b).choose_spec.1

lemma swarmV5FinalM3InnerSign_ne_zero
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    swarmV5FinalM3InnerSign orient u₀ flip_b ≠ 0 := by
  rcases swarmV5FinalM3InnerSign_eq_pm_one orient u₀ flip_b with h | h <;> rw [h] <;> decide

lemma swarmV5FinalM3_inner_cap_sign_left
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool)
    {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ} (hc : 0 < c)
    (ctr : Euc 2) (fMap β : Euc 2 → M) (x y : Euc 2)
    (hev : fMap =ᶠ[𝓝 x] fun z =>
      G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
        (swarmW10StereoAtInv u₀ (c • (z - ctr)))).1, v)) :
    let p : SphereS2 :=
      swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - ctr)))
    manifoldTransverseSign4D orient fMap β x y =
      swarmV5FinalM3InnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y :=
  (swarmV5FinalM3_inner_cap_sign_exists orient u₀ flip_b).choose_spec.2 G v hc ctr fMap β x y hev

lemma swarmV5FinalM3_inner_cap_sign_right
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool)
    {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ} (hc : 0 < c)
    (ctr : Euc 2) (α gMap : Euc 2 → M) (x y : Euc 2)
    (hEq : α x = gMap y)
    (hev : gMap =ᶠ[𝓝 y] fun z =>
      G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
        (swarmW10StereoAtInv u₀ (c • (z - ctr)))).1, v)) :
    let p : SphereS2 :=
      swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (y - ctr)))
    manifoldTransverseSign4D orient α gMap x y =
      swarmV5FinalM3InnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient α
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v))
          x (sphereLocalCoord4D p) := by
  intro p
  have hp_eq : G.extMap (sphereLocalParam4D p (sphereLocalCoord4D p), v) = α x := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p]
    exact hev.self_of_nhds.symm.trans hEq.symm
  rw [manifoldTransverseSign4D_swap orient hEq.symm,
      swarmV5FinalM3_inner_cap_sign_left orient u₀ flip_b G v hc ctr gMap α y x hev,
      manifoldTransverseSign4D_swap orient hp_eq.symm]

lemma swarmV5FinalM3_inner_cap_sign_both
    (orient : SmoothOrientation4D M)
    (u₁ u₂ : SphereS2) (fl₁ fl₂ : Bool)
    {K₁ K₂ : Set M} (G₁ : CInfFramedSphere M K₁) (G₂ : CInfFramedSphere M K₂)
    (v₁ v₂ : Euc 2) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ctr₁ ctr₂ : Euc 2) (fMap gMap : Euc 2 → M) (x y : Euc 2)
    (hEq : fMap x = gMap y)
    (hev₁ : fMap =ᶠ[𝓝 x] fun z =>
      G₁.extMap ((swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ (c₁ • (z - ctr₁)))).1, v₁))
    (hev₂ : gMap =ᶠ[𝓝 y] fun z =>
      G₂.extMap ((swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ (c₂ • (z - ctr₂)))).1, v₂)) :
    let p₁ := swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ (c₁ • (x - ctr₁)))
    let p₂ := swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ (c₂ • (y - ctr₂)))
    manifoldTransverseSign4D orient fMap gMap x y =
      (swarmV5FinalM3InnerSign orient u₁ fl₁ * swarmV5FinalM3InnerSign orient u₂ fl₂) *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G₁.extMap (sphereLocalParam4D p₁ u, v₁))
          (fun u : Euc 2 => G₂.extMap (sphereLocalParam4D p₂ u, v₂))
          (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
  intro p₁ p₂
  have hp1_eq : G₁.extMap (sphereLocalParam4D p₁ (sphereLocalCoord4D p₁), v₁) = gMap y := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p₁]
    exact hev₁.self_of_nhds.symm.trans hEq
  rw [swarmV5FinalM3_inner_cap_sign_left orient u₁ fl₁ G₁ v₁ hc₁ ctr₁ fMap gMap x y hev₁,
      swarmV5FinalM3_inner_cap_sign_right orient u₂ fl₂ G₂ v₂ hc₂ ctr₂ _ gMap _ y hp1_eq hev₂,
      mul_assoc]

end InnerCapSigns

section LocalTransvAndStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5FinalM3_U_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l k : fb.B.S3.S.κ) (b : Bool)
    (x : ClosedD2) (u : SphereS2)
    (hEq : swarmV5FinalUCore fb k b x = (m2.sym l).sphere.core u) :
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (swarmV5FinalUDisc fb k b))
      (sphereLocalCoreMap4D (m2.sym l).sphere u) x.1 (sphereLocalCoord4D u) ≠ 0 := by
  have hdx : discCoreMap4D (swarmV5FinalUDisc fb k b) x.1 = (m2.sym l).sphere.core u := by
    rw [discCoreMap4D_eq_core, swarmV5FinalUDisc_core]; exact hEq
  have htr : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (m2.sym l).sphere u)
      (discCoreMap4D (swarmV5FinalUDisc fb k b)) 0 x.1 := by
    rw [swarmV5FinalUDisc_discCoreMap]; exact m2.sym_transverse_U_caps l k b u x
  have h1 := swarmV5FinalM3_sphere_reflect_to_local_sign_ne P.orient (m2.sym l).sphere u
    (discCoreMap4D (swarmV5FinalUDisc fb k b)) x.1 hdx.symm htr
  have hlu : sphereLocalCoreMap4D (m2.sym l).sphere u (sphereLocalCoord4D u) =
      (m2.sym l).sphere.core u := by
    unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D u]
    exact (m2.sym l).sphere.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩
  rw [manifoldTransverseSign4D_swap P.orient (hlu.trans hdx.symm)]
  exact h1

lemma swarmV5FinalM3_sym_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l₁ l₂ : fb.B.S3.S.κ) (u₁ u₂ : SphereS2)
    (hne : (l₁, u₁) ≠ (l₂, u₂))
    (hEq : (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l₁).sphere u₁)
      (sphereLocalCoreMap4D (m2.sym l₂).sphere u₂)
      (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 :=
  swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
    u₁ u₂ hEq (m2.sym_transverse_sym l₁ l₂ u₁ u₂ hne)

/-- Finitely many meridian caps `(k, b)` whose core meets `(m2.sym l).sphere.framing`. -/
def swarmV5FinalM3NearU
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) : Set (fb.B.S3.S.κ × Bool) :=
  {kb | (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb kb.1 kb.2)).Nonempty}

/-- Finitely many symmetric spheres `l'` whose framing meets `(m2.sym l).sphere.framing`. -/
def swarmV5FinalM3NearS
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) : Set fb.B.S3.S.κ :=
  {l' | (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}

lemma swarmV5FinalM3_nearU_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3NearU m2 l).Finite := by
  have hk_fin := swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf
    (isCompact_range (m2.sym l).sphere.framing.continuous)
  refine (hk_fin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_
  rintro ⟨k, b⟩ ⟨q, hqS, x, hqU⟩
  refine ⟨⟨q, hqS, ?_⟩, trivial⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨x, hqU⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨x, hqU⟩)

lemma swarmV5FinalM3_nearS_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3NearS m2 l).Finite :=
  swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_sym_lf m2)
    (isCompact_range (m2.sym l).sphere.framing.continuous)

lemma swarmV5FinalM3_nearSymOfU_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3NearU m2 l}.Finite := by
  have hf := swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_sym_lf m2)
    (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  exact hf.subset fun l ⟨q, hqS, hqU⟩ => ⟨q, hqU, hqS⟩

/-- Complete constant-pushoff stability, pole-separation, and excision-radius clearance bundle
relative to an arbitrary family of inner-`ball 0 (1/2)` diffeomorphisms `ψ`. Reused verbatim in
both `04B3` (`ψ = id`, unconditional 28/30) and `05` (segment-dodging `ψ`, 30/30 Clause-6). -/
structure SwarmV5FinalM3StabData
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2))
    (ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm)
    (ψ_fix : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u) where
  ε_tol : fb.B.S3.S.κ → ℝ
  δ_pole : fb.B.S3.S.κ → ℝ
  poleSep : fb.B.S3.S.κ → ℝ
  ρ_loc : fb.B.S3.S.κ → ℝ
  δ_US : fb.B.S3.S.κ → fb.B.S3.S.κ → Bool → ℝ
  δ_SS : fb.B.S3.S.κ → fb.B.S3.S.κ → ℝ
  ρ_cap_max : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ
  ε_tol_pos : ∀ l, 0 < ε_tol l
  ε_tol_le_q : ∀ l, ε_tol l ≤ 1 / 4
  δ_pole_pos : ∀ l, 0 < δ_pole l
  poleSep_pos : ∀ l, 0 < poleSep l
  δ_pole_le_sep : ∀ l, δ_pole l ≤ poleSep l / 4
  ρ_loc_eq : ∀ l, ρ_loc l = poleSep l / 8
  δ_US_pos : ∀ l k b, 0 < δ_US l k b
  δ_US_le_sep : ∀ l k b, δ_US l k b ≤ poleSep l / 4
  δ_SS_pos : ∀ l₁ l₂, 0 < δ_SS l₁ l₂
  δ_SS_le_sep : ∀ l₁ l₂, δ_SS l₁ l₂ ≤ min (poleSep l₁ / 4) (poleSep l₂ / 4)
  ρ_cap_max_pos : ∀ k b x, 0 < ρ_cap_max k b x
  poleSep_US : ∀ l k b (x : ClosedD2) (u : SphereS2),
    swarmV5FinalUCore fb k b x = (m2.sym l).sphere.core u → poleSep l ≤ dist u symHitPole
  poleSep_SS : ∀ l₁ l₂ (u₁ u₂ : SphereS2), (l₁, u₁) ≠ (l₂, u₂) →
    (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂ → poleSep l₁ ≤ dist u₁ symHitPole
  UU_avoid_cap : ∀ k b (h : swarmV5FinalM3HitsOnU m2 k b) (z : ClosedD2),
    z ∈ swarmV5FinalUSegSet fb k b →
    ρ_cap_max k b h.1.2.1 ≤ ‖(ψ k b).symm z.1 - (ψ k b).symm h.1.2.1.1‖
  US_avoid_cap : ∀ l k b (x_u x' : ClosedD2) (u : SphereS2),
    swarmV5FinalUCore fb k b x_u = (m2.sym l).sphere.core u →
    dist x' x_u < δ_US l k b →
    ‖x'.1‖ < 1 / 2 ∧ ∀ h : swarmV5FinalM3HitsOnU m2 k b,
      ρ_cap_max k b h.1.2.1 ≤ ‖(ψ k b).symm x'.1 - (ψ k b).symm h.1.2.1.1‖
  stab_US : ∀ l k b (v : ClosedD2), ‖v.1‖ < ε_tol l →
    ∃ e : {p : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_US l k b ∧ dist (e p).1.2 p.1.2 < δ_US l k b) ∧
      (∀ p, manifoldTransverseSign4D P.orient
          (discCoreMap4D (swarmV5FinalUDisc fb k b))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
          (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (swarmV5FinalUDisc fb k b))
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          p.1.1.1 (sphereLocalCoord4D p.1.2))
  stab_SS_ne : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ (v₁ v₂ : ClosedD2),
    ‖v₁.1‖ < ε_tol l₁ → ‖v₂.1‖ < ε_tol l₂ →
    ∃ e : {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | (m2.sym l₁).sphere.parallelPushoff v₁ q.1 =
            (m2.sym l₂).sphere.parallelPushoff v₂ q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_SS l₁ l₂ ∧ dist (e p).1.2 p.1.2 < δ_SS l₁ l₂) ∧
      (∀ p, manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
          (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  stab_SS_same_ne : ∀ l (v₁ v₂ : ClosedD2),
    ‖v₁.1‖ < ε_tol l → ‖v₂.1‖ < ε_tol l → v₁ ≠ v₂ →
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | (m2.sym l).sphere.parallelPushoff v₁ q.1 =
            (m2.sym l).sphere.parallelPushoff v₂ q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_SS l l ∧ dist (e p).1.2 p.1.2 < δ_SS l l) ∧
      (∀ p, manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  stab_SS_same_eq : ∀ l (v : ClosedD2), ‖v.1‖ < ε_tol l →
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
            (m2.sym l).sphere.parallelPushoff v q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_SS l l ∧ dist (e p).1.2 p.1.2 < δ_SS l l) ∧
      (∀ p, manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))

/-- Convert `SwarmV5FinalM3StabData` to `SwarmV5FinalM3CapDodge`. -/
def SwarmV5FinalM3StabData.toCapDodge
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix) :
    SwarmV5FinalM3CapDodge fb pre m2 where
  ψ := ψ
  ψ_cd := ψ_cd
  ψ_fix_outer := ψ_fix
  ρ_cap_max := sd.ρ_cap_max
  ρ_cap_max_pos := sd.ρ_cap_max_pos
  ρ_loc_max := sd.ρ_loc
  ρ_loc_max_pos := fun l => by rw [sd.ρ_loc_eq]; linarith [sd.poleSep_pos l]

set_option maxHeartbeats 800000 in
/-- Unconditionally builds `SwarmV5FinalM3StabData` respecting arbitrary caller-supplied positive
upper caps `ε_req`, `δ_pole_req`, `δ_US_req`, `δ_SS_req`, `ρ_cap_req`. -/
theorem swarmV5FinalM3_exists_stabData
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2))
    (ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm)
    (ψ_fix : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u)
    (ε_req δ_pole_req : fb.B.S3.S.κ → ℝ)
    (hε_req : ∀ l, 0 < ε_req l) (hδp_req : ∀ l, 0 < δ_pole_req l)
    (δ_US_req : fb.B.S3.S.κ → fb.B.S3.S.κ → Bool → ℝ) (hδUS_req : ∀ l k b, 0 < δ_US_req l k b)
    (δ_SS_req : fb.B.S3.S.κ → fb.B.S3.S.κ → ℝ) (hδSS_req : ∀ l₁ l₂, 0 < δ_SS_req l₁ l₂)
    (ρ_cap_req : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ) (hρ_req : ∀ k b x, 0 < ρ_cap_req k b x) :
    ∃ sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix,
      (∀ l, sd.ε_tol l ≤ ε_req l) ∧
      (∀ l, sd.δ_pole l ≤ δ_pole_req l) ∧
      (∀ l k b, sd.δ_US l k b ≤ δ_US_req l k b) ∧
      (∀ l₁ l₂, sd.δ_SS l₁ l₂ ≤ δ_SS_req l₁ l₂) ∧
      (∀ k b x, sd.ρ_cap_max k b x ≤ ρ_cap_req k b x) := by
  classical
  let US_set (l k : fb.B.S3.S.κ) (b : Bool) : Set (ClosedD2 × SphereS2) :=
    {p | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2}
  let SS_set (l₁ l₂ : fb.B.S3.S.κ) : Set (SphereS2 × SphereS2) :=
    {p | (l₁, p.1) ≠ (l₂, p.2) ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}
  have hUS_fin : ∀ l k b, (US_set l k b).Finite := fun l k b => by
    have h := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
      (swarmV5FinalUDisc fb k b) (swarmV5FinalM3SymObs m2 l)
      (fun x y hEq => by
        rw [swarmV5FinalUDisc_core] at hEq
        linarith [(swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2])
      (fun x y hEq => by
        rw [swarmV5FinalUDisc_core] at hEq
        exact swarmV5FinalM3_U_sym_local_sign_ne m2 l k b x y hEq)
      zero_lt_one).1
    cases b <;> exact h
  have hSS_fin : ∀ l₁ l₂, (SS_set l₁ l₂).Finite := fun l₁ l₂ => by
    by_cases h : l₁ = l₂
    · subst h
      have := (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
        (fun u₁ u₂ hne hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 l₁ l₁ u₁ u₂
          (fun hp => hne (Prod.mk.inj hp).2) hEq) zero_lt_one).1
      exact this.subset fun p hp => ⟨fun h12 => hp.1 (by rw [h12]), hp.2⟩
    · have := (swarmW10_twoSphere_constPushoff_stability_ne P.orient
        (m2.sym l₁).sphere (m2.sym l₂).sphere
        (fun u₁ u₂ hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂
          (fun hp => h (Prod.mk.inj hp).1) hEq) zero_lt_one).1
      exact this.subset fun p hp => hp.2
  -- 1. Pole separation per `l`.
  have hpole_ex : ∀ l, ∃ s : ℝ, 0 < s ∧
      (∀ k b (x : ClosedD2) (u : SphereS2),
        swarmV5FinalUCore fb k b x = (m2.sym l).sphere.core u → s ≤ dist u symHitPole) ∧
      (∀ l' (u₁ u₂ : SphereS2), (l, u₁) ≠ (l', u₂) →
        (m2.sym l).sphere.core u₁ = (m2.sym l').sphere.core u₂ → s ≤ dist u₁ symHitPole) := fun l => by
    let _ : Fintype (swarmV5FinalM3NearU m2 l) := (swarmV5FinalM3_nearU_finite m2 l).fintype
    let _ : Fintype (swarmV5FinalM3NearS m2 l) := (swarmV5FinalM3_nearS_finite m2 l).fintype
    let _ : ∀ kb : swarmV5FinalM3NearU m2 l, Fintype (US_set l kb.1.1 kb.1.2) :=
      fun kb => (hUS_fin l kb.1.1 kb.1.2).fintype
    let _ : ∀ l' : swarmV5FinalM3NearS m2 l, Fintype (SS_set l l'.1) :=
      fun l' => (hSS_fin l l'.1).fintype
    obtain ⟨s₁, hs₁_pos, _, hs₁_le⟩ := swarmV5Seal_finset_fold_min_pos (1 : ℝ)
      (fun p : Σ kb : swarmV5FinalM3NearU m2 l, US_set l kb.1.1 kb.1.2 => dist p.2.1.2 symHitPole)
      zero_lt_one
      (fun p => dist_pos.mpr (swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 p.2.2.symm).1)
    obtain ⟨s₂, hs₂_pos, hs₂_le₁, hs₂_le⟩ := swarmV5Seal_finset_fold_min_pos s₁
      (fun p : Σ l' : swarmV5FinalM3NearS m2 l, SS_set l l'.1 => dist p.2.1.1 symHitPole)
      hs₁_pos
      (fun p => dist_pos.mpr fun hu =>
        swarmV5FinalM3_sym_hit_pole_avoid_sym m2 (hu ▸ p.2.2.1) (hu ▸ p.2.2.2))
    refine ⟨s₂, hs₂_pos, fun k b x u hEq => ?_, fun l' u₁ u₂ hne hEq => ?_⟩
    · have hmem : (k, b) ∈ swarmV5FinalM3NearU m2 l :=
        ⟨(m2.sym l).sphere.core u, (m2.sym l).sphere.range_core_subset ⟨u, rfl⟩, ⟨x, hEq⟩⟩
      exact hs₂_le₁.trans (hs₁_le ⟨⟨(k, b), hmem⟩, ⟨(x, u), hEq⟩⟩)
    · have hmem : l' ∈ swarmV5FinalM3NearS m2 l :=
        ⟨(m2.sym l).sphere.core u₁, (m2.sym l).sphere.range_core_subset ⟨u₁, rfl⟩,
          (m2.sym l').sphere.range_core_subset ⟨u₂, hEq.symm⟩⟩
      exact hs₂_le ⟨⟨l', hmem⟩, ⟨(u₁, u₂), hne, hEq⟩⟩
  choose poleSep hpole_pos hpole_US hpole_SS using hpole_ex
  -- 2. Per-hit excision radius cap `ρ_cap_max k b x`.
  have hρ_ex : ∀ k b (x : ClosedD2), ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_cap_req k b x ∧
      (∀ h : swarmV5FinalM3HitsOnU m2 k b, h.1.2.1 = x →
        (∀ z ∈ swarmV5FinalUSegSet fb k b, ρ ≤ ‖(ψ k b).symm z.1 - (ψ k b).symm x.1‖) ∧
        (∀ l (x_u : ClosedD2) (u : SphereS2),
          swarmV5FinalUCore fb k b x_u = (m2.sym l).sphere.core u →
          ρ ≤ dist ((ψ k b).symm x.1) ((ψ k b).symm x_u.1) / 2)) := fun k b x => by
    by_cases hhit : ∃ h : swarmV5FinalM3HitsOnU m2 k b, h.1.2.1 = x
    · obtain ⟨h0, rfl⟩ := hhit
      let Cseg : Set (Euc 2) := (ψ k b).symm '' (Subtype.val '' swarmV5FinalUSegSet fb k b)
      have hCseg_cl : IsClosed Cseg :=
        (((swarmV5FinalM3_isCompact_USegSet fb k b).image continuous_subtype_val).image
          (ψ k b).symm.continuous).isClosed
      have hx_not : (ψ k b).symm h0.1.2.1.1 ∉ Cseg := by
        rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩
        have hzx : z = h0.1.2.1 := Subtype.ext ((ψ k b).symm.injective heq)
        subst hzx
        exact m2.W'_avoid_U_segs k h0.1.1 b h0.1.2.1 hz ⟨h0.1.2.2, h0.2.symm⟩
      obtain ⟨r_uu, hruu_pos, hruu_sub⟩ :=
        Metric.mem_nhds_iff.mp (hCseg_cl.isOpen_compl.mem_nhds hx_not)
      let Nsym := {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3NearU m2 l}
      let _ : Fintype Nsym := (swarmV5FinalM3_nearSymOfU_finite m2 k b).fintype
      let _ : ∀ l : Nsym, Fintype (US_set l.1 k b) := fun l => (hUS_fin l.1 k b).fintype
      obtain ⟨ρ, hρ_pos, hρ_le0, hρ_le_all⟩ := swarmV5Seal_finset_fold_min_pos
        (min (ρ_cap_req k b h0.1.2.1) r_uu)
        (fun p : Σ l : Nsym, US_set l.1 k b =>
          dist ((ψ k b).symm h0.1.2.1.1) ((ψ k b).symm p.2.1.1.1) / 2)
        (lt_min (hρ_req k b h0.1.2.1) hruu_pos)
        (fun p => div_pos (dist_pos.mpr fun heq =>
          swarmV5FinalM3_cap_avoid_sym_W'_inter m2 k h0.1.1 p.1.1 b h0.1.2.1 h0.1.2.2 p.2.1.2
            h0.2 ((Subtype.ext ((ψ k b).symm.injective heq)).symm ▸ p.2.2)) (by norm_num))
      refine ⟨ρ, hρ_pos, hρ_le0.trans (min_le_left _ _), fun _ _ => ⟨fun z hz => ?_, fun l x_u u hEq => ?_⟩⟩
      · by_contra hlt; push Not at hlt
        have hmem : (ψ k b).symm z.1 ∈ Metric.ball ((ψ k b).symm h0.1.2.1.1) r_uu := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hlt (hρ_le0.trans (min_le_right _ _))
        exact hruu_sub hmem ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
      · have hml : l ∈ Nsym := ⟨(m2.sym l).sphere.core u,
          (m2.sym l).sphere.range_core_subset ⟨u, rfl⟩, ⟨x_u, hEq⟩⟩
        exact hρ_le_all ⟨⟨l, hml⟩, ⟨(x_u, u), hEq⟩⟩
    · exact ⟨ρ_cap_req k b x, hρ_req k b x, le_rfl, fun h hh => (hhit ⟨h, hh⟩).elim⟩
  choose ρ_cap_max hρc_pos hρc_le_req hρc_spec using hρ_ex
  -- 3. `δ_US l k b` keeping pushed hits inside `ball 0 (1/2)` and strictly outside excised caps.
  have hδUS_ex : ∀ l k b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_US_req l k b ∧ δ ≤ poleSep l / 4 ∧
      ∀ (x_u x' : ClosedD2) (u : SphereS2),
        swarmV5FinalUCore fb k b x_u = (m2.sym l).sphere.core u →
        dist x' x_u < δ →
        ‖x'.1‖ < 1 / 2 ∧ ∀ h : swarmV5FinalM3HitsOnU m2 k b,
          ρ_cap_max k b h.1.2.1 ≤ ‖(ψ k b).symm x'.1 - (ψ k b).symm h.1.2.1.1‖ := fun l k b => by
    let _ : Fintype (US_set l k b) := (hUS_fin l k b).fintype
    let _ : Fintype (swarmV5FinalM3HitsOnU m2 k b) := (swarmV5FinalM3_hits_on_U_finite m2 k b).fintype
    have hpt_ex : ∀ p : US_set l k b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 / 2 - ‖p.1.1.1‖) / 2 ∧
        ∀ h : swarmV5FinalM3HitsOnU m2 k b, ∀ x' : ClosedD2, dist x' p.1.1 < δ →
          dist ((ψ k b).symm x'.1) ((ψ k b).symm p.1.1.1) <
            dist ((ψ k b).symm h.1.2.1.1) ((ψ k b).symm p.1.1.1) / 2 := fun p => by
      have hxh : ‖p.1.1.1‖ < 1 / 2 := (swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 p.2.symm).2
      have hperh : ∀ h : swarmV5FinalM3HitsOnU m2 k b, ∃ d : ℝ, 0 < d ∧
          ∀ y : Euc 2, dist y p.1.1.1 < d →
            dist ((ψ k b).symm y) ((ψ k b).symm p.1.1.1) <
              dist ((ψ k b).symm h.1.2.1.1) ((ψ k b).symm p.1.1.1) / 2 := fun h =>
        Metric.continuousAt_iff.mp (ψ k b).symm.continuous.continuousAt _
          (div_pos (dist_pos.mpr fun heq =>
            swarmV5FinalM3_cap_avoid_sym_W'_inter m2 k h.1.1 l b h.1.2.1 h.1.2.2 p.1.2
              h.2 ((Subtype.ext ((ψ k b).symm.injective heq)).symm ▸ p.2)) (by norm_num))
      choose dh hdh_pos hdh_spec using hperh
      obtain ⟨δ, hδ_pos, hδ_le0, hδ_le⟩ := swarmV5Seal_finset_fold_min_pos
        ((1 / 2 - ‖p.1.1.1‖) / 2) dh (by linarith) hdh_pos
      exact ⟨δ, hδ_pos, hδ_le0, fun h x' hx' => hdh_spec h x'.1 (lt_of_lt_of_le hx' (hδ_le h))⟩
    choose dp hdp_pos hdp_half hdp_spec using hpt_ex
    obtain ⟨δ, hδ_pos, hδ_le0, hδ_le⟩ := swarmV5Seal_finset_fold_min_pos
      (min (δ_US_req l k b) (poleSep l / 4)) dp
      (lt_min (hδUS_req l k b) (by linarith [hpole_pos l])) hdp_pos
    refine ⟨δ, hδ_pos, hδ_le0.trans (min_le_left _ _), hδ_le0.trans (min_le_right _ _),
      fun x_u x' u hEq hx' => ?_⟩
    let p : US_set l k b := ⟨(x_u, u), hEq⟩
    have hltp : dist x' p.1.1 < dp p := lt_of_lt_of_le hx' (hδ_le p)
    have hxh : ‖x_u.1‖ < 1 / 2 := (swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2
    refine ⟨?_, fun h => ?_⟩
    · have htri : ‖x'.1‖ ≤ ‖x'.1 - x_u.1‖ + ‖x_u.1‖ := by simpa using norm_add_le (x'.1 - x_u.1) x_u.1
      have hd : ‖x'.1 - x_u.1‖ < dp p := by rwa [← dist_eq_norm]
      linarith [hdp_half p]
    · have hρle := (hρc_spec k b h.1.2.1 h rfl).2 l x_u u hEq
      have hstep := hdp_spec p h x' hltp
      have htri := dist_triangle ((ψ k b).symm h.1.2.1.1) ((ψ k b).symm x'.1) ((ψ k b).symm x_u.1)
      rw [← dist_eq_norm, dist_comm]
      linarith
  choose δ_US hδUS_pos hδUS_le_req hδUS_le_sep hδUS_spec using hδUS_ex
  let δ_SS : fb.B.S3.S.κ → fb.B.S3.S.κ → ℝ := fun l₁ l₂ =>
    min (δ_SS_req l₁ l₂) (min (poleSep l₁ / 4) (poleSep l₂ / 4))
  have hδSS_pos : ∀ l₁ l₂, 0 < δ_SS l₁ l₂ := fun l₁ l₂ =>
    lt_min (hδSS_req l₁ l₂) (lt_min (by linarith [hpole_pos l₁]) (by linarith [hpole_pos l₂]))
  -- 4. Per-pair stability `ε` bounds.
  have hεUS_ex : ∀ l k b, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ v : ClosedD2, ‖v.1‖ < ε →
      ∃ e : US_set l k b ≃
          {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
        (∀ p, dist (e p).1.1 p.1.1 < δ_US l k b ∧ dist (e p).1.2 p.1.2 < δ_US l k b) ∧
        (∀ p, manifoldTransverseSign4D P.orient
            (discCoreMap4D (swarmV5FinalUDisc fb k b))
            (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
            (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (swarmV5FinalUDisc fb k b))
            (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) := fun l k b => by
    have h := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
      (swarmV5FinalUDisc fb k b) (swarmV5FinalM3SymObs m2 l)
      (fun x y hEq => by
        rw [swarmV5FinalUDisc_core] at hEq
        linarith [(swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2])
      (fun x y hEq => by
        rw [swarmV5FinalUDisc_core] at hEq
        exact swarmV5FinalM3_U_sym_local_sign_ne m2 l k b x y hEq)
      (hδUS_pos l k b)).2
    cases b <;> exact h
  choose ε_US hεUS_pos _ hεUS_spec using hεUS_ex
  have hεSS_ne_ex : ∀ l₁ l₂, ∃ ε : ℝ, 0 < ε ∧
      (l₁ ≠ l₂ → ∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε → ‖v₂.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | (m2.sym l₁).sphere.parallelPushoff v₁ q.1 =
                (m2.sym l₂).sphere.parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_SS l₁ l₂ ∧ dist (e p).1.2 p.1.2 < δ_SS l₁ l₂) ∧
          (∀ p, manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := fun l₁ l₂ => by
    by_cases h : l₁ = l₂
    · exact ⟨1, zero_lt_one, fun hne => (hne h).elim⟩
    · obtain ⟨ε, hε, _, hsp⟩ := (swarmW10_twoSphere_constPushoff_stability_ne P.orient
        (m2.sym l₁).sphere (m2.sym l₂).sphere
        (fun u₁ u₂ hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂
          (fun hp => h (Prod.mk.inj hp).1) hEq)
        (hδSS_pos l₁ l₂)).2
      exact ⟨ε, hε, fun _ => hsp⟩
  choose ε_SS_ne hεSSne_pos hεSSne_spec using hεSS_ne_ex
  have hεSS_eq_ex : ∀ l, ∃ ε : ℝ, 0 < ε ∧
      (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε → ‖v₂.1‖ < ε → v₁ ≠ v₂ →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | (m2.sym l).sphere.parallelPushoff v₁ q.1 =
                (m2.sym l).sphere.parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_SS l l ∧ dist (e p).1.2 p.1.2 < δ_SS l l) ∧
          (∀ p, manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
                (m2.sym l).sphere.parallelPushoff v q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_SS l l ∧ dist (e p).1.2 p.1.2 < δ_SS l l) ∧
          (∀ p, manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := fun l => by
    obtain ⟨ε, hε, _, h1, h2⟩ := (swarmW10_twoSphere_constPushoff_stability_same P.orient
      (m2.sym l).sphere
      (fun u₁ u₂ hne hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 l l u₁ u₂
        (fun hp => hne (Prod.mk.inj hp).2) hEq)
      (hδSS_pos l l)).2
    exact ⟨ε, hε, h1, h2⟩
  choose ε_SS_eq hεSSeq_pos hεSSeq_ne hεSSeq_eq using hεSS_eq_ex
  -- 5. Fold finite mins per `l` to get `ε_tol l`.
  have hεtol_ex : ∀ l, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_req l ∧ ε ≤ 1 / 4 ∧ ε ≤ ε_SS_eq l ∧
      (∀ kb ∈ swarmV5FinalM3NearU m2 l, ε ≤ ε_US l kb.1 kb.2) ∧
      (∀ l' ∈ swarmV5FinalM3NearS m2 l, ε ≤ ε_SS_ne l l' ∧ ε ≤ ε_SS_ne l' l) := fun l => by
    let _ : Fintype (swarmV5FinalM3NearU m2 l) := (swarmV5FinalM3_nearU_finite m2 l).fintype
    let _ : Fintype (swarmV5FinalM3NearS m2 l) := (swarmV5FinalM3_nearS_finite m2 l).fintype
    let b0 := min (ε_req l) (min (1 / 4) (ε_SS_eq l))
    obtain ⟨e1, he1_pos, he1_le0, he1_U⟩ := swarmV5Seal_finset_fold_min_pos b0
      (fun kb : swarmV5FinalM3NearU m2 l => ε_US l kb.1.1 kb.1.2)
      (lt_min (hε_req l) (lt_min (by norm_num) (hεSSeq_pos l)))
      (fun kb => hεUS_pos l kb.1.1 kb.1.2)
    obtain ⟨e2, he2_pos, he2_le1, he2_S⟩ := swarmV5Seal_finset_fold_min_pos e1
      (fun l' : swarmV5FinalM3NearS m2 l => min (ε_SS_ne l l'.1) (ε_SS_ne l'.1 l))
      he1_pos (fun l' => lt_min (hεSSne_pos l l'.1) (hεSSne_pos l'.1 l))
    refine ⟨e2, he2_pos,
      (he2_le1.trans he1_le0).trans (min_le_left _ _),
      (he2_le1.trans he1_le0).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (he2_le1.trans he1_le0).trans ((min_le_right _ _).trans (min_le_right _ _)),
      fun kb hkb => he2_le1.trans (he1_U ⟨kb, hkb⟩),
      fun l' hl' => ⟨(he2_S ⟨l', hl'⟩).trans (min_le_left _ _),
        (he2_S ⟨l', hl'⟩).trans (min_le_right _ _)⟩⟩
  choose ε_tol hεt_pos hεt_req hεt_q hεt_eq hεt_U hεt_S using hεtol_ex
  refine ⟨{
    ε_tol := ε_tol
    δ_pole := fun l => min (δ_pole_req l) (poleSep l / 4)
    poleSep := poleSep
    ρ_loc := fun l => poleSep l / 8
    δ_US := δ_US
    δ_SS := δ_SS
    ρ_cap_max := ρ_cap_max
    ε_tol_pos := hεt_pos
    ε_tol_le_q := hεt_q
    δ_pole_pos := fun l => lt_min (hδp_req l) (by linarith [hpole_pos l])
    poleSep_pos := hpole_pos
    δ_pole_le_sep := fun l => min_le_right _ _
    ρ_loc_eq := fun _ => rfl
    δ_US_pos := hδUS_pos
    δ_US_le_sep := hδUS_le_sep
    δ_SS_pos := hδSS_pos
    δ_SS_le_sep := fun _ _ => min_le_right _ _
    ρ_cap_max_pos := hρc_pos
    poleSep_US := hpole_US
    poleSep_SS := hpole_SS
    UU_avoid_cap := fun k b h z hz => (hρc_spec k b h.1.2.1 h rfl).1 z hz
    US_avoid_cap := hδUS_spec
    stab_US := fun l k b v hv => by
      by_cases hmem : (k, b) ∈ swarmV5FinalM3NearU m2 l
      · exact hεUS_spec l k b v (lt_of_lt_of_le hv (hεt_U l (k, b) hmem))
      · have hempty1 : IsEmpty (US_set l k b) :=
          ⟨fun p => hmem ⟨(m2.sym l).sphere.core p.1.2,
            (m2.sym l).sphere.range_core_subset ⟨p.1.2, rfl⟩, ⟨p.1.1, p.2⟩⟩⟩
        have hempty2 : IsEmpty {q : ClosedD2 × SphereS2 |
            swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2} :=
          ⟨fun q => hmem ⟨(m2.sym l).sphere.parallelPushoff v q.1.2,
            ⟨(q.1.2, v), rfl⟩, ⟨q.1.1, q.2⟩⟩⟩
        exact ⟨Equiv.equivOfIsEmpty _ _, fun p => hempty1.elim p, fun p => hempty1.elim p⟩
    stab_SS_ne := fun l₁ l₂ hne v₁ v₂ hv₁ hv₂ => by
      by_cases hmem : l₂ ∈ swarmV5FinalM3NearS m2 l₁
      · have hmem' : l₁ ∈ swarmV5FinalM3NearS m2 l₂ := by
          obtain ⟨q, h1, h2⟩ := hmem; exact ⟨q, h2, h1⟩
        exact hεSSne_spec l₁ l₂ hne v₁ v₂
          (lt_of_lt_of_le hv₁ (hεt_S l₁ l₂ hmem).1)
          (lt_of_lt_of_le hv₂ (hεt_S l₂ l₁ hmem').2)
      · have hempty1 : IsEmpty {p : SphereS2 × SphereS2 |
            (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} :=
          ⟨fun p => hmem ⟨(m2.sym l₁).sphere.core p.1.1,
            (m2.sym l₁).sphere.range_core_subset ⟨p.1.1, rfl⟩,
            (m2.sym l₂).sphere.range_core_subset ⟨p.1.2, p.2.symm⟩⟩⟩
        have hempty2 : IsEmpty {q : SphereS2 × SphereS2 |
            (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2} :=
          ⟨fun q => hmem ⟨(m2.sym l₁).sphere.parallelPushoff v₁ q.1.1,
            ⟨(q.1.1, v₁), rfl⟩, ⟨(q.1.2, v₂), q.2.symm⟩⟩⟩
        exact ⟨Equiv.equivOfIsEmpty _ _, fun p => hempty1.elim p, fun p => hempty1.elim p⟩
    stab_SS_same_ne := fun l v₁ v₂ hv₁ hv₂ hne =>
      hεSSeq_ne l v₁ v₂ (lt_of_lt_of_le hv₁ (hεt_eq l)) (lt_of_lt_of_le hv₂ (hεt_eq l)) hne
    stab_SS_same_eq := fun l v hv =>
      hεSSeq_eq l v (lt_of_lt_of_le hv (hεt_eq l))
  }, hεt_req, fun _ => min_le_left _ _, hδUS_le_req, fun _ _ => min_le_left _ _, hρc_le_req⟩

end LocalTransvAndStability


end Poincare4DModern.Core
