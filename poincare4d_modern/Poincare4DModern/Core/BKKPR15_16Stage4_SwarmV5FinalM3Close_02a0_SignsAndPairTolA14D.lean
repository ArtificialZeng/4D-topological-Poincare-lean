import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Close_01_PerCapPipingA14D

/-!
# AGY #72 — Frontier #2 M3 Closer Part 02a: Inner-Cap Signs & Global Stability/Upgrade Setup (`SwarmV5FinalM3Close_02a_GlobalSetupA14D`)

Builds the acyclic global tolerance, Voronoi arc-plan, pushed-segment-dodging `dodge`, and piped-cap
bundle `SwarmV5FinalM3CloseSetup_A1 fb pre m2` unconditionally for EVERY `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)`:
1. Constant shifted inner-cap orientation signs `swarmV5FinalM3CloseInnerSign` (`∈ {1, -1}`),
   with `_left`, `_right`, `_both` multiplication formulas.
2. Closedness of `fb.B.S3.pkg.bodyObstacle_v4`, `swarmW12FineFillRadius η_fill` control of every
   `fb.U` cap framing, local-chart transverse sign non-vanishing for `sym`-`U` and `sym`-`sym`, and
   locally finite neighbor sets `swarmV5FinalM3CloseNearU_A1` / `NearS_A1`.
3. `SwarmV5FinalM3CloseSetup_A1` + **`swarmV5FinalM3Close_exists_setup_A1`** packaging `plan`,
   `dodge`, `cap`, dodge-ball clearances (`bodyObstacle_v4`, `swarmV5FinalUSegSet`, pushed SU hits &
   segments), and ready-to-use sign-flipping pushed involutions + `η_fill`-upgraded Clause-6
   fillings (`su_pair`, `ss_pair`) via Claude-gated `swarmV5FinalM3_upgrade_sym_disc_fill` (`30,398`)
   and `swarmV5FinalM3_upgrade_sym_sym_fill` (`30,235`).

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section InnerCapSignsClose

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmV5FinalM3Close_inner_cap_sign_exists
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
  obtain ⟨hτ_cd, _, hτ_ev, _, _⟩ := hst_spec w0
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
def swarmV5FinalM3CloseInnerSign
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) : ℤ :=
  (swarmV5FinalM3Close_inner_cap_sign_exists orient u₀ flip_b).choose

lemma swarmV5FinalM3CloseInnerSign_eq_pm_one
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    swarmV5FinalM3CloseInnerSign orient u₀ flip_b = 1 ∨
      swarmV5FinalM3CloseInnerSign orient u₀ flip_b = -1 :=
  (swarmV5FinalM3Close_inner_cap_sign_exists orient u₀ flip_b).choose_spec.1

lemma swarmV5FinalM3CloseInnerSign_ne_zero
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    swarmV5FinalM3CloseInnerSign orient u₀ flip_b ≠ 0 := by
  rcases swarmV5FinalM3CloseInnerSign_eq_pm_one orient u₀ flip_b with h | h <;> rw [h] <;> decide

lemma swarmV5FinalM3Close_inner_cap_sign_left
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool)
    {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ} (hc : 0 < c)
    (ctr : Euc 2) (fMap β : Euc 2 → M) (x y : Euc 2)
    (hev : fMap =ᶠ[𝓝 x] fun z =>
      G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
        (swarmW10StereoAtInv u₀ (c • (z - ctr)))).1, v)) :
    let p : SphereS2 :=
      swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - ctr)))
    manifoldTransverseSign4D orient fMap β x y =
      swarmV5FinalM3CloseInnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y :=
  (swarmV5FinalM3Close_inner_cap_sign_exists orient u₀ flip_b).choose_spec.2 G v hc ctr fMap β x y hev

lemma swarmV5FinalM3Close_inner_cap_sign_right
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
      swarmV5FinalM3CloseInnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient α
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v))
          x (sphereLocalCoord4D p) := by
  intro p
  have hp_eq : G.extMap (sphereLocalParam4D p (sphereLocalCoord4D p), v) = α x := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p]
    exact hev.self_of_nhds.symm.trans hEq.symm
  rw [manifoldTransverseSign4D_swap orient hEq.symm,
      swarmV5FinalM3Close_inner_cap_sign_left orient u₀ flip_b G v hc ctr gMap α y x hev,
      manifoldTransverseSign4D_swap orient hp_eq.symm]

lemma swarmV5FinalM3Close_inner_cap_sign_both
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
      (swarmV5FinalM3CloseInnerSign orient u₁ fl₁ * swarmV5FinalM3CloseInnerSign orient u₂ fl₂) *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G₁.extMap (sphereLocalParam4D p₁ u, v₁))
          (fun u : Euc 2 => G₂.extMap (sphereLocalParam4D p₂ u, v₂))
          (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
  intro p₁ p₂
  have hp1_eq : G₁.extMap (sphereLocalParam4D p₁ (sphereLocalCoord4D p₁), v₁) = gMap y := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p₁]
    exact hev₁.self_of_nhds.symm.trans hEq
  rw [swarmV5FinalM3Close_inner_cap_sign_left orient u₁ fl₁ G₁ v₁ hc₁ ctr₁ fMap gMap x y hev₁,
      swarmV5FinalM3Close_inner_cap_sign_right orient u₂ fl₂ G₂ v₂ hc₂ ctr₂ _ gMap _ y hp1_eq hev₂,
      mul_assoc]

end InnerCapSignsClose

section GlobalSetupA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5FinalM3Close_isClosed_bodyObstacle_v4
    (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 := by
  have h1 : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') := fb.B.S3.S.isClosed_obstacleW
  have h2 : IsClosed (⋃ m, (fb.B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) :=
    (fb.B.S3.S.outerCollar_lf.subset (fun _ => Set.image_subset_range _ _)).isClosed_iUnion fun m =>
      (isCompact_outerCollarClosedHalf.image (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have h3 : IsClosed (⋃ m, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  exact (h1.union h2).union h3

lemma swarmV5FinalM3Close_U_small_fineFill
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (swarmV5FinalUDisc fb k b).framing) := by
  refine hasControlDiameter_mono_radius
    (fun t => (chainControlRadius_le_self _ (by omega) t).trans
      (swarmV5FinalA1_stage4Piece_le_fineFill η_fill t))
    ((fb.U_small_fine k).mono ?_)
  cases b
  · exact Set.subset_union_right.trans Set.subset_union_left
  · exact Set.subset_union_right

lemma swarmV5FinalM3Close_U_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool)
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

lemma swarmV5FinalM3Close_sym_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) (u₁ u₂ : SphereS2)
    (hne : (l₁, u₁) ≠ (l₂, u₂))
    (hEq : (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l₁).sphere u₁)
      (sphereLocalCoreMap4D (m2.sym l₂).sphere u₂)
      (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 :=
  swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
    u₁ u₂ hEq (m2.sym_transverse_sym l₁ l₂ u₁ u₂ hne)

/-- Finitely many meridian caps `(k, b)` whose core meets `(m2.sym l).sphere.framing`. -/
def swarmV5FinalM3CloseNearU_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) : Set (fb.B.S3.S.κ × Bool) :=
  {kb | (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb kb.1 kb.2)).Nonempty}

/-- Finitely many symmetric spheres `l'` whose framing meets `(m2.sym l).sphere.framing`. -/
def swarmV5FinalM3CloseNearS_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) : Set fb.B.S3.S.κ :=
  {l' | (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}

lemma swarmV5FinalM3Close_nearU_finite_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3CloseNearU_A1 m2 l).Finite := by
  have hk_fin := swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf
    (isCompact_range (m2.sym l).sphere.framing.continuous)
  refine (hk_fin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_
  rintro ⟨k, b⟩ ⟨q, hqS, x, hqU⟩
  refine ⟨⟨q, hqS, ?_⟩, trivial⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨x, hqU⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨x, hqU⟩)

lemma swarmV5FinalM3Close_nearS_finite_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3CloseNearS_A1 m2 l).Finite :=
  swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (m2.sym l).sphere.framing.continuous)

lemma swarmV5FinalM3Close_nearSymOfU_finite_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3CloseNearU_A1 m2 l}.Finite := by
  have hf := swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  exact hf.subset fun l ⟨q, hqS, hqU⟩ => ⟨q, hqU, hqS⟩

/-- **Complete Global Setup & Upgrade Bundle (`SwarmV5FinalM3CloseSetup_A1`)**:
One shared choice of `(plan, dodge, cap)` supporting BOTH M3.3 (`cap_transverse`) AND M3.4
(`distinct_pair_fill`, `self_pair_fill`) simultaneously! -/
structure SwarmV5FinalM3CloseSetup_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  d_pole : fb.B.S3.S.κ → ℝ
  d_pole_pos : ∀ l, 0 < d_pole l
  ε_tol : fb.B.S3.S.κ → ℝ
  δ_pole : fb.B.S3.S.κ → ℝ
  ρ_dodge : ∀ k b, swarmV5FinalM3HitsOnU_A1 m2 k b → ℝ
  ρ_dodge_pos : ∀ k b h, 0 < ρ_dodge k b h
  dodge_sub_half : ∀ k b h,
    Metric.closedBall h.1.2.1.1 (ρ_dodge k b h) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  dodge_avoid_USeg : ∀ k b h (z : ClosedD2),
    z.1 ∈ Metric.closedBall h.1.2.1.1 (ρ_dodge k b h) → z ∉ swarmV5FinalUSegSet fb k b
  plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole
  dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2
  ψ_fix_outside : ∀ k b (u : Euc 2),
    (∀ h, ρ_dodge k b h ≤ ‖u - h.1.2.1.1‖) → dodge.ψ k b u = u ∧ (dodge.ψ k b).symm u = u
  ψ_maps_ball : ∀ k b h (u : Euc 2), u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h) →
    dodge.ψ k b u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h) ∧
      (dodge.ψ k b).symm u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h)
  ρ_loc_le : ∀ l, dodge.ρ_loc_max l ≤ d_pole l / 8
  cap : ∀ k b, SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan dodge k b
  exc_sub_dodge : ∀ k b h,
    Metric.closedBall ((dodge.ψ k b).symm h.1.2.1.1) ((cap k b).ρ_exc h) ⊆
      Metric.ball h.1.2.1.1 (ρ_dodge k b h)
  su_pair : ∀ (l k : fb.B.S3.S.κ) (b : Bool) (hW : swarmV5FinalM3HitsOnW'_A1 m2 l),
    let v := plan.vOff l hW
    let u_g := plan.u_g l hW
    let G := (m2.sym l).sphere
    let U := swarmV5FinalUCore fb k b
    let UMap := discCoreMap4D (swarmV5FinalUDisc fb k b)
    let S_v := {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = U q.2}
    ∃ inv : S_v → S_v,
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q : S_v,
        d_pole l / 2 ≤ dist q.1.1 u_g ∧
        (∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, ρ_dodge k b h < ‖q.1.2.1 - h.1.2.1.1‖) ∧
        ‖q.1.2.1‖ < 1 / 2 ∧
        manifoldTransverseSign4D P.orient
          (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
          (sphereLocalCoord4D q.1.1) q.1.2.1 ≠ 0) ∧
      (∀ q : S_v,
        decide (0 < manifoldTransverseSign4D P.orient
          (fun ξ => G.extMap (sphereLocalParam4D (inv q).1.1 ξ, v.1)) UMap
          (sphereLocalCoord4D (inv q).1.1) (inv q).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
          (sphereLocalCoord4D q.1.1) q.1.2.1))) ∧
      (∀ (q : S_v) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (t : Set.Icc (0 : ℝ) 1),
        (cap k b).ρ_exc h <
          ‖(closedD2SegPath q.1.2 (inv q).1.2 t).1 - (dodge.ψ k b).symm h.1.2.1.1‖) ∧
      (∀ (q : S_v) (flip_b : Bool) (f g : C(ClosedD2, M)) (x₁ x₂ : ClosedD2) (w₁ w₂ : Euc 2)
        (hf₁ : f x₁ = g q.1.2) (hf₂ : f x₂ = g (inv q).1.2),
        swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁) = q.1.1 →
        swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂) = (inv q).1.1 →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg q.1.2 (inv q).1.2 t.1 t.2.1 t.2.2) =
          U ⟨dodge.ψ k b (closedD2SegPath q.1.2 (inv q).1.2 t).1,
             dodge.maps_closedD2 k b _⟩) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
            whitneySegLoop f g x₁ x₂ q.1.2 (inv q).1.2 hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D₁))
  ss_pair : ∀ (l₁ l₂ : fb.B.S3.S.κ)
    (hW₁ : swarmV5FinalM3HitsOnW'_A1 m2 l₁) (hW₂ : swarmV5FinalM3HitsOnW'_A1 m2 l₂),
    let v₁ := plan.vOff l₁ hW₁
    let v₂ := plan.vOff l₂ hW₂
    let u₁ := plan.u_g l₁ hW₁
    let u₂ := plan.u_g l₂ hW₂
    let G₁ := (m2.sym l₁).sphere
    let G₂ := (m2.sym l₂).sphere
    let S_v := {q : SphereS2 × SphereS2 |
      ((⟨l₁, hW₁⟩ : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l), q.1) ≠ (⟨l₂, hW₂⟩, q.2) ∧
      G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2}
    ∃ inv : S_v → S_v,
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q : S_v,
        d_pole l₁ / 2 ≤ dist q.1.1 u₁ ∧
        d_pole l₂ / 2 ≤ dist q.1.2 u₂ ∧
        manifoldTransverseSign4D P.orient
          (fun ξ => G₁.extMap (sphereLocalParam4D q.1.1 ξ, v₁.1))
          (fun ξ => G₂.extMap (sphereLocalParam4D q.1.2 ξ, v₂.1))
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) ≠ 0) ∧
      (∀ q : S_v,
        decide (0 < manifoldTransverseSign4D P.orient
          (fun ξ => G₁.extMap (sphereLocalParam4D (inv q).1.1 ξ, v₁.1))
          (fun ξ => G₂.extMap (sphereLocalParam4D (inv q).1.2 ξ, v₂.1))
          (sphereLocalCoord4D (inv q).1.1) (sphereLocalCoord4D (inv q).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (fun ξ => G₁.extMap (sphereLocalParam4D q.1.1 ξ, v₁.1))
          (fun ξ => G₂.extMap (sphereLocalParam4D q.1.2 ξ, v₂.1))
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)))) ∧
      (∀ (q : S_v) (fl₁ fl₂ : Bool) (f g : C(ClosedD2, M))
        (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
        swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₁) = q.1.1 →
        swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₂) = (inv q).1.1 →
        swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₁) = q.1.2 →
        swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₂) = (inv q).1.2 →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u₁ fl₁
            (swarmW10StereoAtInv u₁ ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
          G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u₂ fl₂
            (swarmW10StereoAtInv u₂ ((1 - t.1) • z₁ + t.1 • z₂)))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
            whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D₁))

/-- Per-pair `sym l₁` vs `sym l₂` stability + `η_fill` fill-upgrade helper. -/
lemma swarmV5FinalM3Close_ss_pair_tol_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hdp₁ : ∀ p : {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
        (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}, d₁ ≤ dist p.1.1 symHitPole)
    (hdp₂ : ∀ p : {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
        (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}, d₂ ≤ dist p.1.2 symHitPole) :
    ∃ (δ_pol ε_v : ℝ), 0 < δ_pol ∧ 0 < ε_v ∧
      ∀ (v₁ v₂ : ClosedD2) (u₁ u₂ : SphereS2) (sameTag : Bool),
        (sameTag = true → l₁ = l₂ ∧ v₁ = v₂) →
        (sameTag = false → l₁ ≠ l₂ ∨ v₁ ≠ v₂) →
        ‖v₁.1‖ < ε_v → ‖v₂.1‖ < ε_v →
        dist u₁ symHitPole < δ_pol → dist u₂ symHitPole < δ_pol →
        let G₁ := (m2.sym l₁).sphere
        let G₂ := (m2.sym l₂).sphere
        let S_v := {q : SphereS2 × SphereS2 |
          (sameTag = true → q.1 ≠ q.2) ∧ G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2}
        ∃ inv : S_v → S_v,
          Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
          (∀ q : S_v,
            d₁ / 2 ≤ dist q.1.1 u₁ ∧ d₂ / 2 ≤ dist q.1.2 u₂ ∧
            manifoldTransverseSign4D P.orient
              (fun ξ => G₁.extMap (sphereLocalParam4D q.1.1 ξ, v₁.1))
              (fun ξ => G₂.extMap (sphereLocalParam4D q.1.2 ξ, v₂.1))
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) ≠ 0) ∧
          (∀ q : S_v,
            decide (0 < manifoldTransverseSign4D P.orient
              (fun ξ => G₁.extMap (sphereLocalParam4D (inv q).1.1 ξ, v₁.1))
              (fun ξ => G₂.extMap (sphereLocalParam4D (inv q).1.2 ξ, v₂.1))
              (sphereLocalCoord4D (inv q).1.1) (sphereLocalCoord4D (inv q).1.2)) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (fun ξ => G₁.extMap (sphereLocalParam4D q.1.1 ξ, v₁.1))
              (fun ξ => G₂.extMap (sphereLocalParam4D q.1.2 ξ, v₂.1))
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)))) ∧
          (∀ (q : S_v) (fl₁ fl₂ : Bool) (f g : C(ClosedD2, M))
            (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
            (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
            swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₁) = q.1.1 →
            swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₂) = (inv q).1.1 →
            swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₁) = q.1.2 →
            swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₂) = (inv q).1.2 →
            (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u₁ fl₁
                (swarmW10StereoAtInv u₁ ((1 - t.1) • w₁ + t.1 • w₂)))) →
            (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
              G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u₂ fl₂
                (swarmW10StereoAtInv u₂ ((1 - t.1) • z₁ + t.1 • z₂)))) →
            ∃ D₁ : C(ClosedD2, M),
              (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
                whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
              Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
              HasControlDiameter r η_fill (Set.range D₁)) := by
  classical
  let G₁ := (m2.sym l₁).sphere
  let G₂ := (m2.sym l₂).sphere
  let S₀ := {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧ G₁.core p.1 = G₂.core p.2}
  have hS₀_fin : S₀.Finite := by
    by_cases h : l₁ = l₂
    · subst h
      exact (swarmW10_twoSphere_constPushoff_stability_same P.orient G₁
        (fun y₁ y₂ hne hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₁ y₁ y₂
          (fun he => hne (Prod.mk.inj he).2) hEq) zero_lt_one).1.subset
        fun p hp => ⟨fun h1 => hp.1 (by rw [h1]), hp.2⟩
    · exact (swarmW10_twoSphere_constPushoff_stability_ne P.orient G₁ G₂
        (fun y₁ y₂ hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₂ y₁ y₂
          (fun he => h (Prod.mk.inj he).1) hEq) zero_lt_one).1.subset fun p hp => hp.2
  let _ : Fintype S₀ := hS₀_fin.fintype
  obtain ⟨inv₀, hinv₀_inv, hinv₀_ne, hinv₀_sgn, hinv₀_fill⟩ := m2.sym_pair_fill_sym l₁ l₂
  have hObs_cl := swarmV5FinalM3Close_isClosed_bodyObstacle_v4 fb
  have hupg : ∀ p : S₀, ∃ δp δv : ℝ, 0 < δp ∧ 0 < δv ∧
      ∀ (v₁ v₂ : ClosedD2) (u₁ u₂ : SphereS2) (fl₁ fl₂ : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
        ‖v₁.1‖ < δv → ‖v₂.1‖ < δv → dist u₁ symHitPole < δp → dist u₂ symHitPole < δp →
        dist (swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₁)) p.1.1 < δp →
        dist (swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ w₂)) (inv₀ p).1.1 < δp →
        dist (swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₁)) p.1.2 < δp →
        dist (swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ z₂)) (inv₀ p).1.2 < δp →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u₁ fl₁
            (swarmW10StereoAtInv u₁ ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
          G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u₂ fl₂
            (swarmW10StereoAtInv u₂ ((1 - t.1) • z₁ + t.1 • z₂)))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D₁) := fun p => by
    obtain ⟨γ₁, γ₂, D₀, hγ₁0, hγ₁1, hγ₂0, hγ₂1, hγ₁ne, hγ₂ne, hD₀b, hD₀av, hD₀sm⟩ := hinv₀_fill p
    exact swarmV5FinalM3_upgrade_sym_sym_fill η_fill P.continuous_r hObs_cl G₁ G₂
      (m2.sym_small_fineFill l₁) (m2.sym_small_fineFill l₂)
      (m2.sym_avoid_bodyObs l₁) (m2.sym_avoid_bodyObs l₂)
      p.1.1 (inv₀ p).1.1 p.1.2 (inv₀ p).1.2 p.2.2 (inv₀ p).2.2
      γ₁ γ₂ hγ₁0 hγ₁1 hγ₂0 hγ₂1 hγ₁ne hγ₂ne D₀ hD₀b hD₀av hD₀sm
  choose δp_f δv_f hδpf_pos hδvf_pos hupg_spec using hupg
  obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_all⟩ := swarmV5Seal_finset_fold_min_pos
    (min (d₁ / 4) (d₂ / 4)) δp_f (lt_min (by positivity) (by positivity)) hδpf_pos
  obtain ⟨δv_m, hδvm_pos, _, hδvm_all⟩ := swarmV5Seal_finset_fold_min_pos 1 δv_f zero_lt_one hδvf_pos
  have hstab_ex : ∃ ε_s : ℝ, 0 < ε_s ∧
      ∀ (v₁ v₂ : ClosedD2) (sameTag : Bool),
        (sameTag = true → l₁ = l₂ ∧ v₁ = v₂) →
        (sameTag = false → l₁ ≠ l₂ ∨ v₁ ≠ v₂) →
        ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s →
        ∃ e : S₀ ≃ {q : SphereS2 × SphereS2 |
            (sameTag = true → q.1 ≠ q.2) ∧ G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2},
          (∀ p : S₀, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S₀,
            manifoldTransverseSign4D P.orient
              (fun ξ => G₁.extMap (sphereLocalParam4D (e p).1.1 ξ, v₁.1))
              (fun ξ => G₂.extMap (sphereLocalParam4D (e p).1.2 ξ, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    by_cases hll : l₁ = l₂
    · subst hll
      obtain ⟨_, ε_s, hεs_pos, _, hne_st, heq_st⟩ :=
        swarmW10_twoSphere_constPushoff_stability_same P.orient G₁
          (fun y₁ y₂ hne hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₁ y₁ y₂
            (fun he => hne (Prod.mk.inj he).2) hEq) hδpt_pos
      refine ⟨ε_s, hεs_pos, fun v₁ v₂ sameTag hT hF hv₁ hv₂ => ?_⟩
      let eq0 : S₀ ≃ {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G₁.core p.1 = G₁.core p.2} :=
        Equiv.subtypeEquivRight fun p => ⟨fun hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩,
          fun hp => ⟨fun h => hp.1 (Prod.mk.inj h).2, hp.2⟩⟩
      cases sameTag
      · have hvne : v₁ ≠ v₂ := (hF rfl).resolve_left (not_not.mpr rfl)
        obtain ⟨e, hed, hes⟩ := hne_st v₁ v₂ hv₁ hv₂ hvne
        let eq1 : {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₁.parallelPushoff v₂ q.2} ≃
            {q : SphereS2 × SphereS2 | (false = true → q.1 ≠ q.2) ∧
              G₁.parallelPushoff v₁ q.1 = G₁.parallelPushoff v₂ q.2} :=
          Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨by simp, h⟩, And.right⟩
        exact ⟨(eq0.trans e).trans eq1, fun p => hed (eq0 p), fun p => hes (eq0 p)⟩
      · obtain ⟨_, rfl⟩ := hT rfl
        obtain ⟨e, hed, hes⟩ := heq_st v₁ hv₁
        let eq1 : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G₁.parallelPushoff v₁ q.1 = G₁.parallelPushoff v₁ q.2} ≃
            {q : SphereS2 × SphereS2 | (true = true → q.1 ≠ q.2) ∧
              G₁.parallelPushoff v₁ q.1 = G₁.parallelPushoff v₁ q.2} :=
          Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨fun _ => h.1, h.2⟩, fun h => ⟨h.1 rfl, h.2⟩⟩
        exact ⟨(eq0.trans e).trans eq1, fun p => hed (eq0 p), fun p => hes (eq0 p)⟩
    · obtain ⟨_, ε_s, hεs_pos, _, hst⟩ :=
        swarmW10_twoSphere_constPushoff_stability_ne P.orient G₁ G₂
          (fun y₁ y₂ hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₂ y₁ y₂
            (fun he => hll (Prod.mk.inj he).1) hEq) hδpt_pos
      refine ⟨ε_s, hεs_pos, fun v₁ v₂ sameTag hT _ hv₁ hv₂ => ?_⟩
      cases sameTag
      · obtain ⟨e, hed, hes⟩ := hst v₁ v₂ hv₁ hv₂
        let eq0 : S₀ ≃ {p : SphereS2 × SphereS2 | G₁.core p.1 = G₂.core p.2} :=
          Equiv.subtypeEquivRight fun _ => ⟨And.right, fun h => ⟨fun he => hll (Prod.mk.inj he).1, h⟩⟩
        let eq1 : {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2} ≃
            {q : SphereS2 × SphereS2 | (false = true → q.1 ≠ q.2) ∧
              G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2} :=
          Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨by simp, h⟩, And.right⟩
        exact ⟨(eq0.trans e).trans eq1, fun p => hed (eq0 p), fun p => hes (eq0 p)⟩
      · exact (hll (hT rfl).1).elim
  obtain ⟨ε_s, hεs_pos, hstab⟩ := hstab_ex
  refine ⟨δ_pt, min ε_s δv_m, hδpt_pos, lt_min hεs_pos hδvm_pos,
    fun v₁ v₂ u₁ u₂ sameTag hT hF hv₁ hv₂ hu₁ hu₂ => ?_⟩
  obtain ⟨e, hed, hes⟩ := hstab v₁ v₂ sameTag hT hF
    (hv₁.trans_le (min_le_left _ _)) (hv₂.trans_le (min_le_left _ _))
  refine ⟨fun q => e (inv₀ (e.symm q)),
    fun q => by simp [hinv₀_inv (e.symm q)],
    fun q h => hinv₀_ne (e.symm q) (e.injective (by simpa using h)),
    fun q => ?_, fun q => ?_, fun q fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hw₁ hw₂ hz₁ hz₂ hf hg => ?_⟩
  · set p := e.symm q
    have hqp : e p = q := e.apply_symm_apply q
    have hd1 := (hed p).1.trans_le (hδpt_base.trans (min_le_left _ _))
    have hd2 := (hed p).2.trans_le (hδpt_base.trans (min_le_right _ _))
    have hu1' := hu₁.trans_le (hδpt_base.trans (min_le_left _ _))
    have hu2' := hu₂.trans_le (hδpt_base.trans (min_le_right _ _))
    rw [hqp] at hd1 hd2
    refine ⟨?_, ?_, ?_⟩
    · have htri := dist_triangle p.1.1 q.1.1 symHitPole
      have htri2 := dist_triangle q.1.1 u₁ symHitPole
      rw [dist_comm p.1.1 q.1.1] at htri; linarith [hdp₁ p]
    · have htri := dist_triangle p.1.2 q.1.2 symHitPole
      have htri2 := dist_triangle q.1.2 u₂ symHitPole
      rw [dist_comm p.1.2 q.1.2] at htri; linarith [hdp₂ p]
    · have hs := hes p; rw [hqp] at hs; rw [hs]
      exact swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₂ p.1.1 p.1.2 p.2.1 p.2.2
  · have h1 := hes (inv₀ (e.symm q))
    have h2 := hes (e.symm q); rw [e.apply_symm_apply] at h2
    rw [h1, h2]; exact hinv₀_sgn (e.symm q)
  · set p := e.symm q
    have hqp : e p = q := e.apply_symm_apply q
    exact hupg_spec p v₁ v₂ u₁ u₂ fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      (hv₁.trans_le ((min_le_right _ _).trans (hδvm_all p)))
      (hv₂.trans_le ((min_le_right _ _).trans (hδvm_all p)))
      (hu₁.trans_le (hδpt_all p)) (hu₂.trans_le (hδpt_all p))
      (by rw [hw₁, ← hqp]; exact (hed p).1.trans_le (hδpt_all p))
      (by rw [hw₂]; exact (hed (inv₀ p)).1.trans_le (hδpt_all p))
      (by rw [hz₁, ← hqp]; exact (hed p).2.trans_le (hδpt_all p))
      (by rw [hz₂]; exact (hed (inv₀ p)).2.trans_le (hδpt_all p))
      hf hg

/-- Per-triple `sym l` vs `U_{k,b}` stability + `η_fill` fill-upgrade helper. -/
lemma swarmV5FinalM3Close_su_pair_tol_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool)
    {d_p d_dg : ℝ} (hdp_pos : 0 < d_p) (hddg_pos : 0 < d_dg)
    (W_dg : Set ClosedD2)
    (hWdg_av : Disjoint (swarmV5FinalUCore fb k b '' W_dg) fb.B.S3.pkg.bodyObstacle_v4)
    (ρ_dg : swarmV5FinalM3HitsOnU_A1 m2 k b → ℝ)
    (hdp_le : ∀ p : {p : SphereS2 × ClosedD2 |
        (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}, d_p ≤ dist p.1.1 symHitPole)
    (hddg_le : ∀ (p : {p : SphereS2 × ClosedD2 |
        (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2})
        (h : swarmV5FinalM3HitsOnU_A1 m2 k b), ρ_dg h + d_dg ≤ ‖p.1.2.1 - h.1.2.1.1‖) :
    ∃ (δ_pol ε_v : ℝ), 0 < δ_pol ∧ 0 < ε_v ∧
      ∀ (v : ClosedD2) (u_g : SphereS2), ‖v.1‖ < ε_v → dist u_g symHitPole < δ_pol →
        let G := (m2.sym l).sphere
        let U := swarmV5FinalUCore fb k b
        let UMap := discCoreMap4D (swarmV5FinalUDisc fb k b)
        let S_v := {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = U q.2}
        S_v.Finite ∧
        ∃ inv : S_v → S_v,
          Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
          (∀ q : S_v,
            d_p / 2 ≤ dist q.1.1 u_g ∧
            (∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, ρ_dg h < ‖q.1.2.1 - h.1.2.1.1‖) ∧
            ‖q.1.2.1‖ < 1 / 2 ∧
            manifoldTransverseSign4D P.orient
              (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
              (sphereLocalCoord4D q.1.1) q.1.2.1 ≠ 0) ∧
          (∀ q : S_v,
            decide (0 < manifoldTransverseSign4D P.orient
              (fun ξ => G.extMap (sphereLocalParam4D (inv q).1.1 ξ, v.1)) UMap
              (sphereLocalCoord4D (inv q).1.1) (inv q).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
              (sphereLocalCoord4D q.1.1) q.1.2.1))) ∧
          (∀ (q : S_v) (flip_b : Bool) (f g : C(ClosedD2, M)) (x₁ x₂ : ClosedD2) (w₁ w₂ : Euc 2)
            (ψ : C(ClosedD2, ClosedD2))
            (hf₁ : f x₁ = g q.1.2) (hf₂ : f x₂ = g (inv q).1.2),
            swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁) = q.1.1 →
            swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂) = (inv q).1.1 →
            ψ q.1.2 = q.1.2 → ψ (inv q).1.2 = (inv q).1.2 →
            (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ W_dg) →
            (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
              G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
                (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
            (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg q.1.2 (inv q).1.2 t.1 t.2.1 t.2.2) =
              U (ψ (closedD2SegPath q.1.2 (inv q).1.2 t))) →
            ∃ D₁ : C(ClosedD2, M),
              (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
                whitneySegLoop f g x₁ x₂ q.1.2 (inv q).1.2 hf₁ hf₂ z) ∧
              Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
              HasControlDiameter r η_fill (Set.range D₁)) := by
  classical
  let Gobs := swarmV5FinalM3SymObs_A1 m2 l
  let Udisc := swarmV5FinalUDisc fb k b
  let G := (m2.sym l).sphere
  let U := swarmV5FinalUCore fb k b
  have hint : ∀ (x : ClosedD2) (u : SphereS2), Udisc.core x = Gobs.core u → ‖(x : Euc 2)‖ < 1 :=
    fun x u h => by
      have h' : G.core u = U x := h.symm.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) x)
      linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 h').2]
  have htr : ∀ (x : ClosedD2) (u : SphereS2), Udisc.core x = Gobs.core u →
      manifoldTransverseSign4D P.orient (discCoreMap4D Udisc) (sphereLocalCoreMap4D Gobs u)
        x.1 (sphereLocalCoord4D u) ≠ 0 :=
    fun x u h => swarmV5FinalM3Close_U_sym_local_sign_ne m2 l k b x u
      ((ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) x).symm.trans h)
  let S₀ := {p : SphereS2 × ClosedD2 | G.core p.1 = U p.2}
  let swap0 : S₀ ≃ {p : ClosedD2 × SphereS2 | Udisc.core p.1 = Gobs.core p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) p.1.2).trans p.2.symm⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) p.1.1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hS₀_fin_sw := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient Udisc Gobs hint htr zero_lt_one).1
  let _ : Fintype {p : ClosedD2 × SphereS2 | Udisc.core p.1 = Gobs.core p.2} := hS₀_fin_sw.fintype
  let _ : Fintype S₀ := Fintype.ofEquiv _ swap0.symm
  obtain ⟨inv₀, hinv₀_inv, hinv₀_ne, hinv₀_sgn, hinv₀_fill⟩ := m2.sym_pair_fill_U l k b
  have hObs_cl := swarmV5FinalM3Close_isClosed_bodyObstacle_v4 fb
  have hupg : ∀ p : S₀, ∃ δp δv : ℝ, 0 < δp ∧ 0 < δv ∧
      ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
        (ψ : C(ClosedD2, ClosedD2)) (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
        ‖v.1‖ < δv → dist u_g symHitPole < δp →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p.1.1 < δp →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) (inv₀ p).1.1 < δp →
        dist y₁' p.1.2 < δp → dist y₂' (inv₀ p).1.2 < δp →
        ψ y₁' = y₁' → ψ y₂' = y₂' →
        (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ W_dg) →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
          U (ψ (closedD2SegPath y₁' y₂' t))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D₁) := fun p => by
    obtain ⟨γS, D₀, hγ0, hγ1, hγne, hD₀b, hD₀av, hD₀sm⟩ := hinv₀_fill p
    obtain ⟨δp, δv, hδp, hδv, hsp⟩ :=
      swarmV5FinalM3_upgrade_sym_disc_fill η_fill P.continuous_r hObs_cl Gobs Udisc
        (m2.sym_small_fineFill l) (swarmV5FinalM3Close_U_small_fineFill fb k b)
        (m2.sym_avoid_bodyObs l) W_dg
        (by rw [swarmV5FinalUDisc_core]; exact hWdg_av)
        p.1.1 (inv₀ p).1.1 p.1.2 (inv₀ p).1.2
        (p.2.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) p.1.2).symm)
        ((inv₀ p).2.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) (inv₀ p).1.2).symm)
        γS hγ0 hγ1 hγne D₀
        (fun z => by rw [hD₀b z, swarmV5FinalUDisc_core]; split_ifs <;> rfl) hD₀av hD₀sm
    exact ⟨δp, δv, hδp, hδv, fun v u_g fl f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂ hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψc hf hg =>
      hsp v u_g fl f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂ hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψc hf
        (fun t => (hg t).trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) _).symm)⟩
  choose δp_f δv_f hδpf_pos hδvf_pos hupg_spec using hupg
  obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_all⟩ := swarmV5Seal_finset_fold_min_pos
    (min (d_p / 4) d_dg) δp_f (lt_min (by positivity) hddg_pos) hδpf_pos
  obtain ⟨δv_m, hδvm_pos, _, hδvm_all⟩ := swarmV5Seal_finset_fold_min_pos 1 δv_f zero_lt_one hδvf_pos
  obtain ⟨_, ε_s, hεs_pos, _, hstab⟩ :=
    swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient Udisc Gobs hint htr hδpt_pos
  refine ⟨δ_pt, min ε_s δv_m, hδpt_pos, lt_min hεs_pos hδvm_pos, fun v u_g hv hu => ?_⟩
  obtain ⟨e_sw, hed, hes⟩ := hstab v (hv.trans_le (min_le_left _ _))
  let swapV : {q : ClosedD2 × SphereS2 | Udisc.core q.1 = Gobs.parallelPushoff v q.2} ≃
      {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = U q.2} :=
    { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) q.1.1)⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) q.1.2).trans q.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : S₀ ≃ {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = U q.2} :=
    (swap0.trans e_sw).trans swapV
  have hsgn_eq : ∀ p : S₀,
      manifoldTransverseSign4D P.orient
        (fun ξ => G.extMap (sphereLocalParam4D (e p).1.1 ξ, v.1)) (discCoreMap4D Udisc)
        (sphereLocalCoord4D (e p).1.1) (e p).1.2.1 =
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D G p.1.1)
        (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
        (sphereLocalCoord4D p.1.1) p.1.2.1 := fun p => by
    have hEq_v : discCoreMap4D Udisc (e p).1.2.1 =
        G.extMap (sphereLocalParam4D (e p).1.1 (sphereLocalCoord4D (e p).1.1), v.1) := by
      rw [discCoreMap4D_eq_core, swarmV5FinalUDisc_core, sphereLocalParam4D_sphereLocalCoord4D,
        G.extMap_eq]; exact (e p).2.symm
    have hEq_0 : discCoreMap4D Udisc p.1.2.1 =
        sphereLocalCoreMap4D G p.1.1 (sphereLocalCoord4D p.1.1) := by
      unfold sphereLocalCoreMap4D
      rw [discCoreMap4D_eq_core, swarmV5FinalUDisc_core, sphereLocalParam4D_sphereLocalCoord4D,
        G.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩]; exact p.2.symm
    rw [← swarmV5FinalUDisc_discCoreMap fb k b]
    rw [manifoldTransverseSign4D_swap P.orient hEq_v,
        manifoldTransverseSign4D_swap P.orient (show discCoreMap4D (swarmV5FinalUDisc fb k b) p.1.2.1 = _ from hEq_0)]
    exact hes (swap0 p)
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv S₀ e),
    fun q => e (inv₀ (e.symm q)),
    fun q => by simp [hinv₀_inv (e.symm q)],
    fun q h => hinv₀_ne (e.symm q) (e.injective (by simpa using h)),
    fun q => ?_, fun q => ?_, fun q flip_b f g x₁ x₂ w₁ w₂ ψ hf₁ hf₂ hw₁ hw₂ hψ1 hψ2 hψc hf hg => ?_⟩
  · set p := e.symm q
    have hqp : e p = q := e.apply_symm_apply q
    have hdu : dist q.1.1 p.1.1 < δ_pt := by rw [← hqp]; exact (hed (swap0 p)).2
    have hdx : dist q.1.2 p.1.2 < δ_pt := by rw [← hqp]; exact (hed (swap0 p)).1
    refine ⟨?_, fun h => ?_, ?_, ?_⟩
    · have h1 := hdu.trans_le (hδpt_base.trans (min_le_left _ _))
      have h2 := hu.trans_le (hδpt_base.trans (min_le_left _ _))
      have htri := dist_triangle p.1.1 q.1.1 symHitPole
      have htri2 := dist_triangle q.1.1 u_g symHitPole
      rw [dist_comm p.1.1 q.1.1] at htri; linarith [hdp_le p]
    · have h1 : ‖q.1.2.1 - p.1.2.1‖ < d_dg := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hdx.trans_le (hδpt_base.trans (min_le_right _ _))
      have htri : ‖p.1.2.1 - h.1.2.1.1‖ ≤ ‖p.1.2.1 - q.1.2.1‖ + ‖q.1.2.1 - h.1.2.1.1‖ := by
        simpa using norm_add_le (p.1.2.1 - q.1.2.1) (q.1.2.1 - h.1.2.1.1)
      rw [norm_sub_rev p.1.2.1 q.1.2.1] at htri; linarith [hddg_le p h]
    · by_contra hge; push Not at hge
      let p0 : StandardHandle := (q.1.2, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hout : U q.1.2 = fb.B.S3.pkg.rawMeridianFraming k b p0 := by
        cases b; exact fb.U.meridianA_tubed_outer_eq k p0 hge; exact fb.U.meridianB_tubed_outer_eq k p0 hge
      exact Set.disjoint_left.mp (m2.sym_avoid_outer_meridian l k b) ⟨(q.1.1, v), rfl⟩
        ⟨p0, hge, (q.2.trans hout).symm⟩
    · have hs := hsgn_eq p; rw [hqp] at hs; rw [hs, ← swarmV5FinalUDisc_discCoreMap fb k b]
      have hEq_0 : discCoreMap4D (swarmV5FinalUDisc fb k b) p.1.2.1 =
          sphereLocalCoreMap4D G p.1.1 (sphereLocalCoord4D p.1.1) := by
        unfold sphereLocalCoreMap4D
        rw [discCoreMap4D_eq_core, swarmV5FinalUDisc_core, sphereLocalParam4D_sphereLocalCoord4D,
          G.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩]; exact p.2.symm
      rw [manifoldTransverseSign4D_swap P.orient hEq_0]
      exact swarmV5FinalM3Close_U_sym_local_sign_ne m2 l k b p.1.2 p.1.1 p.2.symm
  · have h1 := hsgn_eq (inv₀ (e.symm q))
    have h2 := hsgn_eq (e.symm q); rw [e.apply_symm_apply] at h2
    rw [h1, h2]; exact hinv₀_sgn (e.symm q)
  · set p := e.symm q
    have hqp : e p = q := e.apply_symm_apply q
    have hdu1 : dist q.1.1 p.1.1 < δ_pt := by rw [← hqp]; exact (hed (swap0 p)).2
    have hdu2 : dist (e (inv₀ p)).1.1 (inv₀ p).1.1 < δ_pt := (hed (swap0 (inv₀ p))).2
    have hdx1 : dist q.1.2 p.1.2 < δ_pt := by rw [← hqp]; exact (hed (swap0 p)).1
    have hdx2 : dist (e (inv₀ p)).1.2 (inv₀ p).1.2 < δ_pt := (hed (swap0 (inv₀ p))).1
    exact hupg_spec p v u_g flip_b f g x₁ x₂ q.1.2 (e (inv₀ p)).1.2 w₁ w₂ ψ hf₁ hf₂
      (hv.trans_le ((min_le_right _ _).trans (hδvm_all p))) (hu.trans_le (hδpt_all p))
      (hw₁ ▸ hdu1.trans_le (hδpt_all p)) (hw₂ ▸ hdu2.trans_le (hδpt_all p))
      (hdx1.trans_le (hδpt_all p)) (hdx2.trans_le (hδpt_all p))
      hψ1 hψ2 hψc hf hg

end GlobalSetupA1

end Poincare4DModern.Core
