import JointCornerTarget
import CornerCollarTarget

/-!
# CL-ACTUAL-OVERLAP-CORNER-COMPRESSION: proofs

1. **The positive scaling family** (`exists_scaling_family`), on ANY finite-dimensional normed space, with its own
   norm (on `E2 × E2` this is the product sup norm; no inner product is used):
   - `b` is a finite-dimensional C∞ bump, `b = 1` on `B̄(r/2)` and `b = 0` off `B(r)`;
   - `b • id` is C∞ with compact support, hence `C`-Lipschitz;
   - `a = 1/(2(1 + C))`, so `-a • (b • id)` is `1/2`-Lipschitz, and the N4d.3 time family
     `exists_correction_family` (DG small-Lipschitz displacement) gives jointly C∞ diffeomorphisms with jointly C∞
     inverses;
   - the result is `D t w = (1 − a σ(t) b(w)) • w`, a POSITIVE scalar `≤ 1` at every point. No derivative-zero
     cutoff of `-a • id` is used.
2. **The generic corner compression** (`cornerCompressionTarget_holds`). It makes ONE call of the generic N4d.3
   producer and keeps its whole package. In the SAME belt chart `c`:
   - the belt core is `{N = 0}` (exact chart description);
   - inside `V`, the straightened attaching core is `{Y = 0}` (the N4d.3 room law);
   - the positive scalar model preserves both axes, forward and inverse, and fixes `0`.

   DG `exists_isotopy_extension_of_isCompact` conjugates the model through `c` restricted to `V`, with support
   `c⁻¹(B̄(r))`, where `r = min(r₁, a₁)/2`. On `B̄(r/2)` it is EXACTLY `w ↦ l(t) • w` with
   `l(t) = 1 − (1 − λ) σ(t)`, `λ = 1 − a`. The parameter laws then follow from:
   - the N4d.3 endpoint law at `(n, z)` and at `(n', l z)`, `n' = (H⁻¹(l N, l z)).1`;
   - the exact `H` inverse laws;
   - the linearity `B₀(l z) = l B₀ z`.
3. **The raw consumer and the SAME-`W` corollary** (`cornerCollarRawTarget_holds`). The SAME N3/N4a witnesses and
   ONE call of the generic producer. Then N4d.4c `collarIsotopyExtensionTarget_holds` through the SAME-`B₃`
   `flowCollar`. `cornerCompressionRawTarget_holds` is its literal projection.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualOverlapCornerCompression
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
open ActualSupportedMeridianStraightening ActualMarkedTubeGerm ActualRelativeMarkedNormalCorrection
open ActualRegularCollarIsotopyExtension Poincare4D.ActualJointCollarNextSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-! ## The positive scaling family -/

section Analytic
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The positive scaling family** `D t w = (1 − a σ(t) b(w)) • w`. -/
theorem exists_scaling_family {r : ℝ} (hr : 0 < r) :
    ∃ (a : ℝ) (μ : ℝ → G → ℝ) (D : ℝ → Diffeomorph 𝓘(ℝ, G) 𝓘(ℝ, G) G G ∞),
      0 < a ∧ a < 1 ∧
      ContDiff ℝ ∞ (fun q : ℝ × G ↦ D q.1 q.2) ∧ ContDiff ℝ ∞ (fun q : ℝ × G ↦ (D q.1).symm q.2) ∧
      (∀ t w, D t w = μ t w • w) ∧ (∀ t w, 0 < μ t w ∧ μ t w ≤ 1) ∧
      (∀ t w, ‖w‖ ≤ r / 2 → μ t w = 1 - a * Real.smoothTransition t) ∧ (∀ w, μ 0 w = 1) ∧
      (∀ t w, w ∉ closedBall (0 : G) r → D t w = w) := by
  let b : ContDiffBump (0 : G) := ⟨r / 2, r, by positivity, by linarith⟩
  have hbs : ContDiff ℝ ∞ (fun w : G => b w • w) := b.contDiff.smul contDiff_id
  have hbc : HasCompactSupport (fun w : G => b w • w) := b.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hbc hbs (by simp)
  have hC0 : (0 : ℝ) ≤ C := C.2
  set a : ℝ := 1 / (2 * (1 + C)) with ha
  have ha0 : 0 < a := by positivity
  have haC : a * C ≤ 1 / 2 := by
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let g : G → G := fun w => (-a) • (b w • w)
  have hgs : ContDiff ℝ ∞ g := hbs.const_smul (-a)
  have hgl : LipschitzWith (1/2 : ℝ≥0) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    show dist ((-a) • (b x • x)) ((-a) • (b y • y)) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
    calc a * dist (b x • x) (b y • y) ≤ a * (C * dist x y) :=
          mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) ha0.le
      _ = (a * C) * dist x y := by ring
      _ ≤ (1/2) * dist x y := mul_le_mul_of_nonneg_right haC dist_nonneg
      _ = ((1/2 : ℝ≥0) : ℝ) * dist x y := by norm_num
  obtain ⟨D, hDs, hDis, hDf⟩ := exists_correction_family hgs hgl
  refine ⟨a, fun t w => 1 - a * Real.smoothTransition t * b w, D, ha0, by linarith, hDs, hDis, ?_, ?_, ?_, ?_, ?_⟩
  · intro t w
    rw [hDf]
    show w + Real.smoothTransition t • ((-a) • (b w • w)) = (1 - a * Real.smoothTransition t * b w) • w
    rw [smul_smul, smul_smul, sub_smul, one_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  · intro t w
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    have h3 := b.nonneg (x := w)
    have h4 := b.le_one (x := w)
    have h5 : Real.smoothTransition t * b w ≤ 1 := (mul_le_of_le_one_left h3 h2).trans h4
    have h6 : 0 ≤ Real.smoothTransition t * b w := mul_nonneg h1 h3
    constructor
    · nlinarith
    · nlinarith
  · intro t w hw
    have hb : b w = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw)
    show 1 - a * Real.smoothTransition t * b w = _
    rw [hb, mul_one]
  · intro w
    show 1 - a * Real.smoothTransition 0 * b w = 1
    rw [Real.smoothTransition.zero, mul_zero, zero_mul, sub_zero]
  · intro t w hw
    have hb : b w = 0 := by
      apply b.zero_of_le_dist
      rw [dist_zero_right]
      exact (not_le.mp (fun h => hw (mem_closedBall_zero_iff.mpr h))).le
    rw [hDf]
    show w + Real.smoothTransition t • ((-a) • (b w • w)) = w
    rw [hb, zero_smul, smul_zero, smul_zero, add_zero]
end Analytic

section PD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `Φ (Φ⁻¹ x) = x` on the target, stated in the `PartialDiffeomorph` coercion form used by `rw`. -/
theorem pd_apply_symm_apply (Φ : PartialDiffeomorph I J M N ∞) {x : N} (hx : x ∈ Φ.target) :
    Φ (Φ.symm x) = x :=
  Φ.right_inv hx
end PD

/-! ## The generic corner compression -/

open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

theorem cornerCompressionTarget_holds : cornerCompressionTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  -- ONE call of the generic N4d.3 producer: the SAME N4d.1/N4d.3 package
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    normalCorrectionTarget_holds O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_⟩
  intro W₀ hW₀ hxW₀
  obtain ⟨J, P, V, r₁, ρ, η, H, hVW, hcl, hN5⟩ := hcorr W₀ hW₀ hxW₀
  refine ⟨J, P, V, r₁, ρ, η, H, hVW, hcl, ?_, hN5⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hy₀ξ, hξ0, -, -, -, -, hball, -⟩ := id hlaws
  obtain ⟨ha₁0, ha₁a, ha₁κ, hδ0, hδκ, hδr, hε0, hprod, hεsub, hcsrc, hcapp, hctgt, hcsymm, hΓsrc, hΓapp, hΓtgt,
    hΓsymm, hΓsymm2, hinv1, hinv2, hΓs, hΓis, htrack, hcore, hframe, hBs, hAs, hseven⟩ := id hgerm
  obtain ⟨-, -, -, -, -, hVo, hx₀V, hVc, -, -, -, -, -, -, -, hVα, -, -, -, -, -, hr₁, hJK, hρ0, -, -,
    hη0, -, -, hend, hHlaw, -, hηH, hηbd, -, hHinv2⟩ := id hcl
  have hr₂ : 0 < r₂ := lt_of_le_of_lt (norm_nonneg _) h0
  -- the actual meeting is `c⁻¹ 0`
  have hξs0 : ξ.symm 0 = y₀ := by rw [← hξ0]; exact ξ.left_inv hy₀ξ
  have hcsymm0 : c.symm (0, 0) = (Ts (⟨0, h03⟩, m₀)).val := by
    rw [hcsymm 0 0 h0, hξs0]; exact h₀
  -- radii: the model support `B̄(rO)` lies in the room chart and inside the horizontal disk
  set rad := min r₁ a₁ with hrad
  have hrad0 : 0 < rad := lt_min hr₁ ha₁0
  have hradr : rad ≤ r₁ := min_le_left _ _
  have hrada : rad ≤ a₁ := min_le_right _ _
  set rO := rad / 2 with hrO
  have hrO0 : 0 < rO := by positivity
  have hrOr : rO < r₁ := by linarith
  have hrOa : rO < a₁ := by linarith
  obtain ⟨aa, μ, D₀, haa0, haa1, hD₀s, hD₀is, hD₀f, hμ, hμin, hμ0, hD₀fix⟩ :=
    exists_scaling_family (G := E2 × E2) hrO0
  have hroom : ∀ w : E2 × E2, ‖w‖ ≤ rO → w ∈ c.target ∧ c.symm w ∈ V := by
    intro w hw
    have hwb : w ∈ ball (0 : E2 × E2) r₁ := by rw [mem_ball, dist_zero_right]; linarith
    obtain ⟨-, h1, h2, -⟩ := hJK w hwb
    exact ⟨h1, h2⟩
  have hμw : ∀ t (w : E2 × E2), ‖μ t w • w‖ ≤ ‖w‖ := by
    intro t w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hμ t w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hμ t w).2
  -- the chart restricted to the room, and the native extension of the model
  let c' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict c V hVo
  have hc'src : ∀ x, x ∈ c'.source ↔ x ∈ V := fun x => ⟨fun h => h.2, fun h => ⟨hVc h, h⟩⟩
  have hc'tgt : ∀ w, w ∈ c'.target ↔ w ∈ c.target ∧ c.symm w ∈ V := fun w => Iff.rfl
  have hKt : closedBall (0 : E2 × E2) rO ⊆ c'.target := fun w hw =>
    (hc'tgt w).mpr (hroom w (mem_closedBall_zero_iff.mp hw))
  have hid : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, ℝ × (E2 × E2)) ∞ (fun p : ℝ × (E2 × E2) => p) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  have hDm : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞ (fun z : ℝ × (E2 × E2) => D₀ z.1 z.2) :=
    hD₀s.contMDiff.comp hid
  have hDim : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞
      (fun z : ℝ × (E2 × E2) => (D₀ z.1).symm z.2) :=
    hD₀is.contMDiff.comp hid
  obtain ⟨D, hDs, hDis, -, hconj1, -, hrefl, hSc, hSsub, hSfix⟩ :=
    PartialDiffeomorph.exists_isotopy_extension_of_isCompact c' D₀ hDm hDim (isCompact_closedBall _ _) hKt
      hD₀fix
  set S := c'.symm '' closedBall (0 : E2 × E2) rO with hSdef
  have hSV : S ⊆ V := fun x hx => (hc'src x).mp (hSsub hx)
  have hDc : ∀ t (w : E2 × E2), ‖w‖ ≤ rO → D t (c.symm w) = c.symm (μ t w • w) := by
    intro t w hw
    have h := hconj1 t w (hKt (mem_closedBall_zero_iff.mpr hw))
    rw [hD₀f] at h
    exact h
  have hD₀0 : D₀ 0 = Diffeomorph.refl 𝓘(ℝ, E2 × E2) (E2 × E2) ∞ := by
    refine Diffeomorph.ext fun w => ?_
    rw [hD₀f, hμ0, one_smul]; rfl
  -- the contraction factor `l(t) = 1 − (1 − λ) σ(t)`, `λ = 1 − a`
  set lam := 1 - aa with hlam
  have hcontr : ∀ t, contraction lam t = 1 - aa * Real.smoothTransition t := by
    intro t; simp only [contraction, hlam]; ring
  have hl : ∀ t, 0 < contraction lam t ∧ contraction lam t ≤ 1 := by
    intro t; rw [hcontr]
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    constructor <;> nlinarith
  have hlnorm : ∀ t (v : E2), ‖contraction lam t • v‖ ≤ ‖v‖ := by
    intro t v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hl t).2
  have hlnorm2 : ∀ t (w : E2 × E2), ‖contraction lam t • w‖ ≤ ‖w‖ := by
    intro t w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hl t).2
  set eps := rO / 2 with heps
  have heps0 : 0 < eps := by positivity
  have hDeps : ∀ t (w : E2 × E2), ‖w‖ ≤ eps → D t (c.symm w) = c.symm (contraction lam t • w) := by
    intro t w hw
    rw [hDc t w (by linarith), hμin t w hw, hcontr]
  -- the meeting `x₀ = c⁻¹ 0`
  have hc00 : c.symm (0 : E2 × E2) = (Ts (⟨0, h03⟩, m₀)).val := hcsymm0
  -- the two COMPLETE cores in the chart
  have hβc : ∀ Y : E2, c.symm (0, Y) ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) := fun Y =>
    ⟨ξ.symm Y, by rw [hcsymm 0 Y h0]; rfl⟩
  have hcβ : ∀ x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩), x ∈ c.source → (c x).1 = 0 := by
    rintro x ⟨y, rfl⟩ hx
    obtain ⟨hxO, hyξ⟩ := (hcsrc _).mp hx
    rw [hcapp _ hxO hyξ]
    have hT : T₂.symm ⟨normalSlice O₂ T₂ ⟨0, h0⟩ y, hxO⟩ = (⟨0, h0⟩, y) := by
      have he : (⟨normalSlice O₂ T₂ ⟨0, h0⟩ y, hxO⟩ : O₂) = T₂ (⟨0, h0⟩, y) := rfl
      rw [he, Diffeomorph.symm_apply_apply]
    rw [hT]
  have hαc : ∀ n' : E2, ‖n'‖ < a₁ →
      c.symm (n', 0) ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) := by
    intro n' hn'
    have hp : (n', (0:E2)) ∈ Γ.source :=
      hprod ⟨mem_closedBall_zero_iff.mpr hn'.le, mem_closedBall_self hδ0.le⟩
    obtain ⟨_, _, hcs⟩ := (hΓsrc _).mp hp
    refine ⟨(R.symm n').val, ?_⟩
    show Ψ 1 (Ts (⟨0, h03⟩, (R.symm n').val)).val = c.symm (n', 0)
    calc Ψ 1 (Ts (⟨0, h03⟩, (R.symm n').val)).val
        = c.symm (c (Ψ 1 (Ts (⟨0, h03⟩, (R.symm n').val)).val)) := (pd_symm_apply_apply c hcs).symm
      _ = c.symm (Γ (n', 0)) := by rw [(hΓapp (n', 0) hp h03).1]
      _ = c.symm (n', 0) := by rw [hcore n' hn'.le]
  have hcα : ∀ x ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val), x ∈ V → (c x).2 = 0 := by
    rintro x ⟨m, rfl⟩ hx
    obtain ⟨n, -, -, -, hcn⟩ := hVα m hx
    rw [hcn]
  -- inside the support, every point is `c⁻¹ w` and moves to `c⁻¹(μ w • w)`
  have hinS : ∀ t x, (D t).symm x ∈ S → ∃ v : E2 × E2, ‖v‖ ≤ rO ∧ (D t).symm x = c.symm v ∧
      x = c.symm (μ t v • v) ∧ μ t v • v ∈ c.target ∧ c.symm (μ t v • v) ∈ V := by
    intro t x hxS
    obtain ⟨v, hv, hve⟩ := hxS
    have hv' := mem_closedBall_zero_iff.mp hv
    have hxe : x = c.symm (μ t v • v) := by
      have h := hDc t v hv'
      rw [show c.symm v = (D t).symm x from hve, Diffeomorph.apply_symm_apply] at h
      exact h
    exact ⟨v, hv', hve.symm, hxe, hroom _ ((hμw t v).trans hv')⟩
  have hout : ∀ t x, (D t).symm x ∉ S → (D t).symm x = x := by
    intro t x hxS
    have h := (hSfix t ((D t).symm x) hxS).1
    rw [Diffeomorph.apply_symm_apply] at h
    exact h.symm
  have hfwd : ∀ (Z : Set X), (∀ t x, (D t).symm x ∈ Z → x ∈ Z) → ∀ t x, x ∈ Z → D t x ∈ Z := by
    intro Z h t x hx
    apply h t
    rw [Diffeomorph.symm_apply_apply]; exact hx
  -- the belt core, both directions
  have hβ1 : ∀ t x, (D t).symm x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) → x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) := by
    intro t x hx
    by_cases hxS : (D t).symm x ∈ S
    · obtain ⟨v, hv, hve, hxe, hmt, -⟩ := hinS t x hxS
      have hvt := (hroom v hv).1
      have h1 : (c ((D t).symm x)).1 = 0 := hcβ _ hx (by rw [hve]; exact c.map_target hvt)
      rw [hve, pd_apply_symm_apply c hvt] at h1
      rw [hxe]
      have : μ t v • v = (0, μ t v • v.2) := Prod.ext (by rw [Prod.smul_fst, h1, smul_zero]) rfl
      rw [this]; exact hβc _
    · rw [← hout t x hxS]; exact hx
  have hβ2 : ∀ t x, x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) → (D t).symm x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) := by
    intro t x hx
    by_cases hxS : (D t).symm x ∈ S
    · obtain ⟨v, hv, hve, hxe, hmt, -⟩ := hinS t x hxS
      have h1 : (c x).1 = 0 := hcβ x hx (by rw [hxe]; exact c.map_target hmt)
      rw [hxe, pd_apply_symm_apply c hmt, Prod.smul_fst] at h1
      have hv1 : v.1 = 0 := (smul_eq_zero.mp h1).resolve_left (hμ t v).1.ne'
      rw [hve]
      have : v = (0, v.2) := Prod.ext hv1 rfl
      rw [this]; exact hβc _
    · rw [hout t x hxS]; exact hx
  -- the straightened attaching core, both directions
  have hα1 : ∀ t x, (D t).symm x ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) →
      x ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) := by
    intro t x hx
    by_cases hxS : (D t).symm x ∈ S
    · obtain ⟨v, hv, hve, hxe, hmt, -⟩ := hinS t x hxS
      have hvt := hroom v hv
      have h2 : (c ((D t).symm x)).2 = 0 := hcα _ hx (by rw [hve]; exact hvt.2)
      rw [hve, pd_apply_symm_apply c hvt.1] at h2
      rw [hxe]
      have : μ t v • v = (μ t v • v.1, 0) := Prod.ext rfl (by rw [Prod.smul_snd, h2, smul_zero])
      rw [this]
      apply hαc
      calc ‖μ t v • v.1‖ ≤ ‖v.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hμ t v).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hμ t v).2
        _ ≤ ‖v‖ := norm_fst_le v
        _ < a₁ := lt_of_le_of_lt hv hrOa
    · rw [← hout t x hxS]; exact hx
  have hα2 : ∀ t x, x ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) →
      (D t).symm x ∈ range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) := by
    intro t x hx
    by_cases hxS : (D t).symm x ∈ S
    · obtain ⟨v, hv, hve, hxe, hmt, hmV⟩ := hinS t x hxS
      have h2 : (c x).2 = 0 := hcα x hx (by rw [hxe]; exact hmV)
      rw [hxe, pd_apply_symm_apply c hmt, Prod.smul_snd] at h2
      have hv2 : v.2 = 0 := (smul_eq_zero.mp h2).resolve_left (hμ t v).1.ne'
      rw [hve]
      have : v = (v.1, 0) := Prod.ext rfl hv2
      rw [this]
      exact hαc _ (lt_of_le_of_lt ((norm_fst_le v).trans hv) hrOa)
    · rw [hout t x hxS]; exact hx
  have himg : ∀ (Z : Set X), (∀ t x, (D t).symm x ∈ Z → x ∈ Z) → (∀ t x, x ∈ Z → (D t).symm x ∈ Z) →
      ∀ t, D t '' Z = Z := by
    intro Z h1 h2 t
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hfwd Z h1 t x hx
    · intro x hx; exact ⟨(D t).symm x, h2 t x hx, (D t).apply_symm_apply x⟩
  -- the parameter radius `d`, by continuity of `(n, z) ↦ (Γ(n, z).1, B₀ z)` at `0`
  have hna0 : ‖(0 : E2)‖ ≤ a₁ := by rw [norm_zero]; exact ha₁0.le
  have hΓ00 : Γ (0, 0) = (0, 0) := hcore 0 hna0
  have hsrc00 : ((0 : E2), (0 : E2)) ∈ Γ.source :=
    hprod ⟨mem_closedBall_self ha₁0.le, mem_closedBall_self hδ0.le⟩
  have hΓc : ContinuousAt Γ (0, 0) :=
    (contDiffOn_pd Γ).continuousOn.continuousAt (Γ.open_source.mem_nhds hsrc00)
  have hφc : ContinuousAt (fun p : E2 × E2 => ((Γ p).1, normalBlock Γ 0 p.2)) (0, 0) :=
    (continuous_fst.continuousAt.comp hΓc).prodMk
      ((normalBlock Γ 0).continuous.continuousAt.comp continuous_snd.continuousAt)
  obtain ⟨δφ, hδφ, hφball⟩ := Metric.continuousAt_iff.mp hφc (min eps η) (lt_min heps0 hη0)
  set d := min (δφ / 2) (min (ρ / 2) (η / 2)) with hddef
  have hd0 : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdρ : d < ρ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hdη : d ≤ η := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have hφbd : ∀ n z : E2, ‖n‖ ≤ d → ‖z‖ ≤ d → ‖((Γ (n, z)).1, normalBlock Γ 0 z)‖ < min eps η := by
    intro n z hn hz
    have hdist : dist (n, z) ((0 : E2), (0 : E2)) < δφ := by
      rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]
      exact lt_of_le_of_lt (max_le hn hz) ((min_le_left _ _).trans_lt (by linarith))
    have h := hφball hdist
    rw [hΓ00, map_zero, ← Prod.zero_eq_mk, dist_zero_right] at h
    exact h
  refine ⟨lam, eps, d, D, S, by linarith, by linarith, heps0, hd0, hdρ, hSc, hSV, hrefl 0 hD₀0, hDs, hDis,
    fun t x hx => hSfix t x hx, ?_, himg _ hβ1 hβ2, himg _ hα1 hα2, ?_, ?_,
    fun Z hZ t x hx => hSfix t x (fun hxS => hZ.ne_of_mem hx hxS rfl)⟩
  · -- the actual meeting is fixed
    intro t
    rw [← hc00, hDeps t 0 (by rw [norm_zero]; exact heps0.le), smul_zero]
  · -- ONE compatible formula on both axes and their overlap
    intro t w hw
    have hw' : ‖w‖ ≤ rO := by linarith
    have hlw : ‖contraction lam t • w‖ ≤ rO := (hlnorm2 t w).trans hw'
    have h1 := hroom w hw'
    have h2 := hroom _ hlw
    have he := hDeps t w hw
    exact ⟨(hl t).1, (hl t).2, h1.1, h2.1, h1.2, h2.2, he, diffeo_symm_eq_of (D t) he⟩
  · -- the full ORIGINAL normal parameters
    intro t n z hn hz l np
    have hnρ : ‖n‖ ≤ ρ := hn.trans hdρ.le
    have hzρ : ‖z‖ ≤ ρ := hz.trans hdρ.le
    obtain ⟨hzr, hN, -, -, hnR, hξt, -, hJ1, -⟩ := hend n z hnρ hzρ
    have hφ := hφbd n z hn hz
    have hNη : ‖(Γ (n, z)).1‖ ≤ η :=
      (((norm_fst_le _).trans hφ.le).trans (min_le_right _ _))
    have hzη : ‖z‖ ≤ η := hz.trans hdη
    have hlN : ‖l • (Γ (n, z)).1‖ ≤ ‖(Γ (n, z)).1‖ := hlnorm t _
    have hlz : ‖l • z‖ ≤ ‖z‖ := hlnorm t _
    have hwt : (l • (Γ (n, z)).1, l • z) ∈ H.target :=
      hηH ⟨mem_closedBall_zero_iff.mpr (hlN.trans hNη), mem_closedBall_zero_iff.mpr (hlz.trans hzη)⟩
    obtain ⟨hps, -, hp2, hp1⟩ := hHinv2 _ hwt
    obtain ⟨hnpρ, -⟩ := hηbd _ _ (hlN.trans hNη) (hlz.trans hzη)
    obtain ⟨-, hnpR, -⟩ := hHlaw _ hps
    obtain ⟨hlzr, hN', -, -, -, hξt', -, hJ1n, -⟩ := hend np (l • z) hnpρ (hlz.trans hzρ)
    have hlNr : ‖l • (Γ (n, z)).1‖ < r₂ := lt_of_le_of_lt hlN hN
    have hpe : (np, l • z) = H.symm (l • (Γ (n, z)).1, l • z) := Prod.ext rfl hp2.symm
    have hΓ' : (Γ (np, l • z)).1 = l • (Γ (n, z)).1 := by rw [hpe]; exact hp1
    -- the point, its chart value, and its contraction
    have hx : J 1 (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val) = c.symm ((Γ (n, z)).1, normalBlock Γ 0 z) := by
      rw [hJ1, hcsymm _ _ hN]
    have hweps : ‖((Γ (n, z)).1, normalBlock Γ 0 z)‖ ≤ eps := hφ.le.trans (min_le_left _ _)
    have hDx : D t (J 1 (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val)) =
        (T₂ (⟨l • (Γ (n, z)).1, hlNr⟩, ξ.symm (normalBlock Γ 0 (l • z)))).val := by
      rw [hx, hDeps t _ hweps, Prod.smul_mk, ← map_smul, hcsymm _ _ hlNr]
    have hT : (T₂ (⟨(Γ (np, l • z)).1, hN'⟩, ξ.symm (normalBlock Γ 0 (l • z)))).val =
        (T₂ (⟨l • (Γ (n, z)).1, hlNr⟩, ξ.symm (normalBlock Γ 0 (l • z)))).val :=
      congrArg Subtype.val (congrArg T₂ (Prod.ext (Subtype.ext hΓ') rfl))
    have hDx2 : D t (J 1 (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val)) =
        J 1 (Ψ 1 (Ts (⟨l • z, hlzr⟩, (R.symm np).val)).val) := by
      rw [hDx, hJ1n, hT]
    exact ⟨hzr, hlzr, hN, hlNr, hnR, hnpR, hnpρ, hlz.trans hzρ, hwt, hps, hp2, hweps, hξt, hξt', hDx,
      diffeo_symm_eq_of (D t) hDx, hDx2, diffeo_symm_eq_of (D t) hDx2⟩

/-! ## The raw consumer and the SAME-`W` corollary on the SAME original N3/N4a witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **The SAME-`W` corollary, PROVED** (and through it the frozen raw target). -/
set_option maxHeartbeats 6000000 in
theorem cornerCollarRawTarget_holds :
    cornerCollarRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, Θ₂, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, hmark1, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  -- the SAME generic N4a producer: the SAME `Ts`
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); rw [norm_zero]; positivity
  have h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) := by
    rw [norm_zero]; exact beltNormalRadius_pos _
  have hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) :=
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  -- the FULL N3 incoming marking, every closed original parameter
  have hlower : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
      C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet := by
    intro m z hz
    obtain ⟨-, hgv, -⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    show g (C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩) ≤ c₃ - C₃.scales.cut.δ
    rw [hgv, hδ₃]
    exact le_rfl
  have hread : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val := by
    intro m z hz hzr h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  -- the N1 outgoing marking of the SAME belt tube
  have hbeltΘ : ∀ (n : E2) (y : CellBoundary 3)
      (hκ₂ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
      (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ₂⟩, y)).val⟩)).val =
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨n, hn⟩, y)).val.val := by
    intro n y hκ₂ hn
    have h := (hmark1 (Θ₂.symm (⟨n, hκ₂⟩, y)) (⟨n, hn⟩, y) (by rw [Homeomorph.apply_symm_apply])
      (by rw [Homeomorph.apply_symm_apply])).1
    rw [h]
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).symm
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  -- the collar through the middle level, from the SAME flow of `B₃` (N4d.4c)
  have hα : lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ := hlo₃
  have hαs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
    linarith
  -- the collar through the middle level, from the SAME flow of `B₃`
  let Fc := flowCollar B₃ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) hα.le hshi₃.le
  have hFcg : ∀ p : collarInterval (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) ×
      FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), g (Fc p).val = p.1.val := fun p =>
    flowCollar_height B₃ hs hα.le hshi₃.le _ p.1.property p.2
  have hFc0 : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      (Fc (⟨c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2, hαs, hsl'⟩, x)).val = x.val := by
    intro x
    show B₃.dynamics.flow x.val (_ - _) = x.val
    rw [sub_self, B₃.dynamics.zero]
  have hsupp_ends : ∀ (Kx : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
      (∀ x ∈ Kx, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) →
      ∀ (sm sp : ℝ), ∀ y ∈ collarSupport (collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
        (c₃ - C₃.scales.cut.δ)) Fc sm sp Kx, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P)) := by
    rintro Kx hKx sm sp y ⟨p, -, hp2, rfl⟩
    have he := hKx p.2 hp2
    have hflowends := B₃.dynamics.ends p.2.val (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - p.1.val)
    exact ⟨fun h => he.1 (hflowends.1.mp h), fun h => he.2 (hflowends.2.mp h)⟩
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, hflow, hκ, hlower, hread, hbeltΘ,
    hOsends, ?_⟩
  intro y₀ m₀ h₀ ht
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  -- ONE call of the generic corner producer (ONE N4d.1/N4d.3 package inside)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    cornerCompressionTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
      Os Ts h02 h0 hσ y₀ m₀ h₀ _ _ hκ₂0 hκ₃0 ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_, ?_, ?_⟩
  · -- RETAINED: `Ψ` fixes both physical ends
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQOs, hQfix, _⟩ := hlaws
    intro t x hx
    apply hQfix
    intro hxQ
    have he := hOsends x (hQOs hxQ)
    rcases hx with h | h
    · exact he.1 h
    · exact he.2 h
  · -- RETAINED: BOTH original markings through `Γ`
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, haκ, _⟩ := hlaws
    obtain ⟨_, _, _, _, hδκ, hδr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htrack, _, _, _, _, hseven⟩ := hgerm
    intro n z hn hz
    have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
      mem_closedBall_zero_iff.mpr (hz.trans hδκ.le)
    have hlow := hlower ((R.symm n).val) z hz3
    obtain ⟨hzr, hN, e1, e2⟩ := hseven n z hn hz
    obtain ⟨hzr', hA, -, -, hNa, -, -, -, hΓnz⟩ := htrack n z 1 hn hz ⟨zero_le_one, le_rfl⟩
    have hκN : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) := by
      rw [hΓnz, mem_closedBall_zero_iff]
      exact hNa.trans haκ.le
    refine ⟨hz3, hzr, hlow, hκN, hN, hread _ z hz3 hzr hlow, e1, e2, ?_⟩
    rw [e1]
    exact (hbeltΘ _ _ hκN hN).symm
  · -- N4d.3 and the corner compression for EVERY prescribed open room
    intro W₀ hW₀ hxW₀
    obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hcc, hN5⟩ := hcorr W₀ hW₀ hxW₀
    obtain ⟨lam, eps, d, D, S, hccl⟩ := hcc
    obtain ⟨_, _, _, _, _, _, _, _, hVOs, _, hPV, _, _, _, hPfix, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hend, _⟩ := id hcl
    obtain ⟨_, _, _, _, hdρ, hSc, hSV, hD0, hDs, hDis, hSfix, _, _, _, _, hpar, _⟩ := id hccl
    -- the frozen corner facts, read once at every small ORIGINAL `(n, z)`
    have hread2 : ∀ (t : ℝ) (n z : E2), ‖n‖ ≤ d → ‖z‖ ≤ d →
        ∃ (hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
          (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
          (hN : ‖(Γ (n, z)).1‖ < handleRadius (indexTwoChart F p₂ hk2))
          (hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
          J 1 (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val) =
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
              (⟨(Γ (n, z)).1, hN⟩, ξ.symm (normalBlock Γ 0 z))).val := by
      intro t n z hn hz
      obtain ⟨hzr, hN, hzκ, hκN, -, -, -, hJ1, -⟩ := hend n z (hn.trans hdρ.le) (hz.trans hdρ.le)
      exact ⟨mem_closedBall_zero_iff.mpr hzκ.le, hzr, hN, mem_closedBall_zero_iff.mpr hκN.le, hJ1⟩
    refine ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, ⟨lam, eps, d, D, S, hccl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · -- the frozen raw corner marks: ORIGINAL incoming point to the CONTRACTED ORIGINAL outgoing cell point
      intro t n z hn hz
      obtain ⟨hzr, hlzr, hN, hlN, -, -, -, -, -, -, -, -, -, -, hDx, hDxi, -, -⟩ := hpar t n z hn hz
      obtain ⟨hz3, hzr', -, hκ, -⟩ := hread2 t n z hn hz
      have hlow := hlower ((R.symm n).val) z hz3
      have hrd := hread _ z hz3 hzr hlow
      have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm n).val)).val.property
      have hlκ : contraction lam t • (Γ (n, z)).1 ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)) := by
        rw [mem_closedBall_zero_iff, norm_smul]
        have hl0 : 0 ≤ contraction lam t ∧ contraction lam t ≤ 1 := by
          have h1 := Real.smoothTransition.nonneg t
          have h2 := Real.smoothTransition.le_one t
          simp only [contraction]
          constructor <;> nlinarith [(id hccl).1, (id hccl).2.1]
        rw [Real.norm_eq_abs, abs_of_nonneg hl0.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hl0.2).trans (mem_closedBall_zero_iff.mp hκ)
      have hbΘ := hbeltΘ _ (ξ.symm (normalBlock Γ 0 (contraction lam t • z))) hlκ hlN
      have hbelt : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
          (Θ₂.symm (⟨contraction lam t • (Γ (n, z)).1, hlκ⟩,
            ξ.symm (normalBlock Γ 0 (contraction lam t • z)))).val⟩)).val =
          c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hbΘ]; exact (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨contraction lam t • (Γ (n, z)).1, hlN⟩, ξ.symm (normalBlock Γ 0 (contraction lam t • z)))).val.property
      refine ⟨hz3, hlow, hlev, hlκ, hbelt, ?_, ?_⟩
      · have hA : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, (R.symm n).val)).val :=
          Subtype.ext hrd
        rw [hA, hDx]
        exact Subtype.ext hbΘ.symm
      · have hA : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, (R.symm n).val)).val :=
          Subtype.ext hrd
        have hB : (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
            (Θ₂.symm (⟨contraction lam t • (Γ (n, z)).1, hlκ⟩,
              ξ.symm (normalBlock Γ 0 (contraction lam t • z)))).val⟩)).val, hbelt⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
              (⟨contraction lam t • (Γ (n, z)).1, hlN⟩, ξ.symm (normalBlock Γ 0 (contraction lam t • z)))).val :=
          Subtype.ext hbΘ
        rw [hA, hB, hDxi]
    · -- the SAME-`W` corollary through the SAME-`B₃` collar
      refine ⟨_, _, collarOpen A₀.smooth _ _, Fc, hα, hαs, hsl', hshi₃, fun y => Iff.rfl,
        fun p => ⟨rfl, hFcg p⟩, ?_⟩
      obtain ⟨sM, sP, χ, Hc, hcol⟩ := collarIsotopyExtensionTarget_holds _ Fc _ ⟨hαs, hsl'⟩ S hSc D hD0 hDs hDis
        hSfix
      obtain ⟨_, _, _, _, _, _, _, ⟨ιm, ιp, _, hιm, hιp, _, hone⟩, _, _, _, hform, hforminv, hcentral, _, hSO,
        hSfixW, _, _, _⟩ := id hcol
      have hχs : χ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) = 1 := hone _ ⟨hιm.le, hιp.le⟩
      have hSends := hsupp_ends S (fun x hx => hOsends x (hVOs (hSV hx))) sM sP
      have hlevel : ∀ (t : ℝ) (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
          Hc t x.val = (D t x).val ∧ (Hc t).symm x.val = ((D t).symm x).val := by
        intro t x
        have e1 := hcentral t (⟨_, hαs, hsl'⟩, x) hχs
        have e2 := hforminv t (⟨_, hαs, hsl'⟩, x)
        rw [hFc0] at e1 e2
        refine ⟨e1.trans (hFc0 _), ?_⟩
        rw [e2]
        show (Fc (_, (D (t * χ _)).symm x)).val = _
        rw [hχs, mul_one, hFc0]
      refine ⟨sM, sP, χ, Hc, hcol, ?_, ?_, hlevel, ?_⟩
      · -- the original `g` is preserved globally
        intro t y
        by_cases hy : y ∈ collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
            (c₃ - C₃.scales.cut.δ)
        · have hyz : (Fc (Fc.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Fc.apply_symm_apply ⟨y, hy⟩)
          rw [← hyz, hform, hFcg, hFcg]
        · rw [(hSfixW t y (fun h => hy (hSO h))).1]
      · -- both physical ends are fixed
        intro t y hy
        apply hSfixW
        intro hyS
        rcases hy with h | h
        · exact (hSends y hyS).1 h
        · exact (hSends y hyS).2 h
      · -- the literal underlying-`W` readout of the ORIGINAL marks
        intro t n z hn hz
        obtain ⟨hzr, hlzr, hN, hlN, -, -, -, -, -, -, -, -, -, -, hDx, hDxi, hDx2, hDx2i⟩ := hpar t n z hn hz
        obtain ⟨hz3, hzr', -, hκ, hJ1⟩ := hread2 t n z hn hz
        have hl0 : 0 ≤ contraction lam t ∧ contraction lam t ≤ 1 := by
          have h1 := Real.smoothTransition.nonneg t
          have h2 := Real.smoothTransition.le_one t
          simp only [contraction]
          constructor <;> nlinarith [(id hccl).1, (id hccl).2.1]
        have hsm : ∀ v : E2, ‖contraction lam t • v‖ ≤ ‖v‖ := by
          intro v
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hl0.2
        have hlow := hlower ((R.symm n).val) z hz3
        have hrd := hread _ z hz3 hzr hlow
        have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
          rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm n).val)).val.property
        have hlz3 : contraction lam t • z ∈ Metric.closedBall (0 : E2)
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
          mem_closedBall_zero_iff.mpr ((hsm z).trans (mem_closedBall_zero_iff.mp hz3))
        have hlow' := hlower ((R.symm (H.symm (contraction lam t • (Γ (n, z)).1, contraction lam t • z)).1).val)
          (contraction lam t • z) hlz3
        have hrd' := hread _ (contraction lam t • z) hlz3 hlzr hlow'
        have hlev' : g (H₂ (L.symm ⟨_, hlow'⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
          rw [hrd']
          exact (Ts (⟨contraction lam t • z, hlzr⟩,
            (R.symm (H.symm (contraction lam t • (Γ (n, z)).1, contraction lam t • z)).1).val)).val.property
        have hlκ : contraction lam t • (Γ (n, z)).1 ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)) :=
          mem_closedBall_zero_iff.mpr ((hsm _).trans (mem_closedBall_zero_iff.mp hκ))
        have hbΘ := hbeltΘ _ (ξ.symm (normalBlock Γ 0 (contraction lam t • z))) hlκ hlN
        have hbΘ0 := hbeltΘ _ (ξ.symm (normalBlock Γ 0 z)) hκ hN
        have hA : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, (R.symm n).val)).val :=
          Subtype.ext hrd
        have hA2 : (⟨(H₂ (L.symm ⟨_, hlow'⟩)).val, hlev'⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
            (Ts (⟨contraction lam t • z, hlzr⟩,
              (R.symm (H.symm (contraction lam t • (Γ (n, z)).1, contraction lam t • z)).1).val)).val :=
          Subtype.ext hrd'
        refine ⟨hz3, hlow, hlev, hlz3, hlow', hlev', hκ, hlκ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hA, (hlevel t _).1, hDx]; exact hbΘ.symm
        · rw [hbΘ, (hlevel t _).2, hDxi, hA]
        · rw [hbΘ0, ← hJ1, (hlevel t _).1, hDx]; exact hbΘ.symm
        · rw [hbΘ, (hlevel t _).2, hDxi, hJ1, hbΘ0]
        · rw [hA, (hlevel t _).1, hDx2, hA2]
        · rw [hA2, (hlevel t _).2, hDx2i, hA]
    · -- `J` fixes both physical ends: its support lies in `V ⊆ Os`
      intro t x hx
      apply hPfix
      intro hxP
      have he := hOsends x (hVOs (hPV hxP))
      rcases hx with h | h
      · exact he.1 h
      · exact he.2 h
    · -- the LOCAL corrected original marks
      intro n z hn hz
      obtain ⟨hzr, hN, hzκ, hκN, -, -, -, hJ1, -⟩ := hend n z hn hz
      have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
        mem_closedBall_zero_iff.mpr hzκ.le
      have hlow := hlower ((R.symm n).val) z hz3
      have hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) :=
        mem_closedBall_zero_iff.mpr hκN.le
      have hrd := hread _ z hz3 hzr hlow
      have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm n).val)).val.property
      refine ⟨hz3, hlow, hκ, hlev, ?_⟩
      have hlift : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
          FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, (R.symm n).val)).val :=
        Subtype.ext hrd
      rw [hlift, hJ1]
      exact (hbeltΘ _ _ hκ hN).symm
    · -- N5, visibly separate: the ORIGINAL marks at every small `(N, z)`
      intro hU
      obtain ⟨e₂, e₃, hov⟩ := hN5 hU
      refine ⟨e₂, e₃, hov, ?_⟩
      obtain ⟨_, _, he₂κ, _, _, _, he₃κ, _, hall⟩ := hov
      intro N' z hN' hz
      obtain ⟨hNr, hzr, -, -, -, -, -, -, hiff⟩ := hall N' z hN' hz
      have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
        mem_closedBall_zero_iff.mpr (hz.trans he₃κ.le)
      have hlow := hlower ((R.symm (H.symm (N', z)).1).val) z hz3
      have hκ : N' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) :=
        mem_closedBall_zero_iff.mpr (hN'.trans he₂κ.le)
      have hrd := hread _ z hz3 hzr hlow
      have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm (H.symm (N', z)).1).val)).val.property
      refine ⟨hz3, hlow, hκ, hlev, ?_⟩
      have hlift : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
          FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
            (Ts (⟨z, hzr⟩, (R.symm (H.symm (N', z)).1).val)).val :=
        Subtype.ext hrd
      have hov' := ((hiff (ξ.symm (normalBlock Γ 0 z)) ((R.symm (H.symm (N', z)).1).val)).mpr ⟨rfl, rfl⟩).symm
      rw [hlift, hov']
      exact (hbeltΘ _ _ hκ hNr).symm

/-- **The frozen raw target**, as the literal projection of the SAME-`W` corollary. -/
theorem cornerCompressionRawTarget_holds :
    cornerCompressionRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, hmeet⟩ :=
    cornerCollarRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, ?_⟩
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hJe, hmk, hW⟩ := hmeet y₀ m₀ h₀ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hJe, hmk, ?_⟩
  intro W₀ hW₀ hx
  obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, ⟨lam, eps, d, D, S, hcc, hmarks, -⟩, hJends, hloc, hN5⟩ :=
    hW W₀ hW₀ hx
  exact ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, ⟨lam, eps, d, D, S, hcc, hmarks⟩, hJends, hloc, hN5⟩
end Raw

end Poincare4D.ActualOverlapCornerCompression

#print axioms Poincare4D.ActualOverlapCornerCompression.cornerCompressionTarget_holds
#print axioms Poincare4D.ActualOverlapCornerCompression.cornerCompressionRawTarget_holds
#print axioms Poincare4D.ActualOverlapCornerCompression.cornerCollarRawTarget_holds
