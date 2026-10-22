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
    have h5 : Real.smoothTransition t * b w ≤ 1 := mul_le_one₀ h2 h3 h4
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
  obtain ⟨ha₁0, ha₁a, -, hδ0, -, -, -, hprod, -, hcsrc, hcapp, hctgt, hcsymm, hΓsrc, hΓapp, -⟩ := id hgerm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcore, -⟩ := id hgerm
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
    obtain ⟨-, -, hcs⟩ := (hΓsrc _).mp hp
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
      rw [hve, c.right_inv hvt] at h1
      rw [hxe]
      have : μ t v • v = (0, μ t v • v.2) := Prod.ext (by rw [Prod.smul_fst, h1, smul_zero]) rfl
      rw [this]; exact hβc _
    · rw [← hout t x hxS]; exact hx
  have hβ2 : ∀ t x, x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) → (D t).symm x ∈ range (normalSlice O₂ T₂ ⟨0, h0⟩) := by
    intro t x hx
    by_cases hxS : (D t).symm x ∈ S
    · obtain ⟨v, hv, hve, hxe, hmt, -⟩ := hinS t x hxS
      have h1 : (c x).1 = 0 := hcβ x hx (by rw [hxe]; exact c.map_target hmt)
      rw [hxe, c.right_inv hmt, Prod.smul_fst] at h1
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
      rw [hve, c.right_inv hvt.1] at h2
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
      rw [hxe, c.right_inv hmt, Prod.smul_snd] at h2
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
    intro t n z hn hz
    intro l np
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

end Poincare4D.ActualOverlapCornerCompression
