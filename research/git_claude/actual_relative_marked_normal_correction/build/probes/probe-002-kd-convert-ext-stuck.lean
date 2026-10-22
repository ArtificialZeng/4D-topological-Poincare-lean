import CorrectionTarget
import Germ
import IsolationCore
import DifferentialGeometry.Analysis.Calculus.Interpolation.SmallPerturbation
import DifferentialGeometry.Analysis.Calculus.Cutoff.LipschitzCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# CL-ACTUAL-RELATIVE-MARKED-NORMAL-CORRECTION (N4d.3): proofs

1. **Relative cutoff** (`exists_small_cutoff_smul`). This follows the ACTUAL construction of DG
   `SmallGermCutoff.lean:14,60`, rather than its existential statement. It uses a finite-dimensional C∞ bump, so
   it works on `E2 × E2` with its GENUINE product norm and needs no inner product. The bump `ψ` is EXPORTED, with
   `g = ψ • f`, `ψ = 1` near `0` and `ψ = 0` off `B̄(r) ⊆ U`. Every pointwise linear constraint and every zero of
   `f` therefore passes to `g`.
2. **The time family** (`exists_correction_family`). `D t w = w + smoothTransition t • g w`, through DG
   `exists_diffeomorphs_of_small_lipschitz_displacement` with displacement Lipschitz constant `≤ 1/2`.
3. **The generic N4d.3 proof.** It makes ONE call of the generic N4d.1 producer.
   - `K(w) = (w.1, B₀ (Γ⁻¹ w).2)` and `f = K − id`. Then `Df(0) = 0` follows from the measured inverse block, and
     `fst f = 0`; `f(n, 0) = 0` on the horizontal disk.
   - The room is `V = c.source ∩ Os ∩ W₀ ∖ α(S² ∖ m(B(a₁)))`. It is open by compactness of `S²` and Hausdorffness
     of `X`, and `α` is injective.
   - DG `exists_isotopy_extension_of_isCompact` conjugates `D` through `c` restricted to `V`, giving `J`.
   - `H` is the actual composite `Γ|_{Γ⁻¹ B(r₁)}`, then `D 1`, then `diag(id, B₀⁻¹)`.
   - Under the explicit N5 premise, Codex `nativeTubeIsolationTarget_holds` is applied ONCE to `T₂` and the
     transformed tube `J 1 ∘ Ψ 1 ∘ Ts`.
4. **Raw consumer.** It uses the SAME N3/N4a witnesses and ONE call of the generic N4d.3 producer, and it
   re-derives every N4d.1 mark equation from that same package.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualRelativeMarkedNormalCorrection
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
open ActualSupportedMeridianStraightening ActualMarkedTubeGerm
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-! ## The relative cutoff and the time family -/

section Analytic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Relative small cutoff.** The ACTUAL `g = ψ • f` of DG `SmallGermCutoff`, with the bump `ψ` exported. -/
theorem exists_small_cutoff_smul {f : E → F} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) (c : ℝ≥0) (hc : 0 < c) :
    ∃ (ψ : E → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ ψ ∧ closedBall 0 r ⊆ U ∧
      (∀ x, x ∉ closedBall (0 : E) r → ψ x = 0) ∧ (∀ x ∈ ball (0 : E) (r / 2), ψ x = 1) ∧
      ContDiff ℝ ∞ (fun x => ψ x • f x) ∧ HasCompactSupport (fun x => ψ x • f x) ∧
      tsupport (fun x => ψ x • f x) ⊆ closedBall 0 r ∧ LipschitzWith c (fun x => ψ x • f x) := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (b.contDiff : ContDiff ℝ ∞ (b : E → ℝ)) (by simp)
  let δ : ℝ≥0 := c / (1 + B)
  have hδ : (0 : ℝ) < δ := by change 0 < (c : ℝ) / (1 + B); positivity
  have hdf := (hf.contDiffAt (hU.mem_nhds h0U)).continuousAt_fderiv (by simp)
  have hsmall : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ f x‖ < δ :=
    hdf.norm.eventually_lt_const (by simpa only [hdf0, norm_zero] using hδ)
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) hsmall)
  let r : ℝ≥0 := ⟨a / 2, by positivity⟩
  have hr : (0 : ℝ) < r := by change 0 < a / 2; positivity
  have hball (x : E) (hx : x ∈ closedBall 0 r) : x ∈ U ∧ ‖fderiv ℝ f x‖ < δ := by
    apply haU
    rw [mem_ball, dist_zero_right]
    have hn := mem_closedBall_zero_iff.mp hx
    change ‖x‖ ≤ a / 2 at hn
    linarith
  have hflip : LipschitzOnWith δ f (closedBall 0 r) :=
    (convex_closedBall (0 : E) (r : ℝ)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hball x hx).1)).differentiableAt (by simp))
      (fun x hx ↦ (hball x hx).2.le)
  let ψ : E → ℝ := fun x ↦ b ((r : ℝ)⁻¹ • x)
  have hscale : ContDiff ℝ ∞ (fun x : E ↦ (r : ℝ)⁻¹ • x) :=
    (contDiff_id : ContDiff ℝ ∞ (id : E → E)).const_smul (r : ℝ)⁻¹
  have hψsmooth : ContDiff ℝ ∞ ψ := b.contDiff.comp hscale
  have hscalelip : LipschitzWith r⁻¹ (fun x : E ↦ (r : ℝ)⁻¹ • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), NNReal.coe_inv, le_refl]
  have hψlip : LipschitzWith (B * r⁻¹) ψ := hB.comp hscalelip
  have hψnorm (x : E) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  have hψout (x : E) (hx : x ∉ closedBall 0 r) : ψ x = 0 := by
    apply b.zero_of_le_dist
    change 1 ≤ dist ((r : ℝ)⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul]
    exact (one_le_div hr).mpr (not_le.mp (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))).le
  have hψone (x : E) (hx : x ∈ ball (0 : E) ((r : ℝ) / 2)) : ψ x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [mem_ball, dist_zero_right] at hx
    change (r : ℝ)⁻¹ * ‖x‖ ≤ 1 / 2
    rw [inv_mul_le_iff₀ hr]; linarith
  let g : E → F := fun x ↦ ψ x • f x
  have hgsupport : tsupport g ⊆ closedBall 0 r :=
    closure_minimal (Function.support_subset_iff'.mpr (fun x hx ↦ by
      change ψ x • f x = 0
      rw [hψout x hx, zero_smul])) isClosed_closedBall
  have hgsmooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hψsmooth.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxr : x ∉ closedBall 0 r := fun h ↦ hx (hball x h).1
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E ↦ (0 : F)) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxr] with y hy
      change ψ y • f y = 0
      rw [hψout y hy, zero_smul]
  have hgcompact : HasCompactSupport g :=
    (isCompact_closedBall (0 : E) (r : ℝ)).of_isClosed_subset (isClosed_tsupport g) hgsupport
  have hbound := DifferentialGeometry.Analysis.lipschitzWith_cutoff_smul hψlip hψnorm hψout hflip hf0
  have hrn : r ≠ 0 := by exact_mod_cast hr.ne'
  have heq : δ * (1 + B * r⁻¹ * r) = c := by
    rw [mul_assoc B, inv_mul_cancel₀ hrn, mul_one]
    exact div_mul_cancel₀ c (by positivity)
  exact ⟨ψ, r, hr, hψsmooth, fun x hx ↦ (hball x hx).1, hψout, hψone, hgsmooth, hgcompact, hgsupport,
    heq ▸ hbound⟩
end Analytic

/-- **The time family** `D t w = w + smoothTransition t • g w` of genuine diffeomorphisms. -/
theorem exists_correction_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : G → G} (hg : ContDiff ℝ ∞ g) (hgl : LipschitzWith (1/2 : ℝ≥0) g) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, G) 𝓘(ℝ, G) G G ∞,
      ContDiff ℝ ∞ (fun q : ℝ × G ↦ D q.1 q.2) ∧ ContDiff ℝ ∞ (fun q : ℝ × G ↦ (D q.1).symm q.2) ∧
      ∀ t x, D t x = x + Real.smoothTransition t • g x := by
  obtain ⟨D, h1, h2, h3⟩ := DifferentialGeometry.Analysis.exists_diffeomorphs_of_small_lipschitz_displacement
    (P := ℝ) (u := fun q : ℝ × G => Real.smoothTransition q.1 • g q.2)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hg.comp contDiff_snd))
    (fun t => ⟨‖Real.smoothTransition t‖₊ * (1/2 : ℝ≥0), by
      have h1 : ‖Real.smoothTransition t‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
        exact Real.smoothTransition.le_one t
      calc ‖Real.smoothTransition t‖₊ * (1/2 : ℝ≥0) ≤ 1 * (1/2 : ℝ≥0) := by gcongr
        _ < 1 := by norm_num, by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgl.dist_le_mul x y) (norm_nonneg _)⟩)
  exact ⟨D, h1, h2, h3⟩

/-- A continuous linear automorphism of `E2 × E2` as a global C∞ partial diffeomorphism. -/
def clePD (e : (E2 × E2) ≃L[ℝ] (E2 × E2)) :
    PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞ where
  toPartialEquiv := e.toEquiv.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := e.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := e.symm.contDiff.contMDiff.contMDiffOn

/-! ## N4d.3 (generic) -/

open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

theorem normalCorrectionTarget_holds : normalCorrectionTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  have hr₂ : 0 < r₂ := lt_of_le_of_lt (norm_nonneg _) h0
  have hr₃ : 0 < r₃ := lt_of_le_of_lt (norm_nonneg _) h03
  -- ONE call of the generic N4d.1 producer: the SAME germ package
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm⟩ :=
    markedTubeGermTarget_holds O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_⟩
  intro W₀ hW₀ hxW₀
  obtain ⟨hsrc, hR, hRa, hrt, hlt, hgraph, hm0, hy0, hsmm, hsmh, hy₀ξ, hξ0, ha0, haκ, har, hb0, hball, hballξ,
    hΨ0, hΨs, hΨis, hQc, hQO, hQOs, hQfix, hbelt, hOpres, hOpres', hstr, hstrσ, hstrv⟩ := id hlaws
  obtain ⟨ha₁0, ha₁a, ha₁κ, hδ0, hδκ, hδr, hε0, hprod, hεsub, hcsrc, hcapp, hctgt, hcsymm, hΓsrc, hΓapp, hΓtgt,
    hΓsymm, hΓsymm2, hinv1, hinv2, hΓs, hΓis, htrack, hcore, hframe, hBs, hAs, hseven⟩ := id hgerm
  -- the measured block at `0`, with its actual inverse; either sign
  obtain ⟨-, hd0', -, -, -, -, hblk0', hBB'0, hB'B0, -, hdet0, -⟩ := hframe 0 (by rw [norm_zero]; exact ha₁0)
  have hsrc0 : ∀ n : E2, ‖n‖ ≤ a₁ → (n, (0:E2)) ∈ Γ.source := fun n hn =>
    hprod ⟨mem_closedBall_zero_iff.mpr hn, Metric.mem_closedBall_self hδ0.le⟩
  have hcoreT : ∀ n : E2, ‖n‖ ≤ a₁ → (n, (0:E2)) ∈ Γ.target ∧ Γ.symm (n, 0) = (n, 0) := by
    intro n hn
    have h1 := Γ.map_source (hsrc0 n hn)
    have h2 := Γ.left_inv (hsrc0 n hn)
    rw [hcore n hn] at h1 h2
    exact ⟨h1, h2⟩
  have hna0 : ‖(0 : E2)‖ ≤ a₁ := by rw [norm_zero]; exact ha₁0.le
  -- the actual correction `K`: tangent to the identity, fixing the core
  have hKd : HasFDerivAt (fun w : E2 × E2 => (w.1, normalBlock Γ 0 (Γ.symm w).2))
      (ContinuousLinearMap.id ℝ (E2 × E2)) 0 := by
    have hD' : HasFDerivAt (Γ.symm : E2 × E2 → E2 × E2) (fderiv ℝ Γ.symm (0, 0)) (0 : E2 × E2) :=
      hd0'.hasFDerivAt
    have h := (hasFDerivAt_fst (p := (0 : E2 × E2))).prodMk
      ((normalBlock Γ 0).hasFDerivAt.comp (0 : E2 × E2) ((hasFDerivAt_snd).comp (0 : E2 × E2) hD'))
    convert h using 1
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨u, v⟩ := w
    show (u, v) = (u, normalBlock Γ 0 ((fderiv ℝ Γ.symm (0, 0) (u, v)).2))
    rw [hblk0' u v]
    exact Prod.ext rfl (congrArg (fun M : E2 →L[ℝ] E2 => M v) hBB'0).symm
  have hKcore : ∀ n : E2, ‖n‖ < a₁ → (n, (0 : E2)) ∈ Γ.target ∧ normalBlock Γ 0 (Γ.symm (n, 0)).2 = 0 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hcoreT n hn.le
    refine ⟨h1, ?_⟩
    rw [h2]; exact map_zero _
  -- the meeting point and the straightened core `α`
  have hTx₀ : T₂.symm ⟨(Ts (⟨0, h03⟩, m₀)).val, hv₀⟩ = (⟨0, h0⟩, y₀) := by
    have he : (⟨(Ts (⟨0, h03⟩, m₀)).val, hv₀⟩ : O₂) = T₂ (⟨0, h0⟩, y₀) := Subtype.ext h₀.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hx₀c : (Ts (⟨0, h03⟩, m₀)).val ∈ c.source := (hcsrc _).mpr ⟨hv₀, by rw [hTx₀]; exact hy₀ξ⟩
  have hξs0 : ξ.symm 0 = y₀ := by rw [← hξ0]; exact ξ.left_inv hy₀ξ
  have h0ξt : (0 : E2) ∈ ξ.target := by rw [← hξ0]; exact ξ.map_source hy₀ξ
  have hcsymm0 : c.symm (0, 0) = (Ts (⟨0, h03⟩, m₀)).val := by
    rw [hcsymm 0 0 h0, hξs0]; exact h₀
  have hc00t : ((0 : E2), (0 : E2)) ∈ c.target := (hctgt 0 0).mpr ⟨h0, h0ξt⟩
  have hΨx₀ : Ψ 1 (Ts (⟨0, h03⟩, m₀)).val = (Ts (⟨0, h03⟩, m₀)).val := by
    rw [← h₀]; exact (hbelt 1 y₀).1
  have hαinj : Function.Injective (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) := by
    intro m m' hmm
    have h1 := (Ψ 1).injective hmm
    have h2 : Ts (⟨0, h03⟩, m) = Ts (⟨0, h03⟩, m') := Subtype.ext h1
    exact congrArg Prod.snd (Ts.injective h2)
  have hαc : Continuous (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) :=
    (Ψ 1).continuous.comp hσ.continuous
  -- (1) the room: `α` meets it only on the horizontal germ
  set W : Set (CellBoundary 3) := Subtype.val '' (R.source ∩ R ⁻¹' ball (0 : E2) a₁) with hWdef
  have hWo : IsOpen W := by
    apply (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ).isOpen.isOpenMap_subtype_val
    exact R.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage R.open_source isOpen_ball
  have hm₀W : m₀ ∈ W :=
    ⟨⟨m₀, hv₀⟩, ⟨hsrc, by show R ⟨m₀, hv₀⟩ ∈ ball (0 : E2) a₁; rw [hRa]; exact mem_ball_self ha₁0⟩, rfl⟩
  set C := (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0, h03⟩, m)).val) '' Wᶜ with hCdef
  have hCc : IsCompact C := hWo.isClosed_compl.isCompact.image hαc
  have hx₀C : (Ts (⟨0, h03⟩, m₀)).val ∉ C := by
    rintro ⟨m, hm, hmx⟩
    have : m = m₀ := hαinj (hmx.trans hΨx₀.symm)
    exact hm (this ▸ hm₀W)
  set V : Set X := ((c.source ∩ (Os : Set X)) ∩ W₀) ∩ Cᶜ with hVdef
  have hVo : IsOpen V := ((c.open_source.inter Os.isOpen).inter hW₀).inter hCc.isClosed.isOpen_compl
  have hx₀V : (Ts (⟨0, h03⟩, m₀)).val ∈ V := ⟨⟨⟨hx₀c, (Ts (⟨0, h03⟩, m₀)).property⟩, hxW₀⟩, hx₀C⟩
  have hVc : V ⊆ c.source := fun x hx => hx.1.1.1
  have hVOs : V ⊆ (Os : Set X) := fun x hx => hx.1.1.2
  have hVW : V ⊆ W₀ := fun x hx => hx.1.2
  have hVα : ∀ m : CellBoundary 3, Ψ 1 (Ts (⟨0, h03⟩, m)).val ∈ V →
      ∃ n : E2, ‖n‖ < a₁ ∧ n ∈ R.target ∧ (R.symm n).val = m ∧ c (Ψ 1 (Ts (⟨0, h03⟩, m)).val) = (n, 0) := by
    intro m hm
    have hmW : m ∈ W := by
      by_contra hmW
      exact hm.2 ⟨m, hmW, rfl⟩
    obtain ⟨v, ⟨hvs, hvb⟩, rfl⟩ := hmW
    have hn : ‖R v‖ < a₁ := by simpa using hvb
    have hRv : R.symm (R v) = v := pd_symm_apply_apply R hvs
    refine ⟨R v, hn, R.map_source hvs, by rw [hRv], ?_⟩
    have hp := hsrc0 (R v) hn.le
    have e : c (Ψ 1 (Ts (⟨0, h03⟩, (R.symm (R v)).val)).val) = (R v, 0) := by
      rw [← hcore (R v) hn.le]; exact ((hΓapp (R v, 0) hp h03).1).symm
    rwa [hRv] at e
  sorry

end Poincare4D.ActualRelativeMarkedNormalCorrection
