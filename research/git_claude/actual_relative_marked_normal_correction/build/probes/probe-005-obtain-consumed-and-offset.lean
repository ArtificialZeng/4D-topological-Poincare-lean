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
    have e : (ContinuousLinearMap.fst ℝ E2 E2).prod ((normalBlock Γ 0).comp
        ((ContinuousLinearMap.snd ℝ E2 E2).comp (fderiv ℝ Γ.symm (0, 0)))) = ContinuousLinearMap.id ℝ (E2 × E2) := by
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨u, v⟩ := w
      show (u, normalBlock Γ 0 ((fderiv ℝ Γ.symm (0, 0) (u, v)).2)) = (u, v)
      rw [hblk0' u v]
      exact Prod.ext rfl (congrArg (fun M : E2 →L[ℝ] E2 => M v) hBB'0)
    rw [← e]; exact h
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
  -- the chart restricted to the room
  let c' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict c V hVo
  have hc'src : ∀ x, x ∈ c'.source ↔ x ∈ V := fun x => ⟨fun h => h.2, fun h => ⟨hVc h, h⟩⟩
  have hc'tgt : ∀ w, w ∈ c'.target ↔ w ∈ c.target ∧ c.symm w ∈ V := fun w => Iff.rfl
  -- the relative cutoff of `f = K − id`
  set U : Set (E2 × E2) := (Γ.target ∩ ball (0 : E2 × E2) a₁) ∩ (c.target ∩ c.symm ⁻¹' V) with hUdef
  have hUo : IsOpen U := (Γ.open_target.inter isOpen_ball).inter
    (c.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_target hVo)
  have h0U : (0 : E2 × E2) ∈ U := ⟨⟨(hcoreT 0 hna0).1, mem_ball_self ha₁0⟩, hc00t, by
    show c.symm (0, 0) ∈ V; rw [hcsymm0]; exact hx₀V⟩
  set f : E2 × E2 → E2 × E2 := fun w => (w.1, normalBlock Γ 0 (Γ.symm w).2) - w with hfdef
  have hfs : ContDiffOn ℝ ∞ f U := by
    have h1 : ContDiffOn ℝ ∞ (fun w : E2 × E2 => Γ.symm w) U := (contDiffOn_pd_symm Γ).mono (fun w hw => hw.1.1)
    exact (contDiffOn_fst.prodMk ((normalBlock Γ 0).contDiff.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn h1))).sub contDiffOn_id
  have hf0 : f 0 = 0 := by
    have h := (hcoreT 0 hna0).2
    show ((0 : E2 × E2).1, normalBlock Γ 0 (Γ.symm 0).2) - 0 = 0
    rw [show Γ.symm (0 : E2 × E2) = ((0 : E2), (0 : E2)) from h]
    simp
  have hdf0 : fderiv ℝ f 0 = 0 := by
    have h := (hKd.sub (hasFDerivAt_id (0 : E2 × E2))).fderiv
    rw [sub_self] at h
    exact h
  obtain ⟨ψ, r, hr, hψs, hrU, hψout, hψone, hgs, hgc, hgsupp, hglip⟩ :=
    exists_small_cutoff_smul hUo h0U hfs hf0 hdf0 (1/2) (by norm_num)
  have hgfst : ∀ w : E2 × E2, (ψ w • f w).1 = 0 := by
    intro w; show ψ w • (w.1 - w.1) = 0; rw [sub_self, smul_zero]
  have hghor : ∀ n : E2, ψ (n, 0) • f (n, 0) = 0 := by
    intro n
    by_cases hn : ((n, (0:E2)) : E2 × E2) ∈ closedBall (0 : E2 × E2) r
    · have hU := hrU hn
      have hna : ‖n‖ < a₁ := by
        have h := hU.1.2
        rw [mem_ball, dist_zero_right, Prod.norm_def] at h
        exact lt_of_le_of_lt (le_max_left _ _) h
      have hs := (hcoreT n hna.le).2
      have : f (n, 0) = 0 := by
        show ((n, (0:E2)).1, normalBlock Γ 0 (Γ.symm (n, 0)).2) - (n, 0) = 0
        rw [hs]; simp
      rw [this, smul_zero]
    · rw [hψout _ hn, zero_smul]
  -- the time family `D t w = w + smoothTransition t • g w`
  obtain ⟨D, hDs, hDis, hDf⟩ := exists_correction_family hgs hglip
  have hD0 : D 0 = Diffeomorph.refl 𝓘(ℝ, E2 × E2) (E2 × E2) ∞ := by
    refine Diffeomorph.ext fun x => ?_
    rw [hDf, Real.smoothTransition.zero, zero_smul, add_zero]; rfl
  have hDfst : ∀ t w, (D t w).1 = w.1 := by
    intro t w; rw [hDf]; show w.1 + Real.smoothTransition t • (ψ w • f w).1 = w.1
    rw [hgfst, smul_zero, add_zero]
  have hDhor : ∀ t (n : E2), D t (n, 0) = (n, 0) := by
    intro t n; rw [hDf, hghor, smul_zero, add_zero]
  have hD1K : ∀ w ∈ ball (0 : E2 × E2) (r/2), D 1 w = (w.1, normalBlock Γ 0 (Γ.symm w).2) := by
    intro w hw
    rw [hDf, Real.smoothTransition.one, one_smul, hψone w hw, one_smul]
    show w + ((w.1, normalBlock Γ 0 (Γ.symm w).2) - w) = _
    abel
  have hDfix : ∀ p (w : E2 × E2), w ∉ tsupport (fun x => ψ x • f x) → D p w = w := by
    intro p w hw
    rw [hDf, image_eq_zero_of_notMem_tsupport hw, smul_zero, add_zero]
  have hid : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, ℝ × (E2 × E2)) ∞ (fun p : ℝ × (E2 × E2) => p) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  have hDm : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞ (fun z : ℝ × (E2 × E2) => D z.1 z.2) :=
    hDs.contMDiff.comp hid
  have hDim : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞
      (fun z : ℝ × (E2 × E2) => (D z.1).symm z.2) :=
    hDis.contMDiff.comp hid
  have hKt : tsupport (fun x => ψ x • f x) ⊆ c'.target := fun w hw => (hc'tgt w).mpr (hrU (hgsupp hw)).2
  -- the native isotopy of the SAME level, through the chart restricted to the room
  obtain ⟨J, hJs, hJis, hJsrc, hconj1, hconj2, hrefl, hPc, hPsub, hPfix⟩ :=
    PartialDiffeomorph.exists_isotopy_extension_of_isCompact c' D hDm hDim hgc hKt hDfix
  have hJmem : ∀ t x, x ∈ V → J t x ∈ V := by
    intro t x hx
    have h : J t x ∈ J t '' c'.source := ⟨x, (hc'src x).mpr hx, rfl⟩
    rw [hJsrc t] at h; exact (hc'src _).mp h
  have hJinvmem : ∀ t x, x ∈ V → (J t).symm x ∈ V := by
    intro t x hx
    have h : x ∈ J t '' c'.source := by rw [hJsrc t]; exact (hc'src x).mpr hx
    obtain ⟨y, hy, hyx⟩ := h
    rw [← hyx, Diffeomorph.symm_apply_apply]; exact (hc'src y).mp hy
  have hPV : c'.symm '' tsupport (fun x => ψ x • f x) ⊆ V := fun x hx => (hc'src x).mp (hPsub hx)
  have hJc : ∀ t x, x ∈ V → c (J t x) = D t (c x) := fun t x hx => hconj2 t x ((hc'src x).mpr hx)
  have hJfixV : ∀ t x, x ∈ V → (c x).2 = 0 → J t x = x := by
    intro t x hx h2
    have h1 : c (J t x) = c x := by
      rw [hJc t x hx]
      have : c x = ((c x).1, 0) := Prod.ext rfl h2
      rw [this, hDhor]
    exact c.injOn (hVc (hJmem t x hx)) (hVc hx) h1
  -- (2) the WHOLE straightened attaching core is fixed
  have hαfix : ∀ (t : ℝ) (m : CellBoundary 3),
      J t (Ψ 1 (Ts (⟨0, h03⟩, m)).val) = Ψ 1 (Ts (⟨0, h03⟩, m)).val := by
    intro t m
    by_cases hm : Ψ 1 (Ts (⟨0, h03⟩, m)).val ∈ V
    · obtain ⟨n, -, -, -, hcn⟩ := hVα m hm
      exact hJfixV t _ hm (by rw [hcn])
    · exact (hPfix t _ (fun h => hm (hPV h))).1
  -- `O₂` and its first normal coordinate, both directions
  have hJO : ∀ (t : ℝ) (x : X) (hx : x ∈ O₂), ∃ hx' : J t x ∈ O₂,
      (T₂.symm ⟨J t x, hx'⟩).1 = (T₂.symm ⟨x, hx⟩).1 := by
    intro t x hx
    by_cases hxV : x ∈ V
    · have hy := hJmem t x hxV
      obtain ⟨hyO, hyξ⟩ := (hcsrc _).mp (hVc hy)
      obtain ⟨_, hxξ⟩ := (hcsrc _).mp (hVc hxV)
      refine ⟨hyO, Subtype.ext ?_⟩
      have h1 : (c (J t x)).1 = (c x).1 := by rw [hJc t x hxV, hDfst]
      rw [hcapp _ hyO hyξ, hcapp _ hx hxξ] at h1
      exact h1
    · have he := (hPfix t x (fun h => hxV (hPV h))).1
      have hxO' : J t x ∈ O₂ := by rw [he]; exact hx
      refine ⟨hxO', ?_⟩
      have : (⟨J t x, hxO'⟩ : O₂) = ⟨x, hx⟩ := Subtype.ext he
      rw [this]
  have hJO' : ∀ (t : ℝ) (x : X) (hx : x ∈ O₂), ∃ hx' : (J t).symm x ∈ O₂,
      (T₂.symm ⟨(J t).symm x, hx'⟩).1 = (T₂.symm ⟨x, hx⟩).1 := by
    intro t x hx
    by_cases hxV : x ∈ V
    · have hy := hJinvmem t x hxV
      obtain ⟨hyO, hyξ⟩ := (hcsrc _).mp (hVc hy)
      obtain ⟨_, hxξ⟩ := (hcsrc _).mp (hVc hxV)
      refine ⟨hyO, Subtype.ext ?_⟩
      have h1 : (c x).1 = (c ((J t).symm x)).1 := by
        have h := hJc t _ hy
        rw [Diffeomorph.apply_symm_apply] at h
        rw [h, hDfst]
      rw [hcapp _ hyO hyξ, hcapp _ hx hxξ] at h1
      exact h1.symm
    · have he := (hPfix t x (fun h => hxV (hPV h))).2
      have hxO' : (J t).symm x ∈ O₂ := by rw [he]; exact hx
      refine ⟨hxO', ?_⟩
      have : (⟨(J t).symm x, hxO'⟩ : O₂) = ⟨x, hx⟩ := Subtype.ext he
      rw [this]
  have hJbelt : ∀ (t : ℝ) (y : CellBoundary 3), ∃ y' : CellBoundary 3,
      J t (normalSlice O₂ T₂ ⟨0, h0⟩ y) = normalSlice O₂ T₂ ⟨0, h0⟩ y' := by
    intro t y
    have hxO : normalSlice O₂ T₂ ⟨0, h0⟩ y ∈ O₂ := (T₂ (⟨0, h0⟩, y)).property
    obtain ⟨hx', h1⟩ := hJO t _ hxO
    have hT : T₂.symm ⟨normalSlice O₂ T₂ ⟨0, h0⟩ y, hxO⟩ = (⟨0, h0⟩, y) := by
      have he : (⟨normalSlice O₂ T₂ ⟨0, h0⟩ y, hxO⟩ : O₂) = T₂ (⟨0, h0⟩, y) := rfl
      rw [he, Diffeomorph.symm_apply_apply]
    rw [hT] at h1
    refine ⟨(T₂.symm ⟨J t (normalSlice O₂ T₂ ⟨0, h0⟩ y), hx'⟩).2, ?_⟩
    have e : T₂.symm ⟨J t (normalSlice O₂ T₂ ⟨0, h0⟩ y), hx'⟩ =
        (⟨0, h0⟩, (T₂.symm ⟨J t (normalSlice O₂ T₂ ⟨0, h0⟩ y), hx'⟩).2) := Prod.ext h1 rfl
    have h2 := congrArg Subtype.val (T₂.apply_symm_apply ⟨J t (normalSlice O₂ T₂ ⟨0, h0⟩ y), hx'⟩)
    rw [e] at h2
    exact h2.symm
  -- `J 1` IS the correction `K` near `0`
  have hJK : ∀ w ∈ ball (0 : E2 × E2) (r/2), w ∈ Γ.target ∧ w ∈ c.target ∧ c.symm w ∈ V ∧
      J 1 (c.symm w) = c.symm (w.1, normalBlock Γ 0 (Γ.symm w).2) := by
    intro w hw
    have hwU := hrU (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    refine ⟨hwU.1.1, hwU.2.1, hwU.2.2, ?_⟩
    have h := hconj1 1 w ((hc'tgt w).mpr hwU.2)
    rw [hD1K w hw] at h
    exact h
  -- (3) output radii and the exact native endpoint law
  have hΓ00 : Γ (0, 0) = (0, 0) := hcore 0 hna0
  have hΓc : ContinuousAt Γ (0, 0) :=
    (contDiffOn_pd Γ).continuousOn.continuousAt (Γ.open_source.mem_nhds (hsrc0 0 hna0))
  obtain ⟨δΓ, hδΓ, hΓball⟩ := Metric.continuousAt_iff.mp hΓc (r/2) (by positivity)
  set ρ := min (δΓ/2) (min (a₁/2) (δ/2)) with hρdef
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρa : ρ < a₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hρΓ : ρ < δΓ := (min_le_left _ _).trans_lt (by linarith)
  have hρprod : closedBall (0:E2) ρ ×ˢ closedBall (0:E2) ρ ⊆ Γ.source := fun p hp =>
    hprod ⟨closedBall_subset_closedBall hρa.le hp.1, closedBall_subset_closedBall hρδ.le hp.2⟩
  have hρball : ∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ → Γ (n, z) ∈ ball (0 : E2 × E2) (r/2) := by
    intro n z hn hz
    have hd : dist (n, z) ((0:E2), (0:E2)) < δΓ := by
      rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]; exact lt_of_le_of_lt (max_le hn hz) hρΓ
    have h := hΓball hd
    rw [hΓ00] at h
    exact h
  have hend : ∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ → ∃ (hz : ‖z‖ < r₃) (hN : ‖(Γ (n, z)).1‖ < r₂),
      ‖z‖ < κ₃ ∧ ‖(Γ (n, z)).1‖ < κ₂ ∧ n ∈ R.target ∧ normalBlock Γ 0 z ∈ ξ.target ∧
      Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ V ∧
      J 1 (Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val) =
        (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (normalBlock Γ 0 z))).val ∧
      (J 1).symm (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (normalBlock Γ 0 z))).val =
        Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val := by
    intro n z hn hz
    have hna : ‖n‖ ≤ a₁ := hn.trans hρa.le
    have hzδ : ‖z‖ ≤ δ := hz.trans hρδ.le
    obtain ⟨hzr, hA, hnR, -, hNa, -, hcs, -, hΓnz⟩ := htrack n z 1 hna hzδ ⟨zero_le_one, le_rfl⟩
    obtain ⟨_, hN, -, -⟩ := hseven n z hna hzδ
    have hp : (n, z) ∈ Γ.source :=
      hρprod ⟨mem_closedBall_zero_iff.mpr hn, mem_closedBall_zero_iff.mpr hz⟩
    have hΓe : Γ (n, z) = c (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val) := (hΓapp (n, z) hp hzr).1
    have hw := hρball n z hn hz
    obtain ⟨-, -, hxV', hJ1⟩ := hJK (Γ (n, z)) hw
    have hcx : c.symm (Γ (n, z)) = Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val := by
      rw [hΓe]; exact pd_symm_apply_apply c hcs
    rw [hcx] at hxV' hJ1
    have hsym : Γ.symm (Γ (n, z)) = (n, z) := pd_symm_apply_apply Γ hp
    rw [hsym] at hJ1
    have hKw : ((Γ (n, z)).1, normalBlock Γ 0 z) ∈ c.target := by
      have h1 := c.map_source (hVc (hJmem 1 _ hxV'))
      rw [hJc 1 _ hxV', ← hΓe, hD1K _ hw, hsym] at h1
      exact h1
    have hξt := ((hctgt _ _).mp hKw).2
    rw [hcsymm _ _ hN] at hJ1
    have hκN : ‖(Γ (n, z)).1‖ < κ₂ := by rw [hΓnz]; exact hNa.trans_lt haκ
    exact ⟨hzr, hN, hz.trans_lt (hρδ.trans hδκ), hκN, hnR, hξt, hxV', hJ1, diffeo_symm_eq_of (J 1) hJ1⟩
  -- (4) the source reparametrization `H = diag(id, B₀⁻¹) ∘ D 1 ∘ Γ`
  let Be : E2 ≃L[ℝ] E2 := ContinuousLinearEquiv.equivOfInverse (normalBlock Γ 0) (normalBlock Γ.symm 0)
    (fun v => congrArg (fun M : E2 →L[ℝ] E2 => M v) hB'B0) (fun v => congrArg (fun M : E2 →L[ℝ] E2 => M v) hBB'0)
  let diag : (E2 × E2) ≃L[ℝ] (E2 × E2) := (ContinuousLinearEquiv.refl ℝ E2).prodCongr Be.symm
  have hdiag : ∀ w : E2 × E2, diag w = (w.1, normalBlock Γ.symm 0 w.2) := fun w => rfl
  set UH : Set (E2 × E2) := Γ.source ∩ Γ ⁻¹' ball (0 : E2 × E2) (r/2) with hUHdef
  have hUHo : IsOpen UH := (contDiffOn_pd Γ).continuousOn.isOpen_inter_preimage Γ.open_source isOpen_ball
  let H := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Γ UH hUHo).trans
    ((D 1).toPartialDiffeomorph.trans (clePD diag))
  have hHsrc : ∀ p, p ∈ H.source ↔ p ∈ Γ.source ∧ Γ p ∈ ball (0 : E2 × E2) (r/2) := by
    intro p; constructor
    · rintro ⟨⟨h1, -, h2⟩, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h1, h2⟩, mem_univ _, mem_univ _⟩
  have hHapp : ∀ p, H p = diag (D 1 (Γ p)) := fun p => rfl
  have hHlaw : ∀ p ∈ H.source, p ∈ Γ.source ∧ p.1 ∈ R.target ∧ Γ p ∈ ball (0 : E2 × E2) (r/2) ∧
      H p = ((Γ p).1, normalBlock Γ.symm 0 (normalBlock Γ 0 (Γ.symm (Γ p)).2)) ∧ H p = ((Γ p).1, p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := (hHsrc p).mp hp
    obtain ⟨_, hpR, -⟩ := (hΓsrc p).mp h1
    have e1 : H p = ((Γ p).1, normalBlock Γ.symm 0 (normalBlock Γ 0 (Γ.symm (Γ p)).2)) := by
      rw [hHapp, hD1K _ h2, hdiag]
    refine ⟨h1, hpR, h2, e1, ?_⟩
    rw [e1, pd_symm_apply_apply Γ h1]
    exact Prod.ext rfl (congrArg (fun M : E2 →L[ℝ] E2 => M p.2) hB'B0)
  have hρH : closedBall (0:E2) ρ ×ˢ closedBall (0:E2) ρ ⊆ H.source := by
    rintro ⟨n, z⟩ ⟨hn, hz⟩
    rw [mem_closedBall_zero_iff] at hn hz
    exact (hHsrc _).mpr ⟨hρprod ⟨mem_closedBall_zero_iff.mpr hn, mem_closedBall_zero_iff.mpr hz⟩,
      hρball n z hn hz⟩
  have h00H : ((0 : E2), (0 : E2)) ∈ H.source :=
    hρH ⟨Metric.mem_closedBall_self hρ0.le, Metric.mem_closedBall_self hρ0.le⟩
  have hH00 : H (0, 0) = (0, 0) := by
    rw [((hHlaw _ h00H).2.2.2.2), hΓ00]
  have h00Ht : ((0 : E2), (0 : E2)) ∈ H.target := by
    have h := H.map_source h00H
    rwa [hH00] at h
  have hHs00 : H.symm (0, 0) = (0, 0) := by
    have h := pd_symm_apply_apply H h00H
    rwa [hH00] at h
  have hHsc : ContinuousAt H.symm (0, 0) :=
    (contDiffOn_pd_symm H).continuousOn.continuousAt (H.open_target.mem_nhds h00Ht)
  obtain ⟨δ₁, hδ₁, hHball⟩ := Metric.isOpen_iff.mp H.open_target (0, 0) h00Ht
  obtain ⟨δ₂, hδ₂, hHs⟩ := Metric.continuousAt_iff.mp hHsc ρ hρ0
  set η := min δ₁ δ₂ / 2 with hηdef
  have hη0 : 0 < η := by positivity
  have hηnear : ∀ N z : E2, ‖N‖ ≤ η → ‖z‖ ≤ η → (N, z) ∈ H.target ∧ ‖H.symm (N, z)‖ < ρ := by
    intro N z hN hz
    have hd : dist (N, z) ((0:E2), (0:E2)) ≤ η := by
      rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]; exact max_le hN hz
    have h1 : dist (N, z) ((0:E2), (0:E2)) < δ₁ :=
      hd.trans_lt (by have := min_le_left δ₁ δ₂; linarith)
    have h2 : dist (N, z) ((0:E2), (0:E2)) < δ₂ :=
      hd.trans_lt (by have := min_le_right δ₁ δ₂; linarith)
    refine ⟨hHball h1, ?_⟩
    have h := hHs h2
    rw [hHs00, ← Prod.zero_eq_mk, dist_zero_right] at h
    exact h
  have hηH : closedBall (0:E2) η ×ˢ closedBall (0:E2) η ⊆ H.target := by
    rintro ⟨N, z⟩ ⟨hN, hz⟩
    rw [mem_closedBall_zero_iff] at hN hz
    exact (hηnear N z hN hz).1
  have hηbd : ∀ N z : E2, ‖N‖ ≤ η → ‖z‖ ≤ η → ‖(H.symm (N, z)).1‖ ≤ ρ ∧ ‖(H.symm (N, z)).2‖ ≤ ρ := by
    intro N z hN hz
    have h := (hηnear N z hN hz).2
    exact ⟨(norm_fst_le _).trans h.le, (norm_snd_le _).trans h.le⟩
  have hHinv2 : ∀ w ∈ H.target, H.symm w ∈ H.source ∧ H (H.symm w) = w ∧ (H.symm w).2 = w.2 ∧
      (Γ (H.symm w)).1 = w.1 := by
    intro w hw
    have hs : H.symm w ∈ H.source := H.map_target hw
    have hr' : H (H.symm w) = w := H.right_inv hw
    have e := (hHlaw (H.symm w) hs).2.2.2.2
    rw [hr'] at e
    exact ⟨hs, hr', (congrArg Prod.snd e).symm, (congrArg Prod.fst e).symm⟩
  refine ⟨J, c'.symm '' tsupport (fun x => ψ x • f x), V, r/2, ρ, η, H, hVW, ?_, ?_⟩
  · -- the local laws
    refine ⟨hBB'0, hB'B0, hdet0, hKd, hKcore, hVo, hx₀V, hVc, hVOs, hPc, hPV, hrefl 0 hD0, hJs, hJis, hPfix,
      hVα, fun t m => ⟨hαfix t m, diffeo_symm_eq_of (J t) (hαfix t m)⟩, hJO, hJO', hJbelt, ?_, by positivity,
      hJK, hρ0, hρa, hρδ, hη0, hρprod, hρball, hend, hHlaw, hρH, hηH, hηbd,
      fun p hp => ⟨H.map_source hp, pd_symm_apply_apply H hp⟩, hHinv2⟩
    intro t x hx
    refine ⟨hJmem t x hx, ?_, hJfixV t x hx⟩
    rw [hJc t x hx, hDfst]
  · -- N5, visibly separate: the whole overlap of both output-small tubes
    intro hU
    set W₃ : Set (CellBoundary 3) := Subtype.val '' (R.source ∩ R ⁻¹' ball (0 : E2) ρ) with hW₃def
    have hW₃o : IsOpen W₃ := by
      apply (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ).isOpen.isOpenMap_subtype_val
      exact R.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage R.open_source isOpen_ball
    have hm₀W₃ : m₀ ∈ W₃ :=
      ⟨⟨m₀, hv₀⟩, ⟨hsrc, by show R ⟨m₀, hv₀⟩ ∈ ball (0 : E2) ρ; rw [hRa]; exact mem_ball_self hρ0⟩, rfl⟩
    obtain ⟨e₂, e₃, he₂, he₂r, he₃, he₃r, hiso⟩ :=
      Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds r₂ r₃ hr₂ hr₃
        (fun w => (T₂ w).val) (fun w => J 1 (Ψ 1 (Ts w).val))
        (continuous_subtype_val.comp T₂.continuous)
        ((J 1).continuous.comp ((Ψ 1).continuous.comp (continuous_subtype_val.comp Ts.continuous)))
        y₀ m₀ univ W₃ isOpen_univ hW₃o (mem_univ _) hm₀W₃ (fun y m h => by
          have h1 : (T₂ (⟨0, h0⟩, y)).val = Ψ 1 (Ts (⟨0, h03⟩, m)).val := h.trans (hαfix 1 m)
          have h2 := congrArg (Ψ 1).symm h1
          rw [Diffeomorph.symm_apply_apply] at h2
          have h3 : (Ψ 1).symm (normalSlice O₂ T₂ ⟨0, h0⟩ y) = normalSlice O₂ T₂ ⟨0, h0⟩ y := (hbelt 1 y).2
          exact hU y m (h3.symm.trans h2))
    refine ⟨min e₂ (min (η/2) (κ₂/2)), min e₃ (min (η/2) (min (κ₃/2) (ρ/2))), ?_⟩
    have hE₂ := min_le_left e₂ (min (η/2) (κ₂/2))
    have hE₂η := (min_le_right e₂ (min (η/2) (κ₂/2))).trans (min_le_left (η/2) (κ₂/2))
    have hE₂κ := (min_le_right e₂ (min (η/2) (κ₂/2))).trans (min_le_right (η/2) (κ₂/2))
    have hE₃ := min_le_left e₃ (min (η/2) (min (κ₃/2) (ρ/2)))
    have hE₃η := (min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_left (η/2) (min (κ₃/2) (ρ/2)))
    have hE₃κ := ((min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans
      (min_le_right (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_left (κ₃/2) (ρ/2))
    have hE₃ρ := ((min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans
      (min_le_right (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_right (κ₃/2) (ρ/2))
    refine ⟨lt_min he₂ (lt_min (by positivity) (by positivity)), hE₂.trans_lt he₂r,
      hE₂κ.trans_lt (by linarith), hE₂η.trans_lt (by linarith),
      lt_min he₃ (lt_min (by positivity) (lt_min (by positivity) (by positivity))), hE₃.trans_lt he₃r,
      hE₃κ.trans_lt (by linarith), hE₃η.trans_lt (by linarith), ?_⟩
    intro N z hN hz
    have hNr : ‖N‖ < r₂ := (hN.trans hE₂).trans_lt he₂r
    have hzr : ‖z‖ < r₃ := (hz.trans hE₃).trans_lt he₃r
    have hNη : ‖N‖ ≤ η := hN.trans (hE₂η.trans (by linarith))
    have hzη : ‖z‖ ≤ η := hz.trans (hE₃η.trans (by linarith))
    have hzρ : ‖z‖ ≤ ρ := hz.trans (hE₃ρ.trans (by linarith))
    have hwt : (N, z) ∈ H.target := hηH ⟨mem_closedBall_zero_iff.mpr hNη, mem_closedBall_zero_iff.mpr hzη⟩
    obtain ⟨hps, hpH, hp2, hp1⟩ := hHinv2 _ hwt
    obtain ⟨hpρ1, -⟩ := hηbd N z hNη hzη
    obtain ⟨-, hpR, -⟩ := hHlaw _ hps
    have hpe : ((H.symm (N, z)).1, z) = H.symm (N, z) := Prod.ext rfl hp2.symm
    obtain ⟨hz', hN', -, -, -, hξt, -, hJ1, -⟩ := hend (H.symm (N, z)).1 z hpρ1 hzρ
    have hΓN : (Γ ((H.symm (N, z)).1, z)).1 = N := by rw [hpe]; exact hp1
    refine ⟨hNr, hzr, hwt, hps, hp2, hp1, hpR, hξt, fun y m => ⟨fun h => ?_, ?_⟩⟩
    · -- forward: the compact isolation, then the exact endpoint law and the injectivity of `T₂`
      obtain ⟨-, hmW⟩ := hiso ⟨N, hNr⟩ y ⟨z, hzr⟩ m (hN.trans hE₂) (hz.trans hE₃) h
      obtain ⟨v, ⟨hvs, hvb⟩, rfl⟩ := hmW
      have hn : ‖R v‖ < ρ := by simpa using hvb
      have hRv : R.symm (R v) = v := pd_symm_apply_apply R hvs
      obtain ⟨hz'', hN'', -, -, -, -, -, hJ1', -⟩ := hend (R v) z hn.le hzρ
      rw [hRv] at hJ1'
      have hT := h.trans hJ1'
      have hT2 := T₂.injective (Subtype.ext hT)
      have hNe : N = (Γ (R v, z)).1 := congrArg Subtype.val (congrArg Prod.fst hT2)
      have hye : y = ξ.symm (normalBlock Γ 0 z) := congrArg Prod.snd hT2
      have hsH : (R v, z) ∈ H.source :=
        hρH ⟨mem_closedBall_zero_iff.mpr hn.le, mem_closedBall_zero_iff.mpr hzρ⟩
      have hHv : H (R v, z) = (N, z) := by rw [(hHlaw _ hsH).2.2.2.2, ← hNe]
      have hHsv : H.symm (N, z) = (R v, z) := by rw [← hHv]; exact pd_symm_apply_apply H hsH
      refine ⟨hye, ?_⟩
      rw [hHsv]
      exact congrArg Subtype.val hRv.symm
    · -- reverse: EVERY such `(N, z)` is realised
      rintro ⟨rfl, rfl⟩
      rw [hJ1]
      congr 2
      exact Prod.ext (Subtype.ext hΓN.symm) rfl

/-! ## N4d.3 raw consumer on the SAME original N3/N4a witnesses -/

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

/-- **N4d.3 PROVED (raw consumer).** -/
theorem normalCorrectionRawTarget_holds :
    normalCorrectionRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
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
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, hflow, hκ, hlower, hread, hbeltΘ,
    hOsends, ?_⟩
  intro y₀ m₀ h₀ ht
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  -- ONE call of the generic N4d.3 producer (ONE N4d.1 package inside)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    normalCorrectionTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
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
  · -- N4d.3 for EVERY prescribed open room
    intro W₀ hW₀ hxW₀
    obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hN5⟩ := hcorr W₀ hW₀ hxW₀
    obtain ⟨_, _, _, _, _, _, _, _, hVOs, _, hPV, _, _, _, hPfix, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hend, _⟩ := hcl
    refine ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, ?_, ?_, ?_⟩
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
end Raw

end Poincare4D.ActualRelativeMarkedNormalCorrection

#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionTarget_holds
#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionRawTarget_holds
