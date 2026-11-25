import H2PPunchBall
import H1NeatPiece
import H1NeatLevel
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth `NeatFrontier` preservation and exact frontier decomposition under
punching out an interior 5-ball `B.openBall` from a closed tail `A`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ShellChartBall

variable (B : ShellChartBall U)

theorem frontier_sdiff_openBall {A : Set (W U)} (hA : IsClosed A) (hsub : B.outerOpen ⊆ interior A) :
    frontier (A \ B.openBall) = frontier A ∪ B.sphere := by
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  have hint : interior (A \ B.openBall) = interior A \ B.ball := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      refine ⟨interior_mono sdiff_subset hx, fun hxB => ?_⟩
      by_cases hxo : x ∈ B.openBall
      · exact (interior_subset hx).2 hxo
      · have hxs : x ∈ B.sphere := B.ball_sdiff_openBall ▸ ⟨hxB, hxo⟩
        obtain ⟨y, hy, rfl⟩ := hxs
        have hpre : B.toW ⁻¹' interior (A \ B.openBall) ∈ 𝓝 y :=
          (B.toW_continuousOn.continuousAt (Metric.closedBall_mem_nhds_of_mem
            (by rw [Metric.mem_ball, Metric.mem_sphere.1 hy]; linarith [B.r_pos]))).preimage_mem_nhds
            (isOpen_interior.mem_nhds hx)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
        let δ := min (ε / 2) (B.radius / 2)
        have hr : 0 < B.radius := B.r_pos
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        let z : E5 := B.y0 + ((B.radius - δ) / B.radius) • (y - B.y0)
        have hz_dist : dist z B.y0 = B.radius - δ := by
          have hnn : 0 ≤ (B.radius - δ) / B.radius := div_nonneg (by linarith [min_le_right (ε / 2) (B.radius / 2)]) hr.le
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hnn,
            ← dist_eq_norm, Metric.mem_sphere.1 hy, div_mul_cancel₀ _ hr.ne']
        have hzy : dist z y < ε := by
          have h1 : z - y = (-(δ / B.radius)) • (y - B.y0) := by
            dsimp only [z]; rw [show (B.radius - δ) / B.radius = 1 + -(δ / B.radius) by field_simp [hr.ne']; ring,
              add_smul, one_smul]; abel
          rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
            ← dist_eq_norm, Metric.mem_sphere.1 hy, div_mul_cancel₀ _ hr.ne']
          exact (min_le_left _ _).trans_lt (by linarith)
        exact (interior_subset (hball hzy)).2 ⟨z, by rw [Metric.mem_ball, hz_dist]; linarith, rfl⟩
    · refine interior_maximal (fun x hx => ⟨interior_subset hx.1, fun ho => hx.2 (B.openBall_subset_ball ho)⟩)
        (isOpen_interior.sdiff B.isCompact_ball.isClosed)
  rw [frontier, (hA.sdiff B.isOpen_openBall).closure_eq, hint]
  ext x; constructor
  · rintro ⟨⟨hxA, hxo⟩, hni⟩
    by_cases hxB : x ∈ B.ball
    · exact Or.inr (B.ball_sdiff_openBall ▸ ⟨hxB, hxo⟩)
    · exact Or.inl ⟨subset_closure hxA, fun hi => hni ⟨hi, hxB⟩⟩
  · rintro (⟨hxCl, hni⟩ | hxs)
    · have hxA : x ∈ A := hA.closure_subset hxCl
      have hnb : x ∉ B.ball := fun hb => hni (hBsub hb)
      exact ⟨⟨hxA, fun ho => hnb (B.openBall_subset_ball ho)⟩, fun h => hni h.1⟩
    · have h1 := B.ball_sdiff_openBall.symm ▸ hxs
      exact ⟨⟨interior_subset (hBsub h1.1), h1.2⟩, fun h => h.2 h1.1⟩

/-- Smooth `NeatFrontier` on `A \ B.openBall` when `B.outerOpen ⊆ interior A`. -/
def neatPuncture {A : Set (W U)} (N : H1.NeatFrontier U A) (hsub : B.outerOpen ⊆ interior A) :
    H1.NeatFrontier U (A \ B.openBall) := by
  classical
  have hgt_int : ∀ x ∈ interior A, N.c < N.ρ x := fun x hx => by
    have hF := H1.neatLevelTarget_holds U A N
    have hle : N.c ≤ N.ρ x := by
      have hmem : x ∈ {y | N.c ≤ N.ρ y} := N.eq ▸ interior_subset hx
      exact hmem
    exact lt_of_le_of_ne hle fun he => (hF.symm ▸ he.symm : x ∈ frontier A).2 hx
  have hr : 0 < B.radius := B.r_pos
  let ψ : ContDiffBump B.y0 := ⟨5 * B.radius / 4, 3 * B.radius / 2, by positivity, by linarith⟩
  let q : E5 → ℝ := fun y => N.c + (‖y - B.y0‖ ^ 2 - B.radius ^ 2)
  have hq_sm : ContDiff ℝ ∞ q :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
  let ρ' : W U → ℝ := fun x =>
    if x ∈ B.chart.source then (1 - ψ (B.toE5 x)) * N.ρ x + ψ (B.toE5 x) * q (B.toE5 x) else N.ρ x
  have hρ'_off : ∀ x ∉ B.midClosed, ρ' x = N.ρ x := fun x hx => by
    dsimp only [ρ']; split_ifs with hsrc
    · have hnot : B.toE5 x ∉ Metric.ball B.y0 (3 * B.radius / 2) := fun h =>
        hx ⟨B.toE5 x, Metric.ball_subset_closedBall h, B.toW_toE5 hsrc⟩
      have hψ0 : ψ (B.toE5 x) = 0 := by
        by_contra hne
        exact hnot (ψ.support_eq ▸ Function.mem_support.2 hne)
      rw [hψ0]; ring
    · rfl
  have hρ'_in : ∀ x ∈ B.toW '' Metric.ball B.y0 (5 * B.radius / 4), ρ' x = q (B.toE5 x) := fun x hx => by
    obtain ⟨hsrc, hy⟩ := (B.mem_image_iff (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hx
    dsimp only [ρ']; simp only [hsrc, ↓reduceIte, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]; ring
  have hρ'_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ' := by
    intro x
    by_cases hx : x ∈ B.outerOpen
    · have hsrc : x ∈ B.chart.source := ((B.mem_image_iff Metric.ball_subset_closedBall).1 hx).1
      have hsrc_nhds : (chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) B.center).source ∈ 𝓝 x := by
        rw [← extChartAt_source (I := nativeModel) B.center]
        exact (isOpen_extChartAt_source B.center).mem_nhds hsrc
      have he_sm : ContMDiffAt nativeModel 𝓘(ℝ, E5) ∞ B.toE5 x :=
        shellToE5.contDiff.contMDiff.contMDiffAt.comp x (contMDiffOn_extChartAt.contMDiffAt hsrc_nhds)
      have h1 : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun z => (1 - ψ (B.toE5 z)) * N.ρ z + ψ (B.toE5 z) * q (B.toE5 z)) x :=
        ((contMDiffAt_const.sub (ψ.contDiff.contMDiff.contMDiffAt.comp x he_sm)).mul (N.smooth x)).add
          ((ψ.contDiff.contMDiff.contMDiffAt.comp x he_sm).mul (hq_sm.contMDiff.contMDiffAt.comp x he_sm))
      exact h1.congr_of_eventuallyEq (Filter.mem_of_superset ((isOpen_extChartAt_source B.center).mem_nhds hsrc)
        fun z hz => by
          have hz' : z ∈ B.chart.source := hz
          change (if z ∈ B.chart.source then (1 - ψ (B.toE5 z)) * N.ρ z + ψ (B.toE5 z) * q (B.toE5 z) else N.ρ z) = _
          simp only [hz', ↓reduceIte])
    · have hnm : x ∉ B.midClosed := fun hm => hx (B.midClosed_subset_outerOpen hm)
      exact (N.smooth x).congr_of_eventuallyEq
        (Filter.mem_of_superset (B.isCompact_midClosed.isClosed.isOpen_compl.mem_nhds hnm) fun z hz => hρ'_off z hz)
  have hρ'_eq : A \ B.openBall = {x | N.c ≤ ρ' x} := by
    ext x
    by_cases hx : x ∈ B.midClosed
    · have hxO : x ∈ B.outerOpen := B.midClosed_subset_outerOpen hx
      have hxA : x ∈ A := interior_subset (hsub hxO)
      have hgtN : N.c < N.ρ x := hgt_int x (hsub hxO)
      obtain ⟨hsrc, hy⟩ := (B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).1 hx
      have hmemO : x ∈ B.openBall ↔ dist (B.toE5 x) B.y0 < B.radius := by
        change x ∈ B.toW '' Metric.ball B.y0 B.radius ↔ _
        rw [B.mem_image_iff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))),
          and_iff_right hsrc, Metric.mem_ball]
      simp only [Set.mem_sdiff, hxA, true_and, hmemO, mem_ofPred_eq, not_lt]
      constructor
      · intro hge
        dsimp only [ρ']; simp only [hsrc, ↓reduceIte]
        have hqge : N.c ≤ q (B.toE5 x) := by
          dsimp only [q]; rw [← dist_eq_norm]
          have : B.radius ^ 2 ≤ dist (B.toE5 x) B.y0 ^ 2 := by nlinarith
          linarith
        have hψ0 := ψ.nonneg (x := B.toE5 x); have hψ1 := ψ.le_one (x := B.toE5 x)
        nlinarith
      · intro hle; by_contra hlt; push Not at hlt
        have h5 : x ∈ B.toW '' Metric.ball B.y0 (5 * B.radius / 4) :=
          (B.mem_image_iff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))).2
            ⟨hsrc, by rw [Metric.mem_ball]; linarith⟩
        rw [hρ'_in x h5] at hle; dsimp only [q] at hle; rw [← dist_eq_norm] at hle
        nlinarith [dist_nonneg (x := B.toE5 x) (y := B.y0)]
    · have hno : x ∉ B.openBall := fun h => hx (B.ball_subset_midClosed (B.openBall_subset_ball h))
      simp only [Set.mem_sdiff, hno, not_false_eq_true, and_true, mem_ofPred_eq, hρ'_off x hx]
      exact Set.ext_iff.1 N.eq x
  have hbdry_eq : ∀ x ∈ cylinderBoundary U, ρ' x = N.ρ x := fun x hx =>
    hρ'_off x fun hm => by
      obtain ⟨y, hy, rfl⟩ := hm
      exact B.ball_off_bdry y (Metric.closedBall_subset_closedBall (by linarith) hy) hx
  refine ⟨ρ', N.c, hρ'_sm, hρ'_eq, ?_, ?_, ?_⟩
  · intro x hxc
    by_cases hx : x ∈ B.midClosed
    · obtain ⟨hsrc, hy⟩ := (B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith))).1 hx
      have hgtN : N.c < N.ρ x := hgt_int x (hsub (B.midClosed_subset_outerOpen hx))
      have hdist : dist (B.toE5 x) B.y0 = B.radius := by
        have hge : B.radius ≤ dist (B.toE5 x) B.y0 := by
          by_contra hlt; push Not at hlt
          have h5 : x ∈ B.toW '' Metric.ball B.y0 (5 * B.radius / 4) :=
            (B.mem_image_iff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))).2
              ⟨hsrc, by rw [Metric.mem_ball]; linarith⟩
          rw [hρ'_in x h5] at hxc; dsimp only [q] at hxc; rw [← dist_eq_norm] at hxc
          nlinarith [dist_nonneg (x := B.toE5 x) (y := B.y0)]
        by_contra hne
        have hgt : B.radius < dist (B.toE5 x) B.y0 := lt_of_le_of_ne hge (Ne.symm hne)
        have hqgt : N.c < q (B.toE5 x) := by dsimp only [q]; rw [← dist_eq_norm]; nlinarith
        dsimp only [ρ'] at hxc; simp only [hsrc, ↓reduceIte] at hxc
        have hψ0 := ψ.nonneg (x := B.toE5 x); have hψ1 := ψ.le_one (x := B.toE5 x)
        by_cases hψp : 0 < ψ (B.toE5 x) <;> nlinarith
      -- Smooth radial curve γ(t) = B.toW(y0 + (1 + t) • (toE5 x - y0)) has d/dt (ρ' ∘ γ)(0) = 2 r^2 ≠ 0
      let γE : ℝ → E5 := fun t => B.y0 + (1 + t) • (B.toE5 x - B.y0)
      let γ : ℝ → W U := fun t => B.toW (γE t)
      have hγE_dist : ∀ t : ℝ, dist (γE t) B.y0 = |1 + t| * B.radius := fun t => by
        dsimp only [γE]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hdist]
      have hγ0 : γ 0 = x := by
        dsimp only [γ, γE]; rw [add_zero, one_smul, add_sub_cancel, B.toW_toE5 hsrc]
      have hγ_sm : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 0 := by
        have hT : shellToE5.symm '' Metric.ball B.y0 (5 * B.radius / 4) ⊆ B.chart.target := by
          rintro _ ⟨y, hy, rfl⟩
          exact B.ball_in_target y (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hy)
        have hTo : IsOpen (shellToE5.symm '' Metric.ball B.y0 (5 * B.radius / 4)) :=
          shellToE5.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball
        have hxT : shellToE5.symm (γE 0) ∈ shellToE5.symm '' Metric.ball B.y0 (5 * B.radius / 4) :=
          ⟨γE 0, by rw [Metric.mem_ball, hγE_dist 0]; norm_num; linarith, rfl⟩
        have hinv_sm : ContMDiffAt shellEuclidean nativeModel ∞ B.chart.symm (shellToE5.symm (γE 0)) :=
          (contMDiffOn_extChartAt_symm B.center).contMDiffAt (Filter.mem_of_superset (hTo.mem_nhds hxT) hT)
        have hγE_sm : ContDiff ℝ ∞ γE :=
          contDiff_const.add ((contDiff_const.add contDiff_id).smul contDiff_const)
        exact hinv_sm.comp 0 (shellToE5.symm.contDiff.comp hγE_sm).contMDiff.contMDiffAt
      have hev_comp : (ρ' ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => N.c + ((1 + t) ^ 2 - 1) * B.radius ^ 2 := by
        refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))) ?_
        intro t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have h1t : 0 < 1 + t := by linarith [(abs_lt.1 ht).1]
        have hlt54 : dist (γE t) B.y0 < 5 * B.radius / 4 := by
          rw [hγE_dist t, abs_of_pos h1t]; nlinarith [(abs_lt.1 ht).2]
        have hγ_in : γ t ∈ B.toW '' Metric.ball B.y0 (5 * B.radius / 4) := ⟨γE t, hlt54, rfl⟩
        have hγ_le2 : γE t ∈ Metric.closedBall B.y0 (2 * B.radius) :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hlt54
        change ρ' (γ t) = _
        rw [hρ'_in _ hγ_in, B.toE5_toW hγ_le2]
        dsimp only [q]; rw [← dist_eq_norm, hγE_dist t, abs_of_pos h1t]; ring
      intro hcrit
      have h0 : mfderiv nativeModel 𝓘(ℝ) ρ' x = 0 := hcrit
      have hmd1 : MDifferentiableAt nativeModel 𝓘(ℝ) ρ' (γ 0) :=
        hγ0.symm ▸ (hρ'_sm x).mdifferentiableAt (n := ∞) (by simp)
      have hmd2 : MDifferentiableAt 𝓘(ℝ) nativeModel γ 0 := hγ_sm.mdifferentiableAt (n := ∞) (by simp)
      have hcomp0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (ρ' ∘ γ) 0 = 0 := by
        rw [mfderiv_comp 0 hmd1 hmd2]
        have h0' : mfderiv nativeModel 𝓘(ℝ) ρ' (γ 0) = 0 := by rwa [hγ0]
        rw [h0', ContinuousLinearMap.zero_comp]
      have hpoly : HasDerivAt (fun t : ℝ => N.c + ((1 + t) ^ 2 - 1) * B.radius ^ 2) (2 * B.radius ^ 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h2 := ((h1.pow 2).sub_const 1).mul_const (B.radius ^ 2) |>.const_add N.c
        simpa using h2
      have hmf_poly : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (ρ' ∘ γ) 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * B.radius ^ 2)) :=
        (hpoly.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hev_comp
      have h12 : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * B.radius ^ 2) = 0 :=
        hmf_poly.mfderiv.symm.trans hcomp0
      have heq0 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h12
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at heq0
      change 2 * B.radius ^ 2 = 0 at heq0
      nlinarith
    · have hev : ρ' =ᶠ[𝓝 x] N.ρ :=
        Filter.mem_of_superset (B.isCompact_midClosed.isClosed.isOpen_compl.mem_nhds hx) fun z hz => hρ'_off z hz
      have hNxc : N.ρ x = N.c := (hρ'_off x hx).symm.trans hxc
      intro hcrit; apply N.regular x hNxc
      have hmd : HasMFDerivAt nativeModel 𝓘(ℝ) ρ' x 0 := by
        have := ((hρ'_sm x).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
        rwa [show mfderiv nativeModel 𝓘(ℝ) ρ' x = 0 from hcrit] at this
      exact (hmd.congr_of_eventuallyEq hev.symm).mfderiv
  · intro p hp
    have hfun : (fun q : P => ρ' (bottom (U : Set P) q)) = (fun q : P => N.ρ (bottom (U : Set P) q)) :=
      funext fun q => hbdry_eq _ (Or.inl (mem_range_self q))
    rw [hfun]
    exact N.bottom_regular p (by rw [← hbdry_eq _ (Or.inl (mem_range_self p))]; exact hp)
  · intro u hu
    have hfun : (fun q : U => ρ' (top (U : Set P) q)) = (fun q : U => N.ρ (top (U : Set P) q)) :=
      funext fun q => hbdry_eq _ (Or.inr (mem_range_self q))
    rw [hfun]
    exact N.top_regular u (by rw [← hbdry_eq _ (Or.inr (mem_range_self u))]; exact hu)

end ShellChartBall

end Poincare4D.H2N
