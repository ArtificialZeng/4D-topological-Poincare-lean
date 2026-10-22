import GermTarget
import Straightening

/-!
# CL-ACTUAL-MARKED-TUBE-GERM (N4d.1): proofs

1. **The tube map.** `tubeMap` is `A(n, z) = Ts(z, m(n))`, `m(n) = (R⁻¹ n).val`, built as a genuine
   `PartialDiffeomorph`: coordinate swap, (normal-ball inclusion)⁻¹ × (`R⁻¹` then the normal-domain inclusion), `Ts`,
   then the `Os` inclusion. Exact laws: `tubeMap_apply`, `mem_tubeMap_source`, `mem_tubeMap_target` and
   `tubeMap_symm_apply`.
2. **The transition.** `transition` is `A`, then `Ψ 1`, then the N4c belt patch on the whole level. Its source,
   target, value and inverse are definitional compositions (`mem_transition_source`, …).
3. **The measured frame** (`measuredFrame`), for ANY partial diffeomorphism of `E2 × E2` fixing the core `(n, 0)` on
   an open disk:
   - differentiating `Γ(n, 0) = (n, 0)` gives `DΓ ∘ inl = inl`, hence the block form;
   - the chain rule on both local inverse identities gives `DΓ ∘ DΓ⁻¹ = id = DΓ⁻¹ ∘ DΓ`;
   - the explicit inverse of `B` is the lower-right block of `DΓ⁻¹`;
   - `det B ≠ 0` by multiplicativity, and the sign of `det B` is constant by the intermediate value theorem on the
     connected disk. No sign is asserted.
4. **Generic N4d.1.** It makes ONE call of the generic N4c producer, so the SAME `R, ξ, a, b, Ψ, Q` are used.
   - Radii come from continuity at `(0, 0)` of `Λ = c ∘ A` and of `q = ξ ∘ meridianGraph`, so that
     `‖N‖ < a` and `‖Y − q N‖ < b`.
   - The EXPORTED N4c straightening law then gives `Ψ t A = T₂(N, ξ⁻¹(Y − t q N))`.
5. **Raw consumer.** It uses the SAME N3 witnesses (`twoCriticalMarkedCompositionTarget_holds`, with MARKING 1 and
   MARKING 2) and the generic N4a producer `cutLevelTubeTarget_holds`, i.e. the SAME `Ts`.
   - The full `Θ₃` readout is re-derived at every normal parameter.
   - The `Θ₂` belt reading comes from MARKING 1 and the literal belt-tube value.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeGerm
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PartialDiffeomorph (subtypeVal)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
open ActualSupportedMeridianStraightening
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-! ## The tube map `A(n, z) = Ts(z, m(n))` -/

/-- The coordinate swap `(n, z) ↦ (z, n)`, from the Euclidean model to the product model. -/
def swapPD : PartialDiffeomorph 𝓘(ℝ, E2 × E2) (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) (E2 × E2) (E2 × E2) ∞ where
  toPartialEquiv := (Equiv.prodComm E2 E2).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    have h : ContMDiff 𝓘(ℝ, E2 × E2) (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) ∞ (fun p : E2 × E2 => (p.2, p.1)) :=
      (ContinuousLinearMap.snd ℝ E2 E2).contMDiff.prodMk (ContinuousLinearMap.fst ℝ E2 E2).contMDiff
    exact h.contMDiffOn
  contMDiffOn_invFun := by
    have h : ContMDiff (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) 𝓘(ℝ, E2 × E2) ∞ (fun p : E2 × E2 => (p.2, p.1)) :=
      contMDiff_snd.prodMk_space contMDiff_fst
    exact h.contMDiffOn

section Tube
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {r₃ : ℝ}
  (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
  (D : Opens (CellBoundary 3)) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
  (hOs : Nonempty Os) (hb : Nonempty (normalBallOpen r₃)) (hD : Nonempty D)

/-- The actual attaching-tube map `A(n, z) = Ts(z, m(n))`, `m(n) = (R⁻¹ n).val`, as a partial diffeomorphism. -/
def tubeMap : PartialDiffeomorph 𝓘(ℝ, E2 × E2) (𝓡∂ 4) (E2 × E2) X ∞ :=
  swapPD.trans ((DifferentialGeometry.Topology.PartialDiffeomorph.prod
      (subtypeVal (normalBallOpen r₃) hb).symm
      (R.symm.trans (subtypeVal D hD))).trans
    (Ts.toPartialDiffeomorph.trans (subtypeVal Os hOs)))

theorem tubeMap_apply (n z : E2) (hz : ‖z‖ < r₃) :
    tubeMap Os Ts D R hOs hb hD (n, z) = (Ts (⟨z, hz⟩, (R.symm n).val)).val := by
  show (Ts ((subtypeVal (I := 𝓘(ℝ,E2)) (normalBallOpen r₃) hb).symm z, (R.symm n).val)).val = _
  rw [sub_symm_apply (normalBallOpen r₃) hb z hz]
  rfl

theorem mem_tubeMap_source (p : E2 × E2) :
    p ∈ (tubeMap Os Ts D R hOs hb hD).source ↔ ‖p.2‖ < r₃ ∧ p.1 ∈ R.target := by
  constructor
  · rintro ⟨-, ⟨h1, h2, -⟩, -⟩
    exact ⟨mem_of_sub_target (I := 𝓘(ℝ,E2)) (normalBallOpen r₃) hb p.2 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_univ _, ⟨(subtypeVal (I := 𝓘(ℝ,E2)) (normalBallOpen r₃) hb).map_source (x := ⟨p.2, h1⟩)
      (mem_univ _), h2, mem_univ _⟩, mem_univ _, mem_univ _⟩

theorem mem_tubeMap_target (x : X) :
    x ∈ (tubeMap Os Ts D R hOs hb hD).target ↔ ∃ hx : x ∈ Os, ∃ hm : (Ts.symm ⟨x, hx⟩).2 ∈ D,
      (⟨(Ts.symm ⟨x, hx⟩).2, hm⟩ : D) ∈ R.source := by
  constructor
  · rintro ⟨⟨⟨hx, -⟩, -, hm, hR⟩, -⟩
    have hx' : x ∈ Os := mem_of_sub_target (I := 𝓡∂ 4) Os hOs x hx
    have e : (subtypeVal (I := 𝓡∂ 4) Os hOs).symm x = ⟨x, hx'⟩ := sub_symm_apply Os hOs x hx'
    change (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ (subtypeVal (I := 𝓘(ℝ,E2)) D hD).target at hm
    change (subtypeVal (I := 𝓘(ℝ,E2)) D hD).symm (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈
      R.source at hR
    rw [e] at hm hR
    have hm' := mem_of_sub_target (I := 𝓘(ℝ,E2)) D hD _ hm
    refine ⟨hx', hm', ?_⟩
    rwa [sub_symm_apply D hD _ hm'] at hR
  · rintro ⟨hx, hm, hR⟩
    refine ⟨⟨⟨(subtypeVal (I := 𝓡∂ 4) Os hOs).map_source (x := ⟨x, hx⟩) (mem_univ _), mem_univ _⟩, mem_univ _,
      ?_, ?_⟩, mem_univ _⟩
    · change (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ (subtypeVal (I := 𝓘(ℝ,E2)) D hD).target
      rw [sub_symm_apply Os hOs x hx]
      exact (subtypeVal (I := 𝓘(ℝ,E2)) D hD).map_source (x := ⟨_, hm⟩) (mem_univ _)
    · change (subtypeVal (I := 𝓘(ℝ,E2)) D hD).symm (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈
        R.source
      rw [sub_symm_apply Os hOs x hx, sub_symm_apply D hD _ hm]
      exact hR

theorem tubeMap_symm_apply (x : X) (hx : x ∈ Os) (hm : (Ts.symm ⟨x, hx⟩).2 ∈ D) :
    (tubeMap Os Ts D R hOs hb hD).symm x = (R ⟨(Ts.symm ⟨x, hx⟩).2, hm⟩, (Ts.symm ⟨x, hx⟩).1.val) := by
  show ((R.symm.trans (subtypeVal D hD)).symm (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2,
    (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).1.val) = _
  rw [sub_symm_apply Os hOs x hx]
  show (R ((subtypeVal (I := 𝓘(ℝ,E2)) D hD).symm _), _) = _
  rw [sub_symm_apply D hD _ hm]
end Tube

/-! ## The transition `Γ = c ∘ Φ ∘ A` -/

section Transition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {r₂ r₃ : ℝ}
  (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
  (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
  (D : Opens (CellBoundary 3)) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
  (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (Φ : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)
  (hOs : Nonempty Os) (hb : Nonempty (normalBallOpen r₃)) (hD : Nonempty D)
  (hO : Nonempty O₂) (hb₂ : Nonempty (normalBallOpen r₂))

/-- The actual tube transition `c ∘ Φ ∘ A`, with `c` the N4c belt patch on the whole level. -/
def transition : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞ :=
  (tubeMap Os Ts D R hOs hb hD).trans (Φ.toPartialDiffeomorph.trans (patch O₂ T₂ ⊤ ξ hO hb₂))

theorem mem_transition_source (p : E2 × E2) :
    p ∈ (transition O₂ T₂ Os Ts D R ξ Φ hOs hb hD hO hb₂).source ↔
      p ∈ (tubeMap Os Ts D R hOs hb hD).source ∧
        Φ (tubeMap Os Ts D R hOs hb hD p) ∈ (patch O₂ T₂ ⊤ ξ hO hb₂).source := by
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, mem_univ _, h2⟩

theorem transition_apply (p : E2 × E2) :
    transition O₂ T₂ Os Ts D R ξ Φ hOs hb hD hO hb₂ p =
      patch O₂ T₂ ⊤ ξ hO hb₂ (Φ (tubeMap Os Ts D R hOs hb hD p)) := rfl

theorem mem_transition_target (w : E2 × E2) :
    w ∈ (transition O₂ T₂ Os Ts D R ξ Φ hOs hb hD hO hb₂).target ↔
      w ∈ (patch O₂ T₂ ⊤ ξ hO hb₂).target ∧
        Φ.symm ((patch O₂ T₂ ⊤ ξ hO hb₂).symm w) ∈ (tubeMap Os Ts D R hOs hb hD).target := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, mem_univ _⟩, h2⟩

theorem transition_symm_apply (w : E2 × E2) :
    (transition O₂ T₂ Os Ts D R ξ Φ hOs hb hD hO hb₂).symm w =
      (tubeMap Os Ts D R hOs hb hD).symm (Φ.symm ((patch O₂ T₂ ⊤ ξ hO hb₂).symm w)) := rfl
end Transition

/-! ## The measured normal frame of a core-fixing partial diffeomorphism -/

section Frame

theorem contDiffOn_pd (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) :
    ContDiffOn ℝ ∞ Γ Γ.source :=
  contMDiffOn_iff_contDiffOn.mp Γ.contMDiffOn_toFun

theorem contDiffOn_pd_symm (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) :
    ContDiffOn ℝ ∞ Γ.symm Γ.target :=
  contMDiffOn_iff_contDiffOn.mp Γ.symm.contMDiffOn_toFun

/-- Differentiating `Φ(n, 0) = (n, 0)` on an open disk: `DΦ(n, 0) ∘ inl = inl`. -/
theorem fderiv_comp_inl_of_fix {a₁ : ℝ} {Φ : E2 × E2 → E2 × E2} {s : Set (E2 × E2)} (hs : IsOpen s)
    (hΦ : ContDiffOn ℝ ∞ Φ s) (hsrc : ∀ n ∈ Metric.ball (0 : E2) a₁, (n, (0 : E2)) ∈ s)
    (hfix : ∀ n ∈ Metric.ball (0 : E2) a₁, Φ (n, 0) = (n, 0)) (n : E2) (hn : n ∈ Metric.ball (0 : E2) a₁) :
    DifferentiableAt ℝ Φ (n, 0) ∧ (fderiv ℝ Φ (n, 0)).comp (ContinuousLinearMap.inl ℝ E2 E2) =
      ContinuousLinearMap.inl ℝ E2 E2 := by
  have hd : DifferentiableAt ℝ Φ (n, 0) :=
    (hΦ.differentiableOn (by simp)).differentiableAt (hs.mem_nhds (hsrc n hn))
  refine ⟨hd, ?_⟩
  have h1 : HasFDerivAt (fun n' : E2 => Φ (n', 0)) ((fderiv ℝ Φ (n, 0)).comp (ContinuousLinearMap.inl ℝ E2 E2)) n :=
    hd.hasFDerivAt.comp n (hasFDerivAt_prodMk_left n (0 : E2))
  have h2 : HasFDerivAt (fun n' : E2 => Φ (n', 0)) (ContinuousLinearMap.inl ℝ E2 E2) n := by
    apply (hasFDerivAt_prodMk_left n (0 : E2)).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hn] with n' hn'
    exact hfix n' hn'
  exact h1.unique h2

/-- The block form of a linear map of `E2 × E2` that restricts to the identity on the first factor. -/
theorem apply_inl_inr (L : E2 × E2 →L[ℝ] E2 × E2)
    (hL : L.comp (ContinuousLinearMap.inl ℝ E2 E2) = ContinuousLinearMap.inl ℝ E2 E2) (u v : E2) :
    L (u, v) = (u + (ContinuousLinearMap.fst ℝ E2 E2).comp (L.comp (ContinuousLinearMap.inr ℝ E2 E2)) v,
      (ContinuousLinearMap.snd ℝ E2 E2).comp (L.comp (ContinuousLinearMap.inr ℝ E2 E2)) v) := by
  have e : ((u, v) : E2 × E2) = (u, 0) + (0, v) := by simp
  have hu : L (u, 0) = (u, 0) := by
    have := congrArg (fun M : E2 →L[ℝ] E2 × E2 => M u) hL
    simpa using this
  rw [e, map_add, hu]
  ext <;> simp

/-- **The measured normal frame** of any C∞ partial diffeomorphism of `E2 × E2` fixing the core on an open disk. -/
theorem measuredFrame (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) {a₁ : ℝ}
    (ha₁ : 0 < a₁) (hsrc : ∀ n ∈ Metric.ball (0 : E2) a₁, (n, (0 : E2)) ∈ Γ.source)
    (hfix : ∀ n ∈ Metric.ball (0 : E2) a₁, Γ (n, 0) = (n, 0)) :
    (∀ n : E2, ‖n‖ < a₁ →
      DifferentiableAt ℝ Γ (n, 0) ∧ DifferentiableAt ℝ Γ.symm (n, 0) ∧
      (fderiv ℝ Γ (n, 0)).comp (fderiv ℝ Γ.symm (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
      (fderiv ℝ Γ.symm (n, 0)).comp (fderiv ℝ Γ (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
      (fderiv ℝ Γ (n, 0)).IsInvertible ∧
      (∀ u v : E2, fderiv ℝ Γ (n, 0) (u, v) = (u + couplingBlock Γ n v, normalBlock Γ n v)) ∧
      (∀ u v : E2, fderiv ℝ Γ.symm (n, 0) (u, v) = (u + couplingBlock Γ.symm n v, normalBlock Γ.symm n v)) ∧
      (normalBlock Γ n).comp (normalBlock Γ.symm n) = ContinuousLinearMap.id ℝ E2 ∧
      (normalBlock Γ.symm n).comp (normalBlock Γ n) = ContinuousLinearMap.id ℝ E2 ∧
      (normalBlock Γ n).IsInvertible ∧
      LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) ≠ 0 ∧
      0 < LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) * LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2)) ∧
    ContDiffOn ℝ ∞ (normalBlock Γ) (Metric.ball (0 : E2) a₁) ∧
    ContDiffOn ℝ ∞ (couplingBlock Γ) (Metric.ball (0 : E2) a₁) := by
  have htgt : ∀ n ∈ Metric.ball (0 : E2) a₁, (n, (0 : E2)) ∈ Γ.target := by
    intro n hn
    have h := Γ.map_source (hsrc n hn)
    rwa [hfix n hn] at h
  have hsfix : ∀ n ∈ Metric.ball (0 : E2) a₁, Γ.symm (n, 0) = (n, 0) := by
    intro n hn
    have h := Γ.left_inv (hsrc n hn)
    rwa [hfix n hn] at h
  -- smoothness of the blocks
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Γ) Γ.source :=
    (contDiffOn_pd Γ).fderiv_of_isOpen Γ.open_source (by simp)
  have hc : ContDiffOn ℝ ∞ (fun n : E2 => fderiv ℝ Γ (n, 0)) (Metric.ball (0 : E2) a₁) :=
    hfd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun n hn => hsrc n hn)
  have hBs : ContDiffOn ℝ ∞ (normalBlock Γ) (Metric.ball (0 : E2) a₁) :=
    contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const)
  have hAs : ContDiffOn ℝ ∞ (couplingBlock Γ) (Metric.ball (0 : E2) a₁) :=
    contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const)
  -- the pointwise frame
  have hpt : ∀ n ∈ Metric.ball (0 : E2) a₁,
      DifferentiableAt ℝ Γ (n, 0) ∧ DifferentiableAt ℝ Γ.symm (n, 0) ∧
      (fderiv ℝ Γ (n, 0)).comp (fderiv ℝ Γ.symm (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
      (fderiv ℝ Γ.symm (n, 0)).comp (fderiv ℝ Γ (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
      (fderiv ℝ Γ (n, 0)).IsInvertible ∧
      (∀ u v : E2, fderiv ℝ Γ (n, 0) (u, v) = (u + couplingBlock Γ n v, normalBlock Γ n v)) ∧
      (∀ u v : E2, fderiv ℝ Γ.symm (n, 0) (u, v) = (u + couplingBlock Γ.symm n v, normalBlock Γ.symm n v)) ∧
      (normalBlock Γ n).comp (normalBlock Γ.symm n) = ContinuousLinearMap.id ℝ E2 ∧
      (normalBlock Γ.symm n).comp (normalBlock Γ n) = ContinuousLinearMap.id ℝ E2 ∧
      (normalBlock Γ n).IsInvertible ∧
      LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) ≠ 0 := by
    intro n hn
    obtain ⟨hd, hDinl⟩ := fderiv_comp_inl_of_fix Γ.open_source (contDiffOn_pd Γ) hsrc hfix n hn
    obtain ⟨hd', hD'inl⟩ := fderiv_comp_inl_of_fix Γ.open_target (contDiffOn_pd_symm Γ) htgt hsfix n hn
    have hc1 : (fderiv ℝ Γ (n, 0)).comp (fderiv ℝ Γ.symm (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) := by
      have hΓ' : HasFDerivAt Γ (fderiv ℝ Γ (n, 0)) (Γ.symm (n, 0)) := by
        rw [hsfix n hn]; exact hd.hasFDerivAt
      have h1 := hΓ'.comp (n, 0) hd'.hasFDerivAt
      have h2 : HasFDerivAt (Γ ∘ Γ.symm) (ContinuousLinearMap.id ℝ (E2 × E2)) (n, 0) := by
        apply (hasFDerivAt_id (n, (0 : E2))).congr_of_eventuallyEq
        filter_upwards [Γ.open_target.mem_nhds (htgt n hn)] with w hw
        exact Γ.right_inv hw
      exact h1.unique h2
    have hc2 : (fderiv ℝ Γ.symm (n, 0)).comp (fderiv ℝ Γ (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) := by
      have hΓ' : HasFDerivAt Γ.symm (fderiv ℝ Γ.symm (n, 0)) (Γ (n, 0)) := by
        rw [hfix n hn]; exact hd'.hasFDerivAt
      have h1 := hΓ'.comp (n, 0) hd.hasFDerivAt
      have h2 : HasFDerivAt (Γ.symm ∘ Γ) (ContinuousLinearMap.id ℝ (E2 × E2)) (n, 0) := by
        apply (hasFDerivAt_id (n, (0 : E2))).congr_of_eventuallyEq
        filter_upwards [Γ.open_source.mem_nhds (hsrc n hn)] with w hw
        exact Γ.left_inv hw
      exact h1.unique h2
    have hblk : ∀ u v : E2, fderiv ℝ Γ (n, 0) (u, v) = (u + couplingBlock Γ n v, normalBlock Γ n v) :=
      apply_inl_inr _ hDinl
    have hblk' : ∀ u v : E2,
        fderiv ℝ Γ.symm (n, 0) (u, v) = (u + couplingBlock Γ.symm n v, normalBlock Γ.symm n v) :=
      apply_inl_inr _ hD'inl
    have hBB' : (normalBlock Γ n).comp (normalBlock Γ.symm n) = ContinuousLinearMap.id ℝ E2 := by
      ext1 v
      have h := congrArg (fun M : E2 × E2 →L[ℝ] E2 × E2 => M (0, v)) hc1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      rw [hblk', hblk] at h
      exact congrArg Prod.snd h
    have hB'B : (normalBlock Γ.symm n).comp (normalBlock Γ n) = ContinuousLinearMap.id ℝ E2 := by
      ext1 v
      have h := congrArg (fun M : E2 × E2 →L[ℝ] E2 × E2 => M (0, v)) hc2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      rw [hblk, hblk'] at h
      exact congrArg Prod.snd h
    have hdet : LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) ≠ 0 := by
      intro h0
      have h := LinearMap.det_comp (normalBlock Γ n : E2 →ₗ[ℝ] E2) (normalBlock Γ.symm n : E2 →ₗ[ℝ] E2)
      have e : (normalBlock Γ n : E2 →ₗ[ℝ] E2) ∘ₗ (normalBlock Γ.symm n : E2 →ₗ[ℝ] E2) = LinearMap.id := by
        ext1 v
        exact congrArg (fun M : E2 →L[ℝ] E2 => M v) hBB'
      rw [e, LinearMap.det_id, h0, zero_mul] at h
      exact one_ne_zero h
    refine ⟨hd, hd', hc1, hc2, ?_, hblk, hblk', hBB', hB'B, ?_, hdet⟩
    · refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ Γ (n, 0)) (fderiv ℝ Γ.symm (n, 0))
        (fun x => congrArg (fun M : E2 × E2 →L[ℝ] E2 × E2 => M x) hc2)
        (fun x => congrArg (fun M : E2 × E2 →L[ℝ] E2 × E2 => M x) hc1), rfl⟩
    · refine ⟨ContinuousLinearEquiv.equivOfInverse (normalBlock Γ n) (normalBlock Γ.symm n)
        (fun x => congrArg (fun M : E2 →L[ℝ] E2 => M x) hB'B)
        (fun x => congrArg (fun M : E2 →L[ℝ] E2 => M x) hBB'), rfl⟩
  refine ⟨?_, hBs, hAs⟩
  intro n hn
  have hn' : n ∈ Metric.ball (0 : E2) a₁ := mem_ball_zero_iff.mpr hn
  have h00 : (0 : E2) ∈ Metric.ball (0 : E2) a₁ := Metric.mem_ball_self ha₁
  obtain ⟨hd, hd', hc1, hc2, hinv, hblk, hblk', hBB', hB'B, hBinv, hdet⟩ := hpt n hn'
  refine ⟨hd, hd', hc1, hc2, hinv, hblk, hblk', hBB', hB'B, hBinv, hdet, ?_⟩
  -- the sign of `det B` is constant on the connected disk
  set f : E2 → ℝ := fun n => LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) with hf
  have hfc : ContinuousOn f (Metric.ball (0 : E2) a₁) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hBs.continuousOn
  have hne : ∀ x ∈ Metric.ball (0 : E2) a₁, f x ≠ 0 := fun x hx => (hpt x hx).2.2.2.2.2.2.2.2.2.2
  have hpc := (convex_ball (0 : E2) a₁).isPreconnected
  show 0 < f n * f 0
  rcases lt_trichotomy (f n) 0 with h | h | h
  · by_contra hle
    have h0 : 0 ≤ f 0 := by nlinarith
    obtain ⟨x, hx, hx0⟩ := hpc.intermediate_value hn' h00 hfc ⟨h.le, h0⟩
    exact hne x hx hx0
  · exact absurd h (hne n hn')
  · by_contra hle
    have h0 : f 0 ≤ 0 := by nlinarith
    obtain ⟨x, hx, hx0⟩ := hpc.intermediate_value h00 hn' hfc ⟨h0, h.le⟩
    exact hne x hx hx0

end Frame

/-! ## N4d.1 (generic) -/

section PD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem pd_symm_apply_apply (Φ : PartialDiffeomorph I J M N ∞) {x : M} (hx : x ∈ Φ.source) :
    Φ.symm (Φ x) = x :=
  Φ.left_inv hx
end PD

open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

theorem markedTubeGermTarget_holds : markedTubeGermTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  have hr₂ : 0 < r₂ := lt_of_le_of_lt (norm_nonneg _) h0
  have hr₃ : 0 < r₃ := lt_of_le_of_lt (norm_nonneg _) h03
  set σ : CellBoundary 3 → X := fun m => (Ts (⟨0, h03⟩, m)).val with hσdef
  set D := normalDomain O₂ σ hσ with hDdef
  -- ONE call of the generic N4c producer: the SAME `R, ξ, a, b, Ψ, Q`
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, hlaws⟩ := supportedStraighteningTarget_holds O₂ T₂ σ hσ Os h0 y₀ m₀ h₀
    (Ts (⟨0, h03⟩, m₀)).property κ₂ hκ₂ ht
  obtain ⟨hsrc, hR, hRa, hrt, hlt, hgraph, hm0, hy0, hsmm, hsmh, hy₀ξ, hξ0, ha0, haκ, har, hb0, hball, hballξ,
    hΨ0, hΨs, hΨis, hQc, hQO, hQOs, hQfix, hbelt, hOpres, hOpres', hstr, hstrσ, hstrv⟩ := id hlaws
  -- the data
  have hOs : Nonempty Os := ⟨Ts (⟨0, h03⟩, m₀)⟩
  have hb : Nonempty (normalBallOpen r₃) := ⟨⟨0, h03⟩⟩
  have hD : Nonempty D := ⟨⟨m₀, hv₀⟩⟩
  have hO : Nonempty O₂ := ⟨⟨σ m₀, hv₀⟩⟩
  have hb₂ : Nonempty (normalBallOpen r₂) := ⟨⟨0, h0⟩⟩
  set c := patch O₂ T₂ ⊤ ξ hO hb₂ with hcdef
  set A := tubeMap Os Ts D R hOs hb hD with hAdef
  set Γ := transition O₂ T₂ Os Ts D R ξ (Ψ 1) hOs hb hD hO hb₂ with hΓdef
  set q : E2 → E2 := fun n => ξ (meridianGraph O₂ T₂ σ hσ R n) with hqdef
  -- the exact patch laws
  have hcsrc : ∀ x : X, x ∈ c.source ↔ ∃ hx : x ∈ O₂, (T₂.symm ⟨x, hx⟩).2 ∈ ξ.source := by
    intro x
    constructor
    · intro h
      obtain ⟨hxO, hξ, -⟩ := patch_source_sub O₂ T₂ ⊤ ξ hO hb₂ x h
      exact ⟨hxO, hξ⟩
    · rintro ⟨hxO, hξ⟩
      exact mem_patch_source O₂ T₂ ⊤ ξ hO hb₂ x hxO hξ trivial
  have hcapp : ∀ (x : X) (hx : x ∈ O₂), (T₂.symm ⟨x, hx⟩).2 ∈ ξ.source →
      c x = ((T₂.symm ⟨x, hx⟩).1.val, ξ (T₂.symm ⟨x, hx⟩).2) :=
    fun x hx _ => patch_apply O₂ T₂ ⊤ ξ hO hb₂ x hx
  have hcsymm : ∀ (N Y : E2) (hN : ‖N‖ < r₂), c.symm (N, Y) = (T₂ (⟨N, hN⟩, ξ.symm Y)).val :=
    fun N Y hN => patch_symm_apply O₂ T₂ ⊤ ξ hO hb₂ N hN Y
  have hcT : ∀ (N : E2) (hN : ‖N‖ < r₂) (w : E2), w ∈ ξ.target →
      (T₂ (⟨N, hN⟩, ξ.symm w)).val ∈ c.source ∧ c (T₂ (⟨N, hN⟩, ξ.symm w)).val = (N, w) := by
    intro N hN w hw
    have hT : T₂.symm ⟨(T₂ (⟨N, hN⟩, ξ.symm w)).val, (T₂ (⟨N, hN⟩, ξ.symm w)).property⟩ =
        (⟨N, hN⟩, ξ.symm w) := T₂.symm_apply_apply _
    have hξs : (T₂.symm ⟨(T₂ (⟨N, hN⟩, ξ.symm w)).val, (T₂ (⟨N, hN⟩, ξ.symm w)).property⟩).2 ∈ ξ.source := by
      rw [hT]; exact ξ.map_target hw
    refine ⟨(hcsrc _).mpr ⟨_, hξs⟩, ?_⟩
    rw [hcapp _ _ hξs, hT]
    exact Prod.ext rfl (ξ.right_inv hw)
  have hctgt : ∀ N Y : E2, (N, Y) ∈ c.target ↔ ‖N‖ < r₂ ∧ Y ∈ ξ.target := by
    intro N Y
    constructor
    · exact patch_target O₂ T₂ ⊤ ξ hO hb₂ N Y
    · rintro ⟨hN, hY⟩
      obtain ⟨h1, h2⟩ := hcT N hN Y hY
      rw [← h2]
      exact c.map_source h1
  -- the exact transition laws
  have hΓsrc : ∀ p : E2 × E2, p ∈ Γ.source ↔ ∃ hz : ‖p.2‖ < r₃, p.1 ∈ R.target ∧
      Ψ 1 (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val ∈ c.source := by
    rintro ⟨n, z⟩
    rw [mem_transition_source, mem_tubeMap_source]
    constructor
    · rintro ⟨⟨hz, hn⟩, h⟩
      refine ⟨hz, hn, ?_⟩
      rwa [tubeMap_apply Os Ts D R hOs hb hD n z hz] at h
    · rintro ⟨hz, hn, h⟩
      refine ⟨⟨hz, hn⟩, ?_⟩
      rwa [tubeMap_apply Os Ts D R hOs hb hD n z hz]
  have hΓapp : ∀ p ∈ Γ.source, ∀ hz : ‖p.2‖ < r₃, Γ p = c (Ψ 1 (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val) ∧
      (Ψ 1).symm (c.symm (Γ p)) = (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val := by
    rintro ⟨n, z⟩ hp hz
    have e : Γ (n, z) = c (Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val) := by
      rw [transition_apply, tubeMap_apply Os Ts D R hOs hb hD n z hz]
    refine ⟨e, ?_⟩
    obtain ⟨_, _, hc⟩ := (hΓsrc (n, z)).mp hp
    have hc' : Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ c.source := hc
    rw [e, pd_symm_apply_apply c hc', Diffeomorph.symm_apply_apply]
  have hΓtgt : ∀ w : E2 × E2, w ∈ Γ.target ↔ w ∈ c.target ∧ ∃ hx : (Ψ 1).symm (c.symm w) ∈ Os,
      ∃ hm : (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2 ∈ D,
      (⟨(Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2, hm⟩ : D) ∈ R.source := by
    intro w
    rw [mem_transition_target, mem_tubeMap_target]
  have hΓsymm : ∀ w ∈ Γ.target, ∀ (hx : (Ψ 1).symm (c.symm w) ∈ Os)
      (hm : (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2 ∈ D),
      Γ.symm w = (R ⟨(Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2, hm⟩,
        (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).1.val) := by
    intro w _ hx hm
    rw [transition_symm_apply, tubeMap_symm_apply Os Ts D R hOs hb hD _ hx hm]
  have hΓsymm2 : ∀ w ∈ Γ.target, ∃ hz : ‖(Γ.symm w).2‖ < r₃, (Γ.symm w).1 ∈ R.target ∧
      (Ts (⟨(Γ.symm w).2, hz⟩, (R.symm (Γ.symm w).1).val)).val = (Ψ 1).symm (c.symm w) := by
    intro w hw
    have hs := Γ.map_target hw
    obtain ⟨hAs, -⟩ := (mem_transition_source _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hs
    obtain ⟨hz, hn⟩ := (mem_tubeMap_source Os Ts D R hOs hb hD _).mp hAs
    refine ⟨hz, hn, ?_⟩
    have hAt : (Ψ 1).symm (c.symm w) ∈ A.target := ((mem_transition_target _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hw).2
    have e2 : Γ.symm w = A.symm ((Ψ 1).symm (c.symm w)) := rfl
    calc (Ts (⟨(Γ.symm w).2, hz⟩, (R.symm (Γ.symm w).1).val)).val = A ((Γ.symm w).1, (Γ.symm w).2) :=
          (tubeMap_apply Os Ts D R hOs hb hD _ _ hz).symm
      _ = A (Γ.symm w) := rfl
      _ = (Ψ 1).symm (c.symm w) := by rw [e2]; exact A.right_inv hAt
  -- continuity at the meeting point: the output radii
  have h0T : (0 : E2) ∈ R.target := hball (Metric.mem_closedBall_self ha0.le)
  have hTx₀ : T₂.symm ⟨σ m₀, hv₀⟩ = (⟨0, h0⟩, y₀) := by
    have he : (⟨σ m₀, hv₀⟩ : O₂) = T₂ (⟨0, h0⟩, y₀) := Subtype.ext h₀.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hσc : σ m₀ ∈ c.source := (hcsrc _).mpr ⟨hv₀, by rw [hTx₀]; exact hy₀ξ⟩
  have hA0 : A (0, 0) = σ m₀ := by
    rw [tubeMap_apply Os Ts D R hOs hb hD 0 0 h03, hm0]
  have hA0s : ((0 : E2), (0 : E2)) ∈ A.source :=
    (mem_tubeMap_source Os Ts D R hOs hb hD _).mpr ⟨h03, h0T⟩
  let Λ := A.trans c
  have hΛ0 : ((0 : E2), (0 : E2)) ∈ Λ.source := ⟨hA0s, by show A (0, 0) ∈ c.source; rw [hA0]; exact hσc⟩
  have hΛv : Λ (0, 0) = (0, 0) := by
    show c (A (0, 0)) = (0, 0)
    rw [hA0, hcapp _ hv₀ (by rw [hTx₀]; exact hy₀ξ), hTx₀]
    exact Prod.ext rfl hξ0
  have hΛc : ContinuousAt Λ (0, 0) :=
    (contMDiffOn_iff_contDiffOn.mp Λ.contMDiffOn_toFun).continuousOn.continuousAt (Λ.open_source.mem_nhds hΛ0)
  have hqc : ContinuousAt q 0 := by
    have h1 : ContinuousAt (meridianGraph O₂ T₂ σ hσ R) 0 :=
      hsmh.continuousOn.continuousAt (R.open_target.mem_nhds h0T)
    have h2 : ContinuousAt ξ (meridianGraph O₂ T₂ σ hσ R 0) :=
      ξ.contMDiffOn_toFun.continuousOn.continuousAt (ξ.open_source.mem_nhds (by rw [hy0]; exact hy₀ξ))
    exact h2.comp h1
  have hq0 : q 0 = 0 := by show ξ (meridianGraph O₂ T₂ σ hσ R 0) = 0; rw [hy0, hξ0]
  have hGc : ContinuousAt (fun p : E2 × E2 => (Λ p).1) (0, 0) := hΛc.fst
  have hFc : ContinuousAt (fun p : E2 × E2 => (Λ p).2 - q (Λ p).1) (0, 0) :=
    hΛc.snd.sub (hqc.comp_of_eq hΛc.fst (by rw [hΛv]))
  obtain ⟨δ₁, hδ₁, hF⟩ := Metric.continuousAt_iff.mp hFc b hb0
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousAt_iff.mp hGc a ha0
  obtain ⟨δ₃, hδ₃, hΛball⟩ := Metric.isOpen_iff.mp Λ.open_source (0, 0) hΛ0
  set ρ := min δ₁ (min δ₂ δ₃) with hρ
  have hρ0 : 0 < ρ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  set a₁ := min (ρ/2) (a/2) with ha₁
  set δ := min (ρ/2) (min (κ₃/2) (r₃/2)) with hδ
  have ha₁0 : 0 < a₁ := lt_min (by positivity) (by positivity)
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₁a : a₁ < a := (min_le_right _ _).trans_lt (by linarith)
  have hδκ : δ < κ₃ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδr : δ < r₃ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hnear : ∀ n z : E2, ‖n‖ ≤ a₁ → ‖z‖ ≤ δ →
      dist (n, z) (0, 0) < δ₁ ∧ dist (n, z) (0, 0) < δ₂ ∧ dist (n, z) (0, 0) < δ₃ := by
    intro n z hn hz
    have h1 : ‖n‖ ≤ ρ/2 := hn.trans (min_le_left _ _)
    have h2 : ‖z‖ ≤ ρ/2 := hz.trans (min_le_left _ _)
    have hd : dist (n, z) ((0 : E2), (0 : E2)) ≤ ρ/2 := by
      rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]; exact max_le h1 h2
    refine ⟨?_, ?_, ?_⟩
    · exact hd.trans_lt (by have := min_le_left δ₁ (min δ₂ δ₃); linarith)
    · exact hd.trans_lt (by have := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃); linarith)
    · exact hd.trans_lt (by have := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃); linarith)
  -- (4) the all-time supported-shear readout
  have htrack : ∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a₁ → ‖z‖ ≤ δ → t ∈ Icc (0:ℝ) 1 →
      ∃ (hz : ‖z‖ < r₃) (hA : (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ O₂),
        n ∈ R.target ∧ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 ∈ ξ.source ∧
        ‖(T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val‖ ≤ a ∧
        ‖ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
          ξ (meridianGraph O₂ T₂ σ hσ R (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val)‖ ≤ b ∧
        Ψ t (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ c.source ∧
        c (Ψ t (Ts (⟨z, hz⟩, (R.symm n).val)).val) =
          ((T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val,
            ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
            t • ξ (meridianGraph O₂ T₂ σ hσ R (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val)) ∧
        Γ (n, z) = ((T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val,
            ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
            ξ (meridianGraph O₂ T₂ σ hσ R (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val)) := by
    intro n z t hn hz ht
    obtain ⟨hd1, hd2, hd3⟩ := hnear n z hn hz
    obtain ⟨hAs, hAc⟩ := hΛball hd3
    obtain ⟨hzr, hnR⟩ := (mem_tubeMap_source Os Ts D R hOs hb hD _).mp hAs
    have hAc' : (Ts (⟨z, hzr⟩, (R.symm n).val)).val ∈ c.source := by
      have h2 : A (n, z) ∈ c.source := hAc
      rwa [tubeMap_apply Os Ts D R hOs hb hD n z hzr] at h2
    obtain ⟨hA, hξA⟩ := (hcsrc _).mp hAc'
    set x := (Ts (⟨z, hzr⟩, (R.symm n).val)).val with hx
    set N := (T₂.symm ⟨x, hA⟩).1.val with hN
    set Y := ξ (T₂.symm ⟨x, hA⟩).2 with hY
    have hNr : ‖N‖ < r₂ := (T₂.symm ⟨x, hA⟩).1.property
    have hΛnz : Λ (n, z) = (N, Y) := by
      show c (A (n, z)) = _
      rw [tubeMap_apply Os Ts D R hOs hb hD n z hzr, hcapp _ hA hξA]
    have hNa : ‖N‖ < a := by
      have h := hG hd2
      simp only [hΛnz, hΛv, dist_zero_right] at h
      exact h
    have hYb : ‖Y - q N‖ < b := by
      have h := hF hd1
      simp only [hΛnz, hΛv, hq0, sub_zero, dist_zero_right] at h
      exact h
    have hxT : x = (T₂ (⟨N, hNr⟩, ξ.symm Y)).val := by
      rw [← hcsymm N Y hNr, ← hcapp _ hA hξA]
      exact (c.left_inv hAc').symm
    obtain ⟨-, hmemt, hΨt, -⟩ := hstr N (Y - q N) t hNa.le hYb.le ht hNr
    have e1 : ξ (meridianGraph O₂ T₂ σ hσ R N) + (Y - q N) = Y := by
      show q N + (Y - q N) = Y; abel
    have e2 : (1 - t) • ξ (meridianGraph O₂ T₂ σ hσ R N) + (Y - q N) = Y - t • q N := by
      show (1 - t) • q N + (Y - q N) = Y - t • q N
      rw [sub_smul, one_smul]; abel
    rw [e1, e2] at hΨt
    rw [e2] at hmemt
    have hΨx : Ψ t x = (T₂ (⟨N, hNr⟩, ξ.symm (Y - t • q N))).val := by rw [hxT]; exact hΨt
    obtain ⟨hcs, hcv⟩ := hcT N hNr _ hmemt
    have hΓnz : Γ (n, z) = (N, Y - q N) := by
      have hmemt1 := (hstr N (Y - q N) 1 hNa.le hYb.le ⟨zero_le_one, le_rfl⟩ hNr).2.1
      have hΨt1 := (hstr N (Y - q N) 1 hNa.le hYb.le ⟨zero_le_one, le_rfl⟩ hNr).2.2.1
      have e3 : (1 - 1 : ℝ) • ξ (meridianGraph O₂ T₂ σ hσ R N) + (Y - q N) = Y - q N := by
        rw [sub_self, zero_smul, zero_add]
      rw [e1, e3] at hΨt1
      rw [e3] at hmemt1
      rw [transition_apply, tubeMap_apply Os Ts D R hOs hb hD n z hzr]
      show c (Ψ 1 x) = _
      rw [hxT, hΨt1]
      exact (hcT N hNr _ hmemt1).2
    refine ⟨hzr, hA, hnR, hξA, hNa.le, hYb.le, ?_, ?_, hΓnz⟩
    · rw [hΨx]; exact hcs
    · rw [hΨx]; exact hcv
  -- (1) the closed output product lies in the source
  have hprod : Metric.closedBall (0 : E2) a₁ ×ˢ Metric.closedBall (0 : E2) δ ⊆ Γ.source := by
    rintro ⟨n, z⟩ ⟨hn, hz⟩
    rw [mem_closedBall_zero_iff] at hn hz
    obtain ⟨hzr, -, hnR, -, -, -, hcs, -, -⟩ := htrack n z 1 hn hz ⟨zero_le_one, le_rfl⟩
    exact (hΓsrc (n, z)).mpr ⟨hzr, hnR, hcs⟩
  -- (5) the horizontal core is fixed
  have hcore : ∀ n : E2, ‖n‖ ≤ a₁ → Γ (n, 0) = (n, 0) := by
    intro n hn
    obtain ⟨hzr, hA, hnR, -, -, -, -, -, hΓn⟩ := htrack n 0 1 hn (by rw [norm_zero]; exact hδ0.le)
      ⟨zero_le_one, le_rfl⟩
    have hnr : ‖n‖ < r₂ := hn.trans_lt (ha₁a.trans har)
    have hg := hgraph n hnR hnr
    have e : T₂.symm ⟨(Ts (⟨0, hzr⟩, (R.symm n).val)).val, hA⟩ = (⟨n, hnr⟩, meridianGraph O₂ T₂ σ hσ R n) := by
      have he : (⟨(Ts (⟨0, hzr⟩, (R.symm n).val)).val, hA⟩ : O₂) = T₂ (⟨n, hnr⟩, meridianGraph O₂ T₂ σ hσ R n) :=
        Subtype.ext hg.symm
      rw [he, Diffeomorph.symm_apply_apply]
    rw [hΓn, e]
    exact Prod.ext rfl (sub_self _)
  -- the target ball
  have h00 : ((0 : E2), (0 : E2)) ∈ Γ.source :=
    hprod ⟨Metric.mem_closedBall_self ha₁0.le, Metric.mem_closedBall_self hδ0.le⟩
  have h00t : ((0 : E2), (0 : E2)) ∈ Γ.target := by
    have h := Γ.map_source h00
    rwa [hcore 0 (by rw [norm_zero]; exact ha₁0.le)] at h
  obtain ⟨ε₀, hε₀, hεball⟩ := Metric.isOpen_iff.mp Γ.open_target (0, 0) h00t
  have hεsub : Metric.closedBall ((0 : E2 × E2)) (ε₀/2) ⊆ Γ.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀)).trans (by rw [← Prod.zero_eq_mk] at hεball; exact hεball)
  -- (6) the measured normal frame
  have hframe := measuredFrame Γ ha₁0
    (fun n hn => hprod ⟨Metric.ball_subset_closedBall hn, Metric.mem_closedBall_self hδ0.le⟩)
    (fun n hn => hcore n (mem_ball_zero_iff.mp hn).le)
  obtain ⟨hfr, hBs, hAs⟩ := hframe
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε₀/2, hlaws, ha₁0, ha₁a, ha₁a.trans haκ, hδ0, hδκ, hδr,
    half_pos hε₀, hprod, hεsub, hcsrc, hcapp, hctgt, hcsymm, hΓsrc, hΓapp, hΓtgt, hΓsymm, hΓsymm2,
    fun p hp => ⟨Γ.map_source hp, Γ.left_inv hp⟩, fun w hw => ⟨Γ.map_target hw, Γ.right_inv hw⟩,
    contDiffOn_pd Γ, contDiffOn_pd_symm Γ, htrack, hcore, hfr, hBs, hAs, ?_⟩
  -- (7) the straightened ORIGINAL tube point
  intro n z hn hz
  obtain ⟨hzr, -, -, -, -, -, hcs, -, -⟩ := htrack n z 1 hn hz ⟨zero_le_one, le_rfl⟩
  have hp : (n, z) ∈ Γ.source := hprod ⟨mem_closedBall_zero_iff.mpr hn, mem_closedBall_zero_iff.mpr hz⟩
  obtain ⟨hΓe0, -⟩ := hΓapp (n, z) hp hzr
  have hΓe : Γ (n, z) = c (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val) := hΓe0
  have hct : Γ (n, z) ∈ c.target := by rw [hΓe]; exact c.map_source hcs
  have hct' : ((Γ (n, z)).1, (Γ (n, z)).2) ∈ c.target := hct
  obtain ⟨hN, -⟩ := (hctgt _ _).mp hct'
  have e : Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val = (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val := by
    rw [← hcsymm _ _ hN]
    show _ = c.symm (Γ (n, z))
    rw [hΓe, pd_symm_apply_apply c hcs]
  exact ⟨hzr, hN, e, diffeo_symm_eq_of (Ψ 1) e⟩

/-! ## N4d.1 raw consumer on the SAME original N3/N4a witnesses -/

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

/-- **N4d.1 PROVED (raw consumer).** -/
theorem markedTubeGermRawTarget_holds :
    markedTubeGermRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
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
  -- ONE call of the generic N4d.1 producer (which makes ONE call of the generic N4c producer)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm⟩ :=
    markedTubeGermTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
      Os Ts h02 h0 hσ y₀ m₀ h₀ _ _ hκ₂0 hκ₃0 ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_, ?_⟩
  · -- both physical ends are fixed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQOs, hQfix, _⟩ := hlaws
    intro t x hx
    apply hQfix
    intro hxQ
    have he := hOsends x (hQOs hxQ)
    rcases hx with h | h
    · exact he.1 h
    · exact he.2 h
  · -- BOTH original markings through the actual transition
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
end Raw

end Poincare4D.ActualMarkedTubeGerm

#print axioms Poincare4D.ActualMarkedTubeGerm.markedTubeGermTarget_holds
#print axioms Poincare4D.ActualMarkedTubeGerm.markedTubeGermRawTarget_holds
