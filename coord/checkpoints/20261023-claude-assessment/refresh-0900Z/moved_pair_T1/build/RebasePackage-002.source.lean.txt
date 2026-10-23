import RebaseOverlap
import CollarPackage

/-!
# CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE, L2: the enlarged-radius package of the MOVED attaching tube

`moved_kappa_package` is the moved analogue of `kappa_package` (`actual_open_collared_footprint`). It makes:
- ONE call of the generic N4d.3 producer at the enlarged radii `κ' = (κ + r)/2`, on the SAME original tubes and
  meeting, with the room prescribed inside `Ψ 1 (O)`;
- ONE call of `moved_overlap`, instead of the N5 branch.

The two original radial transports `B₂` (belt tube) and `B₃` (original attaching tube) are N4d.4a constructions,
each called once. The comparison isotopy CONJUGATES the attaching transport by `ψ`:

`A t = (B₂ t)⁻¹ ∘ J t ∘ Ψ t ∘ ψ ∘ B₃ t ∘ ψ⁻¹`.

- It is a genuine jointly continuous level isotopy from the identity, forward and inverse, with ONE compact support
  `K₂ ∪ Q ∪ P ∪ ψ(K₃)`.
- It is NOT smooth, and `ψ` itself is never claimed isotopic to the identity: `A 1 ∘ ψ` moves the moved tube.
- `Fh`, the measured signed normalization and the caps come from the SAME local package at the rescaled radii,
  exactly as in `kappa_package`. Only `R.target ⊇ B̄(e₂)` is re-derived, by the original argument on the identical
  local part of the moved overlap.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualTopologicalPairRebaseProof
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2)
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening Poincare4D.ActualMarkedTubeGerm
open Poincare4D.ActualRelativeMarkedNormalCorrection Poincare4D.ActualMarkedTubeRadiusTransport
open Poincare4D.ActualSignedBeltDisk (signedBeltDiskLaws)
open Poincare4D.ActualSignedReferencePairNextSpec (referenceCapLaws wholeHandleCapLaws)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

set_option maxHeartbeats 4000000 in
/-- **L2, the moved enlarged-radius package.** The SAME original tubes and meeting; the moved singleton for
`ψ ∘ Ts(0, ·)` replaces N5; `ψ = id` on an open `O` about the kept meeting point. -/
theorem moved_kappa_package {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hκ₂r : κ₂ < r₂) (hκ₃r : κ₃ < r₃)
    (ht : MeetTransverseAt (normalSlice O₂ T₂ ⟨0, h0⟩) (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val)
      y₀ m₀ h₀)
    (ψ : X ≃ₜ X) (O : Set X) (hO : IsOpen O) (hxO : (Ts (⟨0, h03⟩, m₀)).val ∈ O) (hψO : ∀ x ∈ O, ψ x = x)
    (hU : ∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = ψ (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) :
    ∃ (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
        (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
      (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
      (κ₂' κ₃' e₂ e₃ : ℝ) (A : ℝ → (X ≃ₜ X)) (S : Set X)
      (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
      (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
      (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
      (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
      κ₂ < κ₂' ∧ κ₂' < r₂ ∧ κ₃ < κ₃' ∧ κ₃' < r₃ ∧ 0 < e₂ ∧ 0 < e₃ ∧
      A 0 = Homeomorph.refl X ∧
      Continuous (fun q : ℝ × X => A q.1 q.2) ∧ Continuous (fun q : ℝ × X => (A q.1).symm q.2) ∧
      IsCompact S ∧ (∀ (t : ℝ) (x : X), x ∉ S → A t x = x ∧ (A t).symm x = x) ∧
      (∀ x ∈ S, x ∈ O₂ ∨ x ∈ Os ∨ ψ.symm x ∈ Os) ∧
      (∀ q, (Fh q).2 = q.2) ∧
      LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2) ≠ 0 ∧
      (∀ z : E2, ‖z‖ ≤ e₃ → normalBlock Γ 0 z ∈ ξ.target) ∧
      closedBall (0:E2) e₂ ⊆ R.target ∧
      -- the PRODUCT incidence of the MOVED attaching tube and the ORIGINAL belt tube on the ENLARGED closed box
      (∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
        ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
        (A 1 (ψ (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val) = (T₂ (⟨N, hN⟩, y)).val ↔
          y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃') • z)) ∧ m = (R.symm ((e₂ / κ₂') • N)).val)) ∧
      signedBeltDiskLaws ξ (normalBlock Γ 0) (e₃ / κ₃' * κ₃) negative ell Kb Eb ∧
      referenceCapLaws _ ξ R ell (e₂ / κ₂' * κ₂) Kc₂ Kc₃ ∧ wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃ := by
  -- the enlarged old radii, strictly inside the tubes
  set κ₂' := (κ₂ + r₂) / 2 with hκ₂'
  set κ₃' := (κ₃ + r₃) / 2 with hκ₃'
  have h2a : κ₂ < κ₂' := by rw [hκ₂']; linarith
  have h2b : κ₂' < r₂ := by rw [hκ₂']; linarith
  have h3a : κ₃ < κ₃' := by rw [hκ₃']; linarith
  have h3b : κ₃' < r₃ := by rw [hκ₃']; linarith
  have hκ₂'0 : 0 < κ₂' := hκ₂.trans h2a
  have hκ₃'0 : 0 < κ₃' := hκ₃.trans h3a
  -- ONE call of the generic N4d.3 producer at the ENLARGED radii (the SAME N4d.1 package inside)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    normalCorrectionTarget_holds O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂' κ₃' hκ₂'0 hκ₃'0 ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hΨ0, hΨs, hΨis, hQc, _, hQOs, hQfix, hbelt, _⟩ :=
    id hlaws
  -- the room is prescribed inside `Ψ 1 (O)`, where `ψ = id`
  have hW₀o : IsOpen {x : X | (Ψ 1).symm x ∈ O} := hO.preimage (Ψ 1).symm.continuous
  have hxW₀ : (Ts (⟨0, h03⟩, m₀)).val ∈ {x : X | (Ψ 1).symm x ∈ O} := by
    show (Ψ 1).symm (Ts (⟨0, h03⟩, m₀)).val ∈ O
    rw [← h₀, (hbelt 1 y₀).2, h₀]
    exact hxO
  obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, -⟩ := hcorr _ hW₀o hxW₀
  obtain ⟨_, _, hdet, _, _, _, _, _, hVOs, hPc, hPV, hJ0, hJs, hJis, hPfix, _⟩ := id hcl
  -- the MOVED overlap replaces the N5 branch
  obtain ⟨e₂, e₃, hov⟩ := moved_overlap O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂' κ₃' hκ₂'0 hκ₃'0 hv₀ R ξ a b Ψ Q c Γ
    a₁ δ J P' V r₁ ρ η H hlaws hcl ψ O hψO (fun x hx => hVW hx) hU
  obtain ⟨he₂, _, he₂κ, he₂η, he₃, _, he₃κ, he₃η, hall⟩ := id hov
  -- the two single-tube radial transports, EACH its own N4d.4a construction on its ORIGINAL tube
  obtain ⟨Rr₂, Φ₂, B₂, K₂, -, hnat₂⟩ := nativeRadiusTransportTarget_holds O₂ T₂ e₂ κ₂' he₂ he₂κ h2b
  obtain ⟨Rr₃, Φ₃, B₃, K₃, -, hnat₃⟩ := nativeRadiusTransportTarget_holds Os Ts e₃ κ₃' he₃ he₃κ h3b
  obtain ⟨hB₂0, hB₂s, hB₂is, hK₂c, hK₂O, _, hK₂fix, _, _, _, _, _, hend₂, _, _⟩ := id hnat₂
  obtain ⟨hB₃0, hB₃s, hB₃is, hK₃c, hK₃O, _, hK₃fix, _, _, _, _, _, hend₃, _, _⟩ := id hnat₃
  -- the ONE comparison isotopy, with the attaching transport CONJUGATED by `ψ`
  let A : ℝ → (X ≃ₜ X) := fun t =>
    ((((ψ.symm.trans (B₃ t).toHomeomorph).trans ψ).trans (Ψ t).toHomeomorph).trans (J t).toHomeomorph).trans
      (B₂ t).symm.toHomeomorph
  have hAf : ∀ (t : ℝ) (x : X), A t x = (B₂ t).symm (J t (Ψ t (ψ (B₃ t (ψ.symm x))))) := fun _ _ => rfl
  have hAi : ∀ (t : ℝ) (x : X),
      (A t).symm x = ψ ((B₃ t).symm (ψ.symm ((Ψ t).symm ((J t).symm (B₂ t x))))) := fun _ _ => rfl
  have hA0 : A 0 = Homeomorph.refl X := by
    refine Homeomorph.ext fun x => ?_
    rw [hAf, hB₃0, hΨ0, hJ0, hB₂0]
    exact ψ.apply_symm_apply x
  have hAs : Continuous (fun q : ℝ × X => A q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × X => B₃ q.1 (ψ.symm q.2)) :=
      hB₃s.continuous.comp (continuous_fst.prodMk (ψ.symm.continuous.comp continuous_snd))
    have h2 : Continuous (fun q : ℝ × X => Ψ q.1 (ψ (B₃ q.1 (ψ.symm q.2)))) :=
      hΨs.continuous.comp (continuous_fst.prodMk (ψ.continuous.comp h1))
    have h3 : Continuous (fun q : ℝ × X => J q.1 (Ψ q.1 (ψ (B₃ q.1 (ψ.symm q.2))))) :=
      hJs.continuous.comp (continuous_fst.prodMk h2)
    exact (hB₂is.continuous.comp (continuous_fst.prodMk h3)).congr fun q => (hAf q.1 q.2).symm
  have hAis : Continuous (fun q : ℝ × X => (A q.1).symm q.2) := by
    have h1 : Continuous (fun q : ℝ × X => (J q.1).symm (B₂ q.1 q.2)) :=
      hJis.continuous.comp (continuous_fst.prodMk hB₂s.continuous)
    have h2 : Continuous (fun q : ℝ × X => ψ.symm ((Ψ q.1).symm ((J q.1).symm (B₂ q.1 q.2)))) :=
      ψ.symm.continuous.comp (hΨis.continuous.comp (continuous_fst.prodMk h1))
    have h3 : Continuous (fun q : ℝ × X => (B₃ q.1).symm (ψ.symm ((Ψ q.1).symm ((J q.1).symm (B₂ q.1 q.2))))) :=
      hB₃is.continuous.comp (continuous_fst.prodMk h2)
    exact (ψ.continuous.comp h3).congr fun q => (hAi q.1 q.2).symm
  -- ONE compact support
  have hSc : IsCompact (((K₂ ∪ Q) ∪ P') ∪ ψ '' K₃) :=
    ((hK₂c.union hQc).union hPc).union (hK₃c.image ψ.continuous)
  have hSfix : ∀ (t : ℝ) (x : X), x ∉ ((K₂ ∪ Q) ∪ P') ∪ ψ '' K₃ → A t x = x ∧ (A t).symm x = x := by
    intro t x hx
    have h₂ : x ∉ K₂ := fun h => hx (Or.inl (Or.inl (Or.inl h)))
    have hq : x ∉ Q := fun h => hx (Or.inl (Or.inl (Or.inr h)))
    have hp : x ∉ P' := fun h => hx (Or.inl (Or.inr h))
    have h₃ : ψ.symm x ∉ K₃ := fun h => hx (Or.inr ⟨ψ.symm x, h, ψ.apply_symm_apply x⟩)
    refine ⟨?_, ?_⟩
    · rw [hAf, (hK₃fix t _ h₃).1, ψ.apply_symm_apply, (hQfix t x hq).1, (hPfix t x hp).1, (hK₂fix t x h₂).2]
    · rw [hAi, (hK₂fix t x h₂).1, (hPfix t x hp).2, (hQfix t x hq).2, (hK₃fix t _ h₃).2, ψ.apply_symm_apply]
  have hS : ∀ x ∈ ((K₂ ∪ Q) ∪ P') ∪ ψ '' K₃, x ∈ O₂ ∨ x ∈ Os ∨ ψ.symm x ∈ Os := by
    intro x hx
    rcases hx with ((hx | hx) | hx) | ⟨k, hk, rfl⟩
    · exact Or.inl (hK₂O hx)
    · exact Or.inr (Or.inl (hQOs hx))
    · exact Or.inr (Or.inl (hVOs (hPV hx)))
    · refine Or.inr (Or.inr ?_)
      rw [ψ.symm_apply_apply]
      exact hK₃O hk
  -- the WHOLE comparison of the MOVED attaching tube against the ORIGINAL belt tube, on the enlarged box
  have hcomp : ∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
      ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
      (A 1 (ψ (Ts (⟨z, hz⟩, m)).val) = (T₂ (⟨N, hN⟩, y)).val ↔
        y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃') • z)) ∧
        m = (R.symm (H.symm ((e₂ / κ₂') • N, (e₃ / κ₃') • z)).1).val) := by
    intro z hz m N hN y hzκ hNκ
    have hz'e : ‖(e₃ / κ₃') • z‖ ≤ e₃ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he₃ hκ₃'0)]
      calc e₃ / κ₃' * ‖z‖ ≤ e₃ / κ₃' * κ₃' := mul_le_mul_of_nonneg_left hzκ (div_pos he₃ hκ₃'0).le
        _ = e₃ := div_mul_cancel₀ _ hκ₃'0.ne'
    have hN'e : ‖(e₂ / κ₂') • N‖ ≤ e₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he₂ hκ₂'0)]
      calc e₂ / κ₂' * ‖N‖ ≤ e₂ / κ₂' * κ₂' := mul_le_mul_of_nonneg_left hNκ (div_pos he₂ hκ₂'0).le
        _ = e₂ := div_mul_cancel₀ _ hκ₂'0.ne'
    obtain ⟨_, _, _, _, _, _, _, _, hiff⟩ := hall _ _ hN'e hz'e
    obtain ⟨h3, hB3e, _⟩ := hend₃ z hz m hzκ
    obtain ⟨h2, hB2e, _⟩ := hend₂ N hN y hNκ
    rw [hAf, ψ.symm_apply_apply, hB3e]
    constructor
    · intro h
      have h' : J 1 (Ψ 1 (ψ (Ts (⟨(e₃ / κ₃') • z, h3⟩, m)).val)) = (T₂ (⟨(e₂ / κ₂') • N, h2⟩, y)).val := by
        rw [← hB2e, ← h, Diffeomorph.apply_symm_apply]
      exact (hiff y m).mp h'.symm
    · intro hc
      have h' : J 1 (Ψ 1 (ψ (Ts (⟨(e₃ / κ₃') • z, h3⟩, m)).val)) = (T₂ (⟨(e₂ / κ₂') • N, h2⟩, y)).val :=
        ((hiff y m).mpr hc).symm
      rw [h', ← hB2e, Diffeomorph.symm_apply_apply]
  -- the handle reparametrization from the SAME local package, at the SAME enlarged radii
  obtain ⟨Fh, _, hrl⟩ := Poincare4D.ActualMarkedAttachingHandleReparam.actualCorrectionHandleReparamTarget_holds
    O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂' κ₃' a b R ξ Ψ c Γ a₁ δ ε J P' V r₁ ρ η H e₂ e₃ hκ₂'0 hκ₃'0 hgerm hcl
    he₂ he₂η he₃ he₃η
  obtain ⟨hF2, _, _, _, hFold, _⟩ := id hrl
  -- the whole `B₀`-disk and the whole `R.target` disk, from the identical LOCAL part of the moved overlap
  have hBt : ∀ z : E2, ‖z‖ ≤ e₃ → normalBlock Γ 0 z ∈ ξ.target := by
    intro z hz
    obtain ⟨_, _, _, _, _, _, _, hξt, _⟩ := hall 0 z (by rw [norm_zero]; exact he₂.le) hz
    exact hξt
  have hRt : closedBall (0:E2) e₂ ⊆ R.target := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _⟩ := id hgerm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hρ0, hρa, _, hη0, _, _, _, hHlaw,
      _, hηH, hηbd, _, hHinv2⟩ := id hcl
    have hH0 : ∀ N : E2, ‖N‖ ≤ η → H.symm (N, 0) = (N, 0) := by
      intro N hN
      have hw : (N, (0 : E2)) ∈ H.target :=
        hηH ⟨mem_closedBall_zero_iff.mpr hN, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hη0.le)⟩
      obtain ⟨_, _, hp2, hp1⟩ := hHinv2 _ hw
      obtain ⟨hpρ, _⟩ := hηbd N 0 hN (by rw [norm_zero]; exact hη0.le)
      have hpe : H.symm (N, 0) = ((H.symm (N, 0)).1, 0) := Prod.ext rfl hp2
      have hcore' := hcore (H.symm (N, 0)).1 (hpρ.trans hρa.le)
      rw [hpe, hcore'] at hp1
      rw [hpe, show (H.symm (N, 0)).1 = N from hp1]
    intro N hN
    have hN' : ‖N‖ ≤ e₂ := mem_closedBall_zero_iff.mp hN
    obtain ⟨_, _, _, _, _, _, hRT, _, _⟩ := hall N 0 hN' (by rw [norm_zero]; exact he₃.le)
    rw [hH0 N (hN'.trans he₂η.le)] at hRT
    exact hRT
  -- the rescaled radii, the measured signed normalization and the caps, as in `kappa_package`
  have he₃' : 0 < e₃ / κ₃' * κ₃ := mul_pos (div_pos he₃ hκ₃'0) hκ₃
  have he₂' : 0 < e₂ / κ₂' * κ₂ := mul_pos (div_pos he₂ hκ₂'0) hκ₂
  have he₃le : e₃ / κ₃' * κ₃ ≤ e₃ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ₃'0]; nlinarith
  have he₂le : e₂ / κ₂' * κ₂ ≤ e₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ₂'0]; nlinarith
  obtain ⟨negative, ell, Kb, Eb, hsb⟩ := Poincare4D.ActualSignedBeltDiskProof.signedBeltDiskTarget_holds ξ
    (normalBlock Γ 0) (e₃ / κ₃' * κ₃) he₃' hdet (fun z hz => hBt z (hz.trans he₃le))
  obtain ⟨_, hell, hellξ, _⟩ := id hsb
  obtain ⟨Kc₂, Kc₃, Ec₂, Ec₃, hcap, hwh⟩ :=
    Poincare4D.ActualSignedReferenceCapProof.originalChartReferenceCapsTarget_holds _ ξ R ell (e₂ / κ₂' * κ₂)
      hell he₂' hellξ ((closedBall_subset_closedBall he₂le).trans hRt)
  -- the product incidence of the MOVED attaching tube on the enlarged box
  have hinc : ∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
      ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
      (A 1 (ψ (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val) = (T₂ (⟨N, hN⟩, y)).val ↔
        y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃') • z)) ∧ m = (R.symm ((e₂ / κ₂') • N)).val) := by
    intro z hz m N hN y hzκ hNκ
    rw [hcomp z hz ((Fh (m, z)).1) N hN y hzκ hNκ]
    have hold := hFold N z hNκ hzκ
    refine and_congr Iff.rfl ⟨fun hm => ?_, fun hm => ?_⟩
    · have he : Fh (m, z) = Fh ((R.symm ((e₂ / κ₂') • N)).val, z) := by
        rw [hold]; exact Prod.ext hm (hF2 _)
      exact congrArg Prod.fst (Fh.injective he)
    · rw [hm, hold]
  exact ⟨R, ξ, Γ, κ₂', κ₃', e₂, e₃, A, ((K₂ ∪ Q) ∪ P') ∪ ψ '' K₃, Fh, negative, ell, Kb, Eb, Kc₂, Kc₃, Ec₂, Ec₃,
    h2a, h2b, h3a, h3b, he₂, he₃, hA0, hAs, hAis, hSc, hSfix, hS, hF2, hdet, hBt, hRt, hinc, hsb, hcap, hwh⟩

end Poincare4D.ActualTopologicalPairRebaseProof
