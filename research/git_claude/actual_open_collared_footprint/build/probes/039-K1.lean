import ReferenceCaps
import CollarCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenCollaredFootprint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2)
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualRelativeMarkedNormalCorrection (correctionLaws overlapLaws)
open Poincare4D.ActualSignedBeltDisk (signedBeltDiskLaws)
open Poincare4D.ActualSignedReferencePairNextSpec (referenceCapLaws wholeHandleCapLaws)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

set_option maxHeartbeats 4000000 in
/-- **The enlarged-radius package (CP2, original data).** ONE call of the generic annular producer at strictly
LARGER old radii `κ₂ < κ₂' < r₂`, `κ₃ < κ₃' < r₃` on the SAME tubes. Its comparison covers the OPEN margin
`κ < ‖·‖ ≤ κ'` beyond the closed faces, and the handle reparametrization, signed normalization and caps are taken
from that SAME package at the rescaled radii `e₃ κ₃/κ₃'`, `e₂ κ₂/κ₂'`. N5 stays an explicit premise. -/
theorem kappa_package {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hκ₂r : κ₂ < r₂) (hκ₃r : κ₃ < r₃)
    (ht : MeetTransverseAt (normalSlice O₂ T₂ ⟨0, h0⟩) (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val)
      y₀ m₀ h₀)
    (hU : ∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) :
    ∃ (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
        (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
      (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
      (κ₂' κ₃' e₂ e₃ : ℝ) (A : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (S : Set X)
      (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
      (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
      (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
      (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
      κ₂ < κ₂' ∧ κ₂' < r₂ ∧ κ₃ < κ₃' ∧ κ₃' < r₃ ∧ 0 < e₂ ∧ 0 < e₃ ∧
      A 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => A q.1 q.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => (A q.1).symm q.2) ∧
      IsCompact S ∧ (∀ (t : ℝ) (x : X), x ∉ S → A t x = x ∧ (A t).symm x = x) ∧
      (∀ x ∈ S, x ∈ O₂ ∨ x ∈ Os) ∧
      (∀ q, (Fh q).2 = q.2) ∧
      LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2) ≠ 0 ∧
      (∀ z : E2, ‖z‖ ≤ e₃ → normalBlock Γ 0 z ∈ ξ.target) ∧
      closedBall (0:E2) e₂ ⊆ R.target ∧
      -- the PRODUCT incidence of the two whole tubes on the ENLARGED closed box
      (∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
        ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
        ((A 1 (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = (T₂ (⟨N, hN⟩, y)).val ↔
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
  -- ONE call of the generic annular producer, at the ENLARGED radii (ONE N4d.1/N4d.3 package inside)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    Poincare4D.ActualMarkedAnnularComparison.annularComparisonTarget_holds O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀
      κ₂' κ₃' hκ₂'0 hκ₃'0 h2b h3b ht
  obtain ⟨J, P', V, r₁, ρ, η, H, -, hcl, hN5⟩ := hcorr univ isOpen_univ (mem_univ _)
  -- N5 is USED here as the explicit premise; nothing below produces it
  obtain ⟨e₂, e₃, hov, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃, K₃, A, S, hann⟩ := hN5 hU
  obtain ⟨_, hnat₂, _, hnat₃, _, _, hA0, hAs, hAis, hSdef, hSc, hSfix, _, hcomp, _⟩ := id hann
  obtain ⟨_, _, _, _, hK₂O, _⟩ := id hnat₂
  obtain ⟨_, _, _, _, hK₃O, _⟩ := id hnat₃
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQOs, _, _⟩ := id hlaws
  obtain ⟨_, _, hdet, _, _, _, _, _, hVOs, _, hPV, _⟩ := id hcl
  obtain ⟨he₂, _, _, he₂η, he₃, _, _, he₃η, hall⟩ := id hov
  have hS : ∀ x ∈ S, x ∈ O₂ ∨ x ∈ Os := by
    intro x hx
    rw [hSdef] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (hK₂O hx)
    · exact Or.inr (hQOs hx)
    · exact Or.inr (hVOs (hPV hx))
    · exact Or.inr (hK₃O hx)
  -- the handle reparametrization from the SAME package, at the SAME enlarged radii
  obtain ⟨Fh, _, hrl⟩ := Poincare4D.ActualMarkedAttachingHandleReparam.actualCorrectionHandleReparamTarget_holds
    O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂' κ₃' a b R ξ Ψ c Γ a₁ δ ε J P' V r₁ ρ η H e₂ e₃ hκ₂'0 hκ₃'0 hgerm hcl
    he₂ he₂η he₃ he₃η
  obtain ⟨hF2, _, _, _, hFold, _⟩ := id hrl
  -- the whole `B₀`-disk and the whole `R.target` disk, from the SAME laws
  have hBt : ∀ z : E2, ‖z‖ ≤ e₃ → normalBlock Γ 0 z ∈ ξ.target := by
    intro z hz
    obtain ⟨_, _, _, _, _, _, _, hξt, _⟩ := hall 0 z (by rw [norm_zero]; exact he₂.le) hz
    exact hξt
  have hRt := Poincare4D.ActualSignedReferenceCapProof.overlap_R_target hgerm hcl hov
  -- the rescaled radii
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
  -- the product incidence on the enlarged box
  have hinc : ∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
      ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
      ((A 1 (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = (T₂ (⟨N, hN⟩, y)).val ↔
        y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃') • z)) ∧ m = (R.symm ((e₂ / κ₂') • N)).val) := by
    intro z hz m N hN y hzκ hNκ
    have hc := (hcomp z hz ((Fh (m, z)).1) N hN y hzκ hNκ).2.2.2.2.2
    rw [hc]
    have hold := hFold N z hNκ hzκ
    refine and_congr Iff.rfl ⟨fun hm => ?_, fun hm => ?_⟩
    · have he : Fh (m, z) = Fh ((R.symm ((e₂ / κ₂') • N)).val, z) := by
        rw [hold]; exact Prod.ext hm (hF2 _)
      exact congrArg Prod.fst (Fh.injective he)
    · rw [hm, hold]
  exact ⟨R, ξ, Γ, κ₂', κ₃', e₂, e₃, A, S, Fh, negative, ell, Kb, Eb, Kc₂, Kc₃, Ec₂, Ec₃, h2a, h2b, h3a, h3b,
    he₂, he₃, hA0, hAs, hAis, hSc, hSfix, hS, hF2, hdet, hBt, hRt, hinc, hsb, hcap, hwh⟩

end Poincare4D.ActualOpenCollaredFootprint
