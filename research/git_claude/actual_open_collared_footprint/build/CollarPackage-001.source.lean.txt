import ReferenceCaps
import CollarCore

/-!
# CL-ACTUAL-OPEN-COLLARED-FOOTPRINT: the enlarged-radius package and the two actual open tubes (CP2)

**Why the closed comparison is not enough.** The accepted chain calls the generic annular producer with the OLD
closed radii `κ₂, κ₃`, the radii of the `Θ₂`/`Θ₃` faces. Its comparison, and the handle reparametrization `Fh` on
top of it, are asserted ONLY for `‖z‖ ≤ κ₃`, `‖N‖ ≤ κ₂`. At the double rim `‖N‖ = κ₂`, `‖z‖ = κ₃`, the intersection of
the two open tubes just outside that box is therefore not determined. A collar past the rim needs the product seam on
an open margin.

**The original data deliver it** (`kappa_package`).
- The generic annular producer is generic in `κ₂ < r₂`, `κ₃ < r₃`. ONE call at `κ' = (κ + r)/2`, on the SAME tubes,
  meeting and N5, gives the comparison on the strictly larger closed box.
- The handle reparametrization, the measured signed normalization and the caps are taken from THAT SAME package, at
  the rescaled radii `e₃ κ₃/κ₃'` and `e₂ κ₂/κ₂'`.
- Nothing is identified with a different existential call.

**The tubes** (`exists_tubes`). With `λ = min (κ₂'/κ₂) (κ₃'/κ₃) > 1`:
- `α₂ (N, y) = T₂(κ₂ N, Kb⁻¹ y)` and `α₃ (m, w) = A₁(Ts(κ₃ w, (Fh(m, κ₃ w)).1))` are open embeddings of the
  normalized `λ`-balls;
- `κ w = Kb(ξ⁻¹(B₀(e₃ κ₃/κ₃' w)))` and `ρ N = R⁻¹(e₂ κ₂/κ₂' N)` are open embeddings;
- the seam `α₂ N y = α₃ m w ↔ y = κ w ∧ m = ρ N` holds EXACTLY on the enlarged balls.

N5 stays the explicit premise of `kappa_package`.
-/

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
        (A 1 (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = (T₂ (⟨N, hN⟩, y)).val ↔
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
      (A 1 (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = (T₂ (⟨N, hN⟩, y)).val ↔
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


/-! ## The two actual open tubes, from the enlarged package -/

/-- The open normal product, presented with the sphere factor first. -/
def swapBall (r : ℝ) : {q : CellBoundary 3 × E2 // ‖q.2‖ < r} ≃ₜ NormalSphereProduct r where
  toFun q := (⟨q.1.2, q.2⟩, q.1.1)
  invFun p := ⟨(p.2, p.1.1), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem isOpenEmbedding_symm_comp {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    (e : OpenPartialHomeomorph M F) (h : F ≃ₜ F) {U : Set F} (hU : IsOpen U) (hmaps : ∀ x ∈ U, h x ∈ e.target) :
    IsOpenEmbedding (fun x : U => e.symm (h x.val)) := by
  let j : U → e.symm.source := fun x => ⟨h x.val, hmaps x.val x.2⟩
  have hj : IsOpenEmbedding j := by
    exact (IsOpenEmbedding.of_comp_iff j e.symm.open_source.isOpenEmbedding_subtypeVal).mp
      (h.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal)
  exact e.symm.isOpenEmbedding_restrict.comp hj

theorem norm_smul_lt {c lam : ℝ} (hc : 0 < c) {v : E2} (hv : ‖v‖ < lam) : ‖c • v‖ < c * lam := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_lt_mul_of_pos_left hv hc

theorem isOpenEmbedding_scale {c lam r : ℝ} (hc : 0 < c) (h : c * lam ≤ r) :
    IsOpenEmbedding (fun N : ball (0:E2) lam =>
      (⟨c • N.val, (norm_smul_lt hc (mem_ball_zero_iff.mp N.2)).trans_le h⟩ : NormalBall r)) := by
  rw [← IsOpenEmbedding.of_comp_iff _
    (isOpen_lt continuous_norm continuous_const : IsOpen {x : E2 | ‖x‖ < r}).isOpenEmbedding_subtypeVal]
  exact (Homeomorph.smulOfNeZero c hc.ne').isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal

/-- **The two actual open tubes (CP2).** The belt tube `α₂ (N, y) = T₂(κ₂ N, Kb⁻¹ y)` and the attaching tube
`α₃ (m, w) = A₁(Ts(κ₃ w, (Fh(m, κ₃ w)).1))` on the ENLARGED normalized balls `λ = min (κ₂'/κ₂) (κ₃'/κ₃) > 1`, with the
EXACT product seam there: this is the compatibility across the double-rim corner. -/
theorem exists_tubes {X : Type} [TopologicalSpace X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₜ O₂) (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₜ Os)
    (A₁ : X ≃ₜ X) {D : Opens (CellBoundary 3)} (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (B : E2 →L[ℝ] E2)
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
    {κ₂ κ₃ κ₂' κ₃' e₂ e₃ : ℝ} (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (h2a : κ₂ < κ₂') (h2b : κ₂' < r₂)
    (h3a : κ₃ < κ₃') (h3b : κ₃' < r₃) (he₂ : 0 < e₂) (he₃ : 0 < e₃)
    (hF2 : ∀ q, (Fh q).2 = q.2) (hdet : LinearMap.det (B : E2 →ₗ[ℝ] E2) ≠ 0)
    (hBt : ∀ z : E2, ‖z‖ ≤ e₃ → B z ∈ ξ.target) (hRt : closedBall (0:E2) e₂ ⊆ R.target)
    (hinc : ∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
      ‖z‖ ≤ κ₃' → ‖N‖ ≤ κ₂' →
      ((A₁ (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = (T₂ (⟨N, hN⟩, y)).val ↔
        y = ξ.symm (B ((e₃ / κ₃') • z)) ∧ m = (R.symm ((e₂ / κ₂') • N)).val))) :
    ∃ T : TwoTubes X (CellBoundary 3) (CellBoundary 3),
      (∀ (N : E2) (y : CellBoundary 3) (h : ‖κ₂ • N‖ < r₂), T.α₂ N y = (T₂ (⟨κ₂ • N, h⟩, Kb.symm y)).val) ∧
      (∀ (m : CellBoundary 3) (w : E2) (h : ‖κ₃ • w‖ < r₃),
        T.α₃ m w = A₁ (Ts (⟨κ₃ • w, h⟩, (Fh (m, κ₃ • w)).1)).val) ∧
      (∀ w : E2, T.κ w = Kb (ξ.symm (B ((e₃ / κ₃' * κ₃) • w)))) ∧
      (∀ N : E2, T.ρ N = (R.symm ((e₂ / κ₂' * κ₂) • N)).val) := by
  classical
  have hκ₂'0 : 0 < κ₂' := hκ₂.trans h2a
  have hκ₃'0 : 0 < κ₃' := hκ₃.trans h3a
  have h0r : ‖(0:E2)‖ < r₂ := by rw [norm_zero]; linarith
  have h0r3 : ‖(0:E2)‖ < r₃ := by rw [norm_zero]; linarith
  set lam := min (κ₂' / κ₂) (κ₃' / κ₃) with hlam
  have hlam1 : 1 < lam := lt_min ((one_lt_div hκ₂).mpr h2a) ((one_lt_div hκ₃).mpr h3a)
  have hlam2 : κ₂ * lam ≤ κ₂' := by
    calc κ₂ * lam ≤ κ₂ * (κ₂' / κ₂) := mul_le_mul_of_nonneg_left (min_le_left _ _) hκ₂.le
      _ = κ₂' := mul_div_cancel₀ _ hκ₂.ne'
  have hlam3 : κ₃ * lam ≤ κ₃' := by
    calc κ₃ * lam ≤ κ₃ * (κ₃' / κ₃) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ₃.le
      _ = κ₃' := mul_div_cancel₀ _ hκ₃.ne'
  have hN2 : ∀ N : E2, ‖N‖ < lam → ‖κ₂ • N‖ < κ₂' := fun N hN => (norm_smul_lt hκ₂ hN).trans_le hlam2
  have hw3 : ∀ w : E2, ‖w‖ < lam → ‖κ₃ • w‖ < κ₃' := fun w hw => (norm_smul_lt hκ₃ hw).trans_le hlam3
  set c₃ := e₃ / κ₃' * κ₃ with hc₃
  set c₂ := e₂ / κ₂' * κ₂ with hc₂
  have hc₃0 : 0 < c₃ := mul_pos (div_pos he₃ hκ₃'0) hκ₃
  have hc₂0 : 0 < c₂ := mul_pos (div_pos he₂ hκ₂'0) hκ₂
  have hc₃l : c₃ * lam ≤ e₃ := by
    calc c₃ * lam = e₃ / κ₃' * (κ₃ * lam) := by rw [hc₃]; ring
      _ ≤ e₃ / κ₃' * κ₃' := mul_le_mul_of_nonneg_left hlam3 (div_pos he₃ hκ₃'0).le
      _ = e₃ := div_mul_cancel₀ _ hκ₃'0.ne'
  have hc₂l : c₂ * lam ≤ e₂ := by
    calc c₂ * lam = e₂ / κ₂' * (κ₂ * lam) := by rw [hc₂]; ring
      _ ≤ e₂ / κ₂' * κ₂' := mul_le_mul_of_nonneg_left hlam2 (div_pos he₂ hκ₂'0).le
      _ = e₂ := div_mul_cancel₀ _ hκ₂'0.ne'
  -- the four maps
  let α₂ : E2 → CellBoundary 3 → X := fun N y =>
    if h : ‖κ₂ • N‖ < r₂ then (T₂ (⟨κ₂ • N, h⟩, Kb.symm y)).val else (T₂ (⟨0, h0r⟩, Kb.symm y)).val
  let α₃ : CellBoundary 3 → E2 → X := fun m w =>
    if h : ‖κ₃ • w‖ < r₃ then A₁ (Ts (⟨κ₃ • w, h⟩, (Fh (m, κ₃ • w)).1)).val else A₁ (Ts (⟨0, h0r3⟩, m)).val
  let κf : E2 → CellBoundary 3 := fun w => Kb (ξ.symm (B (c₃ • w)))
  let ρf : E2 → CellBoundary 3 := fun N => (R.symm (c₂ • N)).val
  have hα₂ : ∀ (N : E2) (y : CellBoundary 3) (h : ‖κ₂ • N‖ < r₂), α₂ N y = (T₂ (⟨κ₂ • N, h⟩, Kb.symm y)).val :=
    fun N y h => by simp only [α₂, h, ↓reduceDIte]
  have hα₃ : ∀ (m : CellBoundary 3) (w : E2) (h : ‖κ₃ • w‖ < r₃),
      α₃ m w = A₁ (Ts (⟨κ₃ • w, h⟩, (Fh (m, κ₃ • w)).1)).val :=
    fun m w h => by simp only [α₃, h, ↓reduceDIte]
  -- the belt tube is an open embedding
  have emb₂ : IsOpenEmbedding (fun p : ball (0:E2) lam × CellBoundary 3 => α₂ p.1 p.2) := by
    have he := O₂.isOpen.isOpenEmbedding_subtypeVal.comp (T₂.isOpenEmbedding.comp
      ((isOpenEmbedding_scale (r := r₂) hκ₂ (hlam2.trans h2b.le)).prodMap Kb.symm.isOpenEmbedding))
    convert he using 1
    funext p
    exact hα₂ p.1.val p.2 _
  -- the attaching tube is an open embedding
  have emb₃ : IsOpenEmbedding (fun p : CellBoundary 3 × ball (0:E2) lam => α₃ p.1 p.2) := by
    let g₁ : CellBoundary 3 × ball (0:E2) lam → {q : CellBoundary 3 × E2 // ‖q.2‖ < r₃} := fun p =>
      ⟨Fh (p.1, κ₃ • p.2.val), by
        rw [hF2]; exact (hw3 _ (mem_ball_zero_iff.mp p.2.2)).trans h3b⟩
    have hg₁ : IsOpenEmbedding g₁ := by
      rw [← IsOpenEmbedding.of_comp_iff g₁ (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const :
        IsOpen {q : CellBoundary 3 × E2 | ‖q.2‖ < r₃}).isOpenEmbedding_subtypeVal]
      exact Fh.isOpenEmbedding.comp (((Homeomorph.refl (CellBoundary 3)).prodCongr
        (Homeomorph.smulOfNeZero κ₃ hκ₃.ne')).isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal))
    have he := A₁.isOpenEmbedding.comp (Os.isOpen.isOpenEmbedding_subtypeVal.comp
      (Ts.isOpenEmbedding.comp ((swapBall r₃).isOpenEmbedding.comp hg₁)))
    convert he using 1
    funext p
    have hp : ‖κ₃ • p.2.val‖ < r₃ := (hw3 _ (mem_ball_zero_iff.mp p.2.2)).trans h3b
    rw [hα₃ p.1 p.2.val hp]
    have hsw : swapBall r₃ (g₁ p) = (⟨κ₃ • p.2.val, hp⟩, (Fh (p.1, κ₃ • p.2.val)).1) :=
      Prod.ext (Subtype.ext (hF2 _)) rfl
    show _ = A₁ (Ts (swapBall r₃ (g₁ p))).val
    rw [hsw]
  -- the two seam reparametrizations are open embeddings
  have embκ : IsOpenEmbedding (fun w : ball (0:E2) lam => κf w) := by
    let Be : E2 ≃L[ℝ] E2 := (LinearMap.equivOfDetNeZero (B : E2 →ₗ[ℝ] E2) hdet).toContinuousLinearEquiv
    let Hh : E2 ≃ₜ E2 := (Homeomorph.smulOfNeZero c₃ hc₃0.ne').trans Be.toHomeomorph
    have hmaps : ∀ x ∈ ball (0:E2) lam, Hh x ∈ ξ.toOpenPartialHomeomorph.target := fun x hx =>
      hBt _ ((norm_smul_lt hc₃0 (mem_ball_zero_iff.mp hx)).trans_le hc₃l).le
    exact Kb.isOpenEmbedding.comp (isOpenEmbedding_symm_comp ξ.toOpenPartialHomeomorph Hh isOpen_ball hmaps)
  have embρ : IsOpenEmbedding (fun N : ball (0:E2) lam => ρf N) := by
    have hmaps : ∀ x ∈ ball (0:E2) lam, Homeomorph.smulOfNeZero c₂ hc₂0.ne' x ∈ R.toOpenPartialHomeomorph.target :=
      fun x hx => hRt (mem_closedBall_zero_iff.mpr
        ((norm_smul_lt hc₂0 (mem_ball_zero_iff.mp hx)).trans_le hc₂l).le)
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp
      (isOpenEmbedding_symm_comp R.toOpenPartialHomeomorph _ isOpen_ball hmaps)
  -- the EXACT product seam on the enlarged balls
  have seam : ∀ (N w : E2) (y m : CellBoundary 3), ‖N‖ < lam → ‖w‖ < lam →
      (α₂ N y = α₃ m w ↔ y = κf w ∧ m = ρf N) := by
    intro N w y m hN hw
    have hNr : ‖κ₂ • N‖ < r₂ := (hN2 N hN).trans h2b
    have hwr : ‖κ₃ • w‖ < r₃ := (hw3 w hw).trans h3b
    rw [hα₂ N y hNr, hα₃ m w hwr, eq_comm,
      hinc (κ₃ • w) hwr m (κ₂ • N) hNr (Kb.symm y) (hw3 w hw).le (hN2 N hN).le, smul_smul, smul_smul,
      Homeomorph.symm_apply_eq]
  exact ⟨⟨lam, hlam1, α₂, α₃, κf, ρf, emb₂, emb₃, embκ, embρ, fun N w y m => seam N w y m⟩,
    hα₂, hα₃, fun _ => rfl, fun _ => rfl⟩

end Poincare4D.ActualOpenCollaredFootprint
