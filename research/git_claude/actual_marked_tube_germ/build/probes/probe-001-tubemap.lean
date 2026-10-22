import GermTarget
import Straightening

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeGerm
open DifferentialGeometry.Topology NormalTubeParallelTransversality TransverseSphereIntersections
open ActualSupportedMeridianStraightening
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3 normalBallOpen)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
open DifferentialGeometry.Topology.PartialDiffeomorph (subtypeVal)

example : supportedStraighteningTarget ↔
    ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ) (Os : Opens X)
    (h0 : ‖(0 : E2)‖ < r) (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O T ⟨0, h0⟩ y₀ = σ m₀),
    σ m₀ ∈ Os → ∀ κ : ℝ, 0 < κ →
    MeetTransverseAt (normalSlice O T ⟨0, h0⟩) σ y₀ m₀ h₀ →
    ∃ (hv₀ : σ m₀ ∈ O) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
      (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X),
      straighteningLaws O T σ hσ Os h0 y₀ m₀ κ hv₀ R ξ a b Ψ Q := Iff.rfl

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
    exact ⟨mem_univ _, ⟨(subtypeVal (I := 𝓘(ℝ,E2)) (normalBallOpen r₃) hb).map_source (x := ⟨p.2, h1⟩) (mem_univ _),
      h2, mem_univ _⟩, mem_univ _, mem_univ _⟩

theorem mem_tubeMap_target (x : X) :
    x ∈ (tubeMap Os Ts D R hOs hb hD).target ↔ ∃ hx : x ∈ Os, ∃ hm : (Ts.symm ⟨x, hx⟩).2 ∈ D,
      (⟨(Ts.symm ⟨x, hx⟩).2, hm⟩ : D) ∈ R.source := by
  constructor
  · rintro ⟨⟨⟨hx, -⟩, -, hm, hR⟩, -⟩
    have hx' : x ∈ Os := mem_of_sub_target (I := 𝓡∂ 4) Os hOs x hx
    have e : (subtypeVal (I := 𝓡∂ 4) Os hOs).symm x = ⟨x, hx'⟩ := sub_symm_apply Os hOs x hx'
    change (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ (subtypeVal (I := 𝓘(ℝ,E2)) D hD).target at hm
    change (subtypeVal (I := 𝓘(ℝ,E2)) D hD).symm (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ R.source at hR
    rw [e] at hm hR
    have hm' := mem_of_sub_target (I := 𝓘(ℝ,E2)) D hD _ hm
    refine ⟨hx', hm', ?_⟩
    rwa [sub_symm_apply D hD _ hm'] at hR
  · rintro ⟨hx, hm, hR⟩
    refine ⟨⟨⟨(subtypeVal (I := 𝓡∂ 4) Os hOs).map_source (x := ⟨x, hx⟩) (mem_univ _), mem_univ _⟩, mem_univ _, ?_, ?_⟩,
      mem_univ _⟩
    · change (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ (subtypeVal (I := 𝓘(ℝ,E2)) D hD).target
      rw [sub_symm_apply Os hOs x hx]
      exact (subtypeVal (I := 𝓘(ℝ,E2)) D hD).map_source (x := ⟨_, hm⟩) (mem_univ _)
    · change (subtypeVal (I := 𝓘(ℝ,E2)) D hD).symm (Ts.symm ((subtypeVal (I := 𝓡∂ 4) Os hOs).symm x)).2 ∈ R.source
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
end Poincare4D.ActualMarkedTubeGerm
