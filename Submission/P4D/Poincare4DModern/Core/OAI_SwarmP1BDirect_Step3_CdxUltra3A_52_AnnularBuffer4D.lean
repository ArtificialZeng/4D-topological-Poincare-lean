import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_42_RichCutProtection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_34_NormalFitAllRooms4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

section Generic
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Thinning in the normal directions alone clears an entire compact radial
band from a closed obstacle. The core and every scaled collar value remain
exact; no perturbation of the core is used. -/
theorem cdxUltra3A_annulus_normal_thin
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hInj : Injective C.disc.framing)
    (Z : Set M) (hZ : IsClosed Z) (s t : ℝ)
    (hCore : ∀ u : ClosedD2, s ≤ ‖u.1‖ → ‖u.1‖ ≤ t → C.disc.core u ∉ Z)
    (η : ℝ) (hη : 0 < η) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ η ∧
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ p : StandardHandle, C'.disc.framing p =
        C.disc.extMap (euc2ProdToEuc4 (p.1.1,ρ • p.2.1))) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      Injective C'.disc.framing ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | s ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ t}) Z := by
  let A : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1,0)) ''
    {u : ClosedD2 | s ≤ ‖u.1‖ ∧ ‖u.1‖ ≤ t}
  have hAc : IsCompact A :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).inter
      (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.image
      (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMk continuous_const))
  have hA : A ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨u,hu,rfl⟩
    change discCoreMap4D C.disc u.1 ∉ Z
    rw [discCoreMap4D_eq_core]
    exact hCore u hu.1 hu.2
  obtain ⟨δ,hδ0,hδ⟩ := hAc.exists_thickening_subset_open
    (hZ.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hA
  let ρ := min (min 1 η) (δ/2)
  have hρ0 : 0 < ρ := lt_min (lt_min zero_lt_one hη) (half_pos hδ0)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
  obtain ⟨b',C',hExt,hFr,hC,hSub⟩ := sub1BC05A_shrink_normal_smoothCap C hρ0 hρ1
  let q (p : StandardHandle) : StandardHandle := (p.1,
    ⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hρ0.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans
        (by rw [mul_one]; exact hρ1))⟩)
  have hq (p : StandardHandle) : C'.disc.framing p = C.disc.framing (q p) := by
    rw [hFr,← C.disc.extMap_eq]; rfl
  refine ⟨ρ,b',C',hρ0,hρ1,hρη,hExt,hFr,hC,hSub,?_,?_⟩
  · intro p p' hp
    rw [hq,hq] at hp
    have he := hInj hp
    have hFirst : (q p).1 = (q p').1 := congrArg (fun w : StandardHandle => w.1) he
    exact Prod.ext hFirst
      (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) he)))
  · rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩
    rw [hFr]
    apply hδ
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),⟨p.1,hp,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hN := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg hρ0.le] at hN
    exact (hN.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le)).trans_lt hρδ

/-- Any locally finite family of such framed radial bands gives a
closed obstacle, even when there are infinitely many caps. -/
theorem cdxUltra3A_annulus_buffer_closed
    {K : Set M} {A : Type} {b : A → FramedDiskBoundary M K}
    (C : ∀ a, SmoothCap4D (b a)) (s t : A → ℝ)
    (hLf : LocallyFinite fun a => range (C a).disc.framing) :
    IsClosed (⋃ a, (C a).disc.framing ''
      {p : StandardHandle | s a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ t a}) := by
  refine (hLf.subset fun a => image_subset_range _ _).isClosed_iUnion fun a => ?_
  exact (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
      (C a).disc.framing.continuous).isClosed
end Generic

section Rich
variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

/-- The exact retained annuli of the embedded positive caps supply
a new normal-thinned family with a globally closed full-frame buffer.
The buffer is strictly interior to the caps and misses every base
carrier. This lets the moving rooms be chosen off the *whole frame*
of a seam neighborhood rather than only its two-dimensional core. -/
theorem cdxUltra3A_rich_annulus_buffer
    {b : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt}
    (C : ∀ a, SmoothCap4D (b a)) (rs η : CdxUltra3APlusTerm P1 → ℝ)
    (hRs : ∀ a, 1/2 ≤ rs a ∧ rs a < 1)
    (hAnn : ∀ a (p : StandardHandle), rs a ≤ ‖p.1.1‖ →
      (C a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
        (euc2ProdToEuc4 (p.1.1,η a • p.2.1)))
    (hInj : ∀ a, Injective (C a).disc.framing)
    (hPw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing))
    (hLf : LocallyFinite fun a => range (C a).disc.framing) :
    ∃ (ρ : CdxUltra3APlusTerm P1 → ℝ)
      (b' : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt)
      (C' : ∀ a, SmoothCap4D (b' a)),
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a z, (C' a).disc.extMap z = (C a).disc.extMap
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2))) ∧
      (∀ a (p : StandardHandle), rs a ≤ ‖p.1.1‖ →
        (C' a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1,(η a * ρ a) • p.2.1))) ∧
      (∀ a u, (C' a).disc.core u = (C a).disc.core u) ∧
      (∀ a, range (C' a).disc.framing ⊆ range (C a).disc.framing) ∧
      (∀ a, Injective (C' a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (C' a).disc.framing) (range (C' c).disc.framing)) ∧
      LocallyFinite (fun a => range (C' a).disc.framing) ∧
      (let B := ⋃ a, (C' a).disc.framing '' {p : StandardHandle |
          rs a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ (rs a + 1)/2}
       IsClosed B ∧ Disjoint B (⋃ k, (P1.T6₁ k).baseCarrier)) := by
  classical
  let Z := ⋃ k, (P1.T6₁ k).baseCarrier
  have hZ : IsClosed Z :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx)).isClosed_iUnion
      (fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed)
  have hCore (a : CdxUltra3APlusTerm P1) (u : ClosedD2)
      (hs : rs a ≤ ‖u.1‖) (ht : ‖u.1‖ ≤ (rs a+1)/2) : (C a).disc.core u ∉ Z := by
    have hLt : ‖u.1‖ < 1 := by linarith [(hRs a).2]
    have heq : (C a).disc.core u = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
      let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
      have hp : rs a ≤ ‖p.1.1‖ := hs
      change (C a).disc.framing p = _
      calc
        _ = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)) := hAnn a p hp
        _ = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
          change (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u.1,η a • (0 : Euc2))) = _
          rw [smul_zero]
          exact discCoreMap4D_eq_core _ u
    intro hx
    have hx' : (P1.cap7_pos a.1 a.2).disc.disc.core u ∈ Z := heq ▸ hx
    change (P1.cap7_pos a.1 a.2).disc.disc.core u ∈ ⋃ k, (P1.T6₁ k).baseCarrier at hx'
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx'
    exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 u (mem_ball_zero_iff.mpr hLt) k hk
  have hOne (a : CdxUltra3APlusTerm P1) := cdxUltra3A_annulus_normal_thin (C a)
    (hInj a) Z hZ (rs a) ((rs a+1)/2) (hCore a) 1 zero_lt_one
  choose ρ b' C' hρ0 hρ1 _ hExt hFr hC hSub hI hD using hOne
  have hLf' : LocallyFinite fun a => range (C' a).disc.framing := hLf.subset hSub
  refine ⟨ρ,b',C',fun a => ⟨hρ0 a,hρ1 a⟩,hExt,?_,hC,hSub,hI,
    fun a c hn => (hPw hn).mono (hSub a) (hSub c),hLf',?_,?_⟩
  · intro a p hp
    let q : StandardHandle := (p.1,⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hρ0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρ0 a).le).trans
        (by rw [mul_one]; exact hρ1 a))⟩)
    calc
      _ = (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,ρ a • p.2.1)) := hFr a p
      _ = (C a).disc.framing q := (C a).disc.extMap_eq q
      _ = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (q.1.1,η a • q.2.1)) := hAnn a q hp
      _ = _ := by simp only [q,smul_smul]
  · exact cdxUltra3A_annulus_buffer_closed C' rs (fun a => (rs a+1)/2) hLf'
  · exact disjoint_iUnion_left.mpr hD

end Rich
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_annulus_normal_thin
#print axioms Poincare4DModern.Core.cdxUltra3A_annulus_buffer_closed
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_annulus_buffer
