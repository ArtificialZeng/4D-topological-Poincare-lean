import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}

/-- Positive tangential and normal bounds simultaneously place every
selected closed puncture block in any prescribed open neighborhood
of its actual core center. No normal-face assumption is used. -/
theorem cdx24P2_exists_localPuncture_open_room
    (k : Qv.Q.S.κ)
    (O : Fin (SwarmV5.swarmS1Choice Qv k).g → Set M)
    (hO : ∀ j, IsOpen (O j))
    (hCtr : ∀ j, (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩) ∈ O j) :
    ∃ (a_min ρ_cap : ℝ) (δ_cap : Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ),
      a_min < 1/2 ∧ 0 < ρ_cap ∧
      (∀ j, 0 < δ_cap j ∧ δ_cap j ≤ (SwarmV5.swarmS1Choice Qv k).radiusMax j) ∧
      ∀ a ρ : ℝ, a_min ≤ a → a < 1/2 → 0 < ρ → ρ ≤ ρ_cap →
        ∀ j (p : StandardHandle), ‖(p.1 : Euc 2) - (SwarmV5.swarmS1Choice Qv k).u j‖ ≤ δ_cap j →
          (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ O j := by
  classical
  let C := SwarmV5.swarmS1Choice Qv k
  let W := Qv.Q.S.whitney k
  let g : Euc 2 × Euc 2 → M := W.extMap ∘ euc2ProdToEuc4
  have hg : Continuous g := W.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hGctr (j : Fin C.g) : g (C.u j,0) ∈ O j := by
    have he : g (C.u j,0) = W.core (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩) :=
      W.extMap_eq (SwarmV5.swarmS1PuncPt Qv ⟨k,j⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    rw [he]
    exact hCtr j
  have hRoom (j : Fin C.g) := Metric.isOpen_iff.mp ((hO j).preimage hg) (C.u j,0) (hGctr j)
  choose e he hE using hRoom
  have hn : (Finset.univ : Finset (Fin C.g)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one C.hg⟩,Finset.mem_univ _⟩
  let b : ℝ := Finset.univ.sup' hn fun j : Fin C.g => ‖C.u j‖ + C.radiusMax j
  have hb : b < 1/2 := (Finset.sup'_lt_iff hn).2 (fun j _ => C.half j)
  let a_min := (b + 1/2) / 2
  let δ_cap (j : Fin C.g) := min (C.radiusMax j) (e j/2)
  let ρ_cap : ℝ := Finset.univ.inf' hn fun j : Fin C.g => e j / 2
  have hρcap : 0 < ρ_cap := (Finset.lt_inf'_iff hn).2 (fun j _ => half_pos (he j))
  refine ⟨a_min,ρ_cap,δ_cap,by dsimp [a_min]; linarith,hρcap,
    fun j => ⟨lt_min (C.radiusMax_pos j) (half_pos (he j)),min_le_left _ _⟩,?_⟩
  intro a ρ ha ha1 hρ hρle j p hp
  have hp1 : ‖(p.1 : Euc 2)‖ < a := by
    have htri := norm_add_le (C.u j) ((p.1 : Euc 2) - C.u j)
    rw [add_comm (C.u j) ((p.1 : Euc 2) - C.u j), sub_add_cancel] at htri
    have hcap := hp.trans (min_le_left (C.radiusMax j) (e j/2))
    have hle : ‖C.u j‖ + C.radiusMax j ≤ b :=
      Finset.le_sup' (fun j => ‖C.u j‖ + C.radiusMax j) (Finset.mem_univ j)
    dsimp [a_min] at ha
    linarith
  have hscale : thinNormalScale ρ (2*a) (2 * ‖(p.1 : Euc 2)‖) = ρ :=
    thinNormalScale_eq_rho (by linarith : 2*a < 1) (by linarith : 2 * ‖(p.1 : Euc 2)‖ ≤ 2*a)
  change W.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1,p.2.1))) ∈ O j
  rw [preparedThinMap_product_eq_v3,hscale]
  change g (p.1.1,ρ • p.2.1) ∈ O j
  apply hE j
  rw [Metric.mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right,max_lt_iff]
  refine ⟨(hp.trans (min_le_right _ _)).trans_lt (half_lt_self (he j)),?_⟩
  rw [norm_smul,Real.norm_of_nonneg hρ.le]
  have hle : ρ ≤ e j / 2 :=
    hρle.trans (Finset.inf'_le (fun j : Fin C.g => e j/2) (Finset.mem_univ j))
  exact ((mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2)).trans hle).trans_lt
    (half_lt_self (he j))

end
#print axioms cdx24P2_exists_localPuncture_open_room
end Poincare4DModern.Core
