-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusCapControl4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Compact relative clearance for small normal cap offsets

These estimates concern the actual original cap framings, not the
unproved Whitney cancellation/tubing step. In particular, the original
central-intersection certificate controls the possible hits of all
sufficiently small normal slices on any fixed pair of distinct caps.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- If two zero slices avoid coincidences on a closed set of pairs of
base parameters, there is a positive common normal radius excluding all
coincidences above that closed set. The proof is compactness, and needs
no genericity, differentiability or global injectivity. -/
theorem swarm_small_normal_avoid_closed_pairs {M : Type} [MetricSpace M]
    (f g : C(StandardHandle, M)) {D : Set (ClosedD2 × ClosedD2)}
    (hD : IsClosed D)
    (hsep : ∀ x y : ClosedD2, (x,y) ∈ D →
      f (x, ⟨0, mem_closedBall_self zero_le_one⟩) ≠
        g (y, ⟨0, mem_closedBall_self zero_le_one⟩)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : StandardHandle, (p.1,q.1) ∈ D →
      ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε → f p ≠ g q := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S : Set (StandardHandle × StandardHandle) :=
    {z | (z.1.1,z.2.1) ∈ D ∧ f z.1 = g z.2}
  have hS_closed : IsClosed S :=
    (hD.preimage
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).inter
      (isClosed_eq (f.continuous.comp continuous_fst) (g.continuous.comp continuous_snd))
  by_cases hS : S.Nonempty
  · let Φ : StandardHandle × StandardHandle → ℝ := fun z =>
      max ‖(z.1.2 : Euc 2)‖ ‖(z.2.2 : Euc 2)‖
    have hΦ : Continuous Φ :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm.max
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm
    obtain ⟨z, hz, hmin⟩ := hS_closed.isCompact.exists_isMinOn hS hΦ.continuousOn
    have hpos : 0 < Φ z := by
      by_contra! hle
      have hz1 : (z.1.2 : Euc 2) = 0 :=
        norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
      have hz2 : (z.2.2 : Euc 2) = 0 :=
        norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
      have h1 : z.1 = (z.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hz1)
      have h2 : z.2 = (z.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hz2)
      have heq := hz.2
      change f z.1 = g z.2 at heq
      rw [h1, h2] at heq
      exact hsep z.1.1 z.2.1 hz.1 heq
    refine ⟨Φ z, hpos, ?_⟩
    intro p q hpq hp hq heq
    have hle : Φ z ≤ Φ (p,q) := hmin ⟨hpq,heq⟩
    exact (not_lt_of_ge hle) (max_lt hp hq)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p q hpq _ _ heq
    exact hS ⟨(p,q), hpq, heq⟩

/-- Closed-pair localization on a fixed pair of different original cap
labels: all hits of sufficiently small normal slices are central in BOTH
parameter disks. This is unconditional on the exact v4 prepared data. -/
theorem _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarm_small_cap_hits_central
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (k l : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k))
    (j' : PreparedCapIndex (Qv.Q.transverseSurface l))
    (hne : (⟨k,j⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k)) ≠ ⟨l,j'⟩) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : StandardHandle,
      ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε →
      (Qv.capSmooth k j).disc.framing p = (Qv.capSmooth l j').disc.framing q →
      ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 := by
  let D : Set (ClosedD2 × ClosedD2) := {z | 1 / 2 ≤ ‖(z.1 : Euc 2)‖ ∨ 1 / 2 ≤ ‖(z.2 : Euc 2)‖}
  have hD : IsClosed D :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm)
  have hsep : ∀ x y : ClosedD2, (x,y) ∈ D →
      (Qv.capSmooth k j).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ≠
        (Qv.capSmooth l j').disc.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    intro x y hxy heq
    have h := Qv.cap_inter_central k l j j' x y
      (fun h => hne (congrArg (fun z : Σ k : Qv.Q.S.κ,
        PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2 => (⟨z.1,z.2.1⟩ :
          Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k))) h)) heq
    exact hxy.elim (not_le_of_gt h.1) (not_le_of_gt h.2)
  obtain ⟨ε,hε,havoid⟩ := swarm_small_normal_avoid_closed_pairs
    (Qv.capSmooth k j).disc.framing (Qv.capSmooth l j').disc.framing hD hsep
  refine ⟨ε,hε,fun p q hp hq heq => ?_⟩
  exact ⟨lt_of_not_ge (fun h => havoid p q (Or.inl h) hp hq heq),
    lt_of_not_ge (fun h => havoid p q (Or.inr h) hp hq heq)⟩

/-- Off-diagonal coincidences of a locally injective continuous map
form a closed relation. In particular compactness may be used on this
relation without inadvertently including the whole zero-slice diagonal. -/
theorem swarm_isClosed_offdiag_coincidences {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y))
    (hloc : ∀ x : X, ∃ U ∈ 𝓝 x, Set.InjOn f U) :
    IsClosed {z : X × X | z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : f z.1 = f z.2
  · have hzdiag : z.1 = z.2 := by
      by_contra hne
      exact hz ⟨hne,h⟩
    obtain ⟨U,hU,hUinj⟩ := hloc z.1
    have hU' : U ∈ 𝓝 z.2 := hzdiag ▸ hU
    refine Filter.mem_of_superset (prod_mem_nhds hU hU') ?_
    intro w hw hwBad
    exact hwBad.1 (hUinj hw.1 hw.2 hwBad.2)
  · have hop : IsOpen {w : X × X | f w.1 ≠ f w.2} :=
      (isClosed_eq (f.continuous.comp continuous_fst)
        (f.continuous.comp continuous_snd)).isOpen_compl
    exact Filter.mem_of_superset (hop.mem_nhds h) fun w hw hwBad => hw hwBad.2

/-- The same central localization holds for distinct full handle
parameters on ONE original cap, even if their base coordinates agree.
Local injectivity excludes accumulation onto the diagonal. This is the
case needed for both self-intersections of a single parallel core and
intersections between different normal slices of the same cap. -/
theorem _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarm_small_cap_self_hits_central
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : StandardHandle, p ≠ q →
      ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε →
      (Qv.capSmooth k j).disc.framing p = (Qv.capSmooth k j).disc.framing q →
      ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := (Qv.capSmooth k j).disc.framing
  let S : Set (StandardHandle × StandardHandle) :=
    {z | z.1 ≠ z.2 ∧ f z.1 = f z.2} ∩
      {z | 1 / 2 ≤ ‖(z.1.1 : Euc 2)‖ ∨ 1 / 2 ≤ ‖(z.2.1 : Euc 2)‖}
  have hS_closed : IsClosed S :=
    (swarm_isClosed_offdiag_coincidences f (Qv.capSmooth k j).disc.locally_injective).inter
      ((isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).norm).union
        (isClosed_le continuous_const
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm))
  by_cases hS : S.Nonempty
  · let Φ : StandardHandle × StandardHandle → ℝ := fun z =>
      max ‖(z.1.2 : Euc 2)‖ ‖(z.2.2 : Euc 2)‖
    have hΦ : Continuous Φ :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm.max
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm
    obtain ⟨z, hz, hmin⟩ := hS_closed.isCompact.exists_isMinOn hS hΦ.continuousOn
    have hpos : 0 < Φ z := by
      by_contra! hle
      have hz1 : (z.1.2 : Euc 2) = 0 :=
        norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
      have hz2 : (z.2.2 : Euc 2) = 0 :=
        norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
      have h1 : z.1 = (z.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hz1)
      have h2 : z.2 = (z.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hz2)
      have heq := hz.1.2
      change f z.1 = f z.2 at heq
      rw [h1,h2] at heq
      have hne : z.1.1 ≠ z.2.1 := fun h =>
        hz.1.1 (h1.trans ((congrArg (fun u : ClosedD2 =>
          (u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))) h).trans h2.symm))
      have h := Qv.cap_inter_central k k j j z.1.1 z.2.1
        (fun h => hne (congrArg Prod.snd (Sigma.mk.inj_iff.mp h).2.eq)) heq
      exact hz.2.elim (not_le_of_gt h.1) (not_le_of_gt h.2)
    refine ⟨Φ z, hpos, fun p q hne hp hq heq => ?_⟩
    have hav : ¬ (p,q) ∈ S :=
      fun h => (not_lt_of_ge (hmin h)) (max_lt hp hq)
    exact ⟨lt_of_not_ge (fun h => hav ⟨⟨hne, heq⟩, Or.inl h⟩),
      lt_of_not_ge (fun h => hav ⟨⟨hne, heq⟩, Or.inr h⟩)⟩
  · refine ⟨1,zero_lt_one,fun p q hne _ _ heq => ?_⟩
    exact ⟨lt_of_not_ge (fun h => hS ⟨(p,q), ⟨hne,heq⟩, Or.inl h⟩),
      lt_of_not_ge (fun h => hS ⟨(p,q), ⟨hne,heq⟩, Or.inr h⟩)⟩



end SwarmV5

end Poincare4DModern.Core
