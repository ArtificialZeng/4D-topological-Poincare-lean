-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Signs4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Caps4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Genuine signs of sufficiently small parallel cap offsets

The closed coincidence relation is taken in the full handles. In the
self-cap case local injectivity removes the handle diagonal before
compactness is used. This file transports local transverse signs to
all sufficiently small normal slices, without treating the
normal-offset change as a mere reparametrization of a core.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Pair

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any closed relation of actual handle coincidences whose zero-normal
pairs are transverse admits a common positive normal threshold. Every
coincidence below that threshold has the genuine sign of an original
zero-normal coincidence. The distinction between the two labels and
the off-diagonal case is carried by the relation, not by an assumption of
global injectivity of either framing. -/
theorem swarm_small_normal_pair_sign_localization
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    {R : Set (StandardHandle × StandardHandle)}
    (hR : IsClosed R)
    (hhit : ∀ p ∈ R, D.framing p.1 = E.framing p.2)
    (htr : ∀ p ∈ R, (p.1.2 : Euc 2) = 0 → (p.2.2 : Euc 2) = 0 →
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.2.1.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ R, ‖(p.1.2 : Euc 2)‖ < ε → ‖(p.2.2 : Euc 2)‖ < ε →
      ∃ q ∈ R, (q.1.2 : Euc 2) = 0 ∧ (q.2.2 : Euc 2) = 0 ∧
        manifoldTransverseSign4D orient
          (fun x => D.extMap (euc2ProdToEuc4 (x, p.1.2.1)))
          (fun y => E.extMap (euc2ProdToEuc4 (y, p.2.2.1))) p.1.1.1 p.2.1.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) q.1.1.1 q.2.1.1 := by
  classical
  let Z := {q : StandardHandle × StandardHandle | q ∈ R ∧ (q.1.2 : Euc 2) = 0 ∧ (q.2.2 : Euc 2) = 0}
  have hs (q : Z) : ∃ a e : ℝ, 0 < a ∧ 0 < e ∧
      ∀ p ∈ R, dist (p.1.1 : Euc 2) q.1.1.1.1 < a →
        dist (p.2.1 : Euc 2) q.1.2.1.1 < a →
        ‖(p.1.2 : Euc 2)‖ < e → ‖(p.2.2 : Euc 2)‖ < e →
        manifoldTransverseSign4D orient
          (fun x => D.extMap (euc2ProdToEuc4 (x, p.1.2.1)))
          (fun y => E.extMap (euc2ProdToEuc4 (y, p.2.2.1))) p.1.1.1 p.2.1.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) q.1.1.1.1 q.1.2.1.1 := by
    have hq := hhit q.1 q.2.1
    have hqeq : discCoreMap4D D q.1.1.1.1 = discCoreMap4D E q.1.2.1.1 := by
      rw [← D.extMap_eq q.1.1, ← E.extMap_eq q.1.2] at hq
      simpa [handleToEuc4, discCoreMap4D, q.2.2.1, q.2.2.2] using hq
    have hn := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqeq).mpr
      (htr q.1 q.2.1 q.2.2.1 q.2.2.2)
    obtain ⟨a,e,ha,he,hst⟩ := local_manifold_transverse_stability_normal_pert orient
      orient.chartSign_locallyConstant D.contMDiff_extMap E.contMDiff_extMap hqeq hn
    refine ⟨a,e,ha,he,?_⟩
    intro p hp hpa hpb hp1 hp2
    obtain ⟨z,_,_,_,hsign,huniq⟩ := hst (fun _ => p.1.2.1) (fun _ => p.2.2.1)
      contDiff_const contDiff_const
      (fun _ _ => ⟨hp1, by simpa using he⟩) (fun _ _ => ⟨hp2, by simpa using he⟩)
    have hpeq : D.extMap (euc2ProdToEuc4 (p.1.1.1,p.1.2.1)) =
        E.extMap (euc2ProdToEuc4 (p.2.1.1,p.2.2.1)) := by
      have h := hhit p hp
      rw [← D.extMap_eq p.1, ← E.extMap_eq p.2] at h
      exact h
    have hz := huniq (p.1.1.1,p.2.1.1) hpa.le hpb.le hpeq
    rw [← hz] at hsign
    exact hsign
  choose a e ha he hs using hs
  let U (q : Z) : Set (StandardHandle × StandardHandle) :=
    {p | dist (p.1.1 : Euc 2) q.1.1.1.1 < a q ∧
      dist (p.2.1 : Euc 2) q.1.2.1.1 < a q ∧
      ‖(p.1.2 : Euc 2)‖ < e q ∧ ‖(p.2.2 : Euc 2)‖ < e q}
  have hU (q : Z) : IsOpen (U q) := by
    exact (isOpen_lt ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).dist continuous_const)
      continuous_const).inter
      ((isOpen_lt ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).dist continuous_const)
        continuous_const).inter
        ((isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm continuous_const).inter
          (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm continuous_const)))
  have hcover : Z ⊆ ⋃ q : Z, U q := by
    intro q hq
    refine mem_iUnion.mpr ⟨⟨q,hq⟩,?_⟩
    simp only [U, mem_ofPred_eq, dist_self, hq.2.1, hq.2.2, norm_zero]
    exact ⟨ha _,ha _,he _,he _⟩
  obtain ⟨ε,hε,havoid⟩ := swarm_closed_bad_pair_normal_bound
    (hR.sdiff (isOpen_iUnion hU))
    (by
      intro p hp
      by_contra! hn
      exact hp.2 (hcover ⟨hp.1,hn.1,hn.2⟩))
  refine ⟨ε,hε,?_⟩
  intro p hp hn₁ hn₂
  have hu : p ∈ ⋃ q : Z, U q := by
    by_contra hn
    exact havoid p.1 p.2 hn₁ hn₂ ⟨hp,hn⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hu
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,hs q p hp hq.1 hq.2.1 hq.2.2.1 hq.2.2.2⟩

end Pair

section V4

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
variable (Qv : P1APreparedStage3Output_v5 η P)

/-- Simultaneous sign localization for every actual normal slice of the
locally finite prepared cap family. For equal labels only distinct full
handle parameters are considered. No sign is assigned to a diagonal
coincidence. -/
theorem swarm_v4_simultaneous_cap_offset_signs :
    ∃ ε : SwarmV4CapLabel Qv → ℝ, (∀ i, 0 < ε i) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (p q : StandardHandle),
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < ε i → ‖(q.2 : Euc 2)‖ < ε j →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ∃ x y : ClosedD2, (i,x) ≠ (j,y) ∧
          (Qv.capSmooth i.1 i.2).disc.core x = (Qv.capSmooth j.1 j.2).disc.core y ∧
          manifoldTransverseSign4D P.orient
            (fun u => (Qv.capSmooth i.1 i.2).disc.extMap (euc2ProdToEuc4 (u,p.2.1)))
            (fun v => (Qv.capSmooth j.1 j.2).disc.extMap (euc2ProdToEuc4 (v,q.2.1)))
            p.1.1 q.1.1 =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (Qv.capSmooth i.1 i.2).disc)
            (discCoreMap4D (Qv.capSmooth j.1 j.2).disc) x.1 y.1 := by
  classical
  have hpair (i j : SwarmV4CapLabel Qv) :
      ∃ d : ℝ, 0 < d ∧ ∀ p q : StandardHandle,
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < d → ‖(q.2 : Euc 2)‖ < d →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ∃ x y : ClosedD2, (i,x) ≠ (j,y) ∧
          (Qv.capSmooth i.1 i.2).disc.core x = (Qv.capSmooth j.1 j.2).disc.core y ∧
          manifoldTransverseSign4D P.orient
            (fun u => (Qv.capSmooth i.1 i.2).disc.extMap (euc2ProdToEuc4 (u,p.2.1)))
            (fun v => (Qv.capSmooth j.1 j.2).disc.extMap (euc2ProdToEuc4 (v,q.2.1)))
            p.1.1 q.1.1 =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (Qv.capSmooth i.1 i.2).disc)
            (discCoreMap4D (Qv.capSmooth j.1 j.2).disc) x.1 y.1 := by
    let R : Set (StandardHandle × StandardHandle) :=
      {z | (i,z.1) ≠ (j,z.2) ∧ swarmV4CapMap Qv i z.1 = swarmV4CapMap Qv j z.2}
    have hR : IsClosed R := by
      by_cases h : i = j
      · subst j
        have hR_eq : R = {z | z.1 ≠ z.2 ∧ swarmV4CapMap Qv i z.1 = swarmV4CapMap Qv i z.2} := by
          ext z
          simp [R]
        rw [hR_eq]
        exact swarm_isClosed_offdiag_coincidences _ (Qv.capSmooth i.1 i.2).disc.locally_injective
      · have hR_eq : R = {z | swarmV4CapMap Qv i z.1 = swarmV4CapMap Qv j z.2} := by
          ext z
          simp [R,h]
        rw [hR_eq]
        exact isClosed_eq ((swarmV4CapMap Qv i).continuous.comp continuous_fst)
          ((swarmV4CapMap Qv j).continuous.comp continuous_snd)
    have hneq (z : R) (a : (z.1.1.2 : Euc 2) = 0) (b : (z.1.2.2 : Euc 2) = 0) :
        (i,z.1.1.1) ≠ (j,z.1.2.1) := by
      intro h
      apply z.2.1
      have h1 : i = j := congrArg Prod.fst h
      have h2 : z.1.1.1 = z.1.2.1 := congrArg Prod.snd h
      exact Prod.ext h1 (Prod.ext h2 (Subtype.ext (a.trans b.symm)))
    have htr (z : R) (a : (z.1.1.2 : Euc 2) = 0) (b : (z.1.2.2 : Euc 2) = 0) :
        IsManifoldTransverseAt 4
          (discCoreMap4D (Qv.capSmooth i.1 i.2).disc)
          (discCoreMap4D (Qv.capSmooth j.1 j.2).disc) z.1.1.1.1 z.1.2.1.1 := by
      apply Qv.cap_transverse
      intro h
      apply hneq z a b
      exact congrArg (fun w : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2 =>
        ((⟨w.1,w.2.1⟩ : SwarmV4CapLabel Qv), w.2.2)) h
    obtain ⟨d,hd,hloc⟩ := swarm_small_normal_pair_sign_localization P.orient
      (Qv.capSmooth i.1 i.2).disc (Qv.capSmooth j.1 j.2).disc hR
      (fun z hz => hz.2) (fun z hz a b => htr ⟨z,hz⟩ a b)
    refine ⟨d,hd,?_⟩
    intro p q hne hp hq hhit
    obtain ⟨z,hz,ha,hb,hs⟩ := hloc (p,q) ⟨hne,hhit⟩ hp hq
    refine ⟨z.1.1,z.2.1,hneq ⟨z,hz⟩ ha hb,?_,hs⟩
    have h1 : z.1.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext ha
    have h2 : z.2.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hb
    have h := hz.2
    change (Qv.capSmooth i.1 i.2).disc.framing z.1 =
      (Qv.capSmooth j.1 j.2).disc.framing z.2 at h
    rw [show z.1 = (z.1.1,⟨0,mem_closedBall_self zero_le_one⟩) from Prod.ext rfl h1,
      show z.2 = (z.2.1,⟨0,mem_closedBall_self zero_le_one⟩) from Prod.ext rfl h2] at h
    exact h
  choose d hd hpair using hpair
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨ε,hε,hbound⟩ := swarm_locallyFinite_pair_thresholds
    (swarm_v4_cap_framings_lf Qv) (fun i => isCompact_range (swarmV4CapMap Qv i).continuous) d hd
  refine ⟨ε,hε,?_⟩
  intro i j p q hne hp hq heq
  obtain ⟨h1,h2⟩ := hbound i j ⟨_,⟨p,rfl⟩,⟨q,heq.symm⟩⟩
  exact hpair i j p q hne (hp.trans_le h1) (hq.trans_le h2) heq

end V4



end SwarmV5

end Poincare4DModern.Core
