import PathPushoff
import ChildTorus
import MeridianFilling
import Poincare4D.FinitePhysicalInteriorCover
import Poincare4D.FiniteSeamCharts
import Poincare4D.FiniteNormalCharts

/-! Flat convex chart pieces at every core point of an original finite-kink block. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open DifferentialGeometry.Topology

variable {n : ℕ}

/-- **Outside points.** An outside point is a core point iff its normal coordinate is zero (port points included). -/
theorem outside_core_iff (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkRetraction.coreSet sign ↔ (o.2 : Plane) = 0 := by
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨q, hq, he⟩)
    · have hxo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      rw [← hxo]
      exact hx
    · obtain ⟨a, ha, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) q o).mp he
      rw [← ha] at hq
      rw [← hao]
      rcases a with ⟨⟨k, b⟩, z, w⟩
      change (KinkyPlumbing.closedRealization _ _ (GlobalSelfPlumbing.localPorts (sign k) (b, (z, w)))).1 = 0 ∨
        (KinkyPlumbing.closedRealization _ _ (GlobalSelfPlumbing.localPorts (sign k) (b, (z, w)))).2 = 0 at hq
      rw [GlobalPlumbingCore.localPorts_realization] at hq
      have hz : (z : Plane) ≠ 0 := by
        intro h0
        have hn := mem_sphere_zero_iff_norm.mp z.2
        rw [h0, norm_zero] at hn
        norm_num [GlobalSelfPlumbing.portRadius] at hn
      change (w : Plane) = 0
      cases b
      · simp only [Bool.false_eq_true, if_false] at hq
        exact hq.resolve_left hz
      · simp only [if_true, KinkyPlumbing.signedSwap_apply] at hq
        rcases hq with h | h
        · exact (KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)
        · exact absurd ((KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)) hz
  · intro h
    exact Or.inl ⟨o, h, rfl⟩

/-- **Patch points.** A local patch point is a core point iff one realization coordinate vanishes. -/
theorem local_core_iff (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkRetraction.coreSet sign ↔
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1 = 0 ∨
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2 = 0 := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    exact ThreeStageMeridian.local_not_core sign k q hne.1 hne.2 h
  · intro h
    exact Or.inr ⟨⟨k, q⟩, h, rfl⟩

/-! ## The core in each canonical chart -/

theorem outsideChart_core_iff (sign : Fin n → Bool) (p : FiniteNormalGerms.outsideSource n) :
    FiniteNormalGerms.outsideChart sign p ∈ FiniteKinkRetraction.coreSet sign ↔ (p : Ambient).2 = 0 :=
  outside_core_iff sign _

theorem localChart_core_iff (sign : Fin n → Bool) (k : Fin n) (p : GlobalPlumbingInteriorCharts.localSource) :
    FiniteNormalGerms.localChart sign k p ∈ FiniteKinkRetraction.coreSet sign ↔
      (p : Ambient).1 = 0 ∨ (p : Ambient).2 = 0 := by
  have hr : KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingInteriorCharts.localLift (sign k) p) = (p : Ambient) := by
    change ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) _)
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) _).symm _) : Ambient) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  change FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingInteriorCharts.localLift (sign k) p) ∈ _ ↔ _
  rw [local_core_iff, hr]

end Poincare4D.ActualLowSpinePi1Proof
