import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03A1_TorusPushPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous replacement of a finite collection of disjoint disks in the
source of one framed cap. Different sheets may have equal image points. The
diffeomorphism for an individual sheet acts only over its own source disk. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- Patch one cap over disjoint parameter disks. The annulus and obstacle
conditions for each replacement are checked against the original cap. -/
theorem cdxAstraV3B_simultaneous_source_patches
    (C : SmoothCap4D b) {I : Type*} [Fintype I] (c : I → Euc 2) (a d : I → ℝ)
    (ha : ∀ i, 0 < a i) (had : ∀ i, a i < d i)
    (hInt : ∀ i, closedBall (c i) (d i) ⊆ OpenD2)
    (hsep : Pairwise (fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j))))
    (Φ : I → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K ∪ range b.map)) :
    ∃ D : SmoothCap4D b,
      (∀ i (z : Euc4), (euc4ToEuc2Prod z).1 ∈ ball (c i) (d i) →
        D.disc.extMap z = Φ i (C.disc.extMap z)) ∧
      (∀ z : Euc4, (∀ i, (euc4ToEuc2Prod z).1 ∉ ball (c i) (d i)) →
        D.disc.extMap z = C.disc.extMap z) := by
  classical
  let B (i : I) := ball (c i) (d i)
  have patch (s : Finset I) : ∃ D : SmoothCap4D b,
      (∀ i ∈ s, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ B i →
        D.disc.extMap z = Φ i (C.disc.extMap z)) ∧
      ∀ z : Euc4, (∀ i ∈ s, (euc4ToEuc2Prod z).1 ∉ B i) →
        D.disc.extMap z = C.disc.extMap z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨C, by simp, fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨E,hEin,hEout⟩ := ih
      have hE (z : Euc4) (hz : (euc4ToEuc2Prod z).1 ∈ B i) :
          E.disc.extMap z = C.disc.extMap z := hEout z fun j hj =>
        Set.disjoint_left.mp (@hsep i j (fun e => hi (e.symm ▸ hj))) hz
      have hA (z : Euc4) (h₁ : a i < ‖(euc4ToEuc2Prod z).1 - c i‖)
          (h₂ : ‖(euc4ToEuc2Prod z).1 - c i‖ < d i) :
          Φ i (E.disc.extMap z) = E.disc.extMap z := by
        rw [hE z (mem_ball.mpr (by simpa only [dist_eq_norm] using h₂))]
        exact hAnn i z h₁ h₂
      have hFr (p : StandardHandle) (hp : (p.1 : Euc 2) ∈ B i) : E.disc.framing p = C.disc.framing p := by
        rw [← E.disc.extMap_eq, ← C.disc.extMap_eq]
        exact hE _ (by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)
      have hZ : Disjoint ((Φ i) '' (E.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ B i}))
          (K ∪ range b.map) := (hAvoid i).mono_left (by
        rintro _ ⟨_, ⟨p,hp,rfl⟩,rfl⟩
        exact ⟨_, ⟨p, hp, (hFr p hp).symm⟩, rfl⟩)
      let D := s2b_cap_local_replace_single E (ha i) (had i) (hInt i) (Φ i) hA
        (hZ.mono_right subset_union_left) (hZ.mono_right subset_union_right)
      have hDout (z : Euc4) (hz : (euc4ToEuc2Prod z).1 ∉ B i) : D.disc.extMap z = E.disc.extMap z :=
        s2b_cap_local_replace_single_extMap_out _ _ _ _ _ _ _ _ hz
      refine ⟨D, ?_, ?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.mp hj with rfl | hj
        · change (if (euc4ToEuc2Prod z).1 ∈ ball (c j) (d j) then Φ j (E.disc.extMap z)
              else E.disc.extMap z) = Φ j (C.disc.extMap z)
          rw [ite_eq_left hz, hE z hz]
        · rw [hDout z (Set.disjoint_right.mp (@hsep i j (fun e => hi (e.symm ▸ hj))) hz)]
          exact hEin j hj z hz
      · intro z hz
        rw [hDout z (hz i (Finset.mem_insert_self _ _))]
        exact hEout z fun j hj => hz j (Finset.mem_insert_of_mem hj)
  obtain ⟨D,h₁,h₂⟩ := patch Finset.univ
  exact ⟨D,fun i => h₁ i (Finset.mem_univ _), fun z hz => h₂ z fun i _ => hz i⟩

#print axioms cdxAstraV3B_simultaneous_source_patches

end Poincare4DModern.Core
