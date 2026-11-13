import R4DAssembly
import R34R2Sanity

/-!
# LEAD-CL-ROW4-DESIGN, module 3: sanity

* an honest instance of `WhitneyPaired` (two transverse coordinate planes of `ℂ × ℂ`, one point, no pairs)
  and its group-ring pairing `= 1`;
* false variants REJECTED by compiled negations:
  - the pairing lemma without "opposite signs" is false;
  - the trivial reembedding `T¹ = T⁰` is never negligible (so `Negligible` is not satisfied by doing nothing).
None of this is evidence for any geometric target.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.Sanity
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Thm51Rows34.R2.Sanity Poincare4D.Row4Design

theorem planeCount : coordinatePlaneIntersections.count = 1 := rfl

def planePoint : Fin coordinatePlaneIntersections.count := ⟨0,by rw [planeCount]; exact Nat.one_pos⟩

theorem plane_only (i : Fin coordinatePlaneIntersections.count) : i = planePoint := by
  apply Fin.ext
  have h : i.val < 1 := i.isLt
  show i.val = 0
  omega

/-- Honest instance: one transverse point, no Whitney pairs. -/
def planeWhitneyPaired :
    WhitneyPaired coordinatePlaneIntersections firstPlaneAccess secondPlaneAccess (some planePoint) where
  partner := id
  involutive _ := rfl
  fixed i := ⟨fun _ => congrArg some (plane_only i).symm,fun _ => rfl⟩
  point_label _ _ := Subsingleton.elim _ _
  point_sign _ _ := coordinatePlaneSign
  label_eq _ := rfl
  sign_neg i h := absurd (congrArg some (plane_only i).symm) h

theorem planePairing_eq_one : coordinatePlanePairingExample = 1 := by
  unfold coordinatePlanePairingExample
  rw [pairing_of_whitneyPaired _ _ _ _ planeWhitneyPaired]
  rfl

/-- FALSE VARIANT REJECTED: without "opposite signs" the paired sum need not be `1`. -/
theorem paired_sum_without_signs_false :
    ¬ ∀ (label : Fin 3 → Multiplicative (ZMod 1)) (sign : Fin 3 → ℤ) (partner : Fin 3 → Fin 3)
        (p : Fin 3), (∀ i, partner (partner i) = i) → (∀ i, partner i = i ↔ i = p) →
        label p = 1 → sign p = 1 → (∀ i, label (partner i) = label i) →
        ∑ i : Fin 3, MonoidAlgebra.single (label i) (sign i) =
          (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 1))) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 1) ![0,2,1] 0 (by decide) (by decide) rfl rfl (fun _ => rfl)
  rw [Fin.sum_univ_three, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add,
    MonoidAlgebra.one_def] at h1
  have h2 : (1 + 1 + 1 : ℤ) = 1 := MonoidAlgebra.single_right_inj.mp h1
  omega

/-- FALSE VARIANT REJECTED: the identity is never a negligible reembedding. -/
theorem identity_not_negligible {Q : LevelTree} {m : ℕ} (I : InternalTower Q m Q m)
    (hI : ∀ x, I.into x = x) (D : Spines Q m) : ¬ I.Negligible D := by
  rintro ⟨_,hpc,_⟩
  obtain ⟨x⟩ := hpc.nonempty
  exact x.property ⟨x.val,hI x.val⟩

/-- The first level of `rootPortOf` is the parent port. -/
example (Q : LevelTree) (v : Vertex Q 1) : rootPortOf Q 0 v = Q.children 0 v := rfl
example (Q : LevelTree) (d : ℕ) (v : Vertex Q (d+2)) :
    rootPortOf Q (d+1) v = rootPortOf Q d (Q.children (d+1) v).1 := rfl

/-- A geometric tower is a terminal tower, with the same pin. -/
example {T : LevelTree} {m : ℕ} (G : GeometricTower T m) (pin : BlockPin G) : (toTerminal G).Pin := pin

/-- The composite of internal towers has the composite map. -/
example {Q T U : LevelTree} {m n k : ℕ} (I : InternalTower Q m T n) (J : InternalTower T n U k)
    (x : Stage U k) : (compInternal I J).into x = I.into (J.into x) := rfl

end Poincare4D.Row4Design.Sanity
