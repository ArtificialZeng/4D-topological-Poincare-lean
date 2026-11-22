import H345LeavesR2
import H345CompareR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3 H345
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {T : RawMiddle B.core}

theorem no_b3 (h : IsEmpty (Handle B.core)) (i : ℕ) :
    IsEmpty (Fin (B.core.raw.Bhandles i).three) :=
  ⟨fun j => h.false (hB3 B.core i j)⟩

theorem no_x3 (h : IsEmpty (Handle B.core)) (i : ℕ) :
    IsEmpty (Fin (B.core.raw.Xhandles i).three) :=
  ⟨fun j => h.false (hX3 B.core i j)⟩

theorem no_aIndex (h : IsEmpty (Handle B.core)) (a : H3aCertificateR3 T) (i : ℕ) :
    IsEmpty (AIndex T i) :=
  ⟨fun j => h.false (colHandleR4 i (aIndexEquivR3 a i j))⟩

theorem no_B_tower_of_no_B3 (a : H3aCertificateR3 T) (i : ℕ)
    (h : IsEmpty (Fin (B.core.raw.Bhandles i).three)) : (T.Bconstructed i).count = 0 := by
  by_contra hn
  exact h.false ((a.bsys i).cover.pair ⟨0, Nat.pos_of_ne_zero hn⟩).k

theorem no_X_tower_of_no_X3 {N : PassNormalization T} {C : PostPassConfiguration N}
    (X : PostPassTowers N C) (i : ℕ) (h : IsEmpty (Fin (B.core.raw.Xhandles i).three)) :
    (X.XT i).count = 0 := by
  by_contra hn
  exact h.false (X.pair i ⟨0, Nat.pos_of_ne_zero hn⟩).k

theorem compare_kills_B (cmp : H2F.CompareTargetR2 Q) (a : H3aCertificateR3 T) (i : ℕ) :
    (T.Bconstructed i).count = 0 :=
  no_B_tower_of_no_B3 a i (no_b3 (R2.joint_compare_has_no_handles Q cmp) i)

theorem compare_kills_X (cmp : H2F.CompareTargetR2 Q) (p : PackageR4 B Q) (i : ℕ) :
    (p.toR3.X.XT i).count = 0 :=
  no_X_tower_of_no_X3 p.toR3.X i (no_x3 (R2.joint_compare_has_no_handles Q cmp) i)

theorem no_active_H3_with_compare (cmp : H2F.CompareTargetR2 Q) :
    IsEmpty {p : PackageR4 B Q // ∃ i, 0 < (p.toR3.T.Bconstructed (i+1)).count} :=
  ⟨fun ⟨p, i, hp⟩ => by simp [compare_kills_B cmp p.toR3.a (i+1)] at hp⟩

-- On a chosen raw middle, every frozen universal consumer can be specialized.
theorem c_on_chosen (hc : H3cTargetR4 B Q) (a : H3aCertificateR3 T)
    (ha : G0middleR3 Q.flowExport.flow T a) :
    ∃ (N : PassNormalization T) (C : PostPassConfiguration N)
      (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C),
      G0pass (a.toR2 Q.flowExport.flow) N C c :=
  hc T a ha (h3b_of_jointR4 Q T a ha)

theorem d_on_chosen (hd : H3dTargetR4 B Q) (a : H3aCertificateR3 T)
    (ha : G0middleR3 Q.flowExport.flow T a)
    (N : PassNormalization T) (C : PostPassConfiguration N)
    (c : HandlePassCertificateR2 (a.toR2 Q.flowExport.flow) N C)
    (hc : G0pass (a.toR2 Q.flowExport.flow) N C c) :
    ∃ (X : PostPassTowers N C) (J : RequestFamily N C X),
      Nonempty (H3dCertificateR3 Q.flowExport.flow a X J) :=
  hd T a N C c ha hc

theorem universals_if_no_middle (ha : ¬ H3aTargetR4 B Q) :
    H3cTargetR4 B Q ∧ H3dTargetR4 B Q :=
  ⟨fun T a ha' _ => (ha ⟨T, a, ha'⟩).elim,
    fun T a _ _ _ ha' _ => (ha ⟨T, a, ha'⟩).elim⟩

#print axioms no_active_H3_with_compare
#print axioms compare_kills_X
#print axioms c_on_chosen
#print axioms d_on_chosen
#print axioms universals_if_no_middle
end Poincare4D.H3X
