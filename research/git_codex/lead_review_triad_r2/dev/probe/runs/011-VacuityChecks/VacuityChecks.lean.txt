import TriadPresentation
import Section10SkeletonR2
set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR2
namespace IndependentR2Review
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

-- The old boundary-erasure witness STILL applies to the types used by R2.
def erasePrototype (Z : RelTriad U) (Q : Relative23 Z) : Relative23 Z :=
  {Q with boundary := 0}
example (Z : RelTriad U) (Q : Relative23 Z) : (erasePrototype Z Q).boundary = 0 := rfl
example (Z : RelTriad U) (Q : Relative23 Z) :
    (erasePrototype Z Q).ascending = Q.ascending := rfl

-- In the new triad record there is no writable boundary field.
example {Z : CompactTriadInterface.CompactTriad U}
    {F : CompactTriadInterface.RelativeFiltration Z}
    {H : CompactTriadInterface.HandleHomology F}
    (S : CompactTriadInterface.RevisedSphereRecord F H) :
    CompactTriadInterface.RevisedSphereRecord F H := by
  fail_if_success exact {S with boundary := 0}
  exact S
example {Z : CompactTriadInterface.CompactTriad U}
    {F : CompactTriadInterface.RelativeFiltration Z}
    {H : CompactTriadInterface.HandleHomology F}
    (S : CompactTriadInterface.RevisedSphereRecord F H) :
    S.boundary = 0 ↔ CompactTriadInterface.incidence H = 0 := Iff.rfl

-- Raw identity ambient isotopies remain legitimate no-op containers.
def identityAmbient : AmbientIsotopyR2 U where
  map := fun _ => Homeomorph.refl _
  joint := continuous_snd
  inverse_joint := continuous_snd
  initial := fun _ => rfl
  support := ∅
  compact := isCompact_empty
  fixed_outside := fun _ _ _ => rfl
  bottom_fixed := fun _ _ => rfl
  top_fixed := fun _ _ => rfl

-- The old empty-support constructor cannot supply mandatory action fields.
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    {T : MiddleTowersR2 B} (H : ReturnedHandlesR2 T) : True := by
  fail_if_success have I : WhitneyActionR2 H := {
    Bmove := fun _ => identityAmbient
    Xmove := fun _ => identityAmbient
    Bsupport := by intro i; simp [identityAmbient]
    Xsupport := by intro i; simp [identityAmbient]
    local_supports := by intro x; refine ⟨univ, Filter.univ_mem, ?_⟩; simp [identityAmbient]
    Bboundary := by intro i t x hx; rfl
    Xboundary := by intro i t x hx; rfl
    Blevel := by intro i t; simp [identityAmbient]
    Xlevel := by intro i t; simp [identityAmbient] }
  trivial

-- A rigorous rejection when a B intersection exists, even for permissive D.
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    {T : MiddleTowersR2 B} {H : ReturnedHandlesR2 T} (I : WhitneyActionR2 H)
    (i : ℕ) (k : Fin (B.Bhandles i).three) (j : Fin (B.Bhandles i).two)
    (x : W U) (hd : x ∈ T.Bdescending i k) (ha : x ∈ T.Bascending i j)
    (hid : (I.Bmove i).map 1 x = x) : False :=
  action_moves_B_intersectionR2 I i k j x hd ha hid

-- The old equal-count proof does not apply to the replacement record.
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B) (i : ℕ) : True := by
  fail_if_success (have h : (B.Xhandles i).three = (B.Xhandles i).two := by simpa using (T.pairing i).finrank_eq)
  trivial

-- Its actual constraint is the correct AUGMENTED count.
theorem augmented_count {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} (T : MiddleTowersR2 B) (i : ℕ) :
    letI := T.K.finitePlus i
    letI := T.K.finiteMinus (i+1)
    (B.Xhandles i).three = (B.Xhandles i).two +
      (Fintype.card (ConnectedComponents (T.K.plus i)) +
       Fintype.card (ConnectedComponents (T.K.minus (i+1)))) := by
  letI := T.K.finitePlus i
  letI := T.K.finiteMinus (i+1)
  simpa [AIndexR2] using Fintype.card_congr (T.passMatching i)

-- Any nonempty added K collection actually precludes the old count equality.
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B) (i : ℕ) [Nonempty (ConnectedComponents (T.K.plus i))] :
    (B.Xhandles i).three ≠ (B.Xhandles i).two := by
  letI := T.K.finitePlus i
  letI := T.K.finiteMinus (i+1)
  have h := augmented_count T i
  have hp : 0 < Fintype.card (ConnectedComponents (T.K.plus i)) := Fintype.card_pos
  omega

-- B trace labels are still freely erasable in the raw R2 port.
def eraseTraces {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B) : MiddleTowersR2 B :=
  {T with BhandleTrace := fun _ _ => ∅}
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B) (i : ℕ) (k : Fin (B.Bhandles i).three) :
    (eraseTraces T).BhandleTrace i k = ∅ := rfl

-- The legacy exchanged-boundary target admits a tautological forged boundary.
def forgeBoundary {Z : RelTriad U} {Q : Relative23 Z} {K : KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : XSystemR2 Q K i S}
    (q : SignedIntersectionsR2 F) {Zc : RelTriad U} (C : Relative23 Zc)
    (d : Fin C.three ≃ Fin Q.three) (a : Fin C.two ≃ AIndexR2 Q K i) : Relative23 Zc :=
  {C with boundary := LinearMap.pi (fun j =>
    (LinearMap.proj (R := ℤ) (φ := fun _ : AIndexR2 Q K i => ℤ) (a j)).comp
      (q.intersectionMap.comp (LinearMap.pi (fun k =>
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin C.three => ℤ) (d.symm k)))))}
example {Z : RelTriad U} {Q : Relative23 Z} {K : KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : XSystemR2 Q K i S}
    (q : SignedIntersectionsR2 F) {Zc : RelTriad U} (C : Relative23 Zc)
    (d : Fin C.three ≃ Fin Q.three) (a : Fin C.two ≃ AIndexR2 Q K i) :
    q.ExchangedBoundaryIdentificationTargetR2 (forgeBoundary q C d a) d a := by
  intro v j
  change q.intersectionMap (fun k => v (d (d.symm k))) (a (a.symm j)) = q.intersectionMap v j
  simp

-- pass_delta ALREADY implies the H3 nonsingularity, before the H3 predicate.
theorem nonsingular_from_passes {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} (T : MiddleTowersR2 B) (i : ℕ) :
    (T.intersections i).Nonsingular := by
  constructor
  · intro v w he
    apply (T.passBasis i).symm.injective
    funext k
    have hv := T.pass_delta i ((T.passBasis i).symm v) (T.passMatching i k)
    have hw := T.pass_delta i ((T.passBasis i).symm w) (T.passMatching i k)
    simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at hv hw
    exact hv.symm.trans ((congrFun he (T.passMatching i k)).trans hw)
  · intro v
    refine ⟨T.passBasis i (fun k => v (T.passMatching i k)), ?_⟩
    funext a
    simpa using T.pass_delta i (fun k => v (T.passMatching i k)) a

-- Sign reversal is still independent of the actual hit sets/main-section maps.
def reverseSigns {Z : RelTriad U} {Q : Relative23 Z} {K : KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : XSystemR2 Q K i S}
    (q : SignedIntersectionsR2 F) : SignedIntersectionsR2 F :=
  {q with sign := fun k a p => -q.sign k a p
          sign_unit := by
            intro k a p hp
            rcases q.sign_unit k a p hp with h | h
            · right; simp [h]
            · left; simp [h] }

example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    {T : MiddleTowersR2 B} (S : Set (W U)) : TowerFamily S where
  count := 0
  tree := Fin.elim0
  tower := fun j => Fin.elim0 j
  disjoint := by intro j; exact Fin.elim0 j

example (R : OriginalRealization U) : H7TargetR2 R → H8TargetR2 R := H7_to_H8R2 R
example : OwnH7TargetR2 → OwnH8TargetR2 := ownH7_to_ownH8R2
universe u
example : OwnH8TargetR2 → H9TargetR2.{u} := ownH8_to_H9R2
example : OwnH7TargetR2 → H9TargetR2.{u} := ownH7_to_H9R2
#print axioms nonsingular_from_passes
#print axioms Poincare4D.Section10SkeletonR2.ownH7_to_H9R2
end IndependentR2Review
