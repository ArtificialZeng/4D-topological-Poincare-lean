import Section10SkeletonTargetR2

/-!
R2 small CONDITIONAL lemmas only. Original theorem INCOMPLETE.
No five-improvement producer, geometric node, nonsingularity, Whitney move,
handle cancellation, boundary-map comparison or marked gluing is proved.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.Section10SkeletonR2
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- R1's interior-tail control really supplies CLOSED deeper-tail control after
the displayed buffer, including BOTH physical traces and every loop homotopy. -/
theorem closedTailControl_of_bufferR2 {R : OriginalRealization U}
    (E : ImprovedEnds R) (a b : ℕ) (hab : a+2 ≤ b) :
    ClosedTailControlR2 R (E.tail a) (E.tail b) := by
  have anti : Antitone E.tail :=
    antitone_nat_of_succ_le (fun n => (E.nested n).trans interior_subset)
  have deep (x : W U) (hx : x ∈ E.tail b) : x ∉ closure (E.tail (a+1))ᶜ := by
    have hi : x ∈ interior (E.tail (a+1)) := E.nested (a+1) (anti hab hx)
    simpa only [closure_compl, mem_compl_iff, not_not] using hi
  have retain (x : W U) (hx : x ∉ closure (E.tail a)ᶜ) : x ∈ E.tail a := by
    by_contra hn
    exact hx (subset_closure hn)
  obtain ⟨hH,hJ,hW,hB,hT⟩ := E.control a
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t x hx
    exact retain _ (hH t x (deep x hx))
  · intro t x hx
    exact retain _ (hJ t x (deep x hx))
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hW x γ (fun t => deep _ (hγ t))
    exact ⟨F, fun t => retain _ (hF t)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hB x γ (fun t => deep _ (hγ t))
    exact ⟨F, fun t => retain _ (hF t)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hT x γ (fun t => deep _ (hγ t))
    exact ⟨F, fun t => retain _ (hF t)⟩

/-- Conditional explicit proper subsequence. Factor THREE, not two, preserves
odd/even end assignments. This does not realize any exchange. -/
def bufferedControlsR2 {R : OriginalRealization U} (E : ImprovedEnds R) : BufferedControlsR2 E where
  index n := 3*n
  zero := rfl
  strict := by intro a b h; change 3*a < 3*b; omega
  cofinal := by intro m; exact ⟨m, by omega⟩
  parity := by intro n; omega
  buffer := by intro n; omega
  control := by intro n; exact closedTailControl_of_bufferR2 E (3*n) (3*(n+1)) (by omega)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Coordinate formula for the DEFINED augmented intersection homomorphism. -/
theorem intersectionMap_applyR2 {Z : RelTriad U} {Q : Relative23 Z}
    {K : KFamilyR2 U} {i : ℕ} {S : Set (W U)} {F : XSystemR2 Q K i S}
    (q : SignedIntersectionsR2 F) (v : Fin Q.three → ℤ) (a : AIndexR2 Q K i) :
    q.intersectionMap v a = ∑ k : Fin Q.three, q.entry k a * v k := by
  simp [SignedIntersectionsR2.intersectionMap]

/-- Concrete obstruction to the old unconditional identity-action construction:
EVERY initial B intersection point must actually move. No false nontriviality
requirement is imposed when the configuration is already clean. -/
theorem action_moves_B_intersectionR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} {T : MiddleTowersR2 B} {H : ReturnedHandlesR2 T}
    (I : WhitneyActionR2 H) (i : ℕ) (k : Fin (B.Bhandles i).three)
    (j : Fin (B.Bhandles i).two) (x : W U)
    (hd : x ∈ T.Bdescending i k) (ha : x ∈ T.Bascending i j) :
    (I.Bmove i).map 1 x ≠ x := by
  intro he
  exact Set.disjoint_left.mp (I.offB i k j) ⟨x,hd,he⟩ ha

/-- Every excess X intersection with the ACTUAL already-moved A collection
must move too. Thus neither B nor X action can be filled by arbitrary identities. -/
theorem action_moves_X_excessR2 {R : OriginalRealization U} {E : ImprovedEnds R}
    {B : Blueprint R E} {T : MiddleTowersR2 B} {H : ReturnedHandlesR2 T}
    (I : WhitneyActionR2 H) (i : ℕ) (k : Fin (B.Xhandles i).three)
    (a : AIndexR2 (B.Xhandles i) T.K i) (hne : T.passMatching i k ≠ a) (x : W U)
    (hd : x ∈ T.Xdescending i k) (ha : x ∈ I.movedAscending i a) :
    (I.Xmove i).map 1 x ≠ x := by
  intro he
  have hdis := (I.delta i k a).2 hne
  exact Set.disjoint_left.mp hdis ⟨x,hd,he⟩ ha

/-- Retain the previously reviewed faithful endpoint implications verbatim in scope. -/
theorem H7_to_H8R2 (R : OriginalRealization U) : H7TargetR2 R → H8TargetR2 R :=
  H7_to_H8 R

theorem ownH7_to_ownH8R2 : OwnH7TargetR2 → OwnH8TargetR2 := ownH7_to_ownH8
universe u
theorem ownH8_to_H9R2 : OwnH8TargetR2 → H9TargetR2.{u} := ownH8_to_H9

theorem ownH7_to_H9R2 : OwnH7TargetR2 → H9TargetR2.{u} := ownH7_to_H9

end Poincare4D.Section10SkeletonR2
