import OriginalPairPacket
import LocalPairTransversalityConsumer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Initial residual transversality is genuinely vacuous because there is
NO original coincidence there, rather than an extra geometric premise. -/
theorem original_residual_surjective {n : ℕ}
    (d : ℂ → X) (S : Set ℂ) (A : Fin n → Set (ℂ × ℂ))
    (hcover : selfPairs d S ⊆ ⋃ i, interior (A i))
    (ε : ℝ) (hε : 0<ε) :
    NativePairSurjectiveOn d (residualPairRegion S ε A) := by
  intro p hp heq
  exact (original_residual_no_coincidences d S A hcover ε hε p hp heq).elim

theorem pair_surjective_mono (β : ℂ → X) {A B : Set (ℂ × ℂ)}
    (h : NativePairSurjectiveOn β B) (hAB : A⊆B) : NativePairSurjectiveOn β A :=
  fun p hp heq => h p (hAB hp) heq

/-- The actual compact set whose transversality must survive the next step. -/
def processedPairRegion {n : ℕ} (R : Set (ℂ × ℂ))
    (A : Fin n → Set (ℂ × ℂ)) (k : ℕ) : Set (ℂ × ℂ) :=
  R ∪ ⋃ i, {p | i.val<k ∧ p∈A i}

theorem processedPairRegion_compact {n : ℕ} (R : Set (ℂ × ℂ)) (hR : IsCompact R)
    (A : Fin n → Set (ℂ × ℂ)) (hA : ∀ i,IsCompact (A i)) (k : ℕ) :
    IsCompact (processedPairRegion R A k) := by
  apply hR.union
  apply isCompact_iUnion
  intro i
  by_cases hi : i.val<k
  · simpa [hi] using hA i
  · simp only [hi,false_and,ofPred_false,isCompact_empty]

theorem processedPairRegion_zero {n : ℕ} (R : Set (ℂ × ℂ)) (A : Fin n → Set (ℂ × ℂ)) :
    processedPairRegion R A 0=R := by
  simp only [processedPairRegion,Nat.not_lt_zero,false_and,ofPred_false,iUnion_empty,union_empty]

theorem processedPairRegion_length {n : ℕ} (R : Set (ℂ × ℂ)) (A : Fin n → Set (ℂ × ℂ)) :
    processedPairRegion R A n=R∪⋃ i,A i := by
  change R∪(⋃ i,{p | i.val<n ∧ p∈A i})=R∪⋃ i,A i
  congr 1
  apply iUnion_congr
  intro i
  simp only [i.isLt,true_and,ofPred_mem_eq]

theorem processedPairRegion_next_subset {n : ℕ}
    (R : Set (ℂ × ℂ)) (A : Fin n → Set (ℂ × ℂ)) (i : Fin n)
    (V : Set (ℂ × ℂ)) (hAV : A i⊆V) :
    processedPairRegion R A (i.val+1) ⊆ processedPairRegion R A i.val ∪ V := by
  intro p hp
  rcases hp with hp | hp
  · exact Or.inl (Or.inl hp)
  obtain ⟨j,hj,hpA⟩ := mem_iUnion.mp hp
  by_cases hjold : j.val < i.val
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hjold,hpA⟩))
  · have hji : j=i := Fin.ext (by omega)
    subst j
    exact Or.inr (hAV hpA)

/-- Final compact-region transversality plus the ONE master separation scale
covers every actual off-diagonal self-pair, including newly created ones. -/
theorem nativeSelfTransverse_of_residual_and_cores [IsManifold JFour ∞ X]
    {n : ℕ} (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (S : Set ℂ) (A : Fin n → Set (ℂ × ℂ)) (ε : ℝ) (_hε : 0<ε)
    (hsep : ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y)
    (hR : NativePairSurjectiveOn β (residualPairRegion S ε A))
    (hA : ∀ i, NativePairSurjectiveOn β (A i)) : NativeSelfTransverse β S := by
  let K := (S ×ˢ S)∩{p : ℂ × ℂ | ε≤dist p.1 p.2}
  have hK : NativePairSurjectiveOn β K := by
    intro p hp heq
    by_cases ha : p∈⋃ i,interior (A i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact hA i p (interior_subset hi) heq
    · exact hR p ⟨hp,ha⟩ heq
  have hc := native_complementary_of_surjective β hβ K hK
  intro x hx y hy hne heq
  have hd : ε≤dist x y := le_of_not_gt (fun h => hne (hsep x hx y hy h heq))
  exact (hc (x,y) ⟨⟨hx,hy⟩,hd⟩ heq).2.2

/-- Actual final finite-pair conclusion, consuming geometric region facts;
this does not assume the final native self-transversality as an input. -/
theorem finite_self_pairs_of_residual_and_cores [T2Space X] [IsManifold JFour ∞ X]
    {n : ℕ} (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour β z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (β z))
    (A : Fin n → Set (ℂ × ℂ)) (ε : ℝ) (_hε : 0<ε)
    (hsep : ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y)
    (hR : NativePairSurjectiveOn β (residualPairRegion S ε A))
    (hA : ∀ i, NativePairSurjectiveOn β (A i)) :
    NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧ ActualPairInvolution β S ∧
      (doublePointImages β S).Finite := by
  have ht := nativeSelfTransverse_of_residual_and_cores β hβ S A ε _hε hsep hR hA
  exact ⟨ht,(finiteTransverseSelfPairsTarget_holds X β hβ S hS himm hint ht).2⟩
end Poincare4D.ActualFiniteSelfTransversality
