import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sphere-patch signed bookkeeping

For the moving sphere, external pairs and self-pairs are separate local
outputs of the genuine two-scale Whitney move. Transport them to the
actual sphere labels, use even-dimensional symmetry for the other
ordering, and assemble the global GG balance without changing retained
crossings or assuming any global algebraic invariant of the move.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

lemma p1a_sphere_local_param_at (u : SphereS2) :
    sphereLocalParam4D u (sphereLocalCoord4D u) = u.1 := by
  have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp u.2
    have h1 : ‖u.1‖ ^ 2 = 1 := by rw [h,one_pow]
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs,sq_abs] using h1
  unfold sphereLocalCoord4D sphereLocalParam4D
  split_ifs with hz
  · have hd : 1 + u.1 2 ≠ 0 := by linarith
    ext i; fin_cases i <;> (simp [sphereS2HemispherePlus,stereoDenom]; field_simp [hd])
    · linear_combination -u.1 0 * hsq
    · linear_combination -u.1 1 * hsq
    · linear_combination -(1 + u.1 2) * hsq
  · push Not at hz
    have hd : 1 - u.1 2 ≠ 0 := by linarith
    ext i; fin_cases i <;> (simp [sphereS2HemisphereMinusOriented,sphereS2HemisphereMinus,stereoDenom]; field_simp [hd])
    · linear_combination -u.1 0 * hsq
    · linear_combination -u.1 1 * hsq
    · linear_combination (1 - u.1 2) * hsq

lemma p1a_sphere_local_core_at
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (G : CInfFramedSphere M K) (u : SphereS2) :
    sphereLocalCoreMap4D G u (sphereLocalCoord4D u) = G.core u := by
  unfold sphereLocalCoreMap4D
  rw [p1a_sphere_local_param_at]
  exact G.extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Ordered moving/exterior or moving/moving coincidences, on the
actual source labels. -/
def p1aGGMovingLeft (G : GFamily (M := M) (K := K) (ι := ι))
    (j₀ : ι) (A : Set SphereS2) (i j : ι) : Set (SphereS2 × SphereS2) :=
  {p | p ∈ ggLocalSet G i j ∧ (i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A)}

def p1aGGMovingRight (G : GFamily (M := M) (K := K) (ι := ι))
    (j₀ : ι) (A : Set SphereS2) (i j : ι) : Set (SphereS2 × SphereS2) :=
  {p | p ∈ ggLocalSet G i j ∧ ¬(i = j₀ ∧ p.1 ∈ A) ∧ (j = j₀ ∧ p.2 ∈ A)}

def p1aGGMovingBoth (G : GFamily (M := M) (K := K) (ι := ι))
    (j₀ : ι) (A : Set SphereS2) (i j : ι) : Set (SphereS2 × SphereS2) :=
  {p | p ∈ ggLocalSet G i j ∧ (i = j₀ ∧ p.1 ∈ A) ∧ (j = j₀ ∧ p.2 ∈ A)}

lemma ggLocalSign_swap (G : GFamily (M := M) (K := K) (ι := ι))
    (i j : ι) (p : SphereS2 × SphereS2)
    (hp : p ∈ ggLocalSet G i j) :
    ggLocalSign (P := P) G j i p.swap = ggLocalSign (P := P) G i j p := by
  unfold ggLocalSign
  have he : sphereLocalCoreMap4D (G j) p.2 (sphereLocalCoord4D p.2) =
      sphereLocalCoreMap4D (G i) p.1 (sphereLocalCoord4D p.1) := by
    rw [p1a_sphere_local_core_at,p1a_sphere_local_core_at]
    exact hp.2.symm
  exact manifoldTransverseSign4D_swap P.orient he.symm

/-- The master move produces balance of the moving-versus-exterior
sets for each actual sphere label and of the moving-versus-moving
set. This theorem proves all global GG signed replacement conditions. -/
theorem Stage2BalancedDETData.gg_signed_edits_of_sphere_patch
    (S : Stage2BalancedDETData P δ) (G : GFamily (M := M) (K := K) (ι := ι))
    (j₀ : ι) (A : Set SphereS2)
    (hold : ∀ i j, ∀ p ∈ ggLocalSet S.G₁ i j,
      ¬(i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A))
    (hout : ∀ j y, ¬(j = j₀ ∧ y ∈ A) → (G j).core y = (S.G₁ j).core y)
    (hgerm : ∀ j y, ¬(j = j₀ ∧ y ∈ A) →
      sphereLocalCoreMap4D (G j) y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ j) y)
    (hLeft : ∀ j, IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A j₀ j)
      (ggLocalSign (P := P) G j₀ j))
    (hBoth : IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ A j₀ j₀)
      (ggLocalSign (P := P) G j₀ j₀)) :
    ∀ i j, SignedLocalReplacement (ggLocalSet S.G₁ i j) (ggLocalSet G i j)
      (ggLocalSign (P := P) S.G₁ i j) (ggLocalSign (P := P) G i j) := by
  classical
  have hL (i j : ι) : IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A i j)
      (ggLocalSign (P := P) G i j) := by
    by_cases hi : i = j₀
    · subst i; exact hLeft j
    · have he : p1aGGMovingLeft G j₀ A i j = ∅ := by
        ext p
        exact ⟨fun hp => (hi hp.2.1.1).elim,False.elim⟩
      rw [he]; exact IsAlgebraicallyBalanced.empty _
  have hR (i j : ι) : IsAlgebraicallyBalanced (p1aGGMovingRight G j₀ A i j)
      (ggLocalSign (P := P) G i j) := by
    have he : Prod.swap '' p1aGGMovingLeft G j₀ A j i = p1aGGMovingRight G j₀ A i j := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨⟨fun h => hq.1.1 h.symm,hq.1.2.symm⟩,hq.2.2,hq.2.1⟩
      · intro hp
        refine ⟨p.swap,?_,Prod.swap_swap p⟩
        exact ⟨⟨fun h => hp.1.1 h.symm,hp.1.2.symm⟩,hp.2.2,hp.2.1⟩
    rw [← he]
    apply IsAlgebraicallyBalanced.image_constSign (hL j i) Prod.swap
      Prod.swap_injective.injOn (ggLocalSign (P := P) G i j) 1 (Or.inl rfl)
    intro p hp
    rw [one_mul]
    exact ggLocalSign_swap G j i p hp.1
  have hB (i j : ι) : IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ A i j)
      (ggLocalSign (P := P) G i j) := by
    by_cases h : i = j₀ ∧ j = j₀
    · obtain ⟨rfl,rfl⟩ := h
      exact hBoth
    · have he : p1aGGMovingBoth G j₀ A i j = ∅ := by
        ext p
        exact ⟨fun hp => (h ⟨hp.2.1.1,hp.2.2.1⟩).elim,False.elim⟩
      rw [he]; exact IsAlgebraicallyBalanced.empty _
  intro i j
  let L := p1aGGMovingLeft G j₀ A i j
  let R := p1aGGMovingRight G j₀ A i j
  let B := p1aGGMovingBoth G j₀ A i j
  let N := (L ∪ R) ∪ B
  have hLR : Disjoint L R := Set.disjoint_left.mpr fun p hp hq => hq.2.1 hp.2.1
  have hLB : Disjoint L B := Set.disjoint_left.mpr fun p hp hq => hp.2.2 hq.2.2
  have hRB : Disjoint R B := Set.disjoint_left.mpr fun p hp hq => hp.2.1 hq.2.1
  have hN : IsAlgebraicallyBalanced N (ggLocalSign (P := P) G i j) :=
    ((hL i j).union_disjoint (hR i j) hLR).union_disjoint (hB i j) (hLB.union_left hRB)
  have hStay (p : SphereS2 × SphereS2)
      (h1 : ¬(i = j₀ ∧ p.1 ∈ A)) (h2 : ¬(j = j₀ ∧ p.2 ∈ A)) :
      p ∈ ggLocalSet G i j ↔ p ∈ ggLocalSet S.G₁ i j := by
    unfold ggLocalSet
    simp only [Set.mem_setOf_eq,hout i p.1 h1,hout j p.2 h2]
  have hDisj : Disjoint (ggLocalSet S.G₁ i j) N := Set.disjoint_left.mpr fun p hp hn => by
    have ho := hold i j p hp
    rcases hn with (hl|hr)|hb
    · exact ho.1 hl.2.1
    · exact ho.2 hr.2.2
    · exact ho.1 hb.2.1
  have hExact : ggLocalSet G i j = ggLocalSet S.G₁ i j ∪ N := by
    ext p
    constructor
    · intro hp
      by_cases h1 : i = j₀ ∧ p.1 ∈ A
      · right
        by_cases h2 : j = j₀ ∧ p.2 ∈ A
        · exact Or.inr ⟨hp,h1,h2⟩
        · exact Or.inl (Or.inl ⟨hp,h1,h2⟩)
      · by_cases h2 : j = j₀ ∧ p.2 ∈ A
        · exact Or.inr (Or.inl (Or.inr ⟨hp,h1,h2⟩))
        · exact Or.inl ((hStay p h1 h2).1 hp)
    · rintro (hp|hn)
      · exact (hStay p (hold i j p hp).1 (hold i j p hp).2).2 hp
      · rcases hn with (hl|hr)|hb
        · exact hl.1
        · exact hr.1
        · exact hb.1
  refine ⟨∅,N,Set.empty_subset _,IsAlgebraicallyBalanced.empty _,hN,?_,?_,?_⟩
  · simpa using hDisj
  · simpa using hExact
  · intro p hp
    have ho := hold i j p hp.1
    exact p1a_transverseSign_congr_nhds P.orient (hgerm i p.1 ho.1) (hgerm j p.2 ho.2)

end

#print axioms Stage2BalancedDETData.gg_signed_edits_of_sphere_patch
end Poincare4DModern.Core
