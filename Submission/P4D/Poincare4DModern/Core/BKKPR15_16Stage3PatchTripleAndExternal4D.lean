import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereModelBalance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact external-source coverage and the three local no-triple clauses
of the two-scale move imply global no-triple and signed GG replacement.
The source may include arbitrary additional static Whitney surfaces:
only the actual sphere-tagged patches contribute to GG balance. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Global triple exclusion after replacing one patch in a tagged source;
the three possible kinds of triple involving a moved source are exactly
the three local clauses of the two-scale move. -/
theorem p1a_no_triple_of_exact_patch
    {X M : Type*} {N : ℕ}
    (old new : X → M) (A : Set (Euc 2)) (ψ : Euc 2 → X) (f : Euc 2 → M)
    (hψ : Function.Injective ψ)
    (hEq : ∀ p ∈ A, new (ψ p) = f p)
    (hOut : ∀ x, x ∉ ψ '' A → new x = old x)
    (oldNoTriple : ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      old a = old b → old a ≠ old c)
    (ext : Fin N → Euc 2 → M) (dom : Fin N → Set (Euc 2))
    (lift : Fin N → Euc 2 → X)
    (hCover : ∀ p ∈ A, ∀ x ∉ ψ '' A, new x = f p →
      ∃ j y, y ∈ dom j ∧ lift j y = x ∧ f p = ext j y)
    (hn₁ : ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      f p₁ = f p₂ → f p₁ ≠ f p₃)
    (hn₂ : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → f p₁ = f p₂ →
      ∀ j, ∀ y ∈ dom j, f p₁ ≠ ext j y)
    (hn₃ : ∀ p ∈ A, ∀ j₁ j₂, ∀ y₁ ∈ dom j₁, ∀ y₂ ∈ dom j₂,
      (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → f p = ext j₁ y₁ → f p ≠ ext j₂ y₂) :
    ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → new a = new b → new a ≠ new c := by
  classical
  have hOne (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : a ∈ ψ '' A) (h₁ : new a = new b) (h₂ : new a = new c) : False := by
    obtain ⟨p,hp,rfl⟩ := ha
    rw [hEq p hp] at h₁ h₂
    by_cases hb : b ∈ ψ '' A
    · obtain ⟨q,hq,rfl⟩ := hb
      rw [hEq q hq] at h₁
      have hpq : p ≠ q := fun he => hab (congrArg ψ he)
      by_cases hc : c ∈ ψ '' A
      · obtain ⟨s,hs,rfl⟩ := hc
        rw [hEq s hs] at h₂
        exact hn₁ p hp q hq s hs hpq (fun e => hac (congrArg ψ e))
          (fun e => hbc (congrArg ψ e)) h₁ h₂
      · obtain ⟨j,y,hy,_,he⟩ := hCover p hp c hc h₂.symm
        exact hn₂ p hp q hq hpq h₁ j y hy he
    · by_cases hc : c ∈ ψ '' A
      · obtain ⟨s,hs,rfl⟩ := hc
        rw [hEq s hs] at h₂
        obtain ⟨j,y,hy,_,he⟩ := hCover p hp b hb h₁.symm
        exact hn₂ p hp s hs (fun e => hac (congrArg ψ e)) h₂ j y hy he
      · obtain ⟨j,y,hy,he₁,hf₁⟩ := hCover p hp b hb h₁.symm
        obtain ⟨l,z,hz,he₂,hf₂⟩ := hCover p hp c hc h₂.symm
        have hne : j ≠ l ∨ y ≠ z := by
          by_contra h
          push Not at h
          exact hbc (he₁.symm.trans ((congrArg₂ lift h.1 h.2).trans he₂))
        exact hn₃ p hp j l y hy z hz hne hf₁ hf₂
  intro a b c hab hac hbc h₁ h₂
  by_cases ha : a ∈ ψ '' A
  · exact hOne a b c hab hac hbc ha h₁ h₂
  · by_cases hb : b ∈ ψ '' A
    · exact hOne b a c hab.symm hbc hac hb h₁.symm (h₁.symm.trans h₂)
    · by_cases hc : c ∈ ψ '' A
      · exact hOne c a b hac.symm hbc.symm hab hc h₂.symm (h₂.symm.trans h₁)
      · rw [hOut _ ha,hOut _ hb] at h₁
        rw [hOut _ ha,hOut _ hc] at h₂
        exact oldNoTriple a b c hab hac hbc h₁ h₂

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- All actual moving/exterior GG pairs are the mutually disjoint union
of images of the balanced external patch intersections from the model.
The no-external-triple clause proves the disjointness even if two
external source charts happen to overlap away from the moving sphere. -/
theorem p1a_gg_moving_left_of_model
    {N : ℕ} (G : GFamily (M := M) (K := K) (ι := ι)) (j₀ j : ι)
    (n : SphereS2) (φ : Euc 2 → Euc 2) (hφinj : Function.Injective φ)
    (hφsm : ContDiff ℝ ∞ φ) (hφbij : ∀ p, Function.Bijective (fderiv ℝ φ p))
    (A : Set (Euc 2)) (f : Euc 2 → M)
    (hEq : ∀ p ∈ A, f p = (G j₀).core (p1aSphereStripSource n φ p))
    (J : Finset (Fin N)) (u₀ : Fin N → SphereS2)
    (ext : Fin N → Euc 2 → M) (dom : Fin N → Set (Euc 2))
    (hExt : ∀ l ∈ J, ∀ q ∈ dom l, ext l q = sphereLocalCoreMap4D (G j) (u₀ l) q)
    (hExtOutside : ∀ l ∈ J, ∀ p ∈ A, ∀ q ∈ dom l, f p = ext l q →
      ¬ (j = j₀ ∧ p1aSphereChartSource (u₀ l) q ∈ p1aSphereStripSource n φ '' A))
    (hInt : ∀ l, ∀ p ∈ A, ∀ q ∈ dom l, f p = ext l q →
      p ∈ interior A ∧ q ∈ interior (dom l))
    (hBal : ∀ l, IsAlgebraicallyBalanced
      {p : Euc 2 × Euc 2 | p.1 ∈ A ∧ p.2 ∈ dom l ∧ f p.1 = ext l p.2}
      (fun p => manifoldTransverseSign4D P.orient f (ext l) p.1 p.2))
    (hCover : ∀ p ∈ p1aGGMovingLeft G j₀ (p1aSphereStripSource n φ '' A) j₀ j,
      ∃ l ∈ J, ∃ x ∈ A, ∃ y ∈ dom l,
        f x = ext l y ∧ (p1aSphereStripSource n φ x,p1aSphereChartSource (u₀ l) y) = p)
    (hn₃ : ∀ p ∈ A, ∀ l l', ∀ y ∈ dom l, ∀ y' ∈ dom l',
      (l ≠ l' ∨ y ≠ y') → f p = ext l y → f p ≠ ext l' y') :
    IsAlgebraicallyBalanced
      (p1aGGMovingLeft G j₀ (p1aSphereStripSource n φ '' A) j₀ j)
      (ggLocalSign (P := P) G j₀ j) := by
  let ψ := p1aSphereStripSource n φ
  let B (l : Fin N) : Set (SphereS2 × SphereS2) :=
    (fun p : Euc 2 × Euc 2 => (ψ p.1,p1aSphereChartSource (u₀ l) p.2)) ''
      {p : Euc 2 × Euc 2 | p.1 ∈ A ∧ p.2 ∈ dom l ∧ f p.1 = ext l p.2}
  have hB (l : Fin N) (hl : l ∈ J) :
      IsAlgebraicallyBalanced (B l) (ggLocalSign (P := P) G j₀ j) :=
    p1a_gg_external_patch_balance G j₀ j n φ hφinj hφsm hφbij (u₀ l) A (dom l) f (ext l)
      hEq (hExt l hl) (fun p q hp hq h => hInt l p hp q hq h) (hBal l)
  have hDisj (l : Fin N) (_hl : l ∈ J) (l' : Fin N) (_hl' : l' ∈ J) (hne : l ≠ l') :
      Disjoint (B l) (B l') := by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,he₁⟩ := hp
    obtain ⟨y,hy,he₂⟩ := hq
    have hxy : x.1 = y.1 := p1aSphereStripSource_injective n hφinj
      (congrArg Prod.fst (he₁.trans he₂.symm))
    exact hn₃ x.1 hx.1 l l' x.2 hx.2.1 y.2 hy.2.1 (Or.inl hne)
      hx.2.2 (hxy ▸ hy.2.2)
  have hExact : p1aGGMovingLeft G j₀ (ψ '' A) j₀ j = ⋃ l ∈ J, B l := by
    ext p
    constructor
    · intro hp
      obtain ⟨l,hl,x,hx,y,hy,he,hxy⟩ := hCover p hp
      exact Set.mem_iUnion₂.mpr ⟨l,hl,(x,y),⟨hx,hy,he⟩,hxy⟩
    · intro hp
      obtain ⟨l,hl,x,hx,he⟩ := Set.mem_iUnion₂.mp hp
      rw [← he]
      have hOutside := hExtOutside l hl x.1 hx.1 x.2 hx.2.1 hx.2.2
      refine ⟨⟨?_,?_⟩,⟨rfl,x.1,hx.1,rfl⟩,hOutside⟩
      · intro h
        have hj : j₀ = j := congrArg Prod.fst h
        have hu : ψ x.1 = p1aSphereChartSource (u₀ l) x.2 := congrArg Prod.snd h
        exact hOutside ⟨hj.symm,⟨x.1,hx.1,hu⟩⟩
      · exact (hEq _ hx.1).symm.trans (hx.2.2.trans
          ((hExt l hl _ hx.2.1).trans (p1aSphereChartSource_core (G j) (u₀ l) x.2)))
  rw [hExact]
  exact IsAlgebraicallyBalanced.finset_biUnion hB hDisj

end
#print axioms p1a_no_triple_of_exact_patch
#print axioms p1a_gg_moving_left_of_model
end Poincare4DModern.Core
