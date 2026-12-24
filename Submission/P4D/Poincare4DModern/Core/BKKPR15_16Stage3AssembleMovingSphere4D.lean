import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereMixedDeletion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereGGBookkeeping4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A genuine local smooth sphere replacement, whose geometric properties
are supplied by the full-guide model move, produces the actual next
Stage2BalancedDETData. No global algebraic, control or diagonal data of
the next state are assumed. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Replace just the chosen spherical sheet. -/
def Stage2BalancedDETData.replaceSphereFamily (S : Stage2BalancedDETData P δ)
    (j₀ : ι) (Gm : CInfFramedSphere M K) : ι → CInfFramedSphere M K := by
  classical
  exact fun j => if j = j₀ then Gm else S.G₁ j

lemma Stage2BalancedDETData.replaceSphereFamily_self
    (S : Stage2BalancedDETData P δ) (j₀ : ι) (Gm : CInfFramedSphere M K) :
    S.replaceSphereFamily j₀ Gm j₀ = Gm := by
  classical
  simp [Stage2BalancedDETData.replaceSphereFamily]

lemma Stage2BalancedDETData.replaceSphereFamily_ne
    (S : Stage2BalancedDETData P δ) (j₀ : ι) (Gm : CInfFramedSphere M K) (i : ι) (h : i ≠ j₀) :
    S.replaceSphereFamily j₀ Gm i = S.G₁ i := by
  classical
  simp [Stage2BalancedDETData.replaceSphereFamily,h]

/-- The global next state obtained by the actual local moving-sphere
patch. Both GG orderings, all FF/FG invariants, regularity, smallness,
local finiteness, boundary and distinguished labels are derived. -/
theorem Stage2BalancedDETData.exists_after_moving_sphere_patch
    (S : Stage2BalancedDETData P δ) (j₀ i₀ : ι)
    (Gm : CInfFramedSphere M K) (A : Set SphereS2)
    (a b : ClosedD2 × SphereS2)
    (ha : a ∈ S.excessMixed i₀ j₀) (hb : b ∈ S.excessMixed i₀ j₀)
    (haA : a.2 ∈ A) (hbA : b.2 ∈ A)
    (hapos : fgLocalSign S.F₁ S.G₁ i₀ j₀ a = 1)
    (hbneg : fgLocalSign S.F₁ S.G₁ i₀ j₀ b = -1)
    (holdFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A →
      (S.F₁ i).core x = (S.G₁ j₀).core y →
      i = i₀ ∧ (x,y) ∈ ({a,b} : Set (ClosedD2 × SphereS2)))
    (hnewFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A → (S.F₁ i).core x ≠ Gm.core y)
    (holdGG : ∀ i j, ∀ p ∈ ggLocalSet S.G₁ i j,
      ¬(i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A))
    (hout : ∀ y ∉ A, Gm.core y = (S.G₁ j₀).core y)
    (hgerm : ∀ y ∉ A,
      sphereLocalCoreMap4D Gm y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ j₀) y)
    (hGbij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Gm.framing (x,v)) ∘ sphereLocalFramedMap4D Gm x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (U : Set M) (E : ι → Set M)
    (hU : Disjoint U (⋃ i, Set.range (P.boundary i).map))
    (hEsmall : ∀ i, HasControlDiameter r δ (E i)) (hElf : LocallyFinite E)
    (hEold : ∀ i, Stage3InitialCarrier S i ⊆ E i)
    (hUsub : U ⊆ E j₀)
    (hGrange : Set.range Gm.framing ⊆ Set.range (S.G₁ j₀).framing ∪ U)
    (hOldPatch : (S.G₁ j₀).core '' A ⊆ U)
    (hNewPatch : Gm.core '' A ⊆ U)
    (hLeft : let G := S.replaceSphereFamily j₀ Gm
      ∀ j, IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A j₀ j)
        (ggLocalSign (P := P) G j₀ j))
    (hBoth : let G := S.replaceSphereFamily j₀ Gm
      IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ A j₀ j₀)
        (ggLocalSign (P := P) G j₀ j₀))
    (hTriple : let G := S.replaceSphereFamily j₀ Gm
      ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
        sheetCore S.F₁ G a = sheetCore S.F₁ G b → sheetCore S.F₁ G a ≠ sheetCore S.F₁ G c) :
    ∃ V : Stage2BalancedDETData P δ,
      (∀ i, V.F₁ i = S.F₁ i) ∧
      V.G₁ = S.replaceSphereFamily j₀ Gm ∧
      (∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1) ∧
      (∀ i j, V.excessMixed i j = S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b) ∧
      (∀ i, Stage3InitialCarrier V i ⊆ E i) ∧
      (∀ i, CoreEditSupported (S.G₁ i).core (V.G₁ i).core U) := by
  classical
  let G := S.replaceSphereFamily j₀ Gm
  have hSelf : G j₀ = Gm := S.replaceSphereFamily_self j₀ Gm
  have hOther (i : ι) (hi : i ≠ j₀) : G i = S.G₁ i := S.replaceSphereFamily_ne j₀ Gm i hi
  have hOutG (i : ι) (y : SphereS2) (ho : i ≠ j₀ ∨ y ∉ A) :
      (G i).core y = (S.G₁ i).core y := by
    by_cases hi : i = j₀
    · subst i
      rw [hSelf]
      exact hout y (ho.resolve_left (by simp))
    · rw [hOther i hi]
  have hGermG (i : ι) (y : SphereS2) (ho : i ≠ j₀ ∨ y ∉ A) :
      sphereLocalCoreMap4D (G i) y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ i) y := by
    by_cases hi : i = j₀
    · subst i
      rw [hSelf]
      exact hgerm y (ho.resolve_left (by simp))
    · rw [hOther i hi]
  have hnew (i : ι) (x : ClosedD2) (y : SphereS2) (hy : y ∈ A) :
      (S.F₁ i).core x ≠ (G j₀).core y := by
    rw [hSelf]; exact hnewFG i x y hy
  obtain ⟨hDiag,hDiagSign,hExcess,hFG⟩ :=
    S.mixed_effect_of_spherical_patch G i₀ j₀ a b A ha hb haA hbA hapos hbneg
      holdFG hnew hOutG hGermG
  have hGG := S.gg_signed_edits_of_sphere_patch G j₀ A holdGG
    (fun i y h => hOutG i y (not_and_or.mp h))
    (fun i y h => hGermG i y (not_and_or.mp h)) hLeft hBoth
  have hGReg (i : ι) (x : SphereS2) (v : ClosedD2) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((G i).framing (x,v)) ∘ sphereLocalFramedMap4D (G i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))) := by
    by_cases hi : i = j₀
    · subst i; rw [hSelf]; exact hGbij x v
    · rw [hOther i hi]; exact S.G₁_bij i x v
  have hGr (i : ι) : Set.range (G i).framing ⊆ Set.range (S.G₁ i).framing ∪ U := by
    by_cases hi : i = j₀
    · subst i; rw [hSelf]; exact hGrange
    · rw [hOther i hi]; exact Set.subset_union_left
  have hFc (i : ι) : Set.range (S.F₁ i).framing ⊆ E i := Set.subset_union_left.trans (hEold i)
  have hGc (i : ι) : Set.range (G i).framing ⊆ E i := by
    by_cases hi : i = j₀
    · subst i; exact (hGr j₀).trans (Set.union_subset (Set.subset_union_right.trans (hEold j₀)) hUsub)
    · rw [hOther i hi]; exact Set.subset_union_right.trans (hEold i)
  let V := S.after_signed_local_edit S.F₁ G U E hU hEsmall hElf hFc hGc
    (fun _ => Set.subset_union_left) (fun _ => Set.subset_union_left) hGr
    S.F₁_bij hGReg hDiag hDiagSign
    (fun _ _ => SignedLocalReplacement.of_eq rfl (fun _ _ => rfl))
    hGG hFG hTriple
  have hVex (i j : ι) : V.excessMixed i j =
      fgLocalExcess S.F₁ G (fun i => (S.diag_dual_pt i).1) i j := rfl
  refine ⟨V,fun _ => rfl,rfl,fun _ => rfl,fun i j => (hVex i j).trans (hExcess i j),?_,?_⟩
  · intro i
    exact Set.union_subset (hFc i) (hGc i)
  · intro i y
    by_cases hi : i = j₀
    · subst i
      change (G j₀).core y = (S.G₁ j₀).core y ∨
        ((S.G₁ j₀).core y ∈ U ∧ (G j₀).core y ∈ U)
      rw [hSelf]
      by_cases hy : y ∈ A
      · exact Or.inr ⟨hOldPatch ⟨y,hy,rfl⟩,hNewPatch ⟨y,hy,rfl⟩⟩
      · exact Or.inl (hout y hy)
    · left
      change (G i).core y = (S.G₁ i).core y
      rw [hOther i hi]

end
#print axioms Stage2BalancedDETData.exists_after_moving_sphere_patch
end Poincare4DModern.Core
