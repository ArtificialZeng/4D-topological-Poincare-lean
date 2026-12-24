import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! From the genuine local sphere patch to exact deletion of its two
mixed source labels. Stationary discs are kept fixed; retained signs
are derived from the actual equality of the sphere's smooth germs. -/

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

/-- The sole mixed deletion set of one label (on all other pairs it is
empty). The distinction is of actual tagged source parameters, not
merely ambient image points. -/
def p1aMixedCut {ι : Type} (i₀ j₀ i j : ι)
    (a b : ClosedD2 × SphereS2) : Set (ClosedD2 × SphereS2) :=
  {p | i = i₀ ∧ j = j₀ ∧ p ∈ ({a,b} : Set (ClosedD2 × SphereS2))}

/-- Exact global mixed effect of replacement of one spherical patch.
The old patch met the entire stationary disc family at just its two
target points; the new patch misses the entire stationary family.
Every retained point, including the distinguished diagonal hit, lies
on an unchanged germ. -/
theorem Stage2BalancedDETData.mixed_effect_of_spherical_patch
    (S : Stage2BalancedDETData P δ) (G : GFamily (M := M) (K := K) (ι := ι))
    (i₀ j₀ : ι) (a b : ClosedD2 × SphereS2) (A : Set SphereS2)
    (ha : a ∈ S.excessMixed i₀ j₀) (hb : b ∈ S.excessMixed i₀ j₀)
    (haA : a.2 ∈ A) (hbA : b.2 ∈ A)
    (hapos : fgLocalSign S.F₁ S.G₁ i₀ j₀ a = 1)
    (hbneg : fgLocalSign S.F₁ S.G₁ i₀ j₀ b = -1)
    (hold : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A →
      (S.F₁ i).core x = (S.G₁ j₀).core y →
      i = i₀ ∧ (x,y) ∈ ({a,b} : Set (ClosedD2 × SphereS2)))
    (hnew : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A →
      (S.F₁ i).core x ≠ (G j₀).core y)
    (hOutside : ∀ j y, j ≠ j₀ ∨ y ∉ A → (G j).core y = (S.G₁ j).core y)
    (hGerm : ∀ j y, j ≠ j₀ ∨ y ∉ A →
      sphereLocalCoreMap4D (G j) y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ j) y) :
    (∀ i, (S.F₁ i).core (S.diag_dual_pt i).1.1 = (G i).core (S.diag_dual_pt i).1.2) ∧
    (∀ i, fgLocalSign S.F₁ G i i (S.diag_dual_pt i).1 = 1) ∧
    (∀ i j, fgLocalExcess S.F₁ G (fun i => (S.diag_dual_pt i).1) i j =
      S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b) ∧
    ∀ i j, SignedLocalReplacement
      (fgLocalExcess S.F₁ S.G₁ (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalExcess S.F₁ G (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalSign S.F₁ S.G₁ i j) (fgLocalSign S.F₁ G i j) := by
  classical
  have hCutOutside : ∀ i j (p : ClosedD2 × SphereS2),
      p ∈ S.excessMixed i j → p ∉ p1aMixedCut i₀ j₀ i j a b →
      j ≠ j₀ ∨ p.2 ∉ A := by
    intro i j p hp hn
    by_cases hj : j = j₀
    · subst j
      right
      intro hy
      have he := hold i p.1 p.2 hy hp.1
      exact hn ⟨he.1,rfl,he.2⟩
    · exact Or.inl hj
  have hDiagOutside (i : ι) : i ≠ j₀ ∨ (S.diag_dual_pt i).1.2 ∉ A := by
    by_cases hi : i = j₀
    · subst i
      right
      intro hA
      have hh := hold j₀ (S.diag_dual_pt j₀).1.1 (S.diag_dual_pt j₀).1.2 hA
        (S.diag_dual_pt j₀).2
      have hhi : j₀ = i₀ := hh.1
      subst i₀
      have heq : (S.diag_dual_pt j₀).1 ∈ ({a,b} : Set (ClosedD2 × SphereS2)) := hh.2
      rcases heq with ea | eb
      · exact ha.2 rfl ea.symm
      · exact hb.2 rfl eb.symm
    · exact Or.inl hi
  have hDiag (i : ι) : (S.F₁ i).core (S.diag_dual_pt i).1.1 = (G i).core (S.diag_dual_pt i).1.2 := by
    rw [hOutside _ _ (hDiagOutside i)]
    exact (S.diag_dual_pt i).2
  have hSign (i j : ι) (p : ClosedD2 × SphereS2)
      (ho : j ≠ j₀ ∨ p.2 ∉ A) :
      fgLocalSign S.F₁ G i j p = fgLocalSign S.F₁ S.G₁ i j p :=
    p1a_transverseSign_congr_nhds P.orient EventuallyEq.rfl (hGerm j p.2 ho)
  have hSet (i j : ι) : fgLocalExcess S.F₁ G (fun i => (S.diag_dual_pt i).1) i j =
      S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b := by
    ext p
    constructor
    · intro hp
      have ho : j ≠ j₀ ∨ p.2 ∉ A := by
        by_cases hj : j = j₀
        · subst j
          exact Or.inr (fun hA => hnew i p.1 p.2 hA hp.1)
        · exact Or.inl hj
      refine ⟨⟨hp.1.trans (hOutside j p.2 ho),hp.2⟩,?_⟩
      intro hc
      have hy : p.2 ∈ A := by
        rcases hc.2.2 with hpa|hpb
        · exact hpa.symm ▸ haA
        · exact hpb.symm ▸ hbA
      exact ho.elim (fun h => h hc.2.1) (fun h => h hy)
    · intro hp
      exact ⟨hp.1.1.trans (hOutside j p.2 (hCutOutside i j p hp.1 hp.2)).symm,hp.1.2⟩
  refine ⟨hDiag,fun i => (hSign i i _ (hDiagOutside i)).trans (S.diag_dual_pt_pos i),hSet,?_⟩
  intro i j
  change SignedLocalReplacement (S.excessMixed i j)
    (fgLocalExcess S.F₁ G (fun i => (S.diag_dual_pt i).1) i j)
    (fgLocalSign S.F₁ S.G₁ i j) (fgLocalSign S.F₁ G i j)
  rw [hSet]
  by_cases h : i = i₀ ∧ j = j₀
  · obtain ⟨rfl,rfl⟩ := h
    have hcut : p1aMixedCut i j i j a b = {a,b} := by ext p; simp [p1aMixedCut]
    rw [hcut]
    exact SignedLocalReplacement.delete_pair ha hb hapos hbneg
      (fun p hp => hSign i j p (hCutOutside i j p hp.1 (hcut.symm ▸ hp.2)))
  · have hcut : p1aMixedCut i₀ j₀ i j a b = ∅ := by
      ext p
      constructor
      · intro hp
        exact (h ⟨hp.1,hp.2.1⟩).elim
      · exact False.elim
    rw [hcut,Set.sdiff_empty]
    apply SignedLocalReplacement.of_eq rfl
    intro p hp
    exact hSign i j p (hCutOutside i j p hp (hcut.symm ▸ Set.notMem_empty p))

end

#print axioms Stage2BalancedDETData.mixed_effect_of_spherical_patch
end Poincare4DModern.Core
