import HalfDiskActualPosition
import SingleDiskClearing

/-! From a continuous filling and the original stationary boundary geometry
to an actual cleared half-disk. All finite intersections, start charts and
the boundary exit are constructed for the same final disk before clearing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyExit
open Set Filter Metric Topology Function
open WhitneyFillingPosition WhitneyBoundaryRealization CleanArcRealization
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open CoreReembedding.FiniteActualDiskClearing CoreReembedding.FiniteFamilyDiskClearing
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold

/-- A continuous filling with the original raw stationary band is replaced
by a close smooth half-disk whose entire interior is cleared by a finite
chain of proper regular moves of the stationary surface. The complete
original boundary fibres and their source germs remain unchanged. -/
theorem exists_halfDisk_actual_clearing
    (δ σ : Plane → FourSpace) (f : Plane → FourSpace)
    (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    (hboundary : EqOn δ σ halfBoundary)
    (hσimm : ∀ z ∈ halfBoundary, Injective (fderiv ℝ σ z))
    (hσinj : InjOn σ halfBoundary)
    (hf : ContDiff ℝ ∞ f) (hproper : IsProperMap f)
    (hfimm : ∀ x, Injective (fderiv ℝ f x))
    (hfself : ∀ p : FourSpace, p.1 ≠ p.2 → f p.1 = f p.2 →
      Injective (fderiv ℝ (difference f f) p))
    (hnormal : ∃ F : Set Plane, F.Finite ∧
      (∀ x∉F, ∀ y, f y = f x → y = x) ∧
      ∀ x∈F, DoubleDifferentialData (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) (f x))
    (data : PreClearingBandData 𝓘(ℝ,Plane) f σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → FourSpace, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedHalfDisk, ‖g z - δ z‖ < ε) ∧
      (∃ J : Set Plane, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn g σ J) ∧
      ∃ E : Set Plane, E.Finite ∧ E ⊆ closedHalfDisk ∧
        (∀ z ∈ closedHalfDisk \ E, ∀ w ∈ closedHalfDisk, g w = g z → w = z) ∧
        (exceptionalParameters E).Finite ∧
        ContinuousOn (g ∘ phi) (closedBall (0 : Plane) 1) ∧
        ContDiffOn ℝ ∞ (g ∘ phi) (exceptionalParameters E)ᶜ ∧
        (∀ z : Plane, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          Injective (fderiv ℝ (g ∘ phi) z)) ∧
        (∀ z : Plane, ‖z‖ ≤ 1 → z ∉ exceptionalParameters E →
          ∀ w : Plane, ‖w‖ ≤ 1 → (g ∘ phi) w = (g ∘ phi) z → w = z) ∧
        (g ∘ phi) '' ball (0 : Plane) 1 = g '' openHalfDisk ∧
        (g ∘ phi) '' sphere (0 : Plane) 1 = σ '' halfBoundary ∧
        ∃ q : Plane, ‖q‖ = 1 ∧ q ∉ exceptionalParameters E ∧
          ∃ k : C(Plane,FourSpace),
            Position k (g ∘ phi) (exceptionalParameters E) q ∧
            Disjoint (range k) (g '' openHalfDisk) ∧
            Nonempty ((⟨f,hf.continuous⟩ : C(Plane,FourSpace)).HomotopyRel k
              (f ⁻¹' (σ '' halfBoundary))) ∧
            (∀ x ∈ f ⁻¹' (σ '' halfBoundary), k x = f x) ∧
            BoundaryAgreement f k (fun _ : Unit => g ∘ phi) ∧
            (∀ x y, y ∈ σ '' halfBoundary → (k x = y ↔ f x = y)) ∧
            (∀ x, f x ∈ σ '' halfBoundary → k =ᶠ[𝓝 x] f) ∧
            Relation.ReflTransGen (RegularStep (f ⁻¹' (σ '' halfBoundary)))
              (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) k := by
  obtain ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,hunique,
      hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hpboundary,q,hq,hqE,hpos⟩ :=
    exists_halfDisk_actual_position δ σ f hδ hσ hboundary hσimm hσinj
      hf hproper hfimm hfself hnormal data hε
  have hbimage : (g ∘ phi) '' sphere (0 : Plane) 1 = σ '' halfBoundary := by
    rw [hpboundary]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hagree (hΓJ hz)).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,hagree (hΓJ hz)⟩
  obtain ⟨k,hk,hclear,hhom,hfix,hba,hfib,hgerm,hchain⟩ :=
    SingleDiskClearing.exists_single_disk_clearing (g ∘ phi) hpcont
      (exceptionalParameters E) hpE hpsmooth hpimm hpunique q hq hqE
      (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) hpos
  rw [hpint] at hclear
  rw [hbimage] at hhom hfix hfib hgerm hchain
  exact ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,hunique,
    hpE,hpcont,hpsmooth,hpimm,hpunique,hpint,hbimage,q,hq,hqE,k,hk,
    hclear,hhom,hfix,hba,hfib,hgerm,hchain⟩

end Poincare4D.WhitneyExit
