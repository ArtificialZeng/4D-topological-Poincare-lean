import HalfDiskActualClearing
import ClearedBoundaryTransfer

/-! A continuous original filling and actual raw boundary bands produce a
cleared same filling, literal Whitney BoundaryData and a whole-source weak
move. Initial clean interiors and endpoint/Position witnesses are not inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyExit
open Set Filter Metric Topology Function
open WhitneyFillingPosition WhitneyBoundaryRealization CleanArcRealization
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open CoreReembedding.FiniteActualDiskClearing CoreReembedding.FiniteFamilyDiskClearing
open CoreReembedding.BoundaryWhitneyMove CoreReembedding.FiniteWhitneyCancellation
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold

/-- The finite-clearing result is actually consumed to produce the boundary
model and exact whole-source weak Whitney move, retaining the cleared surface's
proper regular chain and complete original boundary fibers and source germs. -/
theorem exists_halfDisk_weak_whitney_move
    {X : Type*} [TopologicalSpace X] [T2Space X]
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
    (m : C(X,FourSpace)) (b : OpenPartialHomeomorph X Plane)
    (hbtarget : ∀ t∈Icc (-1 : ℝ) 1, (t : Plane)∈b.target)
    (hbformula : ∀ u∈b.target, data.χ u = m (b.symm u))
    (Jb : Set ℝ) (hJb : IsOpen Jb) (hIJb : Icc (-1 : ℝ) 1 ⊆ Jb)
    (hbshared : ∀ t∈Jb, data.χ (t : Plane) = σ (t : Plane))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → FourSpace, ContDiff ℝ ∞ g ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedHalfDisk, ‖g z - δ z‖ < ε) ∧
      (∃ J : Set Plane, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn g σ J) ∧
      ∃ E : Set Plane, E.Finite ∧ E ⊆ closedHalfDisk ∧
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
              (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) k ∧
            ∃ D : BoundaryData (range k) m,
              (∀ z : Base D.η, D.disk z = g z.val) ∧ range D.patch ⊆ b.source ∧
              ∃ C : Set X, IsCompact C ∧ C ⊆ range D.patch ∧
                ∃ G : C(ℝ × X,FourSpace),
                  (∀ t x, t≤0 → G (t,x) = m x) ∧
                  (∀ t x, x∉C → G (t,x) = m x) ∧
                  (∀ t x, 1≤t → G (t,x) = G (1,x)) ∧
                  ∀ x, G (1,x)∈range k ↔ x∉range D.patch ∧ m x∈range k := by
  obtain ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,_,_,_,_,_,_,
      hpint,hpboundary,q,hq,hqE,k,hk,hclear,hhom,hfix,hba,hfib,hgerm,hchain⟩ :=
    exists_halfDisk_actual_clearing δ σ f hδ hσ hboundary hσimm hσinj
      hf hproper hfimm hfself hnormal data hε
  have hclearUnit : ∀ i : Unit,
      Disjoint (range k) ((fun _ : Unit => g ∘ phi) i '' ball (0 : Plane) 1) := by
    intro _
    change Disjoint (range k) ((g ∘ phi) '' ball (0 : Plane) 1)
    rw [hpint]
    exact hclear
  have hfamily : FamilyPosition k (fun _ : Unit => g ∘ phi)
      (fun _ => exceptionalParameters E) (fun _ => q) := by
    refine ⟨fun _ => hk,?_⟩
    intro i p hp
    exact False.elim (Set.disjoint_left.mp (hclearUnit i) hp.2
      ⟨p,mem_ball_zero_iff.mpr hp.1,rfl⟩)
  have hboundaryImage : ∀ z∈halfBoundary,
      σ z∈(g ∘ phi) '' sphere (0 : Plane) 1 := by
    intro z hz
    rw [hpboundary]
    exact ⟨z,hz,rfl⟩
  have hinteriorImage : ∀ z : Plane, ‖z‖<1 → 0<z.im →
      g z∈(g ∘ phi) '' ball (0 : Plane) 1 := by
    intro z hz him
    rw [hpint]
    exact ⟨z,⟨hz,him⟩,rfl⟩
  obtain ⟨D,hDdisk,hDpatch,C,hC,hCpatch,G,hstart,houtside,hstable,hlast⟩ :=
    exists_boundaryData_and_move_of_family_clearing
      (fun _ : Unit => g ∘ phi) (fun _ => exceptionalParameters E) (fun _ => q) ()
      (⟨f,hf.continuous⟩ : C(Plane,FourSpace)) k hfamily hclearUnit hba
      data.a m b σ data.χ data.S hσ data.smoothχ data.smoothS
      data.movingClean data.stationaryClean data.cornerMinus data.cornerPlus
      data.target data.formula data.J data.openJ data.intervalJ data.shared
      data.fullFiber data.diameterAvoid hbtarget hbformula Jb hJb hIJb hbshared
      (⟨g,hg.continuous⟩ : C(Plane,FourSpace)) J hJ hΓJ hagree
      hboundaryImage hinteriorImage
  exact ⟨g,hg,hgimm,hgsmall,⟨J,hJ,hΓJ,hagree⟩,E,hE,hEH,hpint,hpboundary,
    q,hq,hqE,k,hk,hclear,hhom,hfix,hba,hfib,hgerm,hchain,D,hDdisk,hDpatch,
    C,hC,hCpatch,G,hstart,houtside,hstable,hlast⟩

end Poincare4D.WhitneyExit
