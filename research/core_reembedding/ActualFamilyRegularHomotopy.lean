import ActualFamilyEndpointClearing
import SmoothRegularConcatenation

/-! The complete actual finite disk-clearing construction yields a single
jointly smooth proper compactly supported regular homotopy, while preserving
the full boundary fibers and source germs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualFamilyRegularHomotopy
open Set Filter Metric Topology
open FiniteActualDiskClearing FiniteFamilyDiskClearing ActualEndpointClearing CleanDiskExitArc
open ActualFamilyEndpointClearing
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]

theorem exists_actual_family_regular_homotopy
    {ι : Type*} [Fintype ι] [T2Space N]
    (δ : ι → ℂ → Ambient) (hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (hE : ∀ i,(E i).Finite) (hδ : ∀ i,ContDiffOn ℝ ∞ (δ i) (E i)ᶜ)
    (hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (fderiv ℝ (δ i) z))
    (hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (hq : ∀ i,‖q i‖=1) (hqE : ∀ i,q i∉E i)
    (hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (f : C(N,Ambient)) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (hproper : IsProperMap f)
    (hnormal : ∃ F : Set N,F.Finite ∧ (∀ x∉F,∀ y,f y=f x → y=x) ∧
      ∀ x∈F,DoubleDifferentialData f (f x))
    (hfinite : ∀ i,(interiorHits f (δ i)).Finite)
    (hordinary : ∀ i p,p∈interiorHits f (δ i) → p∉E i ∧
      ∀ x,f x=δ i p → ∀ y,f y=δ i p → y=x)
    (htransverse : ∀ i p,p∈interiorHits f (δ i) → ∀ x,f x=δ i p →
      Disjoint (LinearMap.range (fderiv ℝ (δ i) p).toLinearMap) (tangentPlane f x))
    (hnoTriples : ∀ i p,p∈interiorHits f (δ i) → δ i p∉otherDisks δ i)
    (γ : ι → ℝ → N) (hγ : ∀ i,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (γ i))
    (hγimm : ∀ i,IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (γ i) 0)
    (hboundary : ∀ i,(fun u : ℝ => f (γ i u))=ᶠ[𝓝 0]
      (fun u => δ i (boundaryCurve (q i) u)))
    (hexitUnique : ∀ i y,f y=δ i (q i) → y=γ i 0)
    (hexitTrans : ∀ i,¬ tangentPlane f (γ i 0)≤LinearMap.range (fderiv ℝ (δ i) (q i)).toLinearMap)
    (P : Set N) (hP : ∀ x∈P,f x∈boundaries δ) :
    ∃ g : C(N,Ambient),FamilyPosition g δ E q ∧
      (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      BoundaryAgreement f g δ ∧ SmoothRegularConcatenation.Step (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,Ambient)) P f g := by
  obtain ⟨g,hg,hclear,hH,hfix,hagree,hchain⟩ := exists_finite_family_clearing_of_actual_geometry
    δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother f hf himm hproper
    hnormal hfinite hordinary htransverse hnoTriples γ hγ hγimm hboundary hexitUnique hexitTrans P hP
  have hchain' : Relation.ReflTransGen
      (SmoothRegularConcatenation.Step (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,Ambient)) P) f g := hchain
  exact ⟨g,hg,hclear,hH,hfix,hagree,
    SmoothRegularConcatenation.step_of_finite_chain hf himm hproper hchain'⟩

end Poincare4D.CoreReembedding.ActualFamilyRegularHomotopy
