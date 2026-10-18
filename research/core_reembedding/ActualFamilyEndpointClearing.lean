import ActualEndpointClearing
import FiniteFamilyDiskClearing

/-! Actual differential input for finite clearing of a family of disks
with finitely many corners. Endpoint charts are constructed, and the finite
clearing theorem supplies protection against all the other disk images. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ActualFamilyEndpointClearing
open Set Filter Metric Topology
open FiniteActualDiskClearing FiniteFamilyDiskClearing ActualEndpointClearing CleanDiskExitArc
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]

/-- Only the original disk's smooth germ at the selected ordinary boundary
point is needed to construct its exit data; other boundary corners remain. -/
theorem exists_piecewise_exit_data
    (f : N → Ambient) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (δ : ℂ → Ambient) (E : Set ℂ) (hE : E.Finite) (hδ : ContDiffOn ℝ ∞ δ Eᶜ)
    (q : ℂ) (hq : q∉E)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0)
    (hboundary : (fun u : ℝ => f (γ u))=ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hunique : ∀ y,f y=δ q → y=γ 0)
    (htrans : ¬ tangentPlane f (γ 0)≤LinearMap.range (fderiv ℝ δ q).toLinearMap) :
    Nonempty (ExitData f δ q) := by
  obtain ⟨D,hD,_,hDgerm⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      isCompact_singleton hE.isClosed.isOpen_compl (singleton_subset_iff.mpr hq) hδ
  have he : D=ᶠ[𝓝 q] δ := by simpa only [nhdsSet_singleton] using hDgerm
  have hDq : D q=δ q := he.self_of_nhds
  have hDf : fderiv ℝ D q=fderiv ℝ δ q := he.fderiv_eq
  have hb : Tendsto (boundaryCurve q) (𝓝 (0 : ℝ)) (𝓝 q) := by
    simpa only [boundaryCurve_zero] using (contDiff_boundaryCurve q).continuous.tendsto 0
  have hbe : (fun u : ℝ => D (boundaryCurve q u))=ᶠ[𝓝 0]
      (fun u => δ (boundaryCurve q u)) := he.comp_tendsto hb
  have hshared : (fun u : ℝ => f (γ u))=ᶠ[𝓝 0]
      (fun u => D (boundaryCurve q u)) := hboundary.trans hbe.symm
  have hu : ∀ y,f y=D q → y=γ 0 := fun y hy => hunique y (hy.trans hDq)
  have ht : ¬ tangentPlane f (γ 0)≤LinearMap.range (fderiv ℝ D q).toLinearMap := by
    rwa [hDf]
  obtain ⟨b,_,_⟩ := exists_exit_data f hf himm D hD q γ hγ hγimm hshared hu ht
    univ isOpen_univ (mem_univ (γ 0))
  refine ⟨⟨b.chart,b.zero_mem,b.param,b.smooth,b.center.trans hDq,b.formula,?_,
    Filter.EventuallyEq.trans b.boundary hbe,?_⟩⟩
  · simpa only [hDf] using b.transverse
  · intro y hy
    exact b.unique y (hy.trans hDq.symm)

/-- A finite family of genuinely immersed disks, allowing finitely many
corner parameters, is cleared by an actual finite regular-homotopy chain.
The hypotheses are original differential geometry and general position,
not endpoint charts, a selected clean arc, a next move or a final map. -/
theorem exists_finite_family_clearing_of_actual_geometry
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
      BoundaryAgreement f g δ ∧ Relation.ReflTransGen (RegularStep P) f g := by
  have hpositions (i : ι) : Position f (δ i) (E i) (q i) := by
    have hinterior : ∀ p∈interiorHits f (δ i),p∉E i ∧ Nonempty (StartData f (δ i) p) := by
      intro p hp
      obtain ⟨x,hx⟩ := hp.2
      obtain ⟨a,_,_⟩ := exists_start_data f hf himm (δ i) p x hx
        ((hordinary i p hp).2 x hx) (htransverse i p hp x hx) univ isOpen_univ (mem_univ x)
      exact ⟨(hordinary i p hp).1,⟨a⟩⟩
    exact ⟨hf,himm,hproper,hnormal,hfinite i,hinterior,
      exists_piecewise_exit_data f hf himm (δ i) (E i) (hE i) (hδ i) (q i) (hqE i)
        (γ i) (hγ i) (hγimm i) (hboundary i) (hexitUnique i) (hexitTrans i)⟩
  exact exists_finite_family_clearing δ hδcont E hE hδ hδimm hδunique hcross
    q hq hqE hqother f ⟨hpositions,hnoTriples⟩ P hP

end Poincare4D.CoreReembedding.ActualFamilyEndpointClearing
