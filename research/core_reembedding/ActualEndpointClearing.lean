import FiniteActualDiskClearing
import EndpointTangentRange

/-! Actual differential input for finite Casson clearing. The endpoint
charts and their global smooth parametrizations are constructed from the
original immersion; they are not geometric witnesses supplied by the caller. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ActualEndpointClearing
open Set Filter Metric Topology
open FiniteActualDiskClearing OrdinaryEndpointSource BoundaryEndpointSource CleanDiskExitArc
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]

/-- The actual tangent plane, expressed in the fixed Euclidean ambient
coordinates. It is a submodule, so transverse planes meet precisely at zero. -/
def tangentPlane (f : N → Ambient) (x : N) : Submodule ℝ Ambient :=
  LinearMap.range (((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap).comp
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)).toLinearMap

theorem tangentPlane_coe (f : N → Ambient) (x : N) :
    (tangentPlane f x : Set Ambient)=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) ''
        Set.range (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x) := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,rfl⟩
  · rintro ⟨w,⟨u,rfl⟩,rfl⟩
    exact ⟨u,rfl⟩

theorem parametrization_tangentPlane
    (a : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (x : N) (hxa : x∈a.source) (hax : a x=0)
    (f : N → Ambient) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (F : ℂ → Ambient) (hformula : ∀ y∈a.source,f y=F (a y)) :
    LinearMap.range (fderiv ℝ F 0).toLinearMap=tangentPlane f x := by
  apply SetLike.coe_injective
  exact (parametrization_tangent_range a x hxa hax f hf F hformula).trans
    (tangentPlane_coe f x).symm

/-- Genuine transverse intersection data construct the complete start
endpoint required by finite clearing, inside any prescribed open set. -/
theorem exists_start_data [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    (f : N → Ambient) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (δ : ℂ → Ambient) (p : ℂ) (x : N) (hxp : f x=δ p)
    (hunique : ∀ y,f y=δ p → y=x)
    (htrans : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap) (tangentPlane f x))
    (U : Set N) (hU : IsOpen U) (hxU : x∈U) :
    ∃ a : StartData f δ p,a.chart.source⊆U ∧ a.chart.symm 0=x := by
  obtain ⟨a,hxa,hax,haU,ha0,F,hF,_,hF0,hformula,hreg⟩ :=
    exists_ordinary_endpoint_source f hf himm x U hU hxU
  have hcenter : a.symm 0=x := by
    have he := a.left_inv hxa
    rw [hax] at he
    exact he
  have ht : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap)
      (LinearMap.range (fderiv ℝ F 0).toLinearMap) := by
    rw [parametrization_tangentPlane a x hxa hax f hf F hformula]
    exact htrans
  exact ⟨⟨a,ha0,F,hF,hF0.trans hxp,hformula,hreg,ht,
    fun y hy => (hunique y hy).trans hcenter.symm⟩,haU,hcenter⟩

/-- A genuine regular lift of the disk boundary and noncoincident tangent
planes construct the complete exit chart and its transverse direction. -/
theorem exists_exit_data [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    (f : N → Ambient) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ) (q : ℂ)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0)
    (hboundary : (fun u : ℝ => f (γ u))=ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hunique : ∀ y,f y=δ q → y=γ 0)
    (htrans : ¬ tangentPlane f (γ 0)≤LinearMap.range (fderiv ℝ δ q).toLinearMap)
    (U : Set N) (hU : IsOpen U) (hγU : γ 0∈U) :
    ∃ b : ExitData f δ q,b.chart.source⊆U ∧ b.chart.symm 0=γ 0 := by
  obtain ⟨b,hγb,hb0,hbU,hbt,_,F,hF,_,hF0,hformula,_,hshared⟩ :=
    exists_boundary_endpoint_source f hf himm γ hγ hγimm U hU hγU
  have hcenter : b.symm 0=γ 0 := by
    have he := b.left_inv hγb
    rw [hb0] at he
    exact he
  have hFboundary := hshared.trans hboundary
  have hFq : F 0=δ q := by
    simpa only [Complex.ofReal_zero,boundaryCurve_zero] using hFboundary.self_of_nhds
  have hnon : ¬ Set.range (fderiv ℝ F 0)⊆Set.range (fderiv ℝ δ q) := by
    intro hh
    apply htrans
    rw [← parametrization_tangentPlane b (γ 0) hγb hb0 f hf F hformula]
    exact hh
  exact ⟨⟨b,hbt,F,hF,hFq,hformula,
    boundary_germ_transverse F δ hF hδ q hFboundary hnon,hFboundary,
    fun y hy => (hunique y hy).trans hcenter.symm⟩,hbU,hcenter⟩

/-- Finite whole-disk clearing from actual differential geometry. All
start and exit charts, all global endpoint parametrizations, clean exit
arcs, half-plane source charts and the finite sequence of actual Casson
moves are constructed in the proof. -/
theorem exists_finite_clearing_of_actual_geometry
    [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (E : Set ℂ) (hE : E.Finite)
    (hδunique : ∀ z,‖z‖≤1 → z∉E → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (q : ℂ) (hq : ‖q‖=1) (hqE : q∉E)
    (f : C(N,Ambient)) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (hproper : IsProperMap f)
    (hnormal : ∃ F : Set N,F.Finite ∧ (∀ x∉F,∀ y,f y=f x → y=x) ∧
      ∀ x∈F,DoubleDifferentialData f (f x))
    (hfinite : (interiorHits f δ).Finite)
    (hordinary : ∀ p∈interiorHits f δ,p∉E ∧
      ∀ x,f x=δ p → ∀ y,f y=δ p → y=x)
    (htransverse : ∀ p∈interiorHits f δ,∀ x,f x=δ p →
      Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap) (tangentPlane f x))
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0)
    (hboundary : (fun u : ℝ => f (γ u))=ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hexitUnique : ∀ y,f y=δ q → y=γ 0)
    (hexitTrans : ¬ tangentPlane f (γ 0)≤LinearMap.range (fderiv ℝ δ q).toLinearMap)
    (P : Set N) (hP : ∀ x∈P,f x∈δ '' sphere (0 : ℂ) 1) :
    ∃ g : C(N,Ambient),Position g δ E q ∧
      Disjoint (range g) (δ '' ball (0 : ℂ) 1) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      Relation.ReflTransGen (RegularStep P) f g := by
  have hinterior : ∀ p∈interiorHits f δ,p∉E ∧ Nonempty (StartData f δ p) := by
    intro p hp
    obtain ⟨x,hx⟩ := hp.2
    obtain ⟨a,_,_⟩ := exists_start_data f hf himm δ p x hx
      ((hordinary p hp).2 x hx) (htransverse p hp x hx) univ isOpen_univ (mem_univ x)
    exact ⟨(hordinary p hp).1,⟨a⟩⟩
  obtain ⟨b,_,_⟩ := exists_exit_data f hf himm δ hδ q γ hγ hγimm hboundary
    hexitUnique hexitTrans univ isOpen_univ (mem_univ (γ 0))
  have hposition : Position f δ E q :=
    ⟨hf,himm,hproper,hnormal,hfinite,hinterior,⟨b⟩⟩
  obtain ⟨g,hg,hclear,hH,hfix,hchain⟩ := exists_finite_clearing
    δ hδ hδimm E hE hδunique q hq hqE f hposition P hP
  exact ⟨g,hg,no_interior_intersections hclear,hH,hfix,hchain⟩

end Poincare4D.CoreReembedding.ActualEndpointClearing
