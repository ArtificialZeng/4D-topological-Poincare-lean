import NoncompactRelativeDiskMove
import ManifoldNormalDiskClearing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ManifoldArcRealization.Noncompact
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport ActualArcWholeMove ActualArcDiskClearing CassonNormalPreservation
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ ℂ H}
variable [T2Space M] [CompactlyCoherentSpace M]

/-- Actual local-germ geometric data construct the same whole-source relative
move and its final finite normal-crossing data; no final normal data are input. -/
theorem exists_actual_manifold_normal_disk_clearing_within
    {P : Type*} [TopologicalSpace P]
    [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] 
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    {β f₀ f₁ : Plane → M}
    {Uβ U₀ U₁ : Set Plane} (hUβ : IsOpen Uβ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hβ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ β Uβ)
    (hf₀ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₀ U₀) (hf₁ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₁ U₁)
    (hTβ : Complex.ofReal '' Icc (0:ℝ) 1⊆Uβ) (hU₀0 : (0:Plane)∈U₀) (hU₁0 : (0:Plane)∈U₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t∈Icc (0 : ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,Plane) J β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,Plane) J f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,Plane) J f₁ 0 Complex.I∉LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I))
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha₀ : (0 : Plane)∈a₀.target) (hb₀ : (0 : Plane)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,M)) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I J f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=β 0 → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=β 1 → x=b₀.symm 0)
    (hinterior : ∀ t∈Ioo (0 : ℝ) 1,β (t : Plane)∉range f)
    (δ : P → M) (hδclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P ActualArcDiskClearing.AuxiliaryHalfPlane)
    (hδcoord : ∀ p∈d.source,δ p=β (d p).val)
    (hδfibers : ∀ p t,t∈Icc (0 : ℝ) 1 → δ p=β (t : Plane) →
      p∈d.source ∧ (d p).val=(t : Plane))
    {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x∉E₀,∀ y,f y=f x → y=x)
    (hdouble : ∀ x∈E₀,DoubleDifferentialData f (f x))
    (O : Set M) (hO : IsOpen O)
    (hOarc : ∀ t∈Icc (0:ℝ) 1,β (t:Plane)∈O)
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U) :
    ManifoldNormalClearingResult (I:=I) (J:=J) f δ β O U b₀.source := by
  obtain ⟨L,a,b,C,_,_,_,haU,hbV,hCβ,hmove⟩ :=
    exists_actual_manifold_clean_disk_move_within hdim metric
      hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0 hβinj hβreg
      hstart hf₀reg htrans hexit hshared a₀ b₀ ha₀ hb₀ hab₀
      f hf himm hproper hca hcb hcenter₀ hcenter₁ hinterior
      δ hδclosed d hδcoord hδfibers O hO hOarc U hU hcenterU
  exact normal_result_of_relative_manifold_move f δ hE₀ hunique hdouble
    a b C β hCβ O hmove haU hbV


end Poincare4D.ManifoldArcRealization.Noncompact
