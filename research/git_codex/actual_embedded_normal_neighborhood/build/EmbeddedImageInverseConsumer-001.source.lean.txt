import RawEmbeddedNormalNeighborhoodConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- Explicit continuous inverse on the FULL open image, from the same raw inputs. -/
theorem rawEmbeddedNeighborhoodWithImageInverseConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (hinj : InjOn d S),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S⊆Ω ∧
      (∀ z∈Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ v : Fin 2→∀ z : ℂ, TangentSpace JFour (d z),
        (∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=> (⟨d z,v i z⟩ : TangentBundle JFour X)) Ω) ∧
        ∃ ρ : ℝ, 0<ρ ∧ ∃ H : ℂ × ℂ→X,
          ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0:ℂ) ρ) ∧
          (∀ z∈Ω, H (z,0)=d z) ∧
          (∀ z∈Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
            (∀ i, b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
            ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
              mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
              (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
              (∀ w : ℂ, L (0,w)=frameColumn (fun i=>v i z) w)) ∧
          (∀ p∈Ω ×ˢ ball (0:ℂ) ρ,
            Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
          IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0:ℂ) ρ) ∧
          IsOpenEmbedding (fun p : Ω ×ˢ ball (0:ℂ) ρ => H p.val) ∧
          ∃ e : (Ω ×ˢ ball (0:ℂ) ρ) ≃ₜ range (fun p : Ω ×ˢ ball (0:ℂ) ρ => H p.val),
            ∀ p, (e p).val = H p.val := by
  intro X _ _ _ _ d hd S hS _ himm hint hinj
  obtain ⟨Ω,hΩ,hSΩ,hr,hi,v,hv,ρ,hρ,H,hH,hzero,hjet,hfullrank,hlocal,hopen⟩ :=
    actualEmbeddedNormalNeighborhoodTarget_holds X d hd S hS himm hint hinj
  exact ⟨Ω,hΩ,hSΩ,hr,hi,v,hv,ρ,hρ,H,hH,hzero,hjet,hfullrank,hlocal,hopen,
    imageHomeomorph _ hopen,fun p => rfl⟩

end Poincare4D.ActualEmbeddedNormalNeighborhood

#print axioms Poincare4D.ActualEmbeddedNormalNeighborhood.rawEmbeddedNeighborhoodWithImageInverseConsumer
