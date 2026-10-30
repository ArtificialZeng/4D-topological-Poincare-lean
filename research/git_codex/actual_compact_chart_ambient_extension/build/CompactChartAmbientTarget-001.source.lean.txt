import AnnularCompactMain
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SupportedExtension

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompactChartAmbientExtension
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The extension lives on the SAME X. Its support is the literal e-image of
the original compact coordinate support, never a newly chosen ambient support.
The full generic joint smooth extension is supplied by the existing DG API. -/
structure CompactChartAmbientData
    (e : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (Phi : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ))) (K : Set (ℂ × ℂ)) (U : Set X) where
  H : ℝ → Diffeomorph JFour JFour X X ∞
  joint_forward : ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × X => H q.1 q.2)
  joint_inverse : ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × X => (H q.1).symm q.2)
  initial : H 0=Diffeomorph.refl JFour X ∞
  coordinate_source : ∀ t,MapsTo (Phi t) e.source e.source
  coordinate_inverse_source : ∀ t,MapsTo (Phi t).symm e.source e.source
  coordinate_K : ∀ t,MapsTo (Phi t) K K
  coordinate_inverse_K : ∀ t,MapsTo (Phi t).symm K K
  chart_formula : ∀ t x,H t x=OpenPartialHomeomorph.extendById e.symm.toOpenPartialHomeomorph (Phi t) x
  inverse_chart_formula : ∀ t x,(H t).symm x=
    OpenPartialHomeomorph.extendById e.symm.toOpenPartialHomeomorph (Phi t).symm x
  conjugate : ∀ t p,p∈e.source → H t (e p)=e (Phi t p)
  conjugate_inverse : ∀ t p,p∈e.source → (H t).symm (e p)=e ((Phi t).symm p)
  fixed_coordinate : ∀ t p,p∈e.source → Phi t p=p → H t (e p)=e p
  support_compact : IsCompact (e '' K)
  support_closed : IsClosed (e '' K)
  support_in_U : e '' K⊆U
  outside_support : ∀ t x,x∉e '' K → H t x=x ∧ (H t).symm x=x

/-- Actual coordinate isotopy data and an original partial chart only.
Source/K invariance, smooth ambient extension and compact frontier control are
outputs. U may be arbitrary: no unnecessary U-open success input is added. -/
def compactChartAmbientExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (Phi : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
    (_hPhi : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Phi q.1 q.2))
    (_hPhiInv : ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Phi q.1).symm q.2))
    (_hPhi0 : Phi 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞)
    (K : Set (ℂ × ℂ)) (_hK : IsCompact K) (_hKs : K⊆e.source)
    (_hFix : ∀ t p,p∉K → Phi t p=p ∧ (Phi t).symm p=p)
    (U : Set X) (_hKU : e '' K⊆U),Nonempty (CompactChartAmbientData e Phi K U)

end Poincare4D.ActualCompactChartAmbientExtension
#print axioms Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget
