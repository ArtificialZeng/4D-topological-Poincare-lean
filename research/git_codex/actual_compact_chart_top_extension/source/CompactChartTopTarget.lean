import CompactChartAmbientCore
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompactChartTopExtension
open Set Function Filter Topology

variable {E X P : Type} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace P] [T2Space X]

/-- Pure TOP family on the SAME X. The compact bound is the literal e-image
of the original K, not a claim of minimal topological support equality. -/
structure CompactChartTopData (e : OpenPartialHomeomorph E X)
    (Phi : P → E ≃ₜ E) (K : Set E) where
  H : P → X ≃ₜ X
  joint_forward : Continuous (fun q : P × X => H q.1 q.2)
  joint_inverse : Continuous (fun q : P × X => (H q.1).symm q.2)
  coordinate_source : ∀ p, MapsTo (Phi p) e.source e.source
  coordinate_inverse_source : ∀ p, MapsTo (Phi p).symm e.source e.source
  coordinate_K : ∀ p, MapsTo (Phi p) K K
  coordinate_inverse_K : ∀ p, MapsTo (Phi p).symm K K
  coordinate_inverse_fixed : ∀ p z, z∉K → (Phi p).symm z=z
  chart_formula : ∀ p x, H p x=OpenPartialHomeomorph.extendById e.symm (Phi p) x
  inverse_chart_formula : ∀ p x,
    (H p).symm x=OpenPartialHomeomorph.extendById e.symm (Phi p).symm x
  conjugate : ∀ p z, z∈e.source → H p (e z)=e (Phi p z)
  conjugate_inverse : ∀ p z, z∈e.source → (H p).symm (e z)=e ((Phi p).symm z)
  identity : ∀ p, Phi p=Homeomorph.refl E → H p=Homeomorph.refl X
  fixed_coordinate : ∀ p z, z∈e.source → Phi p z=z → H p (e z)=e z
  inverse_fixed_coordinate : ∀ p z, z∈e.source → Phi p z=z → (H p).symm (e z)=e z
  support_compact : IsCompact (e '' K)
  support_closed : IsClosed (e '' K)
  support_in_target : e '' K⊆e.target
  outside_support : ∀ p x, x∉e '' K → H p x=x ∧ (H p).symm x=x

/-- No manifold, normed space, successful mapsTo or extension input. Even
inverse off-K fixation is derived from the homeomorphisms and forward fixation. -/
def compactChartTopExtensionTarget : Prop :=
  ∀ (E X P : Type) [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace P] [T2Space X]
    (e : OpenPartialHomeomorph E X) (Phi : P → E ≃ₜ E)
    (_hPhi : Continuous (fun q : P × E => Phi q.1 q.2))
    (_hPhiInv : Continuous (fun q : P × E => (Phi q.1).symm q.2))
    (K : Set E) (_hK : IsCompact K) (_hKs : K⊆e.source)
    (_hfix : ∀ p z, z∉K → Phi p z=z), Nonempty (CompactChartTopData e Phi K)

end Poincare4D.ActualCompactChartTopExtension
#print axioms Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget
