import TopChunkTarget
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism

/-- C3 instance: a continuous map, injective on an open set of ℝ⁴, into the lower face,
avoiding the side, has open image in the lower face. Uses only `lower_manifold`. -/
theorem revH6_lower_open_image {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Euclidean4 P] {U : Opens P} (Z : RelTriad U) (c : TopCertificate Z)
    {V : Set Euclidean4} (hV : IsOpen V) (f : Euclidean4 → Z.lower)
    (hf : ContinuousOn f V) (hinj : InjOn f V) (hside : ∀ v ∈ V, (f v).val ∉ Z.side) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, -⟩ := c.lower_manifold (f x) (hside x hx)
  set W' : Set Euclidean4 := V ∩ f ⁻¹' e.source with hW'
  have hW'open : IsOpen W' := hf.isOpen_inter_preimage hV e.open_source
  have hcont : ContinuousOn (fun v => e (f v)) W' :=
    e.continuousOn.comp (hf.mono inter_subset_left) (fun v hv => hv.2)
  have hinj' : InjOn (fun v => e (f v)) W' := by
    intro a ha b hb hab
    exact hinj ha.1 hb.1 (e.injOn ha.2 hb.2 hab)
  have himg := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hW'open hcont hinj'
  have hsub : f '' W' ⊆ e.source := by rintro _ ⟨v, hv, rfl⟩; exact hv.2
  have hopen : IsOpen (f '' W') := by
    rw [← e.isOpen_image_iff_of_subset_source hsub, image_image]; exact himg
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨x, ⟨hx, hxe⟩, rfl⟩)
    (image_mono inter_subset_left)

#print axioms revH6_lower_open_image
end Poincare4D.Section10H6
