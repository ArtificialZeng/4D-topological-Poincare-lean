import TopChunkTarget
import OneChunkTarget
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
/-! LEAD-CL-REVIEW-H6 check module (reviewer Claude Opus 5.5). Q1: C3 instance. Q3: bridge conclusion implies `Itinerary.unique`. -/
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

theorem revH6_blockCharts_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (D : CompactBlockStage.CompactBlockCharts X Y) (i j : ℕ) (x : D.B i) (x' : D.B j)
    (h : (D.chart i x : Y) = D.chart j x') : x.val = x'.val := by
  have hy : (D.chart i x : Y) ∈ D.C j := h ▸ (D.chart j x').property
  have hxj : x.val ∈ D.B j := (D.incidence i j x).1 hy
  have hov := D.overlap i j x.val x.property hxj
  have heq : D.chart j ⟨x.val, hxj⟩ = D.chart j x' := Subtype.ext (hov.symm.trans h)
  exact congrArg Subtype.val ((D.chart j).injective heq)

/-- The bridge's conclusion (blocks = carriers, charts = marks) already implies the
`unique` law of `Itinerary`: `unique` is a necessary consequence of the output. -/
theorem revH6_unique_of_bridgeConclusion {P : Type} [TopologicalSpace P] {U : Opens P}
    (S : ChunkSystem U) (base : ∀ i, C((S.Z i).lower, P))
    (start stop : ∀ i, C((S.Z i).lower, unitInterval))
    (D : CompactBlockStage.CompactBlockCharts (W U) (P × unitInterval))
    (hB : ∀ i, D.B i = (S.Z i).carrier)
    (hchart : ∀ i (x : W U) (hB : x ∈ D.B i) (hZ : x ∈ (S.Z i).carrier),
      (D.chart i ⟨x,hB⟩ : P × unitInterval) = S.mark base start stop i ⟨x,hZ⟩) :
    ∀ i j (x : (S.Z i).carrier) (x' : (S.Z j).carrier),
      S.mark base start stop i x = S.mark base start stop j x' → x.val = x'.val := by
  intro i j x x' h
  have hx : x.val ∈ D.B i := (hB i).symm ▸ x.property
  have hx' : x'.val ∈ D.B j := (hB j).symm ▸ x'.property
  exact revH6_blockCharts_injective D i j ⟨x.val,hx⟩ ⟨x'.val,hx'⟩
    ((hchart i x.val hx x.property).trans (h.trans (hchart j x'.val hx' x'.property).symm))

#print axioms revH6_lower_open_image
#print axioms revH6_unique_of_bridgeConclusion
end Poincare4D.Section10H6
