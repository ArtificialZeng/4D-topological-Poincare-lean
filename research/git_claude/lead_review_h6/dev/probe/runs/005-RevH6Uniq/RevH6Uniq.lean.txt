import OneChunkTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism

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

#print axioms revH6_unique_of_bridgeConclusion
end Poincare4D.Section10H6
