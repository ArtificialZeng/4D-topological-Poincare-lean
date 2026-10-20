import ActualFootAdjoiningRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualStrictHalfhandleInterior
open NativeArcNormalLift ActualWholeHalfhandleAmbientFeet
  ActualOpenHalfhandleFootPairChart ActualFootAdjoiningRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A K : Set X} {r c : ℝ}

/-- On the SAME adjoining foot chart, strict normal and roof inequalities
leave an ambient open neighborhood covered by the old side and whole side.
The native zero-clock face needs no positive-clock hypothesis. -/
theorem strict_box_mem_interior_adjoining
    (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source, B.chart z∈K ↔ wholeBox r c z)
    {z : ArcEndParameters} (hz : z∈B.chart.source)
    (hn : ‖z.1.2‖<r) (hs : (z.2:ℝ)<1/2) :
    B.chart z∈interior (A∪K) := by
  let V : Set ArcEndParameters := {w | ‖w.1.2‖<r ∧ (w.2:ℝ)<1/2}
  have hV : IsOpen V := by
    have hn : Continuous (fun w : ArcEndParameters => ‖w.1.2‖) := by fun_prop
    have hs : Continuous (fun w : ArcEndParameters => (w.2:ℝ)) := by fun_prop
    exact (isOpen_lt hn continuous_const).inter (isOpen_lt hs continuous_const)
  let N := B.chart.target ∩ B.chart.symm ⁻¹' V
  have hN : IsOpen N :=
    B.chart.symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      B.chart.open_target hV
  have hpoint : B.chart z∈N := by
    refine ⟨B.chart.map_source hz,?_⟩
    change ‖(B.chart.symm (B.chart z)).1.2‖<r ∧
      ((B.chart.symm (B.chart z)).2:ℝ)<1/2
    have hi : B.chart.symm.toPartialEquiv (B.chart.toPartialEquiv z)=z := B.chart.left_inv hz
    rw [hi]
    exact ⟨hn,hs⟩
  have hsub : N⊆A∪K := by
    intro x hx
    let w := B.chart.symm x
    have hw : w∈B.chart.source := B.chart.map_target hx.1
    have hv : ‖w.1.2‖<r ∧ (w.2:ℝ)<1/2 := hx.2
    have hh : B.chart w∈A∪K := by
      by_cases hc : c=0
      · rcases le_total w.1.1 0 with ho | hi
        · exact Or.inl ((B.retained_iff w hw).mpr (by simpa [hc] using ho))
        · exact Or.inr ((hwhole w hw).mpr ⟨by simpa [wholeBox,hc] using hi,
            hv.1.le,hv.2.le⟩)
      · rcases le_total 1 w.1.1 with ho | hi
        · exact Or.inl ((B.retained_iff w hw).mpr (by simpa [hc] using ho))
        · exact Or.inr ((hwhole w hw).mpr ⟨by simpa [wholeBox,hc] using hi,
            hv.1.le,hv.2.le⟩)
    change B.chart.toPartialEquiv (B.chart.toPartialEquiv.symm x)∈A∪K at hh
    rw [B.chart.toPartialEquiv.right_inv hx.1] at hh
    exact hh
  exact interior_maximal hsub hN hpoint

/-- Transfer the SAME adjoining chart's neighborhood to the original whole map.
Only the literal old-foot restriction is used, and neither normal nor clock
parameters are changed. -/
theorem whole_foot_mem_interior_adjoining
    (F : ActualWholeCalibratedHalfhandle.WholeHalfHandleDomain r→X)
    (hmap : ∀ q, old (ActualWholeHalfhandleNativeExtension.wholeAmbientParameters q)=F q)
    (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source, B.chart z∈range F ↔ wholeBox r c z)
    (q : ActualWholeCalibratedHalfhandle.WholeHalfHandleDomain r)
    (ht : (q.1.1:ℝ)=c)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<r) (hs : (q.2:ℝ)<1) :
    F q∈interior (A∪range F) := by
  let y : FootParameters r := (q.1.2,q.2)
  have he : footAmbient c y=ActualWholeHalfhandleNativeExtension.wholeAmbientParameters q := by
    apply Prod.ext
    · exact Prod.ext ht.symm rfl
    · rfl
  have hn' : ‖(footAmbient c y).1.2‖<r := hn
  have hs' : ((footAmbient c y).2:ℝ)<1/2 := by
    change (1/2:ℝ)*(q.2:ℝ)<1/2
    linarith
  have hi := strict_box_mem_interior_adjoining B hwhole (B.whole_foot y).1 hn' hs'
  rw [(B.whole_foot y).2.1,he,hmap] at hi
  exact hi

end Poincare4D.ActualStrictHalfhandleInterior
