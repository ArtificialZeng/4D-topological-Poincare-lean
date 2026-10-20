import NormedInverseDerivative

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The actual paired preferred-chart difference. The two target preferred
charts agree at an actual meeting; no artificial difference on X is used. -/
def meetingDifference (e f : CellBoundary 3→X) (u v : CellBoundary 3) : E2×E2→EuclideanSpace ℝ (Fin 4) :=
  fun p=>writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e p.1-
    writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f p.2

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- True C∞ coordinate regularity on an open SOURCE model. The actual target
may have physical boundary, and no boundaryless target instance is used. -/
theorem written_sphere_contDiffAt (e : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e) (u : CellBoundary 3) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e)
      (extChartAt 𝓘(ℝ,E2) u u) := by
  have h := (contMDiffAt_iff.mp (he.contMDiffAt (x:=u))).2
  rw [ModelWithCorners.range_eq_univ] at h
  exact contDiffWithinAt_univ.mp h

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- IFT gives actual local uniqueness of a meeting from the genuine ordinary
coordinate derivative. The final transverse consumer supplies this derivative
condition from the actual complementary tangent ranges. -/
theorem local_unique_meeting_of_written_difference
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (u v : CellBoundary 3) (h : e u=f v)
    (hD : (fderiv ℝ (meetingDifference e f u v)
      (extChartAt 𝓘(ℝ,E2) u u,extChartAt 𝓘(ℝ,E2) v v)).IsInvertible) :
    ∃V : Set (CellBoundary 3×CellBoundary 3), V∈𝓝 (u,v) ∧
      ∀q∈V, e q.1=f q.2→q=(u,v) := by
  let p := (extChartAt 𝓘(ℝ,E2) u u,extChartAt 𝓘(ℝ,E2) v v)
  let ψ := meetingDifference e f u v
  let κ : CellBoundary 3×CellBoundary 3→E2×E2 :=
    fun q=>(extChartAt 𝓘(ℝ,E2) u q.1,extChartAt 𝓘(ℝ,E2) v q.2)
  have hψ : ContDiffAt ℝ ∞ ψ p :=
    ((written_sphere_contDiffAt e he u).comp p contDiffAt_fst).sub
      ((written_sphere_contDiffAt f hf v).comp p contDiffAt_snd)
  obtain ⟨A,hA⟩ := hD
  have hd : HasFDerivAt ψ (A : E2×E2→L[ℝ] EuclideanSpace ℝ (Fin 4)) p := by
    rw [hA]
    exact (hψ.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨V,hV,hVI⟩ := locally_injective_of_actual_derivative 𝓘(ℝ,E2×E2) ψ p
    hψ.contMDiffAt (normed_mfderiv_invertible A hd)
  have hpV : p∈V := mem_of_mem_nhds hV
  have hκ : ContinuousAt κ (u,v) :=
    ((continuousAt_extChartAt (I:=𝓘(ℝ,E2)) u).comp continuousAt_fst).prodMk
      ((continuousAt_extChartAt (I:=𝓘(ℝ,E2)) v).comp continuousAt_snd)
  have hs₁ : ∀ᶠq in 𝓝 (u,v),q.1∈(extChartAt 𝓘(ℝ,E2) u).source :=
    continuousAt_fst.eventually (extChartAt_source_mem_nhds (I:=𝓘(ℝ,E2)) u)
  have hs₂ : ∀ᶠq in 𝓝 (u,v),q.2∈(extChartAt 𝓘(ℝ,E2) v).source :=
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I:=𝓘(ℝ,E2)) v)
  have hkV : ∀ᶠq in 𝓝 (u,v),κ q∈V := hκ.eventually hV
  refine ⟨{q | q.1∈(extChartAt 𝓘(ℝ,E2) u).source ∧
    q.2∈(extChartAt 𝓘(ℝ,E2) v).source ∧ κ q∈V},hs₁.and (hs₂.and hkV),?_⟩
  intro q hq heq
  have hcharts : extChartAt (𝓡∂ 4) (f v)=extChartAt (𝓡∂ 4) (e u) :=
    congrArg (fun x=>extChartAt (𝓡∂ 4) x) h.symm
  have hz : ψ (κ q)=0 := by
    change writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e (extChartAt 𝓘(ℝ,E2) u q.1)-
      writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f (extChartAt 𝓘(ℝ,E2) v q.2)=0
    rw [writtenInExtChartAt_apply_extChartAt hq.1,
      writtenInExtChartAt_apply_extChartAt hq.2.1,hcharts,heq,sub_self]
  have hz₀ : ψ p=0 := by
    change writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e (extChartAt 𝓘(ℝ,E2) u u)-
      writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f (extChartAt 𝓘(ℝ,E2) v v)=0
    rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source u),
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source v),hcharts,h,sub_self]
  have hk : κ q=p := hVI hq.2.2 hpV (hz.trans hz₀.symm)
  apply Prod.ext
  · apply (extChartAt 𝓘(ℝ,E2) u).injOn hq.1 (mem_extChartAt_source u)
    exact congrArg Prod.fst hk
  · apply (extChartAt 𝓘(ℝ,E2) v).injOn hq.2.1 (mem_extChartAt_source v)
    exact congrArg Prod.snd hk

end Poincare4D.TransverseSphereIntersections
