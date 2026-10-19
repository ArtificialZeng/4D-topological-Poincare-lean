import AmbientSmoothLevelAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Manifold.RegularLevel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Retain the reference genuine ambient slice as certified smooth chart
data. This is used for native INTERIOR points only; it does not assert an
ambient boundary IFT on the original W. -/
def sliceAmbientSmoothChart
    (A Bd : M → Prop)
    (Φ : PartialDiffeomorph I ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) M (EuclideanHalfSpace 4 × ℝ) ∞)
    (t : ℝ) (ht : 0≤t)
    (hΦ : ∀ y∈Φ.source, A y ↔ ((Φ y).2=0 ∧ t≤(Φ y).1.val 0))
    (x₀ : {x : M // A x}) (hx : x₀.val∈Φ.source)
    (hb : (Φ x₀.val).1.val 0=t ↔ Bd x₀.val) :
    AmbientSmoothLevelChart I A Bd x₀ := by
  let C := sliceChart A Φ ht hΦ x₀
  have hF : ContMDiffOn I (𝓡∂ 4) ∞
      (fun y => sliceUnshift 3 t (Φ y).1)
      (Φ.source∩{y | t≤(Φ y).1.val 0}) :=
    (contMDiffOn_sliceUnshift t).comp
      ((contMDiff_fst.comp_contMDiffOn Φ.contMDiffOn).mono inter_subset_left) (fun _ hy => hy.2)
  have hk : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun u : EuclideanHalfSpace 4 => (sliceShift 3 t u,(0 : ℝ))) :=
    (contMDiff_sliceShift ht).prodMk contMDiff_const
  refine {
    chart := C
    center_mem := hx
    domain := Φ.source∩{y | t≤(Φ y).1.val 0}
    forward := fun y => sliceUnshift 3 t (Φ y).1
    forward_smooth := hF
    source_domain := fun y hy => ⟨hy,((hΦ y.val hy).mp y.property).2⟩
    forward_eq := fun _ _ => rfl
    inverse_smooth := ?_
    boundary_at_center := ?_ }
  · apply (Φ.symm.contMDiffOn.comp hk.contMDiffOn (fun _ hu => hu)).congr
    intro u hu
    exact sliceChartInv_val A Φ ht hΦ x₀ hu
  · have hval := sliceChart_apply_val A Φ ht hΦ x₀ hx
    change (C x₀).val 0=0 ↔ Bd x₀.val
    rw [hval,slice_coord_sub]
    constructor
    · intro h
      exact hb.mp (by linarith)
    · intro h
      have hh := hb.mpr h
      linarith

/-- Real-valued nonzero linear derivative is onto, with an explicit
scaled witness. -/
theorem real_clm_surjective {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (hL : L≠0) : Surjective L := by
  have hh : ∃ v : V, L v≠0 := by
    by_contra h
    apply hL
    ext v
    exact not_ne_iff.mp (not_exists.mp h v)
  obtain ⟨v,hv⟩ := hh
  intro r
  refine ⟨(r/L v) • v,?_⟩
  simp only [map_smul,smul_eq_mul]
  exact div_mul_cancel₀ r hv

end Poincare4D.ActualRegularMiddleLevelSmooth
