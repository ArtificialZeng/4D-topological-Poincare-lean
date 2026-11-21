import R10FPortFrontierR42

/-! Invariance of domain for an interior Euclidean germ into the actual
boundary-chart model. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R42

open DifferentialGeometry.Topology

theorem euclidean_germ_interior_range {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) Y]
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {f : U → Y} (hf : Continuous f) (hi : Injective f)
    (x : U) : f x ∈ interior (range f) := by
  classical
  let d := extChartAt (𝓡∂ 4) (f x)
  have hS : IsOpen d.source := by
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace 4) (f x)).open_source
  let V : Set (ℂ × ℂ) := Subtype.val '' (f ⁻¹' d.source)
  have hV : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hS.preimage hf)
  have hVU : V ⊆ U := by rintro z ⟨a,_,rfl⟩; exact a.property
  let v : V → U := Set.inclusion hVU
  have hv : Continuous v := continuous_subtype_val.subtype_mk _
  have hvS (z : V) : f (v z) ∈ d.source := by
    obtain ⟨p,hp,he⟩ := z.property
    have he' : p = v z := Subtype.ext he
    exact he' ▸ hp
  let g : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun z => if hz : z ∈ U then d (f ⟨z,hz⟩) else 0
  have hgV (z : V) : g z.val = d (f (v z)) := dif_pos (hVU z.property)
  have hg : ContinuousOn g V := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun z : V => g z.val)
    simp only [hgV]
    exact (continuousOn_extChartAt (I := 𝓡∂ 4) (f x)).comp_continuous (hf.comp hv) hvS
  have hgi : InjOn g V := by
    intro a ha b hb hab
    rw [show g a = d (f (v ⟨a,ha⟩)) from hgV ⟨a,ha⟩,
        show g b = d (f (v ⟨b,hb⟩)) from hgV ⟨b,hb⟩] at hab
    exact congrArg Subtype.val (hi (d.injOn (hvS ⟨a,ha⟩) (hvS ⟨b,hb⟩) hab))
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  have ho := invariance_of_domain_isOpen_image_of_finrank_eq hdim hV hg hgi
  let W := d.source ∩ d ⁻¹' (g '' V)
  have hW : IsOpen W := (continuousOn_extChartAt (I := 𝓡∂ 4) (f x)).isOpen_inter_preimage hS ho
  have hWF : W ⊆ range f := by
    rintro y ⟨hy,z,hz,he⟩
    refine ⟨v ⟨z,hz⟩,d.injOn (hvS ⟨z,hz⟩) hy ?_⟩
    exact (hgV ⟨z,hz⟩).symm.trans he
  have hxS : f x ∈ d.source := mem_extChartAt_source _
  refine interior_maximal hWF hW ⟨hxS,?_⟩
  have hxV : x.val ∈ V := ⟨x,hxS,rfl⟩
  exact ⟨x.val,hxV,hgV ⟨x.val,hxV⟩⟩

end Poincare4D.R10F.R42
