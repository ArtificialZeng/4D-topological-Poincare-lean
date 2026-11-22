import R11FLevelInterior
import R34IntersectionDefs

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open ManifoldRelativeImmersion (JFour)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A regular comparison chart restricts to an exact open chart of the
original four-level at an interior point by invariance of domain. -/
theorem actualOpenComparison (into : C(X,Y)) (hemb : IsEmbedding into)
    (a : OpenPartialHomeomorph Y (ℂ × ℂ)) (x : X)
    (hint : JFour.IsInteriorPoint x) (hx : into x ∈ a.source) :
    ∃ e : OpenPartialHomeomorph X (ℂ × ℂ), x ∈ e.source ∧
      ∀ y ∈ e.source, e y = a (into y) := by
  let d := extChartAt JFour x
  let g := into ∘ d.symm
  let V : Set Euclidean4 := interior d.target ∩ g ⁻¹' a.source
  let f := a ∘ g
  have hgs : ContinuousOn g d.target := into.continuous.comp_continuousOn
    (continuousOn_extChartAt_symm x)
  have hv (z : Euclidean4) (hz : z ∈ V) : z ∈ d.target := interior_subset hz.1
  have hV : IsOpen V := (hgs.mono interior_subset).isOpen_inter_preimage isOpen_interior a.open_source
  have hf : ContinuousOn f V := a.continuousOn.comp (hgs.mono hv) (fun _ h => h.2)
  have hfi : InjOn f V := by
    intro z hz w hw h
    exact d.symm.injOn (hv _ hz) (hv _ hw) (hemb.injective (a.injOn hz.2 hw.2 h))
  have hW : IsOpen (f '' V) :=
    invariance_of_domain_isOpen_image_of_finrank_eq (by simp [Module.finrank_prod] : 
      Module.finrank ℝ Euclidean4 = Module.finrank ℝ (ℂ × ℂ)) hV hf hfi
  have hxV : d x ∈ V := by
    refine ⟨ModelWithCorners.isInteriorPoint_iff.mp hint,?_⟩
    change into (d.symm (d x)) ∈ a.source
    rw [d.left_inv (mem_extChartAt_source x)]
    exact hx
  have hd : IsOpen d.source := by
    change IsOpen (extChartAt JFour x).source
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace 4) x).open_source
  let O : Opens X := ⟨d.source ∩ d ⁻¹' V,
    (continuousOn_extChartAt (I := JFour) x).isOpen_inter_preimage hd hV⟩
  have hxO : x ∈ O := ⟨mem_extChartAt_source x,hxV⟩
  have hOn (y : O) : into y.val ∈ a.source := by
    have hy : d y.val ∈ V := y.property.2
    have hs : into (d.symm (d y.val)) ∈ a.source := hy.2
    rwa [d.left_inv y.property.1] at hs
  let incl : O → a.source := fun y => ⟨into y.val,hOn y⟩
  have hincl : IsEmbedding incl := by
    apply IsEmbedding.of_comp (g := (Subtype.val : a.source → Y))
      ((into.continuous.comp continuous_subtype_val).subtype_mk hOn) continuous_subtype_val
    exact hemb.comp IsEmbedding.subtypeVal
  let F : O → ℂ × ℂ := fun y => a (into y.val)
  have hE : IsEmbedding F :=
    IsEmbedding.subtypeVal.comp (a.toHomeomorphSourceTarget.isEmbedding.comp hincl)
  have hrange : range F = f '' V := by
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨d y.val,y.property.2,?_⟩
      change a (into (d.symm (d y.val))) = a (into y.val)
      rw [d.left_inv y.property.1]
    · rintro ⟨z,hz,rfl⟩
      have ho : d.symm z ∈ O := ⟨d.map_target (hv z hz),by
        change d (d.symm z) ∈ V
        rwa [d.right_inv (hv z hz)]⟩
      exact ⟨⟨d.symm z,ho⟩,rfl⟩
  have hF : IsOpenEmbedding F := ⟨hE,hrange.symm ▸ hW⟩
  letI : Nonempty O := ⟨⟨x,hxO⟩⟩
  let inc := O.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O → X)
  let fchart := hF.toOpenPartialHomeomorph F
  let e := inc.symm.trans fchart
  refine ⟨e,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · change x ∈ inc.target
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨x,hxO⟩,rfl⟩
    · change inc.symm x ∈ fchart.source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact mem_univ _
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    change a (into ((inc.symm y).val)) = a (into y)
    exact congrArg (a ∘ into) (inc.right_inv hy.1)

end Poincare4D.R11F
