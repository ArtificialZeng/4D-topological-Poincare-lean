import NativeInteriorLevel

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevel
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse

section Slice
variable {X : Type} [TopologicalSpace X]

/-- Restrict genuine product coordinates for f to the literal level f=c.
The fallback only makes the partial inverse total outside its open target. -/
def productLevelChart (f : X → ℝ) (c : ℝ) (x₀ : {x : X // f x = c})
    (Φ : OpenPartialHomeomorph X (ℝ × Euclidean4))
    (hcoord : ∀ x ∈ Φ.source, (Φ x).1 = f x) :
    OpenPartialHomeomorph {x : X // f x = c} Euclidean4 := by
  have hmap (x : {x : X // f x = c}) (hx : x.val ∈ Φ.source) :
      (c,(Φ x.val).2) ∈ Φ.target := by
    have he : (c,(Φ x.val).2) = Φ x.val :=
      Prod.ext ((hcoord x.val hx).trans x.property).symm rfl
    rw [he]
    exact Φ.map_source hx
  have hinv (v : Euclidean4) (hv : (c,v) ∈ Φ.target) : f (Φ.symm (c,v)) = c := by
    have h := hcoord (Φ.symm (c,v)) (Φ.map_target hv)
    rw [Φ.right_inv hv] at h
    exact h.symm
  exact {
    toFun := fun x => (Φ x.val).2
    invFun := fun v => if hv : (c,v) ∈ Φ.target then ⟨Φ.symm (c,v),hinv v hv⟩ else x₀
    source := Subtype.val ⁻¹' Φ.source
    target := (fun v : Euclidean4 => (c,v)) ⁻¹' Φ.target
    map_source' := hmap
    map_target' := by
      intro v hv
      change (c,v) ∈ Φ.target at hv
      simp only [mem_preimage,dite_eq_left hv]
      exact Φ.map_target hv
    left_inv' := by
      intro x hx
      rw [dite_eq_left (hmap x hx)]
      apply Subtype.ext
      change Φ.symm (c,(Φ x.val).2) = x.val
      have he : (c,(Φ x.val).2) = Φ x.val :=
        Prod.ext ((hcoord x.val hx).trans x.property).symm rfl
      rw [he]
      exact Φ.left_inv hx
    right_inv' := by
      intro v hv
      change (c,v) ∈ Φ.target at hv
      rw [dite_eq_left hv]
      exact congrArg Prod.snd (Φ.right_inv hv)
    open_source := Φ.open_source.preimage continuous_subtype_val
    open_target := Φ.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun := continuous_snd.comp_continuousOn
      (Φ.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (Φ.symm.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => hv)).congr
      intro v hv
      change (c,v) ∈ Φ.target at hv
      simp only [Function.comp_apply,dite_eq_left hv]
      rfl }

end Slice

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual original-W pointwise interior regular-level chart, produced by
the real derivative/IFT API. No other level points are assumed regular. -/
theorem exists_actual_interior_level_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (w : InteriorLevel U g c)
    (hreg : ¬IsCriticalPointAt nativeModel g w.val) :
    ∃ e : OpenPartialHomeomorph (InteriorLevel U g c) Euclidean4, w ∈ e.source := by
  let _ := actualInteriorAtlas U
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  let x : {x : ActualInterior U // g x = c} := interiorLevelHomeomorph U g c w
  obtain ⟨Φ,hx,-,hcoord⟩ := RegularLevel.exists_product_coordinates_of_contMDiffOn
    (m := 4) interiorModel (by simp [MorseModel]) isOpen_univ
    (interiorFunction_smooth U g hg).contMDiffOn (mem_univ x.val)
    (interiorFunction_noncritical U g hg x.val hreg)
  let e := productLevelChart (fun y : ActualInterior U => g y) c x
    Φ.toOpenPartialHomeomorph hcoord
  let E := (interiorLevelHomeomorph U g c).toOpenPartialHomeomorph.trans e
  refine ⟨E,?_⟩
  exact ⟨mem_univ _,hx⟩

end Poincare4D.ActualRegularMiddleLevel
