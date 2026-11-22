import I5XCompactCover
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

/-- A convex ball cut by the model half-space gives a simply connected
neighborhood in the actual chart, including at boundary points. -/
theorem halfSpace_chart_simplyConnected_neighborhood {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] (x : A) :
    ∃ O : Set A, IsOpen O ∧ x ∈ O ∧ SimplyConnectedSpace O := by
  let H := EuclideanHalfSpace 4
  let φ := chartAt H x
  have hx : x ∈ φ.source := mem_chart_source H x
  let hs : Set (EuclideanSpace ℝ (Fin 4)) := {w | 0 ≤ w 0}
  let p : H → EuclideanSpace ℝ (Fin 4) := Subtype.val
  obtain ⟨G, hG, hg⟩ := (isOpen_induced_iff (f := p)).mp φ.open_target
  have hφ : p (φ x) ∈ G := by
    change φ x ∈ p ⁻¹' G
    rw [hg]
    exact φ.map_source hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG (p (φ x)) hφ
  let K := ball (p (φ x)) ε
  let V : Set H := p ⁻¹' K
  have hV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have hVT : V ⊆ φ.target := hg ▸ preimage_mono hball
  have hxV : φ x ∈ V := mem_ball_self hε
  let O := φ.source ∩ φ ⁻¹' V
  have hO : IsOpen O := φ.isOpen_inter_preimage hV
  let e : O ≃ₜ V :=
    { toFun := fun y => ⟨φ y.val, y.property.2⟩
      invFun := fun y => ⟨φ.symm y.val, φ.map_target (hVT y.property),
        by
          change φ (φ.symm y.val) ∈ V
          rw [φ.right_inv (hVT y.property)]
          exact y.property⟩
      left_inv := fun y => Subtype.ext (φ.left_inv y.property.1)
      right_inv := fun y => Subtype.ext (φ.right_inv (hVT y.property))
      continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val
        (fun y => y.property.1)).subtype_mk _
      continuous_invFun := (φ.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun y => hVT y.property)).subtype_mk _ }
  let e' : V ≃ₜ (hs ∩ K : Set (EuclideanSpace ℝ (Fin 4))) :=
    { toFun := fun y => ⟨p y.val, y.val.property, y.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let hcv : Convex ℝ (hs ∩ K) := EuclideanHalfSpace.convex.inter (convex_ball _ _)
  let : ContractibleSpace (hs ∩ K : Set (EuclideanSpace ℝ (Fin 4))) :=
    hcv.contractibleSpace ⟨p (φ x), (φ x).property, hxV⟩
  let : ContractibleSpace O := (e.trans e').contractibleSpace
  exact ⟨O, hO, ⟨hx, hxV⟩, inferInstance⟩

end Poincare4D.H1.Handle.I5X
