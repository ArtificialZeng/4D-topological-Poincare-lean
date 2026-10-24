import BoundaryTransitionsRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryTransitions
open Set Topology Function
open scoped ContDiff
open ActualFiniteRegularBoundaryAtlas

/-- The arbitrary inverse is continuous on the actual image of an embedding. -/
theorem continuousOn_invFun_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {f : X → Y} (hf : IsEmbedding f) : ContinuousOn (invFun f) (range f) := by
  apply hf.continuousOn_iff.mpr
  apply continuousOn_id.congr
  intro y hy
  exact invFun_eq hy

theorem raw_embedding : IsEmbedding raw :=
  (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id : IsEmbedding (id : (ℝ × (ℝ × ℝ)) → _)))

variable {n : ℕ} {sign : Fin n → Bool} (C D : RegularChart sign)

theorem param_embedding : IsEmbedding (param C) := raw_embedding.comp IsEmbedding.subtypeVal

variable [Nonempty C.domain] [Nonempty D.domain]

@[simp] theorem sourceParam_param (p : C.domain) : sourceParam C (param C p) = p :=
  leftInverse_invFun (param_embedding C).injective p

@[simp] theorem targetParam_map (q : D.domain) : targetParam D (D.map q) = q :=
  leftInverse_invFun D.open_map.injective q

theorem param_sourceParam {x : E} (hx : x ∈ range (param C)) : param C (sourceParam C x) = x :=
  invFun_eq hx

theorem map_targetParam {y : FiniteKinkPlumbing.Space sign} (hy : y ∈ range D.map) :
    D.map (targetParam D y) = y := invFun_eq hy

@[simp] theorem pointMap_param (p : C.domain) : pointMap C (param C p) = C.map p := by
  simp [pointMap]

theorem shared_point (p : C.domain) (q : D.domain) (h : C.map p = D.map q) :
    param C p ∈ overlap C D ∧ coordChange C D (param C p) = param D q := by
  constructor
  · exact ⟨⟨p,rfl⟩, by change pointMap C (param C p) ∈ range D.map; rw [pointMap_param,h]; exact ⟨q,rfl⟩⟩
  · simp [coordChange,h]

theorem sourceParam_continuous : ContinuousOn (sourceParam C) (range (param C)) :=
  continuousOn_invFun_range (param_embedding C)

theorem pointMap_continuous : ContinuousOn (pointMap C) (range (param C)) :=
  C.open_map.continuous.comp_continuousOn (sourceParam_continuous C)

theorem targetParam_continuous : ContinuousOn (targetParam D) (range D.map) :=
  continuousOn_invFun_range D.open_map.isEmbedding

theorem targetPoint_continuous : ContinuousOn (fun x => targetParam D (pointMap C x)) (overlap C D) :=
  (targetParam_continuous D).comp ((pointMap_continuous C).mono inter_subset_left) (fun _ hx => hx.2)

theorem coordChange_continuous : ContinuousOn (coordChange C D) (overlap C D) :=
  (param_embedding D).continuous.comp_continuousOn (targetPoint_continuous C D)

theorem coordChange_mapsTo : MapsTo (coordChange C D) (overlap C D) (overlap D C) := by
  intro x hx
  refine ⟨⟨targetParam D (pointMap C x),rfl⟩,?_⟩
  change pointMap D (param D (targetParam D (pointMap C x))) ∈ range C.map
  rw [pointMap_param,map_targetParam D hx.2]
  exact ⟨sourceParam C x,rfl⟩

theorem coordChange_inverse {x : E} (hx : x ∈ overlap C D) :
    coordChange D C (coordChange C D x) = x := by
  change param C (targetParam C (pointMap D (param D (targetParam D (pointMap C x))))) = x
  rw [pointMap_param,map_targetParam D hx.2]
  change param C (targetParam C (C.map (sourceParam C x))) = x
  rw [targetParam_map,param_sourceParam C hx.1]

end Poincare4D.ActualFiniteBoundaryTransitions
