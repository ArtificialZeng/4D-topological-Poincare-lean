import IdealHandleTargets
import IdealHandleSanity
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open Poincare4D.IdealHandleModel
open Poincare4D.IdealWholeModel
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (Ambient)
namespace HandleReview

theorem relative_fibres_singleton {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {q : X → Y} {A : Set X} (h : MajorantNearHomeomorphismRel q A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (he : q x = q y) : x = y := by
  obtain ⟨e,_,hfix⟩ := h (fun _ => 1) continuous_const (fun _ => by norm_num)
  exact e.injective ((hfix x hx).trans (he.trans (hfix y hy).symm))

theorem protected_coordinates_fixed (X : Annular) (hX : chart X ∈ protectedCollar) :
    (X : Ambient) ∉ coreU := by
  intro hc
  change 7/2 ≤ ‖(X : Ambient).2.2‖ at hX
  have hh : ‖(X : Ambient).2.2‖ < 3 := hc.2
  linarith

theorem raw_radial_limit (a : Real.Angle) (w : ℂ) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => rawChart (a,t,w)) (𝓝 t₀) (𝓝 (rawChart (a,t₀,w))) := by
  have hc : Continuous (fun t : ℝ => rawChart (a,t,w)) :=
    continuous_rawChart.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact hc.continuousAt

def collar_only : Handle := ⟨((15/4 : ℂ),(0 : ℂ)), by norm_num [handleSet]⟩
theorem complement_not_only_annulus :
    collar_only ∉ typeIII ∧ collar_only ∈ collarRegion ∧ collar_only ∉ annularImage := by
  norm_num [collar_only,typeIII,collarRegion,annularImage,Complex.norm_real]

theorem padded_endpoints_are_not_annular :
    (-1/20 : ℝ) ∈ cellN [] ∧ (21/20 : ℝ) ∈ cellN [] := by
  norm_num [cellN,cellPad,DS045CantorGapIntervals.wordMap]

-- Frontier necessity, not a flat-cell chart construction.
theorem frontier_faces {x : Handle} (hx : x ∈ frontier typeIII) :
    x ∈ typeIII ∧ (‖(x : ℂ × ℂ).1‖ = 3 ∨ ‖(x : ℂ × ℂ).2‖ = 1) := by
  have hc : IsClosed typeIII :=
    (isClosed_le ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
      (isClosed_le ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)
  have hxc := hc.frontier_subset hx
  refine ⟨hxc,?_⟩
  by_contra hn
  push_neg at hn
  have hb : ‖(x : ℂ × ℂ).1‖ < 3 := lt_of_le_of_ne hxc.1 hn.1
  have hd : ‖(x : ℂ × ℂ).2‖ < 1 := lt_of_le_of_ne hxc.2 hn.2
  have ho : IsOpen {z : Handle | ‖(z : ℂ × ℂ).1‖ < 3 ∧ ‖(z : ℂ × ℂ).2‖ < 1} :=
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)
  have hi : x ∈ interior typeIII := mem_interior.2
    ⟨_,fun z hz => ⟨hz.1.le,hz.2.le⟩,ho,⟨hb,hd⟩⟩
  exact hx.2 hi
#print axioms relative_fibres_singleton
#print axioms protected_coordinates_fixed
#print axioms raw_radial_limit
#print axioms frontier_faces
end HandleReview
