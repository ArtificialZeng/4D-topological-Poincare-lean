import IdealHandleTargets
import IdealHandleRelationSanity
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
namespace HandleReview

theorem radial_endpoints : radial 0 = 1 ∧ radial 1 = 4 := by norm_num [radial]
theorem excluded_endpoints (a : Real.Angle) (w : ℂ) :
    (a, (0 : ℝ), w) ∉ annularDomain ∧ (a, (1 : ℝ), w) ∉ annularDomain := by
  simp [annularDomain]
theorem inner_seam_retained (a : Real.Angle) (w : ℂ) (hw : ‖w‖ ≤ 3) :
    rawChart (a,(0 : ℝ),w) ∈ handleSet ∧
    (⟨rawChart (a,(0 : ℝ),w), by
      constructor
      · exact hw.trans (by norm_num)
      · rw [norm_rawChart (by norm_num [radial])]; norm_num [radial]⟩ : Handle) ∈ typeIII := by
  have hn : ‖(rawChart (a,(0 : ℝ),w)).2‖ = 1 := by
    rw [norm_rawChart (by norm_num [radial])]; norm_num [radial]
  constructor
  · exact ⟨hw.trans (by norm_num), by rw [hn]; norm_num⟩
  · exact ⟨hw, by change ‖(rawChart _).2‖ ≤ 1; rw [hn]⟩
theorem outer_seam_deleted (a : Real.Angle) (w : ℂ) :
    rawChart (a,(1 : ℝ),w) ∉ handleSet := by
  intro h
  have hn : ‖(rawChart (a,(1 : ℝ),w)).2‖ = 4 := by
    rw [norm_rawChart (by norm_num [radial])]; norm_num [radial]
  have := h.2
  rw [hn] at this
  exact (lt_irrefl _ this)
theorem chart_range_exact : range chart = annularImage := chart_range

def middle : Handle := ⟨((0 : ℂ),(2 : ℂ)),by norm_num [handleSet]⟩
def overlap : Handle := ⟨((15/4 : ℂ),(2 : ℂ)),by norm_num [handleSet]⟩
theorem annulus_is_not_disjoint_from_collar :
    overlap ∈ annularImage ∧ overlap ∈ protectedCollar := by
  norm_num [overlap, annularImage, protectedCollar, Complex.norm_real]
theorem no_singletons_in_central_cell :
    (⟨((0 : ℂ),(0 : ℂ)),by norm_num [handleSet]⟩ : Handle) ≠
      (⟨((1 : ℂ),(0 : ℂ)),by norm_num [handleSet]⟩ : Handle) := by
  intro h
  have hh := congrArg (fun z : Handle => (z : ℂ × ℂ).1) h
  norm_num at hh

theorem central_closed : IsClosed typeIII :=
  (isClosed_le ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
    (isClosed_le ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)

theorem seam_join (P : List Bool → Set (List Poincare4D.IdealDesign.Step))
    (θ : List Bool → List Poincare4D.IdealDesign.Step → ℝ × ℝ → ℝ)
    (a a' : Real.Angle) (w w' : ℂ) (hw : ‖w‖ ≤ 3) (hw' : ‖w'‖ ≤ 3) :
    ∃ x y : Handle, (x : ℂ × ℂ) = rawChart (a,0,w) ∧
      (y : ℂ × ℂ) = rawChart (a',0,w') ∧ HandleAlphaRel P θ x y := by
  obtain ⟨hx,hxc⟩ := inner_seam_retained a w hw
  obtain ⟨hy,hyc⟩ := inner_seam_retained a' w' hw'
  exact ⟨⟨_,hx⟩,⟨_,hy⟩,rfl,rfl,Relation.EqvGen.rel _ _ (Or.inr ⟨hxc,hyc⟩)⟩

#check Poincare4D.BingShrinking.IsFlatCellOf
#check Quot.eq
#print axioms central_closed
#print axioms seam_join
end HandleReview
