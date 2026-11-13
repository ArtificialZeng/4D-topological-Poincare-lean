import SBA5R4ShapeWindows
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (Ambient normalRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem window_radius {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d) (hdη : d < η) :
    ∃ r : ℝ, 0 < r ∧ r < η ∧ r+d < η := by
  refine ⟨min (η/2) ((η-d)/2),lt_min (by linarith) (by linarith),?_,?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have h := min_le_right (η/2) ((η-d)/2)
    linarith

theorem normal_standard_at_boundary (e : SBase.Chart sign) (c : ℂ) (θ η : ℝ)
    (hη : 0 < η) (hηr : η < normalRadius) (he : SBase.NormalChart sign c θ η e)
    (x : SBase.Block sign) (hx : x ∈ e.source) (hb : x ∈ FiniteKinkBoundary.boundarySet sign) :
    ∃ i : SBase.BaseIndex sign, x ∈ (SBase.baseChart sign i).source ∧ Compat e (SBase.baseChart sign i) := by
  let u := e x
  have hu : u ∈ SBase.normalDomain (n := n) c η := he.1 ▸ e.map_source hx
  let b : ℂ := ⟨u.val 1,u.val 2⟩
  have hf : b ∈ FiniteKinkAtlas.freeBase n := hu.2.2.1
  have hd : dist b c < η := hu.2.1
  obtain ⟨r,hr,hrη,hrd⟩ := window_radius hη (dist_nonneg (x := b) (y := c)) hd
  have hrr : r < normalRadius := hrη.trans hηr
  let f := SBase.normalChart sign b θ r hf hr hrr
  have hform : SBase.NormalChart sign b θ r f := SBase.normalChart_normal sign b θ r hf hr hrr
  have hsub : SBase.normalDomain (n := n) b r ⊆ SBase.normalDomain (n := n) c η := by
    intro v hv
    refine ⟨hv.1.trans hrη,?_,hv.2.2⟩
    change dist (⟨v.val 1,v.val 2⟩ : ℂ) c < η
    have hm : dist (⟨v.val 1,v.val 2⟩ : ℂ) b < r := hv.2.1
    exact (dist_triangle _ b c).trans_lt (by linarith)
  have hz : u.val 0 = 0 := (he.2.2.1 x hx).mp hb
  have hw : u ∈ SBase.normalDomain (n := n) b r := by
    refine ⟨by rw [hz]; exact hr,?_,hf,hu.2.2.2⟩
    change dist b b < r
    simpa using hr
  have huniq : ∀ v ∈ SBase.normalDomain (n := n) b r, ∀ y y',
      SBase.OutsideRep sign (SBase.normalCoord θ v) y → SBase.OutsideRep sign (SBase.normalCoord θ v) y' → y = y' := by
    intro v hv y y' hy hy'
    exact outsideRep_unique hy hy'
  refine ⟨.normal b θ r hf hr hrr,?_,?_⟩
  · exact formula_nested_source _ _ _ _ e f he hform hsub huniq x hx hw
  · exact formula_nested_compat _ _ _ _ e f he hform hsub huniq
end Poincare4D.SBA5.R4
