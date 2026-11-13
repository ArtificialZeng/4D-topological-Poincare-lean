import SBA5R4CommonLocality
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open SmoothStageLead ParentCollarLead
variable {n : ℕ} {sign : Fin n → Bool}

theorem selected_chart_compat (A : R2.CertifiedRawAtlas sign) (i j : A.raw.I) :
    Compat (A.raw.chart i) (A.raw.chart j) := A.raw.compat i j

theorem selected_common_chart {k : Fin n} {N : ℕ} (P : ParentCollarR2 sign k N) (τ : ℝ)
    (A : R2.CertifiedRawAtlas sign) (i j : A.raw.I) (x : SBase.Block sign)
    (U : Set (SBase.Block sign)) (hU : IsOpen U) (hx : x ∈ U)
    (hi : x ∈ (A.raw.chart i).source)
    (hparent : Compat (rawParentChart P τ) ((A.raw.chart i).restr U)) :
    HasCommonBoundaryChart P τ (A.raw.chart j) x := by
  refine ⟨(A.raw.chart i).restr U,?_,hparent,compat_restr_left (A.raw.compat i j) U hU⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hU]
  exact ⟨hi,hx⟩

theorem selected_common_chart_of_eq {k : Fin n} {N : ℕ} (P : ParentCollarR2 sign k N) (τ : ℝ)
    (A : R2.CertifiedRawAtlas sign) (i j : A.raw.I) (e : SBase.Chart sign)
    (he : e = A.raw.chart j) (x : SBase.Block sign) (U : Set (SBase.Block sign))
    (hU : IsOpen U) (hx : x ∈ U) (hi : x ∈ (A.raw.chart i).source)
    (hparent : Compat (rawParentChart P τ) ((A.raw.chart i).restr U)) : HasCommonBoundaryChart P τ e x := by
  subst e
  exact selected_common_chart P τ A i j x U hU hx hi hparent

theorem literal_normal_pair_compat (e f : SBase.Chart sign) (c d : ℂ) (θ φ η κ : ℝ)
    (hη : η < GlobalSelfPlumbing.normalRadius) (hκ : κ < GlobalSelfPlumbing.normalRadius)
    (he : SBase.NormalChart sign c θ η e) (hf : SBase.NormalChart sign d φ κ f) : Compat e f :=
  SBase.outside_coordinates_compat sign
    (SBase.normalOutsideCoordinates sign c θ η hη e he.1 he.2.1)
    (SBase.normalOutsideCoordinates sign d φ κ hκ f hf.1 hf.2.1)
end Poincare4D.SBA5.R4
