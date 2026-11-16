import SBA5R4LocalBounds
import SBA5R4TransitionExtensions
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem local_plumbing_compat_on_window (P : ParentCollarR2 sign k N) (τ σ η α β : ℝ)
    (hσ : |σ| < portRadius-normalRadius) (hη : 0 < η)
    (V : Set Ambient) (hV : IsOpen V)
    (hdata : ∀ r ∈ V, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      P.η₀ ≤ r.1.re ∧ r.1.re ≤ 1/2-P.η₀ ∧
      ∀ u : H4, u.val = localParentCoordinates P α β r → u ∈ SBase.plumbingDomain σ η) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U,
      (∀ q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ,
        q ∈ V → P.G q ∈ U) ∧
      Compat ((rawParentChart P τ).restr U) (SBase.plumbingChart sign k σ η α β hσ hη) := by
  obtain ⟨J,hJ⟩ := local_parent_inverse_data P α β
  let e := rawParentChart P τ
  let W : Set H4 := {u | parentParamsE u.val ∈ V}
  have hW : IsOpen W := hV.preimage (contDiff_parentParamsE.continuous.comp continuous_subtype_val)
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.isOpen_inter_preimage hW
  let c := e.restr U
  let d := SBase.plumbingChart sign k σ η α β hσ hη
  have info (x : SBase.Block sign) (hx : x ∈ c.source) :
      ∃ r, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∧
        (c x).val = parentCoords r ∧ (d x).val = localParentCoordinates P α β r := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
    obtain ⟨r,hr,hrx⟩ := (rawParentChart_source P τ ▸ hx.1)
    have hv : parentParamsE (e x).val ∈ V := hx.2.2
    have hc : (c x).val = parentCoords r := by rw [← hrx]; exact rawParentChart_apply P τ r hr
    have hec : (e x).val = parentCoords r := hc
    rw [hec,parentParamsE_coords] at hv
    have hd := hdata r hv hr.1
    let u : H4 := ⟨localParentCoordinates P α β r,by
      change 0 ≤ -r.1.im
      exact neg_nonneg.mpr (RevPC.parentPiece_im hr.1)⟩
    have hi := local_parent_plumbing_identity P σ η α β hσ hη r hr.1 hd.1 hd.2.1 u (hd.2.2 u rfl) rfl
    have hdx : (d x).val = localParentCoordinates P α β r := by
      rw [← hrx]
      exact congrArg Subtype.val hi.2
    exact ⟨r,hr.1,hc,hdx⟩
  refine ⟨U,hU,?_,?_⟩
  · intro q hq hqV
    refine ⟨rawParentChart_source P τ ▸ ⟨q,hq,rfl⟩,?_⟩
    change parentParamsE ((rawParentChart P τ) (P.G q)).val ∈ V
    rw [rawParentChart_apply P τ q hq]
    change parentParamsE (parentCoords q) ∈ V
    simpa only [parentParamsE_coords] using hqV
  · apply compat_of_transition_extensions c d
      (localParentCoordinates P α β ∘ parentParamsE) (parentCoords ∘ J)
    · intro x hx _
      obtain ⟨r,hr,hc,_⟩ := info x hx
      rw [hc]
      have hs := local_parent_coordinates_smooth P α β r hr
      have heq := parentParamsE_coords r
      rw [← heq] at hs
      exact hs.comp _ contDiff_parentParamsE.contDiffAt
    · intro x _ hx
      obtain ⟨r,hr,_,hd⟩ := info x hx
      rw [hd]
      exact contDiff_parentCoords.contDiffAt.comp _ (hJ r hr).1
    · intro x hx _
      obtain ⟨r,_,hc,hd⟩ := info x hx
      change localParentCoordinates P α β (parentParamsE (c x).val) = (d x).val
      rw [hc,hd,parentParamsE_coords]
    · intro x _ hx
      obtain ⟨r,hr,hc,hd⟩ := info x hx
      change parentCoords (J (d x).val) = (c x).val
      rw [hd,hc,(hJ r hr).2]
end Poincare4D.SBA5.R4
