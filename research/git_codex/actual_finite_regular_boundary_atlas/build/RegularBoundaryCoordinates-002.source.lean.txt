import RegularBoundaryRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteRegularBoundaryAtlas
open Set Topology
open scoped ContDiff
abbrev CornerE := ActualFiniteConcaveCollarPS.E
abbrev CornerH := ActualFiniteConcaveCollarPS.H

def cornerHomeo : H ≃ₜ CornerH where
  toFun p := (⟨(p.2.1,p.1.val),p.1.property⟩,p.2.2)
  invFun p := (⟨p.1.val.2,p.1.property⟩,(p.1.val.1,p.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def cornerDomainEquiv (s : Set CornerH) : (cornerHomeo ⁻¹' s) ≃ₜ s :=
  cornerHomeo.subtype (fun _ => Iff.rfl)

def reorderLinear : E →ₗ[ℝ] CornerE where
  toFun p := ((p.2.1,p.1),p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reorder : E →L[ℝ] CornerE := reorderLinear.toContinuousLinearMap

theorem reorder_injective : Function.Injective reorder := by
  intro x y h
  have h1 := congrArg (fun p : CornerE => p.1.2) h
  have h2 := congrArg (fun p : CornerE => p.1.1) h
  have h3 := congrArg Prod.snd h
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem raw_corner (p : H) : ActualFiniteConcaveCollarPS.raw (cornerHomeo p) = reorder (raw p) := rfl

theorem smooth_reorder {f : CornerE → ℂ × ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => f (reorder x)) := hf.comp reorder.contDiff

theorem rank_reorder {f : CornerE → ℂ × ℂ} (hf : ContDiff ℝ ∞ f) (p : E)
    (hi : Function.Injective (fderiv ℝ f (reorder p))) :
    Function.Injective (fderiv ℝ (fun x => f (reorder x)) p) := by
  have hd := ((hf.differentiable (by simp) (reorder p)).hasFDerivAt).comp p reorder.hasFDerivAt
  change Function.Injective (fderiv ℝ (f ∘ reorder) p)
  rw [hd.fderiv]
  exact hi.comp reorder_injective

def cornerPiece (b : Bool) : Set H := {p | if b then 0 ≤ p.2.1 else p.2.1 ≤ 0}

theorem cornerPiece_closed (b : Bool) : IsClosed (cornerPiece b) := by
  cases b <;> dsimp [cornerPiece]
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (by fun_prop)

theorem cornerPiece_cover (p : H) : ∃ b, p ∈ cornerPiece b := by
  rcases le_total p.2.1 0 with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

end Poincare4D.ActualFiniteRegularBoundaryAtlas
