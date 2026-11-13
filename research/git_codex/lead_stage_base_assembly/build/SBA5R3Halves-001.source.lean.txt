import SBA5GapR3
import SBA5ResidualR2OpenCover
import SBaseChildCompat
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SBA5.R3
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead
open R2

def concreteChild {n : ℕ} (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hεδ : ε < δ) (hε : ε < 1/16) : ChildHalf sign δ where
  ε := ε
  ε_pos := hε0
  ε_lt := hεδ
  ε_small := hε
  G := SBase.childMap sign hδ hε0 hε
  coordinates := SBase.childMap_coordinates sign hδ hε0 hε
  emb := fun _ => SBase.childMap_open sign hδ hε0 hε
  trace := SBase.childMap_trace sign hδ hε0 hε
  boundary := SBase.childMap_boundary sign hδ hε0 hε
  charts := fun τ θ => ⟨SBase.childChart sign hδ hε0 hε τ θ,
    SBase.childChart_source sign hδ hε0 hε τ θ,SBase.childChart_apply sign hδ hε0 hε τ θ,
    SBase.childChart_good sign hδ hε0 hε τ θ,fun c θ' η e _ hη hn =>
      SBase.childChart_normal_compat sign hδ hε0 hε τ θ θ' η c e hη hn⟩

variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m)

theorem parent_width_small (P : R2.Parent s) : P.ε < 1/16 := by
  have hd : 0 < s.delta := ExplicitFiniteGeneratorTubes.radius_pos _ _
  have he := P.ε_small
  change s.delta + P.ε ≤ 1/16 at he
  linarith

def concreteHalves (P : R2.Parent s) : Halves s where
  P := P
  C := concreteChild (T.sign (s.d+1) s.w) (ExplicitFiniteGeneratorTubes.radius_pos _ _)
    P.ε_pos P.ε_lt (parent_width_small s P)
  width_le := le_rfl

end Poincare4D.SBA5.R3
