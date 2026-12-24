import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Submission.P4D.ParameterFibers
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology Function
open scoped ContinuousMap

namespace LashofGoodPosition

variable {P T X Y Z W : Type*} [TopologicalSpace P] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- Products of actual local homeomorphisms, with no separation assumptions. -/
theorem localHomeomorph_prodMap {f : X → Y} {g : Z → W}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x,z⟩
  obtain ⟨ef,hx,rfl⟩ := hf x
  obtain ⟨eg,hz,rfl⟩ := hg z
  exact ⟨ef.prod eg,⟨hx,hz⟩,rfl⟩

/-- The actual product rearrangement used to add a constant parameter. -/
def parameterShuffle (P T X : Type*) [TopologicalSpace P] [TopologicalSpace T]
    [TopologicalSpace X] : ((P × T) × X) ≃ₜ (T × (P × X)) where
  toFun z := (z.1.2,(z.1.1,z.2))
  invFun z := ((z.2.1,z.1),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  continuous_invFun := (continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd

/-- Adding a genuinely independent parameter preserves total-space regularity,
by a product with the identity and actual homeomorphism rearrangements. -/
def addParameter (f : LashofHandleContract.RegularFamily P X Y) :
    LashofHandleContract.RegularFamily (P × T) X Y where
  eval := ⟨fun z => f.eval (z.1.1,z.2),
    f.eval.continuous.comp (continuous_fst.fst.prodMk continuous_snd)⟩
  regular := by
    have hr := localHomeomorph_prodMap (Homeomorph.refl T).isLocalHomeomorph f.regular
    exact (parameterShuffle P T Y).symm.isLocalHomeomorph.comp
      (hr.comp (parameterShuffle P T X).isLocalHomeomorph)

/-- Postcomposition by an actual local homeomorphism preserves regularity. -/
def postcompose (f : LashofHandleContract.RegularFamily P X Y)
    (τ : Y → Z) (hτ : IsLocalHomeomorph τ) :
    LashofHandleContract.RegularFamily P X Z where
  eval := ⟨fun z => τ (f.eval z),hτ.continuous.comp f.eval.continuous⟩
  regular := (localHomeomorph_prodMap (Homeomorph.refl P).isLocalHomeomorph hτ).comp f.regular

/-- Normalize the ambient family at its own time-zero map, in the actual order
K_(p,t) after K_(p,0) inverse. -/
def adjustment (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) (q : P × unitInterval) : X ≃ₜ X :=
  (ParameterHomeomorph.fiber K hp (q.1,0)).symm.trans
    (ParameterHomeomorph.fiber K hp q)

@[simp] theorem adjustment_apply
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) (p : P) (t : unitInterval) (x : X) :
    adjustment K hp (p,t) x =
      ParameterHomeomorph.fiber K hp (p,t)
        ((ParameterHomeomorph.fiber K hp (p,0)).symm x) := rfl

@[simp] theorem adjustment_zero
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) (p : P) (x : X) :
    adjustment K hp (p,0) x = x :=
  (ParameterHomeomorph.fiber K hp (p,0)).apply_symm_apply x

theorem continuous_adjustment
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) :
    Continuous (fun z : (P × unitInterval) × X => adjustment K hp z.1 z.2) := by
  have hzero : Continuous (fun z : (P × unitInterval) × X =>
      (ParameterHomeomorph.fiber K hp (z.1.1,0)).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm K hp).comp
    ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd)
  exact (ParameterHomeomorph.continuous_fiber K hp).comp
    (continuous_fst.prodMk hzero)

theorem continuous_adjustment_symm
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) :
    Continuous (fun z : (P × unitInterval) × X => (adjustment K hp z.1).symm z.2) := by
  have hzero : Continuous (fun z : (P × unitInterval) × X =>
      ParameterHomeomorph.fiber K hp (z.1.1,0) z.2) :=
    (ParameterHomeomorph.continuous_fiber K hp).comp
    ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd)
  exact hzero.comp (continuous_fst.prodMk (ParameterHomeomorph.continuous_fiber_symm K hp))

/-- The adjusted family is a genuine total homeomorphism, not just a collection
of continuous fiberwise formulas. -/
def adjustmentTotal
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) :
    ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X) where
  toFun z := (z.1,adjustment K hp z.1 z.2)
  invFun z := (z.1,(adjustment K hp z.1).symm z.2)
  left_inv z := Prod.ext rfl ((adjustment K hp z.1).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((adjustment K hp z.1).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk (continuous_adjustment K hp)
  continuous_invFun := continuous_fst.prodMk (continuous_adjustment_symm K hp)

/-- Fixing a point at every time also fixes it after normalization; inverse
fixing follows from the actual homeomorphism and is not an extra premise. -/
theorem adjustment_fixed
    (K : ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X))
    (hp : ∀ z, (K z).1 = z.1) (D : Set X)
    (hfix : ∀ (q : P × unitInterval) x, x ∉ D → (K (q,x)).2 = x)
    (p : P) (t : unitInterval) (x : X) (hx : x ∉ D) :
    adjustment K hp (p,t) x = x := by
  have hzero : ParameterHomeomorph.fiber K hp (p,0) x = x := hfix (p,0) x hx
  have hi : (ParameterHomeomorph.fiber K hp (p,0)).symm x = x := by
    have he := congrArg (ParameterHomeomorph.fiber K hp (p,0)).symm hzero
    simpa only [Homeomorph.symm_apply_apply] using he.symm
  rw [adjustment_apply,hi]
  exact hfix (p,t) x hx

end LashofGoodPosition
