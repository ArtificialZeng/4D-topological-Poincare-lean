import CoordinateLowerExtension

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.CompactLowerNormalExtension
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)

def lowerForward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) : lowerCone hk c ε :=
  lowerFromCoordinates hk c ε hε
    (coordinateForward C D hD s (lowerToCoordinates hk c ε hε z))
def lowerBackward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) : lowerCone hk c ε :=
  lowerFromCoordinates hk c ε hε
    (coordinateBackward C D hD s (lowerToCoordinates hk c ε hε z))

theorem lowerBackward_forward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    lowerBackward hk c ε hε C D hD s (lowerForward hk c ε hε C D hD s z)=z := by
  unfold lowerBackward lowerForward
  rw [lowerTo_from,coordinateBackward_forward,lowerFrom_to]

theorem lowerForward_backward (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    lowerForward hk c ε hε C D hD s (lowerBackward hk c ε hε C D hD s z)=z := by
  unfold lowerBackward lowerForward
  rw [lowerTo_from,coordinateForward_backward,lowerFrom_to]

theorem continuous_lowerForward (C : Config) (D : ℝ) (hD : 0<D) :
    Continuous (fun z : unitInterval × lowerCone hk c ε => lowerForward hk c ε hε C D hD z.1 z.2) := by
  have hp : Continuous (fun z : unitInterval × lowerCone hk c ε =>
      (z.1,lowerToCoordinates hk c ε hε z.2)) :=
    continuous_fst.prodMk ((continuous_lowerToCoordinates hk c ε hε).comp continuous_snd)
  exact (continuous_lowerFromCoordinates hk c ε hε).comp
    ((continuous_coordinateForward (n:=n) (k:=k) C D hD).comp hp)

theorem continuous_lowerBackward (C : Config) (D : ℝ) (hD : 0<D) :
    Continuous (fun z : unitInterval × lowerCone hk c ε => lowerBackward hk c ε hε C D hD z.1 z.2) := by
  have hp : Continuous (fun z : unitInterval × lowerCone hk c ε =>
      (z.1,lowerToCoordinates hk c ε hε z.2)) :=
    continuous_fst.prodMk ((continuous_lowerToCoordinates hk c ε hε).comp continuous_snd)
  exact (continuous_lowerFromCoordinates hk c ε hε).comp
    ((continuous_coordinateBackward (n:=n) (k:=k) C D hD).comp hp)

/-- Conjugation by the ORIGINAL complete normal collar. The source and target
are the very same original lowerCone, not a substitute normal-form model. -/
def lowerHomeomorph (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval) :
    lowerCone hk c ε ≃ₜ lowerCone hk c ε where
  toFun := lowerForward hk c ε hε C D hD s
  invFun := lowerBackward hk c ε hε C D hD s
  left_inv := lowerBackward_forward hk c ε hε C D hD s
  right_inv := lowerForward_backward hk c ε hε C D hD s
  continuous_toFun := (continuous_lowerForward hk c ε hε C D hD).curry_right (x:=s)
  continuous_invFun := (continuous_lowerBackward hk c ε hε C D hD).curry_right (x:=s)

theorem lowerHomeomorph_eq_conjugate (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval) :
    lowerHomeomorph hk c ε hε C D hD s=
      (lowerNormalCollar hk c ε hε).trans
        ((coordinateHomeomorph C D hD s).trans (lowerNormalCollar hk c ε hε).symm) := by
  apply Homeomorph.ext
  intro z
  rfl

@[simp] theorem lowerHomeomorph_apply (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) : lowerHomeomorph hk c ε hε C D hD s z=lowerForward hk c ε hε C D hD s z := rfl

theorem lowerForward_coordinates (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    lowerToCoordinates hk c ε hε (lowerForward hk c ε hε C D hD s z)=
      coordinateForward C D hD s (lowerToCoordinates hk c ε hε z) :=
  lowerTo_from hk c ε hε _

theorem lowerForward_depth (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    lowerDepth hk ε (lowerForward hk c ε hε C D hD s z).1=lowerDepth hk ε z.1 := by
  have hc := congrArg (fun q : LowerCoordinates n k => (q.2.2:ℝ))
    (lowerForward_coordinates hk c ε hε C D hD s z)
  exact hc

theorem lowerForward_negative_unit (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    (lowerToCoordinates hk c ε hε (lowerForward hk c ε hε C D hD s z)).1=
      (lowerToCoordinates hk c ε hε z).1 := by
  rw [lowerForward_coordinates]
  rfl

@[simp] theorem lowerForward_zero (C : Config) (D : ℝ) (hD : 0<D)
    (z : lowerCone hk c ε) : lowerForward hk c ε hε C D hD 0 z=z := by
  unfold lowerForward
  rw [coordinateForward_zero,lowerFrom_to]

@[simp] theorem lowerHomeomorph_zero (C : Config) (D : ℝ) (hD : 0<D) :
    lowerHomeomorph hk c ε hε C D hD 0=Homeomorph.refl (lowerCone hk c ε) := by
  apply Homeomorph.ext
  exact lowerForward_zero hk c ε hε C D hD

theorem lowerForward_deep_fixed (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) (hz : D≤lowerDepth hk ε z.1) :
    lowerForward hk c ε hε C D hD s z=z := by
  have hc := coordinateForward_deep_fixed C D hD s (lowerToCoordinates hk c ε hε z) hz
  unfold lowerForward
  rw [hc,lowerFrom_to]

theorem lowerForward_outer_fixed (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε)
    (hz : C.outer^2≤energy (lowerToCoordinates hk c ε hε z).2.1) :
    lowerForward hk c ε hε C D hD s z=z := by
  have hc := coordinateForward_outer_fixed C D hD s (lowerToCoordinates hk c ε hε z) hz
  unfold lowerForward
  rw [hc,lowerFrom_to]

theorem lowerForward_end_iff (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) :
    (lowerForward hk c ε hε C D hD s z).1.2=0 ↔ z.1.2=0 := by
  have h := coordinateForward_end_iff C D hD s (lowerToCoordinates hk c ε hε z)
  have ht : ((coordinateForward C D hD s (lowerToCoordinates hk c ε hε z)).2.1.2:ℝ)=0 ↔
      ((lowerToCoordinates hk c ε hε z).2.1.2:ℝ)=0 :=
    NNReal.coe_eq_zero.trans (h.trans NNReal.coe_eq_zero.symm)
  exact ht

theorem lowerForward_front_raw (C : Config) (D : ℝ) (hD : 0<D) (s : unitInterval)
    (z : lowerCone hk c ε) (hd : lowerDepth hk ε z.1=0)
    (hr : (lowerToCoordinates hk c ε hε z).2.1∈rectangle C.r₀ C.h) :
    lowerForward hk c ε hε C D hD s z=
      lowerFromCoordinates hk c ε hε
        ((lowerToCoordinates hk c ε hε z).1,
          (forward C.r₀ C.h C.r₁ s (lowerToCoordinates hk c ε hε z).2.1,
            (lowerToCoordinates hk c ε hε z).2.2)) := by
  have hd' : (lowerToCoordinates hk c ε hε z).2.2=0 := NNReal.eq hd
  unfold lowerForward
  rw [coordinateForward_front_raw C D hD s _ hd' hr]

#print axioms lowerHomeomorph
#print axioms lowerForward_front_raw
end Poincare4D.CompactLowerNormalExtension
