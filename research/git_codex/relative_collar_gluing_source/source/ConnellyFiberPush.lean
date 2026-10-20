import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Function

namespace Poincare4D.ConnellyFiberPush

/-- Connelly, PAMS 27 (1971), p.181: the new bottom of one collar fiber.
The old depth is `a ∈ [-1,0]`; a cutoff `l ∈ [0,1]` lowers it towards `-1`. -/
def lowered (a l : ℝ) : ℝ := (1-l)*a-l

/-- The actual affine map `[a,1] → [lowered a l,1]`, extended to all real
heights so that its inverse and parameter dependence can be stated directly. -/
def stretch (a l t : ℝ) : ℝ :=
  1 + ((1-lowered a l)/(1-a))*(t-1)

def unstretch (a l t : ℝ) : ℝ :=
  1 + ((1-a)/(1-lowered a l))*(t-1)

theorem lowered_mem (a l : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) : lowered a l ∈ Icc (-1:ℝ) 0 := by
  rcases ha with ⟨ha₀,ha₁⟩
  rcases hl with ⟨hl₀,hl₁⟩
  constructor
  · dsimp [lowered]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl₁) (show 0≤a+1 by linarith)]
  · dsimp [lowered]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl₁) ha₁]

theorem lowered_le (a l : ℝ) (ha : -1≤a) (hl : 0≤l) : lowered a l≤a := by
  dsimp [lowered]
  nlinarith [mul_nonneg hl (show 0≤a+1 by linarith)]

@[simp] theorem lowered_zero (a : ℝ) : lowered a 0=a := by simp [lowered]
@[simp] theorem lowered_one (a : ℝ) : lowered a 1= -1 := by simp [lowered]
@[simp] theorem lowered_bottom (l : ℝ) : lowered (-1) l= -1 := by dsimp [lowered]; ring

theorem one_sub_old_pos (a : ℝ) (ha : a≤0) : 0<1-a := by linarith

theorem one_sub_lowered_pos (a l : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) : 0<1-lowered a l := by
  have h := (lowered_mem a l ha hl).2
  linarith

theorem stretch_old (a l : ℝ) (ha : a≤0) : stretch a l a=lowered a l := by
  have h : 1-a≠0 := ne_of_gt (one_sub_old_pos a ha)
  dsimp [stretch]
  field_simp; ring

@[simp] theorem stretch_top (a l : ℝ) : stretch a l 1=1 := by simp [stretch]

theorem stretch_zero (a t : ℝ) (ha : a≤0) : stretch a 0 t=t := by
  have h : 1-a≠0 := ne_of_gt (one_sub_old_pos a ha)
  simp [stretch, h]

theorem unstretch_stretch (a l t : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) : unstretch a l (stretch a l t)=t := by
  have h₁ : 1-a≠0 := ne_of_gt (one_sub_old_pos a ha.2)
  have h₂ : 1-lowered a l≠0 := ne_of_gt (one_sub_lowered_pos a l ha hl)
  dsimp [unstretch, stretch]
  field_simp; ring

theorem stretch_unstretch (a l t : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) : stretch a l (unstretch a l t)=t := by
  have h₁ : 1-a≠0 := ne_of_gt (one_sub_old_pos a ha.2)
  have h₂ : 1-lowered a l≠0 := ne_of_gt (one_sub_lowered_pos a l ha hl)
  dsimp [unstretch, stretch]
  field_simp; ring

theorem stretch_strictMono (a l : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) : StrictMono (stretch a l) := by
  intro t u htu
  have hp := div_pos (one_sub_lowered_pos a l ha hl) (one_sub_old_pos a ha.2)
  dsimp [stretch]
  nlinarith

theorem stretch_mem_iff (a l t : ℝ) (ha : a ∈ Icc (-1:ℝ) 0)
    (hl : l ∈ Icc (0:ℝ) 1) :
    stretch a l t ∈ Icc (lowered a l) 1 ↔ t ∈ Icc a 1 := by
  have hm := stretch_strictMono a l ha hl
  constructor
  · intro h
    constructor
    · apply hm.le_iff_le.mp
      rw [stretch_old a l ha.2]
      exact h.1
    · apply hm.le_iff_le.mp
      rw [stretch_top]
      exact h.2
  · intro h
    constructor
    · rw [← stretch_old a l ha.2]
      exact hm.monotone h.1
    · calc
        stretch a l t ≤ stretch a l 1 := hm.monotone h.2
        _ = 1 := stretch_top a l

variable {B : Type*} [TopologicalSpace B]

/-- The SAME explicit fiber push depends continuously on the base and has
a continuous inverse. It preserves every base-marked subspace, without any
invariance or collar-equivalence hypothesis. This is the local algebra used
before pasting in the adjoined collar; it is not the global collaring theorem. -/
def fiberHomeomorph (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) :
    (B×ℝ) ≃ₜ (B×ℝ) where
  toFun p := (p.1,stretch (a p.1) (l p.1) p.2)
  invFun p := (p.1,unstretch (a p.1) (l p.1) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact unstretch_stretch _ _ _ (ha _) (hl _)
  right_inv p := by
    apply Prod.ext
    · rfl
    · exact stretch_unstretch _ _ _ (ha _) (hl _)
  continuous_toFun := by
    apply continuous_fst.prodMk
    dsimp only [stretch]
    apply continuous_const.add
    apply Continuous.mul
    · apply Continuous.div
      · dsimp [lowered]; fun_prop
      · exact continuous_const.sub (ca.comp continuous_fst)
      · intro p
        exact ne_of_gt (one_sub_old_pos _ (ha p.1).2)
    · exact continuous_snd.sub continuous_const
  continuous_invFun := by
    apply continuous_fst.prodMk
    dsimp only [unstretch]
    apply continuous_const.add
    apply Continuous.mul
    · apply Continuous.div
      · exact continuous_const.sub (ca.comp continuous_fst)
      · dsimp [lowered]; fun_prop
      · intro p
        exact ne_of_gt (one_sub_lowered_pos _ _ (ha p.1) (hl p.1))
    · exact continuous_snd.sub continuous_const

theorem fiberHomeomorph_base (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) (p : B×ℝ) :
    (fiberHomeomorph a l ca cl ha hl p).1=p.1 := rfl

theorem fiberHomeomorph_marked_iff (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (E : Set B) (p : B×ℝ) :
    fiberHomeomorph a l ca cl ha hl p∈E×ˢ(univ:Set ℝ) ↔ p∈E×ˢ(univ:Set ℝ) := by
  rfl

theorem fiberHomeomorph_zero_cutoff (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (p : B×ℝ) (hp : l p.1=0) : fiberHomeomorph a l ca cl ha hl p=p := by
  apply Prod.ext
  · rfl
  · change stretch (a p.1) (l p.1) p.2=p.2
    rw [hp]
    exact stretch_zero _ _ (ha _).2

theorem fiberHomeomorph_top (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) (b : B) :
    fiberHomeomorph a l ca cl ha hl (b,1)=(b,1) := by
  apply Prod.ext
  · rfl
  · exact stretch_top _ _

theorem fiberHomeomorph_interval_iff (a l : B→ℝ)
    (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) (p : B×ℝ) :
    (fiberHomeomorph a l ca cl ha hl p).2∈Icc (lowered (a p.1) (l p.1)) 1 ↔
    p.2∈Icc (a p.1) 1 := stretch_mem_iff _ _ _ (ha _) (hl _)

/-- The variable closed fibers occurring literally in the finite-push invariant:
inside the adjoined local chart the current image consists of these points. -/
def closedFiberRegion (a : B→ℝ) : Set (B×ℝ) := {p | p.2∈Icc (a p.1) 1}

/-- No desired local equivalence is an input: the explicit affine formula
constructs the homeomorphism from the old epigraph to its lowered epigraph. -/
def epigraphHomeomorph (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1) :
    closedFiberRegion a ≃ₜ closedFiberRegion (fun b=>lowered (a b) (l b)) :=
  (fiberHomeomorph a l ca cl ha hl).subtype
    (fun p=>(fiberHomeomorph_interval_iff a l ca cl ha hl p).symm)

theorem epigraphHomeomorph_base (a l : B→ℝ) (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (p : closedFiberRegion a) :
    (epigraphHomeomorph a l ca cl ha hl p).val.1=p.val.1 := rfl

theorem epigraphHomeomorph_marked_iff (a l : B→ℝ)
    (ca : Continuous a) (cl : Continuous l)
    (ha : ∀b,a b∈Icc (-1:ℝ) 0) (hl : ∀b,l b∈Icc (0:ℝ) 1)
    (E : Set B) (p : closedFiberRegion a) :
    (epigraphHomeomorph a l ca cl ha hl p).val.1∈E ↔ p.val.1∈E := Iff.rfl

end Poincare4D.ConnellyFiberPush
