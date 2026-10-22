import FullRoomTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualNativeTwistRoom

def fourCoordinates : Four ≃ₗ[ℝ] Plane × Plane where
  toFun q := ((q 0,q 1),(q 2,q 3))
  invFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  map_add' q p := rfl
  map_smul' c q := rfl

def fourCoordinatesCL : Four ≃L[ℝ] Plane × Plane := fourCoordinates.toContinuousLinearEquiv

def frameDenom (n : E2) : ℝ := n 0^2+n 1^2
def frameRead (n z : E2) : Plane :=
  ((n 0*z 0+n 1*z 1)/frameDenom n,(-n 1*z 0+n 0*z 1)/frameDenom n)

theorem frameDenom_pos {n : E2} (hn : n≠0) : 0<frameDenom n := by
  have hs : n 0≠0 ∨ n 1≠0 := by
    by_contra he
    push Not at he
    apply hn
    ext i
    fin_cases i <;> simp [he.1,he.2]
  rcases hs with hs|hs
  · have := sq_pos_of_ne_zero hs
    dsimp [frameDenom]; nlinarith [sq_nonneg (n 1)]
  · have := sq_pos_of_ne_zero hs
    dsimp [frameDenom]; nlinarith [sq_nonneg (n 0)]

theorem frameRead_columns {n : E2} (hn : n≠0) (z : Plane) : frameRead n (normalColumns n z)=z := by
  have hd := (frameDenom_pos hn).ne'
  apply Prod.ext
  all_goals dsimp [frameRead]
  all_goals simp [normalColumns_apply,normalQuarterTurn,smul_eq_mul]
  all_goals field_simp [hd]
  all_goals simp only [frameDenom]
  all_goals ring

theorem columns_frameRead {n : E2} (hn : n≠0) (z : E2) : normalColumns n (frameRead n z)=z := by
  have hd := (frameDenom_pos hn).ne'
  ext i
  fin_cases i <;> simp [normalColumns_apply,normalQuarterTurn,frameRead,smul_eq_mul]
  all_goals field_simp [hd]
  all_goals simp only [frameDenom]
  all_goals ring

theorem frameRead_is_inverse {n : E2} (hn : n≠0) (z : E2) : frameRead n z=(normalFrame n hn).symm z := by
  apply (normalFrame n hn).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact columns_frameRead hn z

variable (a : E2) (n : ℝ → E2)

def frameForward (p : Plane × Plane) : Plane × E2 :=
  (p.1,a+p.2.1 • n p.1.1+p.2.2 • normalQuarterTurn (n p.1.1))
def frameBackward (p : Plane × E2) : Plane × Plane :=
  (p.1,frameRead (n p.1.1) (p.2-a))

theorem frameForward_smooth (hs : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (frameForward a n) := by
  have hj := quarterTurn_smooth
  unfold frameForward
  fun_prop

theorem frameBackward_smooth (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (frameBackward a n) := by
  have hd : ∀ p : Plane × E2, frameDenom (n p.1.1)≠0 := fun p=>(frameDenom_pos (hn p.1.1)).ne'
  unfold frameBackward frameRead frameDenom at *
  fun_prop (disch := exact hd _)

def frameHomeomorph (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n) : (Plane × Plane) ≃ₜ (Plane × E2) where
  toFun := frameForward a n
  invFun := frameBackward a n
  left_inv p := by
    refine Prod.ext (by rfl) ?_
    change frameRead (n p.1.1) (a+p.2.1 • n p.1.1+p.2.2 • normalQuarterTurn (n p.1.1)-a)=p.2
    have he : a+p.2.1 • n p.1.1+p.2.2 • normalQuarterTurn (n p.1.1)-a=normalColumns (n p.1.1) p.2 := by
      rw [normalColumns_apply]; abel
    rw [he]
    exact frameRead_columns (hn _) _
  right_inv p := by
    refine Prod.ext (by rfl) ?_
    change a+(frameRead (n p.1.1) (p.2-a)).1 • n p.1.1+
      (frameRead (n p.1.1) (p.2-a)).2 • normalQuarterTurn (n p.1.1)=p.2
    have he := columns_frameRead (hn p.1.1) (p.2-a)
    rw [normalColumns_apply] at he
    have hh := congrArg (fun z : E2=>a+z) he
    convert hh using 1 <;> abel
  continuous_toFun := (frameForward_smooth a n hs).continuous
  continuous_invFun := (frameBackward_smooth a n hn hs).continuous

def fullFrame (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n) : Four ≃ₜ (Plane × E2) := fourCoordinatesCL.toHomeomorph.trans (frameHomeomorph a n hn hs)

theorem fullFrame_smooth (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (fullFrame a n hn hs) :=
  (frameForward_smooth a n hs).comp fourCoordinatesCL.contDiff

theorem fullFrame_inverse_smooth (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (fullFrame a n hn hs).symm :=
  fourCoordinatesCL.symm.contDiff.comp (frameBackward_smooth a n hn hs)
end Poincare4D.ActualNativeTwistRoomFull
