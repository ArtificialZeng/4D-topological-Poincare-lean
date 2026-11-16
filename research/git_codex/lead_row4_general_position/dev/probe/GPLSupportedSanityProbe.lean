import GPLSupported
import GPLSanity

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff
namespace Poincare4D.GPL

/-- The base point is (0,2), and the loop touches the flat obstacle at the origin. -/
def touchingLoop (s : ℝ) : E := (0, Complex.ofRealCLM (2 - 8 * s * (1 - s)))

theorem touchingLoop_smooth : ContDiff ℝ ∞ touchingLoop := by
  apply ContDiff.prodMk contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  fun_prop

theorem touchingLoop_ends : touchingLoop 1 = touchingLoop 0 := by
  norm_num [touchingLoop]

theorem touchingLoop_base_outside : touchingLoop 0 ∉ closedBall (0 : E) 1 := by
  norm_num [touchingLoop, mem_closedBall, dist_eq_norm, Prod.norm_def]

theorem touchingLoop_localization :
    (touchingLoop '' Icc 0 1) ∩
      (flatSurface '' closedBall (0 : ℝ × ℝ) 1) ⊆ ball (0 : E) (1 / 2) := by
  rintro x ⟨⟨s, hs, rfl⟩, ⟨p, hp, heq⟩⟩
  have hx : touchingLoop s = 0 := by
    apply Prod.ext
    · rfl
    · exact (congrArg Prod.snd heq).symm
  rw [hx]
  exact mem_ball_self (by norm_num)

/-- The input loop actually intersects the nonempty two-dimensional obstacle. -/
theorem touchingLoop_intersects :
    (0 : E) ∈ (touchingLoop '' Icc 0 1) ∩
      (flatSurface '' closedBall (0 : ℝ × ℝ) 1) := by
  constructor
  · refine ⟨1 / 2, by norm_num, ?_⟩
    norm_num [touchingLoop]
  · exact ⟨0, mem_closedBall_self (by norm_num), by simp [flatSurface]⟩

/-- Nonvacuous use of the exact frozen based-relative producer: a loop meeting
an obstacle is moved off it while fixing a neighbourhood of its base point. -/
theorem touchingLoop_supported_push (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ → E ≃ₜ E,
      SmallIsotopy H (closedBall 0 1) ε ∧ FixesNear H {touchingLoop 0} ∧
      (∀ t, H t (touchingLoop 0) = touchingLoop 0) ∧
      Disjoint ((fun s => H 1 (touchingLoop s)) '' Icc 0 1)
        (flatSurface '' closedBall (0 : ℝ × ℝ) 1) := by
  have hF : Disjoint ({touchingLoop 0} : Set E) (closedBall 0 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hxb
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    exact touchingLoop_base_outside hxb
  obtain ⟨H, hH, hn, hb, _, hd⟩ := loopAvoidanceTarget_holds Unit touchingLoop
    (fun _ => flatSurface) (fun _ => closedBall (0 : ℝ × ℝ) 1)
    0 (1 / 2) 1 ε {touchingLoop 0} (by norm_num) (by norm_num) hε hF
    touchingLoop_base_outside touchingLoop_ends
    (touchingLoop_smooth.differentiable (by simp)).differentiableOn
    (fun _ => isCompact_closedBall _ _)
    (fun _ => (flatSurface_smooth.differentiable (by simp)).differentiableOn)
    (by simpa only [iUnion_const] using touchingLoop_localization)
  exact ⟨H, hH, hn, fun t => (hb t).1, by simpa only [iUnion_const] using hd⟩

end Poincare4D.GPL
