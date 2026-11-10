import Poincare4D.GlobalSelfPlumbing
import IdealHandleModel
set_option autoImplicit false
namespace HandleReview
-- Checks the actual repository type referred to by SPEC.md:72.
example : Poincare4D.GlobalSelfPlumbing.Plane = ℂ := rfl
example : Poincare4D.KinkyPlumbing.Plane = ℂ := rfl
example (r : ℝ) (z : Poincare4D.GlobalSelfPlumbing.Plane) :
    (r : ℂ) * z = (r : ℂ) * (z : ℂ) := rfl
end HandleReview
