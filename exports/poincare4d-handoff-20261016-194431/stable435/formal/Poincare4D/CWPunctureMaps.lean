import Poincare4D.CWNullHomotopy
import Poincare4D.GeneralPunctureHomotopy

/-! Actual application of the general CW-domain theorem to every benchmark
puncture. Only the source carries a CW structure; none is assumed on the
puncture. This still does not contract the puncture's identity map. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped ContinuousMap

namespace Poincare4D.CWPunctureMaps

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

theorem nullhomotopic
    (h : M ≃ₕ Sphere4) (p : M)
    {X : Type v} [TopologicalSpace X] [T2Space X]
    (C : Set X) [_root_.Topology.CWComplex C]
    (f : C(C, ({p}ᶜ : Set M))) : f.Nullhomotopic := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  exact Poincare4D.CWNullHomotopy.nullhomotopic C
    (fun n hn q => GeneralPunctureHomotopy.homotopyGroup_subsingleton_compl_singleton_of_homotopyEquiv_sphere4
      h p q n hn) f

end Poincare4D.CWPunctureMaps
