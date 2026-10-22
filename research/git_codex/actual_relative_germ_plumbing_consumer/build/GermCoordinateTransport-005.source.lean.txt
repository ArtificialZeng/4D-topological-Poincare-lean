import PrescribedQuotientTarget
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing
open ActualDoublePointNormalForm

abbrev Ambient := ℂ × ℂ

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Genuine continuous linear equivalence, not an isometry: Ambient has the
product max norm, whereas E4 carries its usual Euclidean inner product. -/
def ambientEuclidean : Ambient ≃L[ℝ] E4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Ambient, Module.finrank_prod])

def zeroAxis : Set Ambient := {p | p.2 = 0}
def euclideanZeroAxis : Set E4 := ambientEuclidean '' zeroAxis
def euclideanTransport (f : Ambient → Ambient) : E4 → E4 :=
  fun x => ambientEuclidean (f (ambientEuclidean.symm x))

theorem euclideanTransport_at (f : Ambient → Ambient) (x : Ambient) :
    euclideanTransport f (ambientEuclidean x) = ambientEuclidean (f x) := by
  simp [euclideanTransport]

theorem euclideanTransport_zero {f : Ambient → Ambient} (h : f 0 = 0) :
    euclideanTransport f 0 = 0 := by
  simp [euclideanTransport, h]

theorem euclideanTransport_smooth {f : Ambient → Ambient} {U : Set Ambient}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (euclideanTransport f) (ambientEuclidean '' U) := by
  apply ambientEuclidean.contDiff.contDiffOn.comp
  · apply hf.comp ambientEuclidean.symm.contDiff.contDiffOn
    rintro x ⟨y,hy,rfl⟩
    simpa using hy
  · exact mapsTo_univ _ _

theorem euclideanTransport_derivative {f : Ambient → Ambient}
    (hf : DifferentiableAt ℝ f 0)
    (hD : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ Ambient) :
    fderiv ℝ (euclideanTransport f) 0 = ContinuousLinearMap.id ℝ E4 := by
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ Ambient) 0 := by
    simpa only [hD] using hf.hasFDerivAt
  have hd0 : HasFDerivAt f (ContinuousLinearMap.id ℝ Ambient)
      (ambientEuclidean.symm (0:E4)) := by simpa only [map_zero] using hd
  have hc := hd0.comp (0:E4) ambientEuclidean.symm.hasFDerivAt
  have hd' := ambientEuclidean.hasFDerivAt.comp (0:E4) hc
  have hid : ambientEuclidean.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ Ambient).comp ambientEuclidean.symm.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ E4 := by
    ext x
    simp
  unfold euclideanTransport
  simpa only [hid, Function.comp_def] using hd'.fderiv

theorem euclideanTransport_axis {f : Ambient → Ambient} {U : Set Ambient}
    (hf : ∀ p∈U, p∈zeroAxis → f p=p) :
    ∀ x∈ambientEuclidean '' U, x∈euclideanZeroAxis → euclideanTransport f x=x := by
  rintro x ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hqp : q=p := ambientEuclidean.injective he
  subst q
  rw [euclideanTransport_at,hf p hp hq]

end Poincare4D.ActualRelativeGermPlumbing
