import TruncatedC3Incidence
import IncomingAtlas

/-! # CL-ACTUAL-CHILD-CORE-NATIVE-GERMS: frozen target

Freedman 1982, printed pp. 385 and 388: C3 consists of the original child cores and their mapping cylinders, and
Lemma 4.2 requires an immersed surface.

The target asks for EVERY original interior point `x` of the child core disk (`‖x‖ < outerRadius m`) of the depth-two
vertex `w`, in the SAME native manifold `ieSet T v` (`v = (T.children 1 w).1`) with the `ieFamily` instances. At `x`
there must be a local total representative `g : ℂ → ieSet T v` that:
- is smooth at `x`;
- has injective `mfderiv` at `x`;
- agrees on an actual open germ with the LITERAL original core `truncC3Map T w (Sum.inl y)`.

The kink double points and the port transition circles are NOT excluded. No smoothness, immersion, chart, germ or
rank premise is assumed, and no replacement disk is used.

NOT claimed: boundary-seam or cylinder regularity, or the source gluing (root `6f7be4356`). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualChildCoreNativeGerms
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)

/-- **The frozen raw target.** -/
def childCoreNativeGermTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (x : ℂ), ‖x‖ < FiniteKinkPorts.outerRadius (T.kinkCount 2 w) →
      ∃ g : ℂ → ieSet T (T.children 1 w).1,
        ContMDiffAt IPlane JFour ∞ g x ∧
        Function.Injective (mfderiv IPlane JFour g x) ∧
        ∀ᶠ y in 𝓝 x, ∃ hy : ‖y‖ ≤ FiniteKinkPorts.outerRadius (T.kinkCount 2 w),
          g y = ActualTruncatedThirdCoreIncidence.truncC3Map T w
            (Sum.inl ⟨y, Metric.mem_closedBall_zero_iff.mpr hy⟩)

theorem childCoreNativeGermExactRaw (h : childCoreNativeGermTarget) : childCoreNativeGermTarget := h

end Poincare4D.ActualChildCoreNativeGerms
#print axioms Poincare4D.ActualChildCoreNativeGerms.childCoreNativeGermTarget
