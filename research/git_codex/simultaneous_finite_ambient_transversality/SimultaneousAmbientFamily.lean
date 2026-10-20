import FiniteParallelChoices
import FiniteAmbientComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming TransverseSphereIntersections

variable {ι κ X : Type} [Fintype ι] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ι→ℝ} (hr : ∀i,0<r i) {O : ι→Opens X}
  {T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i}
  {C : Set X} {f : κ→CellBoundary 3→X} {ε : ι→ℝ}
  (D : FiniteParallelData r O T C f ε)

/-- The actual local ambient maps, built from the produced small radii. -/
def localAmbient (i : ι) (t : ℝ) : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X :=
  controlledTubeAmbient (O i) (T i) (D.supports.positive i) (D.supports.le_old i)
    (D.normal i).val t

def actualCore (i : ι) : Set X := controlledTubeCore (O i) (T i) (D.supports.radius i)

/-- ONE actual ambient family, a literal finite composition, for ALL original
zero sections at once. No independently existential ambient maps are used. -/
def simultaneousAmbient (t : ℝ) : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X :=
  finiteAmbientCompose (localAmbient D) Finset.univ.toList t

def simultaneousCore : Set X := ⋃i,actualCore D i

omit [Fintype ι] in
theorem localAmbient_stationary (i : ι) (t : ℝ) (x : X) (hx : x∉actualCore D i) :
    localAmbient D i t x=x := controlledTubeAmbient_stationary (O i) (T i)
      (D.supports.positive i) (D.supports.le_old i) (D.normal i).val x hx t

omit [Fintype ι] in
/-- Own-core preservation is PROVED from actual bijectivity and exterior fix. -/
theorem localAmbient_preserves_core (i : ι) (t : ℝ) (x : X) (hx : x∈actualCore D i) :
    localAmbient D i t x∈actualCore D i :=
  ambient_preserves_core (localAmbient D i t) (actualCore D i) (localAmbient_stationary D i t) x hx

omit [Fintype ι] in
/-- Every local time map fixes every OTHER actual core pointwise. -/
theorem localAmbient_fixes_other (i j : ι) (hij : i≠j) (t : ℝ) (x : X)
    (hx : x∈actualCore D j) : localAmbient D i t x=x :=
  localAmbient_stationary D i t x (fun h=>disjoint_left.mp (D.supports.disjoint hij) h hx)

omit [T2Space X] in
theorem simultaneousCore_compact : IsCompact (simultaneousCore D) :=
  isCompact_iUnion (fun i=>controlledTubeCore_compact (O i) (T i)
    (D.supports.positive i) (D.supports.le_old i))

theorem simultaneousAmbient_zero (x : X) : simultaneousAmbient D 0 x=x :=
  finiteAmbientCompose_zero (localAmbient D)
    (fun i y=>controlledTubeAmbient_zero (O i) (T i) (D.supports.positive i)
      (D.supports.le_old i) (D.normal i).val y) _ x

theorem simultaneousAmbient_joint_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>simultaneousAmbient D p.2 p.1) :=
  finiteAmbientCompose_joint_smooth (localAmbient D)
    (fun i=>controlledTubeAmbient_joint_smooth (O i) (T i) (D.supports.positive i)
      (D.supports.le_old i) (D.normal i).val) _

theorem simultaneousAmbient_stationary (t : ℝ) (x : X) (hx : x∉simultaneousCore D) :
    simultaneousAmbient D t x=x :=
  finiteAmbientCompose_stationary (localAmbient D) (actualCore D) (localAmbient_stationary D)
    _ t x (fun i _hi hi=>hx (mem_iUnion.mpr ⟨i,hi⟩))

/-- Literal same global composition agrees with the OWN local map on every
actual support core, for ALL times and ALL core points. -/
theorem simultaneousAmbient_on_core (i : ι) (t : ℝ) (x : X) (hx : x∈actualCore D i) :
    simultaneousAmbient D t x=localAmbient D i t x :=
  finiteAmbientCompose_on_core (localAmbient D) (actualCore D) D.supports.disjoint
    (localAmbient_stationary D) Finset.univ.toList (Finset.nodup_toList _) i
      (by simp) t x hx

include hr in
/-- The SAME ambient endpoint realizes EVERY old sphere point simultaneously,
in the literal original, unscaled normal coordinates. -/
theorem simultaneousAmbient_endpoint (i : ι) (u : CellBoundary 3) :
    simultaneousAmbient D 1 (tubeZeroSphere (hr i) (O i) (T i) u)=
      normalSlice (O i) (T i) (D.normal i) u := by
  rw [simultaneousAmbient_on_core D i 1 _
    (old_zero_mem_controlledTubeCore (O i) (T i) (D.supports.positive i) (hr i) u)]
  exact controlledTubeAmbient_one_zero (O i) (T i) (D.supports.positive i) (D.supports.le_old i)
    (hr i) (D.normal i) (D.small_support i) u

/-- The ORIGINAL protected set is fixed by this SAME global family. Its true
avoidance is produced by finite-radius shrinking from original zero avoidance. -/
theorem simultaneousAmbient_protected (t : ℝ) (x : X) (hx : x∈C) :
    simultaneousAmbient D t x=x :=
  simultaneousAmbient_stationary D t x (by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (D.supports.avoids i) hi hx)

end Poincare4D.SimultaneousFiniteAmbientTransversality
