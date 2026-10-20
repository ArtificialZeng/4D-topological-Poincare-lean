import ActualWholeFrontierCharts
import FiniteSelectedFootPhysicalCorners
import OriginalStageDerivativeSigns
import OriginalStageFamilyBinding
import ActualFiniteIsolatedCharts
import FixedCornerChartConsumers
import FiniteStrictHalfhandleInterior
import ActualUnmodifiedFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFullPhysicalFrontierAtlas
open ActualRelativeHalfhandlePairQuotient
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}


open ActualFinitePhysicalHalfhandleFamily ActualPhysicalStageRefinement
  ActualFiniteAugmentationLocalization ActualCornerModelFixedCoordinates
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts ActualNativeHalfhandlePhysicalFaces
  NativeArcNormalLift ActualActiveSlotCoordinates ActualFootCornerStraightening
  ActualFootAdjoiningRegion ActualStrictHalfhandleInterior ActualFrontierClassification

variable (Q : FinitePhysicalRetainedFamily F)

open ActualUnchangedPhysicalFrontier ActualRegularFootOpenCornerChart ActualTopOpenCorner

/-- Explicit sign flip, with the actual transverse Euclidean coordinates
converted by the existing continuous linear equivalence to fixed sup slots. -/
def realSignCoordinates : (ℝ×EuclideanSpace ℝ (Fin 4)) ≃ₜ FixedRealModel where
  toFun y := (-y.1,(EuclideanSpace.equiv (Fin 4) ℝ) y.2)
  invFun y := (-y.1,(EuclideanSpace.equiv (Fin 4) ℝ).symm y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Same true sign/transverse change at either physical end, keeping the
actual independent nonnegative normal clock EXACTLY unchanged. -/
def boundarySignCoordinates :
    ((ℝ×EuclideanSpace ℝ (Fin 3))×Ici (0:ℝ)) ≃ₜ FixedBoundaryModel where
  toFun y := ((-y.1.1,(EuclideanSpace.equiv (Fin 3) ℝ) y.1.2),y.2)
  invFun y := ((-y.1.1,(EuclideanSpace.equiv (Fin 3) ℝ).symm y.1.2),y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The already-proved genuine ambient old-frontier IFT chart, with its
positive-height convention converted explicitly to the requested ≤0. -/
theorem unchanged_real_chart (x : CappedCylinder (U:Set P))
    (hx : x∈frontier (actualA Q)) (hfree : x∉finiteWholeObstacle Q.family)
    (hxB : x∉range (bottom (U:Set P))) (hxT : x∉range (top (U:Set P))) :
    RealChartAt (actualA Q) x := by
  have h0 : (x.val.2:ℝ)≠0 := fun h=>hxB ((mem_bottom_iff_clock_zero x).mpr h)
  have h1 : (x.val.2:ℝ)≠1 := fun h=>hxT ((mem_top_iff_clock_one x).mpr h)
  have hclock : 0<(x.val.2:ℝ) ∧ (x.val.2:ℝ)<1 :=
    ⟨lt_of_le_of_ne x.val.2.property.1 h0.symm,lt_of_le_of_ne x.val.2.property.2 h1⟩
  obtain ⟨φ,hxφ,_,hall⟩ := exists_interior_unmodified_frontier_chart Q.family x hx hfree hclock
  let ψ := changeSource realSignCoordinates φ
  refine ⟨ψ,?_,?_⟩
  · rw [changeSource_target]
    exact hxφ
  · intro y hy
    have hz := (changeSource_source realSignCoordinates φ y).mp hy
    obtain ⟨hcut,_,_,hB,hT⟩ := hall _ hz
    refine ⟨hcut.trans ?_,hB,hT⟩
    change 0≤ -y.1 ↔ y.1≤0
    constructor <;> intro h <;> linarith

/-- Untouched bottom frontier, already classified and actually charted in W,
with only fixed-coordinate/sign conversion performed here. -/
theorem unchanged_bottom_chart (p : P)
    (hx : bottom (U:Set P) p∈frontier (actualA Q))
    (hfree : bottom (U:Set P) p∉finiteWholeObstacle Q.family) :
    BoundaryChartAt (actualA Q) (range (bottom (U:Set P))) (range (top (U:Set P)))
      (bottom (U:Set P) p) := by
  obtain ⟨φ,hxφ,hall⟩ := exists_bottom_unmodified_frontier_chart Q.family p hx hfree
  let ψ := changeSource boundarySignCoordinates φ
  refine ⟨ψ,?_,?_⟩
  · rw [changeSource_target]
    exact hxφ
  · intro y hy
    have hz := (changeSource_source boundarySignCoordinates φ y).mp hy
    obtain ⟨_,hcut,hown,hother⟩ := hall _ hz
    refine ⟨hcut.trans ?_,hown,hother⟩
    change 0≤ -y.1.1 ↔ y.1.1≤0
    constructor <;> intro h <;> linarith

theorem unchanged_top_chart (p : U)
    (hx : top (U:Set P) p∈frontier (actualA Q))
    (hfree : top (U:Set P) p∉finiteWholeObstacle Q.family) :
    BoundaryChartAt (actualA Q) (range (top (U:Set P))) (range (bottom (U:Set P)))
      (top (U:Set P) p) := by
  obtain ⟨φ,hxφ,hall⟩ := exists_top_unmodified_frontier_chart Q.family p hx hfree
  let ψ := changeSource boundarySignCoordinates φ
  refine ⟨ψ,?_,?_⟩
  · rw [changeSource_target]
    exact hxφ
  · intro y hy
    have hz := (changeSource_source boundarySignCoordinates φ y).mp hy
    obtain ⟨_,hcut,hown,hother⟩ := hall _ hz
    refine ⟨hcut.trans ?_,hown,hother⟩
    change 0≤ -y.1.1 ↔ y.1.1≤0
    constructor <;> intro h <;> linarith

end Poincare4D.ActualFullPhysicalFrontierAtlas
