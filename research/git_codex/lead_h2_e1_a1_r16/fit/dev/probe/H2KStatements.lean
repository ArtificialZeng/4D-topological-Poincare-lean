import H2KSmoothSqueeze
import H2KFootprints
import B2CStatementsR3b

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The two smooth scalar reads shared by the pushed raw ridges at a
specified cut and physical end. The cut read is evaluated with the new
smooth inverse. -/
def inverseLevel (O : AnchoredOutput seed) (i : ℕ) : ℝ → ℝ :=
  (squeezeIso (squeezeScale_pos O i)).symm

theorem inverseLevel_smooth (O : AnchoredOutput seed) (i : ℕ) :
    ContDiff ℝ ∞ (inverseLevel O i) := squeezeInverse_smooth (squeezeScale_pos O i)

def endDepth (O : AnchoredOutput seed) (i : ℕ) : H1.Handle.Side → W U → ℝ
  | .bottom => fun x => level U x - squeezeScale O i/2
  | .top => fun x => 1-squeezeScale O i/2-level U x

/-- A common optional correction of the raw push. The free band is
preserved and the support is inside the fixed physical collar. -/
structure RawMotion (O : AnchoredOutput seed) (i : ℕ) where
  move : C(unitInterval × W U,W U)
  starts : ∀ x, move (0,x) = x
  injective : ∀ t, Injective (fun x => move (t,x))
  fixed : ∀ t x, x ∉ (freeBand O i) ∩ range (boundaryCollar U).map → move (t,x) = x
  free : ∀ t, MapsTo (fun x => move (t,x)) (freeBand O i) (freeBand O i)

def RawMotion.identity (O : AnchoredOutput seed) (i : ℕ) : RawMotion O i where
  move := ⟨Prod.snd,continuous_snd⟩
  starts := fun _ => rfl
  injective := fun _ _ _ => id
  fixed := fun _ _ _ => rfl
  free := fun _ _ => id

def RawMotion.finish {O : AnchoredOutput seed} {i : ℕ} (M : RawMotion O i) : W U → W U :=
  fun x => M.move (1,x)

theorem RawMotion.fixes_slab {O : AnchoredOutput seed} {i : ℕ}
    (M : RawMotion O i) (t : unitInterval) (j : SlabRole) (x : W U)
    (hx : x ∈ (slabTriad O i j).carrier) : M.move (t,x) = x :=
  M.fixed t x (fun h => (disjoint_left.1 (freeBand_off_slab O i j)) h.1 hx)

/-- The fresh mark supply is carried by the two exact A2 triads.
The two inherited transports are not assumptions of this interface. -/
structure JointMarkSupply {O : AnchoredOutput seed} (L : Layout (canonicalWindows O)) where
  Y : ∀ i, MarkedCollarSupply (L.Yplus i)
  Q : ∀ i, MarkedCollarSupply (L.Qplus i)

variable {Z : RelTriad U} {D : B2S.BoundaryData Z}

/-- Exact transport to the reviewed R3b record on the same boundary data. -/
def reviewedAdmissible (A : B2S.AdmissibleInputR3 D) :
    B2S.StandaloneR3b.AdmissibleInputR3 D where
  toAdmissibleInput := A.toAdmissibleInput
  frontier_in := A.frontier_in
  δ := A.δ
  δ_pos := A.δ_pos
  δ_lt_half := A.δ_lt_half
  low := A.low
  high := A.high
  side := A.side
  partition := A.partition
  low_height := A.low_height
  high_height := A.high_height
  low_fiber := A.low_fiber
  high_fiber := A.high_fiber
  side_fiber := A.side_fiber
  side_unit := A.side_unit

end Poincare4D.H2K
