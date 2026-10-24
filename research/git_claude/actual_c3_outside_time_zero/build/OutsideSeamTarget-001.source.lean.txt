import TruncatedC3Incidence
import IncomingAtlas
import SeamChart

/-! # CL-RESUME-C3-OUTSIDE-TIME-ZERO: frozen targets

Both ORIGINAL pieces of C3 are read in the SAME OLD depth `1↔2` outside seam chart
`outsideSeamIndex T w = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨w, rfl⟩))))`, in `FIndex T (parent w)`. This is NOT
the incoming depth `0↔1` chart.

The box is `x = (d, τ)` with `-1/64 < d < 1/64` and `1/2 < τ < 1`, and `Q x = (Complex.mk τ d, 0)`. Let `R` be the
child's `outerRadius`.

**First target (`outsideSeamReadoutTarget`).**
- Child side `d ≥ 0`: the chart value at `Q x` is the ORIGINAL child core, `truncC3Map (Sum.inl ⟨(R - d) • eArg τ, _⟩)`.
- Parent side `d ≤ 0`: it is the ORIGINAL `thirdCoreTrack` at time `-d/normalRadius` and circle point
  `(circleCoordinate m).symm τ`, as `truncC3Map (Sum.inr …)`. At `d = 0` this is the actual time-zero track.
- The source and time witnesses are existential and must be PROVED. There is no kink-sign restriction.

**Second target (`outsideSeamImmersionTarget`).** A map `g : ℝ² → ieSet` that is the ORIGINAL chart `lChartDiffeo`
composed with `Q` on the box. It is `ContMDiffAt ∞` and `MDifferentiableAt`, with injective `mfderiv`, at EVERY box
point, and it RETAINS both original-piece equalities.

NOT claimed: a smooth original expanded-disk radial map across zero (the source speeds `R` and `normalRadius` differ;
that is root's); local arcs and junctions; crossing; a whole-disk immersion; Whitney/DET/Poincaré. The original
positive-time track is NOT replaced by the auxiliary smooth collar. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OutsideTimeZero
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (normalRadius)
open ManifoldRelativeImmersion (JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (eArg)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The OLD depth-1↔2 outside seam chart of the child `w`, as an `ieFamily` member of its parent. -/
def outsideSeamIndex (T : LevelTree) (w : Vertex T 2) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨w, rfl⟩))))

/-- The box. -/
def outsideBox : Set (ℝ × ℝ) := {x | -1/64 < x.1 ∧ x.1 < 1/64 ∧ 1/2 < x.2 ∧ x.2 < 1}

/-- The plane parametrization `Q (d, τ) = (τ + i d, 0)`. -/
def seamQ (x : ℝ × ℝ) : ℂ × ℂ := (Complex.mk x.2 x.1, 0)

/-- **Frozen first target: the exact original two-sided readout.** -/
def outsideSeamReadoutTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (x : ℝ × ℝ), x ∈ outsideBox →
    ∃ hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w),
      (0 ≤ x.1 → ∃ hz : (FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2 ∈
          closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),
        fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩ =
          truncC3Map T w (Sum.inl ⟨(FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2, hz⟩)) ∧
      (x.1 ≤ 0 → ∃ (h0 : -x.1 / normalRadius ∈ I) (h1 : ((⟨-x.1 / normalRadius, h0⟩ : I) : ℝ) ≤ t₁),
        fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩ =
          truncC3Map T w (Sum.inr ⟨(⟨-x.1 / normalRadius, h0⟩,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
              ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle)), h1⟩))

/-- **Frozen second target: the native smooth immersion of the plane parameter, retaining both original pieces.** -/
def outsideSeamImmersionTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ g : ℝ × ℝ → ieSet T (T.children 1 w).1,
      (∀ x ∈ outsideBox, g x =
        (ThreeStageSmoothAtlas.lChartDiffeo (ieFamily T (T.children 1 w).1) (outsideSeamIndex T w)).toPartialEquiv
          (seamQ x)) ∧
      (∀ x ∈ outsideBox, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) JFour ∞ g x ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) JFour g x ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) JFour g x)) ∧
      (∀ x ∈ outsideBox, 0 ≤ x.1 → ∃ hz : (FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2 ∈
          closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),
        g x = truncC3Map T w (Sum.inl ⟨(FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2, hz⟩)) ∧
      (∀ x ∈ outsideBox, x.1 ≤ 0 → ∃ (h0 : -x.1 / normalRadius ∈ I) (h1 : ((⟨-x.1 / normalRadius, h0⟩ : I) : ℝ) ≤ t₁),
        g x = truncC3Map T w (Sum.inr ⟨(⟨-x.1 / normalRadius, h0⟩,
          (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle)), h1⟩))

theorem outsideSeamReadoutExactRaw (h : outsideSeamReadoutTarget) : outsideSeamReadoutTarget := h

theorem outsideSeamImmersionExactRaw (h : outsideSeamImmersionTarget) : outsideSeamImmersionTarget := h

end Poincare4D.ActualC3OutsideTimeZero
#print axioms Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget
#print axioms Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget
