import SmoothStageTargets
import JunctionDisk

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open PlacementContractR3 (Stage blockIn SmoothStage)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex childCoord)
open ThreeStageSmoothAtlas (parentCoord collarReal jSide jTau jDisk jPolar cReg cdisk)

abbrev FourSpace := Ambient

/-- Open model box of a crossing chart around phase `τ` for attaching radius `δ` and depth `ε`. -/
def crossingDomain (δ ε τ : ℝ) : Set FourSpace :=
  {q : FourSpace | |q.1.im| < ε ∧ ‖q.2‖ < δ ∧ |q.1.re - τ| < 1 / 4}

/-- Certificate beside `SmoothStage T m`: at every seam `s : SeamIndex T m` (both kink signs,
every depth and port index), `S` carries crossing `PartialDiffeomorph` charts covering every
attaching-circle point whose two-sided read is the explicit seam formula (child disk/outside,
parent outside arc, parent local collar `collarReal`, and parent junction cone `jPolar`). -/
def SeamRead {T : LevelTree} {m : ℕ} (S : SmoothStage T m) : Prop :=
  letI := S.charts
  ∀ s : SeamIndex T m,
    ∃ (ε η₀ : ℝ) (Γ : FourSpace → Stage T m),
      0 < ε ∧ ε < s.delta ∧ 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → Γ (q.1 + 1, q.2) = Γ q) ∧
      (∀ τ : ℝ, ∃ φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage T m) ∞,
        φ.source = crossingDomain s.delta ε τ ∧ ∀ q ∈ φ.source, φ q = Γ q) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im = 0 →
        ∃ a : FiniteKinkPorts.OuterTorus s.count,
          a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.1.re : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ Γ q = s.childMark a) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → 0 < q.1.im →
        ∃ o : FiniteKinkPorts.Outside s.count,
          ((o.1 : ℂ), (o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
          Γ q = blockIn T m (s.d + 1) s.hd s.w
            (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → 1 / 2 ≤ q.1.re → q.1.re ≤ 1 →
        ∃ o : FiniteKinkPorts.Outside (T.kinkCount s.d s.parent),
          ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord (T.sign s.d s.parent) s.port q ∧
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.outsideInclusion (T.sign s.d s.parent) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → η₀ ≤ q.1.re → q.1.re ≤ 1 / 2 - η₀ →
        ∃ h : collarReal (T.sign s.d s.parent s.port) ((q.1.re, q.2), -q.1.im) ∈
            KinkyPlumbing.closedCrossSet normalRadius portRadius,
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.localInclusion (T.sign s.d s.parent) s.port
              ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign s.d s.parent s.port)
                (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩))) ∧
      (∀ (j : Bool) (q : FourSpace), |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 →
        0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < η₀ →
        ∃ h : jDisk (T.sign s.d s.parent s.port) (FiniteKinkPorts.center (s.port, j))
            (jPolar (T.sign s.d s.parent s.port) j q) ∈
            cReg ((s.port, j) : FiniteKinkPorts.Label (T.kinkCount s.d s.parent)),
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (cdisk (T.sign s.d s.parent) (s.port, j) ⟨_, h⟩))

end Poincare4D.A9Y
