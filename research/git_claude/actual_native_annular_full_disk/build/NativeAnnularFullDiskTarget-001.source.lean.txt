import TerminalCompactChartTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularFullDiskNext
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualTerminalCompactChartCover (nativeBand)

/-- The literal ORIGINAL full closed normal disk of the terminal circle pushed along the positive original clock. -/
def fullBand {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (p : (loopCircle × I) × closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    FiniteKinkPlumbing.Space sign :=
  FiniteKinkRetraction.homotopyFun sign
    (unitInterval.symm (Icc.convexComb r s p.1.2), ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2))

/-- **UNPROVED specification (CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK).** The literal original full closed normal-disk
thickening is a closed embedding. Its zero section is the native band, its clock ends keep the entire disk, and
distinct ports are disjoint. NOT claimed: openness, local flatness, framing, changed `C_j`, 4.3. -/
def nativeAnnularFullDiskTarget : Prop :=
  -- (1) continuous closed embedding of the whole closed product thickening
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I), 0 < (r : ℝ) → r < s →
    Continuous (fullBand sign k r s) ∧ IsClosedEmbedding (fullBand sign k r s)) ∧
  -- (2) the zero-normal slice IS the literal native band at every circle/clock point
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I) (q : loopCircle × I)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)), (w : Plane) = 0 →
    fullBand sign k r s (q, w) = nativeBand sign k r s q) ∧
  -- (3) clock 0 and clock 1 for EVERY point of the entire closed normal disk (edge included)
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I) (z : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
    fullBand sign k r s ((z, 0), w) =
      FiniteKinkRetraction.homotopyFun sign (unitInterval.symm r, ExplicitFiniteGeneratorTubes.tube sign k (z, w)) ∧
    fullBand sign k r s ((z, 1), w) =
      FiniteKinkRetraction.homotopyFun sign (unitInterval.symm s, ExplicitFiniteGeneratorTubes.tube sign k (z, w))) ∧
  -- (4) distinct original ports: disjoint ENTIRE thickenings, any positive clock windows
  (∀ (n : ℕ) (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I), k ≠ k' →
    0 < (r : ℝ) → r < s → 0 < (r' : ℝ) → r' < s' →
    Disjoint (range (fullBand sign k r s)) (range (fullBand sign k' r' s')))

end Poincare4D.ActualNativeAnnularFullDiskNext

#print axioms Poincare4D.ActualNativeAnnularFullDiskNext.nativeAnnularFullDiskTarget
