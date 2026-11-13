import HNFStatements
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- The first coordinate before radial compression. -/
def HNFbase {k : ℕ} (w : MS k) : Disk k :=
  (Real.sqrt (1 + ‖w.2‖ ^ 2))⁻¹ • w.1

theorem HNFbase_norm_sq {k : ℕ} (w : MS k) :
    ‖HNFbase w‖ ^ 2 = ‖w.1‖ ^ 2 / (1 + ‖w.2‖ ^ 2) := by
  have hp : 0 < 1 + ‖w.2‖ ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + ‖w.2‖ ^ 2) := Real.sqrt_pos.2 hp
  simp only [HNFbase, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    mul_pow, inv_pow, Real.sq_sqrt hp.le, div_eq_mul_inv]
  ring

theorem HNFbase_sign {k : ℕ} (w : MS k) :
    (1 ≤ ‖HNFbase w‖ ^ 2 ↔ 0 ≤ mu0 w) := by
  rw [HNFbase_norm_sq, le_div_iff₀ (by positivity : 0 < 1 + ‖w.2‖ ^ 2)]
  unfold mu0
  constructor <;> intro h <;> nlinarith

theorem HNFbase_core {k : ℕ} (x : Disk k) : HNFbase (x, 0) = x := by
  simp [HNFbase]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Exact time correction when both collar bounds have actually been established. -/
theorem HNFflow_level {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (w : W U) (hw : w ∈ C.G)
    (hband : |N.ρ w - N.c| < C.ε) (t : ℝ)
    (ht : N.c + t - N.ρ w ∈ Ioo (-C.ε) C.ε) :
    N.ρ (C.fflow (w, N.c + t - N.ρ w)) - N.c = t := by
  rw [C.fflow_level w hw hband _ ht]
  ring

/-- No injectivity, containment or group law is inferred from the collar-level identity. -/
theorem HNFflow_mem {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (w : W U) (hw : w ∈ C.G)
    (hband : |N.ρ w - N.c| < C.ε) (t : ℝ)
    (ht : N.c + t - N.ρ w ∈ Ioo (-C.ε) C.ε) :
    (C.fflow (w, N.c + t - N.ρ w) ∈ X ↔ 0 ≤ t) := by
  simp only [N.eq, Set.mem_setOf_eq]
  change (N.c ≤ N.ρ _ ↔ 0 ≤ t)
  have h := HNFflow_level C w hw hband t ht
  constructor <;> intro h' <;> linarith

end Poincare4D.H1.Handle
