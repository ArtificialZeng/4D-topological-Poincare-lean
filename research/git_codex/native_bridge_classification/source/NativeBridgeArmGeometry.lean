import NativeTerminalClassification
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {q : CappedCylinder (U:Set P)} (d : MorseNormalChart fiveModel g q)

def armPt (hk : d.k = 1) (ε : ℝ) (i : Fin 2) : Fin 5 → ℝ :=
  recombine d.hk (((if i = 0 then 1 else -1) * Real.sqrt (2 * ε)) •
    EuclideanSpace.single (⟨0, by omega⟩ : Fin d.k) 1) 0

theorem armPt_mem_leftModelSphere (hk : d.k = 1) {ε : ℝ} (hε : 0 ≤ ε) (i : Fin 2) :
    armPt d hk ε i ∈ d.leftModelSphere ε := by
  refine ⟨ModelField.posPart_recombine d.hk _ _, ?_⟩
  rw [armPt, ModelField.negPart_recombine, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith)]
  split_ifs <;> ring

theorem eq_armPt_of_mem_leftModelSphere (hk : d.k = 1) {ε : ℝ} (hε : 0 < ε) {y : Fin 5 → ℝ}
    (hy : y ∈ d.leftModelSphere ε) : y = armPt d hk ε 0 ∨ y = armPt d hk ε 1 := by
  obtain ⟨hv, hu⟩ := hy
  set i₀ : Fin d.k := ⟨0, by omega⟩ with hi₀
  have hi : ∀ i : Fin d.k, i = i₀ := fun i => Fin.ext (by have := i.isLt; omega)
  have hdec := recombine_decompose d.hk y
  have hneg : negPart d.hk y = (negPart d.hk y i₀) • EuclideanSpace.single i₀ 1 := by
    ext j
    rw [hi j]
    simp
  rw [hneg, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
    ← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * ε), sq_eq_sq_iff_eq_or_eq_neg] at hu
  rcases hu with h | h
  · left
    rw [← hdec, hv, hneg, h, armPt]
    simp [hi₀]
  · right
    rw [← hdec, hv, hneg, h, armPt]
    simp [hi₀]

theorem isPreconnected_leftModelSphere (hk : 2 ≤ d.k) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (d.leftModelSphere ε) := by
  have himage : d.leftModelSphere ε = d.sphereParam ε '' {w | w ≠ 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hne, heq⟩ := d.sphereParam_of_mem hε hy
      exact ⟨_, hne, heq⟩
    · rintro ⟨w, hw, rfl⟩
      exact d.sphereParam_mem_leftModelSphere hε.le hw
  rw [himage]
  have hrank : 1 < Module.rank ℝ (Fin d.k → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (by omega : 1 < d.k)
  have hconn : IsPreconnected {w : Fin d.k → ℝ | w ≠ 0} := by
    rw [← Set.compl_singleton_eq]
    exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
  exact hconn.image _ fun w hw => (d.contDiffAt_sphereParam ε hw).continuousAt.continuousWithinAt

theorem leftModelSphere_nonempty (hk : 1 ≤ d.k) {ε : ℝ} (hε : 0 ≤ ε) :
    (d.leftModelSphere ε).Nonempty := by
  have hne : (fun _ : Fin d.k => (1 : ℝ)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, hk⟩
    simp at this
  exact ⟨_, d.sphereParam_mem_leftModelSphere hε hne⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeBridgeArmGeometry
