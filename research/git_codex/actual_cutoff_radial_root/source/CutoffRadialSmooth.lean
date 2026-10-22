import CutoffRadialDifferential

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

/-- Parametric IFT applied to the actual full-cutoff scalar equation. The
produced local function agrees with the already selected unique root on the
closed domain and solves the literal model equation for every unit direction. -/
theorem actualCutoffRadialSmoothTarget_holds :
    actualCutoffRadialSmoothTarget (D:=D) (η:=η) := by
  intro q b hb hq p hp
  let w := jointRoot q b hb hq p
  have hspec := radialRoot_spec q hb hq (sq_nonneg ‖p.2‖) hp.2 hp.1
  have hz : jointScalar q (p,w)=0 := hspec.2
  have hw : 0<w := by
    have hC := (cap_bounds q hb hq hp.2).1
    have hlow := hspec.1.1
    change cap q (‖p.2‖^2)≤w at hlow
    linarith
  have hf : ContDiffAt ℝ ∞ (jointScalar q) (p,w) := (jointScalar_contDiff q).contDiffAt
  have hn : (∞ : ℕ∞ω)≠0 := by simp
  have hi := jointScalar_partial_invertible q hb hq p hp w
  let φ := hf.implicitFunction hn hi
  have hself : φ p=w := hf.implicitFunction_apply_self hn hi
  have hsm : ContDiffAt ℝ ∞ φ p := hf.contDiffAt_implicitFunction hn hi
  have heq : ∀ᶠ z in 𝓝 p, jointScalar q (z,φ z)=0 := by
    simpa only [hz] using hf.eventually_apply_implicitFunction hn hi
  have hpos : ∀ᶠ z in 𝓝 p, 0<φ z := by
    apply hsm.continuousAt.eventually
    exact Ioi_mem_nhds (by rw [hself]; exact hw)
  refine ⟨φ,hsm,hself,?_⟩
  filter_upwards [heq,hpos] with z hz' hpos'
  refine ⟨hpos',?_,?_⟩
  · intro hzdom
    exact radialRoot_unique q hb hq (sq_nonneg ‖z.2‖) hzdom.2 hzdom.1 hz'
  · intro y hy
    rw [actual_model_eq_scalar q z.1 z.2 y hy hpos'.le]
    exact hz'

/-- Genuine C-infinity regularity of the selected root on its entire closed
parameter domain, including time endpoints and the closed normal disk rim. -/
theorem jointRoot_contDiffOn (q : RoundingData D η) (b : ℝ) (hb : 0<b) (hq : Ratios q b) :
    ContDiffOn ℝ ∞ (jointRoot q b hb hq) (parameterSet b) := by
  intro p hp
  obtain ⟨φ,hsm,hself,heq⟩ := actualCutoffRadialSmoothTarget_holds q b hb hq p hp
  apply hsm.contDiffWithinAt.congr_of_eventuallyEq (hx:=hself.symm)
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzs
  exact (hz.2.1 hzs).symm

end Poincare4D.ActualCutoffRadialRoot
