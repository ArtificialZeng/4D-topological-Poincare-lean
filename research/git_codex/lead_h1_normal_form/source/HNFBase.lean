import HNFAlgebra
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def HNFbaseMap {k : ℕ} (δ : ℝ) (w : MS k) : MS k := (HNFbase w, δ • w.2)
def HNFbaseInverse {k : ℕ} (δ : ℝ) (v : MS k) : MS k :=
  (Real.sqrt (1 + ‖δ⁻¹ • v.2‖ ^ 2) • v.1, δ⁻¹ • v.2)

theorem HNFbaseMap_left {k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (w : MS k) :
    HNFbaseInverse δ (HNFbaseMap δ w) = w := by
  have hs : Real.sqrt (1 + ‖w.2‖ ^ 2) ≠ 0 := by positivity
  ext <;> simp [HNFbaseInverse, HNFbaseMap, HNFbase, smul_smul, hδ, hs]

theorem HNFbaseMap_right {k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (v : MS k) :
    HNFbaseMap δ (HNFbaseInverse δ v) = v := by
  have hs : Real.sqrt (1 + ‖δ⁻¹ • v.2‖ ^ 2) ≠ 0 := by positivity
  ext <;> simp [HNFbaseInverse, HNFbaseMap, HNFbase, smul_smul, hδ, hs]

theorem HNFbase_smooth {k : ℕ} : ContDiff ℝ ∞ (HNFbase (k := k)) := by
  have hsq : ContDiff ℝ ∞ (fun w : MS k => 1 + ‖w.2‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hs := hsq.sqrt (fun w => by positivity)
  have hi := hs.inv (fun w => by positivity)
  exact ContDiff.smul (f := fun w : MS k => (Real.sqrt (1 + ‖w.2‖^2))⁻¹)
    (g := fun w : MS k => w.1) hi contDiff_fst

theorem HNFbaseMap_smooth {k : ℕ} (δ : ℝ) : ContDiff ℝ ∞ (HNFbaseMap (k := k) δ) := by
  have hz : ContDiff ℝ ∞ (fun w : MS k => δ • w.2) :=
    ContDiff.smul (f := fun _ : MS k => δ) (g := fun w : MS k => w.2)
      contDiff_const contDiff_snd
  exact HNFbase_smooth.prodMk hz

theorem HNFbaseInverse_smooth {k : ℕ} (δ : ℝ) : ContDiff ℝ ∞ (HNFbaseInverse (k := k) δ) := by
  have hz : ContDiff ℝ ∞ (fun w : MS k => δ⁻¹ • w.2) :=
    ContDiff.smul (f := fun _ : MS k => δ⁻¹) (g := fun w : MS k => w.2)
      contDiff_const contDiff_snd
  have hsq : ContDiff ℝ ∞ (fun w : MS k => 1 + ‖δ⁻¹ • w.2‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp hz)
  have hs := hsq.sqrt (fun w => by positivity)
  exact (ContDiff.smul (f := fun w : MS k => Real.sqrt (1 + ‖δ⁻¹ • w.2‖^2))
    (g := fun w : MS k => w.1) hs contDiff_fst).prodMk hz
end Poincare4D.H1.Handle
