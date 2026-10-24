import DiskFoldbackTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalDiskFoldback
open Set Metric Function

def foldbackScalar (R : ℝ) (z : ℂ) : ℝ :=
  min R (max 0 (2*R-‖z‖)) / max R ‖z‖
def foldbackMap (R : ℝ) (z : ℂ) : ℂ := foldbackScalar R z • z

lemma foldbackScalar_nonneg {R : ℝ} (hR : 0<R) (z : ℂ) :
    0 ≤ foldbackScalar R z :=
  div_nonneg (le_min hR.le (le_max_left _ _)) ((le_max_left _ _).trans' hR.le)

lemma norm_foldbackMap_le {R : ℝ} (hR : 0<R) (z : ℂ) : ‖foldbackMap R z‖ ≤ R := by
  have hd : 0 < max R ‖z‖ := hR.trans_le (le_max_left _ _)
  have ha : 0 ≤ min R (max 0 (2*R-‖z‖)) := le_min hR.le (le_max_left _ _)
  rw [foldbackMap,norm_smul,Real.norm_eq_abs,abs_of_nonneg (foldbackScalar_nonneg hR z)]
  unfold foldbackScalar
  calc
    _ ≤ (min R (max 0 (2*R-‖z‖)) / max R ‖z‖) * max R ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg ha hd.le)
    _ = min R (max 0 (2*R-‖z‖)) := div_mul_cancel₀ _ hd.ne'
    _ ≤ R := min_le_left _ _

lemma continuous_foldbackMap {R : ℝ} (hR : 0<R) : Continuous (foldbackMap R) := by
  have hc : Continuous (foldbackScalar R) :=
    (continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))).div
      (continuous_const.max continuous_norm) (fun z => ne_of_gt (hR.trans_le (le_max_left _ _)))
  exact hc.smul continuous_id

lemma foldbackMap_eq_self {R : ℝ} (hR : 0<R) {z : ℂ} (hz : ‖z‖≤R) : foldbackMap R z=z := by
  have ha : R ≤ max 0 (2*R-‖z‖) := (by linarith : R ≤ 2*R-‖z‖).trans (le_max_right _ _)
  simp [foldbackMap,foldbackScalar,max_eq_left hz,min_eq_left ha,div_self hR.ne']

lemma foldbackMap_eq_zero {R : ℝ} (hR : 0<R) {z : ℂ} (hz : 2*R≤‖z‖) : foldbackMap R z=0 := by
  have hh : 2*R-‖z‖≤0 := by linarith
  simp [foldbackMap,foldbackScalar,max_eq_left hh,min_eq_right hR.le]

def diskFoldback (R : ℝ) (hR : 0<R) : ℂ → closedBall (0:ℂ) R :=
  fun z => ⟨foldbackMap R z, mem_closedBall_zero_iff.mpr (norm_foldbackMap_le hR z)⟩

lemma continuous_diskFoldback (R : ℝ) (hR : 0<R) : Continuous (diskFoldback R hR) :=
  (continuous_foldbackMap hR).subtype_mk _

lemma diskFoldback_self (R : ℝ) (hR : 0<R) (z : closedBall (0:ℂ) R) :
    diskFoldback R hR z=z :=
  Subtype.ext (foldbackMap_eq_self hR (mem_closedBall_zero_iff.mp z.2))

lemma diskFoldback_zero_of_norm (R : ℝ) (hR : 0<R) {z : ℂ} (hz : 2*R≤‖z‖) :
    diskFoldback R hR z=⟨0,by simpa using hR.le⟩ :=
  Subtype.ext (foldbackMap_eq_zero hR hz)

theorem compactDiskExtensionTarget_holds : compactDiskExtensionTarget := by
  intro X _ R hR f hf
  let F : ℂ → X := f ∘ diskFoldback R hR
  have he : ∀ z : closedBall (0:ℂ) R, F z=f z := fun z => congrArg f (diskFoldback_self R hR z)
  refine ⟨F,hf.comp (continuous_diskFoldback R hR),he,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨diskFoldback R hR z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,he z⟩
  · intro z hz
    exact congrArg f (diskFoldback_zero_of_norm R hR hz)
end Poincare4D.ActualOriginalDiskFoldback
#print axioms Poincare4D.ActualOriginalDiskFoldback.compactDiskExtensionTarget_holds
