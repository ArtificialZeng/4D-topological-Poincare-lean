import TriadContractR4Target
import CornerModel

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace Poincare4D.TriadContractR4
open CompactTriadInterface TriadContractR3
open TriadContractR3.OnePair.CornerObstruction

def coordinate (i : Fin 5) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

def cornerDerivative (x : E) : E →L[ℝ] E := ContinuousLinearMap.pi
  (![x 1 • coordinate 0 + x 0 • coordinate 1,
    coordinate 0 - coordinate 1,
    coordinate 2, coordinate 3, coordinate 4] : Fin 5 → E →L[ℝ] ℝ)

theorem cornerMap_hasFDerivAt (x : E) : HasFDerivAt cornerMap (cornerDerivative x) x := by
  unfold cornerMap cornerDerivative coordinate
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · have h0 : HasFDerivAt (fun v : E => v 0) (coordinate 0) x :=
      hasFDerivAt_apply 0 x
    have h1 : HasFDerivAt (fun v : E => v 1) (coordinate 1) x :=
      hasFDerivAt_apply 1 x
    convert h0.mul h1 using 1 <;> first | rfl | (ext v; simp [coordinate]; ring)
  · exact (hasFDerivAt_apply 0 x).sub (hasFDerivAt_apply 1 x)
  · exact hasFDerivAt_apply 2 x
  · exact hasFDerivAt_apply 3 x
  · exact hasFDerivAt_apply 4 x

theorem cornerMap_smooth : ContDiff ℝ ∞ cornerMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [cornerMap] <;> fun_prop

/-- The two nonnegative normal coordinates, with their common corner removed. -/
def LocalOffCornerTangent (G : E → E) : Prop :=
  ∀ x : E, 0 ≤ x 0 → 0 ≤ x 1 → ¬ (x 0 = 0 ∧ x 1 = 0) →
    Injective (fderiv ℝ G x)

theorem cornerMap_off_corner_tangent : LocalOffCornerTangent cornerMap := by
  intro x h0 h1 hcorner
  rw [(cornerMap_hasFDerivAt x).fderiv]
  have hsum : x 0 + x 1 ≠ 0 := by
    intro h
    apply hcorner
    constructor <;> linarith
  intro v w hvw
  have hp : x 1 * v 0 + x 0 * v 1 = x 1 * w 0 + x 0 * w 1 := by simpa [cornerDerivative, coordinate] using congrFun hvw 0
  have hd : v 0 - v 1 = w 0 - w 1 := by simpa [cornerDerivative, coordinate] using congrFun hvw 1
  have hz : v 0 = w 0 := by
    apply mul_left_cancel₀ hsum
    nlinarith
  have ho : v 1 = w 1 := by linarith
  ext i
  fin_cases i
  · exact hz
  · exact ho
  · simpa [cornerDerivative, coordinate] using congrFun hvw 2
  · simpa [cornerDerivative, coordinate] using congrFun hvw 3
  · simpa [cornerDerivative, coordinate] using congrFun hvw 4

/-- Off-corner injectivity admits the seam model's singular corner. -/
theorem off_corner_does_not_force_corner_tangent :
    ∃ G : E → E, ContDiff ℝ ∞ G ∧ LocalOffCornerTangent G ∧
      ¬ Injective (fderiv ℝ G 0) :=
  ⟨cornerMap, cornerMap_smooth, cornerMap_off_corner_tangent, cornerMap_not_immersed⟩

theorem corner_excluded (k : ℕ) (q : Handle k)
    (hf : q ∈ Foot k) (hg : q ∈ FreeFace k) : ¬ (q ∉ Corner k) := by
  exact fun h => h ⟨hf,hg⟩

variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

/-- The R4 projection has an explicit off-corner premise. -/
theorem r4_three_tangent_off_corner (T : OneTriad4 A B X L U)
    (j : Fin T.filtration.three) :
    letI := (T.threeSmooth j).charts
    ∀ q : Handle 3, q ∉ Corner 3 → Injective
      (mfderiv triadModel Model (fun r : Handle 3 => T.filtration.threeLayer.cells (j,r)) q) :=
  T.three_cells_tangent j

/-- The full free-face boundary equation remains valid in R4. -/
theorem full_free_face_boundary4 (T : OneTriad4 A B X L U)
    (j : Fin T.filtration.three) (q : Handle 3) (hq : q ∈ FreeFace 3) :
    T.filtration.threeLayer.cells (j,q) ∈ Model.boundary X := by
  rw [T.boundary_eq]
  apply Or.inr
  rw [T.filtration.threeLayer.upper_eq]
  exact Or.inr ⟨(j,q),hq,rfl⟩

end Poincare4D.TriadContractR4
