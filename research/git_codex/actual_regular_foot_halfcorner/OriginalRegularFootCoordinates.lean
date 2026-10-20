import ActualControlledEndComponentPaths
import DifferentialGeometry.Topology.Manifold.RegularLevel.Coordinates
import CappedHalfHandles

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRegularFootHalfcorner
open ProperCobordism OriginalCountableMorseDecomposition
  ProperMorseSlabCrossing

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

abbrev FootCoordinates (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] :=
  PartialDiffeomorph 𝓘(ℝ,Euclidean4) (𝓘(ℝ,ℝ).prod (𝓡 3)) P
    (ℝ × EuclideanSpace ℝ (Fin 3)) ∞

/-- Genuine original regular product coordinates at the prescribed physical
bottom level point; no chart is a supplied input. -/
theorem exists_original_regular_foot_coordinates (R : OriginalRealization U)
    (n : ℕ) (p : P) (hp : R.bottom_function p=R.inputs.level n) :
    ∃χ:FootCoordinates P, p∈χ.source ∧ (χ p).1=R.inputs.level n ∧
      ∀y∈χ.source,(χ y).1=R.bottom_function y := by
  have hreg : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.bottom_function p≠0 := by
    exact R.inputs.bottom_regular n p
      ⟨by rw [hp],by rw [hp]; exact (R.inputs.lower n).le⟩
  obtain ⟨χ,hpχ,_hsub,hχ⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_product_coordinates_of_contMDiffOn
      (I:=𝓘(ℝ,Euclidean4)) (m:=3) (by simp [Euclidean4])
      isOpen_univ R.data.bottom_smooth.contMDiffOn (mem_univ p) hreg
  exact ⟨χ,hpχ,(hχ p hpχ).trans hp,hχ⟩

abbrev FootEuclidean3 := EuclideanSpace ℝ (Fin 3)

abbrev WideFootBox (a : ℝ) (z : FootEuclidean3) (δ : ℝ) :=
  Icc (a-2*δ) (a+2*δ) × Metric.closedBall z (2*δ)

def wideFootPoint {a δ : ℝ} {z : FootEuclidean3}
    (q : WideFootBox a z δ) : ℝ × FootEuclidean3 := (q.1.val,q.2.val)

def wideFootInverse (χ : FootCoordinates P) (a : ℝ) (z : FootEuclidean3)
    (δ : ℝ) (q : WideFootBox a z δ) : P := χ.symm (wideFootPoint q)

theorem continuous_wideFootInverse (χ : FootCoordinates P) (a : ℝ)
    (z : FootEuclidean3) (δ : ℝ)
    (hbox : ∀q:WideFootBox a z δ,wideFootPoint q∈χ.target) :
    Continuous (wideFootInverse χ a z δ) := by
  exact χ.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (by unfold wideFootPoint;fun_prop) hbox

theorem isClosedEmbedding_wideFootInverse (χ : FootCoordinates P) (a : ℝ)
    (z : FootEuclidean3) (δ : ℝ)
    (hbox : ∀q:WideFootBox a z δ,wideFootPoint q∈χ.target) :
    IsClosedEmbedding (wideFootInverse χ a z δ) := by
  apply (continuous_wideFootInverse χ a z δ hbox).isClosedEmbedding
  intro p q hpq
  have he := congrArg χ hpq
  change χ (χ.symm (wideFootPoint p))=χ (χ.symm (wideFootPoint q)) at he
  have he' : wideFootPoint p=wideFootPoint q :=
    (χ.right_inv (hbox p)).symm.trans (he.trans (χ.right_inv (hbox q)))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he'))
    (Subtype.ext (congrArg Prod.snd he'))

/-- A genuine positive compact coordinate box, selected from the true open
target of the original regular chart. -/
theorem exists_original_wide_foot_coordinates (R : OriginalRealization U)
    (n : ℕ) (p : P) (hp : R.bottom_function p=R.inputs.level n) :
    ∃χ:FootCoordinates P, p∈χ.source ∧ (χ p).1=R.inputs.level n ∧
      (∀y∈χ.source,(χ y).1=R.bottom_function y) ∧
      ∃δ:ℝ,0<δ ∧
        (∀q:WideFootBox (R.inputs.level n) (χ p).2 δ,wideFootPoint q∈χ.target) ∧
        IsClosedEmbedding (wideFootInverse χ (R.inputs.level n) (χ p).2 δ) := by
  obtain ⟨χ,hpχ,hχp,hχ⟩ := exists_original_regular_foot_coordinates R n p hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (χ.open_target.mem_nhds (χ.map_source hpχ))
  let δ : ℝ := r/4
  have hδ : 0<δ := by dsimp [δ];positivity
  have hbox (q:WideFootBox (R.inputs.level n) (χ p).2 δ) :
      wideFootPoint q∈χ.target := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq]
    apply max_lt
    · change dist q.1.val (χ p).1<r
      rw [hχp,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [q.1.property.1],by linarith [q.1.property.2]⟩).trans_lt
        (by dsimp [δ];linarith : 2*δ<r)
    · have hq : dist q.2.val (χ p).2≤2*δ := q.2.property
      exact hq.trans_lt (by dsimp [δ];linarith)
  exact ⟨χ,hpχ,hχp,hχ,δ,hδ,hbox,
    isClosedEmbedding_wideFootInverse χ _ _ δ hbox⟩

end Poincare4D.ActualRegularFootHalfcorner
