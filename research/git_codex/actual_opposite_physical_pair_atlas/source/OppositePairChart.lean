import LocalCutFrontier
import FixedCornerChartConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.ActualOppositePhysicalPairAtlas
open ActualCornerModelFixedCoordinates

variable {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- The literal opposite closed side of a local normal halfspace is the
opposite normal inequality, derived from actual interior membership. -/
theorem mem_closure_compl_iff (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source,φ y∈A ↔ y.1≤0)
    {y : ℝ×Y} (hy : y∈φ.source) :
    φ y∈closure Aᶜ ↔ 0≤y.1 := by
  rw [closure_compl]
  change (φ y∉interior A) ↔ 0≤y.1
  rw [LocalCutFrontierSlices.mem_interior_iff φ A hcut hy]
  exact not_lt

/-- Negate only the first real normal. All transverse coordinates remain
literal; no Euclidean/sup-norm conversion or physical-clock change occurs. -/
def negFirst (Y : Type*) [TopologicalSpace Y] : (ℝ×Y) ≃ₜ (ℝ×Y) where
  toFun y := (-y.1,y.2)
  invFun y := (-y.1,y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

def oppositeChart (φ : OpenPartialHomeomorph (ℝ×Y) W) :
    OpenPartialHomeomorph (ℝ×Y) W :=
  changeSource (negFirst Y) φ

@[simp] theorem oppositeChart_target (φ : OpenPartialHomeomorph (ℝ×Y) W) :
    (oppositeChart φ).target=φ.target := changeSource_target _ _

/-- An actual local pair chart for A supplies an actual pair chart of its
opposite closed side on precisely the same target. -/
theorem oppositeChart_cut (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W)
    (hcut : ∀ y∈φ.source,φ y∈A ↔ y.1≤0)
    (y : ℝ×Y) (hy : y∈(oppositeChart φ).source) :
    oppositeChart φ y∈closure Aᶜ ↔ y.1≤0 := by
  have hy' := (changeSource_source (negFirst Y) φ y).mp hy
  change φ ((negFirst Y).symm y)∈closure Aᶜ ↔ y.1≤0
  rw [mem_closure_compl_iff φ A hcut hy']
  change 0≤ -y.1 ↔ y.1≤0
  exact neg_nonneg

/-- The normal reversal in a parenthesized physical-boundary model fixes
the entire transverse coordinate and the independent final factor. -/
def negBoundaryFirst (Y Z : Type*) [TopologicalSpace Y] [TopologicalSpace Z] :
    ((ℝ×Y)×Z) ≃ₜ ((ℝ×Y)×Z) where
  toFun y := ((-y.1.1,y.1.2),y.2)
  invFun y := ((-y.1.1,y.1.2),y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def oppositeBoundaryChart (φ : OpenPartialHomeomorph ((ℝ×Y)×Z) W) :
    OpenPartialHomeomorph ((ℝ×Y)×Z) W :=
  changeSource (negBoundaryFirst Y Z) φ

@[simp] theorem oppositeBoundaryChart_target
    (φ : OpenPartialHomeomorph ((ℝ×Y)×Z) W) :
    (oppositeBoundaryChart φ).target=φ.target := changeSource_target _ _

/-- Regrouping is used only to apply the real-normal interior lemma. The
resulting physical chart keeps its original parenthesization and clocks. -/
theorem oppositeBoundaryChart_cut
    (φ : OpenPartialHomeomorph ((ℝ×Y)×Z) W) (A : Set W)
    (hcut : ∀ y∈φ.source,φ y∈A ↔ y.1.1≤0)
    (y : (ℝ×Y)×Z) (hy : y∈(oppositeBoundaryChart φ).source) :
    oppositeBoundaryChart φ y∈closure Aᶜ ↔ y.1.1≤0 := by
  let assoc := Homeomorph.prodAssoc ℝ Y Z
  let χ := changeSource assoc φ
  have hχ : ∀ z∈χ.source,χ z∈A ↔ z.1≤0 := by
    intro z hz
    exact hcut _ ((changeSource_source assoc φ z).mp hz)
  let z : ℝ×(Y×Z) := (-y.1.1,(y.1.2,y.2))
  have hy' := (changeSource_source (negBoundaryFirst Y Z) φ y).mp hy
  have hz : z∈χ.source := (changeSource_source assoc φ z).mpr hy'
  have hc := mem_closure_compl_iff χ A hχ hz
  change φ ((negBoundaryFirst Y Z).symm y)∈closure Aᶜ ↔ y.1.1≤0
  exact hc.trans neg_nonneg

end Poincare4D.ActualOppositePhysicalPairAtlas
