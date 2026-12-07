import Poincare4DModern.Outer.BKKPR20_Step2_NeckUpperV2_5D
import Poincare4DModern.Outer.BKKPR20_Step2_A5_SingleSlideBlockIter5D

/-! Finite iteration of geometric elementary generators inside one fixed
middle-level block. All sphere realizations refer to the same actual updated
upper handle structure. The locality relation is transitive. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance instZeroClosedD2_BlockIteration5D : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

section Iteration

variable {W_hi M_mid M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

variable {orient : SmoothOrientation4D M_mid} {belt : ι → AnnularCInfFramedSphere M_mid ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

variable [DecidableEq κ]

/-- The checked concrete neck-slide construction supplies the exact abstract A5
single-slide input; all quantifiers, normal scaling and locality fields are
preserved. -/
theorem step2_singleAnnularHandleSlideUpperHalf_A5 :
    Step2SingleAnnularHandleSlideUpperHalf5D_A5 :=
  @exists_single_annular_handle_slide_upperHalf_v2_5d

set_option maxHeartbeats 4000000 in
/-- A single geometric slide, exported with the entire global belt family.
Only the finitely many belts meeting the block need to enter the local
neck-slide theorem. For every other belt all three relevant intersection
numbers vanish, because the old and new attaching cores lie in the block. -/
theorem exists_step2UpperBlock_slide
    (A : State) (S : Finset κ) (a b : κ) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (pos : Bool)
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1/2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      ∀ i j, B.alg i j = if j = a then A.alg i j +
        (if pos then (1 : ℤ) else -1) * A.alg i b else A.alg i j :=
  exists_step2UpperBlock_slide_A5 step2_singleAnnularHandleSlideUpperHalf_A5
    A S a b ha hb hab pos hU hPath hT hInactive F hF hs₀_lo hs₀_hi
/-- Single geometric generator with the order dictated by right matrix
multiplication for attaching columns. -/
theorem exists_step2UpperBlock_generator
    (A : State) (S : Finset κ) {n : ℕ} (e : Fin n ↪ κ)
    (hE : ∀ j, e j ∈ S) (g : ElemUnitStep n)
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1/2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      B.alg = step2BlockElemAction e g A.alg :=
  exists_step2UpperBlock_generator_A5 step2_singleAnnularHandleSlideUpperHalf_A5
    A S e hE g hU hPath hT hInactive F hF hs₀_lo hs₀_hi
/-- The local geometric action iterates along a finite list while preserving
all initial block-locality premises needed for disjoint-block pasting. -/
theorem exists_step2UpperBlock_foldl
    (A : State) (S : Finset κ) {n : ℕ} (e : Fin n ↪ κ)
    (hE : ∀ j, e j ∈ S) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1/2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      B.alg = L.foldl (fun M g => step2BlockElemAction e g M) A.alg :=
  exists_step2UpperBlock_foldl_A5 step2_singleAnnularHandleSlideUpperHalf_A5
    A S e hE L hU hPath hT hInactive F hF hs₀_lo hs₀_hi
/-- Actual finite block geometry for any list of integral elementary-unit
steps; all inactive spheres and their exact tube scaling are preserved. -/
theorem exists_step2UpperBlock_list
    (A : State) {n : ℕ} (e : Fin n ↪ κ) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ Finset.univ.map e, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ Finset.univ.map e → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1/2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal (Finset.univ.map e) U_blk s₀ A B ∧
      (Matrix.of fun i j => B.alg i (e j)) =
        (Matrix.of fun i j => A.alg i (e j)) * (L.map ElemUnitStep.toMatrix).prod :=
  exists_step2UpperBlock_list_A5 step2_singleAnnularHandleSlideUpperHalf_A5
    A e L hU hPath hT hInactive F hF hs₀_lo hs₀_hi
theorem exists_step2UpperBlock_list_mulVec
    (A : State) {n : ℕ} (e : Fin n ↪ κ) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ Finset.univ.map e, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ Finset.univ.map e → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1/2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal (Finset.univ.map e) U_blk s₀ A B ∧
      ∀ v : Fin n → ℤ, (Matrix.of fun i j => B.alg i (e j)).mulVec v =
        (Matrix.of fun i j => A.alg i (e j)).mulVec
          (L.foldr (fun g w => g.toMatrix.mulVec w) v) :=
  exists_step2UpperBlock_list_mulVec_A5 step2_singleAnnularHandleSlideUpperHalf_A5
    A e L hU hPath hT hInactive F hF hs₀_lo hs₀_hi
end Iteration

#print axioms step2_singleAnnularHandleSlideUpperHalf_A5
#print axioms exists_step2UpperBlock_slide
#print axioms exists_step2UpperBlock_list
#print axioms exists_step2UpperBlock_list_mulVec

end Poincare4DModern.Outer
