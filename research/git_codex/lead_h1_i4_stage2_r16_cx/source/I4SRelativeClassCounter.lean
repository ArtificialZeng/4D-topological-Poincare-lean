import I4SRelativeCounter
import I4SDiskClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology

abbrev TestCylinder := TestCircle × ℝ
def testSide : Set TestCylinder := {w | w.2 = 0}
def testFront : Set TestCylinder := {w | w.2 = dist w.1 archEPlus}
def testMinusBoundary : Set TestCylinder := testFront ∪ testSide

def testFrontInMinus : C(testFront,testMinusBoundary) :=
  ⟨fun w => ⟨w.val,Or.inl w.property⟩,continuous_subtype_val.subtype_mk _⟩

private def upperRead : C(TestCircle, TestCylinder) :=
  ⟨fun x => (x,dist x archEPlus), continuous_id.prodMk (continuous_id.dist continuous_const)⟩

private def upperMinus : C(TestCircle,testMinusBoundary) :=
  ⟨fun x => ⟨upperRead x,Or.inl rfl⟩,upperRead.continuous.subtype_mk _⟩

private def lowerMinus : C(TestCircle,testMinusBoundary) :=
  ⟨fun x => ⟨zeroSlice x,Or.inr rfl⟩,zeroSlice.continuous.subtype_mk _⟩

private theorem upper_homotopic_lower : upperRead.Homotopic (zeroSlice (A := TestCircle)) := by
  refine ⟨{
    toFun := fun z => (z.2,(1-z.1.val) * dist z.2 archEPlus)
    continuous_toFun := continuous_snd.prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.dist continuous_const))
    map_zero_left := fun z => by simp [upperRead]
    map_one_left := fun z => by simp [zeroSlice] }⟩

/-- In the model the corner is one point. This is stronger than injectivity
of its connected components into those of the frontier. -/
theorem model_frontier_side_is_singleton :
    testFront ∩ testSide = {((archEPlus : TestCircle),0)} := by
  ext w
  constructor
  · rintro ⟨hF,hS⟩
    change w.2 = dist w.1 archEPlus at hF
    change w.2 = 0 at hS
    apply mem_singleton_iff.mpr
    exact Prod.ext (dist_eq_zero.mp (hF.symm.trans hS)) hS
  · rintro hw
    rcases mem_singleton_iff.mp hw with rfl
    exact ⟨by simp [testFront],rfl⟩

private def sideReadFn (w : testMinusBoundary) : TestCircle :=
  if w.val.2 = 0 then w.val.1 else archEPlus

private theorem sideReadFn_side (w : testMinusBoundary) (h : w.val ∈ testSide) :
    sideReadFn w = w.val.1 := by
  unfold sideReadFn
  exact ite_eq_left h

private theorem sideReadFn_front (w : testMinusBoundary) (h : w.val ∈ testFront) :
    sideReadFn w = archEPlus := by
  by_cases h₀ : w.val.2 = 0
  · rw [sideReadFn_side w h₀]
    exact dist_eq_zero.mp ((show w.val.2 = dist w.val.1 archEPlus from h).symm.trans h₀)
  · unfold sideReadFn
    exact ite_eq_right h₀

/-- Read the side circle and collapse the frontier circle in the relative
boundary. At their unique common point the two formulas agree. -/
private def sideRead : C(testMinusBoundary,TestCircle) := by
  let S : Set testMinusBoundary := Subtype.val ⁻¹' testSide
  let F : Set testMinusBoundary := Subtype.val ⁻¹' testFront
  have hS : IsClosed S := (isClosed_eq continuous_snd continuous_const).preimage continuous_subtype_val
  have hF : IsClosed F := (isClosed_eq continuous_snd (continuous_fst.dist continuous_const)).preimage continuous_subtype_val
  have hCover : S ∪ F = univ := eq_univ_of_forall fun w => w.property.symm
  refine ⟨sideReadFn,continuousOn_univ.mp ?_⟩
  rw [← hCover]
  exact ContinuousOn.union_of_isClosed
    ((continuous_fst.comp continuous_subtype_val).continuousOn.congr sideReadFn_side)
    (continuousOn_const.congr sideReadFn_front) hS hF

private theorem sideRead_upper : sideRead.comp upperMinus = ContinuousMap.const _ archEPlus :=
  ContinuousMap.ext fun x => sideReadFn_front (upperMinus x) rfl

private theorem sideRead_lower : sideRead.comp lowerMinus = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => sideReadFn_side (lowerMinus x) rfl

private theorem sideRead_front : sideRead.comp testFrontInMinus = ContinuousMap.const _ archEPlus :=
  ContinuousMap.ext fun x => sideReadFn_front (testFrontInMinus x) x.property

/-- A nonzero relative class whose boundary cannot come from the entire
frontier circle. This is an obstruction to absolute frontier disks even
with the side relative π₁ property of the cylinder. -/
theorem model_relative_class_has_no_frontier_boundary :
    ∃ α : integralRelativeHomology 2 testMinusBoundary, α ≠ 0 ∧
      ∀ c : integralSingularHomology 1 testFront,
        integralRelativeConnecting 1 testMinusBoundary α ≠
          integralSingularHomologyMap 1 testFrontInMinus c := by
  let i : C(testMinusBoundary,TestCylinder) := singularSubspaceInclusion testMinusBoundary
  obtain ⟨c,hc⟩ := exists_nonzero_h1_circle
  let z := integralSingularHomologyMap 1 upperMinus c -
    integralSingularHomologyMap 1 lowerMinus c
  have hz : integralSingularHomologyMap 1 i z = 0 := by
    unfold z
    rw [map_sub]
    have hU := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 upperMinus i) c
    have hL := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 lowerMinus i) c
    simp only [LinearMap.comp_apply] at hU hL
    rw [← hU,← hL]
    change integralSingularHomologyMap 1 upperRead c -
      integralSingularHomologyMap 1 (zeroSlice (A := TestCircle)) c = 0
    rw [integralSingularHomologyMap_homotopic 1 upper_homotopic_lower,sub_self]
  obtain ⟨α,hα⟩ := (integralRelative_exact_subspace 1 testMinusBoundary z).mp hz
  let pr := integralSingularHomologyMap 1 sideRead
  have hpr : pr z = -c := by
    unfold z pr
    rw [map_sub]
    have hU := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 upperMinus sideRead) c
    have hL := LinearMap.congr_fun (integralSingularHomologyMap_comp 1 lowerMinus sideRead) c
    simp only [LinearMap.comp_apply] at hU hL
    rw [← hU,← hL,sideRead_upper,sideRead_lower,
      integralSingularHomologyMap_const 1 (by decide),integralSingularHomologyMap_id]
    simp
  refine ⟨α,?_ ,?_⟩
  · intro h0
    have hz0 : z = 0 := by simpa only [h0,map_zero] using hα.symm
    have hn : -c = 0 := by simpa only [hz0,map_zero] using hpr.symm
    exact hc (neg_eq_zero.mp hn)
  · intro v hv
    have he : pr (integralSingularHomologyMap 1 testFrontInMinus v) = 0 := by
      have hh := LinearMap.congr_fun
        (integralSingularHomologyMap_comp 1 testFrontInMinus sideRead) v
      simp only [LinearMap.comp_apply] at hh
      unfold pr
      rw [← hh, sideRead_front, integralSingularHomologyMap_const 1 (by decide)]
      rfl
    have hh := congrArg pr (hα.symm.trans hv)
    rw [hpr, he] at hh
    exact hc (neg_eq_zero.mp hh)

/-- The relative class cannot be represented by any filling with its whole
boundary in the frontier circle, including the closed two-disk case. -/
theorem model_relative_class_not_represented_from_frontier :
    ∃ α : integralRelativeHomology 2 testMinusBoundary, α ≠ 0 ∧
      ∀ (D : Type) [TopologicalSpace D] (A : Set D) (f : C(D,TestCylinder))
        (hf : MapsTo f A testFront) (c : integralRelativeHomology 2 A),
        integralRelativeHomologyMap 2 f
          (show MapsTo f A testMinusBoundary from fun _ hx => Or.inl (hf hx)) c ≠ α := by
  obtain ⟨α,hα,hNo⟩ := model_relative_class_has_no_frontier_boundary
  refine ⟨α,hα,?_⟩
  intro D _ A f hf c hEq
  let hf' : MapsTo f A testMinusBoundary := fun _ hx => Or.inl (hf hx)
  have hNat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf') c
  simp only [LinearMap.comp_apply] at hNat
  change integralSingularHomologyMap 1 (singularPairRestriction f hf')
    (integralRelativeConnecting 1 A c) =
      integralRelativeConnecting 1 testMinusBoundary
        (integralRelativeHomologyMap 2 f hf' c) at hNat
  have he : singularPairRestriction f hf' =
      testFrontInMinus.comp (singularPairRestriction f hf) := rfl
  rw [he,integralSingularHomologyMap_comp,hEq] at hNat
  exact hNo _ hNat.symm

end Poincare4D.H1.Handle.I4S
