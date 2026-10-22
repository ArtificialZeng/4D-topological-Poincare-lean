import MixedTripleChoiceTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteChoice
open ManifoldRelativeImmersion ActualLocalTripleExclusion FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualMixedTripleExclusion ActualMixedTripleFiniteCover ActualFiniteTripleExclusion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

@[simp] theorem mixedPacketBumps_left {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i)) (i : Fin n) :
    mixedPacketBumps D (leftIndex i)=(D i).leftBump := by
  simp only [mixedPacketBumps]
  have hm : (leftIndex i).val%2=0 := by change (2*i.val)%2=0; omega
  rw [ite_eq_left hm,packetIndex_left]
@[simp] theorem mixedPacketBumps_right {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i)) (i : Fin n) :
    mixedPacketBumps D (rightIndex i)=(D i).rightBump := by
  simp only [mixedPacketBumps]
  have hm : ¬ (rightIndex i).val%2=0 := by change ¬ (2*i.val+1)%2=0; omega
  rw [ite_eq_right hm,packetIndex_right]

theorem mixed_master_after_two_updates {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i,MixedTripleCoverData d g U (center i))
    (v : Parameters (n*2)) (i : Fin n) (p : TripleParameters)
    (hv : ∀ j,2*i.val ≤ j.val → v j=0) :
    masterFamily (mixedPacketCharts D) (mixedPacketBumps D) d (updateTwo v i p)=
      triplePatch (D i).chart (prefixFamily (mixedPacketCharts D) (mixedPacketBumps D) d (2*i.val) v)
        (D i).leftBump (D i).rightBump p := by
  let e := mixedPacketCharts D
  let ρ := mixedPacketBumps D
  have htail : ∀ j,(rightIndex i).val+1 ≤ j.val → updateTwo v i p j=0 := by
    intro j hj
    apply updateTwo_tail_zero v i p hv j
    change 2*i.val+1+1 ≤ j.val at hj
    omega
  have hpre : prefixFamily e ρ d (leftIndex i).val (updateTwo v i p)=
      prefixFamily e ρ d (leftIndex i).val v := by
    apply prefix_congr_before
    intro j hj
    have hl : j≠leftIndex i := by intro h;subst j;omega
    have hr : j≠rightIndex i := by
      intro h;subst j;change 2*i.val+1<2*i.val at hj;omega
    simp only [updateTwo,Function.update_of_ne hr,Function.update_of_ne hl]
  rw [master_eq_prefix_of_tail_zero e ρ d ((rightIndex i).val+1) _ htail,
    prefix_succ]
  have hval : (rightIndex i).val=(leftIndex i).val+1 := rfl
  rw [hval,prefix_succ,hpre]
  have hlr := leftIndex_ne_rightIndex i
  have he0 : e (leftIndex i)=(D i).chart := by exact congrArg (fun j=>(D j).chart) (packetIndex_left i)
  have he1 : e (rightIndex i)=(D i).chart := by exact congrArg (fun j=>(D j).chart) (packetIndex_right i)
  have hρ0 : ρ (leftIndex i)=(D i).leftBump := mixedPacketBumps_left D i
  have hρ1 : ρ (rightIndex i)=(D i).rightBump := mixedPacketBumps_right D i
  have hp0 : updateTwo v i p (leftIndex i)=p 0 := by
    simp only [updateTwo,Function.update_of_ne hlr,Function.update_self]
  have hp1 : updateTwo v i p (rightIndex i)=p 1 := by
    simp only [updateTwo,Function.update_self]
  simp only [patchStep,he0,he1,hρ0,hρ1,hp0,hp1]
  exact two_patch_eq_sum (D i).chart _ (D i).leftBump (D i).rightBump p (D i).disjoint

#print axioms mixed_master_after_two_updates
end Poincare4D.ActualMixedTripleFiniteChoice
