import OriginalTriplePacket
import FinitePatchPrefixEquations

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualLocalTripleExclusion FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def leftIndex {n : ℕ} (i : Fin n) : Fin (n*2) := ⟨2*i.val,by omega⟩
def rightIndex {n : ℕ} (i : Fin n) : Fin (n*2) := ⟨2*i.val+1,by omega⟩
def packetIndex {n : ℕ} (j : Fin (n*2)) : Fin n := ⟨j.val/2,by omega⟩

@[simp] theorem packetIndex_left {n : ℕ} (i : Fin n) : packetIndex (leftIndex i)=i := by
  apply Fin.ext
  simp only [packetIndex,leftIndex]
  omega
@[simp] theorem packetIndex_right {n : ℕ} (i : Fin n) : packetIndex (rightIndex i)=i := by
  apply Fin.ext
  simp only [packetIndex,rightIndex]
  omega
theorem leftIndex_ne_rightIndex {n : ℕ} (i : Fin n) : leftIndex i ≠ rightIndex i := by
  intro h
  have := congrArg Fin.val h
  simp only [leftIndex,rightIndex] at this
  omega

def packetCharts {n : ℕ} {d : ℂ → X} {U : Set ℂ} {center : Fin n → Triple}
    (D : ∀ i, TripleCoverData d U (center i)) (j : Fin (n*2)) :=
  (D (packetIndex j)).chart
def packetBumps {n : ℕ} {d : ℂ → X} {U : Set ℂ} {center : Fin n → Triple}
    (D : ∀ i, TripleCoverData d U (center i)) (j : Fin (n*2)) : ℂ → ℝ :=
  if j.val%2=0 then (D (packetIndex j)).leftBump else (D (packetIndex j)).rightBump
def packetBuffers {n : ℕ} {d : ℂ → X} {U : Set ℂ} {center : Fin n → Triple}
    (D : ∀ i, TripleCoverData d U (center i)) (j : Fin (n*2)) : Set ℂ :=
  (D (packetIndex j)).sourceBuffer

@[simp] theorem packetBumps_left {n : ℕ} {d : ℂ → X} {U : Set ℂ}
    {center : Fin n → Triple} (D : ∀ i, TripleCoverData d U (center i)) (i : Fin n) :
    packetBumps D (leftIndex i)=(D i).leftBump := by
  simp only [packetBumps]
  have hm : (leftIndex i).val%2=0 := by change (2*i.val)%2=0; omega
  rw [ite_eq_left hm,packetIndex_left]
@[simp] theorem packetBumps_right {n : ℕ} {d : ℂ → X} {U : Set ℂ}
    {center : Fin n → Triple} (D : ∀ i, TripleCoverData d U (center i)) (i : Fin n) :
    packetBumps D (rightIndex i)=(D i).rightBump := by
  simp only [packetBumps]
  have hm : ¬ (rightIndex i).val%2=0 := by change ¬ (2*i.val+1)%2=0; omega
  rw [ite_eq_right hm,packetIndex_right]

def updateTwo {n : ℕ} (v : Parameters (n*2)) (i : Fin n) (p : TripleParameters) :
    Parameters (n*2) := Function.update (Function.update v (leftIndex i) (p 0)) (rightIndex i) (p 1)

theorem updateTwo_zero {n : ℕ} (v : Parameters (n*2)) (i : Fin n)
    (hv : ∀ j,2*i.val ≤ j.val → v j=0) : updateTwo v i 0=v := by
  have hl : v (leftIndex i)=0 := hv _ (by simp only [leftIndex]; omega)
  have hr : v (rightIndex i)=0 := hv _ (by simp only [rightIndex]; omega)
  unfold updateTwo
  change Function.update (Function.update v (leftIndex i) 0) (rightIndex i) 0=v
  have he : Function.update v (leftIndex i) 0=v := Function.update_eq_self_iff.mpr hl.symm
  rw [he]
  exact Function.update_eq_self_iff.mpr hr.symm

theorem updateTwo_tail_zero {n : ℕ} (v : Parameters (n*2)) (i : Fin n)
    (p : TripleParameters) (hv : ∀ j,2*i.val ≤ j.val → v j=0) :
    ∀ j,2*(i.val+1) ≤ j.val → updateTwo v i p j=0 := by
  intro j hj
  have hl : j ≠ leftIndex i := by intro h;subst j; simp only [leftIndex] at hj; omega
  have hr : j ≠ rightIndex i := by intro h;subst j;simp only [rightIndex] at hj;omega
  simp only [updateTwo,Function.update_of_ne hr,Function.update_of_ne hl]
  exact hv j (by omega)

theorem prefix_congr_before {n : ℕ}
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞) (ρ : Fin n → ℂ → ℝ)
    (d : ℂ → X) (k : ℕ) (v w : Parameters n)
    (h : ∀ j,j.val< k → v j=w j) : prefixFamily e ρ d k v=prefixFamily e ρ d k w := by
  apply ordered_parameter_congr
  intro j hj
  exact h j (mem_take_finRange_val_lt hj)

/-- Disjoint bump supports make two consecutive SAME-chart patches the
literal SUM patch, even outside the chart. No target-containment certificate
is smuggled into this algebraic identity. -/
theorem two_patch_eq_sum (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (ρ η : ℂ → ℝ) (p : TripleParameters)
    (hdisj : Disjoint (tsupport ρ) (tsupport η)) :
    e.patchMap (e.patchMap d (fun t=>e (d t)-ρ t • p 0))
      (fun t=>e (e.patchMap d (fun s=>e (d s)-ρ s • p 0) t)-η t • p 1)=
      triplePatch e d ρ η p := by
  ext x
  by_cases hx : x∈tsupport ρ
  · have hη : η x=0 := image_eq_zero_of_notMem_tsupport
      (fun hy=>Set.disjoint_left.mp hdisj hx hy)
    rw [e.patchMap_eq_self _ _ (by rw [hη,zero_smul,sub_zero])]
    unfold triplePatch
    unfold PartialDiffeomorph.patchMap
    simp only [hη,zero_smul,sub_zero]
  · have hρ : ρ x=0 := image_eq_zero_of_notMem_tsupport hx
    let f := e.patchMap d (fun t=>e (d t)-ρ t • p 0)
    have hf : f x=d x := e.patchMap_eq_self _ _ (by rw [hρ,zero_smul,sub_zero])
    change (if f x∈e.source then e.symm (e (f x)-η x • p 1) else f x)=
      triplePatch e d ρ η p x
    rw [hf]
    change (if d x∈e.source then e.symm (e (d x)-η x • p 1) else d x)=
      (if d x∈e.source then e.symm (e (d x)-ρ x • p 0-η x • p 1) else d x)
    rw [hρ,zero_smul,sub_zero]

theorem master_after_two_updates {n : ℕ} {d : ℂ → X} {U : Set ℂ}
    {center : Fin n → Triple} (D : ∀ i,TripleCoverData d U (center i))
    (v : Parameters (n*2)) (i : Fin n) (p : TripleParameters)
    (hv : ∀ j,2*i.val ≤ j.val → v j=0) :
    masterFamily (packetCharts D) (packetBumps D) d (updateTwo v i p)=
      triplePatch (D i).chart (prefixFamily (packetCharts D) (packetBumps D) d (2*i.val) v)
        (D i).leftBump (D i).rightBump p := by
  let e := packetCharts D
  let ρ := packetBumps D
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
  have hρ0 : ρ (leftIndex i)=(D i).leftBump := packetBumps_left D i
  have hρ1 : ρ (rightIndex i)=(D i).rightBump := packetBumps_right D i
  have hp0 : updateTwo v i p (leftIndex i)=p 0 := by
    simp only [updateTwo,Function.update_of_ne hlr,Function.update_self]
  have hp1 : updateTwo v i p (rightIndex i)=p 1 := by
    simp only [updateTwo,Function.update_self]
  simp only [patchStep,he0,he1,hρ0,hρ1,hp0,hp1]
  exact two_patch_eq_sum (D i).chart _ (D i).leftBump (D i).rightBump p (D i).disjoint

end Poincare4D.ActualFiniteTripleExclusion
