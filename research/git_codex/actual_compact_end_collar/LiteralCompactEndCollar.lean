import OriginalCountableMorseDecomposition
import CappedHalfHandles

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCompactEndCollar
open ProperCobordism ProperMorseSlabCrossing

variable {P K : Type*} [TopologicalSpace P] [TopologicalSpace K]

def scaledTime (e t : unitInterval) : unitInterval :=
  ⟨(e:ℝ)*(t:ℝ),⟨mul_nonneg e.property.1 t.property.1,by
    nlinarith [e.property.1,e.property.2,t.property.1,t.property.2]⟩⟩

/-- Compactness produces ONE positive time for the entire compact base. -/
theorem exists_uniform_time_in_open [CompactSpace K] {X : Type*} [TopologicalSpace X]
    (F : K×unitInterval→X) (hF : Continuous F) (O : Set X) (hO : IsOpen O)
    (hzero : ∀z,F (z,0)∈O) :
    ∃e : unitInterval,0<(e:ℝ) ∧ (e:ℝ)<1 ∧
      ∀q : K×unitInterval,F (q.1,scaledTime e q.2)∈O := by
  have hev : ∀ᶠ t : unitInterval in 𝓝 0,∀z∈(univ:Set K),F (z,t)∈O := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact (hO.preimage (hF.comp (continuous_snd.prodMk continuous_fst))).mem_nhds (hzero z)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
  let e : unitInterval := ⟨min (r/2) (1/2),by
    constructor
    · exact le_min (half_pos hr).le (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have he : 0<(e:ℝ) := lt_min (half_pos hr) (by norm_num)
  refine ⟨e,he,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro q
  apply hball ?_ q.1 (mem_univ _)
  rw [Metric.mem_ball]
  change dist ((e:ℝ)*(q.2:ℝ)) 0<r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg e.property.1 q.2.property.1)]
  have hle : (e:ℝ)≤r/2 := min_le_left _ _
  nlinarith [q.2.property.1,q.2.property.2]

variable (U : Opens P)

theorem bottomHalf_continuous {h : K→P} (hc : Continuous h) (e : unitInterval) :
    Continuous (bottomHalf U h e) := by
  unfold bottomHalf bottomRay
  fun_prop

theorem topHalf_continuous {h : K→U} (hc : Continuous h) (e : unitInterval) :
    Continuous (topHalf U h e) := by
  unfold topHalf topRay
  fun_prop

theorem bottomHalf_zero (h : K→P) (e : unitInterval) (z : K) :
    bottomHalf U h e (z,0)=bottom (U:Set P) (h z) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (e:ℝ)*0/2=0
  ring

theorem topHalf_zero (h : K→U) (e : unitInterval) (z : K) :
    topHalf U h e (z,0)=top (U:Set P) (h z) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change 1-(e:ℝ)*0/2=1
  ring

theorem bottomHalf_time_recovery (h : K→P) (e : unitInterval) (he : 0<(e:ℝ))
    (q : K×unitInterval) :
    (((bottomHalf U h e q).val.2:ℝ))/((e:ℝ)/2)=(q.2:ℝ) := by
  apply (div_eq_iff (half_pos he).ne').2
  change (e:ℝ)*(q.2:ℝ)/2=(q.2:ℝ)*((e:ℝ)/2)
  ring

theorem topHalf_time_recovery (h : K→U) (e : unitInterval) (he : 0<(e:ℝ))
    (q : K×unitInterval) :
    (1-((topHalf U h e q).val.2:ℝ))/((e:ℝ)/2)=(q.2:ℝ) := by
  apply (div_eq_iff (half_pos he).ne').2
  change 1-(1-(e:ℝ)*(q.2:ℝ)/2)=(q.2:ℝ)*((e:ℝ)/2)
  ring

theorem bottomHalf_mem_bottom_iff (h : K→P) (e : unitInterval) (he : 0<(e:ℝ))
    (q : K×unitInterval) :
    bottomHalf U h e q∈range (bottom (U:Set P)) ↔ q.2=0 := by
  rcases q with ⟨z,s⟩
  constructor
  · rintro ⟨x,hx⟩
    have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
    change 0=(e:ℝ)*(s:ℝ)/2 at ht
    apply Subtype.ext
    change (s:ℝ)=0
    exact (mul_eq_zero.mp (show (e:ℝ)*(s:ℝ)=0 by linarith)).resolve_left he.ne'
  · intro hs
    change s=0 at hs
    subst s
    exact ⟨h z,(bottomHalf_zero U h e z).symm⟩

theorem topHalf_mem_top_iff (h : K→U) (e : unitInterval) (he : 0<(e:ℝ))
    (q : K×unitInterval) :
    topHalf U h e q∈range (top (U:Set P)) ↔ q.2=0 := by
  rcases q with ⟨z,s⟩
  constructor
  · rintro ⟨x,hx⟩
    have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
    change 1=1-(e:ℝ)*(s:ℝ)/2 at ht
    apply Subtype.ext
    change (s:ℝ)=0
    exact (mul_eq_zero.mp (show (e:ℝ)*(s:ℝ)=0 by linarith)).resolve_left he.ne'
  · intro hs
    change s=0 at hs
    subst s
    exact ⟨h z,(topHalf_zero U h e z).symm⟩

theorem bottomHalf_not_top (h : K→P) (e : unitInterval) (q : K×unitInterval) :
    bottomHalf U h e q∉range (top (U:Set P)) := by
  rintro ⟨x,hx⟩
  have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
  change 1=(e:ℝ)*(q.2:ℝ)/2 at ht
  have hm := mul_le_of_le_one_right e.property.1 q.2.property.2
  linarith [e.property.2]

theorem topHalf_not_bottom (h : K→U) (e : unitInterval) (q : K×unitInterval) :
    topHalf U h e q∉range (bottom (U:Set P)) := by
  rintro ⟨x,hx⟩
  have ht := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hx
  change 0=1-(e:ℝ)*(q.2:ℝ)/2 at ht
  have hm := mul_le_of_le_one_right e.property.1 q.2.property.2
  linarith [e.property.2]

end Poincare4D.ActualCompactEndCollar
