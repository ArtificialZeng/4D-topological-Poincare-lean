import PlanarLineAvoidance

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.CleanSphereArcs

@[simp] theorem segmentPoint_fst (a b : Plane) (t : ℝ) :
    (segmentPoint a b t).1 = (1-t)*a.1+t*b.1 := rfl
@[simp] theorem segmentPoint_snd (a b : Plane) (t : ℝ) :
    (segmentPoint a b t).2 = (1-t)*a.2+t*b.2 := rfl
@[simp] theorem segmentPoint_zero (a b : Plane) : segmentPoint a b 0 = a := by simp [segmentPoint]
@[simp] theorem segmentPoint_one (a b : Plane) : segmentPoint a b 1 = b := by simp [segmentPoint]

theorem segmentPoint_injective (a b : Plane) (hab : a ≠ b) :
    Injective (segmentPoint a b) := by
  intro s t h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [segmentPoint_fst,segmentPoint_snd] at h₁ h₂
  by_contra hst
  have hne : s-t ≠ 0 := sub_ne_zero.mpr hst
  have hx : b.1-a.1 = 0 :=
    (mul_eq_zero.mp (show (s-t)*(b.1-a.1)=0 by nlinarith [h₁])).resolve_left hne
  have hy : b.2-a.2 = 0 :=
    (mul_eq_zero.mp (show (s-t)*(b.2-a.2)=0 by nlinarith [h₂])).resolve_left hne
  exact hab (Prod.ext (by linarith) (by linarith))

theorem triangle_on_first_segment (a c : Plane) (u : ℝ) :
    triangle a c (segmentPoint a c u) = 0 := by
  simp only [triangle,segmentPoint_fst,segmentPoint_snd]
  ring

theorem triangle_on_second_segment (a c b : Plane) (v : ℝ) :
    triangle a c (segmentPoint c b v) = v*triangle a c b := by
  simp only [triangle,segmentPoint_fst,segmentPoint_snd]
  ring

/-- The two whole affine lines of a noncollinear elbow meet only at the elbow. -/
theorem segment_cross_only_elbow (a c b : Plane) (hn : triangle a b c ≠ 0)
    (u v : ℝ) (he : segmentPoint a c u = segmentPoint c b v) : u = 1 ∧ v = 0 := by
  have hac : a ≠ c := by intro he; subst c; simp [triangle] at hn
  have hswap : triangle a c b ≠ 0 := by rw [triangle_swap]; exact neg_ne_zero.mpr hn
  have hd := congrArg (triangle a c) he
  rw [triangle_on_first_segment,triangle_on_second_segment] at hd
  have hv : v = 0 := (mul_eq_zero.mp hd.symm).resolve_right hswap
  have hu : u = 1 := segmentPoint_injective a c hac (by simpa [hv] using he)
  exact ⟨hu,hv⟩

/-- Literal two-segment path with its actual continuous corner gluing. -/
def polygonMap (a c b : Plane) : C(unitInterval,Plane) :=
  ⟨polygonPoint a c b,by
    unfold polygonPoint
    apply (show Continuous (fun t : unitInterval => segmentPoint a c (2*(t : ℝ))) by
      unfold segmentPoint; fun_prop).if_le
      (show Continuous (fun t : unitInterval => segmentPoint c b (2*(t : ℝ)-1)) by
        unfold segmentPoint; fun_prop)
      continuous_subtype_val continuous_const
    intro t ht
    rw [ht]
    norm_num⟩

theorem polygonMap_injective (a c b : Plane) (hn : triangle a b c ≠ 0) :
    Injective (polygonMap a c b) := by
  have hac : a ≠ c := by intro he; subst c; simp [triangle] at hn
  have hcb : c ≠ b := by intro he; subst c; exact hn (triangle_self_right a b)
  intro s t he
  change polygonPoint a c b s = polygonPoint a c b t at he
  unfold polygonPoint at he
  by_cases hs : (s : ℝ) ≤ 1/2 <;> by_cases ht : (t : ℝ) ≤ 1/2
  · simp only [ite_eq_left hs,ite_eq_left ht] at he
    have h := segmentPoint_injective a c hac he
    apply Subtype.ext; linarith
  · simp only [ite_eq_left hs,ite_eq_right ht] at he
    obtain ⟨hu,hv⟩ := segment_cross_only_elbow a c b hn _ _ he
    apply Subtype.ext; linarith
  · simp only [ite_eq_right hs,ite_eq_left ht] at he
    obtain ⟨hu,hv⟩ := segment_cross_only_elbow a c b hn _ _ he.symm
    apply Subtype.ext; linarith
  · simp only [ite_eq_right hs,ite_eq_right ht] at he
    have h := segmentPoint_injective c b hcb he
    apply Subtype.ext; linarith

theorem triangle_forbidden_first (a c : Plane) (u : ℝ) :
    triangle a (segmentPoint a c u) c = 0 := by
  simp only [triangle,segmentPoint_fst,segmentPoint_snd]
  ring

theorem triangle_forbidden_second (c b : Plane) (v : ℝ) :
    triangle b (segmentPoint c b v) c = 0 := by
  simp only [triangle,segmentPoint_fst,segmentPoint_snd]
  ring

/-- First author checkpoint: the exact explicit polygonal finite-avoidance
producer. Forbidden points are avoided at every time, endpoints included. -/
theorem planarCleanArcTarget_holds : planarCleanArcTarget := by
  intro F hF a b hab ha hb
  obtain ⟨c,hn,hleft,hright⟩ := exists_clean_elbow F hF a b hab ha hb
  refine ⟨c,polygonMap a c b,(fun _ => rfl),polygonMap_injective a c b hn,?_,?_,?_⟩
  · change polygonPoint a c b 0 = a
    norm_num [polygonPoint]
  · change polygonPoint a c b 1 = b
    norm_num [polygonPoint]
  · intro t htF
    change polygonPoint a c b t ∈ F at htF
    by_cases ht : (t : ℝ) ≤ 1/2
    · rw [polygonPoint,ite_eq_left ht] at htF
      exact hleft _ htF (triangle_forbidden_first a c (2*(t : ℝ)))
    · rw [polygonPoint,ite_eq_right ht] at htF
      exact hright _ htF (triangle_forbidden_second c b (2*(t : ℝ)-1))

end Poincare4D.CleanSphereArcs
