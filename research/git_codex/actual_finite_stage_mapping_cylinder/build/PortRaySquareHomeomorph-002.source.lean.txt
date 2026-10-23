import PortRaySquare
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPortRaySquare
open Set Topology Function

theorem top_preimage (a : ℝ) (ha : 0<a) (ha1 : a<1) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ u t : unitInterval, ray a ((u:ℝ),(t:ℝ)) = (x,1) := by
  by_cases hxa : x ≤ a
  · let t : unitInterval := ⟨x/a,div_nonneg hx.1 ha.le,(div_le_one ha).mpr hxa⟩
    refine ⟨0,t,?_⟩
    change ray a (0,(t:ℝ)) = (x,1)
    rw [inner_edge]
    apply Prod.ext
    · dsimp [t]; field_simp
    · rfl
  · have hden : 0<1-a := sub_pos.mpr ha1
    let u : unitInterval := ⟨(x-a)/(1-a),div_nonneg (by linarith) hden.le,
      (div_le_one hden).mpr (by linarith [hx.2])⟩
    refine ⟨u,1,?_⟩
    change ray a ((u:ℝ),1) = (x,1)
    rw [time_one]
    apply Prod.ext
    · dsimp [u]; field_simp; ring
    · rfl

theorem upper_preimage (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (x s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hregion : (1+a)*s ≤ 2*x) :
    ∃ u t : unitInterval, ray a ((u:ℝ),(t:ℝ)) = (x,s) := by
  have hden : 0 < 2-(1+a)*s := by nlinarith [hs.1,hs.2]
  have hu0 : 0 ≤ (x+1-(1+a)*s)/(2-(1+a)*s) :=
    div_nonneg (by nlinarith [hx.1,hs.1,hs.2]) hden.le
  have hu1 : (x+1-(1+a)*s)/(2-(1+a)*s) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [hx.2])
  let u : unitInterval := ⟨(x+1-(1+a)*s)/(2-(1+a)*s),hu0,hu1⟩
  have hu : 1/2 ≤ (u:ℝ) := (le_div_iff₀ hden).mpr (by nlinarith)
  refine ⟨u,⟨s,hs⟩,?_⟩
  rw [right_formula _ _ _ hu]
  apply Prod.ext
  · dsimp [u]; field_simp; ring
  · rfl

theorem lower_preimage (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (x s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hslt : s<1) (hregion : 2*x ≤ (1+a)*s) :
    ∃ u t : unitInterval, ray a ((u:ℝ),(t:ℝ)) = (x,s) := by
  let f : ℝ → ℝ := fun u => 1-2*u+2*u*(x/(a+(1-a)*u))
  have hden : ∀ u ∈ Icc (0:ℝ) (1/2), a+(1-a)*u ≠ 0 := by
    intro u hu
    exact ne_of_gt (by nlinarith [hu.1])
  have hf : ContinuousOn f (Icc (0:ℝ) (1/2)) := by
    dsimp [f]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.add
      ((continuous_const.mul continuous_id).continuousOn.mul
        (continuousOn_const.div
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hden))
  have hf0 : f 0=1 := by simp [f]
  have hfhalf : f (1/2)=2*x/(1+a) := by
    dsimp [f]
    have hp : 1+a ≠ 0 := by linarith
    have hp' : a+(1-a)*(1/2) ≠ 0 := hden _ ⟨by norm_num,le_rfl⟩
    field_simp
    ring
  have hmid : s ∈ Icc (f (1/2)) (f 0) := by
    rw [hfhalf,hf0]
    exact ⟨(div_le_iff₀ (by linarith : 0<1+a)).mpr (by nlinarith),hs.2⟩
  obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2) hf hmid
  have hup : 0<u := by
    have hn : u ≠ 0 := by
      intro he; subst u; rw [hf0] at hfu; linarith
    exact lt_of_le_of_ne hu.1 (Ne.symm hn)
  have hdpos : 0 < a+(1-a)*u := by nlinarith [hu.1]
  have ht0 : 0 ≤ x/(a+(1-a)*u) := div_nonneg hx.1 hdpos.le
  have ht1 : x/(a+(1-a)*u) ≤ 1 := by
    dsimp [f] at hfu
    by_contra h
    have hp := mul_pos hup (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  refine ⟨⟨u,hu.1,by linarith [hu.2]⟩,⟨x/(a+(1-a)*u),ht0,ht1⟩,?_⟩
  rw [left_formula _ _ _ hu.2]
  exact Prod.ext (div_mul_cancel₀ x hdpos.ne') hfu

theorem surjective_ray (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (x s : unitInterval) :
    ∃ u t : unitInterval, ray a ((u:ℝ),(t:ℝ)) = ((x:ℝ),(s:ℝ)) := by
  by_cases hs : (s:ℝ)=1
  · rw [hs]
    exact top_preimage a ha ha1 x x.property
  · have hslt : (s:ℝ)<1 := lt_of_le_of_ne s.property.2 hs
    by_cases h : (1+a)*(s:ℝ) ≤ 2*(x:ℝ)
    · exact upper_preimage a ha ha1 x s x.property s.property h
    · exact lower_preimage a ha ha1 x s x.property s.property hslt (le_of_not_ge h)

def toSquare (a : ℝ) (ha : 0<a) (ha1 : a<1) (p : Square) : Square :=
  (⟨(ray a ((p.1:ℝ),(p.2:ℝ))).1,(maps_square a ha ha1 p.1 p.2).1⟩,
   ⟨(ray a ((p.1:ℝ),(p.2:ℝ))).2,(maps_square a ha ha1 p.1 p.2).2⟩)

theorem continuous_toSquare (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    Continuous (toSquare a ha ha1) := by
  have h := (continuous_ray a).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd) : Continuous (fun p : Square => ((p.1:ℝ),(p.2:ℝ))))
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

theorem bijective_toSquare (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    Bijective (toSquare a ha ha1) := by
  constructor
  · intro p q he
    apply injective_ray a ha ha1
    exact Prod.ext (congrArg (fun z : Square => (z.1:ℝ)) he)
      (congrArg (fun z : Square => (z.2:ℝ)) he)
  · rintro ⟨x,s⟩
    obtain ⟨u,t,he⟩ := surjective_ray a ha ha1 x s
    exact ⟨(u,t),Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))⟩

/-- The radius/time square change is an actual homeomorphism, with the full
negative disk and both old/new core faces, not just their centres, controlled. -/
def homeomorph (a : ℝ) (ha : 0<a) (ha1 : a<1) : Square ≃ₜ Square :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_toSquare a ha ha1,(continuous_toSquare a ha ha1).isClosedMap,
      bijective_toSquare a ha ha1⟩).homeomorph

@[simp] theorem homeomorph_val (a : ℝ) (ha : 0<a) (ha1 : a<1) (u t : unitInterval) :
    (((homeomorph a ha ha1 (u,t)).1:ℝ),((homeomorph a ha ha1 (u,t)).2:ℝ)) =
      ray a ((u:ℝ),(t:ℝ)) := rfl

#print axioms homeomorph
end Poincare4D.ActualPortRaySquare
