import RelativeCylinderRawType

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval

@[simp] theorem motionTime_zero (t d : I) : motionTime 0 t d = 0 := by
  apply Subtype.ext
  simp [motionTime]

@[simp] theorem motionTime_bottom (s d : I) : motionTime s 0 d = 0 := by
  apply Subtype.ext
  simp [motionTime]

@[simp] theorem cylinderHeight_zero (t d : I) : cylinderHeight 0 t d = t := by
  apply Subtype.ext
  change max ((1-(0 : ℝ)) * t) ((t : ℝ)-d) = t
  simp only [sub_zero, one_mul]
  exact max_eq_left (sub_le_self _ d.2.1)

@[simp] theorem cylinderHeight_bottom (s d : I) : cylinderHeight s 0 d = 0 := by
  apply Subtype.ext
  simp [cylinderHeight, max_eq_left (neg_nonpos.mpr d.2.1)]

@[simp] theorem cylinderHeight_distance_zero (s t : I) : cylinderHeight s t 0 = t := by
  apply Subtype.ext
  change max ((1-(s : ℝ)) * t) ((t : ℝ)-0) = t
  simp only [sub_zero]
  apply max_eq_right
  calc
    (1-(s : ℝ)) * t ≤ 1 * t :=
      mul_le_mul_of_nonneg_right (by linarith [s.2.1]) t.2.1
    _ = t := one_mul _

theorem cylinderHeight_finish_bottom (t d : I) (h : (t : ℝ) ≤ d) :
    cylinderHeight 1 t d = 0 := by
  apply Subtype.ext
  change max ((1-(1 : ℝ)) * t) ((t : ℝ)-d) = 0
  simp only [sub_self, zero_mul]
  exact max_eq_left (sub_nonpos.mpr h)

theorem motionTime_finish_one (t d : I) (hd : 0 < (d : ℝ)) (h : (d : ℝ) ≤ t) :
    motionTime 1 t d = 1 := by
  apply Subtype.ext
  change min ((1 : ℝ) * t / d) 1 = 1
  simp only [one_mul]
  exact min_eq_right ((le_div_iff₀ hd).mpr (by simpa using h))

theorem continuous_cylinderHeight : Continuous (fun p : I × I × I =>
    cylinderHeight p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).max
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

universe u
variable {B : Type u} [TopologicalSpace B] {A : Set B}

theorem cylinderMotion_start (D : NDRData B A) (p : B × I) :
    cylinderMotion D (0,p) = p := by
  simp [cylinderMotion, D.start]

theorem cylinderMotion_bottom (D : NDRData B A) (s : I) (b : B) :
    cylinderMotion D (s,(b,0)) = (b,0) := by
  simp [cylinderMotion, D.start]

theorem cylinderMotion_fixed (D : NDRData B A) (s : I) (p : B × I)
    (hp : p ∈ bottomAndRays A) : cylinderMotion D (s,p) = p := by
  rcases hp with ht | hb
  · rcases p with ⟨b,t⟩
    dsimp at ht
    subst t
    exact cylinderMotion_bottom D s b
  · have hd : D.distance p.1 = 0 := (D.zero_iff _).mpr hb
    simp [cylinderMotion, hd, D.fixed _ _ hb]

theorem cylinderMotion_finish (D : NDRData B A) (p : B × I) :
    cylinderMotion D (1,p) ∈ bottomAndRays A := by
  by_cases ht : (p.2 : ℝ) ≤ D.distance p.1
  · exact Or.inl (cylinderHeight_finish_bottom _ _ ht)
  · apply Or.inr
    change D.motion (motionTime 1 p.2 (D.distance p.1),p.1) ∈ A
    by_cases hd : D.distance p.1 = 0
    · have hb := (D.zero_iff _).mp hd
      rwa [D.fixed _ _ hb]
    · have hdp : 0 < (D.distance p.1 : ℝ) :=
        lt_of_le_of_ne (D.distance p.1).2.1 (fun h => hd (Subtype.ext h.symm))
      rw [motionTime_finish_one _ _ hdp (le_of_lt (lt_of_not_ge ht))]
      exact D.finish _ ((lt_of_not_ge ht).trans_le p.2.2.2)

end Poincare4D.RelativeMappingCylinderCollapse
