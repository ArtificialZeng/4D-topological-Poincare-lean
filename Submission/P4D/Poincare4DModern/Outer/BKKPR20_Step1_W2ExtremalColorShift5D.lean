import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorSweep5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelMain5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Clopen component incidence is preserved under a downward critical-value
shift because the new strict lower sublevel is a subset of the old one. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

section General

/-- A downward monotone blend restricts rather than enlarges the strict
sublevel at the *moving critical value*. No smallness of the horizontal
cutoff or invariance of the vector field is needed for this inclusion. -/
theorem w2_downward_blend_strictSublevel_subset
    {M : Type*} (F : M → ℝ) (ρ : M → ℝ)
    (hρ : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1)
    (φ : ℝ → ℝ) (hφ : Monotone φ) {v c : ℝ} (hcv : c ≤ v) (hφv : φ v = c) :
    {x | (1 - ρ x) * F x + ρ x * φ (F x) < c} ⊆ {x | F x < v} := by
  intro x hx
  by_contra hn
  change ¬ F x < v at hn
  have hvx : v ≤ F x := le_of_not_gt hn
  have hφxc : c ≤ φ (F x) := by rw [← hφv]; exact hφ hvx
  change (1 - ρ x) * F x + ρ x * φ (F x) < c at hx
  have h1 := mul_le_mul_of_nonneg_left (hcv.trans hvx) (sub_nonneg.mpr (hρ x).2)
  have h2 := mul_le_mul_of_nonneg_left hφxc (hρ x).1
  linarith

/-- A clopen component color is constant on every continuous map from a
preconnected domain. -/
theorem w2_clopen_color_iff_along_preconnected
    {A B : Type*} [TopologicalSpace A] [PreconnectedSpace A] [TopologicalSpace B]
    (C : Set B) (hC : IsClopen C) (f : A → B) (hf : Continuous f) (x y : A) :
    f x ∈ C ↔ f y ∈ C := by
  let D := f ⁻¹' C
  have hD := hC.preimage hf
  constructor
  · intro hx
    have he := hD.eq_univ ⟨x,hx⟩
    change y ∈ f ⁻¹' C
    rw [he]; trivial
  · intro hy
    have he := hD.eq_univ ⟨y,hy⟩
    change x ∈ f ⁻¹' C
    rw [he]; trivial

/-- A clopen extension through a deformation retract is unique. -/
theorem w2_clopen_extension_unique_of_deformation
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (H : C(unitInterval × B, B))
    (hH0 : ∀ x, H (0,x) = x)
    (hH1 : ∀ x, (H (1,x)).1 ∈ A)
    (C : Set A) (D E : Set B) (hD : IsClopen D) (hE : IsClopen E)
    (hCD : W2ColorExtends C D) (hCE : W2ColorExtends C E) : D = E := by
  ext x
  let γ : unitInterval → B := fun t => H (t, x)
  have hγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
  have hd := w2_clopen_color_iff_along_preconnected D hD γ hγ 0 1
  have he := w2_clopen_color_iff_along_preconnected E hE γ hγ 0 1
  change H (0,x) ∈ D ↔ H (1,x) ∈ D at hd
  change H (0,x) ∈ E ↔ H (1,x) ∈ E at he
  rw [hH0 x] at hd he
  exact hd.trans ((hCD _ (hH1 x) (H (1,x)).2).trans
    ((hCE _ (hH1 x) (H (1,x)).2).symm.trans he.symm))

end General

section CoreArms

/-- A continuous exact one-handle core with opposite colors at its ends
keeps opposite colors on arbitrarily short arms after a downward height
move which is additively constant near the critical point. The new color is
the restriction of the old color to the smaller strict lower sublevel. -/
theorem w2_lower_shift_keeps_opposite_core_arms
    {X : Type*} [TopologicalSpace X] (K : Set X) (F G : X → ℝ) {v c ε : ℝ}
    (hε : 0 < ε)
    (hsub : {x | x ∈ K ∧ G x < c} ⊆ {x | x ∈ K ∧ F x < v})
    (q : X) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hcenter : e ⟨0,by norm_num⟩ = q)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (hgerm : ∀ᶠ x in 𝓝 q, G x = F x + (c-v))
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C)
    (δ : ℝ) (hδ : 0 < δ) :
    let B := {x | x ∈ K ∧ G x < c}
    ∃ (C' : Set B) (r : ℝ)
      (hr : 0 < r) (hrδ : r < δ) (hr1 : r ≤ 1),
      IsClopen C' ∧
      ∃ (hpos : e ⟨r,⟨by linarith,hr1⟩⟩ ∈ B)
        (hneg : e ⟨-r,⟨by linarith,by linarith⟩⟩ ∈ B),
        (⟨e ⟨r,⟨by linarith,hr1⟩⟩,hpos⟩ : B) ∈ C' ∧
        (⟨e ⟨-r,⟨by linarith,by linarith⟩⟩,hneg⟩ : B) ∉ C' := by
  intro B
  let τ : ℝ → Set.Icc (-1 : ℝ) 1 := fun t =>
    ⟨max (-1) (min t 1),⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩⟩
  have hτ : Continuous τ := (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hτid (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : τ t = ⟨t,ht⟩ :=
    Subtype.ext (by change max (-1) (min t 1) = t; rw [min_eq_left ht.2,max_eq_right ht.1])
  have hq : (e ∘ τ) 0 = q := by rw [Function.comp_apply,hτid 0 (by norm_num),hcenter]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, G (e (τ t)) = F (e (τ t)) + (c-v) := by
    have h := (he.comp hτ).continuousAt (x := 0) |>.tendsto
    rw [hq] at h
    exact h.eventually hgerm
  obtain ⟨d,hd,hdsub⟩ := Metric.eventually_nhds_iff.mp hev
  let r := min (d/2) (min (δ/2) (1/2))
  have hr : 0 < r := lt_min (half_pos hd) (lt_min (half_pos hδ) (by norm_num))
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hrδ : r < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hr1 : r ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  let tp : Set.Icc (-1 : ℝ) 1 := ⟨r,⟨by linarith,hr1⟩⟩
  let tn : Set.Icc (-1 : ℝ) 1 := ⟨-r,⟨by linarith,by linarith⟩⟩
  have hGpos : G (e tp) = c - ε * r^2 := by
    have h := hdsub (y := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact hrd)
    rw [hτid r tp.2,(hheight tp).2] at h
    change G (e tp) = v - ε * r^2 + (c-v) at h
    linarith
  have hGneg : G (e tn) = c - ε * r^2 := by
    have h := hdsub (y := -r) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hr]; exact hrd)
    rw [hτid (-r) tn.2,(hheight tn).2] at h
    change G (e tn) = v - ε * (-r)^2 + (c-v) at h
    nlinarith
  have hpos : e tp ∈ B := ⟨(hheight tp).1,by rw [hGpos]; nlinarith [mul_pos hε (sq_pos_of_pos hr)]⟩
  have hneg : e tn ∈ B := ⟨(hheight tn).1,by rw [hGneg]; nlinarith [mul_pos hε (sq_pos_of_pos hr)]⟩
  let A := {x | x ∈ K ∧ F x < v}
  let f : B → A := fun x => ⟨x.1,hsub x.2⟩
  let C' : Set B := f ⁻¹' C
  have hC' : IsClopen C' := hC.preimage (continuous_subtype_val.subtype_mk _)
  refine ⟨C',r,hr,hrδ,hr1,hC',hpos,hneg,?_ ,?_⟩
  · let ap : Set.Icc r (1 : ℝ) → A := fun t =>
      let z : Set.Icc (-1 : ℝ) 1 := ⟨t.1,⟨by linarith [t.2.1],t.2.2⟩⟩
      ⟨e z,(hheight z).1,by
        rw [(hheight z).2]
        have htp : 0 < t.1 := hr.trans_le t.2.1
        exact sub_lt_self _ (mul_pos hε (sq_pos_of_pos htp))⟩
    have hap : Continuous ap := ((he.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    letI : PreconnectedSpace (Set.Icc r (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Icc
    exact (w2_clopen_color_iff_along_preconnected C hC ap hap
      ⟨r,⟨le_rfl,hr1⟩⟩ ⟨1,⟨hr1,le_rfl⟩⟩).mpr hp
  · let an : Set.Icc (-1 : ℝ) (-r) → A := fun t =>
      let z : Set.Icc (-1 : ℝ) 1 := ⟨t.1,⟨t.2.1,by linarith [t.2.2]⟩⟩
      ⟨e z,(hheight z).1,by
        rw [(hheight z).2]
        have htn : t.1 < 0 := by linarith [t.2.2]
        exact sub_lt_self _ (mul_pos hε (sq_pos_of_ne_zero htn.ne))⟩
    have han : Continuous an := ((he.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    letI : PreconnectedSpace (Set.Icc (-1 : ℝ) (-r)) := Subtype.preconnectedSpace isPreconnected_Icc
    exact fun h => hn ((w2_clopen_color_iff_along_preconnected C hC an han
      ⟨-r,⟨by linarith,le_rfl⟩⟩ ⟨-1,⟨le_rfl,by linarith⟩⟩).mp h)

end CoreArms

section Cones

private abbrev Euc5 := Euc 5

/-- In the index-one Morse model, the quadratic form separates the first
coordinate from the four positive coordinates. -/
theorem w2_morseQuad_one_eq_drop (y : Euc5) :
    morseQuad 1 5 y = ‖dropCoord (0 : Fin 5) y‖ ^ 2 - (y (0 : Fin 5)) ^ 2 := by
  nth_rw 1 [← insertCoord_dropCoord (0 : Fin 5) y]
  have hquad := morseQuad_q_insertCoord (0 : Fin 5) (dropCoord (0 : Fin 5) y) (y (0 : Fin 5))
  change morseQuad 1 5 (insertCoord (0 : Fin 5) (dropCoord (0 : Fin 5) y, y (0 : Fin 5))) = _ at hquad
  rw [hquad]
  have hU : projU4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 := by
    ext i
    simp [projU4_apply]
  have hV : projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = dropCoord (0 : Fin 5) y := by
    ext i
    simp [projV4_apply]
  rw [hU,hV,norm_zero]
  ring

/-- Each sign sector of the negative side of the index-one Morse quadric
inside a Euclidean ball is convex; these are the two incoming components. -/
theorem w2_morse_one_cone_convex (R σ : ℝ) :
    Convex ℝ {y : Euc5 | ‖y‖ < R ∧ ‖dropCoord (0 : Fin 5) y‖ < σ * y (0 : Fin 5)} := by
  intro x hx y hy a b ha hb hab
  have hx' : ‖x‖ < R := hx.1
  have hy' : ‖y‖ < R := hy.1
  have hxC : ‖dropCoord (0 : Fin 5) x‖ < σ * x (0 : Fin 5) := hx.2
  have hyC : ‖dropCoord (0 : Fin 5) y‖ < σ * y (0 : Fin 5) := hy.2
  have hstrict (u v U V : ℝ) (hu : u < U) (hv : v < V) : a*u + b*v < a*U + b*V := by
    rcases eq_or_lt_of_le ha with h | h
    · have hbp : 0 < b := by linarith
      have h1 := mul_lt_mul_of_pos_left hv hbp
      linarith [show a*u = 0 by rw [← h,zero_mul], show a*U = 0 by rw [← h,zero_mul]]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h) (mul_le_mul_of_nonneg_left hv.le hb)
  constructor
  · have hnorm := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb] at hnorm
    exact hnorm.trans_lt ((hstrict _ _ _ _ hx' hy').trans_le (by rw [←add_mul,hab,one_mul]))
  · rw [map_add, map_smul, map_smul]
    have hnorm := norm_add_le (a • dropCoord (0 : Fin 5) x) (b • dropCoord (0 : Fin 5) y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb] at hnorm
    refine hnorm.trans_lt ?_
    have hh := hstrict _ _ _ _ hxC hyC
    change a * ‖dropCoord (0 : Fin 5) x‖ + b * ‖dropCoord (0 : Fin 5) y‖ <
      σ * (a • x + b • y) (0 : Fin 5)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith only [hh]

/-- Axis signs classify all clopen colors of the local negative level
neighborhood of an index-one critical point. -/
theorem w2_morse_one_color_along_axis
    {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (C : Set {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) (hC : IsClopen C)
    (z : {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) :
    ∃ (b : ℝ) (hb : b = s ∨ b = -s)
      (h : insertCoord (0 : Fin 5) (0,b) ∈ {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}),
      (z.1 (0 : Fin 5) > 0 ↔ b = s) ∧
      (z ∈ C ↔ (⟨insertCoord (0 : Fin 5) (0,b),h⟩ :
        {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) ∈ C) := by
  have hq := z.2.2
  rw [w2_morseQuad_one_eq_drop] at hq
  have hz0 : z.1 (0 : Fin 5) ≠ 0 := by
    intro h
    rw [h] at hq
    nlinarith [sq_nonneg ‖dropCoord (0 : Fin 5) z.1‖]
  let σ : ℝ := if 0 < z.1 (0 : Fin 5) then 1 else -1
  have hσabs (w : Euc5) : σ * w (0 : Fin 5) ≤ |w (0 : Fin 5)| := by
    by_cases h : 0 < z.1 (0 : Fin 5)
    · simp [σ,h,le_abs_self]
    · simp [σ,h,neg_le_abs]
  have hσz : σ * z.1 (0 : Fin 5) = |z.1 (0 : Fin 5)| := by
    by_cases h : 0 < z.1 (0 : Fin 5)
    · simp [σ,h,abs_of_pos h]
    · have hn : z.1 (0 : Fin 5) ≤ 0 := le_of_not_gt h
      simp [σ,h,abs_of_nonpos hn]
  let Q : Set Euc5 := {y | ‖y‖ < R ∧ ‖dropCoord (0 : Fin 5) y‖ < σ * y (0 : Fin 5)}
  have hzQ : z.1 ∈ Q := by
    refine ⟨z.2.1,?_⟩
    rw [hσz]
    by_contra h
    have hh := le_of_not_gt h
    have hm := mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ ‖dropCoord (0 : Fin 5) z.1‖ + |z.1 (0 : Fin 5)|)
    nlinarith [sq_abs (z.1 (0 : Fin 5))]
  let b : ℝ := σ*s
  have hb : b = s ∨ b = -s := by
    by_cases h : 0 < z.1 (0 : Fin 5)
    · exact Or.inl (by simp [b,σ,h])
    · exact Or.inr (by simp [b,σ,h])
  have hbn : |b| = s := by rcases hb with h|h <;> rw [h] <;> simp [abs_of_pos hs]
  let y : Euc5 := insertCoord (0 : Fin 5) (0,b)
  have hyQ : y ∈ Q := by
    constructor
    · have hn := norm_insertCoord_le (0 : Fin 5) (0 : Euc 4) b
      simp [hbn] at hn
      exact hn.trans_lt hsR
    · change ‖dropCoord (0 : Fin 5) (insertCoord (0 : Fin 5) (0,b))‖ <
        σ * insertCoord (0 : Fin 5) (0,b) (0 : Fin 5)
      rw [dropCoord_insertCoord,norm_zero,insertCoord_apply_same]
      by_cases h : 0 < z.1 (0 : Fin 5)
      · simp [b,σ,h,hs]
      · simp [b,σ,h,hs]
  have hQ_sub : Q ⊆ {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0} := by
    intro w hw
    refine ⟨hw.1,?_⟩
    rw [w2_morseQuad_one_eq_drop]
    have ha : ‖dropCoord (0 : Fin 5) w‖ < |w (0 : Fin 5)| := hw.2.trans_le (hσabs w)
    have hm := mul_pos (sub_pos.mpr ha) (by linarith [norm_nonneg (dropCoord (0 : Fin 5) w)] :
      0 < ‖dropCoord (0 : Fin 5) w‖ + |w (0 : Fin 5)|)
    nlinarith [sq_abs (w (0 : Fin 5))]
  let f : Q → {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0} :=
    fun w => ⟨w.1,hQ_sub w.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  letI : PreconnectedSpace Q := Subtype.preconnectedSpace (w2_morse_one_cone_convex R σ).isPreconnected
  refine ⟨b,hb,hQ_sub hyQ,?_,?_⟩
  · by_cases h : 0 < z.1 (0 : Fin 5)
    · simp [b,σ,h]
    · have hns : -s ≠ s := by linarith
      simp [b,σ,h,hns]
  · exact w2_clopen_color_iff_along_preconnected C hC f hf ⟨z.1,hzQ⟩ ⟨y,hyQ⟩

end Cones

section Slabs

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- A regular *half-open* height band extends clopen colors to the strict upper
sublevel, even if the upper height is critical. Coherent clopen extensions on
closed regular sublevels arise from uniqueness under the slab deformation
retractions; openness and closedness are local below each intermediate height.
This is the color used when lowering a selected one-handle past earlier
one-handles. -/
theorem w2_extend_slab_color_to_strict_height
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a v : ℝ} (ha : -(1/2:ℝ) < a) (hav : a < v) (hv : v < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 < v → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    let B : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w < v}
    ∃ E : Set B, IsClopen E ∧ W2ColorExtends C E := by
  classical
  intro B
  let J := Set.Ico a v
  have hEx (b : J) : ∃ E : Set (w2SlabSublevel S n R b.1), IsClopen E ∧ W2ColorExtends C E :=
    w2_extend_slab_color_of_regular_band S heven ha b.2.1 (b.2.2.trans hv)
      (fun p hp hpa hpb => hreg p hp hpa (hpb.trans_lt b.2.2)) C hC
  choose E hE hExt using hEx
  have huniq (b : J) (F G : Set (w2SlabSublevel S n R b.1))
      (hF : IsClopen F) (hG : IsClopen G) (hCF : W2ColorExtends C F)
      (hCG : W2ColorExtends C G) : F = G := by
    obtain ⟨H,hH0,hH1,_⟩ :=
      (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha b.2.1
        (b.2.2.trans hv) (fun p hp hpa hpb => hreg p hp hpa (hpb.trans_lt b.2.2))).1
    exact w2_clopen_extension_unique_of_deformation H hH0 hH1 C F G hF hG hCF hCG
  have hcompat (b c : J) (hbc : b.1 ≤ c.1) (x : CappedCylinder U)
      (hxb : x ∈ w2SlabSublevel S n R b.1) (hxc : x ∈ w2SlabSublevel S n R c.1) :
      (⟨x,hxb⟩ : w2SlabSublevel S n R b.1) ∈ E b ↔
        (⟨x,hxc⟩ : w2SlabSublevel S n R c.1) ∈ E c := by
    let f : w2SlabSublevel S n R b.1 → w2SlabSublevel S n R c.1 :=
      fun z => ⟨z.1,w2SlabSublevel_mono S n R hbc z.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hext : W2ColorExtends C (f ⁻¹' E c) := by
      intro z hza hzb
      exact hExt c z hza (w2SlabSublevel_mono S n R hbc hzb)
    have heq := huniq b (E b) (f ⁻¹' E c) (hE b) ((hE c).preimage hf) (hExt b) hext
    rw [heq]
    rfl
  let Q : Set B := {x | ∃ (b : J) (hx : S.F_self x.1 ≤ b.1),
    (⟨x.1,⟨x.2.1,hx⟩⟩ : w2SlabSublevel S n R b.1) ∈ E b}
  have hmem (b : J) (x : B) (hx : S.F_self x.1 ≤ b.1) :
      x ∈ Q ↔ (⟨x.1,⟨x.2.1,hx⟩⟩ : w2SlabSublevel S n R b.1) ∈ E b := by
    constructor
    · rintro ⟨c,hxc,hEc⟩
      rcases le_total b.1 c.1 with h | h
      · exact (hcompat b c h x.1 ⟨x.2.1,hx⟩ ⟨x.2.1,hxc⟩).mpr hEc
      · exact (hcompat c b h x.1 ⟨x.2.1,hxc⟩ ⟨x.2.1,hx⟩).mp hEc
    · exact fun h => ⟨b,hx,h⟩
  let O : J → Set B := fun b => {x | S.F_self x.1 < b.1}
  have hO (b : J) : IsOpen (O b) :=
    isOpen_lt (S.F_self_continuous.comp continuous_subtype_val) continuous_const
  have hcover : (⋃ b, O b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let b₀ := (max a (S.F_self x.1) + v) / 2
    have hm : max a (S.F_self x.1) < v := max_lt hav x.2.2
    have hb₀ : b₀ ∈ J := ⟨by dsimp [b₀]; linarith [le_max_left a (S.F_self x.1)],
      by dsimp [b₀]; linarith⟩
    refine Set.mem_iUnion.mpr ⟨⟨b₀,hb₀⟩, ?_⟩
    change S.F_self x.1 < b₀
    dsimp [b₀]
    linarith [le_max_right a (S.F_self x.1)]
  have hlocal (b : J) : IsOpen (Q ∩ O b) ∧ IsOpen (Qᶜ ∩ O b) := by
    let f : O b → w2SlabSublevel S n R b.1 :=
      fun x => ⟨x.1.1,⟨x.1.2.1,x.2.le⟩⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hpos : (Subtype.val : O b → B) '' (f ⁻¹' E b) = Q ∩ O b := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨(hmem b z.1 z.2.le).mpr hz,z.2⟩
      · rintro ⟨hx,ho⟩
        exact ⟨⟨x,ho⟩,(hmem b x ho.le).mp hx,rfl⟩
    have hneg : (Subtype.val : O b → B) '' (f ⁻¹' (E b)ᶜ) = Qᶜ ∩ O b := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨fun h => hz ((hmem b z.1 z.2.le).mp h),z.2⟩
      · rintro ⟨hx,ho⟩
        exact ⟨⟨x,ho⟩,fun h => hx ((hmem b x ho.le).mpr h),rfl⟩
    constructor
    · rw [←hpos]
      exact (hO b).isOpenMap_subtype_val _ ((hE b).2.preimage hf)
    · rw [←hneg]
      exact (hO b).isOpenMap_subtype_val _ ((hE b).1.isOpen_compl.preimage hf)
  have hQopen : IsOpen Q := by
    rw [← Set.inter_univ Q, ← hcover, Set.inter_iUnion]
    exact isOpen_iUnion fun b => (hlocal b).1
  have hQcompl_open : IsOpen Qᶜ := by
    rw [← Set.inter_univ Qᶜ, ← hcover, Set.inter_iUnion]
    exact isOpen_iUnion fun b => (hlocal b).2
  refine ⟨Q,⟨by simpa only [compl_compl] using hQcompl_open.isClosed_compl,hQopen⟩,?_⟩
  intro x hxa hxb
  let bₐ : J := ⟨a,le_rfl,hav⟩
  exact (hmem bₐ ⟨x,hxb⟩ hxa.2).trans (hExt bₐ x hxa hxa)

end Slabs

#print axioms w2_downward_blend_strictSublevel_subset
#print axioms w2_lower_shift_keeps_opposite_core_arms
#print axioms w2_clopen_color_iff_along_preconnected
#print axioms w2_clopen_extension_unique_of_deformation
#print axioms w2_morseQuad_one_eq_drop
#print axioms w2_morse_one_cone_convex
#print axioms w2_morse_one_color_along_axis
#print axioms w2_extend_slab_color_to_strict_height

end Poincare4DModern.Outer
