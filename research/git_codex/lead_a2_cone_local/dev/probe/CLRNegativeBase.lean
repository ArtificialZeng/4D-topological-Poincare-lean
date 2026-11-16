import CLRPositiveCase

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

theorem negative_base_margin {d η u z : ℝ} (hd : 0 ≤ d) (hdη : d ≤ η/8)
    (hη : 0 < η) (hηcap : η ≤ 1/128) (hz : |z| ≤ 1/16)
    (hulo : Real.pi/2-gap+2*η ≤ u) (huhi : u ≤ 3*Real.pi/2+gap-2*η) :
    |(collarBase true d (u,z)).1| < gap-η := by
  have hlip := graph_lip hd (by norm_num : 0 ≤ (0 : ℝ)) (u+z/2)
  rw [sub_zero,abs_of_nonneg hd,smoothGraph_zero] at hlip
  obtain ⟨hl,hh⟩ := abs_le.mp hlip
  obtain ⟨hzlo,hzhi⟩ := abs_le.mp hz
  change |(smoothGraph d (u+z/2)-u+z/2)/2| < gap-η
  rw [abs_lt]
  unfold BoundaryLocalFlowbox.graph at hl hh
  by_cases hleft : u+z/2 ≤ Real.pi/2
  · rw [max_eq_right (by linarith : u+z/2-Real.pi/2 ≤ 0),
      max_eq_right (by linarith [Real.pi_pos] : u+z/2-3*Real.pi/2 ≤ 0)] at hl hh
    norm_num [gap,normalRadius,portRadius] at hulo huhi ⊢
    constructor <;> linarith
  · by_cases hright : u+z/2 ≤ 3*Real.pi/2
    · rw [max_eq_left (by linarith : 0 ≤ u+z/2-Real.pi/2),
        max_eq_right (by linarith : u+z/2-3*Real.pi/2 ≤ 0)] at hl hh
      norm_num [gap,normalRadius,portRadius] at hulo huhi ⊢
      constructor <;> linarith
    · rw [max_eq_left (by linarith [Real.pi_pos] : 0 ≤ u+z/2-Real.pi/2),
        max_eq_left (by linarith : 0 ≤ u+z/2-3*Real.pi/2)] at hl hh
      norm_num [gap,normalRadius,portRadius] at hulo huhi ⊢
      constructor <;> linarith

theorem negative_local_margin {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : T.coordinates.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-T.coordinates.η) :
    |(PCA2.regBase true T.coordinates.lam q).1| < gap-T.coordinates.η := by
  have hd : 0 ≤ regDepth T.coordinates.lam (-q.1.im) q.2 := pcj_regDepth_nonneg _ _ _
  have he : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
  have hb := parent_depth_bound T.coordinates q hq
  have hη : 0 < T.coordinates.η := T.coordinates.η_pos
  have hηcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hD : regDepth T.coordinates.lam (-q.1.im) q.2 ≤ T.coordinates.η/8 := by linarith
  have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  let a := 2*(rightParameter true-leftParameter true)
  have ha : 2 ≤ a := by
    dsimp [a,leftParameter,rightParameter,gap,normalRadius,portRadius]
    linarith [Real.two_le_pi]
  have hal : 0 ≤ a := by linarith
  have hu0 := mul_le_mul_of_nonneg_left hlo hal
  have hu1 := mul_le_mul_of_nonneg_left hhi hal
  have haη := mul_le_mul_of_nonneg_right ha hη.le
  apply negative_base_margin hd hD hη hηcap hz
  · dsimp [a] at hu0 hu1 haη
    simp only [lineMap_real,leftParameter,rightParameter,ite_true] at hu0 hu1 haη ⊢
    nlinarith
  · dsimp [a] at hu0 hu1 haη
    simp only [lineMap_real,leftParameter,rightParameter,ite_true] at hu0 hu1 haη ⊢
    nlinarith

end Poincare4D.ParentCollarLead.CLR
