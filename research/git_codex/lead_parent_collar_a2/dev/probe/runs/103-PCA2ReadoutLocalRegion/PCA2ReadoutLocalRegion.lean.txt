import PCA2ReadoutInj

/-! A strict image test separating actual local values from the entire outside chart. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

theorem negative_base_strict {d η u z : ℝ} (hd : 0 ≤ d) (hdη : d ≤ η)
    (hη : 0 < η) (hη32 : η ≤ 1/32) (hz : |z| ≤ 1/16)
    (hulo : Real.pi/2-gap+η ≤ u) (huhi : u ≤ 3*Real.pi/2+gap-η) :
    |(collarBase true d (u,z)).1| < gap := by
  have hlip := graph_lip hd (by norm_num : 0 ≤ (0 : ℝ)) (u+z/2)
  rw [sub_zero,abs_of_nonneg hd,smoothGraph_zero] at hlip
  obtain ⟨hl,hh⟩ := abs_le.mp hlip
  obtain ⟨hzlo,hzhi⟩ := abs_le.mp hz
  change |(smoothGraph d (u+z/2)-u+z/2)/2| < gap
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
    · rw [max_eq_left (by linarith : 0 ≤ u+z/2-Real.pi/2),
        max_eq_left (by linarith : 0 ≤ u+z/2-3*Real.pi/2)] at hl hh
      norm_num [gap,normalRadius,portRadius] at hulo huhi ⊢
      constructor <;> linarith

theorem local_base_strict {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hlo : C.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-C.η) :
    |(collarCoordR (sign k) C.lam (toCollar q)).2.1| < gap := by
  have hd0 : 0 ≤ regDepth C.lam (-q.1.im) q.2 := Real.sqrt_nonneg _
  have hdη : regDepth C.lam (-q.1.im) q.2 ≤ C.η := by
    have h := regDepth_le_add C.profile (neg_nonneg.mpr hq.2) q.2
    have hh := (neg_le_abs q.1.im).trans_lt hq.1.1
    linarith [C.fits]
  have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small)
  have he : (collarCoordR (sign k) C.lam (toCollar q)).2.1 =
      (collarBase (sign k) (regDepth C.lam (-q.1.im) q.2)
        (AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re),q.2.re)).1 := rfl
  rw [he]
  cases hn : sign k with
  | false =>
    simp only [collarBase, Bool.false_eq_true, ↓reduceIte, leftParameter, rightParameter]
    rw [lineMap_real,abs_lt]
    norm_num [gap,normalRadius,portRadius] at *
    constructor <;> linarith [C.η_pos]
  | true =>
    apply negative_base_strict hd0 hdη C.η_pos C.η_small hz
    all_goals
      rw [lineMap_real]
      simp only [leftParameter,rightParameter,ite_true]
      norm_num [gap,normalRadius,portRadius]
    · nlinarith [Real.two_le_pi,C.η_pos]
    · nlinarith [Real.two_le_pi,C.η_pos]

/-- The strict local phase margin avoids both port faces, including at depth zero. -/
theorem local_realization_norms_lt {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hlo : C.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-C.η) :
    ‖(collarRealR (sign k) C.lam (toCollar q)).1‖ < portRadius ∧
      ‖(collarRealR (sign k) C.lam (toCollar q)).2‖ < portRadius := by
  let c := collarCoordR (sign k) C.lam (toCollar q)
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hκ : 0 ≤ C.κ := (profile_nonneg C.profile 0).trans (C.profile.2.2.2.2 0)
  have hDn : -q.1.im ≤ normalRadius := by
    have h := (neg_le_abs q.1.im).trans_lt hq.1.1
    norm_num [normalRadius]
    linarith [C.fits,C.η_small]
  obtain ⟨h1,h2,h3,h4,_⟩ := collarRadius_bounds hD c.2.1
  have hr1 : 0 ≤ collarRadius1 c.1 c.2.1 := (sub_nonneg.mpr hDn).trans h1
  have hr2 : 0 ≤ collarRadius2 c.1 c.2.1 := (sub_nonneg.mpr hDn).trans h2
  have hb := local_base_strict C q hq hlo hhi
  have hg : normalRadius+gap = portRadius := by unfold gap; ring
  have hn1 : ‖(collarRealR (sign k) C.lam (toCollar q)).1‖ = collarRadius1 c.1 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    exact abs_of_nonneg hr1
  have hn2 : ‖(collarRealR (sign k) C.lam (toCollar q)).2‖ = collarRadius2 c.1 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    exact abs_of_nonneg hr2
  rw [hn1,hn2]
  exact ⟨h3.trans_lt (by linarith),h4.trans_lt (by linarith)⟩

theorem local_point_ne_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hlo : C.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-C.η)
    (hm : collarRealR (sign k) C.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (o : FiniteKinkPorts.Outside n) : localPoint sign k C.lam q hm ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨h1,h2⟩ := local_realization_norms_lt C q hq hlo hhi
  apply cell_ne_lower
  · rw [realization_symm]; exact h1
  · rw [realization_symm]; exact h2

/-- The actual pinned local branch cannot be any outside-chart value. -/
theorem pieceMap_local_ne_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hd : 0 < regDepth C.lam (-q.1.im) q.2)
    (hlo : C.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-C.η)
    (o : FiniteKinkPorts.Outside n) : pieceMap C N q ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨hm,he⟩ := pieceMap_local_formula C N q hq hd hlo hhi
  rw [he]
  exact local_point_ne_outside C q hq hlo hhi hm o

end Poincare4D.ParentCollarLead.PCA2
