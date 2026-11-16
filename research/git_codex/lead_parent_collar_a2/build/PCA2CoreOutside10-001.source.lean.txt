import PCA2CoreCase9
import PCA2OutsideCase9
import PCA2CasesRemaining9

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

theorem core_sigma_strict {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ) (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : CoreCond sign k q) (ht : q.1.re ∈ Ioo (0 : ℝ) (1/2)) :
    |(collarCoordR (sign k) C.lam (toCollar q)).2.1| < gap := by
  let eta := min C.η (min q.1.re (1/2-q.1.re))/2
  have hmin : 0 < min C.η (min q.1.re (1/2-q.1.re)) := lt_min C.η_pos (lt_min ht.1 (sub_pos.mpr ht.2))
  have heta : 0 < eta := half_pos hmin
  have ha : eta ≤ C.η := (half_le_self hmin.le).trans (min_le_left _ _)
  have hl : eta ≤ q.1.re := (half_le_self hmin.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu : eta ≤ 1/2-q.1.re := (half_le_self hmin.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdepth : regDepth C.lam (-q.1.im) q.2 = 0 := by
    rw [regDepth_core C.lam C.profile (neg_nonneg.mpr hq.2) hc.2,hc.1,neg_zero]
  change |(collarBase (sign k) (regDepth C.lam (-q.1.im) q.2)
    (AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re),q.2.re)).1| < gap
  rw [hdepth]
  cases hn : sign k with
  | false =>
    simp only [collarBase,Bool.false_eq_true,↓reduceIte,leftParameter,rightParameter]
    rw [lineMap_real,abs_lt]
    norm_num [gap,normalRadius,portRadius] at *
    constructor <;> linarith [heta]
  | true =>
    apply negative_base_strict (by norm_num) heta.le heta (ha.trans C.η_small)
      ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small))
    all_goals
      rw [lineMap_real]
      simp only [leftParameter,rightParameter,ite_true]
      norm_num [gap,normalRadius,portRadius]
    · nlinarith [Real.two_le_pi,heta]
    · nlinarith [Real.two_le_pi,heta]

theorem core_interior_ne_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : CoreCond sign k q) (ht : q.1.re ∈ Ioo (0 : ℝ) (1/2)) (o : FiniteKinkPorts.Outside n) :
    pieceMap C N q ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨hm,he⟩ := core_local_formula C N q hq hc ⟨ht.1.le,ht.2.le⟩
  have hs := core_sigma_strict C q hq hc ht
  let c := collarCoordR (sign k) C.lam (toCollar q)
  have hc0 : c.1 = 0 := by simp [c,collarCoordR,toCollar,hc.1]
  obtain ⟨h1,h2,h3,h4,_⟩ := collarRadius_bounds (by norm_num : (0 : ℝ) ≤ 0) c.2.1
  have hr : (0 : ℝ) ≤ normalRadius := by norm_num [normalRadius]
  have hn1 : ‖(collarRealR (sign k) C.lam (toCollar q)).1‖ = collarRadius1 0 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    change |collarRadius1 c.1 c.2.1| = _
    rw [hc0,abs_of_nonneg (by linarith only [h1,hr])]
  have hn2 : ‖(collarRealR (sign k) C.lam (toCollar q)).2‖ = collarRadius2 0 c.2.1 := by
    simp only [collarRealR,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    change |collarRadius2 c.1 c.2.1| = _
    rw [hc0,abs_of_nonneg (by linarith only [h2,hr])]
  have hg : normalRadius+gap = portRadius := by unfold gap; ring
  rw [he]
  apply cell_ne_lower
  · rw [realization_symm,hn1]; exact h3.trans_lt (by linarith only [hs,hg])
  · rw [realization_symm,hn2]; exact h4.trans_lt (by linarith only [hs,hg])

theorem core_outside_closed_eq (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q r : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hr : r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : CoreCond sign k q) (hnc : ¬CoreCond sign k r)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (ht' : r.1.re ∈ Icc (1/2 : ℝ) 1)
    (he : pieceMap C N q = pieceMap C N r) : q = r := by
  obtain ⟨o,ho,hG⟩ := core_outside_formula C N q hq hc ht
  obtain ⟨o',ho',hG'⟩ := pieceMap_outside_formula C N r hr (parent_noncore_depth C r hr hnc) ht'.1 ht'.2
  have hsame := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective
    (hG.symm.trans (he.trans hG'))
  have hco := congrArg (fun p : FiniteKinkPorts.Outside n => ((p.1 : ℂ),(p.2 : ℂ))) hsame
  rw [ho,ho'] at hco
  have hF := congrArg (outsidePolarReadout sign k) hco
  rw [outsidePolarReadout_left C q hq ht,outsidePolarReadout_left C r hr ht'] at hF
  exact outsideF_inj_of_gamma hγ C q r hq hr ht ht' hF

theorem core_ne_outside_piece (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q r : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hr : r ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : CoreCond sign k q) (hnc : ¬CoreCond sign k r)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : r.1.re ∈ Icc (1/2 : ℝ) 1) :
    pieceMap C N q ≠ pieceMap C N r := by
  intro he
  by_cases hz : q.1.re = 0
  · let q₁ : ℂ × ℂ := (q.1+1,q.2)
    have hq₁ : q₁ ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
      simpa [q₁,parentSide,SmoothStageLead.seamModel] using hq
    have hc₁ : CoreCond sign k q₁ := by simpa [CoreCond,q₁] using hc
    have ht₁ : q₁.1.re ∈ Icc (1/2 : ℝ) 1 := by simp [q₁,hz]; norm_num
    have he₁ : pieceMap C N q₁ = pieceMap C N r := (pieceMap_periodic C N q).trans he
    have hh := core_outside_closed_eq hγ C N q₁ r hq₁ hr hc₁ hnc ht₁ ht' he₁
    exact hnc (hh ▸ hc₁)
  · by_cases hl : q.1.re < 1/2
    · obtain ⟨o,_,ho⟩ := pieceMap_outside_formula C N r hr (parent_noncore_depth C r hr hnc) ht'.1 ht'.2
      exact core_interior_ne_outside C N q hq hc ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),hl⟩ o (he.trans ho)
    · have hh := core_outside_closed_eq hγ C N q r hq hr hc hnc ⟨le_of_not_gt hl,ht.2.le⟩ ht' he
      exact hnc (hh ▸ hc)

end Poincare4D.ParentCollarLead.PCA2
