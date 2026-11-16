import PCA2CasesRemaining9

/-! Complete finite case assembly. The four unresolved families remain explicit inputs. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

private theorem cone_local_dispatch {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (hR : ConeLocalRemainingCase T N)
    (j : Bool) (q q' : ℂ × ℂ) (hq : ParentCond T q) (hq' : ParentCond T q')
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k q') (hs : ConeCond T j q) (hl : LocalCond T q') :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  cases hn : sign k with
  | false =>
    by_cases hw : jWeightR j T.coordinates.lam q = 0
    · exact positive_zero_weight_cone_ne_local T N j q q' hq hq' hc hc' hs.1 hs.2 hl.1 hl.2 hn hw
    · exact hR j q q' hq hq' hc hc' hs hl (Or.inr hw)
  | true => exact hR j q q' hq hq' hc hc' hs hl (Or.inl hn)

private theorem cone_outside_dispatch {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (hR : ConeFarOutsideCase T N)
    (j : Bool) (q q' : ℂ × ℂ) (hq : ParentCond T q) (hq' : ParentCond T q')
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k q')
    (hs : ConeCond T j q) (ht : q'.1.re ∈ Ioo (1/2 : ℝ) 1) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  by_cases hn : |(q'-jLift j).1.re-jTau j| < T.coordinates.η
  · exact cone_outside_near_ne T N j q q' hq hq' hc hc' hs.1 hs.2 ht hn
  · exact hR j q q' hq hq' hc hc' hs ht (le_of_not_gt hn)

private theorem local_outside_dispatch {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : ParentCond T q) (hq' : ParentCond T q')
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k q')
    (hl : LocalCond T q) (ht : q'.1.re ∈ Ioo (1/2 : ℝ) 1) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  obtain ⟨o,_,ho⟩ := pieceMap_outside_formula T.coordinates N q' hq'
    (parent_noncore_depth T.coordinates q' hq' hc') ht.1.le ht.2.le
  intro he
  exact pieceMap_local_ne_outside T.coordinates N q hq (parent_noncore_depth T.coordinates q hq hc)
    hl.1 hl.2 o (he.trans ho)

private theorem noncore_ordered_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (hL : ConeLocalRemainingCase T N)
    (hF : ConeFarOutsideCase T N) (hO : OutsideDiagonalCase T N)
    (q q' : ℂ × ℂ) (hq : ParentCond T q) (hq' : ParentCond T q')
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k q')
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : 0 ≤ q'.1.re ∧ q'.1.re < 1)
    (horder : q.1.re ≤ q'.1.re) (he : pieceMap T.coordinates N q = pieceMap T.coordinates N q') : q = q' := by
  have left (p : ℂ × ℂ) (hp : 0 ≤ p.1.re) (hη : p.1.re < T.coordinates.η) : ConeCond T false p := by
    simpa [ConeCond,jSide,jTau] using And.intro hp hη
  have right (p : ℂ × ℂ) (hp : p.1.re ≤ 1/2) (hη : 1/2-T.coordinates.η < p.1.re) : ConeCond T true p := by
    simp only [ConeCond,jSide,jTau,ite_true,neg_one_mul]
    constructor <;> linarith
  by_cases hleft : q.1.re < T.coordinates.η
  · have hs := left q ht.1 hleft
    by_cases hleft' : q'.1.re < T.coordinates.η
    · have hs' := left q' ht'.1 hleft'
      exact same_cone_inj T N false q q' hq hq' hc hc' hs.1 hs.2 hs'.1 hs'.2 he
    · by_cases hlocal' : q'.1.re ≤ 1/2-T.coordinates.η
      · exact False.elim (cone_local_dispatch T N hL false q q' hq hq' hc hc' hs ⟨le_of_not_gt hleft',hlocal'⟩ he)
      · by_cases hright' : q'.1.re ≤ 1/2
        · have hs' := right q' hright' (lt_of_not_ge hlocal')
          exact False.elim (different_cones_ne T N q q' hq hq' hc hc' hs.1 hs.2 hs'.1 hs'.2 he)
        · exact False.elim (cone_outside_dispatch T N hF false q q' hq hq' hc hc' hs ⟨lt_of_not_ge hright',ht'.2⟩ he)
  · by_cases hlocal : q.1.re ≤ 1/2-T.coordinates.η
    · have hl : LocalCond T q := ⟨le_of_not_gt hleft,hlocal⟩
      by_cases hlocal' : q'.1.re ≤ 1/2-T.coordinates.η
      · exact actual_local_inj T N q q' hq hq' hc hc' hl.1 hl.2 (by linarith [hl.1]) hlocal' he
      · by_cases hright' : q'.1.re ≤ 1/2
        · have hs' := right q' hright' (lt_of_not_ge hlocal')
          exact False.elim (cone_local_dispatch T N hL true q' q hq' hq hc' hc hs' hl he.symm)
        · exact False.elim (local_outside_dispatch T N q q' hq hq' hc hc' hl ⟨lt_of_not_ge hright',ht'.2⟩ he)
    · by_cases hright : q.1.re ≤ 1/2
      · have hs := right q hright (lt_of_not_ge hlocal)
        by_cases hright' : q'.1.re ≤ 1/2
        · have hs' := right q' hright' (by linarith)
          exact same_cone_inj T N true q q' hq hq' hc hc' hs.1 hs.2 hs'.1 hs'.2 he
        · exact False.elim (cone_outside_dispatch T N hF true q q' hq hq' hc hc' hs ⟨lt_of_not_ge hright',ht'.2⟩ he)
      · exact hO q q' hq hq' hc hc' ⟨lt_of_not_ge hright,ht.2⟩ ⟨by linarith,ht'.2⟩ he

/-- The unresolved core-other input reduces to the zero-depth annulus; negative depth is supplied. -/
theorem coreOther_of_zero_annulus {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ)
    (hA : ∀ q q' : ℂ × ℂ, ParentCond T q → ParentCond T q' →
      (0 ≤ q.1.re ∧ q.1.re < 1) → (0 ≤ q'.1.re ∧ q'.1.re < 1) →
      CoreCond sign k q → q'.1.im = 0 → ExplicitFiniteGeneratorTubes.radius sign k < ‖q'.2‖ →
      ¬LocalCond T q' → pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q') : CoreOtherCase T N := by
  intro q q' hq hq' ht ht' hc hc' hl
  by_cases hn : q'.1.im < 0
  · exact zero_ne_negative T N q q' hq hq' hc.1 hn
  · have hz : q'.1.im = 0 := le_antisymm hq'.2 (le_of_not_gt hn)
    have hζ : ExplicitFiniteGeneratorTubes.radius sign k < ‖q'.2‖ := lt_of_not_ge (fun h => hc' ⟨hz,h⟩)
    exact hA q q' hq hq' ht ht' hc hz hζ hl

/-- Finite case assembly, with only the explicitly listed unresolved case families as inputs. -/
theorem fundamentalInjectivityProduced_of_remaining_cases (hJ : junctionSmallTarget)
    (hR : RemainingInjectionCases hJ) : FundamentalInjectivityProduced hJ := by
  intro n sign k N ε₀ hε₀ q q' hq hq' ht ht' he
  let T := chosenTube hJ sign k ε₀ hε₀
  change pieceMap T.coordinates N q = pieceMap T.coordinates N q' at he
  by_cases hc : CoreCond sign k q
  · by_cases hc' : CoreCond sign k q'
    · exact core_inj T.coordinates N q q' hq hq' ht ht' hc hc' he
    · by_cases hl' : LocalCond T q'
      · exact False.elim (core_ne_local T.coordinates N q q' hq hq' ht hc hc' hl'.1 hl'.2 he)
      · exact False.elim (hR.core_other n sign k N ε₀ hε₀ q q' hq hq' ht ht' hc hc' hl' he)
  · by_cases hc' : CoreCond sign k q'
    · by_cases hl : LocalCond T q
      · exact False.elim (core_ne_local T.coordinates N q' q hq' hq ht' hc' hc hl.1 hl.2 he.symm)
      · exact False.elim (hR.core_other n sign k N ε₀ hε₀ q' q hq' hq ht' ht hc' hc hl he.symm)
    · have hL := hR.cone_local n sign k N ε₀ hε₀
      have hF := hR.cone_far n sign k N ε₀ hε₀
      have hO := hR.outside n sign k N ε₀ hε₀
      by_cases horder : q.1.re ≤ q'.1.re
      · exact noncore_ordered_inj T N hL hF hO q q' hq hq' hc hc' ht ht' horder he
      · exact (noncore_ordered_inj T N hL hF hO q' q hq' hq hc' hc ht' ht (le_of_not_ge horder) he.symm).symm

end Poincare4D.ParentCollarLead.PCA2
