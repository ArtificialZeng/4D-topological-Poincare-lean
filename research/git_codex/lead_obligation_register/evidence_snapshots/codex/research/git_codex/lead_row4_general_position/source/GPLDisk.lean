import GPLBump
import GPLDiskRegular

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL
open ActualSupportedTranslation

/-- Exact frozen relative disk target. The cutoff transition region is handled
by localized equal-dimension Sard, rather than a C¹-stability margin. -/
theorem diskTransversalityTarget_holds : diskTransversalityTarget := by
  intro f g F ε hf hg _ _ hF hε _ hprepared
  obtain ⟨U, hU, hFU, hgood⟩ := hprepared
  have hDc : IsCompact disk := isCompact_closedBall (0 : ℂ) 1
  let A : Set E := (f '' disk) \ U
  have hA : IsCompact A := (hDc.image hf.continuous).diff hU
  have hAF : Disjoint A F := by
    apply Set.disjoint_left.mpr
    intro x hx hxf
    exact hx.2 (hFU hxf)
  obtain ⟨ψ, hψ, hKF⟩ := exists_relative_cutoff hA hF hAF
  let β : ℂ → ℝ := fun z => ψ (f z)
  have hβ : ContDiff ℝ ∞ β := hψ.1.comp hf
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hβd := hβ.differentiable (by simp)
  have hnonneg : ∀ z, 0 ≤ β z := fun z => (hψ.2.2.1 (f z)).1
  have hzero : ∀ z ∈ disk, ∀ w ∈ disk, β z = 0 → f z = g w → SheetTransverse f g z w := by
    intro z hz w hw hb hi
    have hzu : f z ∈ U := by
      by_contra hn
      have hone : β z = 1 := hψ.2.2.2.1 ⟨mem_image_of_mem _ hz, hn⟩
      exact zero_ne_one (hb.symm.trans hone)
    exact hgood z hz w hw hzu hi
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ.2.1 hψ.1 (by simp)
  have hη : 0 < 1 / ((L : ℝ) + 1) := by positivity
  obtain ⟨v, hv, ht⟩ := exists_small_cutoff_transverse hfd hgd hβd hnonneg disk disk hzero
    (lt_min hε hη)
  have hvε := hv.trans_le (min_le_left _ _)
  have hvη := hv.trans_le (min_le_right _ _)
  obtain ⟨H, hformula, hforward, hinverse, h0, h1, _, hdist⟩ :=
    native_supported_isotopy hψ L hL v hvη
  have he (z : ℂ) : H 1 (f z) = movedSheet f β v z := by
    rw [hformula, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
    rfl
  have hefun : (fun z => H 1 (f z)) = movedSheet f β v := funext he
  have hfix := (fixed_off_bump hformula).1
  have hsmall : SmallIsotopy H (tsupport ψ) ε :=
    ⟨hψ.2.1, hforward, hinverse, h0, h1, hfix,
      fun t x => ⟨(hdist t x).1.trans_lt hvε, (hdist t x).2.trans_lt hvε⟩⟩
  have hnear : FixesNear H F := by
    refine ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl, ?_, hfix⟩
    intro x hx hxK
    exact Set.disjoint_left.mp hKF hxK hx
  have hm : ContDiff ℝ ∞ (movedSheet f β v) := hf.add (hβ.smul contDiff_const)
  have hdiff : ContDiff ℝ 1 (difference (movedSheet f β v) g) :=
    ((hg.comp contDiff_snd).sub (hm.comp contDiff_fst)).of_le (by simp)
  have hfinite := finite_regular_fiber hdiff
    (hDc.prod hDc) (v := (0 : E)) (by
      intro p hp hi
      apply (sheetTransverse_iff_difference_det (movedSheet_differentiable hfd hβd v) hgd p.1 p.2).mp
      apply ht p.1 hp.1 p.2 hp.2
      exact (sub_eq_zero.mp hi).symm)
  have hinc : {p : E | p.1 ∈ disk ∧ p.2 ∈ disk ∧ movedSheet f β v p.1 = g p.2}.Finite := by
    apply hfinite.subset
    intro p hp
    refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
    change g p.2 - movedSheet f β v p.1 = 0
    rw [hp.2.2, sub_self]
  refine ⟨H, tsupport ψ, hsmall, hKF, hnear, ?_, ?_⟩
  · simpa only [he] using hinc
  · intro z hz w hw hi
    rw [hefun]
    exact ht z hz w hw ((he z).symm.trans hi)

end Poincare4D.GPL
