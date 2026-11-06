import NativeWhitneyUniformSeamEmbeddingTarget
import CompactInjectionRoom
import ParametricLocalEmbedding

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.ActualNativeWhitneyUniformSeamEmbedding

/-- Actual local inverse charts near the axis, combined with compact pair
separation, give injectivity on one common room. A compact rectangle in that
room provides a continuous inverse on the final open band. -/
theorem nativeWhitneyUniformSeamEmbedding : nativeWhitneyUniformSeamEmbeddingTarget := by
  intro a b δ J B γ A hab hδ hJ hKJ hA hB hAxis hγ hRank hBA
  let K : Set ℝ := Icc a b
  let axis : Set (ℝ × ℝ) := K ×ˢ ({0} : Set ℝ)
  let initial : Set (ℝ × ℝ) := J ×ˢ Ioo (-δ) δ
  have hInitial : IsOpen initial := hJ.prod isOpen_Ioo
  have hAxisInitial : axis ⊆ initial := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    exact ⟨hKJ ht, neg_lt_zero.mpr hδ, hδ⟩
  have hAxisInj : InjOn B axis := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩ ⟨u,v⟩ ⟨hu,hv⟩ he
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    subst s
    subst v
    rw [hAxis t ht, hAxis u hu] at he
    exact Prod.ext (hγ ht hu (congrArg Prod.fst he)) rfl
  have hAxisCont : ∀ p ∈ axis, ContinuousAt B p :=
    fun p hp => hB.continuousOn.continuousAt (hInitial.mem_nhds (hAxisInitial hp))
  have hLocal : ∀ p ∈ axis, ∃ U : Set (ℝ × ℝ), U ∈ 𝓝 p ∧ InjOn B U := by
    rintro ⟨t,s⟩ hp
    have hs0 : s = 0 := mem_singleton_iff.mp hp.2
    subst s
    obtain ⟨U,hU,hpU,hInj⟩ :=
      ParametricImmersionSeparation.exists_open_injOn_of_euclidean_rank B (t,0)
        (hB.contDiffAt (hInitial.mem_nhds (hAxisInitial hp))) (hRank t hp.1)
    exact ⟨U,hU.mem_nhds hpU,hInj⟩
  obtain ⟨U,hU,hAxisU,hInj⟩ :=
    ActualEmbeddedNormalNeighborhood.compact_injection_room B axis
      (isCompact_Icc.prod isCompact_singleton) hAxisCont hLocal hAxisInj
  let injectiveOperators : Set ((ℝ × ℝ) →L[ℝ] (ℂ × ℂ)) := {D | Injective D}
  let rankRoom : Set (ℝ × ℝ) := initial ∩ fderiv ℝ B ⁻¹' injectiveOperators
  have hRankRoom : IsOpen rankRoom :=
    (hB.continuousOn_fderiv_of_isOpen hInitial (by simp)).isOpen_inter_preimage
      hInitial ContinuousLinearMap.isOpen_injective
  let confined : Set (ℝ × ℝ) := initial ∩ B ⁻¹' A
  have hConfined : IsOpen confined := hB.continuousOn.isOpen_inter_preimage hInitial hA
  let good : Set (ℝ × ℝ) := (rankRoom ∩ confined) ∩ U
  have hGood : IsOpen good := (hRankRoom.inter hConfined).inter hU
  have hAxisGood : axis ⊆ good := by
    rintro ⟨t,s⟩ hp
    have hs0 : s = 0 := mem_singleton_iff.mp hp.2
    subst s
    have hi := hAxisInitial hp
    exact ⟨⟨⟨hi,hRank t hp.1⟩,⟨hi,hBA t hp.1⟩⟩,hAxisU hp⟩
  obtain ⟨T,V,hT,hV,hKT,hZeroV,hTV⟩ :=
    generalized_tube_lemma (s := K) isCompact_Icc isCompact_singleton hGood hAxisGood
  obtain ⟨εa,hεa,haT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hKT (left_mem_Icc.mpr hab)))
  obtain ⟨εb,hεb,hbT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hKT (right_mem_Icc.mpr hab)))
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (hZeroV (mem_singleton 0)))
  let c := a - εa / 2
  let d := b + εb / 2
  let η := min ε δ / 2
  have hc : c < a := by dsimp [c]; linarith
  have hd : b < d := by dsimp [d]; linarith
  have hη : 0 < η := half_pos (lt_min hε hδ)
  have hηδ : η < δ := by
    dsimp [η]
    linarith [min_le_right ε δ]
  have hηε : η < ε := by
    dsimp [η]
    linarith [min_le_left ε δ]
  have hTime : Icc c d ⊆ T := by
    intro t ht
    rcases lt_or_ge t a with hta | hat
    · apply haT
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hta)]
      have hct : a - εa / 2 ≤ t := ht.1
      linarith
    rcases le_or_gt t b with htb | hbt
    · exact hKT ⟨hat,htb⟩
    · apply hbT
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hbt)]
      have htd : t ≤ b + εb / 2 := ht.2
      linarith
  have hWidth : Icc (-η) η ⊆ V := by
    intro s hs
    apply hεV
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr hs) hηε
  let box : Set (ℝ × ℝ) := Icc c d ×ˢ Icc (-η) η
  let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-η) η
  have hBox : box ⊆ good := fun _ hp => hTV ⟨hTime hp.1,hWidth hp.2⟩
  have hBandBox : band ⊆ box := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have hBoxInitial : box ⊆ initial := fun _ hp => (hBox hp).1.1.1
  have hBoxB : ContDiffOn ℝ ∞ B box := hB.mono hBoxInitial
  let : CompactSpace box := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hContBox : Continuous (fun p : box => B p.val) :=
    hBoxB.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property)
  have hClosed : IsClosedEmbedding (fun p : box => B p.val) :=
    hContBox.isClosedEmbedding (injOn_iff_injective.mp (hInj.mono (fun _ hp => (hBox hp).2)))
  have hEmbed : IsEmbedding (fun p : band => B p.val) :=
    hClosed.isEmbedding.comp (IsEmbedding.inclusion hBandBox)
  have hAxisBand : axis ⊆ band := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    exact ⟨⟨hc.trans_le ht.1,ht.2.trans_lt hd⟩,neg_lt_zero.mpr hη,hη⟩
  exact ⟨c,d,η,hc,hd,hη,hηδ,hAxisBand,hBandBox.trans hBoxInitial,
    (fun _ hp => (hBox (hBandBox hp)).1.2.2),hBoxB.mono hBandBox,
    (fun _ hp => (hBox (hBandBox hp)).1.1.2),hEmbed⟩

end Poincare4D.ActualNativeWhitneyUniformSeamEmbedding
