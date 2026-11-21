import I3CArcScalar
import DGPEmbeddedStability
import HLFMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The actual native level collars give a common time interval respecting
any prescribed open control neighborhood of the compact move. -/
theorem compact_side_level_window {X : Set (W U)} (N : NeatFrontier U X)
    {K V : Set (W U)} (hK : IsCompact K) (hLevel : K ⊆ {w | N.ρ w = N.c})
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (O : Set (W U)) (ε : ℝ) (F : W U × ℝ → W U),
      IsOpen O ∧ K ⊆ O ∧ 0 < ε ∧
      ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ F (O ×ˢ Ioo (-ε) ε) ∧
      (∀ w ∈ O, F (w,0) = w) ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (F (w,t)) = N.ρ w + t) ∧
      MapsTo F (O ×ˢ Ioo (-ε) ε) V ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, ∀ s : Side,
        F (w,t) ∈ sideSet U s ↔ w ∈ sideSet U s) := by
  obtain ⟨D,hD,hKD,η,hη,⟨C⟩⟩ := hcCompactLevelCollarsTarget_holds X N K hK hLevel
  let T := D ×ˢ Ioo (-η) η
  let G := T ∩ C.fflow ⁻¹' V
  have hG : IsOpen G :=
    C.fflow_smooth.continuousOn.isOpen_inter_preimage (hD.prod isOpen_Ioo) hV
  have hK₀ : K ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    have ht' : t = 0 := mem_singleton_iff.mp ht
    subst t
    refine ⟨⟨hKD hw,neg_lt_zero.mpr hη,hη⟩,?_⟩
    change C.fflow (w,0) ∈ V
    rw [C.fflow_zero w (hKD hw)]
    exact hKV hw
  obtain ⟨O,J,hO,hJ,hKO,h0,hOJ⟩ := generalized_tube_lemma hK isCompact_singleton hG hK₀
  obtain ⟨ε,hε,hεJ⟩ := Metric.isOpen_iff.mp hJ (0 : ℝ) (h0 (mem_singleton _))
  have hIn (w : W U) (hw : w ∈ O) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (w,t) ∈ G := by
    apply hOJ
    refine ⟨hw,hεJ ?_⟩
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  have hOsub (w : W U) (hw : w ∈ O) : w ∈ D := (hIn w hw 0 ⟨neg_lt_zero.mpr hε,hε⟩).1.1
  have hs : O ×ˢ Ioo (-ε) ε ⊆ T := fun q hq => (hIn q.1 hq.1 q.2 hq.2).1
  exact ⟨O,ε,C.fflow,hO,hKO,hε,C.fflow_smooth.mono hs,
    fun w hw => C.fflow_zero w (hOsub w hw),
    fun w hw t ht => C.fflow_level w (hOsub w hw) t (hIn w hw t ht).1.2,
    (fun q hq => (hIn q.1 hq.1 q.2 hq.2).2),
    fun w hw t ht s => C.fflow_strata w (hOsub w hw) t (hIn w hw t ht).1.2 s⟩



theorem arc_cutoff_for_compact {K O : Set ℝ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ O ∧ K ⊆ interior {x | χ x = 1} := by
  obtain ⟨S,hS,hKS,hSO,hSc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨T,hT,hST,hTO,hTc⟩ := exists_open_between_and_isCompact_closure hSc hO hSO
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff hT isClosed_closure hST (n := (⊤ : ℕ∞))
  have hTs : tsupport χ = closure T := by rw [tsupport,hSupp]
  refine ⟨χ,hχ,fun x => hRange (mem_range_self x),hTs ▸ hTc,hTs ▸ hTO,?_⟩
  exact hKS.trans (interior_maximal (fun x hx => (hOne x).mp (subset_closure hx)) hS)

private theorem arcAffine_bound (p : ArcParameter) {t : ℝ} (ht : |t| ≤ 1) :
    |arcAffine p t| ≤ 2 * ‖p‖ := by
  have h₁ : |p.1| ≤ ‖p‖ := by rw [← Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have h₂ : |p.2| ≤ ‖p‖ := by rw [← Real.norm_eq_abs,Prod.norm_def]; exact le_max_right _ _
  have hmul : |p.2 * t| ≤ |p.2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  unfold arcAffine
  linarith [abs_add_le p.1 (p.2*t)]

/-- A jointly smooth relative movement of the original upper read. The
pointwise level identity holds for every real source value. -/
theorem supported_arc_level_family {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    (f : ℝ → W U) (hf : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ f)
    {V O : Set (W U)} (hVf : MapsTo f (Icc 0 1) (V ∩ sideSet U s)) (hO : IsOpen O)
    {ε : ℝ} (hε : 0 < ε) (flow : W U × ℝ → W U)
    (hFlow : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ flow (O ×ˢ Ioo (-ε) ε))
    (hZero : ∀ w ∈ O, flow (w,0) = w)
    (hLevel : ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (flow (w,t)) = N.ρ w + t)
    (hStay : MapsTo flow (O ×ˢ Ioo (-ε) ε) V)
    (hSide : ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, flow (w,t) ∈ sideSet U s ↔ w ∈ sideSet U s)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ z, χ z ∈ Icc 0 1)
    (hSupp : tsupport χ ⊆ Icc 0 1 ∩ f ⁻¹' O) :
    ∃ F : ArcParameter × ℝ → W U,
      ContMDiffOn 𝓘(ℝ,ArcParameter × ℝ) nativeModel ∞ F (ball 0 (ε/2) ×ˢ univ) ∧
      (∀ t, F (0,t) = f t) ∧ (∀ p t, t ∉ tsupport χ → F (p,t) = f t) ∧
      (∀ p ∈ ball (0 : ArcParameter) (ε/2), MapsTo (fun t => F (p,t)) (Icc 0 1) (V ∩ sideSet U s)) ∧
      ∀ p ∈ ball (0 : ArcParameter) (ε/2), ∀ t,
        N.ρ (F (p,t)) - N.c = arcPerturb (fun t => N.ρ (f t) - N.c) χ p t := by
  classical
  let S := f ⁻¹' O
  have hS : IsOpen S := hO.preimage hf.continuous
  let a (q : ArcParameter × ℝ) := χ q.2 * arcAffine q.1 q.2
  have ha : ContDiff ℝ ∞ a :=
    (hχ.comp contDiff_snd).mul ((contDiff_fst.comp contDiff_fst).add
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  have haSmall (p : ArcParameter) (hp : p ∈ ball 0 (ε/2)) (t : ℝ) :
      a (p,t) ∈ Ioo (-ε) ε := by
    apply abs_lt.mp
    change |χ t * arcAffine p t| < ε
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [abs_mul,abs_of_nonneg (hχI t).1]
      have h := arcAffine_bound p (by rw [abs_of_nonneg ht.1]; exact ht.2)
      have h' := mul_le_of_le_one_left (abs_nonneg (arcAffine p t)) (hχI t).2
      have hp' := mem_ball_zero_iff.mp hp
      linarith
    · have hχ0 := notMem_support.mp (fun h => ht (hSupp (subset_closure h)).1)
      simpa [hχ0] using hε
  let F (q : ArcParameter × ℝ) := if q.2 ∈ S then flow (f q.2,a q) else f q.2
  have hFix (p : ArcParameter) (t : ℝ) (ht : χ t = 0) : F (p,t) = f t := by
    by_cases h : t ∈ S
    · exact (ite_eq_left h).trans (by
        rw [show a (p,t) = 0 by simp [a,ht]]
        exact hZero _ h)
    · exact ite_eq_right h
  have hF0 (t : ℝ) : F (0,t) = f t := by
    by_cases h : t ∈ S
    · exact (ite_eq_left h).trans (by
        rw [show a (0,t) = 0 by simp [a,arcAffine]]
        exact hZero _ h)
    · exact ite_eq_right h
  let P₀ := ball (0 : ArcParameter) (ε/2)
  have hsnd : ContMDiff 𝓘(ℝ,ArcParameter × ℝ) 𝓘(ℝ,ℝ) ∞
      (Prod.snd : ArcParameter × ℝ → ℝ) := contDiff_snd.contMDiff
  have hOn : ContMDiffOn 𝓘(ℝ,ArcParameter × ℝ) nativeModel ∞ F (P₀ ×ˢ S) := by
    apply (hFlow.comp ((hf.comp hsnd).contMDiffOn.prodMk ha.contMDiff.contMDiffOn)
      (fun q h => ⟨h.2,haSmall q.1 h.1 q.2⟩)).congr
    exact fun _ hp => ite_eq_left hp.2
  have hGerm (q : ArcParameter × ℝ) (hq : q.2 ∉ S) : F =ᶠ[𝓝 q]
      f ∘ (Prod.snd : ArcParameter × ℝ → ℝ) := by
    have ht : q.2 ∉ tsupport χ := fun hh => hq (hSupp hh).2
    filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds
      (show q ∈ (Prod.snd : ArcParameter × ℝ → ℝ) ⁻¹' (tsupport χ)ᶜ from ht)] with w hw
    exact hFix w.1 w.2 (notMem_support.mp (fun e => hw (subset_closure e)))
  refine ⟨F,?_,hF0,fun p z hz => hFix p z (notMem_support.mp (fun h => hz (subset_closure h))),?_,?_⟩
  · intro q hq
    by_cases h : q.2 ∈ S
    · exact ((hOn q ⟨hq.1,h⟩).contMDiffAt
        ((isOpen_ball.prod hS).mem_nhds ⟨hq.1,h⟩)).contMDiffWithinAt
    · exact ((hf.comp hsnd).contMDiffAt.congr_of_eventuallyEq (hGerm q h)).contMDiffWithinAt
  · intro p hp z hz
    change F (p,z) ∈ V ∩ sideSet U s
    by_cases h : z ∈ S
    · rw [show F (p,z) = flow (f z,a (p,z)) from ite_eq_left h]
      exact ⟨hStay ⟨h,haSmall p hp z⟩,(hSide _ h _ (haSmall p hp z)).mpr (hVf hz).2⟩
    · rw [show F (p,z) = f z from ite_eq_right h]
      exact hVf hz
  · intro p hp z
    by_cases h : z ∈ S
    · rw [show F (p,z) = flow (f z,a (p,z)) from ite_eq_left h,hLevel _ h _ (haSmall p hp z)]
      change N.ρ (f z) + a (p,z) - N.c = N.ρ (f z) - N.c + a (p,z)
      ring
    · have hz0 : χ z = 0 := notMem_support.mp (fun he => h (hSupp (subset_closure he)).2)
      rw [show F (p,z) = f z from ite_eq_right h]
      simp [arcPerturb,hz0]

end Poincare4D.H1.Handle.I3C
