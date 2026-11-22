import I3CArcLevel
import I3CArcCompact

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3MarkedAmbient
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Make the upper read transverse on the physical side. The actual band
and fixed parameter neighborhoods support the entire based homotopy. -/
theorem regularize_marked_side_arc {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    {B : Set (W U)} (hB : IsOpen B) (f : ℝ → W U)
    (hf : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ f)
    (hInj : InjOn f (Icc 0 1))
    (hRank : ∀ t, mfderiv 𝓘(ℝ,ℝ) nativeModel f t 1 ≠ 0)
    (hBf : MapsTo f (Icc 0 1) (B ∩ sideSet U s))
    {J : Set ℝ} (hJ : IsOpen J) (hJSub : J ⊆ Icc 0 1)
    (hHits : ∀ t ∈ Icc 0 1, N.ρ (f t) = N.c → t ∈ J) :
    ∃ (g : ℝ → W U) (H : C(unitInterval × unitInterval,W U)),
      ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ g ∧ InjOn g (Icc 0 1) ∧
      (∀ t, mfderiv 𝓘(ℝ,ℝ) nativeModel g t 1 ≠ 0) ∧
      (∀ t ∈ Icc 0 1, N.ρ (g t) = N.c → deriv (N.ρ ∘ g) t ≠ 0) ∧
      (∀ t, H (0,t) = f t.val) ∧ (∀ t, H (1,t) = g t.val) ∧
      (∀ z, H z ∈ B ∩ sideSet U s) ∧
      (∀ u t, t.val ∉ J → H (u,t) = f t.val) ∧
      EqOn g f Jᶜ := by
  let D := Icc (0 : ℝ) 1
  let K := D ∩ (N.ρ ∘ f) ⁻¹' {N.c}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_singleton.preimage (N.smooth.continuous.comp hf.continuous))
  have hFK : IsCompact (f '' K) := hK.image hf.continuous
  obtain ⟨O,h,hFlow,hO,hK₀,hh,hSmooth,hZero,hLevel,hStay,hSide⟩ :=
    compact_side_level_window N hFK (by rintro _ ⟨z,hz,rfl⟩; exact hz.2)
      hB (by rintro _ ⟨z,hz,rfl⟩; exact (hBf hz.1).1)
  have hJO : IsOpen (J ∩ f ⁻¹' O) := hJ.inter (hO.preimage hf.continuous)
  obtain ⟨χ,hχ,hχI,hχC,hχS,hχ₁⟩ := arc_cutoff_for_compact hK hJO
    (fun t ht => ⟨hHits t ht.1 ht.2,hK₀ (mem_image_of_mem _ ht)⟩)
  obtain ⟨F,hFs,hF₀,hFfix,hFB,hFρ⟩ := supported_arc_level_family N s f hf hBf hO hh
    hFlow hSmooth hZero hLevel hStay (fun w hw t ht => hSide w hw t ht s) χ hχ hχI
    (fun _ ht => ⟨hJSub (hχS ht).1,(hχS ht).2⟩)
  let V := ball (0 : ArcParameter) (h/2)
  let Fc : ArcParameter × ℝ → P × ℝ := capInProduct ∘ F
  have hFcs : ContMDiffOn 𝓘(ℝ,ArcParameter × ℝ) productModel ∞ Fc (V ×ˢ univ) :=
    capInProduct_smooth.comp_contMDiffOn hFs
  have hFc₀ : (fun t => Fc (0,t)) = capInProduct ∘ f := funext fun t => congrArg capInProduct (hF₀ t)
  have hFcRank : ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => Fc (0,w)) t) := by
    intro t
    rw [hFc₀,mfderiv_comp _ (capInProduct_smooth.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))]
    exact (capInProduct_rank _).comp (arc_linear_injective _ (hRank t))
  have hStab := compact_arc_family_stable (F := Fc) isOpen_ball (mem_ball_self (half_pos hh)) hFcs
    isCompact_Icc (by rw [hFc₀]; exact capInProduct_embedding.injective.comp_injOn hInj)
    (fun t _ => hFcRank t)
  obtain ⟨ε,hε,hεGood⟩ := Metric.mem_nhds_iff.mp hStab
  let δ := min ε (h/2)
  have hδ : 0 < δ := lt_min hε (half_pos hh)
  let u (t : ℝ) := N.ρ (f t) - N.c
  have hu : ContDiff ℝ 2 u := ((contMDiff_iff_contDiff.mp (N.smooth.comp hf)).sub
    contDiff_const).of_le (by simp)
  obtain ⟨a,ha,hRegular⟩ := small_arc_parameter_regular hu (hχ.of_le (by simp))
    (S := D) (by
      intro t ht he hz
      have hk : t ∈ K := ⟨ht,sub_eq_zero.mp hz⟩
      have hOne : t ∈ {x | χ x = 1} := interior_subset (hχ₁ hk)
      change χ t = 1 at hOne
      linarith) hδ
  have haV : a ∈ V := mem_ball_zero_iff.mpr (ha.trans_le (min_le_right _ _))
  obtain ⟨_,hAInj,hARank⟩ := hεGood (mem_ball_zero_iff.mpr (ha.trans_le (min_le_left _ _)))
  let g (t : ℝ) := F (a,t)
  have hg : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ g :=
    contMDiffOn_univ.mp (hFs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ _ => ⟨haV,mem_univ _⟩))
  have hgi : InjOn g D := fun x hx y hy he => hAInj hx hy (congrArg capInProduct he)
  have hrg (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) nativeModel g t 1 ≠ 0 := by
    by_cases ht : t ∈ D
    · have hr := arc_one_ne_zero_of_injective _ (hARank t ht)
      change (mfderiv 𝓘(ℝ,ℝ) productModel (capInProduct ∘ g) t) 1 ≠ 0 at hr
      rw [mfderiv_comp _ (capInProduct_smooth.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp))] at hr
      intro he
      exact hr (by simp [he])
    · have he : g =ᶠ[𝓝 t] f := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx
        exact hFfix a x (fun h => hx (hJSub (hχS h).1))
      rw [DGP.model_mfderiv_eq_of_eventuallyEq he]
      exact hRank t
  have hρ : (fun t => N.ρ (g t) - N.c) = arcPerturb u χ a := funext (hFρ a haV)
  have hReal : ContDiff ℝ ∞ (N.ρ ∘ g) := contMDiff_iff_contDiff.mp (N.smooth.comp hg)
  have hD (t : ℝ) : deriv (arcPerturb u χ a) t = deriv (N.ρ ∘ g) t := by
    rw [← hρ]
    exact ((hReal.differentiable (by simp) t).hasDerivAt.sub_const N.c).deriv
  have hTime (q : unitInterval × unitInterval) : (q.1.val • a,q.2.val) ∈ V ×ˢ (univ : Set ℝ) := by
    refine ⟨mem_ball_zero_iff.mpr ?_,mem_univ _⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.1.property.2).trans_lt (mem_ball_zero_iff.mp haV)
  let H : C(unitInterval × unitInterval,W U) :=
    ⟨fun q => F (q.1.val • a,q.2.val),
      continuousOn_univ.mp (hFs.continuousOn.comp
        (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
          (continuous_subtype_val.comp continuous_snd)).continuousOn (fun q _ => hTime q))⟩
  refine ⟨g,H,hg,hgi,hrg,?_,?_,?_,?_,?_,?_⟩
  · intro t ht hq; rw [← hD]
    exact hRegular t ht (by rw [← hρ]; change N.ρ (g t) - N.c = 0; rw [hq,sub_self])
  · intro t; change F ((0 : ℝ) • a,t.val) = f t.val
    rw [zero_smul,hF₀]
  · intro t; change F ((1 : ℝ) • a,t.val) = g t.val
    rw [one_smul]
  · intro q
    exact hFB _ (hTime q).1 q.2.property
  · intro q t ht
    exact hFfix _ _ (fun h => ht (hχS h).1)
  · intro t ht
    exact hFfix _ _ (fun h => ht (hχS h).1)

end Poincare4D.H1.Handle.I3C
